"""Measure the fixed Go standard-library calibration set. Emit one JSON report."""

import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


PACKAGES = ("encoding/hex", "encoding/binary", "unicode/utf8", "container/list",
            "math/bits", "strconv", "encoding/base64", "bytes", "strings", "sort", "net/netip")


def executable(name):
    path = shutil.which(name)
    if path is None:
        raise SystemExit(f"missing executable: {name}")
    return Path(path).resolve()


def fingerprint(path):
    return dict(path=str(path), sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def coverage_goals(total):
    functions = total["functions"]
    decided = total["decided"]
    obligations = total["with_obligations"]
    # Round the required count up before comparing. A displayed 40.0% may fall short.
    required = (40 * functions + 99) // 100
    return {
        "decided": {"count": decided, "functions": functions,
                    "percent": round(100 * decided / functions, 1) if functions else None,
                    "target_percent": 40, "required_count": required,
                    "met": functions > 0 and decided >= required},
        "with_obligations": {"count": obligations, "target_count": 100, "met": obligations >= 100},
    }


def playback_summary(packages):
    counts = dict.fromkeys(("reproduced", "spurious", "skipped", "timeout", "error"), 0)
    ids = {"spurious": [], "error": []}
    for package, rows in packages.items():
        for row in rows:
            if row["verdict"] != "sat":
                continue
            name = f"{package}.{row['id']}"
            playback = row.get("playback") or {}
            status = playback.get("status")
            if status not in counts:
                raise ValueError(f"{name}: missing or invalid playback status {status!r}")
            if status == "skipped" and not (playback.get("detail") or "").strip():
                raise ValueError(f"{name}: missing playback skip reason")
            counts[status] += 1
            if status in ids:
                ids[status].append(name)
    return dict(counts, spurious_ids=ids["spurious"], error_ids=ids["error"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timeout", type=int, default=5, metavar="SECONDS")
    parser.add_argument("--playback", action="store_true", default=os.environ.get("TMINUS_PLAYBACK") == "1",
                        help="replay each sat row natively and summarize the playback statuses")
    args = parser.parse_args()
    if args.timeout < 1:
        parser.error("--timeout must be positive")
    runner = executable(os.environ.get("TMINUS", "tminus"))
    sibling = runner.with_name("tminus-lower")
    lower = executable(os.environ.get("TMINUS_LOWER", str(sibling) if sibling.is_file() else "tminus-lower"))
    env = dict(os.environ, GOTOOLCHAIN="local", TMINUS_LOWER=str(lower))
    root = Path(subprocess.check_output(["go", "env", "GOROOT"], env=env, text=True).strip())
    version = subprocess.check_output([runner, "--version"], text=True).strip()
    info = subprocess.check_output(["go", "version", "-m", lower], text=True, env=env)
    revision = re.search(r"vcs\.revision=(\w+)", info)
    tools = dict(runner=dict(**fingerprint(runner), version=version),
                 lower=dict(**fingerprint(lower), revision=revision[1] if revision else None))
    timeouts = {}
    timeout_stages = {}
    timeout_stage_started_ms = {}
    packages = {}
    playback_rows = {}
    total = collections.Counter()
    rejected = collections.Counter()
    with tempfile.TemporaryDirectory() as temp:
        for package in PACKAGES:
            report = Path(temp, package.replace("/", "-") + ".json")
            command = [runner, "scan", root / "src" / package, "--timeout", str(args.timeout), "--json", report]
            if args.playback:
                command.append("--playback")
            run = subprocess.run(command, env=env, stdout=subprocess.DEVNULL)
            if run.returncode not in (0, 1) or not report.exists():
                raise SystemExit(f"{package}: scan failed with exit {run.returncode}")
            rows = json.loads(report.read_text())
            if args.playback:
                playback_rows[package] = [row for row in rows if row["verdict"] == "sat"]
            timeouts[package] = [row["id"] for row in rows if row["verdict"] == "timeout"]
            timeout_stages[package] = {
                row["id"]: (row.get("error") or {}).get("stage", "solver")
                for row in rows if row["verdict"] == "timeout"
            }
            timeout_stage_started_ms[package] = {
                row["id"]: row["timeout_stage_started_ms"] for row in rows
                if row.get("timeout_stage_started_ms") is not None
            }
            counts = collections.Counter(functions=len(rows), lowered=0, with_obligations=0, with_reported_obligations=0,
                                         decided=0, conditional=0, sat=0)
            for row in rows:
                error = row.get("error")
                if error and row["id"] == str(root / "src" / package):
                    raise SystemExit(f"{package}: {error}")
                counts["lowered"] += bool(row.get("ir_hash"))
                reported = len(row["obligations"])
                counts["with_reported_obligations"] += reported > 0
                counts["with_obligations"] += row.get("generated_obligation_count", reported) > 0
                counts["decided"] += row.get("verdict") in ("sat", "unsat")
                counts["conditional"] += bool(row.get("conditional"))
                counts["sat"] += row.get("verdict") == "sat"
                if error:
                    reason = re.sub(r"^.*?\.(?:go|gno):\d+:\d+: ", "", error["message"])
                    rejected[error["stage"] + ": " + reason] += 1
            packages[package] = counts
            total.update(counts)
    try:
        playback = playback_summary(playback_rows) if args.playback else None
    except ValueError as err:
        raise SystemExit(str(err)) from err
    print(json.dumps(dict(go=subprocess.check_output(["go", "version"], text=True, env=env).strip(),
                          tools=tools, timeout_seconds=args.timeout, timeouts=timeouts, timeout_stages=timeout_stages, timeout_stage_started_ms=timeout_stage_started_ms, packages=packages, total=total, errors=rejected,
                          coverage_goals=coverage_goals(total), playback_confirmed=playback, classification=None), indent=2))


if __name__ == "__main__":
    main()
