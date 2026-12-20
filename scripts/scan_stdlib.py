"""Measure the fixed Go standard-library calibration set. Emit one JSON report."""

import collections
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


PACKAGES = ("encoding/hex", "encoding/binary", "unicode/utf8", "container/list",
            "math/bits", "strconv", "encoding/base64", "bytes", "strings", "sort", "net/netip")


TIMEOUT_SECONDS = 5


def main():
    env = dict(os.environ, GOTOOLCHAIN="local")
    root = Path(subprocess.check_output(["go", "env", "GOROOT"], env=env, text=True).strip())
    packages = {}
    total = collections.Counter()
    rejected = collections.Counter()
    with tempfile.TemporaryDirectory() as temp:
        for package in PACKAGES:
            report = Path(temp, package.replace("/", "-") + ".json")
            run = subprocess.run([os.environ.get("TMINUS", "tminus"), "scan", root / "src" / package,
                                  "--timeout", str(TIMEOUT_SECONDS), "--json", report], env=env, stdout=subprocess.DEVNULL)
            if run.returncode not in (0, 1) or not report.exists():
                raise SystemExit(f"{package}: scan failed with exit {run.returncode}")
            rows = json.loads(report.read_text())
            counts = collections.Counter(functions=len(rows), lowered=0, with_obligations=0,
                                         decided=0, conditional=0, sat=0)
            for row in rows:
                error = row.get("error")
                if error and row["id"] == str(root / "src" / package):
                    raise SystemExit(f"{package}: {error}")
                counts["lowered"] += bool(row.get("ir_hash"))
                counts["with_obligations"] += bool(row.get("obligations"))
                counts["decided"] += row.get("verdict") in ("sat", "unsat")
                counts["conditional"] += bool(row.get("conditional"))
                counts["sat"] += row.get("verdict") == "sat"
                if error:
                    reason = re.sub(r"^.*?\.(?:go|gno):\d+:\d+: ", "", error["message"])
                    rejected[error["stage"] + ": " + reason] += 1
            packages[package] = counts
            total.update(counts)
    print(json.dumps(dict(go=subprocess.check_output(["go", "version"], text=True, env=env).strip(),
                          timeout_seconds=TIMEOUT_SECONDS, packages=packages, total=total, errors=rejected,
                          playback_confirmed=None, classification=None), indent=2))


if __name__ == "__main__":
    main()
