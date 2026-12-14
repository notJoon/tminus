"""Regenerate manifest suites and write the combined Markdown report."""

import json
import os
from pathlib import Path
import subprocess
import tempfile


def configured(key, default=None):
    # Source checkouts are machine specific, so they come from the environment
    # (for example mise.local.toml) instead of defaults in the repository.
    value = os.environ.get(key, default)
    if value is None:
        raise SystemExit(f"set {key}")
    return Path(value).resolve()


def require(path, directory=False):
    if not (path.is_dir() if directory else path.is_file()):
        raise SystemExit(f"missing {'directory' if directory else 'file'}: {path}")
    return path


def main():
    baseline = configured("BASELINE_DIR", "go2smt-baseline")
    compiler = configured("COMPILER_DIR")
    specs = configured("SPEC_DIR", compiler / "specs")
    sources = {
        "compiler": compiler,
        "pr6608": configured("PR6608_DIR"),
        "bptree": configured("BPTREE_DIR"),
    }
    manifest = json.loads(require(require(baseline, True) / "manifest.json").read_text())
    out = Path("target/migrate")
    out.mkdir(parents=True, exist_ok=True)
    binaries = Path(os.environ.get("CARGO_TARGET_DIR", "target")) / "debug"
    subprocess.run(["go", "build", "-o", out / "tminus-lower", "./cmd/tminus-lower"], check=True)
    subprocess.run(["cargo", "build", "--offline", "-p", "runner", "--bins"], check=True)
    compare = [binaries / "tminus-compare", baseline]
    workdir = Path(tempfile.mkdtemp(prefix="run-", dir=out))
    for suite in manifest["suites"]:
        name, source = suite["name"], suite["source"]
        root = require(sources[source], True)
        require(root / suite["package"], True)
        spec = require(baseline / suite["spec"] if source == "compiler"
                       else specs / Path(suite["spec"]).name)
        for filename in json.loads(spec.read_text()).get("files", []):
            require(root / suite["package"] / filename)
        expected = json.loads(require(baseline / name / "results.json").read_text())
        if len(expected) != suite["count"]:
            raise SystemExit(f"{name}: baseline count differs from manifest")
        work = workdir / name
        subprocess.run([out / "tminus-lower", "-keep-going", "-spec", spec, "-out", work],
                       env={**os.environ, "GNO_DIR": str(root)}, check=True)
        programs = sorted(work.glob("*.program.json"))
        results = work / "verify.json"
        if programs:
            run = subprocess.run([binaries / "tminus", "--json", results, *programs])
            if run.returncode not in (0, 1) or not results.exists():
                run.check_returncode()
                raise SystemExit(f"{name}: missing verifier output")
            failed = [row["id"] for row in json.loads(results.read_text())
                      if (row.get("error") or {}).get("stage") == "input"]
            if failed:
                raise SystemExit(f"{name}: verifier could not load {', '.join(failed)}")
        else:
            results.write_text("[]\n")
        compare.extend([name, work / "status.json", results])
    report = subprocess.check_output(compare)
    pending = workdir / "report.md"
    pending.write_bytes(report)
    pending.replace(out / "report.md")
    print(f"Artifacts: {workdir}")
    print(out / "report.md")


if __name__ == "__main__":
    main()
