"""Check that known-correct specs detect each independent change to their fixture."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MUTATIONS = {
    "structs": [
        ("structs.go", "return c.Op", "return c.Op + 1"),
        ("structs.go", "return b[0]", "return b[1]"),
    ],
    "controlflow": [
        ("controlflow.go", "if x < 0 {", "if x > 0 {"),
        ("controlflow.go", "return x + 3", "return x - 3"),
    ],
}


def verify(spec, report):
    result = subprocess.run(
        ["cargo", "run", "--quiet", "-p", "runner", "--bin", "tminus", "--",
         "--json", report, spec], cwd=ROOT, stdout=subprocess.PIPE, text=True,
    )
    if result.returncode not in (0, 1) or not report.exists():
        raise SystemExit(result.stdout or "verification failed")
    rows = json.loads(report.read_text())
    report.unlink()
    if not rows or any(r["verdict"] not in ("sat", "unsat") for r in rows):
        raise SystemExit(result.stdout)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=MUTATIONS)
    suite = parser.parse_args().suite
    original = ROOT / "testdata" / suite / f"{suite}.spec.json"
    data = json.loads(original.read_text())
    source = original.parent / data["package_dir"]
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for path in source.glob("*.go"):
            shutil.copy(path, work)
        shutil.copy(ROOT / "go.mod", work)
        data["package_dir"] = "."
        spec = work / original.name
        spec.write_text(json.dumps(data))
        report = work / "report.json"
        baseline = verify(spec, report)
        if any(row["verdict"] != row["expect"] for row in baseline):
            raise SystemExit("baseline suite failed")
        correct = {r["id"] for r in baseline if r["id"].endswith("_correct") and r["verdict"] == "unsat"}
        survivors = 0
        for filename, old, new in MUTATIONS[suite]:
            path = work / filename
            text = path.read_text()
            if text.count(old) != 1:
                raise SystemExit(f"{filename}: mutation requires one occurrence of {old!r}")
            path.write_text(text.replace(old, new))
            rows = verify(spec, report)
            killed = [r["id"] for r in rows if r["id"] in correct and r["verdict"] == "sat"]
            path.write_text(text)
            print(f"{filename}: {old} -> {new}: {', '.join(killed) or 'SURVIVED'}")
            survivors += not killed
        print(f"{survivors} survivors / {len(MUTATIONS[suite])} mutations")
        return bool(survivors)


if __name__ == "__main__":
    raise SystemExit(main())
