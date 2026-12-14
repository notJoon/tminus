"""Group adjacent cases with identical call setup in .spec.json files."""

import argparse
from itertools import groupby
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory


def unique_fields(pairs):
    fields = {}
    for key, value in pairs:
        if key in fields:
            raise ValueError(f"duplicate JSON field {key!r}")
        fields[key] = value
    return fields


def setup(case):
    if any(key != key.lower() and key.lower() in ("cases", "decls", "steps") for key in case):
        return None
    if "cases" in case or not case.get("steps"):
        return None
    return {key: case[key] for key in ("decls", "steps") if key in case}


def group_specs(specs):
    grouped = []
    for shared, run in groupby(specs, key=setup):
        cases = list(run)
        if shared is None or len(cases) == 1:
            grouped.extend(cases)
            continue
        children = [{k: v for k, v in case.items() if k not in shared} for case in cases]
        assert [{**shared, **child} for child in children] == cases
        grouped.append({**shared, "cases": children})
    return grouped


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path, help="spec file or directory to scan recursively")
    parser.add_argument("--dry-run", action="store_true", help="list files that would change")
    args = parser.parse_args()
    for arg in args.paths:
        for path in sorted(arg.rglob("*.spec.json")) if arg.is_dir() else [arg]:
            try:
                suite = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_fields)
                specs = suite["specs"]
                if not isinstance(specs, list) or not all(isinstance(case, dict) for case in specs):
                    raise ValueError("expected specs to be an array of objects")
                grouped = group_specs(specs)
                if len(grouped) == len(specs):
                    continue
                if not args.dry_run:
                    suite["specs"] = grouped
                    target = path.resolve()
                    with TemporaryDirectory(dir=target.parent) as tmp:
                        staged = Path(tmp) / target.name
                        staged.write_text(json.dumps(suite, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
                        shutil.copymode(target, staged)
                        staged.replace(target)
                print(path)
            except (OSError, ValueError, KeyError, TypeError) as err:
                parser.exit(1, f"{path}: {err}\n")


if __name__ == "__main__":
    main()
