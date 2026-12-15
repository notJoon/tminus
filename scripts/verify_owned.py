"""Run the default proof suites from a repository checkout."""

import json
import os
from pathlib import Path
import subprocess


def main():
    # Experiments and uint256 use external sources. The runner integration test
    # invokes the intentionally failing quotient diagnostics separately.
    files = subprocess.check_output([
        "git", "ls-files", "-z", "--", "*.spec.json", "*_tminus_test.go",
        ":(exclude)experiments/**", ":(exclude)testdata/uint256/**",
        ":(exclude)testdata/quotient/testdata/diagnostics/**",
    ])
    directories = {Path(os.fsdecode(name)).parent for name in files.split(b"\0") if name}
    ran = False
    for directory in sorted(directories):
        # A package containing only build-tagged harnesses can be inactive.
        inputs = subprocess.check_output([os.environ["TMINUS_LOWER"], "-discover", directory])
        if json.loads(inputs):
            print(f"Verifying {directory}", flush=True)
            subprocess.run(["target/debug/tminus", "test", directory], check=True)
            ran = True
    if not ran:
        raise SystemExit("No active repository proof suites found")


if __name__ == "__main__":
    main()
