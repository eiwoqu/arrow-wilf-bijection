"""Reproduce finite implementation checks; finite checks are not a proof.

Run from any working directory. The default checks every permutation through
n=7, with optional --max-n in 0,...,9. Output is JSON on stdout only; historical
results are never overwritten. The independent reference is loaded as AST
function definitions so its historical enumeration driver is not executed.
"""
import argparse
import ast
import contextlib
import io
from itertools import permutations
import json
from pathlib import Path
import runpy
import subprocess
import sys


def check(max_n):
    directory = Path(__file__).resolve().parent
    implementation = directory / "fixed_point_transfer.py"
    reference = directory / "bridge_general_transfer_audit.py"

    import_output = io.StringIO()
    with contextlib.redirect_stdout(import_output):
        public = runpy.run_path(str(implementation),
                                run_name="fixed_point_transfer_import_check")
    assert import_output.getvalue() == "", "library import wrote to stdout"

    tree = ast.parse(reference.read_text(encoding="utf-8"))
    definitions = [node for node in tree.body if isinstance(node, ast.FunctionDef)]
    independent = {}
    exec(compile(ast.Module(body=definitions, type_ignores=[]), str(reference), "exec"),
         independent)

    rows = []
    for n in range(max_n + 1):
        count = 0
        for word in permutations(range(1, n + 1)):
            target = public["forward"](word)
            source = public["inverse"](word)
            assert target == independent["transfer"](word), ("forward", word)
            assert source == independent["untransfer"](word), ("inverse", word)
            assert public["inverse"](target) == word, ("inverse-forward", word)
            assert public["forward"](source) == word, ("forward-inverse", word)
            assert public["foata_fixed_points"](word) == tuple(independent["fixed"](word)), ("fixed", word)
            count += 1
        rows.append({"n": n, "permutations_checked": count,
                     "five_checks_per_permutation": "passed"})

    examples = []
    for word in ((3, 5, 1, 2, 6, 4), (2, 1, 4, 3), (2, 3, 4, 1), ()):
        target = public["forward"](word)
        examples.append({"input": word, "forward": target,
                         "inverse_of_forward": public["inverse"](target)})

    demonstrations = []
    for arguments in (["3", "5", "1", "2", "6", "4"],
                      ["--inverse", "4", "5", "6", "2", "3", "1"]):
        completed = subprocess.run([sys.executable, str(implementation), *arguments],
                                   capture_output=True, text=True, check=True)
        record = json.loads(completed.stdout)
        assert record["round_trip_passed"], ("CLI", arguments)
        demonstrations.append(record)

    total = sum(row["permutations_checked"] for row in rows)
    return {"status": "all checks passed", "max_n": max_n,
            "implementation": str(implementation), "independent_reference": str(reference),
            "reference_loading": "AST function definitions only; enumeration driver not executed",
            "import_stdout": import_output.getvalue(), "checks": rows,
            "total_permutations": total, "per_permutation_assertions": 5 * total,
            "examples": examples, "cli_demonstrations": demonstrations,
            "scope": "Finite implementation checks are not a mathematical proof. stdout only; no historical result file is written."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=7, choices=range(10),
                        metavar="0..9", help="maximum size (default: 7)")
    arguments = parser.parse_args()
    try:
        result = check(arguments.max_n)
    except Exception as error:
        print(json.dumps({"status": "failed", "error_type": type(error).__name__,
                          "error": str(error)}, indent=2))
        sys.exit(1)
    print(json.dumps(result, indent=2))
