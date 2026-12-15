"""Reproduce the finite calculations in notes/attack using Python 3.9+."""
from pathlib import Path
from subprocess import run
import difflib
import sys


HERE = Path(__file__).resolve().parent
TOPICS = ["spectral","identity","adaptive","cubic","double","whole","primes","oscillation","direct","parity","distant","hyper","switch","joint","blocks","extra","quartet","balance","wall23","projection","bridge","gap","cross","distinct","variance","nearshift","twins","paired","spacing","threshold","five","thin"]


def collect():
    output = []
    for topic in TOPICS:
        path = HERE / (topic + "_check.py")
        proc = run([sys.executable, "-I", "-B", "-X", "utf8", str(path)],
                   cwd=HERE, check=True, stdout=-1, encoding="utf-8")
        output.append("=== " + path.name + " ===\n" + proc.stdout.rstrip() + "\n")
    return "\n".join(output)


def main():
    if sys.version_info < (3, 9) or not __debug__:
        raise SystemExit("Please run Python >=3.9 without -O.")
    actual = collect()
    expected = (HERE / "CHECKS.txt").read_text(encoding="utf-8")
    if expected != actual:
        sys.stdout.writelines(difflib.unified_diff(
            expected.splitlines(True), actual.splitlines(True),
            fromfile="CHECKS.txt", tofile="local results"))
        raise SystemExit("Unexpected output. Check the difference above.")
    print(actual, end="")
    print(f"PASS: {len(TOPICS)} finite checks. No analytic estimate or Lean theorem verified.")


if __name__ == "__main__":
    main()
