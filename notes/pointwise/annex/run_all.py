"""Run finite checks. No network, third-party packages or generated data required."""
from pathlib import Path
import subprocess
import sys

if __name__ == "__main__":
    base = Path(__file__).resolve().parent
    checks = ("spacing", "thin", "test", "mass", "rough", "divisor", "repair", "fullmom")
    for name in checks:
        filename = name + "_check.py"
        print("==", filename, "==", flush=True)
        subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", str(base/filename)],
                       check=True, cwd=base, timeout=180)
    print("PASS: 8 finite check programs. No asymptotic or Lean verification.")
