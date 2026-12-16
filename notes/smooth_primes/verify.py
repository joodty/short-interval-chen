# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""Run the finite computations in this directory using only the standard library."""
from pathlib import Path
import subprocess
import sys

CHECKS = (
    "local_check.py",
    "phase_check.py",
    "dispersion_check.py",
    "triple_check.py",
    "primes_check.py",
    "lattice_test.py",
    "dual_check.py",
    "shear_check.py",
)

if __name__ == "__main__":
    base = Path(__file__).resolve().parent
    for check in CHECKS:
        print(f"\n== {check} ==", flush=True)
        subprocess.run([sys.executable, "-B", "-X", "utf8", check], cwd=base, check=True)
    print(f"\nPassed {len(CHECKS)} scripts. No analytic or formal proof is certified by this run.")
