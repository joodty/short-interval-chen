"""Run the nine local arithmetic checks and compare with the recorded outputs."""
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def run(name):
    result = subprocess.run([sys.executable, "-B", "-X", "utf8", name],
                            cwd=HERE, check=True, encoding="utf-8",
                            stdout=subprocess.PIPE)
    print(name, "passed", flush=True)
    return result.stdout


def compare(name, text):
    if text.strip() != (HERE/name).read_text(encoding="utf-8").strip():
        raise ValueError("Output differs from "+name+". Run the scripts separately to compare.")


if __name__ == "__main__":
    compare("RESULTS.txt", run("certificate.py")+run("composite.py"))
    tests = ("uniform_check.py", "separated_check.py", "boxes_check.py",
             "central_check.py", "trial_exterior.py", "trial_analytic.py",
             "detection_check.py")
    compare("CHECKS.txt", "".join("$ python "+f+"\n"+run(f).rstrip()+"\n\n" for f in tests))
    print("All nine outputs match. Finite checks only.")
