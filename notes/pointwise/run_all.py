"""Run the finite checks. No network. The NumPy dependency is listed in README.md."""
from collections import OrderedDict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

BASE = Path(__file__).resolve().parent
CASES = 'anchor_check.py anchor_witness.py larger_check.py layers_check.py leaf_check.py leaf_pair_check.py leaf_tilt_check.py margin_check.py positive_all_check.py positive_check.py positive_extension_check.py positive_far_check.py positive_insertion_check.py prefixes_check.py range_check.py transfer_band_check.py transfer_check.py transfer_clip_check.py transfer_cycle_check.py transfer_hankel_check.py transfer_hankel_field.py transfer_moving_check.py transfer_radial_check.py transfer_vdc_check.py triple_band.py triple_check.py triple_four.py triple_hidden.py triple_negative.py triple_projection.py triple_test_check.py triple_whole.py triple_wide.py'.split()

def run(name):
    command = [sys.executable, '-B', '-I', '-X', 'utf8', '-c',
               'import sys,runpy; sys.path.insert(0,"."); runpy.run_path(sys.argv[1],run_name="__main__")',
               name]
    if name == "triple_negative.py":
        command.append("--anchor")
    data = subprocess.run(command, cwd=BASE, capture_output=True, text=True,
                          encoding='utf8', timeout=600)
    if data.returncode or data.stderr:
        raise RuntimeError(name+'\n'+data.stdout+'\n'+data.stderr)
    return data.stdout.strip()

if __name__ == '__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        jobs = OrderedDict((n, pool.submit(run,n)) for n in CASES)
        for n,result in jobs.items():
            print('==',n,'==',flush=True)
            print(result.result(),flush=True)
    print('PASS',len(CASES),'finite checks. No verification of asymptotic estimates or Lean proof.')
