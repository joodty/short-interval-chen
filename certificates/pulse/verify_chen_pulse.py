"""Check local source hashes and replay numerical runs. This does not compile Lean."""
from pathlib import Path
import hashlib
import os
import concurrent.futures
import re
import subprocess
import sys
import tempfile
import shutil

base = Path(__file__).resolve().parent


def check_sources():
    record = (base / 'Chen-20261214-Pulse-numbers.txt').read_text(encoding='utf-8-sig')
    names = {}
    for name, digest in re.findall(r'^([\w.-]+) +SHA256 +([0-9a-f]{64})$', record, re.M):
        if name in names or hashlib.sha256((base / name).read_bytes().replace(b'\r\n', b'\n')).hexdigest() != digest:
            raise ValueError(name)
        names[name] = digest
    expected = {p.name for p in base.glob('Chen-20261214-Pulse*.py')}
    expected.add('check_chen_pulse.py')
    if len(names) != 25 or set(names) != expected:
        raise ValueError('Missing or extra sources')
    print(f'{len(names)} executable source checksums matched.', flush=True)
    return record, names


def replay():
    record, sources = check_sources()
    runs = re.findall(r'^RUN ([\w.-]+\.py) *([0-9 ]*)\n(.*?)\nexit=0$', record, re.M | re.S)
    if len(runs) != 35 or {name for name, arg, out in runs} != set(sources):
        raise ValueError('Incomplete run log')
    extra = re.findall(r'^INPUT ([\w.-]+) SHA256 ([0-9a-f]{64})$', record, re.M)
    if len(extra) != 3:
        raise ValueError('Missing supporting scripts')
    for name, digest in extra:
        if hashlib.sha256((base / name).read_bytes().replace(b'\r\n', b'\n')).hexdigest() != digest:
            raise ValueError(name)
    with tempfile.TemporaryDirectory(prefix="chen-pulse-") as temp:
        for name in [*sources, *(n for n, _ in extra)]:
            shutil.copyfile(base / name, Path(temp)/name)
        def run(row):
            program, arg, expected = row
            args = [sys.executable, '-B', '-X', 'utf8', program] + arg.split()
            result = subprocess.run(args, cwd=temp, env=dict(os.environ, PYTHONHASHSEED='0'), capture_output=True, encoding='utf-8')
            if result.returncode or result.stderr or result.stdout.rstrip() != expected:
                raise ValueError((program, arg, result.returncode, result.stderr[-500:], result.stdout[-300:]))
            print('OK', program, arg, flush=True)
        with concurrent.futures.ThreadPoolExecutor(3) as pool:
            list(pool.map(run, runs))
        print(f'All {len(runs)} numerical transcripts matched.')


if __name__ == '__main__':
    replay()
