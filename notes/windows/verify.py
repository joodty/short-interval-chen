"""Re-run the integer checks from a local copy (Python 3.10 or later)."""
from pathlib import Path
import sys
import subprocess
root=Path(__file__).resolve().parent
files=('classical','wide-dual','adaptive','box','boxwide','far_box','far_square','pivot','rough','hybrid')
for name in files:
    print(name,flush=True)
    result=subprocess.run([sys.executable,'-B','-X','utf8',str(root/(name+'.py'))],cwd=root,stdout=subprocess.PIPE,check=True)
    data=result.stdout.decode('utf-8').replace('\r\n','\n')
    print(data.splitlines()[-1],flush=True)
    if '--write' in sys.argv:
        (root/(name+'.txt')).write_text(data,encoding='utf-8',newline='\n')
print('All finite checks passed. Analytic statements are not machine checked.')