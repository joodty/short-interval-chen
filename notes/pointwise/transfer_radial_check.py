"""Extra four-cycle real phase checks for transfer_band.md §7."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from transfer_band_check import F, U, scan, test


def compare(x,y,z,e,t,d):
    old,base,meta=test(x,y,z,e,t,d)
    effective,D,eta,c=meta
    S=3*t-U+100
    cubic = (
        effective<z-100 and effective>c+1501+100 and eta<128650 and 2*eta<S-100
        and 2*D+eta+100<F(S,2)
        and c>128750 and 4*D+100<c+128750-eta
        and 2*D+128850<z
    )
    return old, (base or cubic),meta


if __name__=='__main__':
    expected={409000:(81107,21598,0,29420,3120),410000:(94882,32955,275,47400,4930),411000:(109644,44465,2446,70100,9840)}
    scan(compare,expected)
