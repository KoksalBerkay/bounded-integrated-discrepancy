"""Independently compare the worst tent energies and small measured matches."""
import math
import time

import numpy as np

from scales import V
from lya5_report import ROOT, KEYS, CUTS, load, maximum, select
from lya5_verify import reference


def main():
    start=time.monotonic()
    times,data=load(KEYS)
    checks=set()
    for R in CUTS:
        for deep,strip in ((False,True),(True,False)):
            p,d=select(data,R,deep=deep,strip=strip)
            for r in (maximum(p,"p_excess"),maximum(d,"d_excess")):
                if r:
                    checks.add((r["seed"],r["n"],r["j"]))
    err=0.
    histories={key:np.fromfile(ROOT/f"lya3_follow17_{key}_sequence.bin") for key in KEYS}
    for key,n,j in checks:
        x=histories[key][:n]
        r=next(q for q in data if (q["seed"],q["n"],q["j"])==(key,n,j))
        err=max(err,abs(V(x,math.ldexp(1.,-j-1))-r["Vj"]),
                abs(V(x,math.ldexp(1.,-j-2))-r["Vj1"]))
    count=0
    for key,items in times.items():
        x=histories[key]
        for n,r in sorted(items.items(),reverse=True):
            H=int(r["H"])
            if 2<=H<=32 and (count<10 or n%3==0):
                rem=n%H
                assert reference(x[n-rem-H:n-rem],H)
                assert reference(x[n-rem:n],H)
                count+=1
    assert err<1e-9
    print(f"Independent scales.V checks at {len(checks)} maxima agreed to {err:.3g}; "
          f"exact integer-potential checks accepted {count} complete measured small matches.")
    print("wall",time.monotonic()-start)


if __name__=="__main__":
    main()
