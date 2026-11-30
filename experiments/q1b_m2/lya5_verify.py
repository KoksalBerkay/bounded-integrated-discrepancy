"""Validate the ordered matcher by exact-arithmetic circle potentials."""
import csv
from fractions import Fraction
import itertools
import math
from pathlib import Path
import random
import subprocess
import time

ROOT=Path(__file__).resolve().parent


def candidates(q, labels):
    """All exact minimizing grid labels, computed from integer B2 scores."""
    n=len(labels)
    if n==0:
        return set(range(q))
    D=2*n*q
    pos=[2*n*x for x in labels]
    roots=[(2*sum(labels)-n*q+2*q*k)%D for k in range(n)]
    def score(y):
        return sum(d*(d-D) for x in pos if (d:=(y-x)%D) != 0)
    all_scores=[score(y) for y in roots]
    best=min(all_scores)
    return {y//(2*n) for y,v in zip(roots,all_scores) if v==best and y%(2*n)==0}


def order(q, labels):
    for i,k in enumerate(labels):
        if k not in candidates(q,labels[:i]):
            return False
    return True


def reference(x,H):
    if len(x)<2:
        return True
    q=1<<(len(x)-1).bit_length()
    origin=Fraction(x[0])
    delta=[q*(Fraction(y)-origin) for y in x]
    ranks=[round(a) for a in delta]
    residual=[a-k for a,k in zip(delta,ranks)]
    return (max(residual)-min(residual))*H < Fraction(q,2) and order(q,[k%q for k in ranks])


def run():
    start=time.monotonic()
    rng=random.Random(401665)
    cases=[]
    raw_grid_perms=0
    for q in (2,4,8):
        for seq in itertools.permutations(range(q)):
            cases.append((q,[v/q for v in seq],order(q,list(seq))))
            raw_grid_perms+=1
    for k in range(2,22):
        q=1<<(k-1).bit_length()
        for j in range(25):
            labels=[]
            for _ in range(k):
                labels.append(rng.choice(sorted(candidates(q,labels))))
            H=q*(1 if j%2 else 2)
            phase=rng.random()
            amplitude=.22 if j%3 else .4
            x=[(phase + v/q+rng.uniform(-amplitude,amplitude)/H)%1 for v in labels]
            cases.append((H,x,reference(x,H)))
            if j%4==0:
                a,b=rng.sample(range(k),2)
                x=x.copy()
                x[a],x[b]=x[b],x[a]
                cases.append((H,x,reference(x,H)))
    for H in (2,16,256,131072):
        for error in (-2.0**-38,0.,2.0**-38):
            x=[0.,.5+(.5+error)/H]
            cases.append((H,x,reference(x,H)))
    data="".join(f"{len(x)} {H} "+" ".join(map(repr,x))+"\n" for H,x,_ in cases)
    run=subprocess.run([ROOT/"lya5_scan","probe"],text=True,input=data,capture_output=True,
                       timeout=60,check=True)
    got=[int(a[0]) for a in csv.reader(run.stdout.splitlines())]
    assert len(got)==len(cases)
    assert all(g==0 or (g==1)==expected for g,(_,_,expected) in zip(got,cases))
    print(f"{len(cases)} ordered tests, including {raw_grid_perms} complete grid permutations, "
          f"{sum(g==0 for g in got)} guarded, zero decided mismatches.")
    print("wall",time.monotonic()-start)


if __name__=="__main__":
    run()
