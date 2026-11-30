"""Generate the seed manifest and run serial, independently timed C++ rollouts."""
import csv
import json
import math
from pathlib import Path
import random
import subprocess
import sys

csv.field_size_limit(5_000_000)
ROOT=Path(__file__).resolve().parent
MANIFEST=ROOT/"lya3_manifest.csv"


def seeds():
    rng=random.Random(20261130)
    for i in range(30):
        m=rng.randint(2,5)
        yield "random",f"rnd{i+1:02d}",[rng.random() for _ in range(m)],""
    for e in range(3,7):
        eps=10.**(-e)
        yield "near_binary",f"near3_e{e}",[0,.5,.25+eps],""
        yield "near_binary",f"near2_e{e}",[0,.5+eps],""
    for m in (3,5,6,7,12,24,48):
        yield "lattice",f"lattice{m}",[r/m for r in range(m)],""
    for j,x in enumerate(((0,.25),(0,.125,.5),(0,.375)),1):
        yield "dyadic",f"dyadic{j}",list(x),""
    for q in (3,5,7,9,11):
        for p in range(1,q):
            if math.gcd(p,q)==1:
                yield "rational",f"rat{p}_{q}",[0,p/q],""
    with (ROOT/"lya1b_manifest.csv").open() as f:
        for r in csv.DictReader(f):
            if r["stress"]!="1":
                continue
            path=ROOT/r["previous_trace"].replace("_trace.csv","_states.csv")
            with path.open() as snapshots:
                vals=next(x[1:] for x in csv.reader(snapshots) if x[0]==r["id"])
            yield "stress","stress_"+r["id"],list(map(float,vals)),r["id"]
    yield "reference","binary",[0.],""


def prepare():
    rows=[]
    with MANIFEST.open("x") as f:
        w=csv.writer(f)
        w.writerow(["class","id","m","source","coordinates"])
        for cls,key,x,source in seeds():
            w.writerow([cls,key,len(x),source,json.dumps(x,separators=(",",":"))])
            rows.append((cls,key))
    print(len(rows),"histories")


def run(key,x,limit,stem):
    request=str(len(x))+"\n"+" ".join(map(repr,x))+"\n"
    with (ROOT/(stem+".time")).open("x") as t:
        subprocess.run(["/usr/bin/time","-p","/usr/bin/timeout","550",
                        "./lya3_trace",str(limit),stem,"run"],cwd=ROOT,
                       input=request,text=True,stdout=t,stderr=t,check=True)
    print(key, (ROOT/(stem+".time")).read_text().splitlines()[0],flush=True)


def main():
    if sys.argv[1]=="prepare":
        prepare()
        return
    with MANIFEST.open() as f:
        rows=list(csv.DictReader(f))
    if sys.argv[1]=="extend":
        key=sys.argv[2]
        r=next(r for r in rows if r["id"]==key)
        power=int(sys.argv[3])
        run(key,json.loads(r["coordinates"]),2**power,f"lya3_follow{power}_{key}")
    else:
        start,stop=map(int,sys.argv[1:])
        for r in rows[start:stop]:
            run(r["id"],json.loads(r["coordinates"]),65536,"lya3_"+r["id"])


if __name__=="__main__":
    main()
