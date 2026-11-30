"""Sweep the six reproducible random histories and three controls."""
import csv
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
KEYS=("rnd01","rnd02","rnd03","rnd04","rnd05","rnd06","golden","binary","near2_e6")


def seeds():
    csv.field_size_limit(5_000_000)
    with (ROOT/"lya3_manifest.csv").open() as f:
        x={r["id"]:json.loads(r["coordinates"]) for r in csv.DictReader(f)}
    x["golden"]=[0.,0.2718281828,0.6180339887]
    return {k:x[k] for k in KEYS}


def main():
    x=seeds()
    lo,hi=map(int,sys.argv[1:3])
    tag=sys.argv[3] if len(sys.argv)>3 else ""
    for key in KEYS[lo:hi]:
        request=f"{len(x[key])}\n"+" ".join(map(repr,x[key]))+"\n"
        with (ROOT/f"lya6_{tag}{key}.time").open("x") as timing:
            subprocess.run(["/usr/bin/time","-p","/usr/bin/timeout","530","./lya6_cells"+("_"+tag.rstrip("_") if tag else ""),
                            "lya6_"+tag+key,"binary" if key=="binary" else "greedy"],
                           input=request,text=True,cwd=ROOT,stdout=timing,stderr=timing,check=True)
        print(key,(ROOT/f"lya6_{tag}{key}.time").read_text().splitlines()[0],flush=True)


if __name__=="__main__":
    main()
