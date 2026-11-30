"""Rerun the eleven specified histories with the original tie rule."""
import csv
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
KEYS = tuple(f"near{size}_e{e}" for e in range(3,7) for size in (2,3)) + (
    "lattice12", "lattice24", "lattice48")


def main():
    csv.field_size_limit(5_000_000)
    with (ROOT/"lya3_manifest.csv").open() as f:
        lookup = {r["id"]:json.loads(r["coordinates"]) for r in csv.DictReader(f)}
    lo,hi = map(int,sys.argv[1:])
    for key in KEYS[lo:hi]:
        x=lookup[key]
        data=f"{len(x)}\n"+" ".join(map(repr,x))+"\n"
        with (ROOT/f"lya5_{key}.time").open("x") as f:
            subprocess.run(["/usr/bin/time","-p","/usr/bin/timeout","540","./lya5_scan",
                            f"lya3_follow17_{key}_sequence.bin",f"lya5_{key}","128"],
                           text=True,input=data,cwd=ROOT,stdout=f,stderr=f,check=True)
        print(key,(ROOT/f"lya5_{key}.time").read_text().splitlines()[0],flush=True)


if __name__=="__main__":
    main()
