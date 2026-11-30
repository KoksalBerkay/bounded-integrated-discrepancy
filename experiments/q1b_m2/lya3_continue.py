"""Continue saved point sequences, preserving every insertion through the base horizon."""
import csv
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
csv.field_size_limit(5_000_000)


def main():
    with (ROOT/"lya3_manifest.csv").open() as f:
        rows=list(csv.DictReader(f))
    start,stop,power=map(int,sys.argv[1:4])
    ids=sys.argv[4:]
    limit=2**power
    if ids and ids[0]=="--end":
        limit=int(ids[1])
        ids=ids[2:]
    assert 65536<=limit<=2**power
    for r in rows[start:stop]:
        key=r["id"]
        if ids and key not in ids:
            continue
        stem=f"lya3_follow{power}_{key}"
        source=f"lya3_{key}_sequence.bin" if power==17 else f"lya3_follow17_{key}_sequence.bin"
        x=json.loads(r["coordinates"])
        request=f"{len(x)}\n"+" ".join(map(repr,x))+"\n"
        with (ROOT/(stem+".time")).open("x") as timing:
            subprocess.run(["/usr/bin/time","-p","/usr/bin/timeout","550","./lya3_continue",
                        str(limit),stem,"extend",source],cwd=ROOT,text=True,input=request,
                        stdout=timing,stderr=timing,check=True)
        print(key,(ROOT/(stem+".time")).read_text().splitlines()[0],flush=True)


if __name__=="__main__":
    main()
