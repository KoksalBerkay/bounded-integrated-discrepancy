"""Summarize geometric samples of the Lean-indexed uncovered strip."""
import csv
import math
from pathlib import Path
import sys
import time

from lya5_run import KEYS

ROOT=Path(__file__).resolve().parent
CUTS=(0,2,4)
PAIR,DETAIL=1/9,1/24
EPS=.002
OUT=[]


def read(name):
    with (ROOT/name).open() as f:
        return list(csv.DictReader(f))


def line(text=""):
    OUT.append(text)


def table(header,rows):
    line("| "+" | ".join(header)+" |")
    line("| "+" | ".join("---" for _ in header)+" |")
    for row in rows:
        line("| "+" | ".join(map(str,row))+" |")
    line()


def load(keys):
    times={}
    data=[]
    for key in keys:
        state={int(r["n"]):{k:float(v) for k,v in r.items()}
               for r in read(f"lya5_{key}_states.csv")}
        assert max(state)==131072
        times[key]=state
        counts={}
        for row in read(f"lya5_{key}_bands.csv"):
            a={k:float(v) for k,v in row.items()}
            n,j=int(a["n"]),int(a["j"])
            b=state[n]
            J=n.bit_length()-1
            L=math.isqrt(J)
            H=int(b["H"])
            h=max(0,H.bit_length()-1)
            ps=max(0,J-2*L)//2
            u=min(ps,max(0,h-L)//2)
            assert b["depth"]==L and b["pairs"]==ps and b["u"]==u
            assert b["first_uncovered"]==L+2*u
            assert L+2*u<=j<=J-L and a["R_max"]==j-L-2*u
            assert a["relative"]==h-j
            assert a["depth_pair"]==math.ldexp(n,-j-1)
            assert a["depth_detail"]==math.ldexp(n,-j-2)
            assert abs(a["pair"]-a["Vj"]-a["Vj1"])<1e-15
            assert abs(a["detail"]-a["Vj1"]+a["Vj"]/4)<1e-15
            assert bool(a["lean_pair"])==((j-L)%2==0 and (j-L)//2<ps)
            data.append({**a,**b,"seed":key,"n":n,"j":j,"p_excess":a["pair"]-PAIR,
                         "d_excess":a["detail"]-DETAIL})
            counts[n]=counts.get(n,0)+1
        assert all(counts.get(n,0)==max(0,int(r["J"]-r["depth"]-r["first_uncovered"]+1))
                   for n,r in state.items())
    return times,data


def select(data,R,deep=False,strip=False,shared=False):
    group=[r for r in data if r["R_max"]>=R]
    p=[r for r in group if (not deep or r["depth_pair"]>=64)
       and (not strip or r["lean_pair"])]
    d=[r for r in group if not deep or r["depth_pair" if shared else "depth_detail"]>=64]
    return p,d


def maximum(data,key):
    return max(data,key=lambda r:(r[key],-r["n"],-r["j"]),default=None)


def peak_cell(r,key,include_seed=False):
    if r is None:
        return "—"
    dep="depth_pair" if key=="p_excess" else "depth_detail"
    prefix=f"{r['seed']} · " if include_seed else ""
    return (f"{prefix}{r[key]:+.8f} · {r['n']:,} · {r['j']} · "
            f"{int(r['H'])} · {int(r['relative']):+d} · {r[dep]:.4g}")


def report_matches(times):
    line("## Matched lengths")
    line()
    table(["Seed","Times","Median H","Max H","n at max H (first)","Final H","Times with u>0",
           "Max u","Largest accepted δ fit","Guarded higher candidates"],
          [[key,len(a),int(sorted(r["H"] for r in a)[len(a)//2]),int(max_h),
            next(n for n,r in times[key].items() if r["H"]==max_h),int(a[-1]["H"]),
            sum(r["u"]>0 for r in a),int(max(r["u"] for r in a)),
            f"{max(r['delta_fit'] for r in a):.7f}",int(sum(r["guarded"] for r in a))]
           for key in times for a in [list(times[key].values())] for max_h in [max(r["H"] for r in a)]])
    undecided=sum(r["H"]!=r["H_upper"] for a in times.values() for r in a.values())
    line(f"The floating-point guard left different lower and upper lengths at {undecided} sampled states. At H=0, the index offset uses Lean’s Nat.log 2 0 = 0.")
    line()


def report_max(data):
    line("## Maximum excess by seed and transition band")
    line()
    line("Cells list **excess · n · j · H · log₂H−j · ns**. Pair maxima use Lean's disjoint starts in the full-strip column and sliding starts in the depth column. Detail maxima use every allowed detail index. The depth is calculated at each quantity's own width.")
    line()
    table(["Seed","R","Pair, full strip","Detail, full strip","Pair, ns≥64","Detail, ns≥64"],
          [[key,R,*[peak_cell(maximum(a,k),k)
                    for a,k in ((p0,"p_excess"),(d0,"d_excess"),(p1,"p_excess"),(d1,"d_excess"))]]
           for key in KEYS for pool in [[r for r in data if r["seed"]==key]] for R in CUTS
           for p0,d0 in [select(pool,R,strip=True)] for p1,d1 in [select(pool,R,deep=True)]])
    line("## Pooled maxima and threshold exceedances")
    line()
    rows=[]
    for kind,deep,strip,shared in (
            ("Full strip, disjoint",False,True,False),
            ("Full strip, sliding",False,False,False),
            ("Depth ≥64, disjoint",True,True,False),
            ("Depth ≥64, sliding",True,False,False),
            ("Depth ≥64, coarser for both",True,False,True)):
        for R in CUTS:
            p,d=select(data,R,deep=deep,strip=strip,shared=shared)
            rows.append([kind,R,len(p),len(d),peak_cell(maximum(p,"p_excess"),"p_excess",True),
                         peak_cell(maximum(d,"d_excess"),"d_excess",True),
                         sum(r["p_excess"]>EPS for r in p),sum(r["d_excess"]>EPS for r in d)])
    table(["Scope","R","Pair rows","Detail rows","Largest pair excess","Largest detail excess",
           "Pair cases >0.002","Detail cases >0.002"],rows)
    return rows


def report_cases(data):
    line("Each case in the next table is a single seed/time/index. The list uses sliding pairs and the coarser depth cut for both energies, so it also contains every stricter-depth detail case. Rmax is the largest transition offset retaining the row. The column Lean pair identifies disjoint pair starts.")
    line()
    cases=[]
    for r in data:
        for k,key in (("pair","p_excess"),("detail","d_excess")):
            if r["depth_pair"]>=64 and r[key]>EPS:
                cases.append((k,r,key))
    with (ROOT/"lya5_exceedances.csv").open("x") as f:
        w=csv.writer(f)
        w.writerow(["seed","n","j","H","relative","kind","value","excess","ns_pair","ns_detail",
                    "lean_pair","R_max","retained_R","passes_own_depth"])
        for k,r,key in cases:
            w.writerow([r["seed"],r["n"],r["j"],int(r["H"]),int(r["relative"]),k,r[k],r[key],
                        r["depth_pair"],r["depth_detail"],int(r["lean_pair"]),int(r["R_max"]),
                        ";".join(str(R) for R in CUTS if r["R_max"]>=R),
                        r["depth_pair" if k=="pair" else "depth_detail"]>=64])
    if len(cases)<=30:
        table(["Kind","Seed","n","j","H","Value","Excess","ns pair","ns detail","Lean pair","Rmax"],
              [[k,r["seed"],r["n"],r["j"],int(r["H"]),f"{r[k]:.9f}",f"{r[key]:+.9f}",
                f"{r['depth_pair']:.6g}",f"{r['depth_detail']:.6g}",int(r["lean_pair"]),
                int(r["R_max"])] for k,r,key in cases])
    else:
        table(["Seed","Kind","Cases","n range","Lean j values","H values","Top excess"],
              [[seed,k,len(a),f"{min(r['n'] for r in a)}–{max(r['n'] for r in a)}",
                ", ".join(map(str,sorted({r["j"] for r in a}))),
                ", ".join(map(str,sorted({int(r["H"]) for r in a}))),
                f"{max(r[key] for r in a):+.8f}"]
               for seed in KEYS for k,key in (("pair","p_excess"),("detail","d_excess"))
               for a in [[r for kind,r,_ in cases if kind==k and r["seed"]==seed]] if a])
    line(f"The [complete case list](lya5_exceedances.csv) contains {len(cases):,} rows, with their energies and retained R values.")
    line()


def main():
    start=time.monotonic()
    if len(sys.argv)>1 and sys.argv[1]=="preview":
        keys=[k for k in KEYS if (ROOT/f"lya5_{k}.time").exists() and
              (ROOT/f"lya5_{k}.time").read_text().startswith("131072 points")]
        times,data=load(keys)
        for k,a in times.items():
            print(k,"times",len(a),"max H",max(r["H"] for r in a.values()),
                  "guarded",sum(r["guarded"] for r in a.values()))
        for R in CUTS:
            for kind,deep,strip in (("all",False,True),("deep sliding",True,False),
                                    ("deep disjoint",True,True)):
                p,d=select(data,R,deep=deep,strip=strip)
                print(R,kind,peak_cell(maximum(p,"p_excess"),"p_excess",True),
                      peak_cell(maximum(d,"d_excess"),"d_excess",True),
                      "cases",sum(r["p_excess"]>EPS for r in p),sum(r["d_excess"]>EPS for r in d))
        return
    times,data=load(KEYS)
    line("# Empirical matched lengths and uncovered peaks")
    line()
    line("The 11 requested seeds were rerun to total length 131,072 with the validated C++17 greedy solver and its absolute potential tie tolerance of 1e-9. Every insertion matched the corresponding saved LYA3 coordinate. The time grid has 128 samples per octave, rounded to n, plus seed starts, powers of two and their neighbours, and six previously identified peak times. Maxima and cases refer to this sampled grid.")
    line()
    line("### Matching and index conventions")
    line()
    line("The chronological order tested reverses Lean’s newest-first lists. At each power H allowed by m+H+n%H ≤ n, the completed block and final fragment have independent rotations and share the strict δ < 1/4 cap. For a block of length k, use a translated dyadic grid with denominator Q equal to the next power of two ≥ k. Relative to its oldest point, a feasible match uniquely rounds each difference to the Q-grid because the difference of its two fitting errors is strictly less than 1/(2H). Half the span of the rounded residuals, in H units, is the smallest possible scaled maximum error. The recursion tests chronological antipodal pairs and then their doubled first coordinates, retaining an unpaired last point. An even antipodal history projects to its doubled greedy history. A minimizer’s antipode is the unique next minimum. This checks every possible tie order. The numerical guard conservatively withholds borderline matches.")
    line()
    line("Write J=⌊log₂ n⌋, L=⌊√J⌋, a=⌊(J−2L)₊/2⌋, and u=min(a,⌊(log₂H−L)₊/2⌋). The detail strip uses L+2u+R ≤ j ≤ J−L. Here V_j uses width 2^−(j+1). Lean's detail at index j is V_{j+1}−V_j/4, with width 2^−(j+2). Lean pair starts additionally satisfy j=L+2i and i<a. Sliding pairs use every detail index and give a broader comparison. Pair and detail are measured separately.")
    line()
    report_matches(times)
    all_rows=report_max(data)
    report_cases(data)
    line("## Numerical checks and timings")
    line()
    for name in ("lya5_match_verify.time","lya5_band_verify.time"):
        line((ROOT/name).read_text().splitlines()[0])
    line()
    table(["Seed","Wall (s)","Geometric and anchor times"],
          [[key,next(x.split()[1] for x in (ROOT/f"lya5_{key}.time").read_text().splitlines()
                     if x.startswith("real ")),len(times[key])] for key in KEYS])
    line("Reproduce with C++17 -O3 using lya5_scan.cpp, lya5_run.py, lya5_verify.py, lya5_band_verify.py, and lya5_report.py. The measured bands and matching records are in lya5_*_bands.csv and lya5_*_states.csv. Numerical runs used nice -n 19 with one compute thread per job and at most two concurrent jobs.")
    line()
    line(f"Report generation took {time.monotonic()-start:.2f} s.")
    with (ROOT/"lya5_report.md").open("x") as f:
        f.write("\n".join(OUT)+"\n")
    for r in all_rows:
        print(*r,sep=" | ")


if __name__=="__main__":
    main()
