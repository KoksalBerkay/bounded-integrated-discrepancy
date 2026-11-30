"""Period-average tables, endpoint winner selection, and local grid statistics."""
from collections import defaultdict, Counter
import csv
import io
import json
from pathlib import Path
import subprocess
import sys
import time

import numpy as np

ROOT=Path(__file__).resolve().parent
csv.field_size_limit(5_000_000)
BARRIER=1/24
RESOLUTION=1e-8
P=(64,128,256,512,1024)
CLASSES=("random","near_binary","lattice","dyadic","rational","stress","reference")
OUT=[]


def rows(path):
    with (ROOT/path).open() as f:
        return list(csv.DictReader(f))


def timing(stem):
    a=(ROOT/(stem+".time")).read_text().splitlines()[0].split()
    assert a[0]=="n" and a[2]=="greedy" and a[4]=="wall"
    return int(a[1]),float(a[3]),float(a[5])


def load(power,partial=False):
    hist=[]
    for r in rows("lya3_manifest.csv"):
        tag=r["id"]
        stem="lya3_"+tag if power==16 else f"lya3_follow{power}_{tag}"
        if partial:
            path=ROOT/(stem+".time")
            if not path.exists() or not path.read_text().startswith("n "):
                continue
        n,g,t=timing(stem)
        assert n==2**power and t<600
        assert (ROOT/(stem+"_sequence.bin")).stat().st_size==n*8
        geom=defaultdict(list)
        m=int(r["m"])
        for d in rows(stem+"_geom.csv"):
            x={k:float(v) for k,v in d.items()}
            p=int(x["p"])
            assert max(32*p,m+p) <= x["n"] <= n
            geom[p].append(x)
        dense={int(d["p"]):{k:float(v) for k,v in d.items()} for d in rows(stem+"_max.csv")}
        assert all(dense[p]["rows"]==n-max(m,32*p)+1 for p in P)
        assert all(max(y["n"] for y in geom[p])==n for p in P)
        hist.append({"id":tag,"class":r["class"],"stem":stem,"m":m,"seed":json.loads(r["coordinates"]),
                     "source":r["source"],"N":n,"greedy":g,"wall":t,"geom":geom,"dense":dense})
    return hist


def coords(h,n=None):
    return np.fromfile(ROOT/(h["stem"]+"_sequence.bin"),dtype=np.float64,count=-1 if n is None else int(n))


def scalar_match(x):
    x=np.sort(x)
    q=1<<(len(x)-1).bit_length()
    u=(x-x[0])*q
    labels=np.rint(u).astype(int)
    distances=np.abs(u-labels)
    if max(distances)/q>1e-9:
        return False
    gaps=np.diff(np.r_[labels,q])
    if np.min(gaps)<1 or np.max(gaps)>2:
        return False
    bit=np.arange(q,dtype=np.int64)
    rev=np.zeros(q,dtype=np.int64)
    for _ in range(q.bit_length()-1):
        rev=(rev<<1)|(bit&1)
        bit=bit>>1
    target=bytes(np.diff(np.r_[np.flatnonzero(rev<len(x)),q]).astype(np.uint8))
    test=bytes(gaps.astype(np.uint8))
    return target in test+test[:-1] or target[::-1] in test+test[:-1]


def possible_at_limit(h):
    x=np.array(h["seed"])
    u=h["N"]*(x-x[0])
    return max(abs(u-np.rint(u)))/h["N"]<=1e-9


def pick(hist,deep,only_unmatched=False):
    options=[]
    for h in hist:
        if h["class"]=="reference":
            continue
        for p in P[2:] if deep else P:
            d=h["dense"][p]
            n=int(d["n_deep" if deep else "n_avg"])
            value=d["deep_avg_max" if deep else "avg_max"]
            if n:
                options.append((value,h,p,n))
    options.sort(key=lambda v:(-v[0],v[3],-v[2],v[1]["id"]))
    for value,h,p,n in options:
        match=scalar_match(coords(h,n))
        if not only_unmatched or not match:
            return value,h,p,n,match
    raise RuntimeError("no winner")


def pick_geom(hist,unmatched=False):
    return max(((x["avg"],h,p,int(x["n"]),bool(x["binary"])) for h in hist
               if h["class"]!="reference" for p in P[2:] for x in h["geom"][p]
               if x["n"]>=64*p and not (unmatched and x["binary"])),
               key=lambda y:(y[0],-y[3],y[1]["id"],y[2]))


def line(text=""):
    OUT.append(text)


def table(header,data):
    line("| "+" | ".join(header)+" |")
    line("| "+" | ".join("---" for _ in header)+" |")
    for r in data:
        line("| "+" | ".join(map(str,r))+" |")
    line()


def signed(v):
    if v is None:
        return "—"
    if abs(v)<=RESOLUTION:
        return "≈0"
    return f"{v*1000:+.6f}".rstrip("0").rstrip(".")


def fmt(v):
    return f"{v:.9g}"


def peak_grid(hist,p,depth=None,unmatched=False):
    return max((d["avg"] for h in hist for d in h["geom"][p]
                if (depth is None or depth[0]*p<=d["n"]<=depth[1]*p)
                and not (unmatched and d["binary"])),default=None)


def fmt_excess(x):
    return signed(None if x is None else x-BARRIER)


def p_head():
    return [f"1/{p}" for p in P]


def summarize(hist):
    groups={c:[h for h in hist if h["class"]==c] for c in CLASSES}
    line("## Period averages by history class")
    line()
    headers=["Class","Seeds",*[f"s={h}" for h in p_head()]]
    maxima=[]
    for c,a in groups.items():
        maxima.append([c,len(a),*[fmt_excess(peak_grid(a,p)) for p in P]])
    line("Geometric-grid maxima of `10³(Dbar − 1/24)`. Values within `1e-8` of the barrier are shown as ≈0.")
    line()
    table(headers,maxima)
    detailed=[]
    for c,a in groups.items():
        for p in P:
            d,h=max(((d,h) for h in a for d in h["geom"][p]),key=lambda u:u[0]["avg"])
            y=np.array([r["avg"] for k in a for r in k["geom"][p]])
            detailed.append([c,f"1/{p}",len(y),signed(d["avg"]-BARRIER),
                             f"{np.quantile(y,.99):.8f}",f"{y.mean():.8f}",fmt(d["n"]/p),
                             h["id"],int(d["n"])])
    table(["Class","s","Samples","Max excess × 10³","p99 Dbar","Mean Dbar","ns at max","History","n at max"],detailed)
    line("The percentiles and means pool geometric time samples within each class and scale. Each average uses all consecutive states in its period, starting after the seed. The geometric grid has 64 samples per octave, rounded to integer n, plus exact reference depths and endpoints.")
    line()
    line("### Every-step period maxima")
    line()
    line("Each rolling period was also scanned at every integer endpoint. These maxima use the same units as the geometric-grid table. A short burst can lie between two geometric samples, especially at the deepest observed ratios ns.")
    line()
    table(headers,[[c,len(a),*[signed(max(h["dense"][p]["avg_max"] for h in a)-BARRIER)
                     for p in P]] for c,a in groups.items()])
    line("### Endpoint binary matches")
    line()
    line("An endpoint is binary-matched if its circle configuration agrees up to rotation or reflection with the van der Corput prefix of the same size at absolute coordinate tolerance `1e-9`. The test uses the ordered cyclic gaps on the corresponding rotated dyadic grid. It describes the endpoint geometry of each period.")
    line()
    rows1=[]
    for c,a in groups.items():
        rights=[[x for p in P for x in h["geom"][p] if x["binary"]] for h in a]
        rows1.append([c,f"{sum(map(bool,rights))}/{len(a)}",
                      f"{sum(len(v) for v in rights)}/{sum(len(h['geom'][p]) for h in a for p in P)}",
                      *[fmt_excess(peak_grid(a,p,unmatched=True)) for p in P]])
    table(["Class","Histories with any match","Matched scale-time rows",*p_head()],rows1)
    line("The last five columns give maximum sampled excess after removing binary-matched endpoints, in units of `1e-3`.")
    line()
    line("## Pointwise fluctuations")
    line()
    line("These pointwise maxima use every integer n at depth at least 32. In contrast to the average, the pointwise scan can include the seed configuration itself if it has the required depth. Units are `10³(Delta_s − 1/24)`.")
    line()
    rows2=[[c,len(a),*[signed(max(h["dense"][p]["point_max"] for h in a)-BARRIER)
                           for p in P]] for c,a in groups.items()]
    table(headers,rows2)
    a=[h for h in hist if h["class"]!="reference"]
    point_rows = [[f"1/{p}",exc,exc*p,fixed,fixed*p]
           for p in P for exc in [max(0.,max(h["dense"][p]["point_max"] for h in a)-BARRIER)]
           for fixed in [max(0.,max(h["dense"][p]["point_fixed"] for h in a)-BARRIER)]]
    table(["s","Pooled positive pointwise excess","Excess / s",
           "Positive excess for 32 ≤ ns ≤ 64","Fixed-depth excess / s"],
          [[r[0],*[fmt(z) for z in r[1:]]] for r in point_rows])
    v=[r[1] for r in point_rows]
    pattern="decreases at every octave" if all(b<=a for a,b in zip(v,v[1:])) else "is nonmonotone"
    line(f"The pooled excess {pattern}. Its ratio to s ranges from {min(r[2] for r in point_rows):.3g} to {max(r[2] for r in point_rows):.3g}. Comparing the fixed-depth column controls the change in available depths across scales.")
    line()
    line()
    fit=[(1/p,r[1]) for p,r in zip(P,point_rows) if r[1]>RESOLUTION]
    if len(fit)>=2:
        xs,ys=np.log(np.asarray(fit)).T
        line(f"The descriptive log–log slope of that positive envelope is {np.polyfit(xs,ys,1)[0]:.3f}. Only five scales enter this check.")
        line()
    line("## Fixed-depth scale comparison")
    line()
    line("Maxima below pool only geometric endpoints with `48 ≤ ns ≤ 64`. The two stress seeds starting after this slab at s=1/64 are omitted at every scale to keep the history set fixed. Entries are signed excesses in units of `1e-3`.")
    line()
    fixed={c:[h for h in a if h["m"]+64<=48*64] for c,a in groups.items()}
    assert len(fixed["stress"])==4
    table(headers,[[c,len(a),*[fmt_excess(peak_grid(a,p,(48,64))) for p in P]]
                   for c,a in fixed.items()])
    line("At the common endpoint ns=64, max Dbar by class is")
    line()
    table(headers,[[c,len(a),*[f"{peak_grid(a,p,(64,64)):.8f}" for p in P]]
                   for c,a in fixed.items()])
    finest=[(c,peak_grid(a,P[-1],(48,64))) for c,a in fixed.items() if c!="reference"]
    w=max(finest,key=lambda q:q[1])
    least=min(finest,key=lambda q:q[1])
    line(f"At the finest scale in the fixed-depth slab, class maxima range from {least[1]:.8f} ({least[0]}) to {w[1]:.8f} ({w[0]}), a spread of {w[1]-least[1]:.6g}. The largest remains {BARRIER-w[1]:.6g} below the barrier. The observed scales do not resolve an asymptotic class-independent limit.")
    line()
    return maxima,fixed


def fitted_grid(x,q):
    phases=np.sort(np.remainder(x*q,1.))
    n=len(phases)
    j=np.arange(n)
    # Each cut unwraps the earlier fractional coordinates by adding one.
    mu=(np.sum(phases)+j)/n
    hi=np.r_[phases[-1],phases[:-1]+1.]
    lo=phases
    mu=np.minimum(np.maximum(mu,hi-.5),lo+.5)
    squares=(np.sum(phases**2)+j+2*np.r_[0,np.cumsum(phases[:-1])])/n
    mean=(np.sum(phases)+j)/n
    err=np.maximum(0,squares-2*mu*mean+mu**2)
    shift=mu[np.argmin(err)]%1
    return shift,np.abs(np.remainder(x*q-shift+.5,1.)-.5)


def grid_stats(x,n,p,history,q):
    metrics=[]
    groups=[(np.abs(x*q-np.rint(x*q)),"Unshifted dyadic"),
            (fitted_grid(x,q)[1],"Best rotated dyadic"),
            (fitted_grid(x,n)[1],"Best rotated uniform n-grid")]
    family=history["class"]
    m=history["m"] if family=="lattice" else (
        int(history["id"].rsplit("_",1)[1]) if family=="rational" else 0)
    if family=="stress" and "_lattice" in history["source"]:
        m=int(history["source"].split("_")[1].removeprefix("lattice"))
    if m:
        q_lattice=m
        while q_lattice<n:
            q_lattice*=2
        for g in (q_lattice//2,q_lattice):
            groups.append((fitted_grid(x,g)[1],f"Rotated spacing 1/{g} from seed denominator {m}"))
    for samples,name in groups:
        metrics.append([name,f"{np.median(samples):.6g}",f"{np.sqrt(np.mean(samples**2)):.6g}",
                        f"{np.quantile(samples,.95):.6g}",f"{max(samples):.6g}"])
    table(["Grid","Median","RMS","p95","Max"],metrics)
    phase,_=fitted_grid(x,q)
    near=np.rint(q*x-phase).astype(int)%q
    line(f"The rotated dyadic nearest-site assignment occupies {len(np.unique(near)):,} of {q:,} sites for {n:,} points.")
    line()
    occupancy=[]
    for cells in (p//2,p,p*2):
        floors=np.floor((x%1)*cells).astype(int)
        count=np.bincount(floors,minlength=cells)
        if len(Counter(count))>14:
            vals=sorted(Counter(count).items())
            summary=", ".join(f"{v}:{m}" for v,m in vals[:7])+" … "+", ".join(f"{v}:{m}" for v,m in vals[-3:])
        else:
            summary=", ".join(f"{v}:{m}" for v,m in sorted(Counter(count).items()))
        occupancy.append([f"1/{cells}",f"{count.mean():.5g}",int(count.min()),int(count.max()),
                          f"{count.std():.6g}",summary])
    table(["Cell width","Mean","Min","Max","Std","Occupancy histogram (points:cells)"],occupancy)
    g=n*np.diff(np.r_[np.sort(x),np.sort(x)[0]+1.])
    line("Nearest-neighbour gaps in units of the mean spacing, from min through p10, median, p90 and max, were " +
         ", ".join(f"{z:.6g}" for z in np.quantile(g,[0,.1,.5,.9,1]))+".")
    line()
    return metrics,occupancy


def direct(stem,checks):
    request="".join(f"{n} {p}\n" for n,p in checks)
    result=subprocess.run([ROOT/"lya3_verify",ROOT/(stem+"_sequence.bin")],
                          input=request,text=True,capture_output=True,check=True,timeout=240)
    return [{k:float(v) for k,v in d.items()} for d in csv.DictReader(io.StringIO(result.stdout))]


def classify_and_follow(hist,winner,extension_power):
    value,h,p,n,match=winner
    x=coords(h,n)
    q=1<<(n-1).bit_length()
    g=pick_geom(hist)
    gu=pick_geom(hist,True)
    print("geometric winner",g[1]["id"],g[2],g[3],g[0],g[4],flush=True)
    line("## Finest-scale winner and later octaves")
    line()
    line(f"The largest dense-period average at `s ≤ 1/256` and `ns ≥ 64`, excluding the singleton reference, was `{value:.11f}` for `{h['id']}` at `s=1/{p}`, `n={n}`, `ns={n/p:.8g}`. Binary-prefix match at the endpoint was {'yes' if match else 'no'}.")
    line()
    line(f"The corresponding geometric-grid winner was `{g[1]['id']}` at `s=1/{g[2]}`, `n={g[3]}`, with average `{g[0]:.11f}`.")
    if h["m"]<=48:
        line("Winner seed coordinates are `"+json.dumps(h["seed"],separators=(",",":"))+"`.")
    else:
        line(f"The winner is the original `{h['source']}` stress configuration with {h['m']:,} seed points. Its coordinates are in the seed manifest.")
    line()
    unmatched=pick(hist,True,True)
    line(f"The strongest dense candidate with an unmatched endpoint was `{unmatched[1]['id']}` at `s=1/{unmatched[2]}`, `n={unmatched[3]}`, with average `{unmatched[0]:.11f}`. This comparison checks one dense maximum per seed and scale. The strongest unmatched geometric sample was `{gu[1]['id']}` with average `{gu[0]:.11f}`.")
    line()
    line(f"Distances below are in units of each candidate grid spacing. The requested dyadic grid has denominator {q:,}.")
    line()
    grid_stats(x,n,p,h,q)
    structural=possible_at_limit(h)
    if not structural:
        line("The original seed itself has at least one pair offset incompatible with the dyadic grid at the panel’s finest endpoint tolerance.")
        line()
    with (ROOT/"lya3_winner_occupancy.csv").open("x") as raw:
        w=csv.writer(raw)
        w.writerow(["id","n","cells","cell","occupied"])
        for cells in (p//2,p,p*2):
            counts=np.bincount(np.floor((x%1)*cells).astype(int),minlength=cells)
            w.writerows([h["id"],n,cells,i,count] for i,count in enumerate(counts))
    ep=extension_power
    stem=h["stem"] if ep==17 else f"lya3_follow{ep}_{h['id']}"
    end,_,wall=timing(stem)
    checks=[(n*2**k,p) for k in range(4) if n*2**k<=end]
    checks += [(n*2**k,p*2**k) for k in range(1,4) if n*2**k<=end and p*2**k<=P[-1]]
    cache=ROOT/(stem+"_checkpoints.csv")
    if cache.exists():
        verified=[{k:float(v) for k,v in r.items()} for r in rows(cache.name)]
        if [(int(r["n"]),int(r["p"])) for r in verified]!=checks:
            verified=direct(stem,checks)
    else:
        verified=direct(stem,checks)
    assert abs(verified[0]["avg"]-value)<RESOLUTION
    line(f"Later checkpoints use direct tent integration at every state in each period. The selected continuation reached `n={end}` in {wall:.2f} s.")
    line()
    table(["n","s","ns","Dbar","Endpoint Delta","Max Delta in period","Dbar excess"],
          [[int(r["n"]),f"1/{int(r['p'])}",fmt(r["n"]/r["p"]),f"{r['avg']:.10f}",
            f"{r['delta']:.10f}",f"{r['period_point_max']:.10f}",f"{r['avg']-BARRIER:+.8g}"]
           for r in verified])
    follow=[r for r in rows(stem+"_geom.csv") if int(r["p"])==p]
    table(["n interval","Geometric samples","Max Dbar","Mean Dbar"],
          [[f"[{l},{u}{']' if u==end else ')'}",len(y),f"{max(y):.9f}",f"{np.mean(y):.9f}"]
           for k in range(4) for l,u in [(n*2**k,min(end,n*2**(k+1)))]
           if l<end for y in [[float(r["avg"]) for r in follow if l<=int(r["n"])<u or
                               (u==end and int(r["n"])==end)]] if y])
    print("verified",h["id"],"grid",q,"checkpoint",verified,flush=True)



def binary_control(hist):
    line("## Binary reference and period convention")
    line()
    result=subprocess.run([ROOT/"lya3_verify","canonical"],text=True,capture_output=True,
                          check=True,timeout=100)
    b=list(csv.DictReader(io.StringIO(result.stdout)))
    ref=next(h for h in hist if h["class"]=="reference")
    table(["s","Canonical bit reversal, full-period Dbar","Canonical pointwise max",
           "Exact greedy from {0}, largest sampled Dbar"],
          [[f"1/{r['p']}",f"{float(r['avg']):.10f}",f"{float(r['peak']):.10f}",
            f"{peak_grid([ref],int(r['p'])):.10f}"] for r in b])
    line("The canonical check uses one complete block of p consecutive bit-reversal phases. Previous complete p-point blocks are translated spacing-s lattices and contribute zero to both centered tent fields. Thus the canonical block gives the period average at every depth. This reference attains the barrier pointwise. Under the stipulated full-period averaging convention both reference averages stay near 1/32 in this experiment.")
    line()

def checks(hist):
    line("## Numerical checks and reproduction")
    line()
    max_err=max(h["dense"][p]["error"] for h in hist for p in P)
    max_overlap=0.
    choices=0
    overlap_seq=0
    for h in hist:
        base="lya3_"+h["id"]
        raw=coords(h)
        vb=np.fromfile(ROOT/(base+"_sequence.bin"),dtype=np.float64)
        assert np.array_equal(vb,raw[:len(vb)])
        overlap_seq+=len(vb)
        ref={(int(d["n"]),int(d["p"])):float(d["avg"]) for d in rows(base+"_geom.csv")}
        for p in P:
            for d in h["geom"][p]:
                t=(int(d["n"]),p)
                if t in ref:
                    max_overlap=max(max_overlap,abs(ref[t]-d["avg"]))
        if h["class"]=="stress":
            trace=next(r["previous_trace"] for r in rows("lya1b_manifest.csv") if r["id"]==h["source"])
            expect=[float(d["xnext"]) for d in rows(trace) if d["id"]==h["source"]]
            assert np.array_equal(expect,raw[h["m"]:h["m"]+len(expect)])
            choices+=len(expect)
    assert max_overlap<RESOLUTION
    line(f"The cubic insertion sums agreed with direct piecewise-linear detail checks to {max_err:.3g}. All {overlap_seq:,} saved base coordinates were preserved on continuation. Period averages on their common grid differed by at most {max_overlap:.3g}. The six stress prefixes reproduced all {choices:,} saved lya1 choices.")
    line()
    v,h,p,n,_=pick(hist,False)
    proved=direct(h["stem"],[(n,p)])[0]
    assert abs(proved["avg"]-v)<RESOLUTION
    line(f"The largest dense-period average over all requested classes and scales was {proved['avg']:.11f} at `{h['id']}`, `s=1/{p}`, `n={n}`, and `ns={n/p:.6g}`. This value was checked by direct integration over all {p} states of the period.")
    line()
    other=[]
    for name,p,n in (("rnd01",64,8192),("near3_e6",256,32768),
                     ("stress_128_eps2_near_binary_8131",512,32768),("binary",1024,65536)):
        h=next(a for a in hist if a["id"]==name)
        a=next(d for d in h["geom"][p] if d["n"]==n)
        b=direct(h["stem"],[(n,p)])[0]
        other.append(abs(a["avg"]-b["avg"]))
    assert max(other)<RESOLUTION
    line(f"Direct integration of all states in four additional test periods agreed to {max(other):.3g} with the rolling calculation.")
    line()
    line("The simulator is `lya3_trace.cpp` (C++17 `-O3`). It retains the lya1 greedy tie rule at `1e-9` absolute potential and uses the lya1 knot sweep as an independent check. `lya3_verify.cpp` recomputes period averages from original tent integrals. The seed and rollout scripts are `lya3_run.py` and `lya3_continue.py`. The driver fixes the random generator seed at 20261130. The manifest records all coordinates. Rational seeds include every coprime numerator for the five named denominators. The three dyadic examples are included verbatim. The ordinary singleton run is a separate reference.")
    line()
    line("All numerical runs used `nice -n 19`, with at most two single-threaded calculations concurrent and a 550-second timeout per rollout.")
    line()
    table(["Horizon/job","Histories","Median wall (s)","Max wall (s)"],
          [["Base 2^16",len(hist),f"{np.median([timing('lya3_'+h['id'])[2] for h in hist]):.2f}",
            f"{max(timing('lya3_'+h['id'])[2] for h in hist):.2f}"],
           ["Continue to 2^17",len(hist),f"{np.median([h['wall'] for h in hist]):.2f}",
            f"{max(h['wall'] for h in hist):.2f}"]])


def main():
    started=time.monotonic()
    mode=sys.argv[1]
    if mode=="binary":
        binary_control(load(int(sys.argv[2]),partial=True))
        print("\n".join(OUT))
        return
    if mode=="pick":
        power=int(sys.argv[2])
        hist=load(power,partial=len(sys.argv)>3)
        v,h,p,n,match=pick(hist,True)
        print("winner",h["id"],p,n,fmt(v),"binary",int(match),"histories",len(hist),flush=True)
        return
    hist=load(17)
    assert Counter(h["class"] for h in hist)==dict(zip(CLASSES,[30,8,7,3,28,6,1]))
    winner=pick(hist,True)
    line("# Empirical period-averaged detail by seed history")
    line()
    line("The six requested classes and the separate singleton reference were run by the same exact-greedy rule through n=131,072. Depth thresholds and maxima below are finite-horizon measurements.")
    line()
    summarize(hist)
    binary_control(hist)
    classify_and_follow(hist,winner,int(sys.argv[2]))
    checks(hist)
    line(f"Report generation and direct validation took {time.monotonic()-started:.2f} s.")
    with (ROOT/"lya3_report.md").open("x") as f:
        f.write("\n".join(OUT)+"\n")
    print("report done",time.monotonic()-started,flush=True)


if __name__=="__main__":
    main()
