"""Characterize the geometric-grid winner separately from the dense-grid winner."""
import time

from lya3_analysis import (ROOT, OUT, coords, direct, grid_stats, line, load,
                           pick_geom, table, BARRIER)


def main():
    start=time.monotonic()
    hist=load(17)
    value,h,p,n,match=pick_geom(hist)
    x=coords(h,n)
    q=1<<(n-1).bit_length()
    line("# Empirical configuration of the geometric-grid winner")
    line()
    line("This accompanies the [history-class report](lya3_report.md). A separate dense scan has its own winner.")
    line()
    line(f"The geometric-grid leader among the requested histories at `s ≤ 1/256` and `ns ≥ 64` was `{h['id']}`, starting from `{{r/{h['m']}}}` for `r=0,…,{h['m']-1}`. At `s=1/{p}` and `n={n}` it reached `Dbar={value:.11f}` and `ns={n/p:.8g}`. The endpoint binary-prefix match was {'yes' if match else 'no'}.")
    line()
    line(f"Grid distances use units of the corresponding spacing. The requested dyadic grid has denominator {q:,}.")
    line()
    grid_stats(x,n,p,h,q)
    nmax=h["N"]
    checks=[(n*2**k,p) for k in range(4) if n*2**k<=nmax]
    checks += [(n*2**k,p*2**k) for k in range(1,4) if n*2**k<=nmax and p*2**k<=1024]
    verified=direct(h["stem"],checks)
    assert abs(verified[0]["avg"]-value)<1e-8
    table(["n","s","ns","Direct Dbar","Dbar excess"],
          [[int(r["n"]),f"1/{int(r['p'])}",f"{r['n']/r['p']:.8g}",f"{r['avg']:.10f}",
            f"{r['avg']-BARRIER:+.9f}"] for r in verified])
    line(f"Direct validation and report generation took {time.monotonic()-start:.2f} s at nice level 19 with one compute thread.")
    with (ROOT/"lya3_geometric_winner.md").open("x") as f:
        f.write("\n".join(OUT)+"\n")


if __name__=="__main__":
    main()
