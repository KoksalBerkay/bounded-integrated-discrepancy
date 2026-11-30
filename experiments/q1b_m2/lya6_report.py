"""Pooled cell-update regressions and residual correlation diagnostics."""
import csv
from pathlib import Path
import time

import numpy as np

from lya6_run import ROOT, KEYS, seeds
from scales import V

P=(128,256)
LAGS=((1,"P/4"),(4,"P"),(8,"2P"))
GROUPS={"generic":KEYS[:7],"binary":("binary",),"near-binary":("near2_e6",)}
TAG="wrapped_"
OUT=[]
FEATURES=("own","left1","right1","left2","right2","global_V")


def load(key,p):
    path=ROOT/f"lya6_{TAG}{key}_{p}.bin"
    a=np.fromfile(path).reshape(-1,1+8*p)
    assert len(a)==1+(65536-8192)//(p//4)
    return a[:,0],a[:,1:].reshape(-1,4,2,p)


def model_inputs(x,v,lag,anchor_stride):
    idx=np.arange(0,len(x)-lag,anchor_stride)
    u=x[idx]
    target=x[idx+lag]-u
    covariates=np.stack([u]+[np.roll(u,k,axis=-1) for k in (1,-1,2,-2)]+
                        [np.broadcast_to((v[idx]-v.mean())[:,None,None],u.shape)],axis=-1)
    return target,covariates


def design(x,v,lag,stride):
    target,cov=model_inputs(x,v,lag,stride)
    # Within-history centering fits a separate intercept for each seed.
    target=target-target.mean()
    cov-=cov.mean(axis=(0,1,2))
    return target,cov


def fit(sets,columns,threshold):
    cov,cross,yy,count=sets
    selected=list(columns)
    beta=np.zeros(6)
    if yy/count < threshold:
        return beta,0.
    C=cov[np.ix_(selected,selected)]
    s=np.sqrt(np.maximum(C.diagonal(),1e-40))
    beta[selected]=np.linalg.lstsq(C/s[:,None]/s[None,:],cross[selected]/s,rcond=1e-10)[0]/s
    mse=max(0.,(yy-2*(beta@cross)+beta@cov@beta)/count)
    return beta,mse


def moments(all_data,lag,stride):
    cov,cross,yy,count=np.zeros((6,6)),np.zeros(6),0.,0
    for v,x in all_data:
        y,a=design(x,v,lag,stride)
        X,flat=a.reshape(-1,6),y.reshape(-1)
        cov+=X.T@X
        cross+=X.T@flat
        yy+=flat@flat
        count+=len(flat)
    return cov,cross,yy,count


def partial(base,full):
    return (base-full)/base if base>1e-24 else float("nan")


def correlations(data,lag,beta,stride):
    p=data[0][1].shape[-1]
    power=np.zeros(p//2+1)
    cov=np.zeros(2)
    aa=np.zeros(2)
    bb=np.zeros(2)
    residual_squares=0.
    n=0
    for v,x in data:
        y,a=design(x,v,lag,stride)
        r=y-(a@beta)
        z=np.fft.rfft(r,axis=-1)
        power+=(abs(z)**2).sum(axis=(0,1))
        residual_squares+=float(np.sum(r*r))
        n+=r.size
        for j,k in enumerate((4//stride,8//stride)):
            head,tail=r[:-k],r[k:]
            cov[j]+=np.sum(head*tail)
            aa[j]+=np.sum(head*head)
            bb[j]+=np.sum(tail*tail)
    if residual_squares/n<1e-24:
        return [float("nan")]*5,float("nan"),0,0.
    cor=np.fft.irfft(power,n=p)
    cor/=cor[0]
    k=2+int(np.argmax(abs(cor[2:p//2+1])))
    return [*cor[[1,2,4]],*(cov/np.sqrt(aa*bb))],cor[k],k,residual_squares/n


def model(data,lag,stride=1,details=True):
    m=moments(data,lag,stride)
    yy,N=m[2:]
    if yy/N<1e-24:
        return dict(constant=True,obs=N,mean_variance=yy/N)
    beta_own,mse_own=fit(m,[0],1e-24)
    beta_local,mse_local=fit(m,[0,1,2,3,4],1e-24)
    beta_global,mse_base=fit(m,[0,5],1e-24)
    beta,mse=fit(m,range(6),1e-24)
    # A separate Laplacian fit is identifiable. In the full fit the nearest
    # neighbour mean and difference replace, rather than duplicate, the raw columns.
    assignment=np.zeros((6,2))
    assignment[0,:]=(1,-1)
    assignment[1,1]=assignment[2,1]=.5
    cov,cross,_,_=m
    A=assignment.T@cov@assignment
    rhs=assignment.T@cross
    ab=np.linalg.lstsq(A,rhs,rcond=1e-10)[0]
    mse_lap=max(0.,(yy-2*(ab@rhs)+ab@A@ab)/N)
    ans=dict(constant=False,obs=N,mean_variance=yy/N,lambda_own=-beta_own[0],
             assoc=beta,lap=ab,lap_full=float(beta[1]+beta[2]),
             own_lap_full=float(sum(beta[:3])),p_lap=partial(mse_own,mse_lap),
             p_neighbors=partial(mse_own,mse_local),p_neighbors_adj=partial(mse_base,mse),
             p_global_own=partial(mse_own,mse_base),p_global_adj=partial(mse_local,mse),
             r2=partial(yy/N,mse),var=mse,var_own=mse_own)
    if details:
        ac,tail,k,var=correlations(data,lag,beta,stride)
        assert abs(mse-var)<1e-12
        ans.update(ac=ac,tail=tail,tail_lag=k)
    return ans


def f(v):
    return "—" if not np.isfinite(v) else f"{v:.5g}"


def line(text=""):
    OUT.append(text)


def table(header,rows):
    line("| "+" | ".join(header)+" |")
    line("| "+" | ".join("---" for _ in header)+" |")
    for row in rows:
        line("| "+" | ".join(map(str,row))+" |")
    line()


def write_models(panel,tag):
    with (ROOT/f"lya6_{tag}.csv").open("x") as fobj:
        w=csv.writer(fobj)
        w.writerow(["group","p","state","lag","observations","target_var","constant",
                    "lambda_own","beta_own","beta_left1","beta_right1","beta_left2","beta_right2",
                    "beta_V","lap_only_own","lap_only_coef","lap_full_coef","lap_full_own",
                    "partial_lap","partial_neighbors","partial_neighbors_given_V","partial_V",
                    "partial_V_given_neighbors","r2","residual_var","own_residual_var",
                    "rho_s1","rho_s2","rho_s4","rho_t1","rho_t2","tail","tail_lag"])
        for key,d in panel.items():
            if d["constant"]:
                w.writerow([*key,d["obs"],d["mean_variance"],True])
                continue
            w.writerow([*key,d["obs"],d["mean_variance"],False,d["lambda_own"],*d["assoc"],
                        *d["lap"],d["lap_full"],d["own_lap_full"],*[d[k] for k in
                        ("p_lap","p_neighbors","p_neighbors_adj","p_global_own","p_global_adj",
                         "r2","var","var_own")],*d.get("ac",[]),d.get("tail"),d.get("tail_lag")])


def validate():
    err_c,err_d,err_v=0.,0.,0.
    checked=0
    for key in KEYS:
        x=np.fromfile(ROOT/f"lya6_{TAG}{key}_sequence.bin")
        assert len(x)==65536
        if key not in ("golden","binary"):
            expected=np.fromfile(ROOT/f"lya3_follow17_{key}_sequence.bin",count=len(x))
            assert np.array_equal(x,expected)
            checked+=len(x)
        for p in P:
            v,a=load(key,p)
            err_c=max(err_c,float(np.max(abs(a[:,:,0,:].mean(axis=-1)))))
            err_d=max(err_d,float(np.max(abs(a[:,:,1,:].mean(axis=-1)))))
            for n in (8192,8192+p//4,32768,65536):
                i=(n-8192)//(p//4)
                err_v=max(err_v,abs(V(x[:n],1./p)-v[i]))
                for phase in (0,3):
                    shift=phase/4
                    k=np.array([0,1,17,p-2,p-1])
                    z=(k+.5+shift)/p
                    distances=np.abs(np.remainder(x[:n]-z[:,None]+.5,1.)-.5)
                    exact=np.maximum(0.,1-p*distances).sum(axis=1)-n/p
                    c=a[i,phase,0,k]
                    err_c=max(err_c,float(np.max(abs(exact-c))))
                    ref=np.bincount(np.floor(x[:n]*p-shift).astype(int)%p,minlength=p)-n/p
                    err_d=max(err_d,float(np.max(abs(ref-a[i,phase,1,:]))))
    assert err_c<1e-8 and err_v<1e-8 and err_d==0
    return err_c,err_d,err_v,checked


def report_tables(full,state,title):
    line("## "+title)
    line()
    keys=[(g,p,state,name) for g in GROUPS for p in P for _,name in LAGS]
    def base(key):
        return [key[0],f"1/{key[1]}",key[3]]
    def vals(d,keys):
        return [f(d[k]) for k in keys]
    table(["Cohort","s","Lag","λ own","Full own","Left 1","Right 1","Left 2","Right 2","V_s",
           "Lap-only coeff.","Lap-only partial R²"],
          [[*base(k),*[f(d["lambda_own"]),*map(f,d["assoc"]),f(d["lap"][1]),f(d["p_lap"])]]
           if not d["constant"] else [*base(k),*["—"]*9]
           for k in keys for d in [full[k]]])
    table(["Cohort","s","Lag","R² full","Neighbour partial R²","Neighbour partial R² given V",
           "V partial R² given neighbours","Residual var.","Space ρ₁","ρ₂","ρ₄",
           "Time ρP","ρ2P","Largest abs(ρ) at lag ≥2"],
          [[*base(k),*vals(d,("r2","p_neighbors","p_neighbors_adj","p_global_adj","var")),
            *map(f,d["ac"]),f"{f(d['tail'])} @ {d['tail_lag']}"]
           if not d["constant"] else [*base(k),*["—"]*4,"0",*["—"]*6]
           for k in keys for d in [full[k]]])


def main():
    start=time.monotonic()
    errors=validate()
    raw={(key,p):load(key,p) for key in KEYS for p in P}
    full,aligned,by_seed={},{},{}
    for p in P:
        for g,keys in GROUPS.items():
            for k,st in enumerate(("c","d")):
                datasets={key:(v,a[:,:,k,:]) for key in keys for v,a in [raw[key,p]]}
                for lag,name in LAGS:
                    full[g,p,st,name]=model(list(datasets.values()),lag)
                    aligned[g,p,st,name]=model(list(datasets.values()),lag,4)
                    if g=="generic":
                        for key,d in datasets.items():
                            by_seed[key,p,st,name]=model([d],lag)
    write_models(full,"models")
    write_models(aligned,"aligned")
    write_models(by_seed,"by_seed")
    line("# Empirical cell-state regressions for B2 greedy")
    line()
    line("The panel contains six random 2–4 point seeds from the reproducible LYA3 draw, the specified three-point seed, the canonical bit-reversal orbit, and the seed {0, 0.500001}. Every trajectory reaches n=65,536. States span [8192,65536], with four spatial shifts 0, s/4, s/2, 3s/4. The primary fit pools four staggered period grids with starting times offset by 0, P/4, P/2, and 3P/4. Each grid samples every P steps. The aligned check uses only the first grid. All lagged endpoints lie in the stated interval.")
    line()
    line("Models fit Δc or Δd with a separate intercept per history. The full model includes the own state, both neighbours at each of distances 1 and 2, and the trajectory-centered V_s. Raw and centered V_s are equivalent with these intercepts. The discrete Laplacian is an exact linear combination of the own and first two neighbour columns. The Lap-only fit adds it to the own state, while the full model uses the identifiable raw neighbour basis. Its equivalent Laplacian coefficient is β_left1 + β_right1, recorded in the CSV. Partial R² is the reduction in residual variance divided by the smaller model’s residual variance.")
    line()
    line("Both cell states sum to zero at each time and phase, as do their increments. The global V_s regressor is common to every cell, so its additive coefficient is zero in exact arithmetic on this balanced panel. Dependence on V_s through interactions with the local state is outside this fit.")
    line()
    line("Spatial residual correlations are pooled on the periodic cell grid, through lag M/2. Temporal correlations compare the same phase and cell at lags P and 2P. The correlations use the full-model residuals and no per-time spatial recentering. Pooled observations share trajectory, cell, or time information. The seed ranges below describe variability across histories.")
    line()
    report_tables(full,"c","Tent-weighted state c")
    report_tables(full,"d","Plain count deviation d")
    line("## Generic tent-state sensitivity")
    line()
    table(["s","Lag","λ across seeds","Neighbour partial R² across seeds",
           "Largest abs(residual ρ) at lag ≥2 in any seed","Aligned λ","Aligned neighbour partial R²",
           "Aligned space ρ₁ / ρ₂ / ρ₄"],
          [[f"1/{p}",name,*[f"{f(min(x))} to {f(max(x))}" for x in
             ([r["lambda_own"] for r in a],[r["p_neighbors"] for r in a])],
            f(max(abs(r["tail"]) for r in a)),f(d["lambda_own"]),f(d["p_neighbors"]),
            " / ".join(map(f,d["ac"][:3]))]
           for p in P for _,name in LAGS
           for a in [[by_seed[key,p,"c",name] for key in GROUPS["generic"]]]
           for d in [aligned["generic",p,"c",name]]])
    all_good=[]
    for p in P:
        for _,name in LAGS:
            a=full["generic",p,"c",name]
            worst=sum(abs(by_seed[key,p,"c",name]["tail"])>=.05 for key in GROUPS["generic"])
            all_good.append([f"1/{p}",name,"yes" if abs(a["tail"])<.05 else "no",worst])
    table(["s","Lag","Pooled abs(ρ) < 0.05 at all lags ≥2","Histories breaching 0.05"],all_good)
    line("A coefficient λ near one for Δc is equivalent to a coefficient near zero for the future state given its current own state. Residual correlations characterize linear dependence. The same residual covariance is compatible with different joint distributions.")
    line()
    line("The canonical orbit repeats the scalar V_s after P. At multiples of P both cell deviations vanish. At the staggered times the cell patterns can move between labeled cells, so the P and 2P targets vary. The binary and near-binary residuals show strong spatial recurrence at lag four, even after the neighbour fit.")
    line()
    line("## Reproduction and validation")
    line()
    table(["History","Seed","Wall (s)"],[[key,str(x),next(s.split()[1] for s in
          (ROOT/f"lya6_{TAG}{key}.time").read_text().splitlines() if s.startswith("real "))]
          for key,x in seeds().items()])
    line(f"The independent centre-field checks agreed to {errors[0]:.3g}, count checks to {errors[1]:.3g}, and scales.V checks to {errors[2]:.3g}. The reruns reproduced {errors[3]:,} saved LYA3 coordinates exactly.")
    line()
    line("Build lya6_cells.cpp with C++17 -O3 as lya6_cells_wrapped, then run lya6_run.py with the wrapped_ tag. The raw binary layout is one V value followed by four pairs of c and d arrays, each of length M. The pooled, aligned and per-seed regressions are in lya6_models.csv, lya6_aligned.csv and lya6_by_seed.csv. Measurements used nice -n 19, with no more than two concurrent single-threaded jobs.")
    line()
    line("The initial pilot had an unwrapped last centre at shift 3s/4. The reported measurements use the fresh wrapped runs, which passed the direct modulo-circle checks.")
    line()
    line(f"Analysis and validation wall time was {time.monotonic()-start:.2f} s.")
    with (ROOT/"lya6_report.md").open("x") as out:
        out.write("\n".join(OUT)+"\n")
    for p in P:
        for _,name in LAGS:
            m=full["generic",p,"c",name]
            print(p,name,f(m["lambda_own"]),f(m["p_neighbors"]),m["ac"],m["tail"],m["tail_lag"])


if __name__=="__main__":
    main()
