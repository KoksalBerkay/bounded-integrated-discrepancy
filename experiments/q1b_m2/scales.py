from pathlib import Path
import sys

import numpy as np

EXPERIMENTS = Path(__file__).resolve().parents[1]
def load(seed,n):
    if seed=='binary':
        idx=np.arange(n); p=np.zeros(n); f=.5
        while idx.max()>0: p+=f*(idx&1); idx>>=1; f/=2
        return p
    return np.loadtxt(EXPERIMENTS / f'q1bF_{seed}_17.points')[:n]
def V(x,h):
    x=(x+0.1234567891234567)%1.0
    """1/2 * int (W_h - n h)^2, W_h = sum (1-|x-x_i|/h)_+ , periodic, exact."""
    n=len(x)
    pos=np.concatenate([x-h,x,x+h])%1.0
    dsl=np.concatenate([np.full(n,1/h),np.full(n,-2/h),np.full(n,1/h)])
    o=np.argsort(pos,kind='stable'); pos=pos[o]; dsl=dsl[o]
    # value and slope at 0: W(0)=sum tau(0-x_i periodic)
    d=np.minimum(x%1,1-x%1); W0=np.sum(np.maximum(1-d/h,0))
    # slope just right of 0: +1/h for points with x_i in (0-h,0) i.e. W increasing toward them
    dd=(x%1)  # distance to the right
    s0=np.sum((dd>=0)&(dd<h))/h - np.sum((1-dd>0)&(1-dd<h))/h
    # careful at exact coincidences ignored (measure zero)
    xs=np.concatenate([[0.],pos,[1.]])
    slopes=s0+np.concatenate([[0.],np.cumsum(dsl)])
    L=np.diff(xs)
    Wl=W0+np.concatenate([[0.],np.cumsum(slopes[:-1]*L[:-1])])
    a=Wl-n*h; b=a+slopes*L
    I=np.sum(L*(a*a+a*b+b*b)/3)
    return I/2
def energy(x):
    x=np.sort(x%1); n=len(x); s=x.sum(); sq=(x*x).sum()
    ap=np.dot(2*np.arange(n)+1-n,x)
    return 2*(n*sq-s*s-ap)+n*n/6
if __name__=='__main__':
    x=load(sys.argv[1],int(sys.argv[2]))
    tot=sum(V(x,2.0**(-k-1)) for k in range(0,40))
    print('energy',energy(x),'sum scales',tot)

def phi(u):
    u=np.abs(u)
    return np.where(u<=1,2/3-u*u+u**3/2,np.where(u<=2,(2-u)**3/6,0.))
def Vpair(x,h):
    x=np.sort(x%1); n=len(x)
    ext=np.concatenate([x-1,x,x+1])
    tot=0.0
    lo=np.searchsorted(ext,x-2*h); hi=np.searchsorted(ext,x+2*h)
    for i in range(n):
        tot+=phi((ext[lo[i]:hi[i]]-x[i])/h).sum()
    return 0.5*(h*tot-(n*h)**2)
def Vauto(x,h):
    return Vpair(x,h) if len(x)*h<=32 else V(x,h)
