# T2 as spatial mixing: local energy density e_k = mean over phases of f_k^2 / 2 at lattice cells k (scale s).  Correlation of e_k and e_{k+r}
# across cells, pooled over times, as a function of r; and Var(V_s) against the independent-cell prediction Var(e)/M.  Empirical.
import numpy as np
from scale_lyapunov_checks import greedy_points
G = 1 << 15
def Ffield(p, h):
    c = np.bincount((np.floor(p*G).astype(int)) % G, minlength=G).astype(float)
    k = np.fft.rfftfreq(G, 1/G); T = h*np.sinc(k*h)**2
    return G*np.fft.irfft(np.fft.rfft(c)*T, G) - len(p)*h
if __name__ == '__main__':
    for name, seed in (('binary', [0.0]), ('two', [0.0, 0.3141592653589793]), ('three', [0.0, 0.2718281828, 0.6180339887]), ('m12', list(np.arange(12)/12))):
        p = greedy_points(seed, 32768)
        for s in (1/128, 1/256):
            M = round(1/s); step = G//M; rs = (1, 2, 4, 8, 16, 32)
            acc = {r: [] for r in rs}; Vs = []; Ve = []
            for n in range(8192, 32769, 211):
                F = Ffield(p[:n], s); e = 0.5*(F.reshape(M, step)**2).mean(1)
                ec = e - e.mean(); v = ec.var()
                for r in rs: acc[r].append(np.mean(ec*np.roll(ec, -r))/v)
                Vs.append(e.mean()); Ve.append(v)
            Vs = np.array(Vs)
            print('%-6s s=1/%-3d corr(e_k, e_k+r) r=%s: %s | sd(V_s) obs %.4f, indep-cell pred %.4f'
                  % (name, M, ','.join(map(str, rs)), ' '.join('%+.3f' % np.mean(acc[r]) for r in rs), Vs.std(), np.sqrt(np.mean(Ve)/M)), flush=True)
