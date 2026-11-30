# Quick check of a per-scale Lyapunov candidate (idea L1 in notes/m2_plan.md).
# Exact per-step identity at a tent scale s (hScale = (1/2) int F_s^2, F_s = sum tent_s(. - x_i) - n s):
#     V_s(t+1) - V_s(t) = G_s(x_{t+1}) + g(s),   G_s = F_s * tent_s,  g(s) = s/3 - s^2/2.
# Depth at the insertion m = -G_s(x)/s, so in rescaled time V' = 1/3 - m - s/2.
# Binary has 2V + (V')^2 = 1/9 (conserved).  Candidate: L = V + (1/2) (V')^2 with V' replaced by a
# trailing mean of (1/3 - m) over a window of w periods.  Floating point, empirical.
import sys, numpy as np
sys.path.insert(0, '.')
from scales import V as Vexact
def greedy_points(seed, N):
    pts = list(np.array(seed, float) % 1)
    for m in range(len(pts), N):
        x = np.sort(np.array(pts)); c = x.sum() - m/2
        r = (np.arange(m) + 0.5 + c) - m*x
        S = np.concatenate([[0.], np.cumsum(r)[:-1]])
        k = int(np.argmax(S)); pts.append(((k + c)/m) % 1)
    return np.array(pts)
def Bsp(t):
    t = np.abs(t)
    return np.where(t <= 1, 2/3 - t*t + t**3/2, np.where(t <= 2, (2 - t)**3/6, 0.))
def G(pts_sorted, n, x, s):
    # sum_i s*B(|x - x_i|/s) over periodic images, minus n s^2
    lo, hi = x - 2*s, x + 2*s; tot = 0.
    for sh in (-1., 0., 1.):
        a = np.searchsorted(pts_sorted, lo - sh); b = np.searchsorted(pts_sorted, hi - sh)
        if b > a: tot += (s*Bsp((x - pts_sorted[a:b] - sh)/s)).sum()
    return tot - n*s*s
def run(seed, N, scales, t0):
    p = greedy_points(seed, N)
    out = {}
    for s in scales:
        V = Vexact(p[:t0], s); Vs = [V]; ms = []
        srt = np.sort(p[:t0])
        for t in range(t0, N):
            x = p[t]; Gx = G(srt, t, x, s)
            ms.append(-Gx/s); V += Gx + s/3 - s*s/2; Vs.append(V)
            srt = np.insert(srt, np.searchsorted(srt, x), x)
        out[s] = (np.array(Vs[:-1]), np.array(ms))
        assert abs(V - Vexact(p, s)) < 1e-8, (V, Vexact(p, s))
    return out
if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 8192
    seeds = {'binary': [0.0], 'two': [0.0, 0.3141592653589793], 'three': [0.0, 0.2718281828, 0.6180339887]}
    scales = [2.0**-k for k in (5, 6, 7)]
    for name, seed in seeds.items():
        out = run(seed, N, scales, N//4)
        for s, (Vs, ms) in out.items():
            per = int(round(1/s)); line = []
            for w in (0, 1, 2):
                if w == 0: d = 1/3 - ms
                else:
                    k = w*per; c = np.cumsum(np.concatenate([[0.], 1/3 - ms]))
                    d = np.full(len(ms), np.nan); d[k:] = (c[k+1:] - c[1:-k]) / k  # trailing mean, length k
                L = Vs + 0.5*d*d
                line.append('w=%d maxL=%.4f' % (w, np.nanmax(L[2*per:])))
            print('%-6s s=1/%-4d maxV=%.4f meanV=%.4f mean m=%.4f  ' % (name, per, Vs[2*per:].max(), Vs[2*per:].mean(), ms.mean()) + '  '.join(line))
