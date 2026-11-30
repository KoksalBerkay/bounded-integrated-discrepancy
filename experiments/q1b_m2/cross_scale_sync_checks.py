# Synchrony across scales at a fixed time: X_j(n) = V_{2^-j}(n) - (time mean of V_j).  Correlation matrix of X_j across j (same n),
# and the ratio Var(sum_j X_j) / sum_j Var(X_j) (1 = independent, J = perfectly synchronized).  Binary vs generic.  Empirical.
import numpy as np
from scale_lyapunov_checks import greedy_points
from scales import V as Vexact
if __name__ == '__main__':
    N = 32768; js = range(5, 10)   # s = 1/32 .. 1/512
    for name, seed in (('binary', [0.0]), ('two', [0.0, 0.3141592653589793]), ('three', [0.0, 0.2718281828, 0.6180339887]), ('m12', list(np.arange(12)/12))):
        p = greedy_points(seed, N)
        ns = np.arange(8192, N + 1, 61)
        X = np.array([[Vexact(p[:n], 2.0**-j) for j in js] for n in ns])
        Xc = X - X.mean(0)
        C = np.corrcoef(Xc.T)
        ratio = Xc.sum(1).var()/Xc.var(0).sum()
        off = C[np.triu_indices(len(js), 1)]
        print('%-6s means %s | sd %s | adjacent corr %s | mean offdiag %+.3f | Var(sum)/sum Var = %.2f (J=%d)'
              % (name, ' '.join('%.4f' % v for v in X.mean(0)), ' '.join('%.4f' % v for v in X.std(0)),
                 ' '.join('%+.2f' % C[i, i+1] for i in range(len(js)-1)), off.mean(), ratio, len(js)), flush=True)
