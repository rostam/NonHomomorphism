"""Certified interval [theta*t, t] for d(K_{(6i-1)/2i}, K_{(3i-1)/i}).
Column generation with exact B&B pricing at threshold theta*t ("any map with loss < theta*t?").
When none exists at the current weights, min_f loss >= theta*t, so rho >= theta*t; t is the master
LP value, a rigorous upper bound."""
import sys, time, random
import numpy as np
from scipy.optimize import linprog
from sep import circ
from sep2 import _local_search, loss, floor_map
from sep3 import exact

def run(P, Q, R, S, theta, log=print, restarts=40):
    _, EG, _ = circ(P, Q)
    classes = list(range(Q, P // 2 + 1)); no = len(classes)
    dist = lambda u, v: min((v - u) % P, (u - v) % P)
    cls = [classes.index(dist(u, v)) for u, v in EG]; N = [cls.count(o) for o in range(no)]
    adjM = [[int(min((a - b) % R, (b - a) % R) >= S) for b in range(R)] for a in range(R)]
    bvec = lambda f: [sum(1 for k, (u, v) in enumerate(EG) if cls[k] == o and not adjM[f[u]][f[v]]) for o in range(no)]
    maps = [floor_map(P, R)]; pool = [bvec(maps[0])]
    while True:
        cvec = np.zeros(no + 1); cvec[-1] = -1
        res = linprog(cvec, A_ub=[[-b[o] for o in range(no)] + [1] for b in pool], b_ub=np.zeros(len(pool)),
                      A_eq=[N + [0]], b_eq=[1], bounds=[(0, None)] * no + [(None, None)], method="highs")
        w = [float(x) for x in res.x[:no]]; t = float(res.x[-1])
        we = [w[cls[k]] for k in range(len(EG))]
        nbrs = [[] for _ in range(P)]
        for k, (u, v) in enumerate(EG):
            nbrs[u].append((v, we[k])); nbrs[v].append((u, we[k]))
        best_f, best_val = None, float("inf")
        for f0 in [list(f) for f in maps[-8:]] + [[random.randrange(R) for _ in range(P)] for _ in range(restarts)]:
            f = _local_search(P, nbrs, R, adjM, f0, 60); val = loss(f, EG, we, adjM)
            if val < best_val: best_val, best_f = val, f
        if best_val < theta * t:
            pool.append(bvec(best_f)); maps.append(best_f); continue
        t0 = time.time()
        val, f, nodes = exact(P, Q, R, S, w, theta * t, first=True)
        if f is None:
            log(f"  CERTIFIED {theta*t:.5f} <= rho <= {t:.5f}  (B&B {nodes} nodes, {time.time()-t0:.0f}s)")
            return theta * t, t, w
        log(f"  column (loss {val:.5f} < {theta*t:.5f}), t={t:.5f}, {nodes} nodes")
        pool.append(bvec(f)); maps.append(f)

if __name__ == "__main__":
    theta = float(sys.argv[1])
    for i in map(int, sys.argv[2:]):
        j = 2 * i
        lo, hi, w = run(3*j-1, j, 3*i-1, i, theta, log=lambda s: print(s, flush=True))
        print(f"i={i}: {lo:.5f} <= d <= {hi:.5f}   weights(class totals)={[round(x*(3*j-1),3) for x in w]}", flush=True)
