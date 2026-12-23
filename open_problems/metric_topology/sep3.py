"""Column generation for rho(K_{P/Q}, K_{R/S}): heuristic columns + exact Rust B&B oracle.
Certified: lower = exact min_f loss_w(f) at the current w (sum_e w_e = 1); upper = master LP value."""
import subprocess, sys, random, time
import numpy as np
from scipy.optimize import linprog
from sep import circ
from sep2 import _local_search, loss, floor_map

BB = "./bb/target/release/bb"

def exact(P, Q, R, S, wd, ub, first=False):
    env = dict(__import__("os").environ)
    if first: env["BB_FIRST"] = "1"
    out = subprocess.run([BB, str(P), str(Q), str(R), str(S), repr(float(ub))] + [repr(float(x)) for x in wd],
                         capture_output=True, text=True, env=env).stdout.split("\n")
    val = float(out[0].split()[1]); improved = out[0].split()[2] == "1"
    f = eval(out[2].split(" ", 1)[1]) if improved else None
    return val, f, int(out[1].split()[1])

def rho_circ(P, Q, R, S, log=print, restarts=60):
    G = circ(P, Q); H = circ(R, S)
    _, EG, _ = G
    classes = list(range(Q, P // 2 + 1))
    dist = lambda u, v: min((v - u) % P, (u - v) % P)
    cls = [classes.index(dist(u, v)) for u, v in EG]
    no = len(classes); N = [cls.count(o) for o in range(no)]
    adjM = [[int(min((a - b) % R, (b - a) % R) >= S) for b in range(R)] for a in range(R)]
    bvec = lambda f: [sum(1 for k, (u, v) in enumerate(EG) if cls[k] == o and not adjM[f[u]][f[v]]) for o in range(no)]
    pool_maps = [floor_map(P, R)]; pool = [bvec(pool_maps[0])]
    lower = 0.0
    while True:
        cvec = np.zeros(no + 1); cvec[-1] = -1
        res = linprog(cvec, A_ub=[[-b[o] for o in range(no)] + [1] for b in pool], b_ub=np.zeros(len(pool)),
                      A_eq=[N + [0]], b_eq=[1], bounds=[(0, None)] * no + [(None, None)], method="highs")
        w = list(res.x[:no]); t = res.x[-1]
        we = [w[cls[k]] for k in range(len(EG))]
        nbrs = [[] for _ in range(P)]
        for k, (u, v) in enumerate(EG):
            nbrs[u].append((v, we[k])); nbrs[v].append((u, we[k]))
        best_f, best_val = None, float("inf")
        for f0 in [list(f) for f in pool_maps[-8:]] + [[random.randrange(R) for _ in range(P)] for _ in range(restarts)]:
            f = _local_search(P, nbrs, R, adjM, f0, 50); val = loss(f, EG, we, adjM)
            if val < best_val: best_val, best_f = val, f
        if best_val < t - 1e-9:
            pool.append(bvec(best_f)); pool_maps.append(best_f)
            log(f"  heur  {lower:.5f} <= rho <= {t:.5f}"); continue
        t0 = time.time()
        # pricing: any map with loss < t (first found); if none, t is optimal (certified)
        val, f, nodes = exact(P, Q, R, S, w, t - 1e-9, first=True)
        if f is None:
            lower = t
            log(f"  exact {lower:.5f} <= rho <= {t:.5f}   (proved optimal, B&B {nodes} nodes, {time.time()-t0:.1f}s)")
            return lower, t, w, pool_maps
        # an improving column (its loss is NOT a lower bound on the min)
        log(f"  price {lower:.5f} <= rho <= {t:.5f}   (column found, B&B {nodes} nodes, {time.time()-t0:.1f}s)")
        pool.append(bvec(f)); pool_maps.append(f)

if __name__ == "__main__":
    from fractions import Fraction as F
    for i in map(int, sys.argv[1:]):
        j = 2 * i
        lo, hi, w, _ = rho_circ(3 * j - 1, j, 3 * i - 1, i, log=lambda s: print(s, flush=True))
        print(f"i={i}: {lo:.6f} <= d(K_{3*j-1}/{j}, K_{3*i-1}/{i}) <= {hi:.6f}  ~{F(hi).limit_denominator(3000)}", flush=True)
