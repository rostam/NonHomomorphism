"""Certified lower bound on d(K_{x_{2i}}, K_{x_i}):
1. heuristic column generation -> weights w and master value t (t is a rigorous UPPER bound);
2. decision B&B: no map loses < theta*t at w  =>  rho >= theta*t (rigorous LOWER bound).
If B&B finds a cheaper map, it becomes a column and we repeat."""
import os, subprocess, sys, random, time
import numpy as np
from scipy.optimize import linprog
from sep import circ
from sep2 import _local_search, loss, floor_map
BB = "./bb/target/release/bb"

def run(P, Q, R, S, thetas=(0.8, 0.9, 0.95), restarts=80, log=print):
    _, EG, _ = circ(P, Q)
    classes = list(range(Q, P // 2 + 1)); no = len(classes)
    dist = lambda u, v: min((v - u) % P, (u - v) % P)
    cls = [classes.index(dist(u, v)) for u, v in EG]; N = [cls.count(o) for o in range(no)]
    adjM = [[int(min((a - b) % R, (b - a) % R) >= S) for b in range(R)] for a in range(R)]
    bvec = lambda f: [sum(1 for k, (u, v) in enumerate(EG) if cls[k] == o and not adjM[f[u]][f[v]]) for o in range(no)]
    maps = [floor_map(P, R)]; pool = [bvec(maps[0])]
    certified = {}
    th_i = 0
    while th_i < len(thetas):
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
        if best_val < t - 1e-9:
            pool.append(bvec(best_f)); maps.append(best_f); continue
        th = thetas[th_i]; L = th * t
        t0 = time.time()
        out = subprocess.run([BB, str(P), str(Q), str(R), str(S), repr(L)] + [repr(x) for x in w],
                             capture_output=True, text=True, env=dict(os.environ, BB_FIRST="1")).stdout.split("\n")
        found = out[0].split()[2] == "1"
        log(f"  t={t:.5f} theta={th}: {'counterexample found' if found else 'CERTIFIED rho >= %.5f' % L}  ({out[1]}, {time.time()-t0:.0f}s)")
        if found:
            f = eval(out[2].split(" ", 1)[1]); pool.append(bvec(f)); maps.append(f)
        else:
            certified[th] = L; th_i += 1
    return certified, t

if __name__ == "__main__":
    for i in map(int, sys.argv[1:]):
        j = 2 * i
        cert, t = run(3 * j - 1, j, 3 * i - 1, i, thetas=tuple(float(x) for x in os.environ.get("THETAS", "0.8,0.9,0.95").split(",")), log=lambda s: print(s, flush=True))
        print(f"i={i}: {max(cert.values()):.5f} <= d(K_{3*j-1}/{j}, K_{3*i-1}/{i}) <= {t:.5f}", flush=True)
