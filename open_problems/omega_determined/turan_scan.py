"""For every graph G in a .g6 file and r in {2,3}:
  mc  = max r-cut of G                  (so |G,K_r| = e - mc)
  ex  = max K_{r+1}-free subgraph of G  (so min over H with omega(H)=r of |G,H| = e - ex)
G is r-Turan iff ex == mc; exactly then |G,H| depends on H only through omega(H) = r.
Optional check: |G,C5| lies in [e-ex, e-mc] for r = 2."""
import sys, itertools, numpy as np

def g6(line):
    s = line.strip(); n = ord(s[0]) - 63; bits = []
    for ch in s[1:]:
        v = ord(ch) - 63; bits += [(v >> (5 - k)) & 1 for k in range(6)]
    E = []; k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: E.append((i, j))
            k += 1
    return n, E

_maps = {}
def maps(n, r):
    if (n, r) not in _maps: _maps[(n, r)] = np.array(list(itertools.product(range(r), repeat=n)), np.int8)
    return _maps[(n, r)]

def maxcut(n, E, r):
    M = maps(n, r); u = np.array([a for a, b in E]); v = np.array([b for a, b in E])
    return int((M[:, u] != M[:, v]).sum(1).max())

def cliques(n, E, s):
    adj = [set() for _ in range(n)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
    idx = {frozenset(e): k for k, e in enumerate(E)}
    out = []
    for S in itertools.combinations(range(n), s):
        if all(b in adj[a] for a, b in itertools.combinations(S, 2)):
            out.append(sum(1 << idx[frozenset(p)] for p in itertools.combinations(S, 2)))
    return out

def min_transversal(cl, ub):
    """min number of edges meeting every clique (bitmasks); search only below ub."""
    best = [ub]
    def go(removed, k):
        if k >= best[0]: return
        for c in cl:
            if not c & removed: break
        else:
            best[0] = k; return
        # lower bound: greedily packed edge-disjoint uncovered cliques
        used = 0; lb = 0
        for d in cl:
            if not d & removed and not d & used: used |= d; lb += 1
        if k + lb >= best[0]: return
        m = c
        while m:
            bit = m & -m; m ^= bit
            go(removed | bit, k + 1)
    go(0, 0)
    return best[0]

def homval(n, E, m, F):
    M = maps(n, m); A = np.zeros((m, m), bool)
    for a, b in F: A[a, b] = A[b, a] = True
    u = np.array([a for a, b in E]); v = np.array([b for a, b in E])
    return len(E) - int(A[M[:, u], M[:, v]].sum(1).max())

if __name__ == "__main__":
    path = sys.argv[1]; check = len(sys.argv) > 2
    C5 = [(i, (i + 1) % 5) for i in range(5)]
    stats = {2: [0, 0], 3: [0, 0]}; examples = {2: [], 3: []}; strict = 0
    for line in open(path):
        if not line.strip(): continue
        n, E = g6(line); e = len(E)
        if e == 0: continue
        for r in (2, 3):
            if n <= r: stats[r][0] += 1; continue
            mc = maxcut(n, E, r)
            cl = cliques(n, E, r + 1)
            # ex > mc  iff  a transversal of size < e - mc exists
            tau = min_transversal(cl, e - mc)
            ex = e - tau
            stats[r][0 if ex == mc else 1] += 1
            if ex > mc and len(cl) > 0:
                examples[r].append((line.strip(), e, mc, ex, len(cl)))
            if check and r == 2:
                hv = homval(n, E, 5, C5)
                assert e - ex <= hv <= e - mc, (line, e - ex, hv, e - mc)
                if e - ex < hv < e - mc: strict += 1
    print(path, {r: f"Turan {a}, not Turan {b}" for r, (a, b) in stats.items()})
    for r in (2, 3):
        ex_sorted = sorted(examples[r], key=lambda t: (t[1], t[0]))
        print(f" r={r}: non-Turan graphs containing K_{r+1}: {len(examples[r])}; smallest:", ex_sorted[:4])
    if check: print(" |G,C5| strictly inside the interval for", strict, "graphs")
