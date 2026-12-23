"""Non-r-Turan graphs that are 2-connected and in which every edge lies in a K_{r+1}
(so the failure is not caused by a K_{r+1}-free part).  Prints gap = ex - mc."""
import sys
from collections import Counter
from turan_scan import g6, maxcut, cliques, min_transversal
def two_connected(n, E):
    adj = [set() for _ in range(n)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
    def conn(skip):
        vs = [v for v in range(n) if v != skip]; seen = {vs[0]}; st = [vs[0]]
        while st:
            u = st.pop()
            for w in adj[u]:
                if w != skip and w not in seen: seen.add(w); st.append(w)
        return len(seen) == len(vs)
    return n >= 3 and all(conn(s) for s in range(n))
for path in sys.argv[1:]:
    for r in (2, 3):
        gaps = Counter(); ex_list = []
        for line in open(path):
            if not line.strip(): continue
            n, E = g6(line); e = len(E)
            if n <= r or not two_connected(n, E): continue
            cl = cliques(n, E, r + 1)
            cover = 0
            for c in cl: cover |= c
            if cover != (1 << e) - 1: continue
            mc = maxcut(n, E, r); tau = min_transversal(cl, e - mc); ex = e - tau
            if ex > mc:
                gaps[ex - mc] += 1; ex_list.append((e, line.strip(), E))
        ex_list.sort()
        print(path, f"r={r}: genuine non-Turan graphs: {sum(gaps.values())}, gaps {dict(gaps)}")
        for e, s, E in ex_list[:3]: print("   ", s, e, "edges:", E)
