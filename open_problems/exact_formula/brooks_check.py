"""Check: Delta(G) <= r (r >= 3) implies G is r-Turan with |G,K_r| = #components equal to K_{r+1}."""
import sys
sys.path.insert(0, "../omega_determined")
from turan_scan import g6, maxcut, cliques, min_transversal
for r in (3, 4):
    for n in range(r + 1, 9):
        cnt = 0
        for line in open(f"../../SourceCode/n{n}.g6"):
            if not line.strip(): continue
            n_, E = g6(line); deg = [0] * n_
            for a, b in E: deg[a] += 1; deg[b] += 1
            if max(deg) > r or not E: continue
            e = len(E); mc = maxcut(n_, E, r); tau = min_transversal(cliques(n_, E, r + 1), e + 1)
            comp = 1 if (n_ == r + 1 and e == n_ * (n_ - 1) // 2) else 0   # files hold connected graphs
            assert e - mc == tau == comp, (line, r)
            cnt += 1
        print(f"r={r} n={n}: {cnt} connected graphs with Delta<=r, all r-Turan with |G,K_r| = [G=K_(r+1)]", flush=True)
