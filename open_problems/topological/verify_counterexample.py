"""Independent check (edge-subset enumeration, no shared code) of the 12-vertex quadrangulation with |G,P|=4<|G,C5|=5."""
from itertools import combinations
F=[tuple(map(int,s.split(','))) for s in "1,3,4,0 0,1,4,5 7,0,5,4 9,4,6,2 2,1,4,11 4,7,9,8 10,4,3,1 4,9,7,0 8,9,2,4 10,4,2,1 6,2,11,4".split()]
E=sorted({tuple(sorted((f[i],f[(i+1)%4]))) for f in F for i in range(4)}); n=12
assert len(E)==22 and n-len(E)+len(F)==1
for e in E: assert sum(set(e)=={f[i],f[(i+1)%4]} for f in F for i in range(4))==2
for v in range(n):   # vertex links are single cycles
    L=[(f[(i-1)%4],f[(i+1)%4]) for f in F for i in range(4) if f[i]==v]; seen={L[0][0]}
    while True:
        new={y for p in L for y in p if set(p)&seen}
        if new==seen: break
        seen=new
    assert seen=={y for p in L for y in p}
def hom(edges,H):
    A=[[] for _ in range(n)]
    for a,b in edges: A[a].append(b);A[b].append(a)
    c={}
    def go():
        opts=[v for v in range(n) if v not in c]
        if not opts: return True
        v=max(opts,key=lambda v:(sum(u in c for u in A[v]),len(A[v])))
        for x in H:
            if all(u not in c or c[u] in H[x] for u in A[v]):
                c[v]=x
                if go(): return True
                del c[v]
        return False
    return dict(c) if go() else None
def nhf(H):
    for k in range(9):
        for S in combinations(E,k):
            r=hom([e for e in E if e not in S],H)
            if r: return k,S,r
cyc=lambda m:{i:{(i+1)%m,(i-1)%m} for i in range(m)}
P={i:set() for i in range(10)}
for i in range(5):
    for a,b in((i,(i+1)%5),(i,i+5),(i+5,(i+2)%5+5)): P[a].add(b);P[b].add(a)
print("edges",E)
for name,H in(("K3",cyc(3)),("Petersen",P),("C5",cyc(5)),("C7",cyc(7)),("K2",{0:{1},1:{0}})): print(name,*nhf(H),flush=True)
