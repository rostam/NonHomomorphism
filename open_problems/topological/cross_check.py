"""Exact values on all maps with n<=7 from recount.py, by edge-subset enumeration; compare with quad_n11.txt."""
import sys,re,collections
from itertools import combinations
sys.argv=['x','4']; import recount as R
def table(n):
    store=[]; old=R.canon
    def c(F): t=old(F); store.append(t); return t
    R.canon=c; R.count(n); R.canon=old; return sorted(set(store))
cyc=lambda m:{i:{(i+1)%m,(i-1)%m} for i in range(m)}
P={i:set() for i in range(10)}
for i in range(5):
    for a,b in((i,(i+1)%5),(i,i+5),(i+5,(i+2)%5+5)): P[a].add(b);P[b].add(a)
def hom(n,E,H):
    A=[[] for _ in range(n)]
    for a,b in E: A[a].append(b);A[b].append(a)
    c=[None]*n
    def go(v): 
        if v==n: return True
        for x in H:
            if all(c[u] is None or c[u] in H[x] for u in A[v]):
                c[v]=x
                if go(v+1): return True
        c[v]=None; return False
    return go(0)
def nhf(n,E,H): return next(k for k in range(9) for S in combinations(E,k) if hom(n,[e for e in E if e not in S],H))
exp={}; cur=None
for l in open('quad_n11.txt'):
    if l.startswith('n='): cur=int(re.match(r'n=(\d+)',l)[1]); exp[cur]=collections.Counter()
    elif ':' in l and 'count' not in l:
        *a,c=map(int,re.findall(r'\d+',l)); exp[cur][tuple(a[1:])]+=c
for n in (4,5,6,7):
    got=collections.Counter()
    for F in table(n):
        E=sorted({tuple(sorted((f[i],f[(i+1)%4]))) for f in F for i in range(4)})
        got[tuple(nhf(n,E,H) for H in ({0:{1},1:{0}},cyc(3),cyc(5),cyc(7),cyc(9),P))]+=1
    print(n,dict(got),"MATCH" if got==exp[n] else "MISMATCH %s"%exp[n],flush=True)
