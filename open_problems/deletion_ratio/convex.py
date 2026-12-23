"""Checks for R9-R11. (1) data; (2) an explicit graph where r -> |G,K_r| is not convex at r=4 (exact, exhaustive)."""
import csv, sys, itertools, pathlib, numpy as np
from math import comb
D=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else pathlib.Path(__file__).resolve().parents[2]/'euclidean_metric'/'data'
rows=list(csv.reader(open(D/'alpha_n9.csv'))); lab=rows[0][1:]; ix={l:i for i,l in enumerate(lab)}; A=np.array([[int(x) for x in r[1:]] for r in rows[1:]])
kn=lambda n,s: comb(n,2)-(comb(n,2)-sum(comb(n//s+(i<n%s),2) for i in range(s)))      # |K_n,K_s|
c={r:A[:,ix[f'K{r}']] for r in range(2,10)}
for b in range(4,10):
    for a in range(2,b-1):
        for r in range(a+1,b): assert (comb(b,2)*c[r]<=comb(a+b-r,2)*c[a]+(comb(b,2)-comb(a+b-r,2))*c[b]).all()
print('interpolation inequality holds for all 2<=a<r<b<=9 and all 1276 cores')
chi=np.array([min(r for r in c if c[r][g]==0) for g in range(len(lab))])
for H,b,s in [('C5',2,5),('C7',3,7),('Petersen',2,5)]+[(f'K{r}',1,r) for r in range(2,9)]: assert all(A[g,ix[H]]>=b*kn(chi[g],s) for g in range(len(lab)))
print('|G,H| >= b |K_chi(G),K_s| holds for C5, C7, Petersen, K2..K8')
# (2) G: t copies of each vertex of K3 x K5 (15 classes), all heavy pairs (a!=a', b!=b') complete; plus, on one distinguished copy per class,
#     the 30 light edges (a,b)(a,b').  For t>=150 any map to K_q, q<=5, with fewer than 30 failures gives each class a popular colour (>= t/q copies), these popular
#     colours form a homomorphism p: K3 x K5 -> K_q, and each distinguished vertex avoids the popular colours of its heavy neighbours.
V=list(itertools.product(range(3),range(5))); heavy=lambda x,y:x[0]!=y[0] and x[1]!=y[1]; light=lambda x,y:x[0]==y[0] and x[1]!=y[1]
def best(q):
    n=15; hv=[[j for j in range(i) if heavy(V[i],V[j])] for i in range(n)]; P=set(); p=[0]*n
    def rec(i,k):
        if i==n: P.add(tuple(p)); return
        for col in range(min(k+1,q)):
            if all(p[j]!=col for j in hv[i]): p[i]=col; rec(i+1,max(k,col+1))
    rec(0,0); res=[10**9]
    for p in {tuple(x) for x in P}:
        L=[[col for col in range(q) if all(p[j]!=col for j in range(n) if heavy(V[i],V[j]))] for i in range(n)]; f=[0]*n
        E=[[j for j in range(i) if V[i]!=V[j] and (heavy(V[i],V[j]) or light(V[i],V[j]))] for i in range(n)]
        def go(i,cost):
            if cost>=res[0]: return
            if i==n: res[0]=cost; return
            for col in L[i]: f[i]=col; go(i+1,cost+sum(f[j]==col for j in E[i]))
        go(0,0)
    return len(P),res[0]
for q in (3,4,5): print('q',q,'(homs p up to renaming, least number of failures)',best(q),flush=True)
