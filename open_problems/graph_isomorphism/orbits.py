# Symmetry reduction for rho (Proposition prop:orbits of the paper): exact rho over edge orbits
# of Aut(G), from the Pareto-minimal broken-edge vectors. Wheels with rim C_n are wheel_graph(n+1).
import itertools, numpy as np
from fractions import Fraction
class Gr:
    def __init__(s,n,E): s.n=n; s.E=[tuple(sorted(e)) for e in E]; s.A={frozenset(e) for e in s.E}
    def nodes(s): return range(s.n)
    def edges(s): return s.E
    def has_edge(s,u,v): return frozenset((u,v)) in s.A
    def __len__(s): return s.n
def auts(G):
    n=G.n; out=[]
    def rec(m,used):
        k=len(m)
        if k==n: out.append(dict(enumerate(m))); return
        for c in range(n):
            if c in used: continue
            if all(G.has_edge(i,k)==G.has_edge(m[i],c) for i in range(k)):
                rec(m+[c],used|{c})
    rec([],frozenset()); return out
class nx:
    @staticmethod
    def complete_graph(r): return Gr(r,list(itertools.combinations(range(r),2)))
    @staticmethod
    def wheel_graph(m):
        n=m-1; E=[(0,i) for i in range(1,m)]+[(i,i%n+1) for i in range(1,m)]; return Gr(m,E)

from scipy.optimize import linprog
def orbits(G):
    E=[tuple(sorted(e)) for e in G.edges()]; idx={e:i for i,e in enumerate(E)}
    A=auts(G)
    orb=[-1]*len(E); c=0
    for i,e in enumerate(E):
        if orb[i]>=0: continue
        for a in A:
            orb[idx[tuple(sorted((a[e[0]],a[e[1]])))]]=c
        c+=1
    return E,orb,c
def vecs(G,H,E,orb,k):
    V=list(G.nodes()); HV=list(H.nodes()); S=set()
    for f in itertools.product(HV,repeat=len(V)):
        m=dict(zip(V,f)); b=[0]*k
        for i,(u,v) in enumerate(E):
            if not H.has_edge(m[u],m[v]): b[orb[i]]+=1
        S.add(tuple(b))
    # pareto
    P=[s for s in S if not any(t!=s and all(x<=y for x,y in zip(t,s)) for t in S)]
    return P
def rho(G,H):
    E,orb,k=orbits(G); N=[orb.count(o) for o in range(k)]
    P=vecs(G,H,E,orb,k)
    # max t s.t. sum_i x_i b_i/N_i >= t, sum x=1
    c=np.zeros(k+1); c[-1]=-1
    A=[[-b[i]/N[i] for i in range(k)]+[1] for b in P]
    r=linprog(c,A_ub=A,b_ub=np.zeros(len(P)),A_eq=[[1]*k+[0]],b_eq=[1],bounds=[(0,None)]*k+[(None,None)],method='highs')
    unit=min(sum(b) for b in P)
    return Fraction(r.x[-1]).limit_denominator(2000), Fraction(unit,len(E)), N, P, [round(x,4) for x in r.x[:k]]
def split(a,b):
    return Gr(a+b,list(itertools.combinations(range(a),2))+[(i,a+j) for j in range(b) for i in range(a)])
for a,b,r in [(3,1,2),(3,2,2),(3,3,2),(3,4,2),(4,1,3),(4,2,3),(4,3,3),(4,4,3),(5,1,3),(5,2,3),(5,3,3),(5,2,4),(4,2,2),(4,3,2)]:
    rh,u,N,P,x=rho(split(a,b),nx.complete_graph(r))
    print(f"S({a},{b})->K{r}: rho={rh} unit={u} orbits={N} pareto={sorted(P)} w={x}")
for n in [3,5,7,9]:
    W=nx.wheel_graph(n+1); 
    for H in [nx.complete_graph(3),nx.complete_graph(2)]:
        rh,u,N,P,x=rho(W,H); print(f"W{n}->K{len(H)}: rho={rh} unit={u} {N} {sorted(P)} {x}")
