"""Upper estimates of kappa(H,K)=sup_G |G,K|/|G,H| by column generation on the space |Hom(H,K)|.
Every value printed comes from an explicit mixed strategy, so it is a true upper bound on kappa (up to float error);
it is the exact value if the local search oracle found the global optimum."""
import itertools, sys, numpy as np, networkx as nx
from scipy.optimize import linprog
def G(name):
    if name[0]=='K' and name[1:].isdigit(): return nx.complete_graph(int(name[1:]))
    if name[0]=='C' and name[1:].isdigit(): return nx.cycle_graph(int(name[1:]))
    if name[0]=='W': return nx.convert_node_labels_to_integers(nx.wheel_graph(int(name[1:])+1))
    if name=='Petersen': return nx.petersen_graph()
    if name=='C5vC5': return nx.convert_node_labels_to_integers(nx.complement(nx.disjoint_union(nx.complement(nx.cycle_graph(5)),nx.complement(nx.cycle_graph(5)))))
    if name=='K2+K3x': return nx.disjoint_union(nx.cycle_graph(5),nx.complete_graph(3))
    if name[0]=='P': return nx.path_graph(int(name[1:]))
    raise ValueError(name)
def homs(H,K):
    A=[set(K[v]) for v in K]; hv=list(H); out=[]; f={}
    def rec(i):
        if i==len(hv): out.append(tuple(f[v] for v in hv)); return
        for c in range(len(A)):
            if all(c in A[f[u]] for u in H[hv[i]] if u in f): f[hv[i]]=c; rec(i+1); del f[hv[i]]
    rec(0); return out
def maxmulti(H,K,rng,cap=1500):
    """maximal multihomomorphisms, by random greedy completion of homomorphisms (all, if few)"""
    A=[frozenset(K[v]) for v in K]; n=len(H); S=set(); hs=homs(H,K)
    if len(hs)>400: hs=[hs[i] for i in rng.choice(len(hs),400,replace=False)]
    for f in hs:
        for _ in range(6):
            F=[{c} for c in f]                                  # add single colours in random order while possible
            for q in rng.permutation(n*len(A)):
                x,c=divmod(int(q),len(A))
                if all(F[y]<=A[c] for y in H[x]): F[x].add(c)
            S.add(tuple(frozenset(s) for s in F))
    return list(S)[:cap]
def kappa(H,K,seed=0,iters=300):
    rng=np.random.default_rng(seed); n=len(H); A=nx.to_numpy_array(K); MF=maxmulti(H,K,rng)
    if not MF: return np.inf
    pairs=[(x,y) for x in range(n) for y in range(x,n) if not H.has_edge(x,y)]
    pay=lambda M:np.array([M[x]@A@M[y] for x,y in pairs])
    masks=np.array([[[c in F[x] for c in range(len(A))] for x in range(n)] for F in MF],float)
    def oracle(w):
        W=np.zeros((n,n)); 
        for (x,y),v in zip(pairs,w): W[x,y]=W[y,x]=v if x==y else v/2
        M=masks*rng.random(masks.shape)**2+masks*1e-9; M/=M.sum(2,keepdims=True)
        for _ in range(150):                                   # Baum-Eagon multiplicative ascent
            g=np.einsum('xy,fyc,cd->fxd',W,M,A)+1e-12*masks
            N=M*g*masks; s=N.sum(2,keepdims=True); M=np.where(s>1e-300,N/np.maximum(s,1e-300),M)
        v=np.einsum('fxc,xy,fyd,cd->f',M,W,M,A); return M[np.argsort(-v)[:8]],v.max()
    cols=[]; w=np.ones(len(pairs))/len(pairs)
    for it in range(iters):
        Ms,v=oracle(w)
        if cols and v<=val+1e-7:
            miss+=1
            if miss>=4: break
        else: miss=0
        cols+=[pay(M) for M in Ms]; P=np.array(cols)
        r=linprog(np.r_[np.zeros(len(P)),-1],A_ub=np.c_[-P.T,np.ones(len(pairs))],b_ub=np.zeros(len(pairs)),A_eq=[np.r_[np.ones(len(P)),0]],b_eq=[1],bounds=[(0,None)]*len(P)+[(None,None)],method='highs')
        val=-r.fun; w=np.maximum(-r.ineqlin.marginals,0); w/=w.sum()
    return 1-val
