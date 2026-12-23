"""|G,K| <= sum_i alpha_i |G,H_i| for all G  <=>  a measure on |Hom(prod H_i,K)| with E fail(x,y) <= sum_{i: x_i y_i not an edge of H_i} alpha_i.
slack(Hs,K,alpha) = max over (found) strategies of min over pairs of (right side - E fail); >= 0 proves the inequality."""
from kappa import *
from functools import reduce
def slack(Hs,K,alpha,seed=0,iters=400,best_beta=None):
    rng=np.random.default_rng(seed); P=reduce(nx.tensor_product,Hs) if len(Hs)>1 else Hs[0]
    V=list(P); cr=[v if len(Hs)>1 else (v,) for v in V]; Q=nx.convert_node_labels_to_integers(P,ordering='default'); n=len(Q); A=nx.to_numpy_array(K); m=len(A)
    pairs=[(x,y) for x in range(n) for y in range(x,n) if not Q.has_edge(x,y)]
    I=np.array([[not H.has_edge(cr[x][i],cr[y][i]) for i,H in enumerate(Hs)] for x,y in pairs],float)
    a=[set(K[v]) for v in K]; masks=[]
    order=list(nx.dfs_preorder_nodes(Q)) 
    order+= [v for v in range(n) if v not in set(order)]
    def rhom():
        f={}
        def rec(i):
            if i==n: return True
            for c in rng.permutation(m):
                if all(c in a[f[u]] for u in Q[order[i]] if u in f):
                    f[order[i]]=int(c)
                    if rec(i+1): return True
                    del f[order[i]]
            return False
        return f if rec(0) else None
    S=set()
    for _ in range(3000):
        f=rhom()
        if f is None: return None
        F=[{f[v]} for v in range(n)]
        for q in rng.permutation(n*m):
            x,c=divmod(int(q),m)
            if all(F[y]<=a[c] for y in Q[x]): F[x].add(c)
        S.add(tuple(frozenset(s) for s in F))
    masks=np.array([[[c in F[x] for c in range(m)] for x in range(n)] for F in S],float)
    X=np.array([p[0] for p in pairs]); Y=np.array([p[1] for p in pairs])
    def oracle(w):
        W=np.zeros((n,n)); np.add.at(W,(X,Y),w/2); np.add.at(W,(Y,X),w/2)
        M=masks*rng.random(masks.shape)**2+masks*1e-9; M/=M.sum(2,keepdims=True)
        for _ in range(60):
            N=M*((W@M)@A+1e-12)*masks; M=N/N.sum(2,keepdims=True)
        v=np.einsum('fxc,fxc->f',M,(W@M)@A); o=np.argsort(-v)[:15]; return M[o],v.max()
    b=I@np.array(alpha,float); cols=[]; w=np.ones(len(pairs))/len(pairs); val=-9; miss=0
    for it in range(iters):
        Ms,v=oracle(w); dv=b@w-1+v
        if dv<=val+1e-7:
            miss+=1
            if miss>=4: break
        else: miss=0
        cols+=[b-1+((M[X]@A)*M[Y]).sum(1) for M in Ms]; C=np.array(cols)
        r=linprog(np.r_[np.zeros(len(C)),-1],A_ub=np.c_[-C.T,np.ones(len(pairs))],b_ub=np.zeros(len(pairs)),A_eq=[np.r_[np.ones(len(C)),0]],b_eq=[1],bounds=[(0,None)]*len(C)+[(None,None)],method='highs')
        if r.fun is None: break
        val=-r.fun; w=np.maximum(-r.ineqlin.marginals,0); w/=w.sum()
    return val
