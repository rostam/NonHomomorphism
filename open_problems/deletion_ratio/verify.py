"""Independent checks of README.md.  Usage: python verify.py [path to euclidean_metric/data]"""
import csv, sys, itertools, pathlib
from kappa import *
D=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else pathlib.Path(__file__).resolve().parents[2]/'euclidean_metric'/'data'
rows=list(csv.reader(open(D/'alpha_n9.csv'))); lab=rows[0][1:]; ix={l:i for i,l in enumerate(lab)}
A=np.array([[int(x) for x in r[1:]] for r in rows[1:]]); assert [r[0] for r in rows[1:]]==lab   # A[G,H]=|G,H|
meta={r['label']:r['graph6'] for r in csv.DictReader(open(D/'cores_meta_n9.csv'))}
gr=lambda l: nx.from_graph6_bytes(meta[l].encode())
def ishom(H,K): 
    a=[set(K[v]) for v in K]; f={}; hv=sorted(H,key=lambda v:-H.degree(v))
    def rec(i):
        if i==len(hv): return True
        for c in range(len(a)):
            if all(c in a[f[u]] for u in H[hv[i]] if u in f):
                f[hv[i]]=c
                if rec(i+1): return True
                del f[hv[i]]
        return False
    return rec(0)
def ext(H,x,y):                                  # one-edge extension H_xy: adjacent twins of x and y
    E=nx.Graph(H); E.add_edges_from([('a',z) for z in H[x]]+[('b',z) for z in H[y]]+[('a','b')]); return nx.convert_node_labels_to_integers(E)
def strict(H,K): return all(ishom(ext(H,x,y),K) for x in H for y in H if x<=y and not H.has_edge(x,y))
# 1. |G,K| <= kappa |G,H| for all 1276 cores G, all pairs H->K of cores with n<=6 plus C7
small=[l for l in lab if len(gr(l))<=6]+['C7']
def job(p):
    h,k=p; H,K=gr(h),gr(k); kp=kappa(H,K); a,b=A[:,ix[h]],A[:,ix[k]]
    assert (b<=kp*a+1e-6).all(),(h,k,kp)
    st=strict(H,K); assert st==(kp<1-1e-6),(h,k,kp,st)              # 2. dichotomy
    return f'{h:>6}->{k:<6} kappa {kp:.4f}  best ratio among the 1276 cores {(b[a>0]/a[a>0]).max():.4f}  strict {st}'
# 3. value sets: bouquets realise prescribed sets
def block_cost(B,K):                             # cost[x] = least number of failing edges of maps B->K with 0 -> x
    a=nx.to_numpy_array(K,dtype=int); vs=list(nx.dfs_preorder_nodes(B,0)); pos={v:i for i,v in enumerate(vs)}
    back=[[pos[u] for u in B[v] if pos[u]<pos[v]] for v in vs]; f=[0]*len(vs); out=[]
    def rec(i,c):
        if c>=best[0]: return
        if i==len(vs): best[0]=c; return
        for d,x in sorted((sum(1-int(a[f[u],x]) for u in back[i]),x) for x in range(len(a))): f[i]=x; rec(i+1,c+d)
    for x in range(len(a)): best=[B.number_of_edges()+1]; f[0]=x; rec(1,0); out.append(best[0])
    return np.array(out)
def cone(s,m):                                   # K_s v C_m, cycle on 0..m-1
    g=nx.cycle_graph(m); [g.add_edges_from([(m+i,u) for u in list(g)]) for i in range(s)]; return g
def job2(p):
    r,Aset=p; w=lambda g:max(map(len,nx.find_cliques(g)))
    T=[gr(l) for l in lab if w(gr(l))==r and len(gr(l))<=(9 if r==2 else 7)]+[cone(r-2,m) for m in ((5,7,9,11) if r==2 else (5,7,9))]
    bl=[(Aset[0],nx.complete_graph(r+1))]+[(Aset[i]-Aset[i-1],cone(r-2,2*i+3)) for i in range(1,len(Aset))]
    # the blocks share only the vertex 0, so |G,H| is the minimum over its image of the sum of the block costs
    vals=sorted({int(min(sum(k*block_cost(B,t) for k,B in bl if k))) for t in T}); assert vals==Aset
    return f'r={r}: wanted {Aset}, found {vals} over {len(T)} targets'

if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    P=[(h,k) for h in small for k in small if h!=k and not A[ix[h],ix[k]]]
    Q=[(2,[0,1]),(2,[1,3,4]),(2,[0,2,3]),(2,[2,5]),(3,[0,1]),(3,[1,2]),(3,[0,1,2])]
    with ProcessPoolExecutor(8) as ex:
        for l in ex.map(job,P): print(l,flush=True)
        print(len(P),'pairs: inequality and dichotomy hold',flush=True)
        for l in ex.map(job2,Q): print(l,flush=True)
