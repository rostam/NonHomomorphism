"""Second, independent generator: closes up 4-cycles face by face (no vertex splitting), then counts
simple non-bipartite quadrangulations of the projective plane up to map isomorphism.  Expected from quad.cpp: 1,1,4,14 (n=4..7)."""
import sys
from itertools import permutations
def edges(f): return [frozenset((f[i],f[(i+1)%4])) for i in range(4)]
def links_ok(F,n,full):
    for v in range(n):
        adj={}
        for f in F:
            if v in f:
                i=f.index(v); a,b=f[i-1],f[(i+1)%4]
                adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
        if any(len(x)>2 for x in adj.values()): return False
        if not adj:
            if full: return False
            continue
        # a closed cycle in the link must be the whole link
        left=set(adj)
        while left:
            s=[left.pop()]; comp=set(s)
            while s:
                for y in adj[s.pop()]:
                    if y not in comp: comp.add(y); s.append(y)
            left-=comp
            closed=all(len(adj[x])==2 for x in comp)
            if closed and len(comp)<len(adj): return False
            if full and not closed: return False
    return True
def canon(F):
    best=None
    for f in F:
        for r in range(4):
            for d in (1,-1):
                g=[f[(r+d*i)%4] for i in range(4)]; lab={v:i for i,v in enumerate(g)}
                done={frozenset(edges(g))}; q=[g]; out=[]
                by={}
                for h in F:
                    for e in edges(h): by.setdefault(e,[]).append(h)
                while q:
                    g=q.pop(0); out.append(tuple(lab[x] for x in g))
                    for i in range(4):
                        a,b=g[i],g[(i+1)%4]
                        for h in by[frozenset((a,b))]:
                            k=frozenset(edges(h))
                            if k in done: continue
                            done.add(k); j=h.index(a); s=1 if h[(j+1)%4]==b else -1
                            h2=[h[(j+s*t)%4] for t in range(4)]
                            for x in h2: lab.setdefault(x,len(lab))
                            q.append(h2)
                t=tuple(out)
                if best is None or t<best: best=t
    return best
def count(n):
    quads=[(a,)+p for c in range(1) for a in range(n) for p in permutations(range(a+1,n),3) if p[0]<p[2]]
    by={}
    for q in quads:
        for e in edges(q): by.setdefault(e,[]).append(q)
    seen=set(); found=set()
    def go(F,cnt):
        key=frozenset(frozenset(edges(f)) for f in F)
        if key in seen: return
        seen.add(key)
        opened=[e for e in cnt if cnt[e]==1]
        if not opened:
            V={v for f in F for v in f}
            if len(V)==n and len(cnt)==2*n-2 and len(F)==n-1 and links_ok(F,n,True):
                col={0:0}; st=[0]; bip=True
                while st:
                    u=st.pop()
                    for e in cnt:
                        if u in e:
                            w=next(iter(e-{u}))
                            if w not in col: col[w]=1-col[u]; st.append(w)
                            elif col[w]==col[u]: bip=False
                if not bip: found.add(canon(F))
            return
        if len(F)>=n-1: return
        used=1+max(v for f in F for v in f)
        e=min(opened,key=sorted)
        for q in by[e]:
            if q in F or any(cnt.get(x,0)>1 for x in edges(q)): continue
            new=sorted(v for v in q if v>=used)
            if new!=list(range(used,used+len(new))): continue
            c=dict(cnt)
            for x in edges(q): c[x]=c.get(x,0)+1
            if len(c)>2*n-2: continue
            G=F+[q]
            if links_ok(G,n,False): go(G,c)
    f=(0,1,2,3); go([f],{e:1 for e in edges(f)})
    return len(found)
n=int(sys.argv[1]); print("n",n,"maps",count(n),flush=True)
