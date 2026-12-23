"""Closed non-backtracking even walks in Petersen P, as classes in Z^15 (H_1).  A face of length l costs l/2-2 deletions.
Find multisets of signed classes with sum 2W, W an integral cycle of odd total (i.e. odd length parity), by total cost."""
import itertools, collections
E=[];
for i in range(5): E+=[(i,(i+1)%5),(i,i+5),(i+5,(i+2)%5+5)]
idx={}
for i,(a,b) in enumerate(E): idx[a,b]=(i,1); idx[b,a]=(i,-1)
N=collections.defaultdict(list)
for a,b in E: N[a].append(b);N[b].append(a)
cls={}
for L in (6,8,10):
    s=set()
    def rec(w):
        if len(w)==L+1:
            if w[-1]==w[0] and w[1]!=w[-2]:
                v=[0]*15
                for a,b in zip(w,w[1:]): i,t=idx[a,b]; v[i]+=t
                s.add(tuple(v))
            return
        for x in N[w[-1]]:
            if len(w)<2 or x!=w[-2]: rec(w+[x])
    for a in range(10): rec([a])
    cls[L]=s; print(L,len(s),"classes; l1 norms",collections.Counter(sum(map(abs,v)) for v in s))
def add(u,v): return tuple(a+b for a,b in zip(u,v))
items={1:cls[6],2:cls[8],3:cls[10]}
for cost in range(1,6):
    for parts in [p for r in range(1,cost+1) for p in itertools.combinations_with_replacement((1,2,3),r) if sum(p)==cost]:
        # meet by parity vector: enumerate all but last
        by=collections.defaultdict(list)
        for v in items[parts[-1]]: by[tuple(x&1 for x in v)].append(v)
        cnt=0; ex=None; noc5=0
        pools=[sorted(items[p]) for p in parts[:-1]]
        # symmetry: fix nothing; sizes are small
        for combo in itertools.product(*pools):
            if any(parts[i]==parts[i+1] and combo[i]>combo[i+1] for i in range(len(combo)-1)): continue
            t=(0,)*15
            for v in combo: t=add(t,v)
            for v in by[tuple(x&1 for x in t)]:
                s=add(t,v); 
                if (sum(s)//2)%2: 
                    cnt+=1
                    if ex is None: ex=(combo+(v,),s)
        print("cost",cost,"face lengths",[2*p+4 for p in parts],"relations",cnt, "" if ex is None else ex,flush=True)
