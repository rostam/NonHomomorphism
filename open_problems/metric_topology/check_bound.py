# verify: rho(K_{p/q},K_{r/s}) <= s - r q / p  via explicit rotated floor map (exact break probs)
from fractions import Fraction as F
from math import gcd
def maxbreak(p,q,r,s):
    worst=F(0)
    for d in range(q, p//2+1):
        br=0
        for c in range(p):
            a=(c*r)//p; b=((c+d)*r)//p
            D=(b-a)%r; D=min(D,r-D)
            if D<s: br+=1
        worst=max(worst,F(br,p))
    return worst
bad=0;n=0
for p in range(3,40):
  for q in range(1,p//2+1):
    if gcd(p,q)>1: continue
    for r in range(2,p+1):
      for s in range(1,r//2+1):
        if gcd(r,s)>1 or F(r,s)>F(p,q): continue
        n+=1
        if maxbreak(p,q,r,s)!=min(F(1),max(F(0),s-F(r*q,p))): bad+=1; print("mismatch",p,q,r,s,maxbreak(p,q,r,s),s-F(r*q,p))
print("pairs",n,"mismatches",bad)
