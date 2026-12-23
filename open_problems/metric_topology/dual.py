import sys
from fractions import Fraction as F
from sep import rho, circ, edge_orbits
y=F(sys.argv[1]); x=F(sys.argv[2])
G=circ(y.numerator,y.denominator); H=circ(x.numerator,x.denominator)
val,info=rho(G,H)
n,E,g=G; orb,no=edge_orbits(n,E,g)
# orbit -> distance class
cls={}
for k,(u,v) in enumerate(E):
    d=min((v-u)%n,(u-v)%n); cls[orb[k]]=d
print(y,x,"rho=",val)
for o in range(no):
    print("  dist",cls[o],"N",info['orbits'][o],"w_total",round(info['w'][o]*info['orbits'][o],4))
