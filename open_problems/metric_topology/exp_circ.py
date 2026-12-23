import sys, time
from fractions import Fraction as F
from math import gcd
from sep import rho, circ
P = int(sys.argv[1]) if len(sys.argv) > 1 else 22
fr = sorted({F(p, q) for p in range(2, P + 1) for q in range(1, p // 2 + 1) if gcd(p, q) == 1})
K = lambda x: circ(x.numerator, x.denominator)
for c in [F(2), F(5, 2), F(3), F(8, 3), F(4)]:
    above = [x for x in fr if x > c][:6]
    below = [x for x in fr if x < c and x >= 2][-6:][::-1]
    # approach from above: d(K_x, K_c) = rho(K_x, K_c), sorted by distance to c, closest first
    ab = sorted([x for x in fr if c < x < c + F(1, 2)], key=lambda x: x - c)[:6]
    bl = sorted([x for x in fr if c - F(1, 2) < x < c and x >= 2], key=lambda x: c - x)[:6]
    print(f"== c = {c}")
    for x in ab:
        r, _ = rho(K(x), K(c)); print(f"  above x={x}: d=rho(K_x,K_c)={r}  1/p={F(1,x.numerator)}", flush=True)
    for x in bl:
        r, _ = rho(K(c), K(x)); print(f"  below x={x}: d=rho(K_c,K_x)={r}", flush=True)
