import sys
from fractions import Fraction as F
from sep import rho, circ
c = F(sys.argv[1]); kmax = int(sys.argv[2])
r, s = c.numerator, c.denominator
# best approximations from below: (r k - 1)/(s k) reduced, k=1..kmax
seq = sorted({F(r*k-1, s*k) for k in range(1, kmax+1)})
print("seq", [str(x) for x in seq], flush=True)
for j in range(len(seq)):
    for i in range(j):
        x, y = seq[i], seq[j]   # x<y, K_x -> K_y ; d = rho(K_y,K_x)
        val, _ = rho(circ(y.numerator, y.denominator), circ(x.numerator, x.denominator))
        print(f"d(K_{y},K_{x}) = {val} = {float(val):.4f}", flush=True)
