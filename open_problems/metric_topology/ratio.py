import sys
from fractions import Fraction as F
from sep3 import rho_circ
i = int(sys.argv[1])
for j in map(int, sys.argv[2:]):
    lo, hi, w, _ = rho_circ(3*j-1, j, 3*i-1, i, log=lambda s: None)
    print(f"d({i},{j}) = {hi:.5f}   (i/j={i/j:.3f})", flush=True)
