"""d(i, k i) = rho(K_{(3ki-1)/(ki)}, K_{(3i-1)/i}) for several ratios k (scaling-limit data for C1)."""
import sys; sys.path.insert(0, '.')
from fractions import Fraction as F
from sep3 import rho_circ
pairs = [tuple(map(int, s.split(','))) for s in sys.argv[1:]]
for i, k in pairs:
    j = k * i
    lo, hi, w, _ = rho_circ(3 * j - 1, j, 3 * i - 1, i, log=lambda s: None)
    print(f"i={i} k={k}: {lo:.6f} <= d <= {hi:.6f} ~{F(hi).limit_denominator(5000)}", flush=True)
