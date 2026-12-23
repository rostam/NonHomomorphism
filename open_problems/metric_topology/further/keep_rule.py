"""Check the lifted keep rule for Cay(Z_M, {r : r = 1 mod 3}), M = 2 mod 3:
two lifted values u, u+D are adjacent iff D + floor(D/M) = 1 (mod 3) and M does not divide D."""
for M in [5, 8, 11, 14, 17]:
    for D in range(-5 * M, 5 * M):
        adj = (D % M) % 3 == 1
        rule = (D + D // M) % 3 == 1 and D % M != 0
        assert adj == rule, (M, D)
print("keep rule verified")
