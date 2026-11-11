"""Continuous paths in the profile space through weighted targets.

A weighted target W gives every pair of vertices a weight in [0, 1], and
    phi_T(W) = 1 - max_f sum_{uv in E(T)} W(f(u), f(v)) / e(T),
which for a 0/1 weighting is the ordinary profile of that graph.  Each path
below keeps some edges at weight 1 and moves a group of edges from weight 0
to 1, so it runs continuously from one graph to another:

    K2 -> C7 -> C5 -> K3 -> K4 -> K5 -> K6     (a chain up the homomorphism order)
    C5 -> Petersen,  C5 -> Grotzsch             (side branches)

The endpoints are checked against the exact profiles of the 85 test cores.

Usage:  python continuous_paths.py   (writes data/continuous_paths.csv)
"""
import csv
import itertools
import pathlib
import subprocess

import numpy as np

import alpha_profile as ap

ROOT = ap.ROOT
BIN = ROOT / "code" / "gp_profiles" / "target" / "release" / "gp_profiles"
STEPS = 21                                    # t = 0, 0.05, ..., 1


def cycle_edges(n): return [(i, (i + 1) % n) for i in range(n)]


def paths():
    """(name, start core, end core, n, fixed edges at weight 1, moving edges at weight t)."""
    out = []
    c7 = cycle_edges(7)
    out.append(("K2 → C7", "K2", "C7", 7, [e for e in c7 if e != (6, 0)], [(6, 0)]))
    out.append(("C7 → C5", "C7", "C5", 7, c7, [(0, 4)]))
    out.append(("C5 → K3", "C5", "K3", 5, cycle_edges(5), [(0, 2)]))
    for k in (4, 5, 6):
        out.append((f"K{k-1} → K{k}", f"K{k-1}", f"K{k}", k,
                    list(itertools.combinations(range(k - 1), 2)), [(i, k - 1) for i in range(k - 1)]))
    outer = cycle_edges(5)
    rest = [(i, 5 + i) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    out.append(("C5 → Petersen", "C5", "Petersen", 10, outer, rest))
    shadow = [(u, 5 + v) for u, v in outer] + [(v, 5 + u) for u, v in outer] + [(5 + i, 10) for i in range(5)]
    out.append(("C5 → Grotzsch", "C5", "Grotzsch", 11, outer, shadow))
    return out


def triangle_free(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    return not any(adj[u] & adj[v] for u, v in edges)


def main(limit=20):
    lab, a, info = ap.load("")
    t_m = info["m"].astype(float)
    lines, meta = [], []
    for name, start, end, n, fixed, moving in paths():
        for t in np.linspace(0, 1, STEPS):
            w = {e: 1.0 for e in fixed}
            for e in moving:
                w[e] = round(float(t), 6)
            es = ",".join(f"{u}-{v}:{x}" for (u, v), x in w.items() if x > 0)
            lines.append(f"{name}|{t:.2f}|{n}|{es or '0-1:0'}")
        meta.append((name, start, end, triangle_free(n, fixed + moving)))
    targets = ROOT / "data" / "continuous_paths_targets.txt"
    targets.write_text("\n".join(lines) + "\n")
    res = subprocess.run([str(BIN), "weighted", str(ROOT / "data" / "cores_meta.csv"), str(targets), str(limit)],
                         capture_output=True, text=True, check=True)
    rows = list(csv.DictReader(res.stdout.splitlines()))
    tf = {name: tfree for name, _, _, tfree in meta}
    out, unresolved = [], 0
    for r in rows:
        vals = []
        for t in lab:
            v = r[t]
            if v.startswith("<="):
                ub = float(v[2:])
                # the icosahedron has 20 triangles, each edge in 2: into a triangle-free support it loses >= 10
                if not (t == "Icosahedron" and tf[r["path"]] and abs(ub - 10) < 1e-6):
                    unresolved += 1
                v = v[2:]
            vals.append(float(v))
        out.append([r["path"], r["t"]] + [round(x / m, 6) for x, m in zip(vals, t_m)])
    # endpoint check: t = 0 and t = 1 must reproduce the profiles of the start and end cores
    prof = {l: a[:, j] / t_m for j, l in enumerate(lab)}
    for name, start, end, _ in meta:
        ends = [r for r in out if r[0] == name and r[1] in ("0.00", "1.00")]
        for r, core in zip(ends, (start, end)):
            err = np.abs(np.array(r[2:]) - prof[core]).max()
            print(f"{name:16s} t={r[1]}  matches {core:9s}: max deviation {err:.2e}")
            assert err < 1e-6, (name, r[1], core, err)
    with open(ROOT / "data" / "continuous_paths.csv", "w", newline="") as f:
        csv.writer(f).writerows([["path", "t"] + lab] + out)
    targets.unlink()
    print(len(out), "weighted targets;", unresolved, "entries still only upper bounds")


if __name__ == "__main__":
    main()
