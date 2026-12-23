"""Distance matrices on the test cores, computed from data/alpha{suf}.csv (rows = source, columns = target).
They replace dist*.csv, dist_closure*.csv and dnorm*.csv, which were never committed."""
import numpy as np


def matrices(a, m):
    """a[i, j] = |G_i, G_j|, m[i] = e(G_i).  Returns dist, d* (shortest-path closure of dist) and d_n."""
    a = np.asarray(a, float)
    dist = np.maximum(a, a.T)
    dstar = dist.copy()
    for k in range(len(a)):
        np.minimum(dstar, dstar[:, [k]] + dstar[[k], :], out=dstar)
    q = a / np.asarray(m, float)[:, None]
    return dist, dstar, np.maximum(q, q.T)


def merged_pairs(a, cols):
    """Number of pairs of targets with the same profile on the tests `cols`, counted exactly from the integers a[cols]."""
    _, c = np.unique(np.asarray(a)[cols].T.astype(np.int64), axis=0, return_counts=True)
    return int((c * (c - 1) // 2).sum())
