import json, os, sys
from multiprocessing import Pool
import dist
H = dist.HERE
R = {}
for line in open(f"{H}/rho.jsonl"):
    r = json.loads(line); k = (r["G"], r["H"])
    if k in R: r["lo"] = max(r["lo"], R[k]["lo"]); r["hi"] = min(r["hi"], R[k]["hi"])
    R[k] = r
if __name__ == "__main__":
  pairs = [(a, b) for a, b, g in json.load(open(f"{H}/gaps.json"))]
  print(len(pairs), "gap pairs", flush=True)
  with Pool(int(sys.argv[1])) as P, open(f"{H}/rho.jsonl", "a") as f:
    for r in P.imap_unordered(dist.job, pairs):
        f.write(json.dumps(r) + "\n"); f.flush()
        print(r["G"], r["H"], round(r["lo"], 5), round(r["hi"], 5), round(r["time"], 1), flush=True)
