//! Exact weighted Max-H-Col oracle for circular cliques, by branch and bound.
//! min over f: Z_P -> Z_R of sum of w(dist) over edges of K_{P/Q} broken in K_{R/S}.
//! usage: bb P Q R S UB w_Q w_{Q+1} ... w_{floor(P/2)}
//! Prints "MIN <value> <proved:0|1>" and the map. With UB = the heuristic value, if nothing
//! strictly better exists the answer is UB (the heuristic was optimal).
use std::env;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

static GBEST: AtomicU64 = AtomicU64::new(0);
fn gbest() -> f64 { f64::from_bits(GBEST.load(Ordering::Relaxed)) }
fn set_gbest(x: f64) { let mut cur = GBEST.load(Ordering::Relaxed); while x < f64::from_bits(cur) { match GBEST.compare_exchange(cur, x.to_bits(), Ordering::Relaxed, Ordering::Relaxed) { Ok(_) => break, Err(c) => cur = c } } }

#[derive(Clone)]
struct S {
    p: usize, r: usize,
    order: Vec<usize>,
    nbr: Vec<Vec<(usize, f64)>>,
    adj: Vec<Vec<bool>>,
    f: Vec<usize>,
    assigned: Vec<bool>,
    cost: Vec<Vec<f64>>,
    best: f64,
    best_f: Vec<usize>,
    nodes: u64,
    wq: f64,
    adjl: Vec<Vec<usize>>,
    first: bool,
    best0: f64,
}

impl S {
    /// Viterbi along the remaining tight path order[depth..]: V[a] = best cost of the rest given f(order[depth]) = a.
    fn path_dp(&self, depth: usize) -> Vec<f64> {
        let r = self.r;
        let rest = &self.order[depth..];
        let last = *rest.last().unwrap();
        let mut v: Vec<f64> = self.cost[last].clone();
        for k in (0..rest.len() - 1).rev() {
            let u = rest[k];
            // m0 = min_b v[b] (pay wq if not adjacent), m_adj[a] = min over b adjacent to a of v[b]
            let m0 = v.iter().cloned().fold(f64::INFINITY, f64::min) + self.wq;
            let mut nv = vec![0.0; r];
            for a in 0..r {
                let mut m = m0;
                for &b in &self.adjl[a] { if v[b] < m { m = v[b]; } }
                nv[a] = self.cost[u][a] + m;
            }
            v = nv;
        }
        v
    }
    fn assign(&mut self, v: usize, a: usize, sign: f64) {
        for k in 0..self.nbr[v].len() {
            let (u, w) = self.nbr[v][k];
            if self.assigned[u] { continue; }
            for b in 0..self.r {
                if !self.adj[a][b] { self.cost[u][b] += sign * w; }
            }
        }
    }
    fn go(&mut self, depth: usize, cur: f64) {
        self.nodes += 1;
        if depth == self.p {
            if cur < gbest() - 1e-12 { set_gbest(cur); self.best = cur; self.best_f = self.f.clone(); }
            return;
        }
        if self.first && gbest() < self.best0 - 1e-12 { return; }
        let dp = self.path_dp(depth);
        let v = self.order[depth];
        // symmetry: f(order[0]) = 0 (vertex-transitive target); f(order[1]) <= r/2 (reflection fixing 0)
        let mut cols: Vec<usize> = if depth == 0 { vec![0] } else if depth == 1 { (0..=self.r / 2).collect() } else { (0..self.r).collect() };
        let cv = self.cost[v].clone();
        cols.sort_by(|&x, &y| dp[x].partial_cmp(&dp[y]).unwrap());
        for a in cols {
            if cur + dp[a] >= gbest() - 1e-12 { break; }
            let nc = cur + cv[a];
            self.f[v] = a; self.assigned[v] = true;
            self.assign(v, a, 1.0);
            self.go(depth + 1, nc);
            self.assign(v, a, -1.0);
            self.assigned[v] = false;
        }
    }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let p: usize = a[1].parse().unwrap();
    let q: usize = a[2].parse().unwrap();
    let r: usize = a[3].parse().unwrap();
    let s: usize = a[4].parse().unwrap();
    let ub: f64 = a[5].parse().unwrap();
    let first = env::var("BB_FIRST").is_ok();
    let ws: Vec<f64> = a[6..].iter().map(|x| x.parse().unwrap()).collect();
    assert_eq!(ws.len(), p / 2 - q + 1);
    let cd = |x: usize, y: usize, n: usize| { let d = (x + n - y) % n; d.min(n - d) };
    let mut nbr = vec![Vec::new(); p];
    for u in 0..p { for v in 0..p {
        if u == v { continue; }
        let d = cd(u, v, p);
        if d >= q { nbr[u].push((v, ws[d - q])); }
    }}
    let adj: Vec<Vec<bool>> = (0..r).map(|x| (0..r).map(|y| { let d = cd(x, y, r); d >= s }).collect()).collect();
    let order: Vec<usize> = (0..p).map(|t| (t * q) % p).collect();
    let mut st = S { p, r, order, nbr, adj, f: vec![0; p], assigned: vec![false; p],
        cost: vec![vec![0.0; r]; p], best: ub + 1e-12, best_f: vec![], nodes: 0, wq: ws[0], adjl: Vec::new(), first, best0: ub + 1e-12 };
    st.adjl = (0..r).map(|a| (0..r).filter(|&b| st.adj[a][b]).collect()).collect();
    set_gbest(f64::INFINITY); GBEST.store((ub + 1e-12).to_bits(), Ordering::Relaxed);
    // fixed prefix: order[0] -> 0, order[1] -> a1 <= r/2, order[2] -> a2
    let mut jobs = Vec::new();
    for a1 in 0..=r / 2 { for a2 in 0..r { jobs.push((a1, a2)); } }
    let jobs = Arc::new(Mutex::new(jobs));
    let results = Arc::new(Mutex::new(Vec::new()));
    let nth = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(4);
    let mut hs = Vec::new();
    for _ in 0..nth {
        let (jobs, results, base) = (jobs.clone(), results.clone(), st.clone());
        hs.push(std::thread::spawn(move || {
            loop {
                let job = { jobs.lock().unwrap().pop() };
                let Some((a1, a2)) = job else { break };
                let mut s = base.clone();
                let mut cur = 0.0;
                for (d, a) in [(0usize, 0usize), (1, a1), (2, a2)] {
                    let v = s.order[d];
                    cur += s.cost[v][a];
                    s.f[v] = a; s.assigned[v] = true; s.assign(v, a, 1.0);
                }
                s.go(3, cur);
                results.lock().unwrap().push((s.best, s.best_f.clone(), s.nodes));
            }
        }));
    }
    for h in hs { h.join().unwrap(); }
    let res = results.lock().unwrap();
    let nodes: u64 = res.iter().map(|x| x.2).sum();
    let best = res.iter().filter(|x| !x.1.is_empty()).min_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    match best {
        Some((v, f, _)) => { println!("MIN {:.12} 1", v); println!("NODES {}", nodes); println!("MAP {:?}", f); }
        None => { println!("MIN {:.12} 0", ub); println!("NODES {}", nodes); }
    }
}
