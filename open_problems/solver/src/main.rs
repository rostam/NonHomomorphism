mod solver;
use nonhom_param::*;
use rayon::prelude::*;
use std::io::BufRead;
use solver::*;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args[1].as_str() {
        // batch: stdin g6 lines; target name; prints "g6 value edges"
        "batch" => {
            let h = match args[2].as_str() { "C5" => cycle(5), "K2" => complete(2), "K3" => complete(3), "C7" => cycle(7), "P" => petersen(), _ => panic!() };
            let lines: Vec<String> = std::io::stdin().lock().lines().map(|l| l.unwrap()).collect();
            let res: Vec<(String, u32, usize)> = lines.par_iter().map(|l| { let g = from_graph6(l).unwrap(); let (v, _) = exact(&g, &h, true); (l.clone(), v, g.edge_count()) }).collect();
            for (l, v, e) in res { println!("{l} {v} {e}"); }
        }
        // jaeger: stdin cubic g6; prints "g6 |L(G),L(P)| bridges"
        "jaeger" => {
            let lp = line_graph(&petersen());
            let lines: Vec<String> = std::io::stdin().lock().lines().map(|l| l.unwrap()).collect();
            let res: Vec<(String, u32, usize)> = lines.par_iter().map(|l| { let g = from_graph6(l).unwrap(); let lg = line_graph(&g); let (v, _) = exact(&lg, &lp, true); (l.clone(), v, bridges(&g)) }).collect();
            for (l, v, b) in res { println!("{l} {v} {b}"); }
        }
        // prod A B k : |A x B, K_k| alongside |A,K_k|, |B,K_k|
        "prod" => {
            let a = named(&args[2]); let b = named(&args[3]); let k: usize = args[4].parse().unwrap();
            let kk = complete(k); let p = tensor(&a, &b);
            let (va, _) = exact(&a, &kk, true); let (vb, _) = exact(&b, &kk, true);
            let t = std::time::Instant::now(); let (vp, _) = exact(&p, &kk, true);
            let (ea, eb, ep) = (a.edge_count(), b.edge_count(), p.edge_count());
            println!("{} x {} -> K{k}: |A|={va}/{ea} |B|={vb}/{eb} |AxB|={vp}/{ep}  bound=min({},{})  ratios A={:.4} B={:.4} AxB={:.4}  ({:.1?})",
                args[2], args[3], 2*eb as u32*va, 2*ea as u32*vb, va as f64/ea as f64, vb as f64/eb as f64, vp as f64/ep as f64, t.elapsed());
        }
        "jaeger_ub" => {
            let lp = line_graph(&petersen());
            for l in std::io::stdin().lock().lines() { let l = l.unwrap(); let g = from_graph6(&l).unwrap();
                let (v, _) = solver::local_search(&line_graph(&g), &lp, 200, 12345); println!("{} ub={v}", g.n); }
        }
        _ => panic!("unknown mode"),
    }
}

fn connected_without(g: &Graph, a: usize, b: usize) -> bool {
    let mut seen = 1u64 << a; let mut stack = vec![a];
    while let Some(u) = stack.pop() { let mut nb = g.adj[u];
        if u == a { nb &= !(1u64 << b); } if u == b { nb &= !(1u64 << a); }
        nb &= !seen; while nb != 0 { let w = nb.trailing_zeros() as usize; nb &= nb - 1; seen |= 1 << w; stack.push(w); } }
    seen >> b & 1 == 1
}
fn bridges(g: &Graph) -> usize { g.edges().iter().filter(|&&(a, b)| !connected_without(g, a, b)).count() }

fn named(s: &str) -> Graph {
    if let Some(n) = s.strip_prefix('K') { return complete(n.parse().unwrap()); }
    if let Some(n) = s.strip_prefix('C') { return cycle(n.parse().unwrap()); }
    if let Some(n) = s.strip_prefix('W') { let n: usize = n.parse().unwrap(); let mut g = Graph::new(n + 1);
        for i in 0..n { g.add_edge(i, (i + 1) % n); g.add_edge(i, n); } return g; }
    if let Some(k) = s.strip_prefix('M') { return mycielski(k.parse().unwrap()); }
    match s { "P" => petersen(), _ => panic!("unknown graph {s}") }
}
