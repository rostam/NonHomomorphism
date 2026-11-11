// Numerical checks for open_problems/generalizations/README.md.
// Standalone: rustc -O verify.rs && ./verify
// Exact |G,H| by branch and bound; all instances are small.
#[derive(Clone)]
struct G { n: usize, a: Vec<Vec<bool>>, nb: Vec<Vec<usize>> }
impl G {
    fn new(n: usize) -> G { G { n, a: vec![vec![false; n]; n], nb: vec![vec![]; n] } }
    fn add(&mut self, u: usize, v: usize) { if u != v && !self.a[u][v] { self.a[u][v] = true; self.a[v][u] = true; self.nb[u].push(v); self.nb[v].push(u); } }
    fn m(&self) -> usize { self.nb.iter().map(|x| x.len()).sum::<usize>() / 2 }
    fn edges(&self) -> Vec<(usize, usize)> { let mut e = vec![]; for u in 0..self.n { for &v in &self.nb[u] { if u < v { e.push((u, v)); } } } e }
    fn deg(&self, v: usize) -> usize { self.nb[v].len() }
    fn connected(&self) -> bool { if self.n == 0 { return true; } let mut seen = vec![false; self.n]; let mut st = vec![0]; seen[0] = true; let mut c = 1;
        while let Some(u) = st.pop() { for &v in &self.nb[u] { if !seen[v] { seen[v] = true; c += 1; st.push(v); } } } c == self.n }
    fn bipartite(&self) -> bool { let mut col = vec![2u8; self.n]; for s in 0..self.n { if col[s] != 2 { continue; } col[s] = 0; let mut st = vec![s];
        while let Some(u) = st.pop() { for &v in &self.nb[u] { if col[v] == 2 { col[v] = 1 - col[u]; st.push(v); } else if col[v] == col[u] { return false; } } } } true }
}
fn complete(n: usize) -> G { let mut g = G::new(n); for i in 0..n { for j in 0..i { g.add(i, j); } } g }
fn circ(n: usize, js: &[usize]) -> G { let mut g = G::new(n); for i in 0..n { for &j in js { g.add(i, (i + j) % n); } } g }
fn cycle(n: usize) -> G { circ(n, &[1]) }
fn petersen() -> G { let mut g = G::new(10); for i in 0..5 { g.add(i, (i + 1) % 5); g.add(i, i + 5); g.add(5 + i, 5 + (i + 2) % 5); } g }
fn cart(g: &G, h: &G) -> G { let mut p = G::new(g.n * h.n); for x in 0..g.n { for y in 0..h.n { for &x2 in &g.nb[x] { p.add(x * h.n + y, x2 * h.n + y); } for &y2 in &h.nb[y] { p.add(x * h.n + y, x * h.n + y2); } } } p }
fn tensor(g: &G, h: &G) -> G { let mut p = G::new(g.n * h.n); for x in 0..g.n { for y in 0..h.n { for &x2 in &g.nb[x] { for &y2 in &h.nb[y] { p.add(x * h.n + y, x2 * h.n + y2); } } } } p }
fn blowup(g: &G, t: usize) -> G { let mut p = G::new(g.n * t); for (u, v) in g.edges() { for i in 0..t { for j in 0..t { p.add(u * t + i, v * t + j); } } } p }
fn line(g: &G) -> G { let e = g.edges(); let mut l = G::new(e.len()); for i in 0..e.len() { for j in 0..i { let (a, b) = e[i]; let (c, d) = e[j]; if a == c || a == d || b == c || b == d { l.add(i, j); } } } l }
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize } }
fn random_connected(n: usize, pct: usize, r: &mut Rng) -> G { loop { let mut g = G::new(n); for i in 0..n { for j in 0..i { if r.below(100) < pct { g.add(i, j); } } } if g.connected() && g.m() > 0 { return g; } } }

struct S<'a> { g: &'a G, h: &'a G, ord: Vec<usize>, cnt: Vec<Vec<u32>>, asg: Vec<usize>, best: u32, vt: bool, stop: u32, sol: Vec<usize> }
impl<'a> S<'a> {
    fn rec(&mut self, i: usize, cost: u32) {
        if self.best <= self.stop { return; }
        if i == self.g.n { if cost < self.best { self.best = cost; self.sol = self.asg.clone(); } return; }
        let mut lb = cost; for &v in &self.ord[i..] { lb += *self.cnt[v].iter().min().unwrap(); }
        if lb >= self.best { return; }
        let v = self.ord[i]; let k = self.h.n;
        let mut vals: Vec<usize> = (0..if i == 0 && self.vt { 1 } else { k }).collect(); vals.sort_by_key(|&c| self.cnt[v][c]);
        for c in vals { let nc = cost + self.cnt[v][c]; if nc >= self.best { continue; }
            self.asg[v] = c;
            for &w in &self.g.nb[v] { if self.asg[w] == usize::MAX { for d in 0..k { if !self.h.a[c][d] { self.cnt[w][d] += 1; } } } }
            self.rec(i + 1, nc);
            for &w in &self.g.nb[v] { if self.asg[w] == usize::MAX { for d in 0..k { if !self.h.a[c][d] { self.cnt[w][d] -= 1; } } } }
            self.asg[v] = usize::MAX; }
    }
}
// min(|G,H|, ub).  vt: H is vertex-transitive (first vertex fixed).
fn nhf(g: &G, h: &G, ub: u32, vt: bool) -> u32 { nhf_full(g, h, ub, vt, 0).0 }
// stop: return as soon as a solution of cost <= stop is found (upper-bound check only).
fn nhf_full(g: &G, h: &G, ub: u32, vt: bool, stop: u32) -> (u32, Vec<usize>) {
    let mut ord = vec![]; let mut inq = vec![false; g.n];
    for _ in 0..g.n { let v = (0..g.n).filter(|&v| !inq[v]).max_by_key(|&v| (g.nb[v].iter().filter(|&&w| inq[w]).count(), g.deg(v))).unwrap(); inq[v] = true; ord.push(v); }
    let mut s = S { g, h, ord, cnt: vec![vec![0; h.n]; g.n], asg: vec![usize::MAX; g.n], best: ub, vt, stop, sol: vec![] }; s.rec(0, 0); (s.best, s.sol)
}
fn tur(n: usize, r: usize) -> usize { let q = n / r; let s = n % r; n * (n - 1) / 2 - (s * (q + 1) * q / 2 + (r - s) * q * q.saturating_sub(1) / 2) } // t(n,r)
fn tdef(n: usize, r: usize) -> usize { n * n.saturating_sub(1) / 2 - tur(n, r) } // C(n,2)-t(n,r)

fn main() {
    let arg = std::env::args().nth(1).unwrap_or("all".into());
    let on = |s: &str| arg == "all" || arg == s;
    let mut r = Rng(0x9E3779B97F4A7C15);
    let c712 = circ(7, &[1, 2]); let p = petersen();
    let targets: Vec<(&str, G)> = vec![("K2", complete(2)), ("K3", complete(3)), ("K4", complete(4)), ("C5", cycle(5)), ("C7", cycle(7)), ("C7(1,2)", c712.clone()), ("C9(1,2)", circ(9, &[1, 2]))];
    if on("cart") {
        println!("== T2 Cartesian products, hom-idempotent targets ==");
        let mut tot = 0; let mut bad = 0; let mut nfull = 0;
        for _ in 0..60 { let a = random_connected(3 + r.below(3), 50 + r.below(40), &mut r); let b = random_connected(3 + r.below(2), 50 + r.below(40), &mut r); let pr = cart(&a, &b);
            for (nm, k) in &targets { let x = nhf(&a, k, u32::MAX, true); let y = nhf(&b, k, u32::MAX, true); let want = b.n as u32 * x + a.n as u32 * y; let full = pr.n <= 12; if full { nfull += 1; } let got = nhf_full(&pr, k, want + 1, true, if full { 0 } else { want }).0; tot += 1;
                if got != want { bad += 1; println!("  MISMATCH {} |G|={} |H|={} want {} got {}", nm, a.n, b.n, want, got); } } }
        println!("  random pairs x 7 targets: {} checks ({} with full lower-bound search, rest upper bound only), {} mismatches", tot, nfull, bad);
        for (gn, a, b) in [("C3[]C5", cycle(3), cycle(5)), ("C5[]C5", cycle(5), cycle(5)), ("C3[]C7", cycle(3), cycle(7)), ("P[]K2", p.clone(), complete(2)), ("P[]C3", p.clone(), cycle(3)), ("K4[]K4", complete(4), complete(4)), ("C5[]K4", cycle(5), complete(4))] {
            let pr = cart(&a, &b);
            for (nm, k) in &targets { let x = nhf(&a, k, u32::MAX, true); let y = nhf(&b, k, u32::MAX, true); let want = b.n as u32 * x + a.n as u32 * y; let got = nhf_full(&pr, k, want + 1, true, want).0;
                println!("  |{},{}| <= {}  (formula {}){}", gn, nm, got, want, if got == want { "" } else { "  MISMATCH" }); } }
        println!("== T2 non-hom-idempotent target P (Petersen) ==");
        for (gn, a, b) in [("P[]K2", p.clone(), complete(2)), ("C5[]K2", cycle(5), complete(2))] {
            let pr = cart(&a, &b); let x = nhf(&a, &p, u32::MAX, true); let y = nhf(&b, &p, u32::MAX, true); let want = b.n as u32 * x + a.n as u32 * y; let got = nhf(&pr, &p, 40, true);
            println!("  |{},P| = {}  (additive value {})", gn, got, want); }
        let mut strict = 0; let mut tot = 0;
        for _ in 0..40 { let a = random_connected(4 + r.below(2), 50 + r.below(40), &mut r); let b = random_connected(2 + r.below(2), 60, &mut r); if a.n * b.n > 12 { continue; } let pr = cart(&a, &b);
            let x = nhf(&a, &p, u32::MAX, true); let y = nhf(&b, &p, u32::MAX, true); let want = b.n as u32 * x + a.n as u32 * y; let got = nhf(&pr, &p, 100, true); tot += 1; assert!(got >= want); if got > want { strict += 1; } }
        println!("  random pairs into P: {} checks, {} strictly above the additive value", tot, strict);
    }
    if on("blow") {
        println!("== T3 blow-ups ==");
        let mut tot = 0; let mut bad = 0;
        let mut ts = targets.clone_from_slice_hack(); ts.push(("P", p.clone()));
        for _ in 0..40 { let a = random_connected(4 + r.below(3), 50 + r.below(40), &mut r); for t in 2..=3 { if a.n * t > 15 { continue; } let bl = blowup(&a, t);
            for (nm, k) in &ts { let x = nhf(&a, k, u32::MAX, true); let want = (t * t) as u32 * x; let got = nhf(&bl, k, want + 1, true); tot += 1; if got != want { bad += 1; println!("  MISMATCH {} t={} want {} got {}", nm, t, want, got); } } } }
        println!("  {} checks, {} mismatches", tot, bad);
    }
    if on("line") {
        println!("== T4 line graphs of arbitrary graphs ==");
        // r = 2: exact formula with Eulerian/odd correction; C5 target for the correction cases
        let mut tot = 0; let mut bad = 0; let mut eo = 0; let mut eo_c5_plus = 0; let mut eo_c5_zero = 0;
        let (k2, k3, k4, c5) = (complete(2), complete(3), complete(4), cycle(5));
        let mut st = [[0u32; 3]; 2]; // [r-3][0: hypothesis holds & ok, 1: hypothesis holds & bad, 2: hypothesis fails & excess>0]
        let mut fail_no_excess = [0u32; 2]; let mut maxex = [0u32; 2];
        for it in 0..400 { let n = 4 + r.below(4); let a = if it < 40 { complete(3 + it % 5) } else { random_connected(n, 30 + r.below(60), &mut r) }; if a.m() > 16 { continue; }
            let l = line(&a); let base: u32 = (0..a.n).map(|v| tdef(a.deg(v), 2) as u32).sum();
            let euler_odd = (0..a.n).all(|v| a.deg(v) % 2 == 0) && a.m() % 2 == 1;
            let want = base + euler_odd as u32; let got = nhf(&l, &k2, want + 1, true); tot += 1; if got != want { bad += 1; println!("  MISMATCH r=2 n={} m={} want {} got {}", a.n, a.m(), want, got); }
            if euler_odd { eo += 1; let g5 = nhf(&l, &c5, want + 1, true); if g5 == want { eo_c5_plus += 1; } else { assert!(g5 == base); eo_c5_zero += 1; } }
            for (ri, k) in [(0usize, &k3), (1, &k4)] { let rr = ri + 3; let base: u32 = (0..a.n).map(|v| tdef(a.deg(v), rr) as u32).sum();
                let hyp = a.bipartite() || (0..a.n).all(|v| a.deg(v) % rr != 0);
                let got = nhf(&l, k, base + 40, true); assert!(got >= base);
                if hyp { if got == base { st[ri][0] += 1; } else { st[ri][1] += 1; println!("  MISMATCH r={} hyp holds, base {} got {}", rr, base, got); } }
                else if got > base { st[ri][2] += 1; maxex[ri] = maxex[ri].max(got - base); } else { fail_no_excess[ri] += 1; } } }
        println!("  r=2 formula (with Eulerian-odd +1): {} graphs, {} mismatches; {} Eulerian-odd cases", tot, bad, eo);
        println!("  Eulerian-odd cases with target C5: +1 persists in {}, disappears in {}", eo_c5_plus, eo_c5_zero);
        for ri in 0..2 { println!("  r={}: hypothesis (bipartite or r∤deg) holds: {} exact, {} not; hypothesis fails: {} exact anyway, {} with excess (max excess {})", ri + 3, st[ri][0], st[ri][1], fail_no_excess[ri], st[ri][2], maxex[ri]); }
    }
    if on("lin") {
        println!("== T4' clique-partitioned graphs (line graphs of linear hypergraphs) ==");
        // cyclic Latin square graph LS(n): cells (i,j) of Z_n^2, adjacent if same row, column or symbol i+j.
        for n in [3usize, 4, 5] { let mut g = G::new(n * n); for i in 0..n { for j in 0..n { for i2 in 0..n { for j2 in 0..n { if (i, j) != (i2, j2) && (i == i2 || j == j2 || (i + j) % n == (i2 + j2) % n) { g.add(i * n + j, i2 * n + j2); } } } } }
            for (nm, k, rr) in [("K2", complete(2), 2usize), ("K3", complete(3), 3), ("C5", cycle(5), 2), ("K4", complete(4), 4)] { if n == 5 && (rr == 4 || nm == "C5") { continue; }
                let base = (3 * n * tdef(n, rr)) as u32; let got = nhf(&g, &k, base + 30, true);
                println!("  cyclic Latin square graph n={} -> {}: {}  (clique bound {}){}", n, nm, got, base, if got == base { "" } else { "  above bound" }); } }
        // Sudoku graph 9x9 -> K3: explicit colouring (i + floor(j/3)) mod 3 meets the bound 162
        let mut mono = 0; for a in 0..81 { for b in 0..a { let (i, j, i2, j2) = (a / 9, a % 9, b / 9, b % 9); let adj = i == i2 || j == j2 || (i / 3 == i2 / 3 && j / 3 == j2 / 3); if adj && (i + j / 3) % 3 == (i2 + j2 / 3) % 3 { mono += 1; } } }
        println!("  Sudoku graph -> K3: colouring (i+floor(j/3)) mod 3 has {} monochromatic edges; row+column clique bound {}", mono, 18 * tdef(9, 3));
    }
    if on("gamma") {
        println!("== T5 balanced factor: loads of f+g on G[]C_m ==");
        let w5 = { let mut x = G::new(5); for i in 0..4 { x.add(i, (i + 1) % 4); x.add(4, i); } x };
        let gp = { let mut x = G::new(14); for i in 0..7 { x.add(i, (i + 1) % 7); x.add(i, i + 7); x.add(7 + i, 7 + (i + 2) % 7); } x }; // GP(7,2)
        for (gn, g, m) in [("P", p.clone(), 3usize), ("C7", cycle(7), 3), ("W5", w5, 3), ("K_{2,3}", { let mut x = G::new(5); for i in 0..2 { for j in 2..5 { x.add(i, j); } } x }, 3), ("C7", cycle(7), 5), ("C9", cycle(9), 5), ("GP(7,2)", gp, 5), ("random", random_connected(7, 25, &mut r), 5)] {
            let h = cycle(m); let (c, f) = nhf_full(&g, &h, 1, true, 0); if c != 0 { println!("  {} does not map to C{}, skipped", gn, m); continue; }
            let mut lf = vec![0usize; m]; for (u, v) in g.edges() { let d = (f[v] + m - f[u]) % m; lf[if d == 1 { f[u] } else { f[v] }] += 1; }
            let pr = cart(&g, &h); let mut load = vec![0usize; m];
            for (a, b) in pr.edges() { let (ca, cb) = ((f[a / m] + a % m) % m, (f[b / m] + b % m) % m); let d = (cb + m - ca) % m; assert!(d == 1 || d == m - 1); load[if d == 1 { ca } else { cb }] += 1; }
            println!("  {} -> C{} loads {:?};  {}[]C{} -> C{} loads {:?}, |E|/m = {}", gn, m, lf, gn, m, m, load, pr.m() / m); }
    }
    if on("tensor") {
        println!("== T6 tensor bound with vertex-transitive, not arc-transitive second factor ==");
        let prism = cart(&cycle(3), &complete(2)); let k2 = complete(2); let k3 = complete(3);
        for (gn, g, hn, h) in [("K3", complete(3), "prism", prism.clone()), ("K3", complete(3), "C7(1,2)", c712.clone()), ("C5", cycle(5), "C7(1,2)", c712.clone()), ("C7", cycle(7), "C7(1,2)", c712.clone()), ("C5", cycle(5), "prism", prism.clone()), ("K3", complete(3), "C8(1,2)", circ(8, &[1, 2])), ("K3", complete(3), "C9(1,3)", circ(9, &[1, 3])), ("K3", complete(3), "C10(1,2)", circ(10, &[1, 2]))] {
            let t = tensor(&g, &h); let x = nhf(&g, &k2, u32::MAX, true); let bound = 2 * h.m() as u32 * x; let other = 2 * g.m() as u32 * nhf(&h, &k2, u32::MAX, true); let got = nhf(&t, &k2, bound.min(other) + 1, true);
            println!("  |{} x {}, K2| = {}   bounds: 2|E(H)||G,K2| = {}, 2|E(G)||H,K2| = {}", gn, hn, got, bound, other); }
        for (gn, g, hn, h) in [("K4", complete(4), "C7(1,2)", c712.clone()), ("K4", complete(4), "C8(1,2)", circ(8, &[1, 2]))] {
            let t = tensor(&g, &h); let x = nhf(&g, &k3, u32::MAX, true); let bound = 2 * h.m() as u32 * x; let other = 2 * g.m() as u32 * nhf(&h, &k3, u32::MAX, true); let got = nhf(&t, &k3, bound.min(other) + 1, true);
            println!("  |{} x {}, K3| = {}   bounds: {} , {}", gn, hn, got, bound, other); }
    }
}
trait Hack { fn clone_from_slice_hack(&self) -> Vec<(&'static str, G)>; }
impl Hack for Vec<(&'static str, G)> { fn clone_from_slice_hack(&self) -> Vec<(&'static str, G)> { self.iter().map(|(a, b)| (*a, b.clone())).collect() } }
