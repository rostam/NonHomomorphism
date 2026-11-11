//! CLI experiment runner for |G,H|_0. The engine itself lives in `src/lib.rs`.

use std::time::Instant;

use nonhom_param::*;

// ── Experiment runner ────────────────────────────────────────────────────────

fn run(label: &str, g: &Graph, h: &Graph) -> std::time::Duration {
    let t = Instant::now();
    let val = nonhom_param(g, h);
    let elapsed = t.elapsed();
    println!(
        "{:<52} |G,H|_0 = {:<4}  (|V(G)|={}, |E(G)|={}, |V(H)|={}, |E(H)|={})  [{:.3?}]",
        label,
        val,
        g.n,
        g.edge_count(),
        h.n,
        h.edge_count(),
        elapsed
    );
    elapsed
}

fn main() {
    println!("=== Non-homomorphism parameter |G,H|_0 ===\n");
    println!("Using {} threads\n", std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1));

    let timeout = std::time::Duration::from_secs(300);

    let k2 = complete(2);
    let k3 = complete(3);
    let k4 = complete(4);
    let k5 = complete(5);
    let c5 = cycle(5);
    let c7 = cycle(7);
    let pet = petersen();

    println!("── Classic cases ──────────────────────────────────────────");
    run("C5 → K2", &c5, &k2);
    run("C7 → K2", &c7, &k2);
    run("Petersen → K3", &pet, &k3);
    run("Petersen → K4", &pet, &k4);
    run("Petersen → C5", &pet, &c5);
    run("K4 → K3", &k4, &k3);
    run("K5 → K3", &k5, &k3);
    run("K5 → K4", &k5, &k4);

    println!("\n── Series 1: C_n → K3 ─────────────────────────────────────");
    for n in [5, 7, 9, 11, 13, 15, 17, 19, 21, 25, 30, 35, 40] {
        let g = cycle(n);
        let label = format!("C{n} → K3");
        let elapsed = run(&label, &g, &k3);
        if elapsed > timeout {
            println!("  >> 5-min limit hit, stopping series.");
            break;
        }
    }

    println!("\n── Series 2: K_n → K3 ─────────────────────────────────────");
    for n in [4, 5, 6, 7, 8, 9, 10, 11] {
        let g = complete(n);
        let label = format!("K{n} → K3");
        let elapsed = run(&label, &g, &k3);
        if elapsed > timeout {
            println!("  >> 5-min limit hit, stopping series.");
            break;
        }
    }

    println!("\n── Series 3: Grid(r×r) → K3 ───────────────────────────────");
    for r in [2, 3, 4, 5, 6, 7] {
        let g = grid(r, r);
        if g.n > 64 {
            break;
        }
        let label = format!("Grid({r}×{r}) → K3");
        let elapsed = run(&label, &g, &k3);
        if elapsed > timeout {
            println!("  >> 5-min limit hit, stopping series.");
            break;
        }
    }

    println!("\n── Series 4: Circulant(n,{{1,floor(n/2)-1}}) → K3 ─────────");
    for n in [10, 12, 14, 16, 18, 20, 24, 28, 32] {
        if n > 64 {
            break;
        }
        let j = n / 2 - 1;
        let g = circulant(n, &[1, j]);
        let label = format!("Circ({n},{{1,{j}}}) → K3");
        let elapsed = run(&label, &g, &k3);
        if elapsed > timeout {
            println!("  >> 5-min limit hit, stopping series.");
            break;
        }
    }

    println!("\n── Series 5: Dense circulants → K3 ────────────────────────");
    for (n, jumps) in [
        (10usize, vec![1usize, 2, 3, 4]),
        (12, vec![1, 2, 3, 4, 5]),
        (15, vec![1, 2, 3, 4, 5, 6, 7]),
        (18, vec![1, 2, 3, 4, 5, 6, 7, 8]),
        (20, vec![1, 2, 3, 4, 5, 6, 7, 8, 9]),
        (24, vec![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
    ] {
        if n > 64 {
            break;
        }
        let g = circulant(n, &jumps);
        let label = format!("DenseCirc({n}) → K3");
        let elapsed = run(&label, &g, &k3);
        if elapsed > timeout {
            println!("  >> 5-min limit hit, stopping series.");
            break;
        }
    }

    println!("\n── Series 6: K_{{a,b}} → K2 (bipartite, expect 0) ─────────");
    for (a, b) in [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 8)] {
        let g = bipartite_complete(a, b);
        if g.n > 64 {
            break;
        }
        let label = format!("K_{{{a},{b}}} → K2");
        let elapsed = run(&label, &g, &k2);
        if elapsed > timeout {
            println!("  >> 5-min limit hit, stopping series.");
            break;
        }
    }

    println!("\n── Series 7: Petersen → K_n ───────────────────────────────");
    for n in [2, 3, 4, 5] {
        let h = complete(n);
        let label = format!("Petersen → K{n}");
        run(&label, &pet, &h);
    }

    // ── Petersen + one edge ─────────────────────────────────────────────────
    {
        println!("\n── Petersen + one edge ─────────────────────────────────────");
        let pet_plus = petersen_plus_one_edge();
        println!(
            "  PetGraphPlusOneEdge: {} vertices, {} edges (Petersen had {})",
            pet_plus.n, pet_plus.edge_count(), petersen().edge_count()
        );
        // Show adjacency of the added vertices for clarity
        print!("  Neighbours of 0 after adding edge 0-2: {{");
        let mut mask = pet_plus.adj[0];
        let mut first = true;
        while mask != 0 {
            let v = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if !first { print!(", "); }
            print!("{v}");
            first = false;
        }
        println!("}}");
        run("PetGraphPlusOneEdge → K3", &pet_plus, &k3);
        run("PetGraphPlusOneEdge → K2", &pet_plus, &k2);
        run("PetGraphPlusOneEdge → K4", &pet_plus, &k4);
        run("PetGraphPlusOneEdge → C5", &pet_plus, &c5);
    }

    // ── New uncommon / interesting graphs ───────────────────────────────────

    println!("\n── Series 8: Mycielski M(k) — χ=k, triangle-free ──────────");
    // M(k) → K_{k-1}: requires removing edges (χ too high for K_{k-1})
    // M(k) → K_k:     = 0 (k-colourable)
    {
        let m3 = mycielski(3); // C5
        let m4 = mycielski(4); // Grötzsch, 11 verts
        let m5 = mycielski(5); // 23 verts
        run("M(3)=C5  → K2  (odd, expect 1)",   &m3, &k2);
        run("M(3)=C5  → K3  (3-chrom, expect 0)",&m3, &k3);
        run("M(4)=Grötzsch → K3 (4-chrom→K3?)", &m4, &k3);
        run("M(4)=Grötzsch → K4 (expect 0)",     &m4, &k4);
        run("M(5) → K4 (5-chrom, expect >0)",    &m5, &k4);
        run("M(5) → K5 (expect 0)",              &m5, &k5);
    }

    println!("\n── Series 9: Kneser K(n,2) — χ = n−2 ─────────────────────");
    {
        // K(5,2) = Petersen, χ=3
        // K(6,2): 15 verts, χ=4
        // K(7,2): 21 verts, χ=5
        let kn52 = kneser(5, 2);
        let kn62 = kneser(6, 2);
        let kn72 = kneser(7, 2);
        run("K(5,2)=Petersen → K3 (χ=3, exp 0)", &kn52, &k3);
        run("K(6,2) → K3  (χ=4, exp >0)",        &kn62, &k3);
        run("K(6,2) → K4  (χ=4, exp 0)",         &kn62, &k4);
        run("K(7,2) → K4  (χ=5, exp >0)",        &kn72, &k4);
        run("K(7,2) → K5  (χ=5, exp 0)",         &kn72, &k5);
    }

    println!("\n── Series 10: Generalized Petersen GP(n,k) → K3 ───────────");
    for (n, k) in [(5,2),(6,2),(7,2),(8,3),(10,2),(10,3),(12,4),(15,4),(20,4)] {
        if 2 * n > 64 { break; }
        let g = gen_petersen(n, k);
        let label = format!("GP({n},{k}) → K3");
        let elapsed = run(&label, &g, &k3);
        if elapsed > timeout { println!("  >> 5-min limit hit."); break; }
    }

    println!("\n── Series 11: Platonic solids ──────────────────────────────");
    {
        let tet  = complete(4);          // tetrahedron = K4
        let oct  = octahedron();         // K_{2,2,2}
        let ico  = icosahedron();
        let dod  = dodecahedron();
        run("Tetrahedron (K4) → K3",    &tet, &k3);
        run("Octahedron → K3",          &oct, &k3);
        run("Octahedron → K4",          &oct, &k4);
        run("Icosahedron → K2",         &ico, &k2);
        run("Icosahedron → K3",         &ico, &k3);
        run("Icosahedron → K4",         &ico, &k4);
        run("Dodecahedron → K2",        &dod, &k2);
        run("Dodecahedron → K3",        &dod, &k3);
        run("Dodecahedron → K4",        &dod, &k4);
    }

    println!("\n── Series 12: Cage / symmetric graphs ──────────────────────");
    {
        let hea = heawood();       // (3,6)-cage, bipartite
        let mob = mobius_kantor(); // GP(8,3), bipartite
        let pap = pappus();        // 18 v, bipartite
        run("Heawood (14v,bip) → K2",      &hea, &k2);
        run("Heawood → K3",                &hea, &k3);
        run("Möbius–Kantor (16v,bip) → K2",&mob, &k2);
        run("Möbius–Kantor → K3",          &mob, &k3);
        run("Pappus (18v,bip) → K2",       &pap, &k2);
        run("Pappus → K3",                 &pap, &k3);
    }

    println!("\n── Series 13: Paley P(13) — self-complementary, s.r.(13,6,2,3)");
    {
        let p13 = paley_13();
        run("Paley(13) → K2", &p13, &k2);
        run("Paley(13) → K3", &p13, &k3);
        run("Paley(13) → K4", &p13, &k4);
        run("Paley(13) → K5", &p13, &k5);
    }

    println!("\n── Series 14: χ reduction — how many edges break the colour bound?");
    {
        // For each (G, target chromatic number t), compute |G, K_t|_0
        let cases: &[(&str, Graph, usize)] = &[
            ("Petersen",             petersen(),    2),
            ("Petersen",             petersen(),    3),
            ("Grötzsch (M4)",        mycielski(4),  3),
            ("Grötzsch (M4)",        mycielski(4),  4),
            ("Kneser K(6,2)",        kneser(6, 2),  3),
            ("Kneser K(6,2)",        kneser(6, 2),  4),
            ("Icosahedron",          icosahedron(), 3),
            ("Icosahedron",          icosahedron(), 4),
            ("Paley(13)",            paley_13(),    3),
            ("Paley(13)",            paley_13(),    4),
        ];
        for (name, g, t) in cases {
            let h = complete(*t);
            let label = format!("{name} → K{t}");
            run(&label, g, &h);
        }
    }

}
