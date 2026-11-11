//! Prints the diverse |G,H|_0 table for the README.
//! Run with: cargo run --release --bin table

use std::time::Instant;

use nonhom_param::*;

fn main() {
    let rows: &[(&str, &str, Graph, usize)] = &[
        // (display name, properties note, graph, vertex count)
        ("$C_5$",         "5v, 5e, χ=3",  cycle(5),       5),
        ("$C_7$",         "7v, 7e, χ=3",  cycle(7),       7),
        ("Petersen",      "10v, 15e, χ=3",petersen(),     10),
        ("Octahedron",    "6v, 12e, χ=3", octahedron(),    6),
        ("Grötzsch",      "11v, 20e, χ=4",mycielski(4),   11),
        ("Kneser K(6,2)", "15v, 45e, χ=4",kneser(6,2),   15),
        ("Icosahedron",   "12v, 30e, χ=4",icosahedron(),  12),
        ("Dodecahedron",  "20v, 30e, χ=3",dodecahedron(), 20),
        ("Paley(13)",     "13v, 39e, χ=5",paley_13(),     13),
        ("Heawood",       "14v, 21e, χ=2",heawood(),      14),
    ];

    let k2  = complete(2);
    let k3  = complete(3);
    let k4  = complete(4);
    let k5  = complete(5);
    let c5  = cycle(5);
    let pet = petersen();

    // Compute all values; use Option::None if we decide to skip large+slow entries.
    // Heuristic: skip source_n > 15 with non-complete targets that could be slow.
    // (name, target, max_source_n_allowed)  — None = always compute
    let col_targets: &[(&str, &Graph, Option<usize>)] = &[
        ("$K_2$",    &k2,  None),
        ("$K_3$",    &k3,  None),
        ("$K_4$",    &k4,  None),
        ("$K_5$",    &k5,  None),
        ("$C_5$",    &c5,  Some(20)),  // Dodecahedron (20v) included; anything larger skipped
        ("Petersen", &pet, Some(12)),  // skip if source_n > 12 (15v+ → 10v is too slow)
    ];

    println!("Computing table… (this may take a few minutes)");
    println!();

    // header
    print!("| G \\ H |");
    for (cname, _, _) in col_targets { print!(" {cname} |"); }
    println!();
    print!("|:---|");
    for _ in col_targets { print!(":---:|"); }
    println!();

    for (rname, _note, rg, rn) in rows {
        print!("| {rname} |");
        for (_, cg, max_n) in col_targets {
            let skip = max_n.map_or(false, |lim| *rn > lim);
            if skip {
                print!(" — |");
            } else {
                let t0 = Instant::now();
                let v = nonhom_param(rg, cg);
                let elapsed = t0.elapsed();
                eprint!("  {rname} → target({})v  = {v}  [{:.2?}]\n", cg.n, elapsed);
                print!(" {v} |");
            }
        }
        println!();
    }

    println!();
    println!("Done.");
}
