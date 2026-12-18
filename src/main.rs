//! Runs all test cases and prints a table. Exit code 1 if a result differs from the expected one.
//!
//! Usage: qedsweeper [--max-states N] [--threads N] [--only PREFIX] [--verbose]
//! `--only` runs only the cases whose name starts with PREFIX.

use qedsweeper::{cases, Kind, Limits};

fn main() {
    let mut lim = Limits::default();
    let mut verbose = false;
    let mut only = String::new();
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--max-states" => lim.max_states = it.next().and_then(|v| v.parse().ok()).expect("--max-states N"),
            "--threads" => lim.threads = it.next().and_then(|v| v.parse().ok()).expect("--threads N"),
            "--verbose" => verbose = true,
            "--only" => only = it.next().cloned().expect("--only PREFIX"),
            _ => {
                eprintln!("usage: qedsweeper [--max-states N] [--threads N] [--only PREFIX] [--verbose]");
                std::process::exit(2);
            }
        }
    }
    println!("limits: {} states, {} commands, {} threads\n", lim.max_states, lim.max_commands, lim.threads);
    println!(
        "{:<3} {:<37} {:<21} {:<33} {:<10} | {:<10} {:>9} {:>8} {:<9}",
        "#", "case", "layer", "property", "expected", "result", "states", "ms", "certified"
    );
    let mut wrong = 0;
    let mut details = Vec::new();
    let mut count = 0;
    for (n, case) in cases::all().iter().enumerate() {
        if !case.name.starts_with(only.as_str()) {
            continue;
        }
        count += 1;
        let r = (case.run)(&lim);
        let ok = r.kind == case.expected;
        if !ok {
            wrong += 1;
        }
        let cert = match r.certified {
            Some(true) => "yes",
            Some(false) => "REJECTED",
            None => "-",
        };
        println!(
            "{:<3} {:<37} {:<21} {:<33} {:<10} | {:<10} {:>9} {:>8} {:<9}{}",
            n + 1,
            case.name,
            case.layer,
            case.property,
            format!("{:?}", case.expected),
            format!("{:?}", r.kind),
            r.states,
            r.millis,
            cert,
            if ok { "" } else { "  <-- UNEXPECTED" }
        );
        if verbose || r.kind != Kind::Proven || !r.detail.is_empty() {
            details.push((n + 1, case.name, r));
        }
    }
    println!("\nDetails");
    for (n, name, r) in details {
        println!("\n{n}. {name}: {:?}. {}", r.kind, r.detail);
        for line in &r.trace {
            println!("     {line}");
        }
    }
    println!("\n{} cases, {} as expected, {} unexpected", count, count - wrong, wrong);
    std::process::exit(if wrong == 0 { 0 } else { 1 });
}
