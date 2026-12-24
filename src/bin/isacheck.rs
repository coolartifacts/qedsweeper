//! Writes the certificate of each proven case and runs the checker generated from Isabelle on
//! it (`isabelle/models/run.sh`), then on the list with one state removed, which must be
//! rejected. Usage: isacheck [--parts N] [--only PREFIX] [--dir DIR]

use qedsweeper::isa::{hex, write_keys, Digits};
use std::io::{BufRead, BufWriter, Write};
use qedsweeper::models::{dma, dynvm, dynvm_slot, groups, irq, joining, lifecycle, proxy, sriov, vmid, vtimer};
use qedsweeper::Model;
use qedsweeper::pair::{Pair, Secrets};
use qedsweeper::{Domains, Limits};
use std::process::Command;
use std::time::Instant;

type Job = (String, Box<dyn Fn(&Limits, &str) -> Result<usize, String>>);

fn sep<M: Digits + Domains + 'static>(jobs: &mut Vec<Job>, name: &str, m: M) {
    let m = std::sync::Arc::new(m);
    for u in m.domains() {
        let m = m.clone();
        jobs.push((
            format!("{name}/sep/{u:?}"),
            Box::new(move |l, f| {
                let p = Pair { m: &*m, observer: u };
                write_keys(&p, l, |(s, t)| vec![m.key(s), m.key(t)], f)
            }),
        ));
    }
}

fn inv<M: Digits + 'static>(jobs: &mut Vec<Job>, name: &str, m: M) {
    jobs.push((name.to_string(), Box::new(move |l, f| write_keys(&m, l, |s| vec![m.key(s)], f))));
}

fn sec<M: Digits + Domains + 'static>(jobs: &mut Vec<Job>, name: &str, m: M, vary: fn(&M::Cmd) -> M::Cmd, observers: Vec<M::Dom>) {
    jobs.push((
        name.to_string(),
        Box::new(move |l, f| {
            let p = Secrets { m: &m, vary, observers: observers.clone() };
            write_keys(&p, l, |(s, t)| vec![m.key(s), m.key(t)], f)
        }),
    ));
}

fn jobs() -> Vec<Job> {
    let mut j: Vec<Job> = Vec::new();
    sep(&mut j, "timer", vtimer::VTimer { timer_off_on_switch: true });
    sep(&mut j, "dma", dma::Dma { smmu: true });
    sep(&mut j, "irq", irq::Irq::all_rules());
    {
        use lifecycle::Lifecycle as L;
        inv(&mut j, "lifecycle/spec", L::spec());
        inv(&mut j, "lifecycle/old_o5", L::old_spec());
        inv(&mut j, "lifecycle/used_check_exec_only", L { used_check_exec_only: true, ..L::spec() });
        inv(&mut j, "lifecycle/no_version_check", L { version_check: false, ..L::spec() });
        inv(&mut j, "lifecycle/cache", L { fresh_read: false, ..L::spec() });
    }
    {
        use joining::Joining as J;
        inv(&mut j, "joining/spec", J::spec());
        inv(&mut j, "joining/old_o9", J::old_spec());
        inv(&mut j, "joining/no_used_check", J { used_check: false, ..J::spec() });
        inv(&mut j, "joining/cache", J { fresh_read: false, ..J::spec() });
    }
    inv(&mut j, "groups/spec", groups::Groups::spec());
    inv(&mut j, "groups/with_add", groups::Groups::with_add());
    {
        use dynvm::{Dom as DD, DynVm as DV};
        inv(&mut j, "dynvm/structure", DV::correct());
        sep(&mut j, "dynvm", DV::correct());
        sep(&mut j, "dynvm-norevoke", DV { revoke_on_shrink: false, ..DV::correct() });
        sec(&mut j, "dynvm/secret", DV::correct(), DV::vary_y, vec![DD::X, DD::N, DD::C]);
        inv(&mut j, "dynvm-slot/owner", dynvm_slot::Slot { obs: 0, group: false });
        inv(&mut j, "dynvm-slot/n", dynvm_slot::Slot { obs: 1, group: false });
        inv(&mut j, "dynvm-slot/c", dynvm_slot::Slot { obs: 2, group: false });
        inv(&mut j, "dynvm-gslot/group", dynvm_slot::Slot { obs: 0, group: true });
        inv(&mut j, "dynvm-gslot/c", dynvm_slot::Slot { obs: 2, group: true });
    }
    {
        use proxy::{Dom as PD, Proxy as PX, Senders};
        j.push((
            "proxy/senders".into(),
            Box::new(|l, f| {
                let p = Senders { m: PX::fresh_pseudonyms() };
                write_keys(&p, l, |(s, t)| vec![p.m.key(s), p.m.key(t)], f)
            }),
        ));
        sec(&mut j, "proxy/secret", PX { values: 2, ..PX::fresh_pseudonyms() }, PX::vary_x, vec![PD::Y, PD::Z, PD::N]);
        sep(&mut j, "proxy-fixed-rate", PX::fixed_rate());
    }
    {
        use sriov::{Dom as SD, Sriov as SR};
        inv(&mut j, "sriov/structure", SR::correct());
        sep(&mut j, "sriov", SR::correct());
        sep(&mut j, "sriov-nocrypto", SR { inline_crypto: false, ..SR::correct() });
        sec(&mut j, "sriov/secret", SR::correct(), SR::vary_x, vec![SD::Y, SD::N, SD::C]);
        sec(&mut j, "sriov-nobind/secret", SR { check_bind: false, ..SR::correct() }, SR::vary_x, vec![SD::Y, SD::N, SD::C]);
    }
    inv(&mut j, "vmid/fixed", vmid::Vmids::fixed());
    j
}

fn run(name: &str, file: &str, parts: usize) -> (bool, String) {
    let out = Command::new("sh").args(["isabelle/models/run.sh", name, file, &parts.to_string()]).output().expect("run.sh");
    let text = String::from_utf8_lossy(&out.stdout).trim().to_string();
    (out.status.success() && text.starts_with("ACCEPTED"), text)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let get = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    let parts: usize = get("--parts").map_or(4, |v| v.parse().unwrap());
    let only = get("--only").unwrap_or_default();
    let dir = get("--dir").unwrap_or_else(|| "certs".into());
    std::fs::create_dir_all(&dir).unwrap();
    let lim = Limits { max_states: 50_000_000, ..Limits::default() };
    // Testing the port: the first N states of the VMID search, each with its successors.
    if let Some(f) = get("--vmid-succ-of") {
        // Testing the port only: the successors of the listed keys, as the Rust model computes them.
        let want: std::collections::HashSet<String> = std::fs::read_to_string(&f).unwrap().split_whitespace().map(String::from).collect();
        let m = vmid::Vmids::fixed();
        let r = qedsweeper::explore(&m, &Limits { max_states: 40_000_000, ..Limits::default() });
        let cmds = m.commands();
        for s in &r.states {
            let k = hex(&m.key(s));
            if want.contains(&k) {
                let mut line = vec![k];
                line.extend(cmds.iter().filter_map(|c| m.step(s, c)).map(|t| hex(&m.key(&t))));
                println!("{}", line.join(" "));
            }
        }
        return;
    }
    if let Some(n) = get("--vmid-succ") {
        let m = vmid::Vmids::fixed();
        let r = qedsweeper::explore(&m, &Limits { max_states: n.parse().unwrap(), ..Limits::default() });
        let cmds = m.commands();
        for s in &r.states {
            let mut line = vec![hex(&m.key(s))];
            line.extend(cmds.iter().filter_map(|c| m.step(s, c)).map(|t| hex(&m.key(&t))));
            println!("{}", line.join(" "));
        }
        return;
    }
    println!("{:<44} {:>10} {:>9} {:>10}  {}", "check", "states", "search s", "check s", "result");
    let mut bad = 0;
    for (name, make) in jobs() {
        if !name.starts_with(&only) {
            continue;
        }
        let t0 = Instant::now();
        let file = format!("{dir}/{}.txt", name.replace('/', "_"));
        let n = match make(&lim, &file) {
            Ok(n) => n,
            Err(e) => {
                println!("{name:<44} {e}");
                bad += 1;
                continue;
            }
        };
        let ts = t0.elapsed().as_secs_f64();
        let t1 = Instant::now();
        let (ok, text) = run(&name, &file, parts);
        let tc = t1.elapsed().as_secs_f64();
        // One state removed: the list is no longer closed (or misses the start state).
        let rejected = {
            let dfile = format!("{file}.damaged");
            let mut w = BufWriter::new(std::fs::File::create(&dfile).unwrap());
            for (i, l) in std::io::BufReader::new(std::fs::File::open(&file).unwrap()).lines().enumerate() {
                if i != n / 2 {
                    writeln!(w, "{}", l.unwrap()).unwrap();
                }
            }
            drop(w);
            let r = !run(&name, &dfile, parts).0;
            std::fs::remove_file(&dfile).ok();
            r
        };
        let res = match (ok, rejected) {
            (true, true) => "accepted; damaged list rejected".to_string(),
            (true, false) => {
                bad += 1;
                "ACCEPTED A DAMAGED LIST".to_string()
            }
            (false, _) => {
                bad += 1;
                format!("REJECTED: {text}")
            }
        };
        println!("{name:<44} {n:>10} {ts:>9.1} {tc:>10.1}  {res}");
    }
    println!("\n{bad} checks not as expected");
    std::process::exit(if bad == 0 { 0 } else { 1 });
}
