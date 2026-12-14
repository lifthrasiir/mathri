//! mathri-cellpoly: one polynomial per binary32 function that rounds correctly in every rounding
//! mode, after the RLIBM approach (Lim and Nagarakatte; see docs/cellpoly.md).
//!
//!     mathri-cellpoly FUNC --deg D [--sample N] [--iters N] [--threads N] [--seed S] [--out FILE.c]
//!
//! Reads `$MATHRI_REFTAB/FUNC.rt` (tools/reftab.py). Prints the coefficients, and with --out
//! writes the C of the program.
//!
//! The loop (counterexample-guided, as in RLIBM):
//!
//! 1. For each input of a sample, the open cell of f(x) between consecutive binary32 values and
//!    midpoints, and each reduction that some mode takes, give an interval for the real
//!    polynomial `P(r)`: the program's real result, with its error model, must lie in the cell
//!    (`Func::bounds`; for exp2f, `te·(1 + P(r))·(1 ± 2^-51)`). Inputs with the same r intersect
//!    theirs. Inputs too close to the grid for that get exact rows instead (`Gen::rows`).
//! 2. A linear program finds the coefficients (src/lp.rs).
//! 3. Every input of the domain is checked: the criterion of step 1, in double-double, and the
//!    program itself in every mode against the reference table. Failures join the sample;
//!    repeat until none.
//!
//! The last check also reports what the proof needs: the largest error of the polynomial against
//! its ideal (`2^r - 1` for exp2f), and against its target at each input, and how many inputs lie
//! near a rounding boundary.
//!
//! The functions are in src/funcs/ (one file per family), the contract they meet in src/func.rs.
//! Everything here is the same for every function.

mod fp;
mod func;
mod funcs;
mod lp;
mod oracle;

use fp::{DD, MODES, Mode};
use func::{Func, Red, hexf, poly_dd};
use oracle::Oracle;
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

struct Opts {
    func: String,
    deg: usize,
    sample: usize,
    iters: usize,
    threads: usize,
    seed: u64,
    out: Option<String>,
}

fn usage() -> ! {
    eprintln!(
        "usage: mathri-cellpoly FUNC --deg D [--sample N] [--iters N] [--threads N] [--seed S] [--out FILE.c]"
    );
    std::process::exit(2)
}

fn parse() -> Opts {
    let mut args = std::env::args().skip(1);
    let mut o = Opts {
        func: args.next().unwrap_or_else(|| usage()),
        deg: 0,
        sample: 4000,
        iters: 40,
        threads: std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1),
        seed: 1,
        out: None,
    };
    while let Some(a) = args.next() {
        let mut v = || args.next().unwrap_or_else(|| usage());
        match a.as_str() {
            "--deg" => o.deg = v().parse().unwrap_or_else(|_| usage()),
            "--sample" => o.sample = v().parse().unwrap_or_else(|_| usage()),
            "--iters" => o.iters = v().parse().unwrap_or_else(|_| usage()),
            "--threads" => o.threads = v().parse().unwrap_or_else(|_| usage()),
            "--seed" => o.seed = v().parse().unwrap_or_else(|_| usage()),
            "--out" => o.out = Some(v()),
            _ => usage(),
        }
    }
    if o.deg == 0 {
        usage()
    }
    o
}

/// The distinct reductions of x over the six modes, in the order of `MODES`.
fn reductions(f: &dyn Func, x: f32) -> Vec<Red> {
    let mut v: Vec<Red> = Vec::with_capacity(2);
    for m in MODES {
        let red = f.reduce(x, m);
        if !v.contains(&red) {
            v.push(red);
        }
    }
    v
}

/// The distance of f(x) to the ends of its cell, and |f(x)|, from a reduction of x
/// (`f(x) = real(target)`).
fn dist(f: &dyn Func, x: f32, red: Red, cell: (f64, f64)) -> (f64, f64) {
    let fx = f.real(x, red, f.target(x, red));
    let d = fx
        .sub(DD::new(cell.0))
        .to_f64()
        .min(DD::new(cell.1).sub(fx).to_f64());
    (d, fx.hi.abs())
}

/// Whether x is hard: f(x) lies within `CELLPOLY_HARD` (default `Func::hard_factor`) times the
/// error model of the grid. Such inputs are left out of the criterion's rows: it would hold `Q`
/// away from f(x) by about the error bound, which no polynomial does at every such input. They get
/// exact rows (`Gen::rows`) and are checked by running the program instead (the Lean proof
/// evaluates it there), and listed at the end.
fn is_hard(f: &dyn Func, x: f32, cell: (f64, f64)) -> bool {
    let factor = std::env::var("CELLPOLY_HARD")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or_else(|| f.hard_factor());
    let red = f.reduce(x, fp::Mode::RN);
    let (d, fx) = dist(f, x, red, cell);
    let e = f.eps(x, red);
    d / (e.rel * fx + e.abs) < factor
}

/// The constraints at one reduced argument: bounds on the real `P(r)`.
struct Entry {
    r: f64,
    lo: DD,
    hi: DD,
    lo_x: u32,
    hi_x: u32,
}

struct Gen<'a> {
    f: &'a dyn Func,
    oracle: &'a Oracle,
    entries: BTreeMap<u64, Entry>,
    /// The hard inputs of the sample.
    hard: Vec<f32>,
    /// The exceptions: hard inputs at which no polynomial near the ideal one makes the program
    /// right, and the binary64 in the interior of the cell of f(x) that the program returns there
    /// (it rounds to f(x)'s rounding in every mode). Sorted by word.
    exc: Vec<(u32, f64)>,
}

/// How far inside the exact interval of a hard input the target of `P(r)` must lie for the
/// input to stay in the linear program, in units of `Func::unit`: about what the best polynomial
/// misses the target by (for exp2f, its approximation error and the table's error, 0.16 U and
/// 0.13 U at degree 5).
const EXC_MARGIN: f64 = 0.5;

/// The binary64 values as consecutive integers, in order.
fn ord64(x: f64) -> i64 {
    let b = x.to_bits() as i64;
    if b < 0 { i64::MIN - b } else { b }
}

fn of_ord64(o: i64) -> f64 {
    f64::from_bits(if o < 0 {
        (i64::MIN - o) as u64
    } else {
        o as u64
    })
}

fn key(r: f64) -> u64 {
    if r == 0.0 { 0 } else { r.to_bits() }
}

impl<'a> Gen<'a> {
    /// Adds the constraints of the inputs `xs`.
    fn add_all(&mut self, xs: &[f32]) {
        for &x in xs {
            let ex = self
                .oracle
                .get(x)
                .expect("input outside the reference table");
            let Some(cell) = ex.cell() else { continue };
            if self.f.special(x) || self.exc.binary_search_by_key(&x.to_bits(), |e| e.0).is_ok() {
                continue;
            }
            if is_hard(self.f, x, cell) {
                if !self.hard.contains(&x) {
                    self.hard.push(x);
                }
                continue;
            }
            for red in reductions(self.f, x) {
                let (lo, hi) = self.f.bounds(x, red, cell);
                let w = x.to_bits();
                let e = self.entries.entry(key(red.r)).or_insert(Entry {
                    r: red.r,
                    lo,
                    hi,
                    lo_x: w,
                    hi_x: w,
                });
                if e.lo.lt(lo) {
                    e.lo = lo;
                    e.lo_x = w;
                }
                if hi.lt(e.hi) {
                    e.hi = hi;
                    e.hi_x = w;
                }
            }
        }
    }

    /// The rows: the criterion's, and for each hard input and mode, the real `P(r)` for which the
    /// program returns the right result: its binary64 value `q` must lie in an interval
    /// `[q_lo, q_hi]` (found by bisection on the program's own arithmetic), and `q - P(r)` is the
    /// rounding error δ of the evaluation with the coefficients `c`. A hard input whose interval
    /// in some mode leaves out the target, or holds it within `EXC_MARGIN` of an end, becomes an
    /// exception instead. The bisection runs on the binary64 values of q within `2^-20·max(1, |q|)`
    /// of the current polynomial's value, and needs `finish` monotone (`Func::increasing`).
    ///
    /// Such inputs exist in the modes to nearest: when f(x) lies within half a binary64 ulp of a
    /// binary32 midpoint, `y` (exp2f: `te + te·q`) rounds to the midpoint itself for every `q`
    /// near the target, and the final rounding then goes by the midpoint's tie rule, not by the
    /// side of f(x).
    fn rows(&mut self, c: &[f64]) -> Vec<lp::Row> {
        let pw = self.f.powers();
        let margin = EXC_MARGIN * self.f.unit();
        let mut rows: Vec<lp::Row> = self
            .entries
            .values()
            .map(|e| lp::Row {
                r: e.r,
                lo: e.lo,
                hi: e.hi,
                lo_x: e.lo_x,
                hi_x: e.hi_x,
                hard: false,
            })
            .collect();
        let mut keep = Vec::with_capacity(self.hard.len());
        for &x in &self.hard {
            let ex = self.oracle.get(x).unwrap();
            let mut mine = Vec::with_capacity(MODES.len());
            let mut ok = true;
            for m in MODES {
                let red = self.f.reduce(x, m);
                // g increases with q: the result's place on the binary32 grid, negated if
                // `finish` decreases
                let sgn = if self.f.increasing(x, red) { 1 } else { -1 };
                let want = sgn * fp::ord32(ex.round(m));
                let g = |q: f64| sgn * fp::ord32(fp::cvt32(self.f.finish(x, red, q, m), m));
                let q0 = self.f.poly(c, red.r, m);
                let w = q0.abs().max(1.0) / 1048576.0;
                let (a, z) = (ord64(q0 - w), ord64(q0 + w));
                if g(of_ord64(a)) > want || g(of_ord64(z)) < want {
                    ok = false;
                    break;
                }
                let (mut l, mut h) = (a, z);
                while l < h {
                    let mid = l + (h - l) / 2;
                    if g(of_ord64(mid)) >= want {
                        h = mid
                    } else {
                        l = mid + 1
                    }
                }
                let lo = l;
                let (mut l, mut h) = (a, z);
                while l < h {
                    let mid = l + (h - l + 1) / 2;
                    if g(of_ord64(mid)) <= want {
                        l = mid
                    } else {
                        h = mid - 1
                    }
                }
                let delta = DD::new(q0).sub(poly_dd(pw, c, red.r));
                let (rlo, rhi) = (
                    DD::new(of_ord64(lo)).sub(delta),
                    DD::new(of_ord64(l)).sub(delta),
                );
                let t = self.f.target(x, red);
                if t.sub(rlo).to_f64() < margin || rhi.sub(t).to_f64() < margin {
                    ok = false;
                    break;
                }
                mine.push(lp::Row {
                    r: red.r,
                    lo_x: x.to_bits(),
                    hi_x: x.to_bits(),
                    hard: true,
                    lo: rlo,
                    hi: rhi,
                });
            }
            if ok {
                rows.extend(mine);
                keep.push(x);
            } else {
                let (a, b) = ex.cell().expect("a hard input off the grid");
                let w = x.to_bits();
                let i = self.exc.binary_search_by_key(&w, |e| e.0).unwrap_err();
                self.exc.insert(i, (w, 0.5 * (a + b)));
            }
        }
        self.hard = keep;
        rows
    }
}

/// What a check found.
#[derive(Default)]
struct Report {
    /// Inputs whose criterion fails, and the hard ones among them.
    crit: u64,
    hard: Vec<u32>,
    /// Failures of the program per mode.
    wrong: [u64; 6],
    /// With `collect`: the inputs with either failure, sorted.
    failed: Vec<u32>,
    /// With `stats`: max |P(r) - ideal(r)|, max |P(r) - target(x)| (exp2f: the program's real
    /// result against f(x), relative), and per threshold 2^-n (n = 44..52), the inputs whose f(x)
    /// lies within 2^-n·|f(x)| of a binary32 value or midpoint.
    poly_err: f64,
    total_err: f64,
    near: [u64; 9],
    /// Inputs among the exceptions.
    exc: u64,
}

/// Checks the program with coefficients `c` on every input.
fn check(
    f: &dyn Func,
    oracle: &Oracle,
    c: &[f64],
    exc: &[(u32, f64)],
    threads: usize,
    collect: bool,
    stats: bool,
) -> Report {
    const BLOCK: u64 = 1 << 16;
    let pw = f.powers();
    let blocks: Vec<(u32, u32)> = f
        .ranges()
        .iter()
        .flat_map(|&(lo, hi)| {
            (lo as u64..hi as u64)
                .step_by(BLOCK as usize)
                .map(move |b| (b as u32, (b + BLOCK).min(hi as u64) as u32))
        })
        .collect();
    let next = AtomicU64::new(0);
    let total = Mutex::new(Report::default());
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                let mut mine = Report::default();
                loop {
                    let b = next.fetch_add(1, Ordering::Relaxed) as usize;
                    let Some(&(lo, hi)) = blocks.get(b) else {
                        break;
                    };
                    for w in lo..hi {
                        let x = f32::from_bits(w);
                        if f.special(x) {
                            continue;
                        }
                        let ex = oracle.get(x).expect("input outside the reference table");
                        let mut bad = false;
                        let z = exc.binary_search_by_key(&w, |e| e.0).ok().map(|i| exc[i].1);
                        for (i, &m) in MODES.iter().enumerate() {
                            let red = f.reduce(x, m);
                            let y = match z {
                                Some(z) => fp::cvt32(z, m),
                                None => fp::cvt32(f.finish(x, red, f.poly(c, red.r, m), m), m),
                            };
                            if y.to_bits() != ex.round(m).to_bits() {
                                mine.wrong[i] += 1;
                                bad = true;
                            }
                        }
                        if z.is_some() {
                            mine.exc += 1;
                        } else if let Some(cell) = ex.cell() {
                            let mut crit_ok = true;
                            for red in reductions(f, x) {
                                let (blo, bhi) = f.bounds(x, red, cell);
                                let p = poly_dd(pw, c, red.r);
                                if !(blo.lt(p) && p.lt(bhi)) {
                                    crit_ok = false;
                                }
                                if stats {
                                    let e1 = p.sub(f.ideal(red.r)).to_f64().abs();
                                    let e2 = p.sub(f.target(x, red)).to_f64().abs();
                                    mine.poly_err = mine.poly_err.max(e1);
                                    mine.total_err = mine.total_err.max(e2);
                                    if red == f.reduce(x, fp::Mode::RN) {
                                        let (d, fx) = dist(f, x, red, cell);
                                        let d = d / fx;
                                        for (n, cnt) in mine.near.iter_mut().enumerate() {
                                            if d < 2f64.powi(-44 - n as i32) {
                                                *cnt += 1;
                                            }
                                        }
                                    }
                                }
                            }
                            if !crit_ok {
                                if is_hard(f, x, cell) {
                                    mine.hard.push(w);
                                } else {
                                    mine.crit += 1;
                                    bad = true;
                                }
                            }
                        }
                        if bad && collect {
                            mine.failed.push(w);
                        }
                    }
                }
                let mut t = total.lock().unwrap();
                t.crit += mine.crit;
                t.exc += mine.exc;
                for i in 0..6 {
                    t.wrong[i] += mine.wrong[i];
                }
                for i in 0..9 {
                    t.near[i] += mine.near[i];
                }
                t.poly_err = t.poly_err.max(mine.poly_err);
                t.total_err = t.total_err.max(mine.total_err);
                t.failed.extend(mine.failed);
                t.hard.extend(mine.hard);
            });
        }
    });
    let mut t = total.into_inner().unwrap();
    t.failed.sort_unstable();
    t.hard.sort_unstable();
    t
}

/// xorshift64*: a fixed sample for a given seed.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
}

fn main() {
    let o = parse();
    let f = funcs::by_name(&o.func).unwrap_or_else(|e| {
        eprintln!("mathri-cellpoly: {e}");
        std::process::exit(2)
    });
    let f = f.as_ref();
    let pw = f.powers();
    let exps = pw.exps(o.deg);
    let oracle = Oracle::load(f.name());
    let mut g = Gen {
        f,
        oracle: &oracle,
        entries: BTreeMap::new(),
        hard: Vec::new(),
        exc: Vec::new(),
    };

    // the sample: uniform over the input words of the domain
    let total: u64 = f.ranges().iter().map(|&(lo, hi)| (hi - lo) as u64).sum();
    let mut rng = Rng(o.seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut xs = Vec::with_capacity(o.sample);
    for _ in 0..o.sample {
        let mut i = rng.next() % total;
        for &(lo, hi) in f.ranges() {
            let n = (hi - lo) as u64;
            if i < n {
                xs.push(f32::from_bits(lo + i as u32));
                break;
            }
            i -= n;
        }
    }
    g.add_all(&xs);

    let mut c = f.start(o.deg);
    assert_eq!(
        c.len(),
        exps.len(),
        "{}: start gives a coefficient per power",
        f.name()
    );
    for it in 1..=o.iters {
        let t0 = Instant::now();
        let rows = g.rows(&c);
        if let Ok(p) = std::env::var("CELLPOLY_PROBE") {
            // the margin of a given polynomial on these rows (for diagnosis)
            let pc: Vec<f64> = p.split(',').map(|v| v.trim().parse().unwrap()).collect();
            let u = f.unit();
            let mut ms: Vec<(f64, &lp::Row)> = rows
                .iter()
                .filter(|r| r.hi.sub(r.lo).to_f64() > 0.0)
                .map(|row| {
                    let v = poly_dd(pw, &pc, row.r);
                    (v.sub(row.lo).to_f64().min(row.hi.sub(v).to_f64()) / u, row)
                })
                .collect();
            ms.sort_by(|a, b| a.0.total_cmp(&b.0));
            for (m, row) in ms.iter().take(6) {
                eprintln!(
                    "  probe: margin {m:.3} U at r = {:e} from {:08x}{}",
                    row.r,
                    row.lo_x,
                    if row.hard { " (hard)" } else { "" }
                );
            }
        }
        let sol = match lp::solve(&rows, &c, f.radius(), pw, f.unit()) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("iteration {it}: {e}");
                std::process::exit(1)
            }
        };
        c = sol.coeffs;
        println!(
            "  {}",
            c.iter().map(|x| hexf(*x)).collect::<Vec<_>>().join(" ")
        );
        let t1 = Instant::now();
        let rep = check(f, &oracle, &c, &g.exc, o.threads, true, false);
        let t2 = Instant::now();
        println!(
            "iteration {it}: {} rows, margin {:.3} U, criterion fails on {} (and {} hard, {} exceptions), program fails RN {} RD {} RU {} RZ {} RA {} AW {}; LP {:.1} s, check {:.1} s",
            g.entries.len(),
            sol.margin,
            rep.crit,
            rep.hard.len(),
            g.exc.len(),
            rep.wrong[0],
            rep.wrong[1],
            rep.wrong[2],
            rep.wrong[3],
            rep.wrong[4],
            rep.wrong[5],
            (t1 - t0).as_secs_f64(),
            (t2 - t1).as_secs_f64()
        );
        if sol.margin < 0.0 {
            println!(
                "  the sample admits no polynomial of degree {} (margin < 0)",
                o.deg
            );
        }
        if rep.failed.is_empty() {
            println!("coefficients:");
            for (e, ck) in exps.iter().zip(&c) {
                println!("  c{e} = {}", hexf(*ck));
            }
            let st = check(f, &oracle, &c, &g.exc, o.threads, false, true);
            println!(
                "max |P(r) - ideal(r)| = 2^{:.3}, max |P(r) - target(x)| ≈ 2^{:.3}",
                st.poly_err.log2(),
                st.total_err.log2()
            );
            println!(
                "hard inputs, where the criterion fails (the program is right there in every mode): {}",
                st.hard
                    .iter()
                    .map(|w| format!("{w:08x}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            );
            println!(
                "exceptions (returned from a table): {}",
                g.exc
                    .iter()
                    .map(|(w, z)| format!("{w:08x} -> {}", hexf(*z)))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            for (n, cnt) in st.near.iter().enumerate() {
                println!("  f(x) within 2^-{} f(x) of the grid: {cnt}", 44 + n);
            }
            if let Some(path) = &o.out {
                // the kernel's y at each hard input, in the order of Lean's `modeIx`
                let lean_modes = [Mode::RN, Mode::RA, Mode::RD, Mode::RU, Mode::RZ, Mode::AW];
                let hard_ys: String = st
                    .hard
                    .iter()
                    .map(|&w| {
                        let x = f32::from_bits(w);
                        let ys = lean_modes
                            .iter()
                            .map(|&m| {
                                let red = f.reduce(x, m);
                                let y = f.finish(x, red, f.poly(&c, red.r, m), m);
                                format!(" 0x{:016x}", y.to_bits())
                            })
                            .collect::<String>();
                        format!(" *   0x{w:08x}{ys}\n")
                    })
                    .collect();
                let header = format!(
                    "/* Generated by tools/cellpoly (mathri-cellpoly {} --deg {} --sample {} --seed {}): do not edit.\n * Correctly rounded in RN, RD, RU and RZ on every input, checked against the reference table.\n * Hard inputs, with the kernel's y in RN, RA, RD, RU, RZ and AW (in the cell of f(x) in each):\n{} */\n",
                    f.name(),
                    o.deg,
                    o.sample,
                    o.seed,
                    hard_ys
                );
                std::fs::write(path, f.emit_c(&c, &g.exc, &header)).expect("cannot write the C");
                println!("wrote {path}");
            }
            return;
        }
        // at most ADD failures join the sample (evenly spread over the failing words), so that
        // the linear program, which SoPlex solves on one thread, stays small
        const ADD: usize = 1000;
        let step = rep.failed.len().div_ceil(ADD).max(1);
        let xs: Vec<f32> = rep
            .failed
            .iter()
            .step_by(step)
            .map(|&w| f32::from_bits(w))
            .collect();
        g.add_all(&xs);
    }
    eprintln!("no polynomial after {} iterations", o.iters);
    std::process::exit(1)
}
