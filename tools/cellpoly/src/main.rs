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
//! 1. For each input of a sample, and for each mode m, the set of binary64 values v of the
//!    polynomial for which the program returns f(x) rounded in mode m: an interval [lo_m, hi_m]
//!    (the output compensation and the conversion are monotone), found by bisection on the
//!    program's own arithmetic. Inputs with the same reduced argument r intersect theirs.
//! 2. The real value P(r) must then lie in [lo_m - δ_m, hi_m - δ_m] for every m, where δ_m is
//!    the error of Horner's scheme at r in mode m with the current coefficients. A linear
//!    program finds the coefficients (src/lp.rs).
//! 3. Every input of the domain is run in every mode against the reference table. Failures join
//!    the sample (an input that fails again is shrunk further); repeat until none.
//!
//! For debugging: `CELLPOLY_PROBE=WORD,…` prints the reduction, the values in each mode and the
//! intervals of these input words (hex) with the starting coefficients; `CELLPOLY_CHECK_START=1`
//! only checks the starting coefficients.

mod fp;
mod func;
mod lp;
mod oracle;

use fp::{DD, MODES, Mode, cvt32, ord32};
use func::{Exp2f, Func, Red, hexf, horner, horner_dd};
use oracle::Oracle;
use std::collections::HashMap;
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

/// The constraints of one input: its reduced argument and, per mode, the interval of the
/// polynomial's binary64 values that give the right result.
type Cons = (f64, [f64; 4], [f64; 4]);

/// The constraints at one reduced argument.
struct Entry {
    r: f64,
    /// Per mode, the binary64 values of the polynomial that give the right result for every
    /// input with this r.
    lo: [f64; 4],
    hi: [f64; 4],
    /// How often an input with this r failed after it joined the sample.
    fails: u32,
}

struct Gen<'a> {
    f: &'a dyn Func,
    oracle: &'a Oracle,
    entries: HashMap<u64, Entry>,
}

fn key(r: f64) -> u64 {
    if r == 0.0 { 0 } else { r.to_bits() }
}

impl<'a> Gen<'a> {
    /// The binary64 values v for which the program returns `want` in mode m, at an input with
    /// reduction `red`. None if there is none.
    fn v_interval(&self, red: Red, m: Mode, want: f32) -> Option<(f64, f64)> {
        let g = |v: f64| ord32(cvt32(self.f.compensate(red, v, m), m));
        let w = ord32(want);
        let scale = self.f.compensate(red, 1.0, Mode::RN);
        let target = if want == 0.0 {
            2f64.powi(-150)
        } else if want.is_infinite() {
            f32::MAX as f64
        } else {
            want.abs() as f64
        };
        let v0 = target / scale;
        assert!(v0 > 0.0 && v0.is_finite(), "{}: v0 = {v0}", self.f.name());
        let (a, z) = ((v0 / 4.0).to_bits(), (v0 * 4.0).to_bits());
        // The least v with g(v) ≥ w, and the greatest with g(v) ≤ w (g is nondecreasing in v > 0).
        if g(f64::from_bits(z)) < w || g(f64::from_bits(a)) > w {
            return None;
        }
        let (mut l, mut h) = (a, z);
        while l < h {
            let mid = l + (h - l) / 2;
            if g(f64::from_bits(mid)) >= w {
                h = mid
            } else {
                l = mid + 1
            }
        }
        let lo = l;
        let (mut l, mut h) = (a, z);
        while l < h {
            let mid = l + (h - l).div_ceil(2);
            if g(f64::from_bits(mid)) <= w {
                l = mid
            } else {
                h = mid - 1
            }
        }
        let hi = l;
        (lo <= hi).then(|| (f64::from_bits(lo), f64::from_bits(hi)))
    }

    /// The constraints of input x: its reduced argument and, per mode, the values of the
    /// polynomial that give the right result. None if some mode admits no value.
    fn constraints(&self, x: f32) -> Option<Cons> {
        let ex = self
            .oracle
            .get(x)
            .expect("input outside the reference table");
        let red = self.f.reduce(x);
        let mut lo = [0f64; 4];
        let mut hi = [0f64; 4];
        for (i, &m) in MODES.iter().enumerate() {
            match self.v_interval(red, m, ex.round(m)) {
                Some((l, h)) => (lo[i], hi[i]) = (l, h),
                None => {
                    eprintln!(
                        "  {:08x} ({:e}) admits no value in {}",
                        x.to_bits(),
                        x,
                        m.name()
                    );
                    return None;
                }
            }
        }
        Some((red.r, lo, hi))
    }

    /// Adds the constraints of the inputs `xs`, computed on `threads` threads; returns false if
    /// one admits no value. With `failed`, the inputs failed the current coefficients: an r that
    /// is already in the sample is shrunk further.
    fn add_all(&mut self, xs: &[f32], threads: usize, failed: bool) -> bool {
        let chunk = xs.len().div_ceil(threads.max(1)).max(1);
        let this = &*self;
        let found: Vec<Option<Cons>> = std::thread::scope(|s| {
            let hs: Vec<_> = xs
                .chunks(chunk)
                .map(|part| {
                    s.spawn(move || {
                        part.iter()
                            .map(|&x| this.constraints(x))
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        let mut seen = std::collections::HashSet::new();
        for c in found {
            let Some((r, lo, hi)) = c else { return false };
            let k = key(r);
            let existed = self.entries.contains_key(&k);
            let e = self.entries.entry(k).or_insert(Entry {
                r: if r == 0.0 { 0.0 } else { r },
                lo: [f64::NEG_INFINITY; 4],
                hi: [f64::INFINITY; 4],
                fails: 0,
            });
            if failed && existed && seen.insert(k) {
                e.fails += 1;
            }
            for i in 0..4 {
                e.lo[i] = e.lo[i].max(lo[i]);
                e.hi[i] = e.hi[i].min(hi[i]);
            }
        }
        true
    }

    /// The rows of the linear program for the coefficients `c`.
    fn rows(&self, c: &[f64]) -> Vec<lp::Row> {
        let c0 = self.f.c0();
        self.entries
            .values()
            .map(|e| {
                let real = horner_dd(c0, c, e.r);
                // (double-doubles hold no infinities: start from the first mode)
                let (mut lo, mut hi) = (None::<DD>, None::<DD>);
                let mut spread = 0f64;
                for (i, &m) in MODES.iter().enumerate() {
                    // δ_m: Horner's error in mode m; P(r) + δ_m must lie in [lo_m, hi_m]
                    let delta = DD::new(horner(c0, c, e.r, m)).sub(real);
                    spread = spread.max(delta.to_f64().abs());
                    let l = DD::new(e.lo[i]).sub(delta);
                    let h = DD::new(e.hi[i]).sub(delta);
                    if lo.is_none_or(|lo| lo.lt(l)) {
                        lo = Some(l);
                    }
                    if hi.is_none_or(|hi| h.lt(hi)) {
                        hi = Some(h);
                    }
                }
                let (lo, hi) = (lo.unwrap(), hi.unwrap());
                // an r that keeps failing: keep away from the ends by its evaluation error
                let shrink = DD::new(spread.max(f64::EPSILON * real.hi) * e.fails as f64);
                lp::Row {
                    r: e.r,
                    lo: lo.add(shrink),
                    hi: hi.sub(shrink),
                }
            })
            .collect()
    }
}

/// Failures of the program with coefficients `c` on every input, per mode, and up to `cap` of the
/// failing inputs.
fn check(
    f: &dyn Func,
    oracle: &Oracle,
    c: &[f64],
    threads: usize,
    cap: usize,
) -> ([u64; 4], Vec<u32>) {
    const BLOCK: u64 = 1 << 16;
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
    let counts: [AtomicU64; 4] = Default::default();
    let failed = Mutex::new(Vec::new());
    let c0 = f.c0();
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                let mut mine = Vec::new();
                loop {
                    let b = next.fetch_add(1, Ordering::Relaxed) as usize;
                    let Some(&(lo, hi)) = blocks.get(b) else {
                        break;
                    };
                    for w in lo..hi {
                        let x = f32::from_bits(w);
                        let ex = oracle.get(x).expect("input outside the reference table");
                        let red = f.reduce(x);
                        let mut bad = false;
                        for (i, &m) in MODES.iter().enumerate() {
                            let v = horner(c0, c, red.r, m);
                            let y = cvt32(f.compensate(red, v, m), m);
                            if y.to_bits() != ex.round(m).to_bits() {
                                counts[i].fetch_add(1, Ordering::Relaxed);
                                bad = true;
                            }
                        }
                        if bad && mine.len() < cap {
                            mine.push(w);
                        }
                    }
                }
                failed.lock().unwrap().extend(mine);
            });
        }
    });
    let counts = counts.map(|a| a.into_inner());
    let mut failed = failed.into_inner().unwrap();
    failed.sort_unstable();
    (counts, failed)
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
    let f: Box<dyn Func> = match o.func.as_str() {
        "exp2f" => Box::new(Exp2f::new()),
        other => {
            eprintln!("mathri-cellpoly: no function {other}");
            std::process::exit(2)
        }
    };
    let f = f.as_ref();
    let oracle = Oracle::load(f.name());
    let mut g = Gen {
        f,
        oracle: &oracle,
        entries: HashMap::new(),
    };

    if let Ok(words) = std::env::var("CELLPOLY_PROBE") {
        let c = f.start(o.deg);
        for w in words.split(',') {
            let x = f32::from_bits(u32::from_str_radix(w, 16).unwrap());
            let ex = oracle.get(x).unwrap();
            let red = f.reduce(x);
            println!(
                "x = {x:e} ({w}): rn = {:e} side {}, r = {:e}, k = {}",
                ex.rn, ex.side, red.r, red.k
            );
            for m in MODES {
                let v = horner(f.c0(), &c, red.r, m);
                let y = f.compensate(red, v, m);
                println!(
                    "  {}: v = {v:e}, y = {y:e}, out = {:e}, want = {:e}, interval {:?}",
                    m.name(),
                    cvt32(y, m),
                    ex.round(m),
                    g.v_interval(red, m, ex.round(m))
                );
            }
        }
        return;
    }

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
    if !g.add_all(&xs, o.threads, false) {
        std::process::exit(1);
    }

    let mut c = f.start(o.deg);
    if std::env::var("CELLPOLY_CHECK_START").is_ok() {
        let (counts, failed) = check(f, &oracle, &c, o.threads, 8);
        println!("start: {counts:?} {:x?}", failed);
        return;
    }
    for it in 1..=o.iters {
        let t0 = Instant::now();
        let rows = g.rows(&c);
        let sol = match lp::solve(&rows, f.c0(), &c, f.radius()) {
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
        let (counts, failed) = check(f, &oracle, &c, o.threads, 1 << 12);
        let t2 = Instant::now();
        let n: u64 = counts.iter().sum();
        println!(
            "iteration {it}: {} rows, margin {:.4}, {} failures (RN {}, RD {}, RU {}, RZ {}); LP {:.1} s, check {:.1} s",
            g.entries.len(),
            sol.margin,
            n,
            counts[0],
            counts[1],
            counts[2],
            counts[3],
            (t1 - t0).as_secs_f64(),
            (t2 - t1).as_secs_f64()
        );
        if sol.margin < 0.0 {
            println!(
                "  the sample admits no polynomial of degree {} (margin < 0)",
                o.deg
            );
        }
        if n == 0 {
            println!("coefficients (c0 = {}):", hexf(f.c0()));
            for (k, ck) in c.iter().enumerate() {
                println!("  c{} = {}", k + 1, hexf(*ck));
            }
            if let Some(path) = &o.out {
                let header = format!(
                    "/* Generated by tools/cellpoly (mathri-cellpoly {} --deg {} --sample {} --seed {}): do not edit.\n * Correctly rounded in RN, RD, RU and RZ on every input, checked against the reference table. */\n",
                    f.name(),
                    o.deg,
                    o.sample,
                    o.seed
                );
                std::fs::write(path, f.emit_c(&c, &header)).expect("cannot write the C");
                println!("wrote {path}");
            }
            return;
        }
        // at most ADD failures join the sample (evenly spread over the failing words), so that
        // the linear program, which SoPlex solves on one thread, stays small
        const ADD: usize = 1000;
        let step = failed.len().div_ceil(ADD).max(1);
        let xs: Vec<f32> = failed
            .iter()
            .step_by(step)
            .map(|&w| f32::from_bits(w))
            .collect();
        if !g.add_all(&xs, o.threads, true) {
            std::process::exit(1);
        }
    }
    eprintln!("no polynomial after {} iterations", o.iters);
    std::process::exit(1)
}
