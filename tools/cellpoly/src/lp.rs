//! The linear program: the coefficients of the powers `e1 < … < en` of r (`Func::powers`) such
//! that the polynomial lies within the interval of every reduced input of the sample, with the
//! largest margin.
//!
//! The intervals are about 2^-25 wide, and the polynomial must meet the tightest of them to about
//! 2^-50, far below the tolerances of a floating-point simplex (SoPlex's default feasibility
//! tolerance is 1e-6; 1e-9 is set here). So the unknowns are the corrections `δk` to a reference
//! polynomial A (the previous solution), in the unit U (`Func::unit`, 2^-50 by default) at the edge
//! of the domain, and the rows are in that unit:
//!
//!     ck = ak + δk·U/R^ek
//!     lo_i ≤ A(r_i) + Σ δk·U·(r_i/R)^ek ≤ hi_i   ⟶   (lo_i - A(r_i))/U ≤ Σ δk·(r_i/R)^ek ≤ (hi_i - A(r_i))/U
//!
//! with `lo_i - A(r_i)` in double-double. The objective is the margin `t`, in units of U: each row
//! is tightened by `t·ω_i` on both sides, `ω_i = 4(|r_i|/R)^e1` within [1/16, 1] (1 with a constant
//! term), as near 0 the polynomial can move by only about (|r|/R)^e1 of a unit. (Without the
//! floor, one row near 0 that no polynomial meets would make `t` very negative and loosen every
//! other row with it.) A negative optimal `t` means the sample admits no polynomial of this
//! degree. Nothing here needs to be exact: every candidate is checked on every input afterwards.

use crate::fp::DD;
use crate::func::{Powers, poly_dd};
use soplex_rs::{Model, ObjSense, RealParam, Status, Verbosity};

pub struct Row {
    pub r: f64,
    /// The input words that set the bounds (for diagnosis).
    pub lo_x: u32,
    pub hi_x: u32,
    /// An exact row of a hard input (for diagnosis).
    pub hard: bool,
    /// Bounds on the real value of the polynomial at r.
    pub lo: DD,
    pub hi: DD,
}

pub struct Solution {
    pub coeffs: Vec<f64>,
    pub margin: f64,
}

/// The coefficients of the powers `pw` (as many as `reference` has) with the largest margin on
/// `rows`, in the unit `unit`, near `reference`.
pub fn solve(
    rows: &[Row],
    reference: &[f64],
    radius: f64,
    pw: Powers,
    unit: f64,
) -> Result<Solution, String> {
    let d = reference.len();
    let exps: Vec<u32> = (0..d as u32).map(|k| pw.first + k * pw.step).collect();
    let s: Vec<f64> = exps.iter().map(|&e| unit / radius.powi(e as i32)).collect();
    let inf = 1e100;

    let mut lp = Model::new();
    lp.set_verbosity(Verbosity::Error);
    lp.set_obj_sense(ObjSense::Maximize);
    lp.set_real_param(RealParam::FeasTol, 1e-9);
    lp.set_real_param(RealParam::OptTol, 1e-9);
    for _ in 0..d {
        lp.add_col(vec![], 0.0, -1e12, 1e12);
    }
    lp.add_col(vec![], 1.0, -1e9, 1e9); // t

    let mut n = 0;
    for row in rows {
        let w = row.hi.sub(row.lo).to_f64();
        if !w.is_finite() {
            return Err(format!("non-finite interval at r = {:e}", row.r));
        }
        if w < 0.0 {
            return Err(format!("empty interval at r = {:e}", row.r));
        }
        if w == 0.0 {
            continue; // only checked afterwards
        }
        let a = poly_dd(pw, reference, row.r);
        let lhs = row.lo.sub(a).to_f64() / unit;
        let rhs = row.hi.sub(a).to_f64() / unit;
        let omega = match pw.first {
            0 => 1.0,
            1 => (4.0 * row.r.abs() / radius).clamp(1.0 / 16.0, 1.0),
            e => (4.0 * (row.r.abs() / radius).powi(e as i32)).clamp(1.0 / 16.0, 1.0),
        };
        // (r/R)^ek, by products from the left
        let mut coef = Vec::with_capacity(d + 1);
        let mut rk = 1.0;
        for k in 0..d {
            let times = if k == 0 { pw.first } else { pw.step };
            for _ in 0..times {
                rk *= row.r / radius;
            }
            coef.push(rk);
        }
        let mut lower = coef.clone();
        lower.push(-omega);
        lp.add_row(lower, lhs, inf);
        coef.push(omega);
        lp.add_row(coef, -inf, rhs);
        n += 1;
    }
    if n == 0 {
        return Err("no rows".into());
    }

    let sol = lp.optimize();
    if sol.status() != Status::Optimal {
        return Err(format!("SoPlex: {:?}", sol.status()));
    }
    let x = sol.primal_solution();
    let coeffs: Vec<f64> = (0..d)
        .map(|k| DD::new(reference[k]).add(DD::new(x[k] * s[k])).to_f64())
        .collect();
    // the margin the rounded coefficients actually have, in units of U (SoPlex's is only within
    // its tolerances)
    let mut worst = f64::INFINITY;
    let mut worst_r = 0.0;
    for row in rows {
        let w = row.hi.sub(row.lo).to_f64();
        if w <= 0.0 {
            continue;
        }
        let p = poly_dd(pw, &coeffs, row.r);
        let m = p.sub(row.lo).to_f64().min(row.hi.sub(p).to_f64()) / unit;
        if m < worst {
            worst = m;
            worst_r = row.r;
        }
    }
    if worst < 0.0 {
        // the rows that the solution misses, for diagnosis
        let mut bad: Vec<(f64, &Row, f64, f64)> = rows
            .iter()
            .filter_map(|row| {
                let p = poly_dd(pw, &coeffs, row.r);
                let m = p.sub(row.lo).to_f64().min(row.hi.sub(p).to_f64()) / unit;
                (m < 0.0).then(|| {
                    (
                        m,
                        row,
                        row.lo.sub(p).to_f64() / unit,
                        row.hi.sub(p).to_f64() / unit,
                    )
                })
            })
            .collect();
        bad.sort_by(|a, b| a.0.total_cmp(&b.0));
        let nh = bad.iter().filter(|b| b.1.hard).count();
        eprintln!("    {} rows missed ({nh} of hard inputs)", bad.len());
        let show = bad
            .iter()
            .filter(|b| b.1.hard)
            .take(12)
            .chain(bad.iter().filter(|b| !b.1.hard).take(4));
        for (m, row, lo, hi) in show {
            eprintln!(
                "    missed by {m:.3} U at r = {:e}: [P + {lo:.3} U, P + {hi:.3} U] from {:08x}, {:08x}{}",
                row.r,
                row.lo_x,
                row.hi_x,
                if row.hard { " (hard)" } else { "" }
            );
        }
    }
    eprintln!(
        "  LP: t = {:.4}, δ = {:?}, true margin {worst:.4} U at r = {worst_r:e}",
        x[d],
        &x[..d]
    );
    Ok(Solution {
        coeffs,
        margin: worst,
    })
}
