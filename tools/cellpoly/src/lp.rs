//! The linear program: the coefficients c1, …, cd such that the polynomial lies within the
//! interval of every reduced input of the sample, with the largest margin.
//!
//! The intervals are about 2^-25 wide around values near 1, far below the tolerances of a
//! floating-point simplex (SoPlex's default feasibility tolerance is 1e-6; 1e-9 is set here). So the unknowns are
//! the corrections `δk` to a reference polynomial A (the previous solution), scaled so that a
//! unit of `δk` moves the polynomial by about 2^-26 at the edge of the domain, and each row is
//! divided by its interval's width:
//!
//!     ck = ak + δk·sk,  sk = 2^-26 / R^k
//!     lo_i ≤ A(r_i) + Σ δk·sk·r_i^k ≤ hi_i   ⟶   (lo_i - A(r_i))/w_i ≤ Σ δk·(sk·r_i^k / w_i) ≤ (hi_i - A(r_i))/w_i
//!
//! with `lo_i - A(r_i)` in double-double. The objective is the margin `t`: each row is tightened
//! by `t·ω_i` on both sides, `ω_i = min(1, 4|r_i|/R)`, as near 0 the polynomial can move by only
//! about |r|/R of a unit (and rows nearer 0 than `R·TINY` are left out). A negative optimal `t`
//! means the sample admits no polynomial of this degree. Nothing here needs to be exact: every
//! candidate is checked on every input afterwards.

use crate::fp::DD;
use crate::func::horner_dd;
use soplex_rs::{Model, ObjSense, RealParam, Status, Verbosity};

/// Rows with |r| < R·TINY are left out. There `P(r) = c0 + c1·r` up to far below the precision
/// of binary64, f(x) lies within the interval around f(0) (2^-28·ln 2 < 2^-26), and the program
/// is right for any c1 near ln 2 (the check confirms it): the interval's ends are set by the
/// rounding of `c0 + c1·r` to binary64, which the margin of a real polynomial cannot express.
const TINY: f64 = 1.0 / (1u64 << 22) as f64;

pub struct Row {
    pub r: f64,
    /// Bounds on the real value of the polynomial at r.
    pub lo: DD,
    pub hi: DD,
}

pub struct Solution {
    pub coeffs: Vec<f64>,
    pub margin: f64,
}

pub fn solve(rows: &[Row], c0: f64, reference: &[f64], radius: f64) -> Result<Solution, String> {
    let d = reference.len();
    let s: Vec<f64> = (1..=d)
        .map(|k| 2f64.powi(-26) / radius.powi(k as i32))
        .collect();
    let inf = 1e100;

    let mut lp = Model::new();
    lp.set_verbosity(Verbosity::Error);
    lp.set_obj_sense(ObjSense::Maximize);
    lp.set_real_param(RealParam::FeasTol, 1e-9);
    lp.set_real_param(RealParam::OptTol, 1e-9);
    for _ in 0..d {
        lp.add_col(vec![], 0.0, -1e12, 1e12);
    }
    lp.add_col(vec![], 1.0, -1e6, 0.5); // t

    let mut n = 0;
    for row in rows {
        if row.r.abs() < radius * TINY {
            continue; // see TINY
        }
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
        let a = horner_dd(c0, reference, row.r);
        let lhs = row.lo.sub(a).to_f64() / w;
        let rhs = row.hi.sub(a).to_f64() / w;
        let omega = (4.0 * row.r.abs() / radius).min(1.0);
        let mut coef = Vec::with_capacity(d + 1);
        let mut rk = 1.0;
        for sk in &s {
            rk *= row.r;
            coef.push(sk * rk / w);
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
    // the margin the rounded coefficients actually have, in widths (SoPlex's is only within its
    // tolerances)
    let mut worst = f64::INFINITY;
    let mut worst_r = 0.0;
    for row in rows {
        let w = row.hi.sub(row.lo).to_f64();
        if row.r.abs() < radius * TINY || w <= 0.0 {
            continue;
        }
        let p = horner_dd(c0, &coeffs, row.r);
        let m = p.sub(row.lo).to_f64().min(row.hi.sub(p).to_f64()) / w;
        if m < worst {
            worst = m;
            worst_r = row.r;
        }
    }
    eprintln!(
        "  LP: t = {:.4}, δ = {:?}, true margin {worst:.3e} at r = {worst_r:e}",
        x[d],
        &x[..d]
    );
    Ok(Solution {
        coeffs,
        margin: worst,
    })
}
