/-
The binary64 `atan` pN programs around a polynomial evaluation `pe` (`pnAtanF`): for
`2^-27 ≤ a = |x| < 2^54`, one path with selects,

    lo = a ≤ 1,  q = RN(1/a),  ku = lo ? a : -q,  (ch, cl) = lo ? (0, 0) : (π/2)
    w = RN(ku·ku),  the tail `pnTail` on (w, ku, ch, cl)

(`arctan a = π/2 - arctan(1/a)` above `1`). `pn_atanK`: the core is within `2^p` ulp when the
kernel's bound `D` (`Mathri.Atan.pnAtanD`) satisfies `3/2·D + 2^-52 ≤ 2^p·2^-53` (`a ≤ 1`, the
kernel `pn_atan_ker`) and `D + 2^-52 + (2 + D)·2^-53 ≤ 2^p·2^-53` (`a > 1`, where
`arctan a ≥ π/4` and the ulp is at least `2^-53`).
-/
module

public import Mathri.Atan.F64.PnAtanKer
public import Mathri.Atan.F64.PnShell
import Mathri.Atan.F64.P0.SqAsin
import Mathri.Atan.F64.CoreW
import Mathri.Atan.F64.SpecReal
import Mathri.F64.EFT
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model and the program -/

/-- `arctan a` for `2^-27 ≤ a < 2^54`. -/
def pnAtanKG (nf : Bool) (pe : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  let lo := decide ((bits64 a).toNat < (0x3ff0000000000001#64).toNat)
  let q := d64 wOne64 / a
  let nq := -q
  let ku := if lo = true then a else nq
  let ch := if lo = true then d64 wZero64 else d64 wPI2h
  let cl := if lo = true then d64 wZero64 else d64 wPI2l
  pnTailG nf pe (ku * ku) ku ch cl

/-- `arctan a` with FMA. -/
abbrev pnAtanK : (Binary64 → Binary64) → Binary64 → Binary64 := pnAtanKG false

/-- `atan`. -/
def pnAtanFG (nf : Bool) (pe : Binary64 → Binary64) : Binary64 → Binary64 := atanGF (pnAtanKG nf pe)

/-- `atan` with FMA. -/
abbrev pnAtanF : (Binary64 → Binary64) → Binary64 → Binary64 := pnAtanFG false

section
variable {Γ : List Ty}

/-- `arctan a`, on `[a, …]`; the tail a call `name`, the polynomial a call `pname`. -/
def pnAtanKGIR (nf : Bool) (name pname : String) (pB : Exp [.f64] .f64) : Exp (.f64 :: Γ) .f64 :=
  -- [lo, a]
  .note (.rem "arctan a for 2^-27 <= a < 2^54. lo: a <= 1. Above 1: arctan a = pi/2 -") <|
  .note (.rem "arctan(1/a). The quotient is computed always and the arms are selected, so") <|
  .note (.rem "there is no branch.") <|
  .let_ "lo" (.ult (.bits64 (v# 0)) (.word 0x3ff0000000000001#64))
  -- [q, lo, a]
  (.let_ "q" (.div64 (.f64 wOne64) (v# 1))
  -- [nq, q, lo, a]
  (.let_ "nq" (.neg64 (v# 0))
  -- [ku, nq, q, lo, a]
  (.note (.rem "ku = a or -1/a and ch + cl = 0 or pi/2; the tail runs with w = ku^2.") <|
  .let_ "ku" (.ite (v# 2) (v# 3) (v# 0))
  -- [ch, ku, nq, q, lo, a]
  (.let_ "ch" (.ite (v# 3) (.f64 wZero64) (.f64 wPI2h))
  -- [cl, ch, ku, nq, q, lo, a]
  (.let_ "cl" (.ite (v# 4) (.f64 wZero64) (.f64 wPI2l))
  (pnTailGIR nf name pname pB (.mul64 (v# 2) (v# 2)) (v# 2) (v# 1) (v# 0)))))))

end

/-- `atan`, the program (scalar and SPMD). -/
def pnAtanGIR (nf : Bool) (name pname : String) (pB : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  atan64IRk fun _ => pnAtanKGIR nf name pname pB

/-- `atan`, the program with FMA. -/
abbrev pnAtanIR (name pname : String) (pB : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  pnAtanGIR false name pname pB

set_option maxRecDepth 20000 in
theorem pnAtanKGIR_eval (pool : Nat → Binary32) {Γ : List Ty} {nf : Bool} {name pname : String}
    {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ w, pB.evalP pool (.cons w .nil) = pe w) (a : Binary64) (ρ : Env Γ) :
    (pnAtanKGIR (Γ := Γ) nf name pname pB).evalP pool (.cons a ρ) = pnAtanKG nf pe a := by
  simp only [pnAtanKGIR, pnAtanKG, Exp.evalP, Env.get, pnTailGIR_eval pool hp]

theorem pnAtanGIR_eval {nf : Bool} {name pname : String} {pB : Exp [.f64] .f64}
    {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (x : Binary64) :
    (pnAtanGIR nf name pname pB).eval (.cons x .nil) = pnAtanFG nf pe x :=
  atan64IRk_evalG _ (fun _ a ρ => pnAtanKGIR_eval _ (hp _) a ρ) x

/-- `arctan`, the kernel's program with FMA. -/
abbrev pnAtanKIR {Γ : List Ty} (name pname : String) (pB : Exp [.f64] .f64) :
    Exp (.f64 :: Γ) .f64 :=
  pnAtanKGIR (Γ := Γ) false name pname pB

theorem pnAtanKIR_eval (pool : Nat → Binary32) {Γ : List Ty} {name pname : String}
    {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ w, pB.evalP pool (.cons w .nil) = pe w) (a : Binary64) (ρ : Env Γ) :
    (pnAtanKIR (Γ := Γ) name pname pB).evalP pool (.cons a ρ) =
      pnAtanK pe a :=
  pnAtanKGIR_eval pool hp a ρ

theorem pnAtanIR_eval {name pname : String} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (x : Binary64) :
    (pnAtanIR name pname pB).eval (.cons x .nil) = pnAtanF pe x :=
  pnAtanGIR_eval hp x

/-! ## The error -/

/-- Above `1`: `π/2 - arctan(1/a)`. -/
private theorem pn_atan_hi {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} 
    {p : ℤ}
    (ok : AtanPolyOK pe P ε L EP MP nf)
    (hhi : pnAtanD ε L EP MP + 1 / 2 ^ 52 + (2 + pnAtanD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53)
    {a : Binary64} (fa : Fin64 a) (ha1 : 1 < val a) :
    Fin64 (pnTailG nf pe (-(d64 wOne64 / a) * -(d64 wOne64 / a)) (-(d64 wOne64 / a)) (d64 wPI2h)
      (d64 wPI2l)) ∧
    |val (pnTailG nf pe (-(d64 wOne64 / a) * -(d64 wOne64 / a)) (-(d64 wOne64 / a)) (d64 wPI2h)
      (d64 wPI2l)) - Real.arctan (val a)| ≤ 2 ^ p * ulp (Real.arctan (val a)) := by
  have hA : 0 < val a := lt_trans one_pos ha1
  obtain ⟨fo, vo⟩ := wOne64_spec
  -- `q = RN(1/a)` in `[0, 1]`
  obtain ⟨fq, eq⟩ := div_ok fo fa hA.ne' (by
    rw [vo, abs_of_pos (by positivity)]
    exact (div_le_one hA).2 ha1.le |>.trans (by norm_num))
  rw [vo] at eq
  set q := d64 wOne64 / a
  have hia : 1 / val a ≤ 1 := (div_le_one hA).2 ha1.le
  have hq0 : 0 ≤ val q := by rw [eq]; exact rn_ge onGrid_zero (by positivity)
  have hq1 : val q ≤ 1 := by rw [eq]; exact rn_le onGrid_one hia
  have eq' : |val q - 1 / val a| ≤ 1 / 9007199254740992 * |1 / val a| + 1 / 2 ^ 200 := by
    rw [eq]; exact weaken_η (roundAt_err _)
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / val a)] at eq'
  -- `ku = -q`, `w = RN(q²)`
  have fnq := neg_fin fq
  have vnq := val_neg fq
  have hku : |val (-q)| ≤ 1 := by rw [vnq, abs_neg, abs_of_nonneg hq0]; exact hq1
  obtain ⟨fw, ew0⟩ := mul_ok fnq fnq ((pm hku hku).trans (by norm_num))
  rw [vnq, neg_mul_neg] at ew0
  have hw0 : 0 ≤ val (-q * -q) := by rw [ew0]; exact rn_ge onGrid_zero (mul_self_nonneg _)
  have hw1 : val (-q * -q) ≤ 1 := by rw [ew0]; exact rn_le onGrid_one (by nlinarith only [hq0, hq1])
  have ew : |val (-q * -q) - val q * val q| ≤
      1 / 9007199254740992 * |val q * val q| + 1 / 2 ^ 200 := by
    rw [ew0]; exact weaken_η (roundAt_err _)
  obtain ⟨f2h, v2h⟩ := sp64_PI2h
  obtain ⟨f2l, v2l⟩ := sp64_PI2l
  have hsub := sq_sub1 f2h fnq (by rw [v2h]; norm_num) (by rw [v2h]; norm_num) sq_PI2h_grid.1
    sq_PI2h_grid.2 hku
  obtain ⟨-, -, hpe, hP, -, -, -, hEP, hMP⟩ := id ok
  obtain ⟨fp, ep⟩ := hpe _ fw hw0 hw1
  obtain ⟨fy, v, hv, hvb⟩ := pnTailG_err nf fw fnq f2h f2l (by rw [abs_of_nonneg hw0]; exact hw1)
      hku
    (by rw [v2h]; norm_num) (by rw [v2l]; norm_num) hsub fp ep (hP _ hw0 hw1) hEP hMP
  refine ⟨fy, ?_⟩
  rw [vnq] at hvb
  have hc := pn_atan_poly ok hq0 hq1 hw0 hw1 ew
  have hMP0 : 0 ≤ MP := (abs_nonneg _).trans (hP _ hw0 hw1)
  have hEP0 : 0 ≤ EP := pnEP_nonneg nf hMP0 ((abs_nonneg _).trans ep)
  have hK0 : 0 ≤ pnK EP MP := by unfold pnK; positivity
  have hzw : |-val q * val (-q * -q)| ≤ 1 + 1 / 2 ^ 50 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hq0, abs_of_nonneg hw0]
    have := mul_le_mul hq1 hw1 hw0 zero_le_one
    linarith only [this]
  have hK := mul_le_mul_of_nonneg_left hzw hK0
  -- `arctan(1/a)` against `arctan q`
  have hl := sp64_atan_lip hq0 (by positivity : (0 : ℝ) ≤ 1 / val a)
  have hf : Real.arctan (val a) = Real.pi / 2 - Real.arctan (1 / val a) := by
    rw [one_div, Real.arctan_inv_of_pos hA]; ring
  have hp := sp64_pi2.1
  set D := pnAtanD ε L EP MP
  have hD : (ε + L / 2 ^ 52) * val q + pnK EP MP * (1 + 1 / 2 ^ 50) ≤ D := by
    have : (ε + L / 2 ^ 52) * val q ≤ ε + L / 2 ^ 52 := by
      obtain ⟨-, -, -, -, hε, hL0, -, -, -⟩ := id ok
      have h0 : 0 ≤ ε + L / 2 ^ 52 := by positivity
      nlinarith only [h0, hq1]
    simp only [D, pnAtanD]; linarith only [this]
  have hB : |v - Real.arctan (val a)| ≤ D + 1 / 2 ^ 52 := by
    have e : v - Real.arctan (val a) =
        (v - (val (d64 wPI2h) + val (d64 wPI2l) + -val q + -val q * val (-q * -q) * P (val (-q *
            -q)))) +
        (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2) -
        (val q + val q * val (-q * -q) * P (val (-q * -q)) - Real.arctan (val q)) -
        (Real.arctan (val q) - Real.arctan (1 / val a)) := by
      rw [hf]; ring
    rw [e]
    have s1 := abs_sub ((v - (val (d64 wPI2h) + val (d64 wPI2l) + -val q +
        -val q * val (-q * -q) * P (val (-q * -q)))) + (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi
            / 2) -
        (val q + val q * val (-q * -q) * P (val (-q * -q)) - Real.arctan (val q)))
      (Real.arctan (val q) - Real.arctan (1 / val a))
    have s2 := abs_sub ((v - (val (d64 wPI2h) + val (d64 wPI2l) + -val q +
        -val q * val (-q * -q) * P (val (-q * -q)))) + (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi
            / 2))
      (val q + val q * val (-q * -q) * P (val (-q * -q)) - Real.arctan (val q))
    have s3 := abs_add_le (v - (val (d64 wPI2h) + val (d64 wPI2l) + -val q +
        -val q * val (-q * -q) * P (val (-q * -q)))) (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi /
            2)
    linarith only [s1, s2, s3, hvb, hK, hp, hc, hl, eq', hD, hia]
  -- `π/4 ≤ arctan a < π/2`
  have hpi := Real.pi_gt_three
  have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
  have hf1 : Real.pi / 4 ≤ Real.arctan (val a) := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone ha1.le
  have hf2 : Real.arctan (val a) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hu := ulp_ge_pow (v := Real.arctan (val a)) (E := -1) (by
    rw [abs_of_pos (by linarith only [hf1, hpi])]; norm_num; linarith only [hf1, hpi])
  rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hu
  have hr := pn_round hv hB
  rw [abs_of_pos (a := Real.arctan (val a)) (by linarith only [hf1, hpi])] at hr
  have h2p : (0 : ℝ) ≤ 2 ^ p := zpow_nonneg (by norm_num) _
  have hpu := mul_le_mul_of_nonneg_left hu h2p
  rw [show (2 : ℝ) ^ p * (1 / 2 ^ 53) = 2 ^ p / 2 ^ 53 by ring] at hpu
  linarith only [hr, hhi, hpu, hf2, hpi4]

/-- **The core of `atan`** within `2^p` ulp. -/
theorem pn_atanK {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} {p : ℤ}
    (ok : AtanPolyOK pe P ε L EP MP nf) (hD : pnAtanD ε L EP MP ≤ 1 / 2 ^ 20)
    (hlo : 3 / 2 * pnAtanD ε L EP MP + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    (hhi : pnAtanD ε L EP MP + 1 / 2 ^ 52 + (2 + pnAtanD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53) :
    AtanCoreOK (pnAtanKG nf pe) p := by
  intro a w fa ta hw0 hw1 va
  have ha0 : 1 / 2 ^ 27 ≤ val a := by
    rw [va, ← sp64_wa_at]; exact sp64_le (by norm_num) hw0
  have hb : (bits64 a).toNat = w := by rw [sp64_bits, ta]
  have hc : (0x3ff0000000000001#64).toNat = wOne64 + 1 := rfl
  by_cases h : (bits64 a).toNat < (0x3ff0000000000001#64).toNat
  · have e : pnAtanKG nf pe a = pnAtanKerG nf pe a := by
      simp only [pnAtanKG, h, decide_true, ↓reduceIte, pnAtanKerG]
    rw [e]
    rw [hb, hc] at h
    have ha1 : val a ≤ 1 := by
      rw [va, ← sp64_wa_one]; exact sp64_le (by norm_num; omega) (by omega)
    obtain ⟨fy, hy⟩ := pn_atan_ker ok hD fa ha0 ha1
    refine ⟨fy, hy.trans ?_⟩
    have hf0 : 0 ≤ Real.arctan (val a) :=
      Real.arctan_nonneg.2 (le_trans (by norm_num) ha0)
    have hu := ulp_ge (Real.arctan (val a))
    rw [abs_of_nonneg hf0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    have h2p : (0 : ℝ) ≤ 2 ^ p := zpow_nonneg (by norm_num) _
    have k1 := mul_le_mul_of_nonneg_right hlo hf0
    have k2 := mul_le_mul_of_nonneg_left hu h2p
    have e2 : 2 ^ p / 2 ^ 53 * Real.arctan (val a) = 2 ^ p * (1 / 2 ^ 53 * Real.arctan (val a)) :=
        by
      ring
    linarith only [k1, k2, e2]
  · have e : pnAtanKG nf pe a = pnTailG nf pe (-(d64 wOne64 / a) * -(d64 wOne64 / a)) (-(d64 wOne64
      / a))
        (d64 wPI2h) (d64 wPI2l) := by
      simp only [pnAtanKG, h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    rw [hb, hc] at h
    have ha1 : 1 < val a := by
      have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h)
      rw [sp64_wa_one1, ← va] at this
      exact lt_of_lt_of_le (by norm_num) this
    exact pn_atan_hi ok hhi fa ha1

/-- **`atan` around the polynomial** within `2^p` ulp, `p ≥ 0`. -/
theorem pnAtanF_spec {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} {p : ℤ} (hp
    : 0 ≤ p)
    (ok : AtanPolyOK pe P ε L EP MP nf) (hD : pnAtanD ε L EP MP ≤ 1 / 2 ^ 20)
    (hlo : 3 / 2 * pnAtanD ε L EP MP + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    (hhi : pnAtanD ε L EP MP + 1 / 2 ^ 52 + (2 + pnAtanD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53) :
    AtanSpec64 (pnAtanFG nf pe) p :=
  atanGF_spec hp (pn_atanK ok hD hlo hhi)

end Mathri.Atan
