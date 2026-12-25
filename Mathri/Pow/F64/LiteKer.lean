/-
The kernels in plain binary64 of the binary64 powers, for the tiers below `p0`: on a reduction
`(y, r, s)`, where `s + log2(1 + r)` stands for a real `L` (`InS`) and the exponent `X` is next to `y·L`,

    l = fma(r², Q(r), fma(r, C1, s))     t = y·l
    v = t + 3·2^43,  rr = t - (v - 3·2^43),  T ≈ 2^(n/256)  as in `Mathri.Pow.F64.Fs`
    2^X ≈ fma(T, rr·P(rr), T)

with one pass, and one test, `|t| < A`, `A` a constant or, by `|y| < 2048`, one of two (`Lim`): what `s` rounds is
within `2^-53·(|L| + 0.53)`, better for a small `y`. Off the range, `+∞` for `t > 1025` and `+0` for `t < -1077`.
`Poly` holds the polynomials: `p12` (degrees 6 and 3) and `p25` (degrees 4 and 2). `lt_spec`: where the test
passes, the result is within `2^p` ulp, if the errors, in all `Budget`, allow it (`lt_far`: off the range).
-/
module

public import Mathri.Pow.F64.CR.FastEnds
import Mathri.Pow.F64.CR.FastKer
public import Mathri.Pow.F64.CR.DdSL
import Mathri.Pow.F64.CR.FastMul
import Mathri.Pow.F64.LitePoly
import Mathri.Pow.F64.Far
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.Lite

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (wSH44 p0TabOK)
open Mathri.Pow.F64.Fs (wC1h fsExp fsT)
open Mathri.Pow.F64.Dd (ddExpOK)

set_option exponentiation.threshold 2000

/-! ## The polynomials -/

/-- `Q` on `r` and `r²`, and `P`, as models and as programs. -/
structure Poly where
  Q : Binary64 → Binary64 → Binary64
  P : Binary64 → Binary64
  QIR : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64
  PIR : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64
  evQ : ∀ {Γ : List Ty} (a b : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ),
    (QIR a b).evalP pool ρ = Q (a.evalP pool ρ) (b.evalP pool ρ)
  evP : ∀ {Γ : List Ty} (a : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ),
    (PIR a).evalP pool ρ = P (a.evalP pool ρ)

/-- `κ` and `ε` bound the errors of the polynomials, the roundings of `Q` and of `rr·P(rr)` included. -/
structure Poly.OK (S : Poly) (κ ε : ℝ) : Prop where
  q : ∀ r : Binary64, Fin64 r → |val r| ≤ 3 / 1024 → Fin64 (S.Q r (r * r)) ∧ |val (S.Q r (r * r))| ≤ 3 / 4 ∧
    |val r * (3248660424278399 / 2251799813685248) + val r ^ 2 * val (S.Q r (r * r)) -
      Real.logb 2 (1 + val r)| ≤ κ * |val r|
  p : ∀ r : Binary64, Fin64 r → |val r| ≤ 1 / 511 → Fin64 (r * S.P r) ∧ |val (r * S.P r)| ≤ 14 / 10000 ∧
    |val (r * S.P r) - ((2 : ℝ) ^ val r - 1)| ≤ ε

/-! ## The kernel -/

def ltL (S : Poly) (r s : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (r * r) (S.Q r (r * r)) (ExecFloat.Binary.fma r (d64 wC1h) s)

/-- `1025` and `-1077`. -/
def wH1 : Nat := 0x4090040000000000
def wL1 : Nat := 0xc090d40000000000

/-- The bound of `|t|`, by `y`. -/
structure Lim where
  A : Binary64 → BitVec 64
  IR : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .u64
  ev : ∀ {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ), (IR y).evalP Fs.P0 ρ = A (y.evalP Fs.P0 ρ)

/-- One bound. -/
def Lim.one (a : BitVec 64) : Lim := ⟨fun _ => a, fun _ => .word a, fun _ _ => rfl⟩

/-- `a` for `|y| < 2048`, else `b`. -/
def Lim.two (a b : BitVec 64) : Lim where
  A y := if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat <
    (0x40a0000000000000#64).toNat) then a else b
  IR y := .ite (.ult (.and (.bits64 y) (.word 0x7fffffffffffffff#64)) (.word 0x40a0000000000000#64)) (.word a) (.word b)
  ev _ _ := rfl

def ltRun (E : List (BitVec 64)) (A : Lim) (S : Poly) (y r s : Binary64) : Binary64 × BitVec 64 × Unit :=
  let t := y * ltL S r s
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64).toNat < (A.A y).toNat then
    let v := t + d64 wSH44
    let rr := t - (v - d64 wSH44)
    (ExecFloat.Binary.fma (fsT E v) (rr * S.P rr) (fsT E v), 0#64, ())
  else Fs.farV wH1 wL1 t

/-- On `[s, r, y, …]`. The test comes before the exponential: where it fails, the word of `T` may be that of an
infinity or a NaN, and the operations on it would raise flags. -/
def ltIR (E : List (BitVec 64)) (A : Lim) (S : Poly) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  -- r2: [s, r, y]; l: [r2, s, r, y]; t: [l, r2, s, r, y]; v: [t, l, …]; rr: [v, t, …]
  .let_ (.mul64 (v# 1) (v# 1))
  (.let_ (.fma64 (v# 0) (S.QIR (v# 2) (v# 0)) (.fma64 (v# 2) (.f64 wC1h) (v# 1)))
  (.let_ (.mul64 (v# 4) (v# 0))
  (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (A.IR (v# 5)))
    (.let_ (.add64 (v# 0) (.f64 wSH44))
    (.let_ (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH44)))
    -- b: [rr, v, t, …]; T: [b, rr, v, t, …]; then [T, b, rr, v, t, …]
    (.let_ (.bits64 (v# 1))
    (.let_ (.ofBits64 (.iadd (.shl (v# 0) 44) (.table E (.trunc (.shl (.and (v# 0) (.word 255#64)) 1)))))
    (.tcons (.fma64 (v# 0) (.mul64 (v# 2) (S.PIR (v# 2))) (v# 0)) (.tcons (.word 0#64) .tnil))))))
    (Fs.farIR1 wH1 wL1 (v# 0)))))

theorem ltIR_eval (E : List (BitVec 64)) (A : Lim) (S : Poly) {Γ : List Ty}
    (y r s : Binary64) (ρ : Env Γ) : (ltIR E A S).evalP Fs.P0 (.cons s (.cons r (.cons y ρ))) =
      ltRun E A S y r s := by
  simp only [ltIR, Fs.farIR1, Fs.farIR, Exp.evalP, Env.get, S.evQ, S.evP, A.ev, decide_eq_true_eq]
  unfold ltRun Fs.farV Fs.farE
  simp only [decide_eq_true_eq]
  change (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y * ltL S r s)) &&& 0x7fffffffffffffff#64).toNat <
    (A.A y).toNat then _ else _) = _
  by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y * ltL S r s)) &&& 0x7fffffffffffffff#64).toNat <
    (A.A y).toNat
  · rw [ite_eq_left hc, ite_eq_left hc]; rfl
  · rw [ite_eq_right hc, ite_eq_right hc]; rfl

/-! ## The errors -/

/-- `s + log2(1 + r)` stands for `L`, within `e·|L|` and within `1.01·2^-53·|L| + c`. -/
structure InS (e c L : ℝ) (r s : Binary64) : Prop where
  fr : Fin64 r
  fs : Fin64 s
  hr : |val r| ≤ 3 / 1024
  hrL : |val r| ≤ 11 / 10 * |L|
  hL0 : 1 / 2 ^ 62 ≤ |L|
  hL : |L| ≤ 1102
  err : |val s + Real.logb 2 (1 + val r) - L| ≤ e * |L|
  err2 : |val s + Real.logb 2 (1 + val r) - L| ≤ 101 / 100 / 2 ^ 53 * |L| + c

private theorem c1_val : Fin64 (d64 wC1h) ∧ val (d64 wC1h) = 3248660424278399 / 2251799813685248 := by
  have := of_decodes (w := wC1h) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The logarithm. -/
theorem ltL_spec {S : Poly} {κ ε e c L : ℝ} (hS : S.OK κ ε) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 20)
    (he : e ≤ 1 / 2 ^ 20) {r s : Binary64} (H : InS e c L r s) :
    Fin64 (ltL S r s) ∧ |val (ltL S r s) - L| ≤
      |val s + Real.logb 2 (1 + val r) - L| + (11 / 10 * κ + 204 / 100 / 2 ^ 53) * |L| := by
  obtain ⟨fr, fs, hr, hrL, hL0, hL, err, -⟩ := H
  obtain ⟨fQ, bQ, eQ⟩ := hS.q r fr hr
  have r0 := abs_nonneg (val r)
  have l0 := abs_nonneg L
  have sq0 := sq_nonneg (val r)
  have sq1 : val r ^ 2 ≤ 323 / 100000 * |L| := by
    rw [← sq_abs, sq]
    refine (mul_le_mul hr hrL r0 (by norm_num)).trans ?_
    linarith only [l0]
  have el := Mathri.Real.abs_logb2_one_add_le (hr.trans (by norm_num))
  have bs : |val s| ≤ 1200 := by
    have a := abs_le_of_sub err
    have b := abs_sub (val s + Real.logb 2 (1 + val r)) (Real.logb 2 (1 + val r))
    rw [add_sub_cancel_right] at b
    have c := mul_le_mul he hL l0 (by norm_num)
    linarith only [a, b, c, el, hr, hL]
  have eL := err.trans (mul_le_mul_of_nonneg_right he l0)
  have eK := eQ.trans (mul_le_mul_of_nonneg_left hrL hκ0)
  have eK' := eQ.trans (mul_le_mul hκ hrL r0 (by norm_num))
  -- `fma(r, C1, s)`
  obtain ⟨f1, e1, -⟩ := rn_fma fr c1_val.1 fs hr (B := 2)
    (by rw [c1_val.2, abs_of_pos (by norm_num)]; norm_num) bs (by norm_num)
  have e1 := weaken_η e1
  rw [c1_val.2] at e1
  have b1 : |val r * (3248660424278399 / 2251799813685248) + val s| ≤ 1003 / 1000 * |L| := by
    have q := pm (le_of_eq (abs_of_nonneg sq0) : |val r ^ 2| ≤ val r ^ 2) bQ
    have a := abs_add_le (val r * (3248660424278399 / 2251799813685248) + val r ^ 2 * val (S.Q r (r * r)) -
      Real.logb 2 (1 + val r)) ((val s + Real.logb 2 (1 + val r) - L) + (L - val r ^ 2 * val (S.Q r (r * r))))
    have b := abs_add_le (val s + Real.logb 2 (1 + val r) - L) (L - val r ^ 2 * val (S.Q r (r * r)))
    have c := abs_sub L (val r ^ 2 * val (S.Q r (r * r)))
    rw [show val r * (3248660424278399 / 2251799813685248) + val r ^ 2 * val (S.Q r (r * r)) -
      Real.logb 2 (1 + val r) + ((val s + Real.logb 2 (1 + val r) - L) +
        (L - val r ^ 2 * val (S.Q r (r * r)))) =
      val r * (3248660424278399 / 2251799813685248) + val s by ring] at a
    linarith only [a, b, c, q, eK', eL, sq1, l0]
  -- `r²`
  obtain ⟨f2, e2, -⟩ := rn_mul fr fr hr hr (by norm_num)
  have e2 := weaken_η e2
  rw [← sq, abs_of_nonneg sq0] at e2
  have b2 : |val (r * r)| ≤ 1 := by
    have := abs_le_of_sub e2
    rw [abs_of_nonneg sq0] at this
    have sq2 : val r ^ 2 ≤ (3 / 1024) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ r0 hr 2
    linarith only [this, sq2]
  have m := pm e2 bQ
  have p2 := pm (le_of_eq (abs_of_nonneg sq0) : |val r ^ 2| ≤ val r ^ 2) bQ
  -- the last FMA
  unfold ltL
  generalize ExecFloat.Binary.fma r (d64 wC1h) s = p at *
  have bp := abs_le_of_sub e1
  obtain ⟨f3, e3, -⟩ := rn_fma f2 fQ f1 b2 (B := 1) (by linarith only [bQ]) (C := 1200)
    (by linarith only [bp, b1, hL]) (by norm_num)
  have e3 := weaken_η e3
  refine ⟨f3, ?_⟩
  generalize val (ExecFloat.Binary.fma (r * r) (S.Q r (r * r)) p) = ℓ at *
  generalize val (S.Q r (r * r)) = q at *
  have a1 := abs_add_le (val (r * r) * q) (val p)
  have a2 := abs_add_le ((val (r * r) - val r ^ 2) * q) (val r ^ 2 * q)
  rw [show (val (r * r) - val r ^ 2) * q + val r ^ 2 * q = val (r * r) * q by ring] at a2
  have t1 := abs_add_le (ℓ - (val (r * r) * q + val p)) (((val (r * r) - val r ^ 2) * q +
    (val p - (val r * (3248660424278399 / 2251799813685248) + val s))) +
      ((val r * (3248660424278399 / 2251799813685248) + val r ^ 2 * q - Real.logb 2 (1 + val r)) +
        (val s + Real.logb 2 (1 + val r) - L)))
  have t2 := abs_add_le ((val (r * r) - val r ^ 2) * q + (val p - (val r * (3248660424278399 /
    2251799813685248) + val s))) ((val r * (3248660424278399 / 2251799813685248) + val r ^ 2 * q -
      Real.logb 2 (1 + val r)) + (val s + Real.logb 2 (1 + val r) - L))
  have t3 := abs_add_le ((val (r * r) - val r ^ 2) * q)
    (val p - (val r * (3248660424278399 / 2251799813685248) + val s))
  have t4 := abs_add_le (val r * (3248660424278399 / 2251799813685248) + val r ^ 2 * q -
    Real.logb 2 (1 + val r)) (val s + Real.logb 2 (1 + val r) - L)
  rw [show ℓ - (val (r * r) * q + val p) + (((val (r * r) - val r ^ 2) * q +
    (val p - (val r * (3248660424278399 / 2251799813685248) + val s))) +
      ((val r * (3248660424278399 / 2251799813685248) + val r ^ 2 * q - Real.logb 2 (1 + val r)) +
        (val s + Real.logb 2 (1 + val r) - L))) = ℓ - L by ring] at t1
  rw [add_mul]
  rw [show κ * (11 / 10 * |L|) = 11 / 10 * κ * |L| by ring] at eK
  linarith only [t1, t2, t3, t4, a1, a2, m, p2, e3, e1, b1, bp, eK, sq1, hL0, l0]

/-- What is left for the exponential: the error `d` of the exponent and the rest fit in `2^p` ulp. -/
def Budget (p : ℤ) (ε d : ℝ) : Prop := 0 ≤ d ∧ d ≤ 1 / 2 ^ 20 ∧ ε ≤ 1 / 2 ^ 20 ∧
  695 / 1000 * d + 1004 / 1000 * ε + 3 / 2 ^ 53 ≤ 2 ^ p * (1 / 2 ^ 53) * (998 / 1000)

/-- The last step, over the reals. -/
private theorem combine {T q z : Binary64} {ε d W Tt E D δ X : ℝ} {p : ℤ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2 ^ 20)
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 2 ^ 20)
    (hB : 695 / 1000 * d + 1004 / 1000 * ε + 3 / 2 ^ 53 ≤ 2 ^ p * (1 / 2 ^ 53) * (998 / 1000))
    (w0 : 0 < W) (hw : (2 : ℝ) ^ (-1002 : ℤ) ≤ W) (t0 : 0 < val T)
    (t1 : val T ≤ 2 ^ (1022 : ℤ)) (tt : |Tt| ≤ 1 / 2 ^ 53)
    (t3 : |val T * (1 + Tt) - W| ≤ val T / 2 ^ 89) (bq : |val q| ≤ 14 / 10000)
    (eq : |val q - (E - 1)| ≤ ε) (bδ : |δ| ≤ d + 1 / 2 ^ 61) (eδ : |D - 1| ≤ 6933 / 10000 * |δ|)
    (eX : X = W * (E * D)) (hu : 2 ^ (-53 : ℤ) * |X| ≤ ulp X) (fT : Fin64 T) (fq : Fin64 q)
    (hz : z = ExecFloat.Binary.fma T q T) : Fin64 z ∧ |val z - X| ≤ 2 ^ p * ulp X := by
  -- `T` against `W`
  have a1 : |val T - W| ≤ val T * (1 / 2 ^ 53 + 1 / 2 ^ 89) := by
    have a := abs_sub (val T * (1 + Tt) - W) (val T * Tt)
    rw [show val T * (1 + Tt) - W - val T * Tt = val T - W by ring] at a
    have b := pm (abs_of_pos t0).le tt
    linarith only [a, b, t3]
  have T2 : val T ≤ (1 + 1 / 2 ^ 52) * W := by
    have := (abs_le.1 a1).2
    linarith only [this, w0]
  -- `E·D` against `1 + q`
  obtain ⟨q1, q2⟩ := abs_le.1 bq
  obtain ⟨e1, e2⟩ := abs_le.1 eq
  have bE : |E| ≤ 10015 / 10000 := by rw [abs_le]; constructor <;> linarith only [q1, q2, e1, e2, ε1]
  have b1 := pm bE (eδ.trans (mul_le_mul_of_nonneg_left bδ (by norm_num)))
  have b2 : |E * D - (1 + val q)| ≤ ε + 10015 / 10000 * (6933 / 10000 * (d + 1 / 2 ^ 61)) := by
    have a := abs_sub (E * (D - 1)) (val q - (E - 1))
    rw [show E * (D - 1) - (val q - (E - 1)) = E * D - (1 + val q) by ring] at a
    linarith only [a, b1, eq]
  have b3 : 998 / 1000 ≤ E * D := by
    have := (abs_le.1 b2).1
    linarith only [this, q1, ε1, d1]
  have hX : 998 / 1000 * W ≤ |X| := by
    rw [eX]
    refine le_trans ?_ (le_abs_self _)
    have := mul_le_mul_of_nonneg_left b3 w0.le
    linarith only [this]
  -- the rounding
  have c1 : |val T * val q + val T| ≤ 1002 / 1000 * val T := by
    have a := abs_add_le (val T * val q) (val T)
    have b := pm (abs_of_pos t0).le bq
    rw [abs_of_pos t0] at a
    linarith only [a, b, t0]
  have fz : Fin64 z := by
    rw [hz]
    refine fma_fin fT fq fT (c1.trans ?_)
    rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    linarith only [t1, t0]
  refine ⟨fz, ?_⟩
  have ez := roundAt_err (val T * val q + val T)
  rw [← fma_val (hz ▸ fz), ← hz, u_val] at ez
  have hη : η ≤ W / 2 ^ 60 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hw (by norm_num))
    unfold η; norm_num
  have m1 := pm a1 (show |1 + val q| ≤ 1002 / 1000 by rw [abs_le]; constructor <;> linarith only [q1, q2])
  have m2 := pm (abs_of_pos w0).le b2
  have t := abs_add_le (val z - (val T * val q + val T)) ((val T - W) * (1 + val q) -
    W * (E * D - (1 + val q)))
  have t' := abs_sub ((val T - W) * (1 + val q)) (W * (E * D - (1 + val q)))
  rw [show val z - (val T * val q + val T) + ((val T - W) * (1 + val q) - W * (E * D - (1 + val q))) =
    val z - X by rw [eX]; ring] at t
  have key : |val z - X| ≤ W * (2 ^ p * (1 / 2 ^ 53) * (998 / 1000)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB w0.le)
    have n1 := mul_nonneg w0.le d0
    have n2 := mul_nonneg w0.le ε0
    linarith only [t, t', ez, c1, hη, m1, m2, T2, n1, n2, w0]
  have pp := two_zpow_pos p
  have u1 := mul_le_mul_of_nonneg_left hu pp.le
  have u2 := mul_le_mul_of_nonneg_left hX (mul_nonneg pp.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1
  linarith only [key, u1, u2]

/-- **The exponential**, of a `t` within `d` of `X`. -/
theorem ltE_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {S : Poly}
    {κ ε d X : ℝ} {p : ℤ} (hS : S.OK κ ε) (hB : Budget p ε d) {t : Binary64} (ft : Fin64 t)
    (ht : |val t| ≤ 1000) (hd : |X - val t| ≤ d) :
    let v := t + d64 wSH44
    let rr := t - (v - d64 wSH44)
    let z := ExecFloat.Binary.fma (fsT (fsExp E) v) (rr * S.P rr) (fsT (fsExp E) v)
    Fin64 z ∧ |val z - (2 : ℝ) ^ X| ≤ 2 ^ p * ulp ((2 : ℝ) ^ X) := by
  intro v rr z
  obtain ⟨d0, d1, ε1, hB⟩ := hB
  obtain ⟨fS, vS⟩ := Fs.wSH_spec
  have fV : Fin64 v := add_fin ft fS (by
    have := abs_add_le (val t) (val (d64 wSH44))
    rw [vS] at this ⊢
    refine this.trans ((add_le_add ht (le_refl _)).trans ?_)
    norm_num)
  have vV := add_val fV
  rw [vS] at vV
  obtain ⟨n, c1, c2, c3, c4⟩ := Fs.fs_index fV vV (ht.trans (by norm_num))
  obtain ⟨fT, -, t0, t1, tt, t3⟩ := Fs.fsT_spec hE hE' c1 c4
  generalize Fs.fsTt (fsExp E) v = Tt at *
  -- `rr`
  have hnr : |(n : ℝ)| ≤ 261376 := by rw [← Int.cast_abs]; exact_mod_cast c1
  have hn1 : |(n : ℝ) / 256| ≤ 1021 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)]; linarith only [hnr]
  have e1 : val v - val (d64 wSH44) = n / 256 := by rw [c2, vS]; ring
  have f1 := sub_fin fV fS (by rw [e1]; exact hn1.trans (by norm_num))
  have v1 : val (v - d64 wSH44) = n / 256 := by
    rw [sub_exact f1 ?_, e1]
    rw [e1]
    have := onGrid_of_int n (-8) (c1.trans_lt (by norm_num)) (by norm_num)
    rwa [show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num, mul_one_div] at this
  obtain ⟨fr, er, -⟩ := rn_sub (B := 1021) ft f1 ht (by rw [v1]; exact hn1) (by norm_num)
  have er := weaken_η er
  rw [v1] at er
  have br := abs_le_of_sub er
  change |val rr - _| ≤ _ at er
  change |val rr| ≤ _ at br
  obtain ⟨fq, bq, eq⟩ := hS.p rr fr (by linarith only [br, c3])
  change Fin64 rr at fr
  obtain ⟨q, hqd⟩ : ∃ q, q = rr * S.P rr := ⟨_, rfl⟩
  rw [← hqd] at fq bq eq
  -- `2^X` against `2^(n/256)·(1 + q)`
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = X - n / 256 - val rr := ⟨_, rfl⟩
  have bδ : |δ| ≤ d + 1 / 2 ^ 61 := by
    have a := abs_sub (X - val t) (val rr - (val t - n / 256))
    rw [show X - val t - (val rr - (val t - n / 256)) = δ by rw [hδ]; ring] at a
    linarith only [a, hd, er, c3]
  have l1 := Mathri.Real.log2_lt
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have eδ : |(2 : ℝ) ^ δ - 1| ≤ 6933 / 10000 * |δ| := by
    have h0 := abs_nonneg δ
    have a : |δ * Real.log 2| ≤ |δ| * (6932 / 10000) := by
      rw [abs_mul, abs_of_pos l0]; exact mul_le_mul_of_nonneg_left l1.le h0
    have b := Real.abs_exp_sub_one_sub_id_le (x := δ * Real.log 2) (a.trans (by linarith only [bδ, d1]))
    rw [← Mathri.Real.two_rpow_eq, ← sq_abs, sq] at b
    have c := mul_le_mul (a.trans (by linarith only [bδ, d1, h0] : _ ≤ (1 / 2 ^ 19 : ℝ))) a (abs_nonneg _)
      (by positivity)
    have g := abs_add_le ((2 : ℝ) ^ δ - 1 - δ * Real.log 2) (δ * Real.log 2)
    rw [sub_add_cancel] at g
    linarith only [a, b, c, g, h0]
  have eX : (2 : ℝ) ^ X = (2 : ℝ) ^ ((n : ℝ) / 256) * ((2 : ℝ) ^ val rr * (2 : ℝ) ^ δ) := by
    rw [← Mathri.Real.two_rpow_add, ← Mathri.Real.two_rpow_add]; congr 1; rw [hδ]; ring
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans eq
  have w0 := Mathri.Real.two_rpow_pos ((n : ℝ) / 256)
  have hw : (2 : ℝ) ^ (-1002 : ℤ) ≤ (2 : ℝ) ^ ((n : ℝ) / 256) := by
    rw [← Mathri.Real.two_rpow_int]
    refine Mathri.Real.two_rpow_le ?_
    have a := (abs_le.1 c3).2
    have b := (abs_le.1 ht).1
    push_cast
    linarith only [a, b]
  exact combine d0 d1 ε0 ε1 hB w0 hw t0 t1 tt t3 bq eq bδ eδ eX (ulp_ge _) fT fq (by rw [hqd])

/-- `t = y·l` against `X`: `e'` and `d'` bound the error of `y·(s + log2(1 + r))`. -/
private theorem prod {κ e e' d' d L X Y l s t : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 34) (he : e ≤ 1 / 2 ^ 34)
    (he' : 0 ≤ e') (hs : s ≤ e * |L|) (hy : |Y| * s ≤ e' * |Y * L| + d')
    (el : |l - L| ≤ s + (11 / 10 * κ + 204 / 100 / 2 ^ 53) * |L|)
    (et : |t - Y * l| ≤ 1 / 9007199254740992 * |Y * l| + 1 / 2 ^ 200) (hX : |X - Y * L| ≤ d) :
    |X - t| ≤ d + d' + (e' + 11 / 10 * κ + 305 / 100 / 2 ^ 53) * (|t| * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 190) + 1 / 2 ^ 190 ∧
      |X - t| ≤ d + 1 / 2 ^ 30 * |t| + 1 / 2 ^ 190 := by
  obtain ⟨g, hg⟩ : ∃ g, g = 11 / 10 * κ + 204 / 100 / 2 ^ 53 := ⟨_, rfl⟩
  rw [← hg] at el
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have g1 : g ≤ 1 / 2 ^ 33 := by rw [hg]; linarith only [hκ]
  have y0 := abs_nonneg Y
  have yL := abs_nonneg (Y * L)
  have m := mul_le_mul_of_nonneg_left el y0
  rw [← abs_mul, mul_add, mul_left_comm |Y| g, ← abs_mul Y L] at m
  have m1 := mul_le_mul_of_nonneg_left hs y0
  rw [mul_left_comm, ← abs_mul Y L] at m1
  have m2 := mul_le_mul_of_nonneg_right he yL
  have m3 := mul_le_mul_of_nonneg_right g1 yL
  -- `|y·L|` against `|t|`
  have a1 := abs_sub_abs_le_abs_sub (Y * l) t
  rw [abs_sub_comm] at a1
  have a2 := abs_sub_abs_le_abs_sub (Y * L) (Y * l)
  rw [show Y * L - Y * l = -(Y * (l - L)) by ring, abs_neg] at a2
  have a3 := abs_add_le (Y * (l - L)) (Y * L)
  rw [show Y * (l - L) + Y * L = Y * l by ring] at a3
  have b1 : |Y * L| ≤ |t| * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 190 := by linarith only [a1, a2, et, m, m1, m2, m3, yL]
  have t1 := abs_sub (X - Y * L) (t - Y * L)
  rw [show X - Y * L - (t - Y * L) = X - t by ring] at t1
  have t2 := abs_add_le (t - Y * l) (Y * (l - L))
  rw [show t - Y * l + Y * (l - L) = t - Y * L by ring] at t2
  have b2 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ e' + 11 / 10 * κ + 305 / 100 / 2 ^ 53)
  constructor
  · have m0 := m
    rw [hg] at m0
    linarith only [t1, t2, hX, m0, m, m1, m2, m3, hy, et, a3, b2, yL]
  · linarith only [t1, t2, hX, m, m1, m2, m3, et, a3, b1, yL, abs_nonneg t]

/-- **The kernel**: where the test passes, within `2^p` ulp. -/
theorem lt_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {S : Poly}
    {κ ε e c e' d' d L X Ar : ℝ} {p : ℤ} {A : Lim} (hS : S.OK κ ε) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 34)
    (he : e ≤ 1 / 2 ^ 34) {y r s : Binary64} (hA0 : 2 ^ 52 ≤ (A.A y).toNat) (hA : (A.A y).toNat < 0x7ff0000000000000)
    (hAr : wordAbs (A.A y).toNat = Ar) (hA1 : Ar ≤ 1000) (H : InS e c L r s)
    (hX : |X - val y * L| ≤ d) (he0 : 0 ≤ e')
    (hy : |val y| * |val s + Real.logb 2 (1 + val r) - L| ≤ e' * |val y * L| + d')
    (hB : Budget p ε (d + d' + (e' + 11 / 10 * κ + 305 / 100 / 2 ^ 53) * (Ar * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 190) +
      1 / 2 ^ 190))
    (hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y * ltL S r s)) &&& 0x7fffffffffffffff#64).toNat <
      (A.A y).toNat) : Fin64 (ltRun (fsExp E) A S y r s).1 ∧
      |val (ltRun (fsExp E) A S y r s).1 - (2 : ℝ) ^ X| ≤ 2 ^ p * ulp ((2 : ℝ) ^ X) := by
  unfold ltRun
  simp only
  rw [ite_eq_left hc]
  obtain ⟨ft, ht⟩ := Fs.fs_lt hA0 hA hc
  rw [hAr] at ht
  obtain ⟨fl, el⟩ := ltL_spec hS hκ0 (hκ.trans (by norm_num)) (he.trans (by norm_num)) H
  have et := weaken_η (roundAt_err (val y * val (ltL S r s)))
  rw [← mul_val ft] at et
  refine ltE_spec hE hE' hS hB ft (ht.le.trans hA1) ((prod hκ0 hκ he he0 H.err hy el et hX).1.trans ?_)
  have := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right ht.le
    (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 30)) (1 / 2 ^ 190))
    (by positivity : 0 ≤ e' + 11 / 10 * κ + 305 / 100 / 2 ^ 53)
  linarith only [this]

/-- **Off the range.** -/
theorem lt_far {E : List (BitVec 64)} {S : Poly} {κ ε e c d L X : ℝ} {p : ℤ} (hp : 0 ≤ p) {A : Lim} (hS : S.OK κ ε)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 34) (he : e ≤ 1 / 2 ^ 34) (hd : d ≤ 1 / 2 ^ 20) {y r s : Binary64}
    (H : InS e c L r s) (fy : Fin64 y) (by' : |val y| ≤ 2 ^ 64) (hX : |X - val y * L| ≤ d)
    (hc : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y * ltL S r s)) &&& 0x7fffffffffffffff#64).toNat <
      (A.A y).toNat) (h : (ltRun (fsExp E) A S y r s).2.1 = 0#64) :
    Close64 (ltRun (fsExp E) A S y r s).1 ((2 : ℝ) ^ X) p := by
  unfold ltRun at h ⊢
  simp only at h ⊢
  rw [ite_eq_right hc] at h ⊢
  obtain ⟨fl, el⟩ := ltL_spec hS hκ0 (hκ.trans (by norm_num)) (he.trans (by norm_num)) H
  have bl : |val (ltL S r s)| ≤ 1200 := by
    have a := abs_le_of_sub el
    have b := H.err.trans (mul_le_mul_of_nonneg_right he (abs_nonneg L))
    have c := mul_le_mul_of_nonneg_right (by linarith only [hκ] : 11 / 10 * κ + 204 / 100 / 2 ^ 53 ≤ (1 / 2 ^ 30 : ℝ))
      (abs_nonneg L)
    linarith only [a, b, c, H.hL]
  generalize ltL S r s = l at *
  have ft : Fin64 (y * l) := mul_fin fy fl ((pm by' bl).trans (by norm_num))
  have et := weaken_η (roundAt_err (val y * val l))
  rw [← mul_val ft] at et
  have hy : |val y| * |val s + Real.logb 2 (1 + val r) - L| ≤ 1 / 2 ^ 34 * |val y * L| + 0 := by
    have := mul_le_mul_of_nonneg_left (H.err.trans (mul_le_mul_of_nonneg_right he (abs_nonneg L))) (abs_nonneg (val y))
    rw [abs_mul]; linarith only [this]
  have P := (prod hκ0 hκ he (by positivity) H.err hy el et hX).2
  have P : |X - val (y * l)| ≤ 1 / 2000 * |val (y * l)| + 1 / 1000 := by
    linarith only [P, hd, abs_nonneg (val (y * l))]
  have w1 : Fin64 (d64 wH1) ∧ val (d64 wH1) = 1025 := by
    have := of_decodes (w := wH1) (q := 1025) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have w2 : Fin64 (d64 wL1) ∧ val (d64 wL1) = -1077 := by
    have := of_decodes (w := wL1) (q := -1077) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  unfold Fs.farV Fs.farE at h ⊢
  split_ifs at h ⊢ with h1 h2
  · have := (lt_iff w1.1 ft).1 (of_decide_eq_true h1)
    rw [w1.2] at this
    exact high_close p (x_high' P this.le)
  · have := (lt_iff ft w2.1).1 (of_decide_eq_true h2)
    rw [w2.2] at this
    exact low_close hp (x_low' P this.le)
  · exact absurd h (by decide)

/-! ## The two polynomials -/

def p12 : Poly where
  Q r r2 := ExecFloat.Binary.fma r2 (ExecFloat.Binary.fma r2 (d64 0xbfcec722e9e810e8)
    (ExecFloat.Binary.fma r (d64 0x3fd27776a586fa04) (d64 0xbfd71547652796d9)))
    (ExecFloat.Binary.fma r (d64 0x3fdec709dc3837ba) (d64 0xbfe71547652b82fe))
  P r := ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 0x3fac6b0917b1ec95) (d64 0x3fcebfbe43f48104))
    (d64 0x3fe62e42fefa39a0)
  QIR r r2 := .fma64 r2 (.fma64 r2 (.f64 0xbfcec722e9e810e8)
    (.fma64 r (.f64 0x3fd27776a586fa04) (.f64 0xbfd71547652796d9)))
    (.fma64 r (.f64 0x3fdec709dc3837ba) (.f64 0xbfe71547652b82fe))
  PIR r := .fma64 r (.fma64 r (.f64 0x3fac6b0917b1ec95) (.f64 0x3fcebfbe43f48104)) (.f64 0x3fe62e42fefa39a0)
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

def p25 : Poly where
  Q r r2 := ExecFloat.Binary.fma r2 (d64 0xbfd715539d922800)
    (ExecFloat.Binary.fma r (d64 0x3fdec712772f03d0) (d64 0xbfe71547652a8261))
  P r := ExecFloat.Binary.fma r (d64 0x3fcebfbe5221433d) (d64 0x3fe62e43585e2fae)
  QIR r r2 := .fma64 r2 (.f64 0xbfd715539d922800)
    (.fma64 r (.f64 0x3fdec712772f03d0) (.f64 0xbfe71547652a8261))
  PIR r := .fma64 r (.f64 0x3fcebfbe5221433d) (.f64 0x3fe62e43585e2fae)
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

private def q12 : List SL.Op := sl% [r] {
  r2 := r * r;
  a := fma(r, 0x3fd27776a586fa04, 0xbfd71547652796d9);
  b := fma(r2, 0xbfcec722e9e810e8, a);
  c := fma(r, 0x3fdec709dc3837ba, 0xbfe71547652b82fe);
  q := fma(r2, b, c);
}
private def q25 : List SL.Op := sl% [r] {
  r2 := r * r;
  c := fma(r, 0x3fdec712772f03d0, 0xbfe71547652a8261);
  q := fma(r2, 0xbfd715539d922800, c);
}
private def e12 : List SL.Op := sl% [r] {
  a := fma(r, 0x3fac6b0917b1ec95, 0x3fcebfbe43f48104);
  b := fma(r, a, 0x3fe62e42fefa39a0);
  q := r * b;
}
private def e25 : List SL.Op := sl% [r] {
  b := fma(r, 0x3fcebfbe5221433d, 0x3fe62e43585e2fae);
  q := r * b;
}

private theorem cw (w : ℕ) (q : ℚ) (h : decodes w q = true) : val (SL.word w) = q := (of_decodes h).2

private theorem iq12 (xs : List Binary64) (r : ℝ) : (SL.irun q12 xs [r]).getD 0 0 = lQ12 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq q12 xs [r]
  rw [h]
  simp only [q12, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fd27776a586fa04 (1299475261931137 / 4503599627370496) (by decide +kernel),
    cw 0xbfd71547652796d9 (-6497320848299737 / 18014398509481984) (by decide +kernel),
    cw 0xbfcec722e9e810e8 (-1082900258554397 / 4503599627370496) (by decide +kernel),
    cw 0x3fdec709dc3837ba (4331547232312285 / 9007199254740992) (by decide +kernel),
    cw 0xbfe71547652b82fe (-3248660424278399 / 4503599627370496) (by decide +kernel)]
  unfold lQ12; push_cast; ring

private theorem iq25 (xs : List Binary64) (r : ℝ) : (SL.irun q25 xs [r]).getD 0 0 = lQ25 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq q25 xs [r]
  rw [h]
  simp only [q25, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fdec712772f03d0 (541445714014269 / 1125899906842624) (by decide +kernel),
    cw 0xbfe71547652a8261 (-6497320848491105 / 9007199254740992) (by decide +kernel),
    cw 0xbfd715539d922800 (-3172545573445 / 8796093022208) (by decide +kernel)]
  unfold lQ25; push_cast; ring

private theorem ie12 (xs : List Binary64) (r : ℝ) : (SL.irun e12 xs [r]).getD 0 0 = r * lP12 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq e12 xs [r]
  rw [h]
  simp only [e12, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fac6b0917b1ec95 (7998986144312469 / 144115188075855872) (by decide +kernel),
    cw 0x3fcebfbe43f48104 (2163768301527105 / 9007199254740992) (by decide +kernel),
    cw 0x3fe62e42fefa39a0 (195103586505165 / 281474976710656) (by decide +kernel)]
  unfold lP12; push_cast; ring

private theorem ie25 (xs : List Binary64) (r : ℝ) : (SL.irun e25 xs [r]).getD 0 0 = r * lP25 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq e25 xs [r]
  rw [h]
  simp only [e25, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fcebfbe5221433d (8655073443922749 / 36028797018963968) (by decide +kernel),
    cw 0x3fe62e43585e2fae (3121658133944279 / 4503599627370496) (by decide +kernel)]
  unfold lP25; push_cast; ring

private def aL : SL.AV := ⟨3 * 2 ^ 246, 0, 0, 0, 1074⟩
private def aE : SL.AV := ⟨2 ^ 256 / 511 + 1, 0, 0, 0, 1074⟩
private def cfg : SL.Cfg := ⟨2 ^ 256, 0⟩

private theorem kq12 : SL.chk cfg q12 [aL] 0 0 (74 * 2 ^ 256 / 100) 0 (2 ^ 204) = true := by decide +kernel
private theorem kq25 : SL.chk cfg q25 [aL] 0 0 (74 * 2 ^ 256 / 100) 0 (2 ^ 204) = true := by decide +kernel
private theorem ke12 : SL.chk cfg e12 [aE] 0 0 (13599 * 2 ^ 256 / 10000000) 0 (2 ^ 195) = true := by
  decide +kernel
private theorem ke25 : SL.chk cfg e25 [aE] 0 0 (13599 * 2 ^ 256 / 10000000) 0 (2 ^ 195) = true := by
  decide +kernel

private theorem ok1 : cfg.Ok 1 := ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold cfg; push_cast; norm_num,
  .inr (by unfold cfg; norm_num)⟩

private theorem use {os : List SL.Op} {a : SL.AV} {r : Binary64} {m e M : ℕ} {I : ℝ} (fr : Fin64 r)
    (ha : a = ⟨M, 0, 0, 0, 1074⟩) (hr : |val r| ≤ M / 2 ^ 256) (hi : (SL.irun os [r] [val r]).getD 0 0 = I)
    (hk : SL.chk cfg os [a] 0 0 m 0 e = true) : Fin64 ((SL.run os [r]).getD 0 (SL.word 0)) ∧
      |I| ≤ m / 2 ^ 256 ∧ |val ((SL.run os [r]).getD 0 (SL.word 0)) - I| ≤ e / 2 ^ 256 := by
  have G : SL.Goods 1 [a] [r] [val r] := by
    subst ha
    exact ⟨SL.good_exact fr (by rw [pow_zero, mul_one]; exact hr) (by simp) zero_le_one (by norm_num), trivial⟩
  obtain ⟨f, a1, -, a2⟩ := SL.chk_spec ok1 G hk
  rw [hi] at a1 a2
  exact ⟨f, by simpa using a1, by simpa using a2⟩

private theorem okQ {q I κ r L c : ℝ} (hr : |r| ≤ 3 / 1024) (hI : |I| ≤ 74 / 100) (hq : |q - I| ≤ 1 / 2 ^ 52)
    (hκ : |r * c + r ^ 2 * I - L| ≤ κ * |r|) :
    |q| ≤ 3 / 4 ∧ |r * c + r ^ 2 * q - L| ≤ (κ + 3 / 1024 / 2 ^ 52) * |r| := by
  refine ⟨by have := abs_le_of_sub hq; linarith only [this, hI], ?_⟩
  have h2 : |r ^ 2| ≤ 3 / 1024 * |r| := by
    rw [abs_pow, sq]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have a := pm h2 hq
  have b := abs_add_le (r * c + r ^ 2 * I - L) (r ^ 2 * (q - I))
  rw [show r * c + r ^ 2 * I - L + r ^ 2 * (q - I) = r * c + r ^ 2 * q - L by ring] at b
  linarith only [a, b, hκ]

theorem p12_ok : p12.OK (1 / 2 ^ 55 + 3 / 1024 / 2 ^ 52) (1 / 2 ^ 45 + 1 / 2 ^ 61) where
  q r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := lQ12 (val r)) fr rfl (hr.trans (by norm_num)) (iq12 _ _) kq12
    exact ⟨f, okQ hr (a.trans (by norm_num)) (b.trans (by norm_num)) (lQ12_spec hr)⟩
  p r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := val r * lP12 (val r)) fr rfl (hr.trans (by norm_num)) (ie12 _ _) ke12
    have h := lP12_spec (hr.trans (by norm_num))
    have a' : |val r * lP12 (val r)| ≤ 13599 / 10000000 := a.trans (by norm_num)
    have b' : |val (r * p12.P r) - val r * lP12 (val r)| ≤ 1 / 2 ^ 61 := b.trans (by norm_num)
    have c := abs_sub_le (val (r * p12.P r)) (val r * lP12 (val r)) ((2 : ℝ) ^ val r - 1)
    exact ⟨f, by have := abs_le_of_sub b'; linarith only [this, a'], by linarith only [b', c, h]⟩

theorem p25_ok : p25.OK (37 / 10 ^ 13 + 3 / 1024 / 2 ^ 52) (1 / 2 ^ 33 + 1 / 2 ^ 61) where
  q r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := lQ25 (val r)) fr rfl (hr.trans (by norm_num)) (iq25 _ _) kq25
    exact ⟨f, okQ hr (a.trans (by norm_num)) (b.trans (by norm_num)) (lQ25_spec hr)⟩
  p r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := val r * lP25 (val r)) fr rfl (hr.trans (by norm_num)) (ie25 _ _) ke25
    have h := lP25_spec (hr.trans (by norm_num))
    have a' : |val r * lP25 (val r)| ≤ 13599 / 10000000 := a.trans (by norm_num)
    have b' : |val (r * p25.P r) - val r * lP25 (val r)| ≤ 1 / 2 ^ 61 := b.trans (by norm_num)
    have c := abs_sub_le (val (r * p25.P r)) (val r * lP25 (val r)) ((2 : ℝ) ^ val r - 1)
    exact ⟨f, by have := abs_le_of_sub b'; linarith only [this, a'], by linarith only [b', c, h]⟩

end Mathri.Pow.F64.Lite
