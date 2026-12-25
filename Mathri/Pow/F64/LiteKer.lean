/-
The kernels in plain binary64 of the binary64 powers, for the tiers below `p0`: on a reduction
`(y, r, s)`, where `s + log2(1 + r)` stands for a real `L` (`InS`) and the exponent `X` is next to `y·L`,

    l = fma(r², Q(r), fma(r, C1, s))     t = y·l
    v = t + 3·2^43,  rr = t - (v - 3·2^43),  T ≈ 2^(n/256)  as in `Mathri.Pow.F64.Fs`
    2^X ≈ fma(T, rr·P(rr), T)

or, for `nf`, with a product and a sum for each `fma`. There is one pass, and one test, `|t| < A`, `A` a constant or,
by `|y| < 1536`, one of two (`Lim`): what `s` rounds is within `2^-53·(|L| + 0.53)`, better for a small `y`. Off the
range, `+∞` for `t > 1025` and `+0` for `t < -1077`.
`Poly` holds the polynomials (`Mathri.Pow.F64.LiteTier`). `lt_spec`: where the test
passes, the result is within `2^p` ulp, if the errors, in all `Budget`, allow it (`lt_far`: off the range).
-/
module

public import Mathri.Pow.F64.CR.FastEnds
public import Mathri.Pow.F64.Ma
import Mathri.Pow.F64.CR.FastKer
public import Mathri.Pow.F64.CR.DdSL
import Mathri.Pow.F64.CR.FastMul
import Mathri.Pow.F64.LitePoly
import Mathri.Pow.F64.Far
public import Mathri.Pow.F64.Down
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
open Mathri.Pow.F64.Fs (wC1h fsExp fsT fsTd dnB)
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

def ltL (nf : Bool) (S : Poly) (r s : Binary64) : Binary64 :=
  ma nf (r * r) (S.Q r (r * r)) (ma nf r (d64 wC1h) s)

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

/-- `a` for `|y| < 1536`, else `b`. -/
def Lim.two (a b : BitVec 64) : Lim where
  A y := if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat <
    (0x4098000000000000#64).toNat) then a else b
  IR y := .ite (.ult (.and (.bits64 y) (.word 0x7fffffffffffffff#64)) (.word 0x4098000000000000#64)) (.word a) (.word b)
  ev _ _ := rfl

/-- `2^t` for `t` down to `-1077`, scaled down at the end (`Mathri.Pow.F64.Down`). -/
def ltDn (nf : Bool) (E : List (BitVec 64)) (S : Poly) (t : Binary64) : Binary64 :=
  let v := t + d64 wSH44
  let rr := t - (v - d64 wSH44)
  dn (ma nf (fsTd E v) (rr * S.P rr) (fsTd E v))

/-- Off the range of the test: `ltDn`, where the bound is that for a small `y`. -/
def ltMid (nf : Bool) (E : List (BitVec 64)) (A : Lim) (S : Poly) (y t : Binary64) : Binary64 × BitVec 64 × Unit :=
  if decide (A.A y = 0x408fe00000000000#64) then
    if decide (t < d64 0) then (ltDn nf E S t, 0#64, ()) else (d64 0, 1#64, ())
  else (d64 0, 1#64, ())

def ltRun (nf : Bool) (E : List (BitVec 64)) (A : Lim) (S : Poly) (y r s : Binary64) : Binary64 × BitVec 64 × Unit :=
  let t := y * ltL nf S r s
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64).toNat < (A.A y).toNat then
    let v := t + d64 wSH44
    let rr := t - (v - d64 wSH44)
    (ma nf (fsT E v) (rr * S.P rr) (fsT E v), 0#64, ())
  else Fs.farE wH1 wL1 (d64 0x7ff0000000000000, 0#64, ()) (d64 0, 0#64, ()) (ltMid nf E A S y t) t

/-- `ltMid` on `[t, …]`. -/
def ltMidIR (nf : Bool) (E : List (BitVec 64)) (A : Lim) (S : Poly) {Γ : List Ty} (y : Exp (.f64 :: Γ) .f64) :
    Exp (.f64 :: Γ) (.tup [.f64, .u64]) :=
  .ite (.eq (A.IR y) (.word 0x408fe00000000000#64))
    (.ite (.lt64 (v# 0) (.f64 0))
      (.note (.rem "2^t = T*(1 + rr*P(rr)): T from the table, rr the rest of t") <|
      .let_ "v" (.add64 (v# 0) (.f64 wSH44))
      (.let_ "rr" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH44)))
      (.let_ "b" (.iadd (.bits64 (v# 1)) (.word 32768#64))
      (.let_ "T" (.ofBits64 (.iadd (.shl (v# 0) 44) (.table "" E (.trunc (.shl (.and (v# 0) (.word 255#64)) 1)))))
      (.tcons (.mul64 (maIR nf (v# 0) (.mul64 (v# 2) (S.PIR (v# 2))) (v# 0)) (.f64 wDn)) (.tcons (.word 0#64) .tnil))))))
      (.tcons (.f64 0) (.tcons (.word 1#64) .tnil)))
    (.tcons (.f64 0) (.tcons (.word 1#64) .tnil))

/-- On `[s, r, y, …]`. The test comes before the exponential: where it fails, the word of `T` may be that of an
infinity or a NaN, and the operations on it would raise flags. -/
def ltIR (nf : Bool) (E : List (BitVec 64)) (A : Lim) (S : Poly) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  -- r2: [s, r, y]; l: [r2, s, r, y]; t: [l, r2, s, r, y]; v: [t, l, …]; rr: [v, t, …]
  .note (.rem "t = y*(s + log2(1 + r)) = y*log2 x") <|
  .let_ "r2" (.mul64 (v# 1) (v# 1))
  (.let_ "l" (maIR nf (v# 0) (S.QIR (v# 2) (v# 0)) (maIR nf (v# 2) (.f64 wC1h) (v# 1)))
  (.let_ "t" (.mul64 (v# 4) (v# 0))
  (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (A.IR (v# 5)))
    (.note (.rem "2^t = T*(1 + rr*P(rr)): T from the table, rr the rest of t") <|
      .let_ "v" (.add64 (v# 0) (.f64 wSH44))
    (.let_ "rr" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH44)))
    -- b: [rr, v, t, …]; T: [b, rr, v, t, …]; then [T, b, rr, v, t, …]
    (.let_ "b" (.bits64 (v# 1))
    (.let_ "T" (.ofBits64 (.iadd (.shl (v# 0) 44) (.table "" E (.trunc (.shl (.and (v# 0) (.word 255#64)) 1)))))
    (.tcons (maIR nf (v# 0) (.mul64 (v# 2) (S.PIR (v# 2))) (v# 0)) (.tcons (.word 0#64) .tnil))))))
    (Fs.farIR wH1 wL1 (v# 0) (.tcons (.ofBits64 (.word 0x7ff0000000000000#64)) (.tcons (.word 0#64) .tnil))
      (.tcons (.f64 0) (.tcons (.word 0#64) .tnil)) (ltMidIR nf E A S (v# 5))))))

theorem ltIR_eval (nf : Bool) (E : List (BitVec 64)) (A : Lim) (S : Poly) {Γ : List Ty}
    (y r s : Binary64) (ρ : Env Γ) : (ltIR nf E A S).evalP Fs.P0 (.cons s (.cons r (.cons y ρ))) =
      ltRun nf E A S y r s := by
  simp only [ltIR, ltMidIR, Fs.farIR, Exp.evalP, Env.get, S.evQ, S.evP, A.ev, maIR_eval, decide_eq_true_eq]
  unfold ltRun Fs.farE ltMid
  simp only [decide_eq_true_eq]
  change (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y * ltL nf S r s)) &&& 0x7fffffffffffffff#64).toNat <
    (A.A y).toNat then _ else _) = _
  by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y * ltL nf S r s)) &&& 0x7fffffffffffffff#64).toNat <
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

/-- What the roundings of the products add to the logarithm. -/
noncomputable def xt (nf : Bool) (r : ℝ) : ℝ := if nf then 146 / 100 / 2 ^ 53 * |r| else 0

theorem xt_nn (nf : Bool) (r : ℝ) : 0 ≤ xt nf r := by unfold xt; split <;> positivity

/-- The logarithm. -/
theorem ltL_spec (nf : Bool) {S : Poly} {κ ε e c L : ℝ} (hS : S.OK κ ε) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 20)
    (he : e ≤ 1 / 2 ^ 20) {r s : Binary64} (H : InS e c L r s) :
    Fin64 (ltL nf S r s) ∧ |val (ltL nf S r s) - L| ≤
      (|val s + Real.logb 2 (1 + val r) - L| + xt nf (val r)) + (11 / 10 * κ + 204 / 100 / 2 ^ 53) * |L| := by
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
  obtain ⟨f1, e1⟩ := ma_err nf fr c1_val.1 fs hr (B := 2)
    (by rw [c1_val.2, abs_of_pos (by norm_num)]; norm_num) bs (by norm_num)
  rw [c1_val.2] at e1
  have x1 : xtr nf |val r * (3248660424278399 / 2251799813685248)| ≤ 1445 / 1000 / 2 ^ 53 * |val r| := by
    unfold xtr
    split_ifs
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 2251799813685248)]
      linarith only [r0]
    · positivity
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
  generalize ma nf r (d64 wC1h) s = p at *
  have bp := abs_le_of_sub e1
  obtain ⟨f3, e3⟩ := ma_err nf f2 fQ f1 b2 (B := 1) (by linarith only [bQ]) (C := 1200)
    (by linarith only [bp, b1, hL, x1, hr]) (by norm_num)
  have sq3 : val r ^ 2 ≤ 3 / 1024 * |val r| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hr r0
  have x3 : xtr nf |val (r * r) * val (S.Q r (r * r))| ≤ 3 / 1000 / 2 ^ 53 * |val r| + 1 / 2 ^ 240 := by
    unfold xtr
    split_ifs
    · have a := abs_add_le ((val (r * r) - val r ^ 2) * val (S.Q r (r * r))) (val r ^ 2 * val (S.Q r (r * r)))
      rw [show (val (r * r) - val r ^ 2) * val (S.Q r (r * r)) + val r ^ 2 * val (S.Q r (r * r)) =
        val (r * r) * val (S.Q r (r * r)) by ring] at a
      linarith only [a, m, p2, sq3, r0]
    · positivity
  refine ⟨f3, ?_⟩
  generalize val (ma nf (r * r) (S.Q r (r * r)) p) = ℓ at *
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
  cases nf
  · have y1 : xtr false |val r * (3248660424278399 / 2251799813685248)| = 0 := ite_eq_right (by decide)
    have y3 : xtr false |val (r * r) * q| = 0 := ite_eq_right (by decide)
    have z : xt false (val r) = 0 := ite_eq_right (by decide)
    rw [y1] at e1 bp; rw [y3] at e3; rw [z]
    linarith only [t1, t2, t3, t4, a1, a2, m, p2, e3, e1, b1, bp, eK, sq1, hL0, l0]
  · have z : xt true (val r) = 146 / 100 / 2 ^ 53 * |val r| := ite_eq_left rfl
    rw [z]
    linarith only [t1, t2, t3, t4, a1, a2, m, p2, e3, e1, b1, bp, eK, sq1, hL0, l0, x1, x3, r0, hrL]

/-- What is left for the exponential: the error `d` of the exponent and the rest fit in `2^p` ulp. -/
def Budget (p : ℤ) (ε d : ℝ) : Prop := 0 ≤ d ∧ d ≤ 1 / 2 ^ 20 ∧ ε ≤ 1 / 2 ^ 20 ∧
  695 / 1000 * d + 1004 / 1000 * ε + 9 / 2 / 2 ^ 53 ≤ 2 ^ p * (1 / 2 ^ 53) * (998 / 1000)

/-- The last step, over the reals. -/
private theorem combine (nf : Bool) {T q z : Binary64} {ε d W Tt E D δ X : ℝ} {p : ℤ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2 ^ 20)
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 2 ^ 20)
    (hB : 695 / 1000 * d + 1004 / 1000 * ε + 9 / 2 / 2 ^ 53 ≤ 2 ^ p * (1 / 2 ^ 53) * (998 / 1000))
    (w0 : 0 < W) (hw : (2 : ℝ) ^ (-1022 : ℤ) ≤ W) (t0 : 0 < val T)
    (t1 : val T ≤ 2 ^ (1022 : ℤ)) (tt : |Tt| ≤ 1 / 2 ^ 53)
    (t3 : |val T * (1 + Tt) - W| ≤ val T / 2 ^ 89) (bq : |val q| ≤ 14 / 10000)
    (eq : |val q - (E - 1)| ≤ ε) (bδ : |δ| ≤ d + 1 / 2 ^ 61) (eδ : |D - 1| ≤ 6933 / 10000 * |δ|)
    (eX : X = W * (E * D)) (fT : Fin64 T) (fq : Fin64 q)
    (hz : z = ma nf T q T) : Fin64 z ∧ |val z| ≤ 2 * val T ∧ |val z - X| ≤ 2 ^ p * (1 / 2 ^ 53 * X) := by
  -- `T` against `W`
  have a1 : |val T - W| ≤ val T * (1 / 2 ^ 53 + 1 / 2 ^ 89) := by
    have a := abs_sub (val T * (1 + Tt) - W) (val T * Tt)
    rw [show val T * (1 + Tt) - W - val T * Tt = val T - W by ring] at a
    have b := pm (abs_of_pos t0).le tt
    linarith only [a, b, t3]
  have T2 : val T ≤ (1 + 1 / 2 ^ 52) * W := by
    have := (abs_le.1 a1).2
    linarith only [this, w0]
  have T1 : W ≤ 2 * val T := by
    have := (abs_le.1 a1).1
    linarith only [this, t0]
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
  have hη : η ≤ W / 2 ^ 53 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hw (by norm_num))
    unfold η; norm_num
  have e1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
    rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  obtain ⟨fz, ez⟩ : Fin64 z ∧ |val z - (val T * val q + val T)| ≤
      1 / 2 ^ 53 * (101 / 100 * |val T * val q + val T|) + 2 * η := by
    have k0 := abs_nonneg (val T * val q + val T)
    have η0 : 0 ≤ η := by unfold η; positivity
    rw [hz]
    cases nf
    · have fz : Fin64 (ExecFloat.Binary.fma T q T) := fma_fin fT fq fT (c1.trans (by
        rw [e1023]; linarith only [t1, t0]))
      have ez := roundAt_err (val T * val q + val T)
      rw [← fma_val fz, u_val] at ez
      exact ⟨fz, ez.trans (by linarith only [k0, η0])⟩
    · have q3 := pm (abs_of_pos t0).le bq
      have fM := mul_fin fT fq (q3.trans (by rw [e1023]; linarith only [t1, t0]))
      have eM := roundAt_err (val T * val q)
      rw [← mul_val fM, u_val] at eM
      have a := abs_add_le (val (T * q) - val T * val q) (val T * val q + val T)
      rw [show val (T * q) - val T * val q + (val T * val q + val T) = val (T * q) + val T by ring] at a
      have t2 : η ≤ val T / 2 ^ 52 := hη.trans (by linarith only [T1, w0])
      have fz : Fin64 (T * q + T) := add_fin fM fT (a.trans (by
        rw [e1023]; linarith only [t1, t0, c1, eM, q3, t2]))
      have ez := roundAt_err (val (T * q) + val T)
      rw [← add_val fz, u_val] at ez
      have b := abs_add_le (val (T * q + T) - (val (T * q) + val T)) (val (T * q) - val T * val q)
      rw [show val (T * q + T) - (val (T * q) + val T) + (val (T * q) - val T * val q) =
        val (T * q + T) - (val T * val q + val T) by ring] at b
      have g := abs_sub (val T * val q + val T) (val T * val q)
      rw [add_sub_cancel_left, abs_of_pos t0] at g
      exact ⟨fz, by change |val (T * q + T) - _| ≤ _; linarith only [a, b, ez, eM, q3, g, t0, η0, t2]⟩
  refine ⟨fz, ?_⟩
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
  have X0 : 0 ≤ X := by rw [eX]; exact mul_nonneg w0.le (by linarith only [b3])
  rw [abs_of_nonneg X0] at hX
  have u2 := mul_le_mul_of_nonneg_left hX (mul_nonneg pp.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53))
  refine ⟨?_, by linarith only [key, u2]⟩
  have := abs_le_of_sub ez
  linarith only [this, c1, hη, T1, t0]

/-- The exponential of a `t` within `d` of `X`, times `2^k`, for the entry `T` of `n/256 + k`. -/
private theorem ltE_core (nf : Bool) {S : Poly} {κ ε d X Tt : ℝ} {p n : ℤ} {k : ℝ} (hS : S.OK κ ε) (hB : Budget p ε d)
    {t v T : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1100) (hd : |X - val t| ≤ d) (fV : Fin64 v)
    (c2 : val v = 26388279066624 + n / 256) (c3 : |val t - n / 256| ≤ 1 / 512) (hk : -1022 ≤ (n : ℝ) / 256 + k)
    (fT : Fin64 T) (t0 : 0 < val T) (t1 : val T ≤ 2 ^ (1022 : ℤ)) (tt : |Tt| ≤ 1 / 2 ^ 53)
    (t3 : |val T * (1 + Tt) - (2 : ℝ) ^ ((n : ℝ) / 256 + k)| ≤ val T / 2 ^ 89) :
    let rr := t - (v - d64 wSH44)
    let z := ma nf T (rr * S.P rr) T
    Fin64 z ∧ |val z| ≤ 2 * val T ∧ |val z - (2 : ℝ) ^ (X + k)| ≤ 2 ^ p * (1 / 2 ^ 53 * (2 : ℝ) ^ (X + k)) := by
  intro rr z
  obtain ⟨d0, d1, ε1, hB⟩ := hB
  obtain ⟨fS, vS⟩ := Fs.wSH_spec
  -- `rr`
  have hn1 : |(n : ℝ) / 256| ≤ 1101 := by
    have a := abs_sub (val t) (val t - n / 256)
    rw [sub_sub_cancel] at a
    linarith only [a, ht, c3]
  have c1 : |n| ≤ 281856 := by
    have : |(n : ℝ)| ≤ 281856 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)] at hn1; linarith only [hn1]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have e1 : val v - val (d64 wSH44) = n / 256 := by rw [c2, vS]; ring
  have f1 := sub_fin fV fS (by rw [e1]; exact hn1.trans (by norm_num))
  have v1 : val (v - d64 wSH44) = n / 256 := by
    rw [sub_exact f1 ?_, e1]
    rw [e1]
    have := onGrid_of_int n (-8) (c1.trans_lt (by norm_num)) (by norm_num)
    rwa [show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num, mul_one_div] at this
  obtain ⟨fr, er, -⟩ := rn_sub (B := 1101) ft f1 ht (by rw [v1]; exact hn1) (by norm_num)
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
  have eX : (2 : ℝ) ^ (X + k) = (2 : ℝ) ^ ((n : ℝ) / 256 + k) * ((2 : ℝ) ^ val rr * (2 : ℝ) ^ δ) := by
    rw [← Mathri.Real.two_rpow_add, ← Mathri.Real.two_rpow_add]; congr 1; rw [hδ]; ring
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans eq
  have w0 := Mathri.Real.two_rpow_pos ((n : ℝ) / 256 + k)
  have hw : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ ((n : ℝ) / 256 + k) := by
    rw [← Mathri.Real.two_rpow_int]
    exact Mathri.Real.two_rpow_le (by push_cast; exact hk)
  exact combine nf d0 d1 ε0 ε1 hB w0 hw t0 t1 tt t3 bq eq bδ eδ eX fT fq (by rw [hqd])

private theorem addV {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1100) : Fin64 (t + d64 wSH44) ∧
    val (t + d64 wSH44) = Model.roundAt fmt (val t + 26388279066624) := by
  obtain ⟨fS, vS⟩ := Fs.wSH_spec
  have fV : Fin64 (t + d64 wSH44) := add_fin ft fS (by
    have := abs_add_le (val t) (val (d64 wSH44))
    rw [vS] at this ⊢
    refine this.trans ((add_le_add ht (le_refl _)).trans ?_)
    norm_num)
  have vV := add_val fV
  rw [vS] at vV
  exact ⟨fV, vV⟩

/-- **The exponential**, of a `t` within `d` of `X`. -/
theorem ltE_spec (nf : Bool) {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {S : Poly}
    {κ ε d X : ℝ} {p : ℤ} (hS : S.OK κ ε) (hB : Budget p ε d) {t : Binary64} (ft : Fin64 t)
    (ht : |val t| ≤ 1020) (hd : |X - val t| ≤ d) :
    let v := t + d64 wSH44
    let rr := t - (v - d64 wSH44)
    let z := ma nf (fsT (fsExp E) v) (rr * S.P rr) (fsT (fsExp E) v)
    Fin64 z ∧ |val z - (2 : ℝ) ^ X| ≤ 2 ^ p * ulp ((2 : ℝ) ^ X) := by
  intro v rr z
  obtain ⟨fV, vV⟩ := addV ft (ht.trans (by norm_num))
  obtain ⟨n, c1, c2, c3, c4⟩ := Fs.fs_index fV vV (ht.trans (by norm_num))
  obtain ⟨fT, -, t0, t1, tt, t3⟩ := Fs.fsT_spec hE hE' c1 c4
  obtain ⟨a, -, b⟩ := ltE_core nf (k := 0) hS hB ft (ht.trans (by norm_num)) hd fV c2 c3
    (by linarith only [(abs_le.1 c3).2, (abs_le.1 ht).1]) fT t0 t1 tt (by rw [add_zero]; exact t3)
  rw [add_zero] at b
  refine ⟨a, b.trans (mul_le_mul_of_nonneg_left ?_ (two_zpow_pos p).le)⟩
  have := ulp_ge ((2 : ℝ) ^ X)
  rwa [abs_of_pos (Mathri.Real.two_rpow_pos X), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this

/-- The error below the normal numbers, over the reals. -/
private theorem dn_real {P V z N u : ℝ} (p1 : 2 ≤ P) (p2 : P ≤ 2 ^ 30) (V0 : 0 < V) (N0 : 0 < N) (hz : |z| ≤ N)
    (h : |z - V| ≤ P * (1 / 2 ^ 53 * V)) (hu : u = 1 / 2 ^ 52 * N) : |z - V| ≤ (P - 1 / 2) * u := by
  have a := (abs_le.1 h).1
  have m := mul_le_mul_of_nonneg_right p2 (by positivity : 0 ≤ 1 / 2 ^ 53 * V)
  have b : V ≤ N * (1 + 1 / 2 ^ 22) := by linarith only [a, m, (abs_le.1 hz).2, V0, N0]
  refine h.trans ?_
  rw [hu]
  have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ P * (1 / 2 ^ 53))
  have d := mul_le_mul_of_nonneg_right p1 N0.le
  linarith only [c, d, N0]

/-- **The exponential, scaled**, of a `t < -128`. -/
theorem ltDn_spec (nf : Bool) {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {S : Poly}
    {κ ε d X : ℝ} {p : ℤ} (hp : 1 ≤ p) (hp' : p ≤ 30) (hS : S.OK κ ε) (hB : Budget p ε d) {t : Binary64} (ft : Fin64 t)
    (t1 : -1077 ≤ val t) (t2 : val t ≤ 0) (hd : |X - val t| ≤ d) :
    Fin64 (ltDn nf (fsExp E) S t) ∧ |val (ltDn nf (fsExp E) S t) - (2 : ℝ) ^ X| ≤ 2 ^ p * ulp ((2 : ℝ) ^ X) := by
  have ht : |val t| ≤ 1077 := by rw [abs_of_nonpos t2]; linarith only [t1]
  obtain ⟨fV, vV⟩ := addV ft (ht.trans (by norm_num))
  obtain ⟨n, c2, c3, c4⟩ := Fs.fs_index' fV vV (ht.trans (by norm_num))
  obtain ⟨x1, x2⟩ := abs_le.1 c3
  have n1 : (-276000 : ℝ) ≤ n := by linarith only [x2, t1]
  have n2 : (n : ℝ) ≤ 1 := by linarith only [x1, t2]
  have n1 : (-276000 : ℤ) ≤ n := by exact_mod_cast n1
  have n2 : n ≤ 1 := by exact_mod_cast n2
  have hb : (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (dnB (t + d64 wSH44)).toNat : Binary64) : ℤ) %
      4503599627370496 = 2251799813685248 + (n + 32768) := by
    rw [toNatBits_ofNatBits64 _ (BitVec.isLt _)]
    have := toNatBits_lt64 (t + d64 wSH44)
    unfold dnB
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (32768#64).toNat = 32768 from rfl]
    clear vV c2 c3 x1 x2 hd
    omega
  obtain ⟨fT, -, t0, tu, tt, t3⟩ := Fs.fsT_spec hE hE' (by rw [abs_le]; constructor <;> omega) hb
  rw [← (Fs.fsTd_eq _ _).1] at fT t0 tu t3
  have e : ((n + 32768 : ℤ) : ℝ) / 256 = n / 256 + 128 := by push_cast; ring
  rw [e] at t3
  obtain ⟨fz, bz, ez⟩ := ltE_core nf (k := 128) hS hB ft (ht.trans (by norm_num)) hd fV c2 c3
    (by linarith only [x2, t1]) fT t0 tu tt t3
  have eV : (2 : ℝ) ^ (X + 128) = (2 : ℝ) ^ X * 2 ^ (128 : ℤ) := by
    rw [Mathri.Real.two_rpow_add, show (128 : ℝ) = ((128 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int]
  rw [eV] at ez
  have V0 := Mathri.Real.two_rpow_pos X
  have V1 := mul_pos V0 (two_zpow_pos 128)
  refine down fz V0 ?_ ?_ fun g => ?_
  · refine bz.trans ((mul_le_mul_of_nonneg_left tu (by norm_num)).trans (le_of_eq ?_))
    rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  · refine ez.trans (mul_le_mul_of_nonneg_left ?_ (two_zpow_pos p).le)
    have := ulp_ge ((2 : ℝ) ^ X * 2 ^ (128 : ℤ))
    rwa [abs_of_pos V1, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  · have p1 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp
    have p2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp'
    rw [zpow_one] at p1
    exact dn_real p1 (p2.trans (by norm_num)) V1 (two_zpow_pos (-894)) g.le ez (by
      rw [show (-946 : ℤ) = -52 + -894 by norm_num, zpow_add₀ (by norm_num)]; norm_num)

/-- `t = y·l` against `X`: `e'` and `d'` bound the error of `y·(s + log2(1 + r))`, `d` and `w`
that of `y`. -/
private theorem prod {κ e e' d' d w L X Y l s t : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1 / 2 ^ 34) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 34) (he : e ≤ 1 / 2 ^ 34)
    (he' : 0 ≤ e') (hs : s ≤ e * |L|) (hy : |Y| * s ≤ e' * |Y * L| + d')
    (el : |l - L| ≤ s + (11 / 10 * κ + 204 / 100 / 2 ^ 53) * |L|)
    (et : |t - Y * l| ≤ 1 / 9007199254740992 * |Y * l| + 1 / 2 ^ 200) (hX : |X - Y * L| ≤ d + w * |Y * L|) :
    |X - t| ≤ d + d' + (e' + 11 / 10 * κ + 305 / 100 / 2 ^ 53 + w) * (|t| * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 190) + 1 / 2 ^ 190 ∧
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
  have m4 := mul_le_mul_of_nonneg_right w1 yL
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
  have b2 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ e' + 11 / 10 * κ + 305 / 100 / 2 ^ 53 + w)
  constructor
  · have m0 := m
    rw [hg] at m0
    linarith only [t1, t2, hX, m0, m, m1, m2, m3, hy, et, a3, b2, yL]
  · linarith only [t1, t2, hX, m, m1, m2, m3, m4, et, a3, b1, yL, abs_nonneg t]

/-- **The kernel**: where the test passes, within `2^p` ulp. -/
theorem lt_spec (nf : Bool) {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {S : Poly}
    {κ ε e1 e c e' d' d w L X Ar : ℝ} {p : ℤ} {A : Lim} (hS : S.OK κ ε) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 34)
    (he1 : e1 ≤ 1 / 2 ^ 20) (he : e ≤ 1 / 2 ^ 34) {y r s : Binary64} (hA0 : 2 ^ 52 ≤ (A.A y).toNat) (hA : (A.A y).toNat < 0x7ff0000000000000)
    (hAr : wordAbs (A.A y).toNat = Ar) (hA1 : Ar ≤ 1020) (H : InS e1 c L r s)
    (hs : |val s + Real.logb 2 (1 + val r) - L| + xt nf (val r) ≤ e * |L|)
    (w0 : 0 ≤ w) (w1 : w ≤ 1 / 2 ^ 34) (hX : |X - val y * L| ≤ d + w * |val y * L|) (he0 : 0 ≤ e')
    (hy : |val y| * (|val s + Real.logb 2 (1 + val r) - L| + xt nf (val r)) ≤ e' * |val y * L| + d')
    (hB : Budget p ε (d + d' + (e' + 11 / 10 * κ + 305 / 100 / 2 ^ 53 + w) * (Ar * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 190) +
      1 / 2 ^ 190))
    (hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y * ltL nf S r s)) &&& 0x7fffffffffffffff#64).toNat <
      (A.A y).toNat) : Fin64 (ltRun nf (fsExp E) A S y r s).1 ∧
      |val (ltRun nf (fsExp E) A S y r s).1 - (2 : ℝ) ^ X| ≤ 2 ^ p * ulp ((2 : ℝ) ^ X) := by
  unfold ltRun
  simp only
  rw [ite_eq_left hc]
  obtain ⟨ft, ht⟩ := Fs.fs_lt hA0 hA hc
  rw [hAr] at ht
  obtain ⟨fl, el⟩ := ltL_spec nf hS hκ0 (hκ.trans (by norm_num)) he1 H
  have et := weaken_η (roundAt_err (val y * val (ltL nf S r s)))
  rw [← mul_val ft] at et
  refine ltE_spec nf hE hE' hS hB ft (ht.le.trans hA1) ((prod w0 w1 hκ0 hκ he he0 hs hy el et hX).1.trans ?_)
  have := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right ht.le
    (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 30)) (1 / 2 ^ 190))
    (by positivity : 0 ≤ e' + 11 / 10 * κ + 305 / 100 / 2 ^ 53 + w)
  linarith only [this]

/-- **Off the range.** -/
theorem lt_far (nf : Bool) {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {S : Poly} {κ ε e1 e c e' d' d w w' L X : ℝ} {p : ℤ} (hp : 1 ≤ p) (hp' : p ≤ 30) {A : Lim} (hS : S.OK κ ε)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 34) (he1 : e1 ≤ 1 / 2 ^ 20) (he : e ≤ 1 / 2 ^ 34) (hd : d ≤ 1 / 2 ^ 20) {y r s : Binary64}
    (H : InS e1 c L r s) (hs : |val s + Real.logb 2 (1 + val r) - L| + xt nf (val r) ≤ e * |L|) (fy : Fin64 y) (by' : |val y| ≤ 2 ^ 64) (w0 : 0 ≤ w)
    (w1 : w ≤ 1 / 2 ^ 34) (hX : |X - val y * L| ≤ d + w * |val y * L|) (v0 : 0 ≤ w') (v1 : w' ≤ 1 / 2 ^ 34)
    (hXs : A.A y = 0x408fe00000000000#64 → |X - val y * L| ≤ d + w' * |val y * L|)
    (he0 : 0 ≤ e') (hy' : A.A y = 0x408fe00000000000#64 →
      |val y| * (|val s + Real.logb 2 (1 + val r) - L| + xt nf (val r)) ≤ e' * |val y * L| + d')
    (hB : A.A y = 0x408fe00000000000#64 → Budget p ε (d + d' + (e' + 11 / 10 * κ + 305 / 100 / 2 ^ 53 + w') * (1077 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 190) +
      1 / 2 ^ 190))
    (hc : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y * ltL nf S r s)) &&& 0x7fffffffffffffff#64).toNat <
      (A.A y).toNat) (h : (ltRun nf (fsExp E) A S y r s).2.1 = 0#64) :
    Close64 (ltRun nf (fsExp E) A S y r s).1 ((2 : ℝ) ^ X) p := by
  unfold ltRun at h ⊢
  simp only at h ⊢
  rw [ite_eq_right hc] at h ⊢
  obtain ⟨fl, el⟩ := ltL_spec nf hS hκ0 (hκ.trans (by norm_num)) he1 H
  have bl : |val (ltL nf S r s)| ≤ 1200 := by
    have a := abs_le_of_sub el
    have b := hs.trans (mul_le_mul_of_nonneg_right he (abs_nonneg L))
    have c := mul_le_mul_of_nonneg_right (by linarith only [hκ] : 11 / 10 * κ + 204 / 100 / 2 ^ 53 ≤ (1 / 2 ^ 30 : ℝ))
      (abs_nonneg L)
    linarith only [a, b, c, H.hL]
  generalize ltL nf S r s = l at *
  have ft : Fin64 (y * l) := mul_fin fy fl ((pm by' bl).trans (by norm_num))
  have et := weaken_η (roundAt_err (val y * val l))
  rw [← mul_val ft] at et
  have hy : |val y| * (|val s + Real.logb 2 (1 + val r) - L| + xt nf (val r)) ≤ 1 / 2 ^ 34 * |val y * L| + 0 := by
    have := mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right he (abs_nonneg L))) (abs_nonneg (val y))
    rw [abs_mul]; linarith only [this]
  have P := (prod w0 w1 hκ0 hκ he (by positivity) hs hy el et hX).2
  have P : |X - val (y * l)| ≤ 1 / 2000 * |val (y * l)| + 1 / 1000 := by
    linarith only [P, hd, abs_nonneg (val (y * l))]
  have wh : Fin64 (d64 wH1) ∧ val (d64 wH1) = 1025 := by
    have := of_decodes (w := wH1) (q := 1025) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have wl : Fin64 (d64 wL1) ∧ val (d64 wL1) = -1077 := by
    have := of_decodes (w := wL1) (q := -1077) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  unfold Fs.farE ltMid at h ⊢
  split_ifs at h ⊢ with h1 h2 h3 h4
  · have := (lt_iff wh.1 ft).1 (of_decide_eq_true h1)
    rw [wh.2] at this
    exact high_close p (x_high' P this.le)
  · have := (lt_iff ft wl.1).1 (of_decide_eq_true h2)
    rw [wl.2] at this
    exact low_close (by omega) (x_low' P this.le)
  · have Q := (prod v0 v1 hκ0 hκ he he0 hs (hy' (of_decide_eq_true h3)) el et (hXs (of_decide_eq_true h3))).1
    have z0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
      have := of_decodes (w := 0) (q := 0) (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; norm_num⟩
    have t2 := (lt_iff ft z0.1).1 (of_decide_eq_true h4)
    rw [z0.2] at t2
    have t1 : -1077 ≤ val (y * l) := by
      by_contra hc
      exact h2 (decide_eq_true ((lt_iff ft wl.1).2 (by rw [wl.2]; exact not_le.1 hc)))
    refine .inl (ltDn_spec nf hE hE' hp hp' hS (hB (of_decide_eq_true h3)) ft t1 t2.le (Q.trans ?_))
    have := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right
      (show |val (y * l)| ≤ 1077 by rw [abs_of_nonpos t2.le]; linarith only [t1])
      (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 30)) (1 / 2 ^ 190))
      (by positivity : 0 ≤ e' + 11 / 10 * κ + 305 / 100 / 2 ^ 53 + w')
    linarith only [this]
  · exact absurd h (by decide)
  · exact absurd h (by decide)

end Mathri.Pow.F64.Lite
