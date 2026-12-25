/-
The bracket of the fast path of `pow_cr`: `Mathri.Pow.F64.Fs.fsq` is within
`7.8·2^-53·|tl| + 1.49·2^-62` of `(1 + Tt)·2^ts - 1`, for `ts` near `d + tl` and `rr` the rounding of `d`
(`fsq_spec`); without FMA within `9.9·2^-53·|tl| + 2.25·2^-62` (`kE`).
-/
module

public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Pow.F64.CR.FastMul
import Mathri.Pow.F64.CR.FastExpo
import Mathri.Pow.F64.CR.FastPoly
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The absolute error below `2^-9`. -/
theorem rn_small {z : ℝ} (h : |z| ≤ 1 / 2 ^ 9) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 63 := by
  set n := round (z * 2 ^ 62) with hn
  have e := abs_sub_round (z * 2 ^ 62)
  rw [← hn] at e
  have p : (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 := by norm_num
  have a : |(n : ℝ)| ≤ 2 ^ 53 + 1 / 2 := by
    have := abs_sub (z * 2 ^ 62) (z * 2 ^ 62 - n)
    rw [sub_sub_cancel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)] at this
    have h' : |z| * 2 ^ 62 ≤ 2 ^ 53 :=
      (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq (by norm_num))
    exact this.trans (add_le_add h' e)
  have b : |n| ≤ 2 ^ 53 := by
    have : |(n : ℝ)| < 2 ^ 53 + 1 := by linarith only [a]
    rw [← Int.cast_abs] at this
    have : |n| < 2 ^ 53 + 1 := by exact_mod_cast this
    omega
  have g := onGrid_of_int_le n (-62) b (by norm_num)
  refine (round_nearest g z).trans ?_
  rw [p, show (n : ℝ) * (1 / 2 ^ 62) - z = -((z * 2 ^ 62 - n) * (1 / 2 ^ 62)) by ring, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 62)]
  linarith only [e]

/-! ## The last operations with FMA or without -/

/-- What `fsq` is off by, for `t = |tl|`. -/
noncomputable def kE (nf : Bool) (t : ℝ) : ℝ :=
  if nf then 99 / 10 / 2 ^ 53 * t + 225 / 100 / 2 ^ 62 else 78 / 10 / 2 ^ 53 * t + 149 / 100 / 2 ^ 62

theorem xtr_le (nf : Bool) {t B : ℝ} (h : |t| ≤ B) : xtr nf |t| ≤ 1001 / 1000 / 9007199254740992 * B := by
  have := (abs_nonneg _).trans h
  unfold xtr; split_ifs
  · exact mul_le_mul_of_nonneg_left h (by positivity)
  · positivity

private theorem ma_step (nf : Bool) {a b c : Binary64} {A B C : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (h : A * B + C ≤ 2 ^ 60) :
    Fin64 (ma nf a b c) ∧ |val (ma nf a b c) - (val a * val b + val c)| ≤
      1 / 9007199254740992 * |val a * val b + val c| + xtr nf |val a * val b| + 1 / 2 ^ 200 ∧
        |val (ma nf a b c)| ≤ 2 * (A * B + C) + 1 := by
  obtain ⟨f, e⟩ := ma_err nf fa fb fc hA hB hC h
  have m := pm hA hB
  have a1 := abs_add_le (val a * val b) (val c)
  have x := xtr_le nf m
  have n0 := (abs_nonneg _).trans m
  have c0 := (abs_nonneg _).trans hC
  exact ⟨f, by linarith only [e], by have := abs_le_of_sub e; linarith only [this, a1, x, m, hC, n0, c0]⟩

private theorem ma_small (nf : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hp : |val a * val b| ≤ 1) (h : |val a * val b + val c| ≤ 14 / 10000) :
    |val (ma nf a b c) - (val a * val b + val c)| ≤ 1 / 2 ^ 63 + (xtr nf |val a * val b| + 1 / 2 ^ 200) := by
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  cases nf
  · have f := fma_fin fa fb fc (h.trans (by linarith only [big]))
    change |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    rw [fma_val f, xtr, ite_eq_right (by decide)]
    have := rn_small (h.trans (by norm_num)); linarith only [this]
  · have f1 := mul_fin fa fb (hp.trans (by linarith only [big]))
    have e1 := weaken_η (roundAt_err (val a * val b))
    rw [← mul_val f1] at e1
    have t := abs_add_le (val (a * b) - val a * val b) (val a * val b + val c)
    rw [show val (a * b) - val a * val b + (val a * val b + val c) = val (a * b) + val c by ring] at t
    have hs : |val (a * b) + val c| ≤ 1 / 2 ^ 9 := by linarith only [t, e1, h, hp]
    have f2 := add_fin f1 fc (hs.trans (by linarith only [big]))
    have e2 := rn_small hs
    rw [← add_val f2] at e2
    have t := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
    rw [show val (a * b + c) - (val (a * b) + val c) + (val (a * b) - val a * val b) =
      val (a * b + c) - (val a * val b + val c) by ring] at t
    change |val (a * b + c) - _| ≤ _
    rw [xtr, ite_eq_left rfl]
    linarith only [t, e1, e2, abs_nonneg (val a * val b)]

theorem cM_le (nf : Bool) {t : ℝ} (t0 : 0 ≤ t) :
    cM nf / 2 ^ 53 * t + 1 / 2 ^ 68 ≤ 811 / 100 / 2 ^ 53 * t + 1 / 2 ^ 68 := by
  unfold cM; split_ifs <;> linarith only [t0]

/-- The sum of the errors. -/
private theorem kE_le (nf : Bool) {rr d tl L P : ℝ} (t0 : 0 ≤ |tl|) (lb : |L| ≤ 69321 / 100000)
    (hd : |rr - d| ≤ 1 / 9007199254740992 * |d| + 1 / 2 ^ 200) (hρ : |d + tl| ≤ 1 / 501)
    (hP : |P| ≤ 1 / 200000 * (1 / 4)) :
    349 / 100 / 2 ^ 53 * |tl| + 6944 / 10000 * (cM nf / 2 ^ 53 * |tl| + 1 / 2 ^ 68) + 1473 / 1000 / 2 ^ 62 +
      xtr nf |P| + (xtr nf |rr * L| + 1 / 2 ^ 200) + 1 / 2 ^ 70 ≤ kE nf |tl| := by
  have d1 := abs_sub (d + tl) tl
  rw [add_sub_cancel_right] at d1
  have r1 := abs_le_of_sub hd
  have m := pm r1 lb
  have x1 := xtr_le nf m
  have x2 := xtr_le nf hP
  unfold kE cM
  cases nf
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), xtr, xtr, ite_eq_right (by decide), ite_eq_right (by decide)]
    linarith only [t0]
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    linarith only [t0, x1, x2, d1, hρ]

/-! ## The bracket -/

/-- The exact sum against `(1 + Tt)·2^ts - 1`; `G` is the quadratic part. -/
private theorem errI {d tl rr Tt ts LN D G : ℝ} (hd : |rr - d| ≤ 1 / 9007199254740992 * |d| + 1 / 2 ^ 200)
    (hρ : |d + tl| ≤ 1 / 501) (hT : |Tt| ≤ 1 / 2 ^ 53)
    (hD : D ≤ 811 / 100 / 2 ^ 53 * |tl| + 1 / 2 ^ 68) (hLN : |LN - Real.log 2| ≤ 84 / 100 / 2 ^ 55)
    (hLN' : |LN| ≤ 69321 / 100000) (d1 : |d| ≤ 1 / 501 + |tl|)
    (hG : |G - ((2 : ℝ) ^ (d + tl) - 1 - (d + tl) * Real.log 2)| ≤ 32 / 1000 / 2 ^ 62)
    (P1 : |G| ≤ 1 / 1000000) (hS : |(2 : ℝ) ^ ts - (2 : ℝ) ^ (d + tl)| ≤ 6944 / 10000 * D) :
    |rr * LN + G + Tt * (rr * LN + 1) + tl * LN - ((1 + Tt) * (2 : ℝ) ^ ts - 1)| ≤
      1400 / 1000 / 2 ^ 53 * |tl| + 6944 / 10000 * D + 960 / 1000 / 2 ^ 62 := by
  have t0 := abs_nonneg tl
  have c1 := pm (le_refl |tl|) hLN'
  have b1 : |(rr - d) * LN| ≤ (1 / 9007199254740992 * |d| + 1 / 2 ^ 200) * (69321 / 100000) := pm hd hLN'
  have b2 := pm hρ hLN
  have b5 : |rr * LN + 1 - (2 : ℝ) ^ ts| ≤ 6934 / 10000 * |tl| + 2 / 1000000 := by
    have a1 := abs_sub (((rr - d) * LN + (d + tl) * (LN - Real.log 2)) - tl * LN + (G -
      ((2 : ℝ) ^ (d + tl) - 1 - (d + tl) * Real.log 2)) - G) ((2 : ℝ) ^ ts - (2 : ℝ) ^ (d + tl))
    rw [show ((rr - d) * LN + (d + tl) * (LN - Real.log 2)) - tl * LN + (G -
      ((2 : ℝ) ^ (d + tl) - 1 - (d + tl) * Real.log 2)) - G - ((2 : ℝ) ^ ts - (2 : ℝ) ^ (d + tl)) =
        rr * LN + 1 - (2 : ℝ) ^ ts by ring] at a1
    have a2 := abs_sub (((rr - d) * LN + (d + tl) * (LN - Real.log 2)) - tl * LN + (G -
      ((2 : ℝ) ^ (d + tl) - 1 - (d + tl) * Real.log 2))) (G)
    have a3 := abs_add_le (((rr - d) * LN + (d + tl) * (LN - Real.log 2)) - tl * LN) (G -
      ((2 : ℝ) ^ (d + tl) - 1 - (d + tl) * Real.log 2))
    have a4 := abs_sub ((rr - d) * LN + (d + tl) * (LN - Real.log 2)) (tl * LN)
    have a5 := abs_add_le ((rr - d) * LN) ((d + tl) * (LN - Real.log 2))
    linarith only [a1, a2, a3, a4, a5, b1, b2, c1, hG, P1, hS, hD, d1, t0]
  have b6 := pm hT b5
  have a1 := abs_add_le ((rr - d) * LN + (d + tl) * (LN - Real.log 2)) ((G -
      ((2 : ℝ) ^ (d + tl) - 1 - (d + tl) * Real.log 2)) + (Tt * (rr * LN + 1 - (2 : ℝ) ^ ts) -
        ((2 : ℝ) ^ ts - (2 : ℝ) ^ (d + tl))))
  rw [show (rr - d) * LN + (d + tl) * (LN - Real.log 2) + ((G -
      ((2 : ℝ) ^ (d + tl) - 1 - (d + tl) * Real.log 2)) + (Tt * (rr * LN + 1 - (2 : ℝ) ^ ts) -
        ((2 : ℝ) ^ ts - (2 : ℝ) ^ (d + tl)))) = rr * LN + G + Tt * (rr * LN + 1) + tl * LN - ((1 + Tt) * (2 : ℝ) ^ ts - 1) by ring] at a1
  have a2 := abs_add_le ((rr - d) * LN) ((d + tl) * (LN - Real.log 2))
  have a3 := abs_add_le (G - ((2 : ℝ) ^ (d + tl) - 1 - (d + tl) * Real.log 2))
    (Tt * (rr * LN + 1 - (2 : ℝ) ^ ts) - ((2 : ℝ) ^ ts - (2 : ℝ) ^ (d + tl)))
  have a4 := abs_sub (Tt * (rr * LN + 1 - (2 : ℝ) ^ ts)) ((2 : ℝ) ^ ts - (2 : ℝ) ^ (d + tl))
  linarith only [a1, a2, a3, a4, b1, b2, b6, hG, hS, d1, t0]

/-- The real-number part: roundings and the exponential. `ZM` and `Zq` are what `M` and `q` round more without FMA. -/
private theorem real {d tl rr re Tt ts LN g o X M q P ω D ZM Zq : ℝ} (hd : |rr - d| ≤ 1 / 9007199254740992 * |d| + 1 / 2 ^ 200)
    (hρ : |d + tl| ≤ 1 / 501) (ht : |tl| ≤ 1 / 64) (hT : |Tt| ≤ 1 / 2 ^ 53)
    (hts : |ts - (d + tl)| ≤ D) (hD : D ≤ 811 / 100 / 2 ^ 53 * |tl| + 1 / 2 ^ 68)
    (hLN : |LN - Real.log 2| ≤ 84 / 100 / 2 ^ 55) (hre : |re - (rr + tl)| ≤ 1 / 9007199254740992 * |rr + tl| + 1 / 2 ^ 200)
    (hP : |P - re ^ 2 * fE re| ≤ 1 / 2 ^ 70) (hfE : |fE re| ≤ 241 / 1000)
    (hg : |g - tl * LN| ≤ 1 / 9007199254740992 * |tl * LN| + 1 / 2 ^ 200)
    (ho : |o - (rr * LN + 1)| ≤ ω) (hω : ω ≤ 13 / 1000)
    (hX : |X - (Tt * o + g)| ≤ 1 / 9007199254740992 * |Tt * o + g| + 1 / 2 ^ 100)
    (hM : |M - (P + X)| ≤ 1 / 9007199254740992 * |P + X| + 1 / 2 ^ 200 + ZM) (hZM : ZM ≤ 1 / 2 ^ 70)
    (hq : |rr * LN + M| ≤ 14 / 10000 → |q - (rr * LN + M)| ≤ 1 / 2 ^ 63 + Zq) (hZq : Zq ≤ 1 / 2 ^ 55) :
    |q| ≤ 15 / 10000 ∧
      |q - ((1 + Tt) * (2 : ℝ) ^ ts - 1)| ≤
        349 / 100 / 2 ^ 53 * |tl| + 6944 / 10000 * D + 1473 / 1000 / 2 ^ 62 + 1 / 2 ^ 53 * ω + ZM + Zq := by
  have t0 := abs_nonneg tl
  have l1 := Mathri.Real.log2_lt
  have l0 := Mathri.Real.log2_gt
  have hLl : |Real.log 2| ≤ 6932 / 10000 := by
    rw [abs_of_pos (by linarith only [l0])]; exact l1.le
  have hLN' : |LN| ≤ 69321 / 100000 := by have := abs_le_of_sub hLN; linarith only [this, hLl]
  set ρ := d + tl with hρd
  have d1 : |d| ≤ 1 / 501 + |tl| := by
    have := abs_sub ρ tl; rw [hρd, add_sub_cancel_right] at this; linarith only [this, hρ]
  -- `re` against `ρ`
  have rt : |rr + tl| ≤ 1 / 500 := by
    have := abs_add_le (rr - d) ρ
    rw [show rr - d + ρ = rr + tl by rw [hρd]; ring] at this
    linarith only [this, hd, d1, hρ, ht]
  have δ1 : |re - ρ| ≤ 1 / 2 ^ 58 := by
    have := abs_add_le (re - (rr + tl)) (rr - d)
    rw [show re - (rr + tl) + (rr - d) = re - ρ by rw [hρd]; ring] at this
    linarith only [this, hre, rt, hd, d1, ht]
  have re1 : |re| ≤ 1 / 500 := by have := abs_le_of_sub δ1; linarith only [this, hρ]
  obtain ⟨hG, P1, hS⟩ := expo ht hρ δ1 re1 hfE hts hD
  -- the products
  have c1 := pm (le_refl |tl|) hLN'
  have c2 := pm (abs_le_of_sub hd) hLN'
  have r1 : |rr * LN| ≤ 13 / 1000 := by linarith only [c2, d1, ht]
  have o1 : |rr * LN + 1| ≤ 102 / 100 := by
    have := abs_add_le (rr * LN) 1; rw [abs_one] at this; linarith only [this, r1]
  have o2 : |o| ≤ 104 / 100 := by have := abs_le_of_sub ho; linarith only [this, hω, o1]
  have c3 := pm hT o2
  have c4 := pm hT ho
  have g1 : |g| ≤ 6933 / 10000 * |tl| + 1 / 2 ^ 199 := by have := abs_le_of_sub hg; linarith only [this, c1, t0]
  have X1 := abs_add_le (Tt * o) g
  have X2 : |X| ≤ 6934 / 10000 * |tl| + 105 / 100 / 2 ^ 53 := by
    have := abs_le_of_sub hX; linarith only [this, X1, c3, g1, t0]
  have P2 : |P| ≤ 11 / 10000000 := by have := abs_le_of_sub hP; linarith only [this, P1]
  have M1 := abs_add_le P X
  -- the exact sum
  set I := rr * LN + re ^ 2 * fE re + Tt * (rr * LN + 1) + tl * LN with hI
  have eM : |rr * LN + M - I| ≤ 2082 / 1000 / 2 ^ 53 * |tl| + 1 / 1000 / 2 ^ 62 + 1 / 2 ^ 70 +
      1 / 2 ^ 53 * ω + ZM := by
    have a1 := abs_add_le (M - (P + X)) ((P - re ^ 2 * fE re) + ((X - (Tt * o + g)) +
      (Tt * (o - (rr * LN + 1)) + (g - tl * LN))))
    rw [show M - (P + X) + ((P - re ^ 2 * fE re) + ((X - (Tt * o + g)) +
      (Tt * (o - (rr * LN + 1)) + (g - tl * LN)))) = rr * LN + M - I by rw [hI]; ring] at a1
    have a2 := abs_add_le (P - re ^ 2 * fE re) ((X - (Tt * o + g)) +
      (Tt * (o - (rr * LN + 1)) + (g - tl * LN)))
    have a3 := abs_add_le (X - (Tt * o + g)) (Tt * (o - (rr * LN + 1)) + (g - tl * LN))
    have a4 := abs_add_le (Tt * (o - (rr * LN + 1))) (g - tl * LN)
    linarith only [a1, a2, a3, a4, hM, M1, P2, X2, hP, hX, X1, c3, c4, g1, hg, c1, t0]
  have eI := errI (rr := rr) hd hρ hT hD hLN hLN' d1 hG P1 hS
  -- the size
  have sz : |rr * LN + M| ≤ 14 / 10000 := by
    have a0 := pm rt hLN'
    have a1 := abs_add_le (rr * LN + M - I) (((rr + tl) * LN + re ^ 2 * fE re) + Tt * (rr * LN + 1))
    rw [show rr * LN + M - I + (((rr + tl) * LN + re ^ 2 * fE re) + Tt * (rr * LN + 1)) = rr * LN + M by
      rw [hI]; ring] at a1
    have a2 := abs_add_le ((rr + tl) * LN + re ^ 2 * fE re) (Tt * (rr * LN + 1))
    have a3 := abs_add_le ((rr + tl) * LN) (re ^ 2 * fE re)
    have a4 := pm hT o1
    linarith only [a0, a1, a2, a3, a4, eM, P1, ht, hω, hZM]
  have hq' := hq sz
  refine ⟨by have := abs_le_of_sub hq'; linarith only [this, sz, hZq], ?_⟩
  have a1 := abs_add_le (q - (rr * LN + M)) ((rr * LN + M - I) + (I - ((1 + Tt) * (2 : ℝ) ^ ts - 1)))
  rw [show q - (rr * LN + M) + ((rr * LN + M - I) + (I - ((1 + Tt) * (2 : ℝ) ^ ts - 1))) =
    q - ((1 + Tt) * (2 : ℝ) ^ ts - 1) by ring] at a1
  have a2 := abs_add_le (rr * LN + M - I) (I - ((1 + Tt) * (2 : ℝ) ^ ts - 1))
  linarith only [a1, a2, hq', eM, eI, t0]

/-- **The bracket.** -/
theorem fsq_spec (nf : Bool) {rr tl Tt : Binary64} {d ts : ℝ} (fr : Fin64 rr) (ft : Fin64 tl) (fT : Fin64 Tt)
    (hd : |val rr - d| ≤ 1 / 9007199254740992 * |d| + 1 / 2 ^ 200) (hρ : |d + val tl| ≤ 1 / 501)
    (ht : |val tl| ≤ 1 / 64) (hT : |val Tt| ≤ 1 / 2 ^ 53)
    (hts : |ts - (d + val tl)| ≤ cM nf / 2 ^ 53 * |val tl| + 1 / 2 ^ 68) :
    Fin64 (fsq nf rr tl Tt) ∧ |val (fsq nf rr tl Tt)| ≤ 15 / 10000 ∧
      |val (fsq nf rr tl Tt) - ((1 + val Tt) * (2 : ℝ) ^ ts - 1)| ≤
        kE nf |val tl| := by
  have hLN : Fin64 (d64 wLN) ∧ val (d64 wLN) = 6243314768165359 / 9007199254740992 := by
    have := of_decodes (w := wLN) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have h1 : Fin64 (d64 w1) ∧ val (d64 w1) = 1 := by
    have := of_decodes (w := w1) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have t0 := abs_nonneg (val tl)
  have lb : |val (d64 wLN)| ≤ 69321 / 100000 := by rw [hLN.2, abs_of_pos (by norm_num)]; norm_num
  have d1 : |d| ≤ 1 / 50 := by
    have := abs_sub (d + val tl) (val tl); rw [add_sub_cancel_right] at this; linarith only [this, hρ, ht]
  have rb : |val rr| ≤ 1 / 40 := by have := abs_le_of_sub hd; linarith only [this, d1]
  obtain ⟨fre, ere, -⟩ := rn_add fr ft rb ht (by norm_num)
  have ere := weaken_η ere
  have hre : |val (rr + tl)| ≤ 1 / 500 - 1 / 2 ^ 200 := by
    have a := abs_le_of_sub ere
    have b := abs_add_le (val rr - d) (d + val tl)
    rw [show val rr - d + (d + val tl) = val rr + val tl by ring] at b
    linarith only [a, b, hd, d1, hρ]
  obtain ⟨f2, fQ, b2, bQ, bE, eP⟩ := poly nf fre hre
  obtain ⟨fg, eg, bg⟩ := rn_mul ft hLN.1 ht lb (by norm_num)
  have b := pm rb lb
  obtain ⟨fo, eo⟩ := ma_err nf fr hLN.1 h1.1 rb lb (C := 1) (by rw [h1.2, abs_one]) (by norm_num)
  rw [h1.2] at eo
  have o1 : |val rr * val (d64 wLN) + 1| ≤ 3 / 2 := by
    have a := abs_add_le (val rr * val (d64 wLN)) 1
    rw [abs_one] at a; linarith only [a, b]
  have eo' : |val (ma nf rr (d64 wLN) (d64 w1)) - (val rr * val (d64 wLN) + 1)| ≤ 1 / 2 ^ 52 := by
    linarith only [eo, o1, xtr_le nf b]
  have bo : |val (ma nf rr (d64 wLN) (d64 w1))| ≤ 2 := by have := abs_le_of_sub eo'; linarith only [this, o1]
  obtain ⟨fX, eX, bX⟩ := ma_step nf fT fo fg hT bo bg (by norm_num)
  obtain ⟨fM, eM, bM⟩ := ma_step nf f2 fQ fX b2 bQ bX (by norm_num)
  obtain ⟨fq, -, -⟩ := ma_step nf fr hLN.1 fM rb lb bM (by norm_num)
  refine ⟨fq, ?_⟩
  have xX := xtr_le nf (pm hT bo)
  have xM := xtr_le nf (pm b2 bQ)
  have R := real (LN := val (d64 wLN)) (re := val (rr + tl)) (X := val (ma nf Tt (ma nf rr (d64 wLN) (d64 w1)) (tl * d64 wLN)))
    (M := val (ma nf ((rr + tl) * (rr + tl)) (fsQe nf (rr + tl) ((rr + tl) * (rr + tl)))
      (ma nf Tt (ma nf rr (d64 wLN) (d64 w1)) (tl * d64 wLN))))
    (ZM := xtr nf |val ((rr + tl) * (rr + tl)) * val (fsQe nf (rr + tl) ((rr + tl) * (rr + tl)))|) hd hρ ht hT hts (cM_le nf t0) (by rw [hLN.2]; exact LN_spec)
    ere eP bE (weaken_η eg) eo' (by norm_num)
    (by linarith only [eX, xX]) (by linarith only [eM]) (by linarith only [xM])
    (q := val (fsq nf rr tl Tt)) (ma_small nf fr hLN.1 fM (b.trans (by norm_num)))
    ((add_le_add_left (xtr_le nf b) _).trans (by norm_num))
  exact ⟨R.1, R.2.trans (by have := kE_le nf t0 lb hd hρ (pm b2 bQ); linarith only [this])⟩

/-- **The bracket**, without `Tt·rr·log 2`. -/
theorem fsq0_spec (nf : Bool) {rr tl Tt : Binary64} {d ts : ℝ} (fr : Fin64 rr) (ft : Fin64 tl) (fT : Fin64 Tt)
    (hd : |val rr - d| ≤ 1 / 9007199254740992 * |d| + 1 / 2 ^ 200) (hρ : |d + val tl| ≤ 1 / 501)
    (ht : |val tl| ≤ 1 / 64) (hT : |val Tt| ≤ 1 / 2 ^ 53)
    (hts : |ts - (d + val tl)| ≤ cM nf / 2 ^ 53 * |val tl| + 1 / 2 ^ 68) :
    Fin64 (fsq0 nf rr tl Tt) ∧ |val (fsq0 nf rr tl Tt)| ≤ 15 / 10000 ∧
      |val (fsq0 nf rr tl Tt) - ((1 + val Tt) * (2 : ℝ) ^ ts - 1)| ≤
        kE nf |val tl| + 7 / 2 ^ 62 := by
  have hLN : Fin64 (d64 wLN) ∧ val (d64 wLN) = 6243314768165359 / 9007199254740992 := by
    have := of_decodes (w := wLN) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have h1 : Fin64 (d64 w1) ∧ val (d64 w1) = 1 := by
    have := of_decodes (w := w1) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have t0 := abs_nonneg (val tl)
  have lb : |val (d64 wLN)| ≤ 69321 / 100000 := by rw [hLN.2, abs_of_pos (by norm_num)]; norm_num
  have d1 : |d| ≤ 1 / 50 := by
    have := abs_sub (d + val tl) (val tl); rw [add_sub_cancel_right] at this; linarith only [this, hρ, ht]
  have rb : |val rr| ≤ 1 / 40 := by have := abs_le_of_sub hd; linarith only [this, d1]
  obtain ⟨fre, ere, -⟩ := rn_add fr ft rb ht (by norm_num)
  have ere := weaken_η ere
  have hre : |val (rr + tl)| ≤ 1 / 500 - 1 / 2 ^ 200 := by
    have a := abs_le_of_sub ere
    have b := abs_add_le (val rr - d) (d + val tl)
    rw [show val rr - d + (d + val tl) = val rr + val tl by ring] at b
    linarith only [a, b, hd, d1, hρ]
  obtain ⟨f2, fQ, b2, bQ, bE, eP⟩ := poly nf fre hre
  obtain ⟨fX, eX, bX⟩ := ma_step nf ft hLN.1 fT ht lb hT (by norm_num)
  obtain ⟨fM, eM, bM⟩ := ma_step nf f2 fQ fX b2 bQ bX (by norm_num)
  obtain ⟨fq, -, -⟩ := ma_step nf fr hLN.1 fM rb lb bM (by norm_num)
  refine ⟨fq, ?_⟩
  have xM := xtr_le nf (pm b2 bQ)
  have o1 : |1 - (val rr * val (d64 wLN) + 1)| ≤ 1249 / 100000 := by
    rw [show 1 - (val rr * val (d64 wLN) + 1) = -(val rr * val (d64 wLN)) by ring, abs_neg]
    have rb' : |val rr| ≤ 178 / 10000 := by
      have a := abs_le_of_sub hd
      have b := abs_sub (d + val tl) (val tl)
      rw [add_sub_cancel_right] at b
      linarith only [a, b, hρ, ht]
    exact (pm rb' lb).trans (by norm_num)
  obtain ⟨g, hg, hX⟩ : ∃ g : ℝ, |g - val tl * val (d64 wLN)| ≤
      1 / 9007199254740992 * |val tl * val (d64 wLN)| + 1 / 2 ^ 200 ∧
        |val (ma nf tl (d64 wLN) Tt) - (val Tt * 1 + g)| ≤
          1 / 9007199254740992 * |val Tt * 1 + g| + 1 / 2 ^ 100 := by
    cases nf
    · refine ⟨val tl * val (d64 wLN), by rw [sub_self, abs_zero]; positivity, ?_⟩
      rw [xtr, ite_eq_right (by decide)] at eX
      rw [mul_one, add_comm (val Tt)]; linarith only [eX]
    · obtain ⟨fg, eg, bg⟩ := rn_mul ft hLN.1 ht lb (by norm_num)
      obtain ⟨-, e, -⟩ := rn_add fg fT bg hT (by norm_num)
      have e := weaken_η e
      refine ⟨val (tl * d64 wLN), weaken_η eg, ?_⟩
      rw [mul_one, add_comm (val Tt)]
      change |val (tl * d64 wLN + Tt) - _| ≤ _
      linarith only [e]
  have R := real (LN := val (d64 wLN)) (re := val (rr + tl)) (g := g) (o := 1)
    (ZM := xtr nf |val ((rr + tl) * (rr + tl)) * val (fsQe nf (rr + tl) ((rr + tl) * (rr + tl)))|)
    hd hρ ht hT hts (cM_le nf t0) (by rw [hLN.2]; exact LN_spec) ere eP bE
    hg o1 (by norm_num) hX (by linarith only [eM]) (by linarith only [xM])
    (q := val (fsq0 nf rr tl Tt)) (ma_small nf fr hLN.1 fM ((pm rb lb).trans (by norm_num)))
    ((add_le_add_left (xtr_le nf (pm rb lb)) _).trans (by norm_num))
  exact ⟨R.1, R.2.trans (by have := kE_le nf t0 lb hd hρ (pm b2 bQ); linarith only [this])⟩

end Mathri.Pow.F64.Fs
