/-
Small arguments of log2p1 and log10p1. The nearest binary64 reciprocal of each logarithm
underestimates the exact multiplier by a little more than 2^-56 in relative terms. Below
2^-56, the product in magnitude is strictly below the target and within one ulp. For a
faithful answer advance the truncated magnitude one word. With a two-ulp budget use the
ordinary product. Both paths include subnormal arguments and results.
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.Main
public import Mathri.F64.RaisedMul
import Mathri.F64.Directed
import Mathri.F64.ModeDD
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Special
import Mathri.F64.Ovf
import Mathri.Promise

@[expose] public section

namespace Mathri.Log1p.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log1p Mathri.Log1p.AnyMode
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- Bounds on the rounded reciprocal of L. -/
structure Slope (c : Binary64) (L : ℝ) : Prop where
  zero : KeepsZero c
  fin : Fin64 c
  pos : 0 < val c
  log : 69 / 100 ≤ L
  lo : 1 - 2 / 2 ^ 56 ≤ val c * L
  hi : val c * L ≤ 1 - 101 / 100 / 2 ^ 56

private theorem below {c : Binary64} {L x : ℝ} (hc : Slope c L) (hx : |x| ≤ 1 / 2 ^ 56)
    (hne : x ≠ 0) :
    |x| * val c < |Real.log (1 + x) / L| ∧
    |Real.log (1 + x) / L| ≤ |x| * val c + ulp |Real.log (1 + x) / L| := by
  have hL : 0 < L := by linarith only [hc.log]
  have ax := abs_pos.mpr hne
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by
    rw [abs_neg]; exact lt_of_le_of_lt hx (by norm_num)) 1
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_add, pow_one,
    div_one, sub_neg_eq_add, abs_neg, Nat.reduceAdd, sq_abs] at h
  rw [show -x + Real.log (1 + x) = Real.log (1 + x) - x by ring] at h
  have he : |Real.log (1 + x) - x| < |x| * (101 / 100 / 2 ^ 56) := by
    refine h.trans_lt ?_
    rw [div_lt_iff₀ (by linarith only [hx]), ← sq_abs, sq, mul_assoc]
    exact mul_lt_mul_of_pos_left (by linarith only [hx]) ax
  have h1 := abs_sub_abs_le_abs_sub x (Real.log (1 + x))
  rw [abs_sub_comm x] at h1
  have h2 := abs_sub_abs_le_abs_sub (Real.log (1 + x)) x
  rw [abs_div, abs_of_pos hL]
  constructor
  · rw [lt_div_iff₀ hL]
    linarith only [h1, he, mul_le_mul_of_nonneg_left hc.hi ax.le]
  · have hu := ulp_ge (|Real.log (1 + x)| / L)
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hL.le),
      show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    have hv : |Real.log (1 + x)| / L ≤ |x| * val c + 1 / 2 ^ 53 * (|Real.log (1 + x)| / L) := by
      field_simp
      linarith only [h1, h2, he, ax, mul_le_mul_of_nonneg_left hc.lo ax.le]
    exact hv.trans (by gcongr)

private theorem raised_log_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {c x : Binary64} {L : ℝ} (hc : Slope c L) (fx : Fin64 x) (hx : |val x| ≤ 1 / 2 ^ 56)
    (hne : val x ≠ 0) :
    Fin64 (raised m c x) ∧ |val (raised m c x) - Real.log (1 + val x) / L| ≤
      ulp (Real.log (1 + val x) / L) := by
  obtain ⟨h, h'⟩ := below hc hx hne
  have hL : 0 < L := by linarith only [hc.log]
  refine F64.raised_spec hm hc.fin hc.pos fx hne h h' (tiny_value hc.log hx).1 ?_ ?_
  · intro t
    exact div_nonneg (Real.log_nonneg (by linarith only [t])) hL.le
  · intro t
    exact div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (by linarith only [(abs_le.mp hx).1]) (by linarith only [t])) hL.le

private theorem direct_spec (m : Mode) {c x : Binary64} {L : ℝ} (hc : Slope c L)
    (fx : Fin64 x) (hx : |val x| ≤ 1 / 2 ^ 56) (hne : val x ≠ 0) :
    Fin64 (ExecFloat.Binary.mul x c m) ∧
      |val (ExecFloat.Binary.mul x c m) - Real.log (1 + val x) / L| ≤
        2 ^ (1 : ℤ) * ulp (Real.log (1 + val x) / L) := by
  obtain ⟨h, h'⟩ := below hc hx hne
  have hL : 0 < L := by linarith only [hc.log]
  have h0 : |val x * val c| = |val x| * val c := by rw [abs_mul, abs_of_pos hc.pos]
  rw [zpow_one, show (2 : ℝ) = 1 + 1 from by norm_num]
  refine direct_mul_spec m hc.fin fx (tiny_value hc.log hx).1 (by rw [h0]; exact h.le) ?_
  rw [one_mul]
  rcases le_total 0 (val x) with s | s
  · have l := div_nonneg (Real.log_nonneg (show 1 ≤ 1 + val x by linarith only [s])) hL.le
    rw [abs_of_nonneg s, abs_of_nonneg l] at h h'
    rw [abs_of_nonpos (sub_nonpos.mpr h.le)]
    linarith only [h']
  · have l := div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (show 0 ≤ 1 + val x by linarith only [(abs_le.mp hx).1]) (by linarith only [s])) hL.le
    rw [abs_of_nonpos s, abs_of_nonpos l, neg_mul] at h h'
    rw [ulp_neg] at h'
    rw [abs_of_nonneg (by linarith only [h] : 0 ≤ val x * val c - Real.log (1 + val x) / L)]
    linarith only [h']

/-- Return the input at either zero, including negative zero. -/
def slopeIR (w : Nat) (p : ℤ) : Exp [.f64] .f64 :=
  if p = 0 then raisedIR w else .mul64 (v# 0) (.f64 w)

private theorem slope_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {w : Nat} {x : Binary64} {L : ℝ} (hc : Slope (d64 w) L) (fx : Fin64 x)
    (hx : |val x| ≤ 1 / 2 ^ 56) {p : ℤ} (hp : 0 ≤ p) (pool : Nat → Binary32) :
    let y := (slopeIR w p).evalM m pool (.cons x .nil)
    (Fin64 y ∧ |val y - Real.log (1 + val x) / L| ≤ 2 ^ p * ulp (Real.log (1 + val x) / L)) ∧
      (val x = 0 → y = x) := by
  dsimp only [slopeIR]
  by_cases h : val x = 0
  · have z : ExecFloat.Binary.mul x (d64 w) m = x ∧ raised m (d64 w) x = x := by
      have a := sp64_zero fx h
      have b := toNatBits_lt64 x
      have t : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by omega
      rcases t with t | t <;> rw [← ExecFloat.Binary.ofNatBits_toNatBits x, t]
      · exact (hc.zero m hm).1
      · exact (hc.zero m hm).2
    have v : (if p = 0 then raisedIR w else Exp.mul64 (v# 0) (.f64 w)).evalM m pool (.cons x .nil) = x := by
      split
      · rw [raisedIR_evalM]; exact z.2
      exact z.1
    rw [v]
    refine ⟨⟨fx, ?_⟩, fun _ => rfl⟩
    rw [h, add_zero, Real.log_one, zero_div, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (le_trans (by rw [abs_zero, mul_zero]) (ulp_ge 0))
  refine ⟨?_, fun e => absurd e h⟩
  by_cases h0 : p = 0
  · rw [ite_eq_left h0, raisedIR_evalM, h0, zpow_zero, one_mul]
    exact raised_log_spec hm hc fx hx h
  rw [ite_eq_right h0]
  exact F64.close_mono (direct_spec m hc fx hx h) (by omega)

/-- A direct product at p ≥ 1, a successor of the lower product at p = 0. -/
def slopeFn (A : LPN) (w : Nat) (p : ℤ) (name : String) : Fn1D :=
  pnFn A name (slopeIR w p) (if p = 0 then "Faithful in the current rounding mode."
    else "Within two ulps in the current rounding mode.")

theorem slopeFn_spec {A : LPN} {L : ℝ} (hA : LPNOK A L) {B : LPArgs} (hB : LPInt A L B)
    {w : Nat} (hc : Slope (d64 w) L) {p : ℤ} (hp : 0 ≤ p) (m : Mode)
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (name : String) :
    (∀ x : Binary64, Fin64 x → -1 < val x → Fin64 ((slopeFn A w p name).runM m x) ∧
      |val ((slopeFn A w p name).runM m x) - Real.log (1 + val x) / L| ≤
        2 ^ p * ulp (Real.log (1 + val x) / L)) ∧
    (slopeFn A w p name).runM m inf64 = inf64 ∧
    (slopeFn A w p name).runM m (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = ninf64 ∧
    (∀ x : Binary64, ¬ (Fin64 x ∧ -1 ≤ val x) → x ≠ inf64 →
      ExecFloat.Binary.isNaN ((slopeFn A w p name).runM m x) = true) ∧
    (∀ x : Binary64, Fin64 x → val x = 0 → (slopeFn A w p name).runM m x = x) := by
  let pool : Nat → Binary32 := fun k => ExecFloat.Binary.ofNatBits k
  have ev (x : Binary64) : (slopeFn A w p name).runM m x =
      if AxLt x wLpTiny then (slopeIR w p).evalM m pool (.cons x .nil)
      else (pnFn A name).runM m x := by
    have ax : (Exp.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpTiny) :
        Exp [.f64] .bool).evalM m pool (.cons x .nil) = true ↔ AxLt x wLpTiny := by
      simp only [Exp.evalM, Env.get, AxLt, decide_eq_true_eq]
    unfold Fn1D.runM slopeFn pnFn
    dsimp only
    rw [Exp.evalM, Exp.evalM]
    split
    next a => rw [ite_eq_left (ax.mp a)]
    next a =>
      rw [ite_eq_right (mt ax.mpr a)]
      conv_rhs => rw [Exp.evalM, Exp.evalM, ite_eq_right a]
  obtain ⟨hf, hi, hn, hnan, hz⟩ := pnFn_spec hA hB m hm name
  refine ⟨fun x fx h => ?_, ?_, ?_, fun x bad ne => ?_, fun x fx h => ?_⟩
  · rw [ev]
    split
    next a => exact (slope_spec hm hc fx (tiny_le fx a) hp pool).1
    exact F64.close_mono (by rw [zpow_zero, one_mul]; exact hf x fx h) hp
  · rw [ev, ite_eq_right (by decide +kernel)]; exact hi
  · rw [ev, ite_eq_right (by decide +kernel)]; exact hn
  · have h : ¬ AxLt x wLpTiny := by
      intro a
      have fx : Fin64 x := by
        apply fin_of_magword
        unfold AxLt at a
        rw [ax_toNat] at a
        exact lt_trans a (by decide)
      exact bad ⟨fx, by linarith only [(abs_le.mp (tiny_le fx a)).1]⟩
    rw [ev, ite_eq_right h]; exact hnan x bad ne
  · rw [ev]
    split
    next a => exact (slope_spec hm hc fx (tiny_le fx a) hp pool).2 h
    exact hz x fx h

end Mathri.Log1p.AnyMode.NoFma
