/-
Small arguments of log2p1 and log10p1. The nearest binary64 reciprocal of each logarithm
underestimates the exact multiplier by a little more than 2^-56 in relative terms. Below
2^-56, the product in magnitude is strictly below the target and within one ulp. For a
faithful answer advance the truncated magnitude one word. With a two-ulp budget use the
ordinary product. Both paths include subnormal arguments and results.
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.Main
public import Mathri.F64.TruncMul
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

/-- Restore the sign of x after the successor on the nonnegative half-line. -/
def raised (m : Mode) (c x : Binary64) : Binary64 :=
  let z := ExecFloat.Binary.abs (mulLower m c (ExecFloat.Binary.abs x))
  a64Sgn (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits z + if absW x = 0#64 then 0 else 1)) x

/-- Both operations reproduce each signed zero. This finite check is discharged per coefficient. -/
def KeepsZero (c : Binary64) : Prop :=
  ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero →
    (ExecFloat.Binary.mul (d64 0) c m = d64 0 ∧ raised m c (d64 0) = d64 0) ∧
    (ExecFloat.Binary.mul (d64 0x8000000000000000) c m = d64 0x8000000000000000 ∧
     raised m c (d64 0x8000000000000000) = d64 0x8000000000000000)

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

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics in
private theorem err (m : Mode) (v : ℝ) :
    |Model.roundAt fmt v m - v| ≤ Mathri.F64.ulp v := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ v

/-- The word after a rounded-down product is strictly above the product and at most
the round-up of v. This works even if rounding the product gave zero. -/
private theorem advance {z : Binary64} (fz : Fin64 z) (sz : ExecFloat.Binary.toNatBits z < 2 ^ 63)
    {d : Mode} {p v : ℝ} (vz : val z = Model.roundAt fmt p d) (hz : val z ≤ p)
    (h : p < v) (h' : v ≤ p + ulp v) (b : v ≤ 1) :
    let y : Binary64 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits z + 1)
    Fin64 y ∧ |val y - v| ≤ ulp v := by
  have hz0 := (val_word_sign z fz).1 sz
  have hi : v ≤ Model.roundAt fmt v .up := by
    exact (FloatLib.Floats.Formats.Flocq.round_ceil_point (β := FloatLib.Numerics.binaryRadix) (fexp := Model.fexpOf fmt) v).2.1
  have hu := hz.trans_lt (h.trans_le hi)
  obtain ⟨u, fu, vu⟩ := exists_of_grid (onGrid_roundAtM .up v) (by
    rw [abs_of_pos (hz0.trans_lt hu)]
    have a := Model.roundAt_mono fmt b .up
    have g : OnGrid 1 := by simpa using onGrid_int 1 (by norm_num)
    rw [roundAtM_of_onGrid .up g] at a
    refine a.trans ?_
    rw [maxR, posMax_eq]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num)))
  rw [← vu] at hu
  obtain ⟨-, su⟩ := word_pos fu (hz0.trans_lt hu)
  have hu' := word_lt_of_val fz fu sz (by omega) hu
  have fy := fin_of_word (show ExecFloat.Binary.toNatBits z + 1 < 0x7ff0000000000000 by omega)
  have wy := bits_lt64 (ExecFloat.Binary.toNatBits z + 1) (by omega)
  have vy := val_eq_wordVal fy (by rw [wy]; omega)
  rw [wy] at vy
  let y : Binary64 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits z + 1)
  have yl : val z < val y := by
    rw [val_eq_wordVal fz sz, show val y = _ from vy]
    exact wordVal_lt (by omega)
  have yh : val y ≤ val u := by
    rw [show val y = _ from vy, val_eq_wordVal fu (by omega)]
    exact wordVal_le (by omega)
  have hpy : p < val y := by
    by_contra! hh
    have k := Model.roundAt_mono fmt hh d
    rw [roundAtM_of_onGrid d (onGrid_val fy), ← vz] at k
    exact (not_le_of_gt yl) k
  change Fin64 y ∧ |val y - v| ≤ ulp v
  rw [vu] at yh
  exact ⟨fy, abs_le.mpr ⟨by linarith only [hpy, h'], by
    linarith only [yh, (abs_le.mp (err .up v)).2]⟩⟩

def raisedIR (w : Nat) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "a" (.ofBits64 (.and (v# 0) (.word 0x7fffffffffffffff#64))) <|
  .let_ "r" (mulLowerIR w) <|
  .let_ "next" (.ofBits64 (.iadd (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
    (.ite (.eq (.and (v# 2) (.word 0x7fffffffffffffff#64)) (.word 0#64)) (.word 0#64) (.word 1#64)))) <|
  .ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 3) (.word wSgn64)))

private theorem step_word (z x : Binary64) :
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) &&& 0x7fffffffffffffff#64) +
      (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) = 0#64
       then 0#64 else 1#64)).toNat =
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs z) + if absW x = 0#64 then 0 else 1 := by
  change (absW z + if absW x = 0#64 then 0#64 else 1#64).toNat = _
  rw [BitVec.toNat_add, sp64_absW, toNatBits_abs64]
  split <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem raisedIR_evalM (m : Mode) (pool : Nat → Binary32) (w : Nat) (x : Binary64) :
    (raisedIR w).evalM m pool (.cons x .nil) = raised m (d64 w) x := by
  have h : ExecFloat.Binary.abs x = ExecFloat.Binary.ofNatBits (absW x).toNat := by
    rw [sp64_absW, abs_eq_word]
  rw [raised, h]
  simp only [raisedIR, Exp.evalM, Env.get, mulLowerIR_evalM, a64Sgn, decide_eq_true_eq]
  rw [step_word]

private theorem raised_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {c x : Binary64} {L : ℝ} (hc : Slope c L) (fx : Fin64 x) (hx : |val x| ≤ 1 / 2 ^ 56)
    (hne : val x ≠ 0) :
    Fin64 (raised m c x) ∧ |val (raised m c x) - Real.log (1 + val x) / L| ≤
      ulp (Real.log (1 + val x) / L) := by
  obtain ⟨h, h'⟩ := below hc hx hne
  have hL : 0 < L := by linarith only [hc.log]
  have b := (tiny_value hc.log hx).1
  have f := abs_fin fx
  have v := val_abs fx
  have p : 0 ≤ val (ExecFloat.Binary.abs x) * val c := by
    rw [v]; exact mul_nonneg (abs_nonneg _) hc.pos.le
  obtain ⟨fz, d, vz, hz⟩ := mulLower_model hm hc.fin f p (by
    rw [v]; exact (h.le.trans b).trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  have z0 := Model.roundAt_mono fmt p d
  rw [roundAtM_of_onGrid d onGrid_zero, ← vz] at z0
  have va := val_abs fz
  rw [abs_of_nonneg z0] at va
  rw [v] at vz hz
  obtain ⟨fy, ey⟩ := advance (abs_fin fz) (by rw [toNatBits_abs64]; omega)
    (va.trans vz) (le_of_eq_of_le (va.trans vz) hz) h h' b
  have ne : absW x ≠ 0#64 := by
    rw [Ne, ← BitVec.toNat_inj, sp64_absW]
    exact word_nonzero fx hne
  dsimp only [raised]
  rw [ite_eq_right ne]
  rw [sp64_sgn]
  split
  next s =>
    have t := (val_word_sign x fx).1 s
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith only [t])) hL.le)] at ey
    exact ⟨fy, ey⟩
  next s =>
    have t := (val_word_sign x fx).2.1 (not_lt.mp s)
    have lo := (abs_le.mp hx).1
    have l := Real.log_nonpos (show 0 ≤ 1 + val x by linarith only [lo])
      (by linarith only [t])
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg l hL.le), ulp_neg] at ey
    refine ⟨neg_fin fy, ?_⟩
    have eq (r a : ℝ) : |-r - a| = |r - -a| := by rw [← abs_neg, neg_sub, sub_neg_eq_add, add_comm, sub_neg_eq_add]
    rw [val_neg fy, eq]
    exact ey

private theorem direct_spec (m : Mode) {c x : Binary64} {L : ℝ} (hc : Slope c L)
    (fx : Fin64 x) (hx : |val x| ≤ 1 / 2 ^ 56) (hne : val x ≠ 0) :
    Fin64 (ExecFloat.Binary.mul x c m) ∧
      |val (ExecFloat.Binary.mul x c m) - Real.log (1 + val x) / L| ≤
        2 ^ (1 : ℤ) * ulp (Real.log (1 + val x) / L) := by
  obtain ⟨h, h'⟩ := below hc hx hne
  have hL : 0 < L := by linarith only [hc.log]
  have h0 : |val x * val c| = |val x| * val c := by rw [abs_mul, abs_of_pos hc.pos]
  obtain ⟨f, v⟩ := mulM_spec m fx hc.fin (by
    rw [h0]; exact (h.le.trans (tiny_value hc.log hx).1).trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  refine ⟨f, ?_⟩
  rw [v, zpow_one]
  have e : |Model.roundAt fmt (val x * val c) m - val x * val c| ≤ ulp (Real.log (1 + val x) / L) :=
    (err m (val x * val c)).trans (Model.ulpAt_mono fmt (by rw [h0]; exact h.le))
  refine (abs_sub_le _ (val x * val c) _).trans ?_
  rw [two_mul]
  refine add_le_add e ?_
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
    exact raised_spec hm hc fx hx h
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
