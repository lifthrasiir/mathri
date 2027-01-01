/-
The odd arm of `Mathri.Asinh.F64.AnyMode.CrFn` returns NaN or the result rounded in the mode (`cra_odd`), for
a function near its polynomial (`OddOK`).
-/
module

public import Mathri.Asinh.F64.AnyMode.CrFn
public import Mathri.Log.F64.AnyMode.CrSpec
public import Mathri.Log.F64.CR.FastLn
public import Mathri.F64.Directed
import Mathri.Asinh.F64.AnyMode.CrSeries
import Mathri.Log1p.F64.AnyMode.Spec
import Mathri.F64.ModeDiv
import Mathri.F64.ModeOut
import Mathri.F64.Exact
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.CrAny

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The odd arm -/

/-- The data of an odd arm for the function `f`. -/
structure OddOK (C : CraPoly) (f : ℝ → ℝ) : Prop where
  /-- the constants, near the exact coefficients -/
  con : ∃ q0 q1 q2 q3 : ℚ, decodes C.c0 q0 = true ∧ decodes C.c1 q1 = true ∧
    decodes C.c2 q2 = true ∧ decodes C.c3 q3 = true ∧ |(q0 : ℝ)| ≤ 17 / 50 ∧ |(q1 : ℝ)| ≤ 1 / 4 ∧
    |(q2 : ℝ)| ≤ 1 / 4 ∧ |(q3 : ℝ)| ≤ 1 / 4 ∧
    ∀ x : ℝ, |x| ≤ 1 / 2 ^ 8 →
      |f x - (x + x ^ 3 * (q0 + x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3))))| ≤ |x| ^ 3 / 2 ^ 52
  lo : ∀ x : ℝ, |x| ≤ 1 / 2 ^ 8 → |x| / 2 ≤ |f x|
  hi : ∀ x : ℝ, |x| ≤ 1 / 2 ^ 8 → |f x| ≤ 2 * |x|

private theorem craOdd_abs {x3 : Binary64} :
    ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x3) &&&
      0x7fffffffffffffff#64).toNat = ExecFloat.Binary.abs x3 := by
  rw [abs_eq_word, show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x3) &&&
      0x7fffffffffffffff#64).toNat = _ from sp64_absW x3]

theorem cra_odd (m : Mode) {C : CraPoly} {f : ℝ → ℝ} (hC : OddOK C f) {x : Binary64}
    (hx : Fin64 x) (h1 : 1 / 2 ^ 40 ≤ |val x|) (h2 : |val x| ≤ 1 / 2 ^ 8) :
    craOdd m C x = altNaN64 ∨ IsRound m (f (val x)) (craOdd m C x) := by
  obtain ⟨q0, q1, q2, q3, d0, d1, d2, d3, b0, b1, b2, b3, hf⟩ := hC.con
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨fw, ww⟩ := of_decodes (w := wCraWid) (q := 1 / 2 ^ 48) (by decide +kernel)
  push_cast at ww
  set y := val x with hy
  have ay := abs_nonneg y
  set X := |y| ^ 3 with hX
  have X0 : 1 / 2 ^ 120 ≤ X := by
    have := pow_le_pow_left₀ (by positivity) h1 3
    exact le_trans (by norm_num) this
  have X1 : X ≤ 1 / 2 ^ 24 := by
    have := pow_le_pow_left₀ ay h2 3
    exact this.trans (by norm_num)
  set z := y * y with hz
  have z0 : 0 ≤ z := mul_self_nonneg y
  have z1 : z ≤ 1 / 2 ^ 16 := by
    have := mul_le_mul h2 h2 ay (by norm_num)
    rw [abs_mul_abs_self] at this
    exact this.trans (by norm_num)
  -- `v2` and `x3`
  obtain ⟨fv, rv⟩ := lcr_mul m hx hx (by
    rw [← hy, ← hz, abs_of_nonneg z0]; exact z1.trans (by norm_num))
  rw [← hy, ← hz] at rv
  set v2 := ExecFloat.Binary.mul x x m with hv2
  have ev := (rv.abs_le (le_of_eq (abs_of_nonneg z0))).1
  have z80 : 1 / 2 ^ 80 ≤ z := by
    have := mul_le_mul h1 h1 (by positivity) ay
    rw [abs_mul_abs_self] at this
    exact le_trans (by norm_num) this
  have dv : |val v2 - z| ≤ z / 2 ^ 51 := by linarith only [ev, z80]
  have v2b : |val v2| ≤ 1 / 2 ^ 15 := by
    have := abs_sub_abs_le_abs_sub (val v2) z
    rw [abs_of_nonneg z0] at this
    linarith only [this, dv, z1]
  have hyv : |y * val v2| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul h2 v2b (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f3', r3⟩ := lcr_mul m hx fv (hyv.trans (by norm_num))
  rw [← hy] at r3
  set x3 := ExecFloat.Binary.mul x v2 m with hx3
  have d3' : |val x3 - y ^ 3| ≤ X / 2 ^ 49 := by
    have a : |y * val v2 - y ^ 3| ≤ X / 2 ^ 51 := by
      have e : y * val v2 - y ^ 3 = y * (val v2 - z) := by rw [hz]; ring
      rw [e, abs_mul]
      refine (mul_le_mul_of_nonneg_left dv ay).trans_eq ?_
      rw [hX, hz, ← abs_mul_abs_self y]; ring
    have b : |y * val v2| ≤ 2 * X := by
      have := abs_sub_abs_le_abs_sub (y * val v2) (y ^ 3)
      rw [abs_pow, ← hX] at this
      linarith only [this, a, X0]
    have c := (r3.abs_le b).1
    have := abs_sub_le (val x3) (y * val v2) (y ^ 3)
    linarith only [this, a, c, X0]
  have x3b : |val x3| ≤ X + X / 2 ^ 49 := by
    have := abs_sub_abs_le_abs_sub (val x3) (y ^ 3)
    rw [abs_pow, ← hX] at this
    linarith only [this, d3']
  have x3lo : X - X / 2 ^ 49 ≤ |val x3| := by
    have := abs_sub_abs_le_abs_sub (y ^ 3) (val x3)
    rw [abs_pow, ← hX, abs_sub_comm] at this
    linarith only [this, d3']
  -- the polynomial
  have B3 : |(val (d64 C.c3))| ≤ 1 / 4 := by rw [w3]; exact b3
  have B2 : |(val (d64 C.c2))| ≤ 1 / 4 := by rw [w2]; exact b2
  have B1 : |(val (d64 C.c1))| ≤ 1 / 4 := by rw [w1]; exact b1
  have B0 : |(val (d64 C.c0))| ≤ 17 / 50 := by rw [w0]; exact b0
  obtain ⟨g1, s1⟩ := lcr_fma m fv f3 f2 v2b B3 B2 (by norm_num)
  set r1 := ExecFloat.Binary.fma v2 (d64 C.c3) (d64 C.c2) m with hr1
  have hb1 : |val v2 * val (d64 C.c3) + val (d64 C.c2)| ≤ 1 / 4 + 1 / 2 ^ 17 := by
    have a := abs_add_le (val v2 * val (d64 C.c3)) (val (d64 C.c2))
    rw [abs_mul] at a
    have b := mul_le_mul v2b B3 (abs_nonneg _) (by norm_num)
    linarith only [a, b, B2]
  have R1 := (s1.abs_le hb1).2
  have R1' : |val r1| ≤ 1 / 3 := R1.trans (by norm_num)
  obtain ⟨g2, s2⟩ := lcr_fma m fv g1 f1 v2b R1' B1 (by norm_num)
  set r2 := ExecFloat.Binary.fma v2 r1 (d64 C.c1) m with hr2
  have hb2 : |val v2 * val r1 + val (d64 C.c1)| ≤ 1 / 4 + 1 / 2 ^ 16 := by
    have := abs_add_le (val v2 * val r1) (val (d64 C.c1))
    rw [abs_mul] at this
    have := mul_le_mul v2b R1' (abs_nonneg _) (by norm_num)
    linarith only [this, ‹|val v2 * val r1 + val (d64 C.c1)| ≤ _›, B1]
  have R2' : |val r2| ≤ 1 / 3 := (s2.abs_le hb2).2.trans (by norm_num)
  obtain ⟨g0, s0⟩ := lcr_fma m fv g2 f0 v2b R2' B0 (by norm_num)
  set p := ExecFloat.Binary.fma v2 r2 (d64 C.c0) m with hp
  have hb0 : |val v2 * val r2 + val (d64 C.c0)| ≤ 17 / 50 + 1 / 2 ^ 16 := by
    have := abs_add_le (val v2 * val r2) (val (d64 C.c0))
    rw [abs_mul] at this
    have := mul_le_mul v2b R2' (abs_nonneg _) (by norm_num)
    linarith only [this, ‹|val v2 * val r2 + val (d64 C.c0)| ≤ _›, B0]
  have E0 := s0.abs_le hb0
  have pb : |val p| ≤ 7 / 20 := E0.2.trans (by norm_num)
  set Pz := (q0 : ℝ) + z * (q1 + z * (q2 + z * q3)) with hPz
  have dp : |val p - Pz| ≤ 1 / 2 ^ 52 := by
    have zb : |z| ≤ 1 / 2 ^ 16 := by rwa [abs_of_nonneg z0]
    have t1 : |val r1 - (q2 + z * q3)| ≤ 1 / 2 ^ 50 := by
      have a := (s1.abs_le hb1).1
      have b : |val v2 * val (d64 C.c3) + val (d64 C.c2) - (q2 + z * q3)| ≤ 1 / 2 ^ 68 := by
        have e : val v2 * val (d64 C.c3) + val (d64 C.c2) - (q2 + z * q3) =
            (val v2 - z) * q3 := by rw [w3, w2]; ring
        rw [e, abs_mul]
        have := mul_le_mul (dv.trans (show z / 2 ^ 51 ≤ 1 / 2 ^ 67 by linarith only [z1])) b3
          (abs_nonneg _) (by norm_num)
        exact this.trans (by norm_num)
      have := abs_sub_le (val r1) (val v2 * val (d64 C.c3) + val (d64 C.c2)) (q2 + z * q3)
      linarith only [this, a, b]
    have t2 : |val r2 - (q1 + z * (q2 + z * q3))| ≤ 1 / 2 ^ 50 := by
      have a := (s2.abs_le hb2).1
      have b : |val v2 * val r1 + val (d64 C.c1) - (q1 + z * (q2 + z * q3))| ≤ 1 / 2 ^ 64 := by
        have e : val v2 * val r1 + val (d64 C.c1) - (q1 + z * (q2 + z * q3)) =
            (val v2 - z) * val r1 + z * (val r1 - (q2 + z * q3)) := by rw [w1]; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have x1 := mul_le_mul (dv.trans (show z / 2 ^ 51 ≤ 1 / 2 ^ 67 by linarith only [z1])) R1'
          (abs_nonneg _) (by norm_num)
        have x2 := mul_le_mul zb t1 (abs_nonneg _) (by norm_num)
        linarith only [x1, x2]
      have := abs_sub_le (val r2) (val v2 * val r1 + val (d64 C.c1)) (q1 + z * (q2 + z * q3))
      linarith only [this, a, b]
    have a := E0.1
    have b : |val v2 * val r2 + val (d64 C.c0) - Pz| ≤ 1 / 2 ^ 64 := by
      have e : val v2 * val r2 + val (d64 C.c0) - Pz =
          (val v2 - z) * val r2 + z * (val r2 - (q1 + z * (q2 + z * q3))) := by
        rw [w0, hPz]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have x1 := mul_le_mul (dv.trans (show z / 2 ^ 51 ≤ 1 / 2 ^ 67 by linarith only [z1])) R2'
        (abs_nonneg _) (by norm_num)
      have x2 := mul_le_mul zb t2 (abs_nonneg _) (by norm_num)
      linarith only [x1, x2]
    have := abs_sub_le (val p) (val v2 * val r2 + val (d64 C.c0)) Pz
    linarith only [this, a, b]
  have Pb : |Pz| ≤ 7 / 20 := by
    have a := abs_sub_abs_le_abs_sub Pz (val p)
    rw [abs_sub_comm] at a
    have b : |val p| ≤ 17 / 50 + 1 / 2 ^ 15 := E0.2.trans (by norm_num)
    linarith only [a, b, dp]
  -- `l`
  have hxp : |val x3 * val p| ≤ X * (71 / 200) := by
    rw [abs_mul]
    have := mul_le_mul x3b pb (abs_nonneg _) (by linarith only [X0])
    linarith only [this, X0]
  obtain ⟨fl, rl⟩ := lcr_mul m f3' g0 (hxp.trans (by linarith only [X1]))
  set l := ExecFloat.Binary.mul x3 p m with hl
  have El := rl.abs_le hxp
  have lb : |val l| ≤ X * (36 / 100) := by linarith only [El.2, X0]
  have dl : |val l - y ^ 3 * Pz| ≤ X / 2 ^ 49 := by
    have a : |val x3 * val p - y ^ 3 * Pz| ≤ X / 2 ^ 50 := by
      have e : val x3 * val p - y ^ 3 * Pz = (val x3 - y ^ 3) * val p + y ^ 3 * (val p - Pz) := by
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow, ← hX]
      have x1 := mul_le_mul d3' pb (abs_nonneg _) (by linarith only [X0])
      have x2 := mul_le_mul_of_nonneg_left dp (show 0 ≤ X by linarith only [X0])
      linarith only [x1, x2, X0]
    have := abs_sub_le (val l) (val x3 * val p) (y ^ 3 * Pz)
    linarith only [this, a, El.1, X0]
  -- `e`
  have fax : Fin64 (ExecFloat.Binary.abs x3) := abs_fin f3'
  have vax : val (ExecFloat.Binary.abs x3) = |val x3| := val_abs f3'
  have hxe : |val (ExecFloat.Binary.abs x3) * val (d64 wCraWid)| ≤ (X + X / 2 ^ 49) / 2 ^ 48 := by
    rw [vax, ww, abs_mul, abs_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 48)]
    linarith only [x3b]
  obtain ⟨fe, re⟩ := lcr_mul m fax fw (hxe.trans (by linarith only [X1]))
  set e := ExecFloat.Binary.mul (ExecFloat.Binary.abs x3) (d64 wCraWid) m with he
  have Ee := re.abs_le hxe
  have elo : X / 2 ^ 48 - X / 2 ^ 60 ≤ val e := by
    have a := (abs_le.1 (re.abs_le hxe).1).1
    rw [vax, ww] at a
    rw [vax, ww] at Ee
    linarith only [a, x3lo, x3b, X0]
  have eup : val e ≤ X / 2 ^ 47 := by
    have := (le_abs_self _).trans Ee.2
    linarith only [this, X0]
  have e0 : 0 ≤ val e := le_trans (by linarith only [X0]) elo
  have hfx := hf y h2
  have dY : |val x + val l - f y| ≤ X / 2 ^ 49 + X / 2 ^ 52 := by
    have a : |val x + val l - (y + y ^ 3 * Pz)| ≤ X / 2 ^ 49 := by
      rw [← hy, show y + val l - (y + y ^ 3 * Pz) = val l - y ^ 3 * Pz by ring]; exact dl
    have b : |y + y ^ 3 * Pz - f y| ≤ X / 2 ^ 52 := by
      rw [abs_sub_comm, hPz, hz, ← sq]; exact hfx
    have := abs_sub_le (val x + val l) (y + y ^ 3 * Pz) (f y)
    linarith only [this, a, b]
  have flo := hC.lo y h2
  have fhi := hC.hi y h2
  have eq : craOdd m C x = lcrTest m x l e := by
    unfold craOdd
    simp only [craOdd_abs]
    rfl
  rw [eq]
  refine lcrTest_spec m (δ := X / 2 ^ 49 + X / 2 ^ 52) hx fl fe dY e0
    (le_trans eup (by linarith only [X1])) (le_trans lb (by linarith only [X1]))
    (by rw [← hy]; exact h2.trans (by norm_num)) ?_ ?_ ?_
  · linarith only [lb, eup, elo, X0]
  · refine le_trans ?_ flo
    rw [show (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 by rw [zpow_neg, one_div]; rfl]
    have : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 41 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact this.trans (le_trans (by norm_num) (show 1 / 2 ^ 40 / 2 ≤ |y| / 2 by linarith only [h1]))
  · refine fhi.trans ?_
    rw [show (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 from zpow_natCast _ _]
    exact le_trans (show 2 * |y| ≤ 2 ^ 1 by linarith only [h2])
      (pow_le_pow_right₀ (by norm_num) (by norm_num))

end Mathri.Asinh.CrAny
