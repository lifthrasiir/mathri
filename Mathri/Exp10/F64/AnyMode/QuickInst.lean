/-
The directed roundings of `mathri_exp10_cr` with FMA on `2^-57 ≤ |x| < 307` by two stages in the caller's mode
(`quickDir`): the 512-entry kernel with a rounding test (`Mathri.Exp2.DirQuick`), and where that fails the
4096-entry one of `Mathri.Exp10.F64.CR.AnyInst.exp10AltDir`, whose value may be NaN.
-/
module

public import Mathri.Exp2.F64.AnyMode.QuickFn
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp10.F64.CR.AnyInst
import Mathri.Exp.F64.AnyMode.QuickRed
import Mathri.Exp10.F64.AnyMode.Deg4
import Mathri.Exp2.F64.AnyMode.Deg4
import Mathri.F64.Bits
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10.F64.AnyMode.QuickInst

open Mathri.IR Mathri.F64 Mathri.Exp10 Mathri.Exp2 Mathri.Exp2.Deg4 Mathri.Exp2.DirQuick FloatLib.Floats
open Mathri.Exp10.F64.CR.AnyInst Mathri.Exp2.F64.CR.QuickData
open Mathri.Exp10.F64.AnyMode.Deg4 (ln2 ln10 lam_near)

/-- `(log 10)^i/i!` for `i` from 2. -/
def W : Words := ⟨0x40053524c73cea69, 0x4000470591de2ca4, 0x3ff2bd7609fd98c4, 0x3fe1429ffd1d4d76⟩

/-- `log 10`. -/
def wC1 : Nat := 0x40026bb1bbb55516

private theorem coef : Coef5 W.wC2 W.wC3 W.wC4 W.wC5 (Real.log 10) := by
  have h2 := of_decodes (w := W.wC2) (q := 5969406588676713 / 2251799813685248) (by decide +kernel)
  have h3 := of_decodes (w := W.wC3) (q := 1145422218758953 / 562949953421312) (by decide +kernel)
  have h4 := of_decodes (w := W.wC4) (q := 1318716063049265 / 1125899906842624) (by decide +kernel)
  have h5 := of_decodes (w := W.wC5) (q := 2429164758935227 / 4503599627370496) (by decide +kernel)
  obtain ⟨l1, l2⟩ := ln10
  refine ⟨h2.1, h3.1, h4.1, h5.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show val (d64 W.wC2) = _ from h2.2]
    exact near_pow (by norm_num) (by norm_num) l1 l2 (by norm_num) (by norm_num) (by norm_num)
  · rw [show val (d64 W.wC3) = _ from h3.2]
    exact near_pow (by norm_num) (by norm_num) l1 l2 (by norm_num) (by norm_num) (by norm_num)
  · rw [show val (d64 W.wC4) = _ from h4.2]
    exact near_pow (by norm_num) (by norm_num) l1 l2 (by norm_num) (by norm_num) (by norm_num)
  · rw [show val (d64 W.wC5) = _ from h5.2]
    exact near_pow (by norm_num) (by norm_num) l1 l2 (by norm_num) (by norm_num) (by norm_num)
  · norm_num at l1 ⊢; linarith only [l1]
  · norm_num at l2 ⊢; linarith only [l2]

/-- The two stages. -/
def quick : Fn1D := exp10Fn W wC1 T512 exp10AltDir.alt "exp10_cr_any_second" "mathri_exp10_cr_any"

/-- **NaN, or `10^x` rounded in the mode**, on finite `|x| < 307`. -/
theorem quick_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 307)
    (hs : exp10AltDir.alt.runM m x = altNaN64 ∨
      Mathri.F64.IsRound m ((10 : ℝ) ^ val x) (exp10AltDir.alt.runM m x)) :
    quick.runM m x = altNaN64 ∨ Mathri.F64.IsRound m ((10 : ℝ) ^ val x) (quick.runM m x) := by
  obtain ⟨l1, l2⟩ := ln2
  obtain ⟨t1, t2⟩ := ln10
  norm_num at l1 l2 t1 t2
  have hi := of_decodes (w := wQInv10) (q := 7480317065143153 / 4398046511104) (by decide +kernel)
  have hh := of_decodes (w := wQL2H10) (q := 5422874305198591 / 9223372036854775808) (by decide +kernel)
  have hl := of_decodes (w := wQL2L10) (q := -(7278894375042337 / 2 ^ 120)) (by decide +kernel)
  have h1 := of_decodes (w := wC1) (q := 2592480341699211 / 1125899906842624) (by decide +kernel)
  push_cast at hi hh hl h1
  have h0 : 0 < Real.log 10 := by linarith only [t1]
  set Lam := Real.log 2 / Real.log 10 / 512 with hLam
  have hLl : Lam * Real.log 10 = Real.log 2 / 512 := by rw [hLam]; field_simp
  have b1 : |1 * Lam - (5422874305198591 / 9223372036854775808 - 7278894375042337 / 2 ^ 120)| ≤ 1 / 10 ^ 29 :=
    lam_near (by rw [abs_le]; constructor <;> norm_num <;> linarith only [l1, l2, t1, t2]) (by norm_num)
  have b2 : |7480317065143153 / 4398046511104 * Lam - 1| ≤ 1 / 10 ^ 12 :=
    lam_near (by rw [abs_le]; constructor <;> norm_num <;> linarith only [l1, l2, t1, t2]) (by norm_num)
  rw [one_mul] at b1
  obtain ⟨b3, b4⟩ := abs_le.1 b1
  norm_num at b3 b4
  obtain ⟨n, n1, n2, hmod, fz, ez, hr⟩ := red5 m (Lam := Lam) hx hi.1 hi.2 hh.1 hh.2 hl.1 hl.2 (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7480317065143153 / 4398046511104)]
      have := mul_le_mul_of_nonneg_right hxa.le (by norm_num : (0 : ℝ) ≤ 7480317065143153 / 4398046511104)
      norm_num at this ⊢; linarith only [this])
    (by linarith only [b3]) (by linarith only [b4]) (by
      rw [show val x * (7480317065143153 / 4398046511104) * Lam - val x =
        val x * (7480317065143153 / 4398046511104 * Lam - 1) by ring, abs_mul]
      exact (mul_le_mul hxa.le b2 (abs_nonneg _) (by norm_num)).trans (by norm_num))
    (by norm_num [abs_le])
    (by rw [abs_le]; constructor <;> norm_num <;> linarith only [b3, b4])
  obtain ⟨ft, ht⟩ := tr_le tabOK n1 n2 hmod
  have hc : |val (d64 wC1) - Real.log 10| ≤ 23 / 10 ^ 17 := by
    rw [h1.2, abs_le]; constructor <;> norm_num <;> linarith only [t1, t2]
  have hra : |val x - n * Lam| ≤ 589 / 1000000 := by
    norm_num at hr ⊢; linarith only [hr, b4]
  have hrl : |(val x - n * Lam) * Real.log 10| ≤ 1354 / 1000000 := by
    rw [abs_mul, abs_of_pos h0]
    have a := mul_le_mul_of_nonneg_right hr h0.le
    rw [add_mul, hLl] at a
    norm_num at a ⊢; linarith only [a, l2, t2]
  have ez' : |val (rM m wQInv10 wQL2H10 wQL2L10 x) - (val x - n * Lam)| * Real.log 10 ≤ 605 / 10 ^ 21 := by
    have a := mul_le_mul_of_nonneg_right ez h0.le
    have e : ((Lam + 2 / 10 ^ 8) * (1 / 2 ^ 51) + 1 / 10 ^ 23) * Real.log 10 =
        (Lam * Real.log 10 + 2 / 10 ^ 8 * Real.log 10) * (1 / 2 ^ 51) + 1 / 10 ^ 23 * Real.log 10 := by ring
    rw [e, hLl] at a
    norm_num at a ⊢; linarith only [a, l2, t2]
  have ez1 : |val (rM m wQInv10 wQL2H10 wQL2L10 x) - (val x - n * Lam)| ≤ 1 / 10 ^ 18 := by
    norm_num at ez ⊢; linarith only [ez, b4]
  obtain ⟨fl, el⟩ := lin5 m fz h1.1 ft (by rw [h1.2]; norm_num [abs_le]) hrl ez' ez1 (hc.trans (by norm_num)) h0
    (hra.trans (by norm_num)) ((mul_le_mul hra hc (abs_nonneg _) (by norm_num)).trans (by norm_num)) ht
  have h10 : Real.exp (val x * Real.log 10) = (10 : ℝ) ^ val x := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.exp (val x * Real.log 10) := by
    obtain ⟨g1, g2⟩ := log2_10_mem
    rw [h10, exp10_eq_two_rpow, ← Real.rpow_intCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h := (abs_lt.1 hxa).1
    have : -(307 : ℝ) * (Real.log 10 / Real.log 2) < val x * (Real.log 10 / Real.log 2) :=
      mul_lt_mul_of_pos_right h (by linarith only [g1])
    push_cast; linarith only [this, g2]
  unfold quick
  rw [exp10Fn_runM]
  refine endM_spec (fun hc => ?_) hs
  have key := all5 m tabOK coef hLl n1 n2 hmod fz fl ez1 el (hrl.trans (by norm_num)) hlo rfl rfl hc
  rwa [h10] at key

/-- `mathri_exp10_cr` in the directed modes on `2^-57 ≤ |x| < 307`, in two stages. -/
def quickDir : AltDir64 :=
  { exp10AltDir with
    alt := quick
    anyMode := fun m hm x hx h1 h2 => by
      have hs := exp10AltDir.anyMode m hm x hx h1 h2
      change _ ∨ Mathri.F64.IsRound m ((Erased.mk fun x => (10 : ℝ) ^ x).out (val x)) _ at hs
      change _ ∨ Mathri.F64.IsRound m ((Erased.mk fun x => (10 : ℝ) ^ x).out (val x)) _
      rw [Erased.out_mk] at hs ⊢
      exact quick_spec m hx (any10CR_cond h2).2 hs
    -- the lanes, which run both sides of a branch, take the second stage alone
    spmd := some ⟨exp10AltDir.alt, exp10AltDir.anyMode⟩
    theorem_ := "Mathri.Exp10.F64.AnyMode.QuickInst.quickDir" }

end Mathri.Exp10.F64.AnyMode.QuickInst
