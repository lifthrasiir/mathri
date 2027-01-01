/-
The directed roundings of `mathri_exp2_cr` with FMA on `2^-55 ≤ |x| < 1021` by two stages in the caller's mode
(`quickDir`): the 512-entry kernel with a rounding test (`Mathri.Exp2.DirQuick`), and where that fails the
4096-entry one of `Mathri.Exp2.F64.CR.AnyInst.exp2AltDir`, whose value may be NaN.
-/
module

public import Mathri.Exp2.F64.AnyMode.QuickFn
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.CR.AnyInst
import Mathri.Exp2.F64.AnyMode.Deg4
import Mathri.Exp2.F64.AnyMode.Deg4Inst
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.Exp2.F64.AnyMode.Shift
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.F64.AnyMode.QuickInst

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp2.Deg4 Mathri.Exp2.DirQuick FloatLib.Floats
open Mathri.Exp2.F64.CR.AnyInst Mathri.Exp2.F64.CR.QuickData

/-- `(log 2)^i/i!` for `i` from 2. -/
def W : Words := ⟨0x3fcebfbdff82c58f, 0x3fac6b08d704a0c0, 0x3f83b2ab6fba4e77, 0x3f55d87fe78a6731⟩

/-- `log 2`. -/
def wC1 : Nat := 0x3fe62e42fefa39ef

private theorem coef : Coef5 W.wC2 W.wC3 W.wC4 W.wC5 (Real.log 2) := by
  have h2 := of_decodes (w := W.wC2) (q := 8655072057804175 / 36028797018963968) (by decide +kernel)
  have h3 := of_decodes (w := W.wC3) (q := 124984141550211 / 2251799813685248) (by decide +kernel)
  have h4 := of_decodes (w := W.wC4) (q := 5544473941134967 / 576460752303423488) (by decide +kernel)
  have h5 := of_decodes (w := W.wC5) (q := 6149018367977265 / 4611686018427387904) (by decide +kernel)
  obtain ⟨l1, l2⟩ := Deg4Inst.ln2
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

/-- The reduction. -/
private theorem red (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1021) :
    ∃ n : ℤ, -523264 ≤ n ∧ n ≤ 523263 ∧
      (ExecFloat.Binary.toNatBits (s2M m x) : ℤ) % 4503599627370496 = 2251799813685248 + n ∧
      Fin64 (r2M m x) ∧ |val (r2M m x) - (val x - n * (1 / 512))| ≤ 44 / 10 ^ 20 ∧
      |val x - n * (1 / 512)| ≤ 1 / 512 := by
  obtain ⟨fS, vS⟩ : Fin64 (d64 wSH43) ∧ val (d64 wSH43) = 13194139533312 := by
    have := of_decodes (w := wSH43) (q := 13194139533312) (by decide +kernel)
    exact_mod_cast this
  have e9 : (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 := by norm_num
  have big : (13195139533312 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (44 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have small : ∀ a : ℝ, |a| ≤ 13195139533312 → |a| ≤ 2 ^ (1023 : ℤ) := fun a h => h.trans big
  obtain ⟨fs, vs⟩ := addM_spec m hx fS (by
    rw [vS]
    refine small _ ((abs_add_le _ _).trans ?_)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 13194139533312)]
    linarith only [hxa])
  rw [vS] at vs
  obtain ⟨n, hn, -, -, hsn, hmod⟩ := shift_spec m (e := -9) (by norm_num) (by norm_num) (p := val x)
    (by rw [e9]; norm_num; linarith only [hxa]) fs (by rw [e9]; norm_num; exact vs)
  rw [e9] at hn hsn
  have hn' : |val x - n * (1 / 512)| ≤ 1 / 512 := by rwa [abs_sub_comm]
  obtain ⟨n1, n2⟩ : -523264 ≤ n ∧ n ≤ 523263 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hn
    obtain ⟨b1, b2⟩ := abs_lt.1 hxa
    constructor
    · have : (-523264 : ℝ) ≤ n := by linarith only [a1, b1]
      exact_mod_cast this
    · have : (n : ℝ) ≤ 523263 := by linarith only [a2, b2]
      exact_mod_cast this
  have ed : val (s2M m x) - val (d64 wSH43) = n * (1 / 512) := by
    rw [vS]; unfold s2M; rw [hsn]; ring
  obtain ⟨fd, vd⟩ := subM_exact m fs fS (by
      change |val (s2M m x) - _| ≤ _
      rw [ed]
      refine small _ ?_
      have := abs_le_of_sub hn; linarith only [this, hxa])
    (by
      change OnGrid (val (s2M m x) - _)
      rw [ed, ← e9]; exact onGrid_of_int n (-9) (by rw [abs_lt]; constructor <;> omega) (by norm_num))
  change val (ExecFloat.Binary.sub (s2M m x) (d64 wSH43) m) = val (s2M m x) - _ at vd
  rw [ed] at vd
  obtain ⟨fz, ez⟩ := subM_err m hx fd (by
    change |val x - val (ExecFloat.Binary.sub (s2M m x) (d64 wSH43) m)| ≤ _
    rw [vd]; exact small _ (hn'.trans (by norm_num)))
  change Fin64 (r2M m x) at fz
  change |val (r2M m x) - (val x - val (ExecFloat.Binary.sub (s2M m x) (d64 wSH43) m))| ≤
    2 * u * |val x - val (ExecFloat.Binary.sub (s2M m x) (d64 wSH43) m)| + 2 * η at ez
  rw [vd] at ez
  have ez' := weakM ez
  exact ⟨n, n1, n2, hmod, fz, by norm_num at ez' hn' ⊢; linarith only [ez', hn'], hn'⟩

/-- The two stages. -/
def quick : Fn1D := exp2Fn W wC1 T512 exp2AltDir.alt "exp2_cr_any_second" "mathri_exp2_cr_any"

/-- **NaN, or `2^x` rounded in the mode**, on finite `|x| < 1021`. -/
theorem quick_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1021)
    (hs : exp2AltDir.alt.runM m x = altNaN64 ∨ Mathri.F64.IsRound m ((2 : ℝ) ^ val x) (exp2AltDir.alt.runM m x)) :
    quick.runM m x = altNaN64 ∨ Mathri.F64.IsRound m ((2 : ℝ) ^ val x) (quick.runM m x) := by
  obtain ⟨l1, l2⟩ := Deg4Inst.ln2
  norm_num at l1 l2
  have h0 : 0 < Real.log 2 := by linarith only [l1]
  have h1 := of_decodes (w := wC1) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  push_cast at h1
  obtain ⟨n, n1, n2, hmod, fz, ez, hr⟩ := red m hx hxa
  obtain ⟨ft, ht⟩ := tr_le tabOK n1 n2 hmod
  have hc : |val (d64 wC1) - Real.log 2| ≤ 6 / 10 ^ 17 := by
    rw [h1.2, abs_le]; constructor <;> norm_num <;> linarith only [l1, l2]
  have hrl : |(val x - n * (1 / 512)) * Real.log 2| ≤ 1354 / 1000000 := by
    rw [abs_mul, abs_of_pos h0]
    have := mul_le_mul hr l2 h0.le (by norm_num)
    norm_num at this ⊢; linarith only [this]
  obtain ⟨fl, el⟩ := lin5 m fz h1.1 ft (by rw [h1.2]; norm_num [abs_le]) hrl (by
      have := mul_le_mul ez l2 h0.le (by norm_num)
      norm_num at this ⊢; linarith only [this]) (ez.trans (by norm_num)) (hc.trans (by norm_num)) h0
    (hr.trans (by norm_num)) ((mul_le_mul hr hc (abs_nonneg _) (by norm_num)).trans (by norm_num)) ht
  have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.exp (val x * Real.log 2) := by
    rw [← Mathri.Real.two_rpow_eq, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [(abs_lt.1 hxa).1])
  unfold quick
  rw [exp2Fn_runM]
  refine endM_spec (fun hc => ?_) hs
  have key := all5 m tabOK coef (by ring) n1 n2 hmod fz fl (ez.trans (by norm_num)) el
    (hrl.trans (by norm_num)) hlo rfl rfl hc
  rwa [← Mathri.Real.two_rpow_eq] at key

/-- `mathri_exp2_cr` in the directed modes on `2^-55 ≤ |x| < 1021`, in two stages. -/
def quickDir : AltDir64 :=
  { exp2AltDir with
    alt := quick
    anyMode := fun m hm x hx h1 h2 => by
      have hs := exp2AltDir.anyMode m hm x hx h1 h2
      change _ ∨ Mathri.F64.IsRound m ((Erased.mk fun x => (2 : ℝ) ^ x).out (val x)) _ at hs
      change _ ∨ Mathri.F64.IsRound m ((Erased.mk fun x => (2 : ℝ) ^ x).out (val x)) _
      rw [Erased.out_mk] at hs ⊢
      exact quick_spec m hx (any2CR_cond h2).2 hs
    -- the lanes, which run both sides of a branch, take the second stage alone
    spmd := some ⟨exp2AltDir.alt, exp2AltDir.anyMode⟩
    theorem_ := "Mathri.Exp2.F64.AnyMode.QuickInst.quickDir" }

end Mathri.Exp2.F64.AnyMode.QuickInst
