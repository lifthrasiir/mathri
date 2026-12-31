/-
The fast path of the directed roundings of `mathri_exp_cr` without FMA (`altDir`): the FMA-free kernel
(`Mathri.Exp.acKerNf`) and the rounding test in the caller's mode on every `x ≠ 0` with `|x| < 708`, one
step off `1` below `2^-56` (`Mathri.Exp2.NoFmaAlt.altFn`); beyond, overflow from `710` up, underflow from `-745` down, and NaN
between (`Mathri.Exp2.NoFmaEnds.widen`).
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.QuickDir
public import Mathri.Exp2.F64.AnyMode.NoFma.Ends
public import Mathri.Exp.F64.AnyMode.NoFma.KerFn
public import Mathri.Exp.F64.CR.AnyInst
import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
import Mathri.F64.Word
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp.F64.AnyMode.NoFma.Dir

open Mathri.Exp Mathri.IR Mathri.F64 Mathri.Exp2.NoFmaAlt Mathri.Exp2.NoFmaEnds FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What the kernel gives at `|x| < 708`. -/
theorem kerAt (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 708) :
    KerAt (acKerNf m x) (Real.exp (val x * 1)) := by
  obtain ⟨ie, -, hie2, hsc, fth, ffl, h1, h2, hfl, hv⟩ := Mathri.Exp.acKerNf_spec m hx hxa
  refine ⟨ie, (2 : ℝ) ^ (val x / Real.log 2 - ie), hie2, hsc, fth, ffl, h1, h2, hfl,
    hv.trans (by linarith only [h1]), ?_, ?_⟩
  · rw [mul_one, Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast, ← Mathri.Real.two_rpow_add]
    congr 1; ring
  · have h2m : (2 : ℝ) ^ (-1022 : ℤ) = Real.exp (-1022 * Real.log 2) := by
      rw [Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast]
      congr 1; field_simp; norm_num
    rw [h2m, mul_one]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_two_gt_d9
    linarith only [(abs_lt.1 hxa).1, this]

private theorem wordT : wordAbs 0x3c70000000000000 = 1 / 2 ^ 56 := by unfold wordAbs; norm_num

/-- The kernel's program of `mathri_exp_cr` on `x ≠ 0` with `|x| < 708`. -/
def nearDir : AltDir64 where
  func := "exp"
  F := .mk Real.exp
  alt := altFn acKerNfIR 0x3c70000000000000#64 "mathri_exp_cr_any"
  -- only `0` (exact) is left to the cold path
  lo := 1#64
  bound := wAnyCR
  anyMode := fun m hm x _ hl hc => by
    obtain ⟨hf, hxa⟩ := Mathri.Exp.F64.CR.AnyInst.anyCR_cond hc
    have hx0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := by
      intro h0
      exact hl (by unfold alt64Cond; rw [word64_abs_toNat, h0]; decide)
    have hk : Computes acKerNf acKerNfIR := fun m pool _ x ρ => acKerNfIR_evalM m pool x ρ
    have h := altFn_isRound hk (T := 0x3c70000000000000#64) (lam := 1) one_pos (by decide)
      (by
        rw [show (0x3c70000000000000#64 : BitVec 64).toNat = 0x3c70000000000000 from rfl, wordT]
        norm_num)
      "mathri_exp_cr_any" hm hf hx0 (kerAt m hf hxa)
    rw [Erased.out_mk]
    rwa [mul_one] at h
  theorem_ := "Mathri.Exp.F64.AnyMode.NoFma.Dir.altDir"

/-- The ends: overflow from `710` up, underflow from `-745` down. -/
def ends : Ends :=
  ⟨0x4086300000000000#64, 0x4087480000000000#64, 0x7fe0000000000000#64, 0x0010000000000000#64, 0#64⟩

private theorem wordP : wordAbs 0x4086300000000000 = 710 := by unfold wordAbs; norm_num

private theorem wordN : wordAbs 0x4087480000000000 = 745 := by unfold wordAbs; norm_num

/-- `mathri_exp_cr` in the directed modes on every finite `x ≠ 0`. -/
def altDir : AltDir64 :=
  widen nearDir ends (fun m hm x hx bx hbx hp ht => by
    have h := (side hx hbx (show 2 ^ 52 ≤ ends.tp.toNat by decide)
      (show wordAbs ends.tp.toNat = 710 from wordP) ht).1 hp
    change F64.IsRound m ((Erased.mk Real.exp).out (val x)) _
    rw [Erased.out_mk, endVal_pos ends m hp (by simp [ends])]
    refine isRound_over hm bx (two_pow_le_exp ?_)
    have := Real.log_two_lt_d9
    push_cast; linarith only [this, h]) (fun m hm x hx bx hbx hp ht => by
    have h := (side hx hbx (show 2 ^ 52 ≤ ends.tn.toNat by decide)
      (show wordAbs ends.tn.toNat = 745 from wordN) ht).2 hp
    change F64.IsRound m ((Erased.mk Real.exp).out (val x)) _
    rw [Erased.out_mk, endVal_neg ends m hp (s := 0#64) (by simp [ends]), BitVec.or_zero]
    refine isRound_under hm bx (Real.exp_pos _) ?_
    have := Real.log_two_lt_d9
    have e := exp_neg_lt (t := -val x) (by linarith only [this, h])
    rwa [neg_neg] at e)

/-- One range test before the FMA-free kernel, with the small and large ends out of line. -/
def fastDir : AltDir64 :=
  Mathri.Exp2.QuickDir.quick altDir 0x3c70000000000000#64 wAnyCR ends acKerNfIR
    "mathri_exp_cr_any" "Mathri.Exp.F64.AnyMode.NoFma.Dir.fastDir"
    (by decide) (by decide) (by decide) rfl rfl rfl none (by simp)

/-- The same outer arms around the FMA kernel. -/
def fastDirFma : AltDir64 :=
  Mathri.Exp2.QuickDir.quick altDir 0x3c70000000000000#64 wAnyCR ends acKerNfIR
    "mathri_exp_cr_any" "Mathri.Exp.F64.AnyMode.NoFma.Dir.fastDirFma"
    (by decide) (by decide) (by decide) rfl rfl rfl
    (some Mathri.Exp.F64.CR.AnyInst.expAltDir) (by
      intro a h
      cases h
      exact ⟨rfl, rfl, rfl, rfl⟩)

end Mathri.Exp.F64.AnyMode.NoFma.Dir
