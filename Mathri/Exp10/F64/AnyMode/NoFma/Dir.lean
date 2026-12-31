/-
The fast path of the directed roundings of `mathri_exp10_cr` without FMA (`altDir`): the FMA-free kernel
(`Mathri.Exp10.a10KerNf`) and the rounding test in the caller's mode on every `x ≠ 0` with `|x| < 307`, one
step off `1` below `2^-58` (`Mathri.Exp2.NoFmaAlt.altFn`); beyond, overflow from `309` up, underflow from `-324` down, and NaN
between (`Mathri.Exp2.NoFmaEnds.widen`).
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.QuickDir
public import Mathri.Exp2.F64.AnyMode.NoFma.Ends
public import Mathri.Exp10.F64.AnyMode.NoFma.KerFn
public import Mathri.Exp10.F64.CR.AnyInst
import Mathri.Exp10.F64.AnyMode.NoFma.KerSpec
import Mathri.F64.Word
import Mathri.Real.Exp
import Mathri.Real.Exp2
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10.F64.AnyMode.NoFma.Dir

open Mathri.Exp10 Mathri.IR Mathri.F64 Mathri.Exp2.NoFmaAlt Mathri.Exp2.NoFmaEnds FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What the kernel gives at `|x| < 307`. -/
theorem kerAt (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 307) :
    KerAt (a10KerNf m x) (Real.exp (val x * (Real.log 10))) := by
  obtain ⟨ie, -, hie2, hsc, fth, ffl, h1, h2, hfl, hv⟩ := a10KerNf_spec m hx hxa
  have hF : Real.exp (val x * Real.log 10) = (10 : ℝ) ^ val x := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [hF]
  obtain ⟨g1, g2⟩ := log2_10_mem
  refine ⟨ie, (2 : ℝ) ^ (val x * (Real.log 10 / Real.log 2) - ie), hie2, hsc, fth, ffl, h1, h2,
    hfl, hv, ?_, ?_⟩
  · rw [← Real.rpow_intCast, ← Mathri.Real.two_rpow_add, exp10_eq_two_rpow]; congr 1; ring
  · rw [exp10_eq_two_rpow, ← Real.rpow_intCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h := (abs_lt.1 hxa).1
    have : -(307 : ℝ) * (Real.log 10 / Real.log 2) < val x * (Real.log 10 / Real.log 2) :=
      mul_lt_mul_of_pos_right h (by linarith only [g1])
    push_cast; linarith only [this, g2]

private theorem wordT : wordAbs 0x3c50000000000000 = 1 / 2 ^ 58 := by unfold wordAbs; norm_num

/-- The kernel's program of `mathri_exp10_cr` on `x ≠ 0` with `|x| < 307`. -/
def nearDir : AltDir64 where
  func := "exp10"
  F := .mk (fun x => (10 : ℝ) ^ x)
  alt := altFn a10KerNfIR 0x3c50000000000000#64 "mathri_exp10_cr_any"
  -- only `0` (exact) is left to the cold path
  lo := 1#64
  bound := wAny10CR
  anyMode := fun m hm x _ hl hc => by
    obtain ⟨hf, hxa⟩ := Mathri.Exp10.F64.CR.AnyInst.any10CR_cond hc
    have hx0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := by
      intro h0
      exact hl (by unfold alt64Cond; rw [word64_abs_toNat, h0]; decide)
    have hk : Computes a10KerNf a10KerNfIR := fun m pool _ x ρ => a10KerNfIR_evalM m pool x ρ
    have h := altFn_isRound hk (T := 0x3c50000000000000#64) (lam := (Real.log 10)) log10_pos (by decide)
      (by
        rw [show (0x3c50000000000000#64 : BitVec 64).toNat = 0x3c50000000000000 from rfl, wordT]
        have h1 := ln10_mem.2
        have h2 : (ln10Hi : ℝ) ≤ 4 := by unfold ln10Hi; norm_num
        linarith only [h1, h2])
      "mathri_exp10_cr_any" hm hf hx0 (kerAt m hf hxa)
    rw [Erased.out_mk]
    rwa [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)] at h
  theorem_ := "Mathri.Exp10.F64.AnyMode.NoFma.Dir.altDir"

/-- The ends: overflow from `309` up, underflow from `-324` down. -/
def ends : Ends :=
  ⟨0x4073500000000000#64, 0x4074400000000000#64, 0x7fe0000000000000#64, 0x0010000000000000#64, 0#64⟩

private theorem wordP : wordAbs 0x4073500000000000 = 309 := by unfold wordAbs; norm_num

private theorem wordN : wordAbs 0x4074400000000000 = 324 := by unfold wordAbs; norm_num

/-- `mathri_exp10_cr` in the directed modes on every finite `x ≠ 0`. -/
def altDir : AltDir64 :=
  widen nearDir ends (fun m hm x hx bx hbx hp ht => by
    have h := (side hx hbx (show 2 ^ 52 ≤ ends.tp.toNat by decide)
      (show wordAbs ends.tp.toNat = 309 from wordP) ht).1 hp
    change F64.IsRound m ((Erased.mk (fun x => (10 : ℝ) ^ x)).out (val x)) _
    rw [Erased.out_mk, endVal_pos ends m hp (by simp [ends])]
    refine isRound_over hm bx (le_trans (show (2 : ℝ) ^ 1024 ≤ 10 ^ 309 by norm_num) ?_)
    rw [show (10 : ℝ) ^ 309 = (10 : ℝ) ^ ((309 : ℕ) : ℝ) from (Real.rpow_natCast _ _).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact h)) (fun m hm x hx bx hbx hp ht => by
    have h := (side hx hbx (show 2 ^ 52 ≤ ends.tn.toNat by decide)
      (show wordAbs ends.tn.toNat = 324 from wordN) ht).2 hp
    change F64.IsRound m ((Erased.mk (fun x => (10 : ℝ) ^ x)).out (val x)) _
    rw [Erased.out_mk, endVal_neg ends m hp (s := 0#64) (by simp [ends]), BitVec.or_zero]
    refine isRound_under hm bx (Real.rpow_pos_of_pos (by norm_num) _) ?_
    have h1 : (10 : ℝ) ^ val x ≤ 10 ^ ((-324 : ℤ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [h])
    rw [Real.rpow_intCast] at h1
    exact h1.trans_lt (by norm_num))

/-- One range test before the FMA-free kernel, with the small and large ends out of line. -/
def fastDir : AltDir64 :=
  Mathri.Exp2.QuickDir.quick altDir 0x3c50000000000000#64 wAny10CR ends a10KerNfIR
    "mathri_exp10_cr_any" "Mathri.Exp10.F64.AnyMode.NoFma.Dir.fastDir"
    (by decide) (by decide) (by decide) rfl rfl rfl none (by simp)

/-- The same outer arms around the FMA kernel. -/
def fastDirFma : AltDir64 :=
  Mathri.Exp2.QuickDir.quick altDir 0x3c50000000000000#64 wAny10CR ends a10KerNfIR
    "mathri_exp10_cr_any" "Mathri.Exp10.F64.AnyMode.NoFma.Dir.fastDirFma"
    (by decide) (by decide) (by decide) rfl rfl rfl
    (some Mathri.Exp10.F64.CR.AnyInst.exp10AltDir) (by
      intro a h
      cases h
      exact ⟨rfl, rfl, rfl, rfl⟩)

end Mathri.Exp10.F64.AnyMode.NoFma.Dir
