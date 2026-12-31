/-
The fast path of the directed roundings of `mathri_exp2_cr` without FMA (`altDir`): the FMA-free kernel
(`Mathri.Exp2.a2KerNf`) and the rounding test in the caller's mode on every `x ≠ 0` with `|x| < 1021`, one
step off `1` below `2^-56` (`Mathri.Exp2.NoFmaAlt.altFn`); beyond, overflow from `1024` up, underflow from `-1075` down, and NaN
between (`Mathri.Exp2.NoFmaEnds.widen`).
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.QuickDir
public import Mathri.Exp2.F64.AnyMode.NoFma.Ends
public import Mathri.Exp2.F64.AnyMode.NoFma.KerFn
public import Mathri.Exp2.F64.CR.AnyInst
import Mathri.Exp2.F64.AnyMode.NoFma.KerSpec
import Mathri.F64.Word
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.F64.AnyMode.NoFma.Dir

open Mathri.Exp2 Mathri.IR Mathri.F64 Mathri.Exp2.NoFmaAlt Mathri.Exp2.NoFmaEnds FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What the kernel gives at `|x| < 1021`. -/
theorem kerAt (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1021) :
    KerAt (a2KerNf m x) (Real.exp (val x * (Real.log 2))) := by
  obtain ⟨ie, -, hie2, hsc, fth, ffl, h1, h2, hfl, hv⟩ := a2KerNf_spec m hx hxa
  have hF : Real.exp (val x * Real.log 2) = (2 : ℝ) ^ val x := by
    rw [← Mathri.Real.two_rpow_eq]
  rw [hF]
  refine ⟨ie, (2 : ℝ) ^ (val x - ie), hie2, hsc, fth, ffl, h1, h2, hfl, hv, ?_, ?_⟩
  · rw [← Real.rpow_intCast, ← Mathri.Real.two_rpow_add]; congr 1; ring
  · rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by push_cast; linarith only [(abs_lt.1 hxa).1])

private theorem wordT : wordAbs 0x3c70000000000000 = 1 / 2 ^ 56 := by unfold wordAbs; norm_num

/-- The kernel's program of `mathri_exp2_cr` on `x ≠ 0` with `|x| < 1021`. -/
def nearDir : AltDir64 where
  func := "exp2"
  F := .mk (fun x => (2 : ℝ) ^ x)
  alt := altFn a2KerNfIR 0x3c70000000000000#64 "mathri_exp2_cr_any"
  -- only `0` (exact) is left to the cold path
  lo := 1#64
  bound := wAny2CR
  anyMode := fun m hm x _ hl hc => by
    obtain ⟨hf, hxa⟩ := Mathri.Exp2.F64.CR.AnyInst.any2CR_cond hc
    have hx0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := by
      intro h0
      exact hl (by unfold alt64Cond; rw [word64_abs_toNat, h0]; decide)
    have hk : Computes a2KerNf a2KerNfIR := fun m pool _ x ρ => a2KerNfIR_evalM m pool x ρ
    have h := altFn_isRound hk (T := 0x3c70000000000000#64) (lam := (Real.log 2)) Mathri.Real.log2_pos (by decide)
      (by
        rw [show (0x3c70000000000000#64 : BitVec 64).toNat = 0x3c70000000000000 from rfl, wordT]
        have := Real.log_two_lt_d9; linarith only [this])
      "mathri_exp2_cr_any" hm hf hx0 (kerAt m hf hxa)
    rw [Erased.out_mk]
    rwa [← Mathri.Real.two_rpow_eq] at h
  theorem_ := "Mathri.Exp2.F64.AnyMode.NoFma.Dir.altDir"

/-- The ends: overflow from `1024` up, underflow from `-1075` down. -/
def ends : Ends :=
  ⟨0x4090000000000000#64, 0x4090cc0000000000#64, 0x7fe0000000000000#64, 0x0010000000000000#64, 0#64⟩

private theorem wordP : wordAbs 0x4090000000000000 = 1024 := by unfold wordAbs; norm_num

private theorem wordN : wordAbs 0x4090cc0000000000 = 1075 := by unfold wordAbs; norm_num

/-- `mathri_exp2_cr` in the directed modes on every finite `x ≠ 0`. -/
def altDir : AltDir64 :=
  widen nearDir ends (fun m hm x hx bx hbx hp ht => by
    have h := (side hx hbx (show 2 ^ 52 ≤ ends.tp.toNat by decide)
      (show wordAbs ends.tp.toNat = 1024 from wordP) ht).1 hp
    change F64.IsRound m ((Erased.mk (fun x => (2 : ℝ) ^ x)).out (val x)) _
    rw [Erased.out_mk, endVal_pos ends m hp (by simp [ends])]
    refine isRound_over hm bx ?_
    rw [show (2 : ℝ) ^ 1024 = (2 : ℝ) ^ ((1024 : ℕ) : ℝ) from (Real.rpow_natCast _ _).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact h)) (fun m hm x hx bx hbx hp ht => by
    have h := (side hx hbx (show 2 ^ 52 ≤ ends.tn.toNat by decide)
      (show wordAbs ends.tn.toNat = 1075 from wordN) ht).2 hp
    change F64.IsRound m ((Erased.mk (fun x => (2 : ℝ) ^ x)).out (val x)) _
    rw [Erased.out_mk, endVal_neg ends m hp (s := 0#64) (by simp [ends]), BitVec.or_zero]
    refine isRound_under hm bx (Real.rpow_pos_of_pos (by norm_num) _) ?_
    rw [show (2 : ℝ) ^ (-1074 : ℤ) = (2 : ℝ) ^ ((-1074 : ℤ) : ℝ) from (Real.rpow_intCast _ _).symm]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith only [h]))

/-- One range test before the FMA-free kernel, with the small and large ends out of line. -/
def fastDir : AltDir64 :=
  Mathri.Exp2.QuickDir.quick altDir 0x3c70000000000000#64 wAny2CR ends a2KerNfIR
    "mathri_exp2_cr_any" "Mathri.Exp2.F64.AnyMode.NoFma.Dir.fastDir"
    (by decide) (by decide) (by decide) rfl rfl rfl none (by simp)

/-- The same outer arms around the FMA kernel. -/
def fastDirFma : AltDir64 :=
  Mathri.Exp2.QuickDir.quick altDir 0x3c70000000000000#64 wAny2CR ends a2KerNfIR
    "mathri_exp2_cr_any" "Mathri.Exp2.F64.AnyMode.NoFma.Dir.fastDirFma"
    (by decide) (by decide) (by decide) rfl rfl rfl
    (some Mathri.Exp2.F64.CR.AnyInst.exp2AltDir) (by
      intro a h
      cases h
      exact ⟨rfl, rfl, rfl, rfl⟩)

end Mathri.Exp2.F64.AnyMode.NoFma.Dir
