/-
The fast path of the binary32 `exp2f_p20`, on `|x| < 125`, by Schraudolph's trick (`Mathri.Exp2.e2sWord`):

    t = fma(x, 256, 1.5·2^23)             1.5·2^23 + N, N = round(256·x)       (`Mathri.Exp2.schRedF_spec`)
    y = ofBits((bits(t) << 15) + 0x3f7a8000)                                   2^(N/256 - 11/256) read off the word

with no polynomial and no scaling by a power of two: `y` is within `1/16` of `2^x`, relatively, so within
`2^20` ulp. Without FMA the sum is `(x·256) + 1.5·2^23`, with the same value (`256·x` is exact);
`nf` selects it. Outside `|x| < 125` the program is the faithful `exp2f_p0` as for `exp2f_p16`
(`Mathri.Exp2.e2gLFn`).
-/
module

public import Mathri.Exp2.F32.PnFn
public import Mathri.Exp2.F32.SchWord
public import Mathri.Exp2.F32.SchRed

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `t = x·a + 1.5·2^23` with the multiplier `a`: one FMA, or with `nf` a product and a sum. -/
def e2sT (nf : Bool) (a x : Binary32) : Binary32 :=
  if nf then x * a + Mathri.Pi.c15 else ExecFloat.Binary.fma x a Mathri.Pi.c15

/-- The fast path of Schraudolph's trick on the multiplier `a`. -/
def e2sFast (nf : Bool) (a x : Binary32) : Binary32 := e2sWord (e2sT nf a x)

/-- `t` as a program on `x` (variable 0), the multiplier being the word `wa`. -/
def e2sTIR (nf : Bool) (wa : Nat) : Exp [.f32] .f32 :=
  if nf then .add (.mul (v# 0) (.f32 wa)) (.f32 0x4b400000)
  else .fma (v# 0) (.f32 wa) (.f32 0x4b400000)

/-- The fast path as a program on `x` (variable 0). -/
def e2sFastIR (nf : Bool) (wa : Nat) : Exp [.f32] .f32 :=
  .ofBits (.iadd (.shl (.bits (e2sTIR nf wa)) 15) (.word wSchC))

theorem e2sFastIR_eval (nf : Bool) (wa : Nat) (x : Binary32) :
    (e2sFastIR nf wa).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      e2sFast nf (ExecFloat.Binary.ofNatBits wa) x := by
  unfold e2sFastIR e2sTIR e2sFast e2sT e2sWord
  cases nf <;> simp only [Exp.evalP, Env.get, Bool.false_eq_true, ite_true, ite_false] <;> rfl

private theorem a256_dec : Fin32 (ExecFloat.Binary.ofNatBits 0x43800000 : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits 0x43800000 : Binary32) = 256 := by
  have h := Mathri.F32.of_decodes (w := 0x43800000) (q := 256) (by decide +kernel)
  push_cast at h; exact h

/-- **The fast path of `exp2f_p20`**: within `1/16` of `2^x` on `|x| < 125`, with or without FMA. -/
theorem e2sFast_exp2 (nf : Bool) {x : Binary32} (hx : Fin32 x) (h : |val x| < 125) :
    Fin32 (e2sFast nf (ExecFloat.Binary.ofNatBits 0x43800000) x) ∧
      |val (e2sFast nf (ExecFloat.Binary.ofNatBits 0x43800000) x) - (2 : ℝ) ^ val x| ≤
        1 / 16 * (2 : ℝ) ^ val x := by
  obtain ⟨haf, hav⟩ := a256_dec
  have hX : |val x * 256| ≤ 32200 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 256)]
    linarith only [h]
  unfold e2sFast e2sT
  cases nf
  · obtain ⟨N, hN, htf, htv, hNX⟩ := schRedF_spec hx haf hav hX
    simp only [Bool.false_eq_true, ite_false]
    exact e2sWord_spec htf (hN.trans (by norm_num)) htv (by
      rw [abs_le] at hNX ⊢; constructor <;> linarith only [hNX.1, hNX.2])
  · obtain ⟨N, hN, htf, htv, hNX⟩ := schRedN_spec hx haf hav hX
    simp only [ite_true]
    exact e2sWord_spec htf (hN.trans (by norm_num)) htv (by
      rw [abs_le] at hNX ⊢; constructor <;> linarith only [hNX.1, hNX.2])

/-- **`exp2f_p20`**: within `2^20` ulp, with or without FMA. -/
theorem e2sFn_spec {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5) (nf : Bool)
    (name : String) : Exp2Spec32 (e2gLFn W (e2sFastIR nf 0x43800000) name).run 20 :=
  e2gLFn_spec hI (F := e2sFast nf (ExecFloat.Binary.ofNatBits 0x43800000))
    (e2sFastIR_eval nf 0x43800000) name (by norm_num) (ε := 1 / 16) (by norm_num)
    (fun _ hx h => e2sFast_exp2 nf hx h)

end Mathri.Exp2
