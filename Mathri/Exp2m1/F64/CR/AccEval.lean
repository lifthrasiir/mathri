/-
The accurate paths of the correctly rounded binary64 `2^x - 1` (`Mathri.Exp2m1.accTF` …) on the word
of `x`: each is the word its straight-line program's model gives, under the program's range
conditions.
-/
module

public import Mathri.Exp2m1.F64.CR.LinIR
import Mathri.Atan.F64.CR.LinAtan

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 FloatLib.Floats
open Mathri.Atan (arcS arcE arcOut prog_eval)
open Mathri.Expm1 (emAccPW emAccNW emLinIR)

set_option maxRecDepth 20000

/-- **`exp2m1_accurate`** on the word `W` of `x`. -/
theorem accPF_eval {D : A64Data} (hD : A64LinOK D = true) {W : BitVec 64}
    (hE : 967 ≤ W.toNat / 2 ^ 52 % 2048) (hE' : W.toNat / 2 ^ 52 % 2048 ≤ 1033)
    (hok : E2POK D (a64Red W.toNat)) :
    accPF D W = ExecFloat.Binary.ofNatBits (emAccPW D (a64Red W.toNat)) := by
  unfold accPF accPCall
  rw [call_top]
  exact prog_eval _ _ (word_cons_zero .nil W) (Nat.mod_lt _ (by norm_num)) fun xb => by
    rw [show ow W.toNat = W by simp [ow]]
    exact gE2P_spec _ hD (fun ρ₀ xb => gRedY_spec ρ₀ hE hE') hok

/-- **`exp2m1_accurate_neg`** on the word `W` of `x`. -/
theorem accNF_eval {D : A64Data} (hD : A64LinOK D = true) {W : BitVec 64}
    (hE : 967 ≤ W.toNat / 2 ^ 52 % 2048) (hE' : W.toNat / 2 ^ 52 % 2048 ≤ 1033)
    (hok : E2NOK D (a64Red W.toNat)) :
    accNF D W = ExecFloat.Binary.ofNatBits (emAccNW D (a64Red W.toNat)) := by
  unfold accNF accNCall
  rw [call_top]
  exact prog_eval _ _ (word_cons_zero .nil W) (Mathri.Atan.arcOut_lt hok.v1 hok.v2 _) fun xb => by
    rw [show ow W.toNat = W by simp [ow]]
    exact gE2N_spec _ hD (fun ρ₀ xb => gRedY_spec ρ₀ hE hE') hok

/-- **`exp2m1_accurate_small`** on the word `w` of `x`. -/
theorem accSF_eval {w : ℕ} (hok : E2SOK w) :
    accSF (ow w) = ExecFloat.Binary.ofNatBits (e2AccSW w) := by
  unfold accSF accSCall
  rw [call_top]
  have hw := ow_toNat hok.lt
  have hlt := Mathri.Atan.arcOut_lt hok.v1 hok.v2 (arcS w)
  by_cases hs : arcS w = true
  · have hlt' : ¬ w < 2 ^ 63 := by simpa [arcS] using hs
    have e : accSIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow w) .nil) =
        (emLinIR gE2SN [.u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow w) .nil) := by
      simp only [accSIR, Exp.evalP, Env.get, hw]
      split_ifs with h
      · exact absurd h (by simpa using hlt')
      · rfl
    rw [e]
    exact prog_eval _ _ (word_cons_zero .nil (ow w)) hlt fun xb => by
      rw [hw]; have := gE2S_spec (Γ₀ := [.u64]) (.cons (ow w) .nil) (xb := xb) hok
      rw [hs] at this; exact this
  · have hlt' : w < 2 ^ 63 := by simpa [arcS] using hs
    have e : accSIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow w) .nil) =
        (emLinIR gE2SP [.u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow w) .nil) := by
      simp only [accSIR, Exp.evalP, Env.get, hw]
      split_ifs with h
      · rfl
      · exact absurd (by simpa using hlt') h
    rw [e]
    exact prog_eval _ _ (word_cons_zero .nil (ow w)) hlt fun xb => by
      rw [hw]; have := gE2S_spec (Γ₀ := [.u64]) (.cons (ow w) .nil) (xb := xb) hok
      rw [Bool.eq_false_iff.2 hs] at this; exact this

private theorem let1 {g : ℕ → Gen ℕ} (ax W : BitVec 64) :
    (accTBr g).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (Env.cons (t := .u64) ax (.cons W .nil)) =
      (emLinIR g [.u64, .u64, .u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons W (.cons ax (.cons W .nil))) := rfl

private theorem tprog {g : ℕ → Gen ℕ} {ax : BitVec 64} {w v : ℕ} (hw : w < 2 ^ 64) (hv : v < 2 ^ 64)
    (hg : ∀ {Γ₀ : List Ty} (ρ₀ : Env Γ₀) xb, Spec ρ₀ (g xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow v))) :
    (accTBr g).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (Env.cons (t := .u64) ax (.cons (ow w) .nil)) = ExecFloat.Binary.ofNatBits v := by
  rw [let1]
  refine prog_eval _ _ (word_cons_zero _ (ow w)) hv fun xb => ?_
  rw [ow_toNat hw]
  exact hg (Env.cons (t := .u64) (ow w) (Env.cons (t := .u64) ax (Env.cons (t := .u64) (ow w) .nil))) xb

private theorem accTIR_eval (W : BitVec 64) :
    accTIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons W .nil) =
      let ax := W &&& 0x7fffffffffffffff#64
      let ρ := Env.cons (t := .u64) ax (.cons W .nil)
      if decide (ax.toNat < wT0.toNat) then (accTBr gT0).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ
      else if decide (ax.toNat < wT1.toNat) then
        (accTBr gT1).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ
      else if decide (W.toNat < (0x8000000000000000#64).toNat) then
        (accTBr gT2P).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ
      else (accTBr gT2N).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ := by
  unfold accTIR
  repeat rw [Exp.evalP]
  rfl

private theorem ax_eq {w : ℕ} (hw : w < 2 ^ 64) :
    (ow w &&& 0x7fffffffffffffff#64).toNat = w % 2 ^ 63 := by
  rw [BitVec.toNat_and, ow_toNat hw]
  exact Nat.and_two_pow_sub_one_eq_mod w 63

/-- **`exp2m1_accurate_tiny`** on the word `w` of `x`, `|x| < 2^-1021`. -/
theorem accTF_eval0 {w : ℕ} (hw : w < 2 ^ 64) (ha : w % 2 ^ 63 < 2 ^ 53) :
    accTF (ow w) = ExecFloat.Binary.ofNatBits (tw0 w) := by
  unfold accTF accTCall
  rw [call_top]
  rw [accTIR_eval]; dsimp only; rw [ite_eq_left (by rw [decide_eq_true_eq, ax_eq hw]; exact ha)]
  exact tprog hw (tw0_lt w) fun ρ₀ _ => gT0_spec ρ₀ hw

/-- **`exp2m1_accurate_tiny`**, `2^-1021 ≤ |x| < 2^-128`. -/
theorem accTF_eval1 {w : ℕ} (hok : TOutOK w (tV0 w)) (ha0 : 2 ^ 53 ≤ w % 2 ^ 63)
    (ha1 : w % 2 ^ 63 < 0x37f0000000000000) :
    accTF (ow w) = ExecFloat.Binary.ofNatBits (tw1 w) := by
  have hw := hok.lt
  unfold accTF accTCall
  rw [call_top]
  rw [accTIR_eval]; dsimp only; rw [ite_eq_right (by rw [decide_eq_true_eq, ax_eq hw]; exact Nat.not_lt.2 ha0),
    ite_eq_left (by rw [decide_eq_true_eq, ax_eq hw]; exact ha1)]
  exact tprog hw (lt_of_le_of_lt (Nat.sub_le _ _) (Mathri.Atan.arcOut_lt hok.v1 hok.v2 _))
    fun ρ₀ _ => gT1_spec ρ₀ hok

/-- **`exp2m1_accurate_tiny`**, `2^-128 ≤ |x| < 2^-53`. -/
theorem accTF_eval2 {w : ℕ} (hok : T2OK w) (ha0 : 0x37f0000000000000 ≤ w % 2 ^ 63) :
    accTF (ow w) = ExecFloat.Binary.ofNatBits (tw2 w) := by
  have hw := hok.out.lt
  have hlt : tw2 w < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.sub_le _ _) (Mathri.Atan.arcOut_lt hok.out.v1 hok.out.v2 (arcS w))
  unfold accTF accTCall
  rw [call_top]
  rw [accTIR_eval]; dsimp only; rw [ite_eq_right (by rw [decide_eq_true_eq, ax_eq hw]; rw [show wT0.toNat = 2 ^ 53 from rfl]; omega),
    ite_eq_right (by rw [decide_eq_true_eq, ax_eq hw]; rw [show wT1.toNat = 0x37f0000000000000 from rfl]; omega)]
  by_cases hs : arcS w = true
  · have hlt' : ¬ w < 2 ^ 63 := by simpa [arcS] using hs
    rw [ite_eq_right (by rw [decide_eq_true_eq, ow_toNat hw]; simpa using hlt')]
    exact tprog hw hlt fun ρ₀ _ => gT2N_spec ρ₀ hok hs
  · have hlt' : w < 2 ^ 63 := by simpa [arcS] using hs
    rw [ite_eq_left (by rw [decide_eq_true_eq, ow_toNat hw]; simpa using hlt')]
    exact tprog hw hlt fun ρ₀ _ => gT2P_spec ρ₀ hok (Bool.eq_false_iff.2 hs)

end Mathri.Exp2m1
