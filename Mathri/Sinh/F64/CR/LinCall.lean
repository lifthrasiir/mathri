/-
The accurate path of the correctly rounded binary64 `cosh` in MathriIR: the word program `gChAcc`
on the word on top of the context (`chAccIR`), printed as the cold C function `cosh_accurate`
(`chAccCall`), with its value (`chAccCall_eval`).
-/
import Mathri.Sinh.F64.CR.LinAcc

namespace Mathri.Sinh

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.Log2 (ow ow_toNat)

/-- The accurate path on the input word `inp 0`. -/
def gChAccX (I : ℕ) (D : A64Data) : Gen ℕ := do
  let x ← Gen.emit (.inp 0)
  gChAcc I D x

/-- The accurate path as MathriIR, on the word on top of the context. -/
def chAccIR (I : ℕ) (D : A64Data) (Γ : List Ty) : Exp Γ .f64 :=
  compile (fun Γ' m => .ofBits64 (ref Γ' m (gChAccX I D 0).2)) Γ 0 (gChAccX I D 0).1

/-- What the word program needs of the word `W` of `a`, from the analysis. -/
structure ChAccOK (I : ℕ) (D : A64Data) (W : ℕ) : Prop where
  w : W < 2 ^ 63
  e1 : 967 ≤ W / 2 ^ 52 % 2048
  e2 : W / 2 ^ 52 % 2048 ≤ 1032
  yp : ae64Red I W < 2 ^ 140
  yn : ae64Red I (W + 2 ^ 63) < 2 ^ 140
  p1 : 1 ≤ ae64Red I W / 2 ^ 128
  t : chT D (ae64Red I W) (ae64Red I (W + 2 ^ 63)) < 2 ^ 129
  ie1 : 973 ≤ chIE (ae64Red I W) (chT D (ae64Red I W) (ae64Red I (W + 2 ^ 63)))
  ie2 : chIE (ae64Red I W) (chT D (ae64Red I W) (ae64Red I (W + 2 ^ 63))) ≤ 3071

theorem chAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {I : ℕ} {D : A64Data} (hI : AE64Inst I)
    (hD : A64LinOK D = true) {Γ : List Ty} (ρ : Env Γ) {W : ℕ} (hw : ρ.word 0 = ow W)
    (hok : ChAccOK I D W) :
    (chAccIR I D Γ).evalP pool ρ =
      ExecFloat.Binary.ofNatBits (chAccW D (ae64Red I W) (ae64Red I (W + 2 ^ 63))) := by
  have hS : Spec ρ (gChAccX I D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (chAccW D (ae64Red I W) (ae64Red I (W + 2 ^ 63)))) ∧
        chAccW D (ae64Red I W) (ae64Red I (W + 2 ^ 63)) < 2 ^ 64) := by
    unfold gChAccX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := ow W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gChAcc_spec ρ hI hD hok.w hok.e1 hok.e2 hok.yp hok.yn hok.p1 hok.t hok.ie1 hok.ie2)
      (fun vs hv => hxb.mono hv) fun _ _ _ h => h
  unfold chAccIR
  generalize hG : gChAccX I D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  refine compile_spec pool ρ (fun Γ' m => .ofBits64 (ref Γ' m G.2))
    (· = ExecFloat.Binary.ofNatBits (chAccW D (ae64Red I W) (ae64Red I (W + 2 ^ 63)))) G.1 Γ 0 ρ []
    (rel_nil ρ) fun Γ' m' ρ' hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [ref_eval pool hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

set_option compiler.extract_closed false in
/-- The accurate path as the cold C function `cosh_accurate` on the word on top of the context. -/
def chAccCall (I : ℕ) (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "cosh_accurate" .cold (chAccIR I D [.u64]) (.tcons (.var .zero) .tnil)

/-- **The accurate path in MathriIR**, on the word `W` of `a`. -/
theorem chAccCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {I : ℕ} {D : A64Data} (hI : AE64Inst I)
    (hD : A64LinOK D = true) {Γ : List Ty} (ρ : Env Γ) {W : ℕ} (hok : ChAccOK I D W) :
    (chAccCall I D Γ).evalP pool (.cons (ow W) ρ) =
      ExecFloat.Binary.ofNatBits (chAccW D (ae64Red I W) (ae64Red I (W + 2 ^ 63))) := by
  rw [chAccCall, call_top]
  exact chAccIR_eval _ hI hD _ (word_cons_zero .nil (ow W)) hok

end Mathri.Sinh
