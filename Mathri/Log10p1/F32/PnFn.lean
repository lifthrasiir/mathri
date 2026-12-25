/-
The binary32 `log10p1f_pN` as MathriIR programs: the fast path of `log1pf_pN`
(`Mathri.Log1p.F32.PnFn`, natural logarithm), times `C = RN(1/ln 10)`, where its test holds, and
a faithful program elsewhere:

    if 2^-24 ≤ |x| < 2^23 and -1 < x               the test of log1pf_pN
      RN(fast(x)·C)                                fast: the fast path of log1pf_pN
    else
      slow(x)                                      log10p1f_p0
-/
module

public import Mathri.Log1p.F32.PnFn
public import Mathri.Log1p.F32.PnHorn2

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F32 Mathri.Log2 Mathri.Log1p FloatLib.Floats

/-- `C = RN(1/ln 10)` in binary32. -/
def wInvLn10 : Nat := 0x3ede5bd9

/-! ## The Lean model -/

/-- The whole function: `fast` times `C` where the test of `log1pf_pN` holds, `slow` elsewhere. -/
def l10p1_32F (fast slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if l1p32Test x = 1#32 then fast x * d32 wInvLn10 else slow x

/-! ## The programs -/

private theorem hornIR_eval {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lp32HornIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lp32Horn f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := hornIR_eval f ρ (c' :: cs)
    simp only [lp32HornIR, lp32Horn, Exp.evalP, Env.get, ih]

private theorem hornnIR_eval {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lpn32HornIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lpn32Horn f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := hornnIR_eval f ρ (c' :: cs)
    simp only [lpn32HornIR, lpn32Horn, Exp.evalP, Env.get, ih]

private theorem fastIR_eval (P : LP32Words) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (l1p32FastIR P).eval (.cons x ρ) = l1p32Fast P x := by
  unfold Exp.eval l1p32FastIR l1p32RedIR
  simp only [Exp.evalP, Env.get, hornIR_eval]
  rfl

private theorem fastnIR_eval (P : LP32Words) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (l1pn32FastIR P).eval (.cons x ρ) = l1pn32Fast P x := by
  unfold Exp.eval l1pn32FastIR l1p32RedIR
  simp only [Exp.evalP, Env.get, hornnIR_eval]
  rfl

/-- `mathri_log10p1f_pN` with FMA, around the program `slow` of the other inputs. -/
def l10p1_32Fn (P : LP32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite l1p32TestIR (.mul (l1p32FastIR P) (.f32 wInvLn10)) slow⟩

/-- `mathri_log10p1f_pN` without FMA, around the program `slow` of the other inputs. -/
def l10p1n32Fn (P : LP32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite l1p32TestIR (.mul (l1pn32FastIR P) (.f32 wInvLn10)) slow⟩

theorem l10p1_32Fn_run (P : LP32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (l10p1_32Fn P slow name).run x = l10p1_32F (l1p32Fast P) slowF x := by
  have h0 := hs x
  have h1 := fastIR_eval P x (.nil)
  unfold Exp.eval at h0 h1
  unfold l10p1_32Fn Fn1.run Exp.eval l10p1_32F l1p32Test l1p32TestIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem l10p1n32Fn_run (P : LP32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (l10p1n32Fn P slow name).run x = l10p1_32F (l1pn32Fast P) slowF x := by
  have h0 := hs x
  have h1 := fastnIR_eval P x (.nil)
  unfold Exp.eval at h0 h1
  unfold l10p1n32Fn Fn1.run Exp.eval l10p1_32F l1p32Test l1p32TestIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

/-- `mathri_log10p1f_pN_h2`, on the fast path of `log1pf_pN_h2` (`Mathri.Log1p.F32.PnHorn2`). -/
def l10p1_32H2Fn (nf : Bool) (P : LP32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite l1p32TestIR (.mul (l1p32H2FastIR nf P) (.f32 wInvLn10)) slow⟩

theorem l10p1_32H2Fn_run (nf : Bool) (P : LP32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (l10p1_32H2Fn nf P slow name).run x = l10p1_32F (l1p32H2Fast nf P) slowF x := by
  have h0 := hs x
  have h1 := l1p32H2FastIR_eval nf P x (.nil)
  unfold Exp.eval at h0 h1
  unfold l10p1_32H2Fn Fn1.run Exp.eval l10p1_32F l1p32Test l1p32TestIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

end Mathri.Log10p1
