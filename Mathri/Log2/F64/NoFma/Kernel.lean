/-
log2's kernel without FMA (`l64dKer`): the body of `Mathri.Log2.l64BodyP` with Dekker's products
(`Mathri.F64.dkP`) in place of its three FMAs. Dekker's product is exact where the kernel needs
it (`l64dTP`: factors at most `8`, a product at most `4`, zero or with both factors at least
`2^-60`), so the kernel keeps the bound of the kernel with FMA, `37·2^-69` (`l64dMain_ok`). The
FMA-free `cr` (`Mathri.Log2.F64.CR.NoFma`) and the FMA-free powers (`Mathri.Pow.F64.Ops`) and `log2_in` run it;
`l64KerN` chooses between the two kernels.
-/
module

public import Mathri.Log2.F64.Spec
public import Mathri.F64.TwoProd
import Mathri.Log2.F64.Core

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- log2's kernel with Dekker's products in place of its three FMAs. -/
def l64dKer (W : L64Words) : Binary64 → Binary64 → Binary64 × Binary64 :=
  l64KerB (l64BodyP dkP W) W

/-- Dekker's product is exact where log2's kernel needs it. -/
theorem l64dTP : L64TP dkP := by
  intro a b fa fb ha hb hab h0
  have h8 : ∀ {v : ℝ}, |v| ≤ 8 → |v| < 2 ^ (65 : ℤ) := fun h => h.trans_lt (by norm_num)
  rcases h0 with h0 | ⟨ha0, hb0⟩
  · obtain ⟨f1, f2, v, vp⟩ := dkP_zero fa fb (h8 ha) (h8 hb) (mul_eq_zero.1 h0)
    exact ⟨f1, f2, by rw [v, vp, h0, sub_zero]⟩
  · have e60 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 60 := by norm_num
    have e500 : (8 : ℝ) ≤ 2 ^ (500 : ℤ) := by norm_num
    obtain ⟨f1, f2, v⟩ := dkP_spec fa fb (e60.trans ha0) (ha.trans e500) (e60.trans hb0)
      (hb.trans e500) (hab.trans (by norm_num))
    exact ⟨f1, f2, v⟩

/-- **The kernel without FMA keeps the bound of the kernel with FMA.** -/
theorem l64dMain_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : L64MainOK (l64dKer W) := by
  intro x hx hpos
  obtain ⟨g1, g2, e1, e2, e3⟩ := l64MainB_spec (by norm_num) (by norm_num)
    (l64BodyP_ok (P := dkP) hI l64dTP) hI.tab hx hpos
  have hy := abs_nonneg (Real.logb 2 (val x))
  exact ⟨g1, g2, e1.trans (mul_le_mul_of_nonneg_right (by norm_num) hy),
    e2.trans (mul_le_mul_of_nonneg_right (by norm_num) hy), e3⟩

/-- The kernel without FMA as a program, on `[x, a, …]`. -/
def l64dKerIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  l64KerIRP (fun a b p => dkPCall a b p) W

theorem l64dKerIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (x a : Binary64)
    (ρ : Env Γ) :
    (l64dKerIR W).evalP pool (.cons x (.cons a ρ)) = ((l64dKer W x a).1, (l64dKer W x a).2, ()) :=
  l64KerIRP_eval _ dkP (fun a b p ρ => dkPCall_eval a b p pool ρ) W x a ρ

/-- log2's kernel: with FMA (`false`), or with Dekker's products (`true`). -/
def l64KerN : Bool → L64Words → Binary64 → Binary64 → Binary64 × Binary64
  | false => l64Ker
  | true => l64dKer

/-- **Either kernel keeps `37·2^-69`.** -/
theorem l64KerN_main (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : L64MainOK (l64KerN nf W) := by
  cases nf
  · exact fun hx hpos => l64Main_spec hI hx hpos
  · exact l64dMain_ok hI

/-- Either kernel as a program, on `[x, a, …]`. -/
def l64KerNIR (nf : Bool) (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  match nf with
  | false => l64KerIR W
  | true => l64dKerIR W

theorem l64KerNIR_eval (nf : Bool) (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (x a : Binary64) (ρ : Env Γ) :
    (l64KerNIR nf W).evalP pool (.cons x (.cons a ρ)) =
      ((l64KerN nf W x a).1, (l64KerN nf W x a).2, ()) := by
  cases nf
  · exact l64KerIR_eval W pool x a ρ
  · exact l64dKerIR_eval W pool x a ρ

end Mathri.Log2
