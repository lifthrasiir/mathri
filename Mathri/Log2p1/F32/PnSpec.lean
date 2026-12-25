/-
The binary32 `log2p1f_pN`: the program of `log1pf_pN` (`Mathri.Log1p.F32.PnFn`) in base 2, against
the promise of `log2p1f` (`Log2p1Spec32`), with no axiom. The fast path is base-generic
(`Mathri.Log1p.l1p32Fast_spec`, `l1pn32Fast_spec`); this module holds the shell: the fast path where
the test holds and the faithful `slow` (`log2p1f_p0`) elsewhere, which owns every special input.
-/
module

public import Mathri.Log1p.F32.PnFn
public import Mathri.Log1p.F32.PnHorn2
public import Mathri.Log1p.F32.PnKernel
public import Mathri.Log2p1.Spec
import Mathri.Log1p.F32.PnCore
import Mathri.Log1p.F32.PnSpec
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F32 FloatLib.Floats Mathri.Log1p
open Mathri.Log2 (LP32Words baseL)

/-- **`log2p1f_pN`**: the fast path where the test holds, within `2^N` ulp, and the faithful
`slow` elsewhere: `Log2p1Spec32`. -/
theorem l2p1_32F_spec {fast slow : Binary32 → Binary32} {N : ℕ}
    (hf : ∀ x : Binary32, Fin32 x → 1 / 2 ^ 24 ≤ |val x| → |val x| < 2 ^ 23 → -1 < val x →
      Fin32 (fast x) ∧
        |val (fast x) - log2p1R (val x)| ≤ 2 ^ (N : ℤ) * ulp (log2p1R (val x)))
    (hs : Log2p1Spec32 slow 0) : Log2p1Spec32 (l1p32F fast slow) N := by
  have hslow : ∀ x, ¬ l1p32Test x = 1#32 → l1p32F fast slow x = slow x := fun x h => by
    unfold l1p32F; rw [ite_eq_right h]
  obtain ⟨hs1, hz, hm1, hlt, hnan, hinf, hninf⟩ := hs
  refine ⟨fun x hx h1 h0 => ?_, fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_,
    fun x h => ?_, ?_, ?_⟩
  · by_cases ht : l1p32Test x = 1#32
    · obtain ⟨-, hlo, hhi, -⟩ := l1p32_dom ht
      unfold l1p32F; rw [ite_eq_left ht]
      exact hf x hx hlo hhi h1
    · rw [hslow x ht]
      exact F32.close_mono (hs1 x hx h1 h0) (by omega)
  · rw [hslow x (fun ht => by
      obtain ⟨-, hlo, -, -⟩ := l1p32_dom ht
      rw [h0, abs_zero] at hlo; norm_num at hlo)]
    exact hz x hx h0
  · rw [hslow x (fun ht => by
      obtain ⟨-, -, -, h⟩ := l1p32_dom ht
      linarith only [h, h1])]
    exact hm1 x hx h1
  · rw [hslow x (fun ht => by
      obtain ⟨-, -, -, h⟩ := l1p32_dom ht
      linarith only [h, h1])]
    exact hlt x hx h1
  · rw [hslow x (fun ht => nan_not_fin h (l1p32_dom ht).1)]
    exact hnan x h
  · rw [hslow _ (by rw [l1p32Test_iff]; decide)]; exact hinf
  · rw [hslow _ (by rw [l1p32Test_iff]; decide)]; exact hninf

/-- `log_2(1 + x)` is `log(1 + x)/L` at `L = log 2`. -/
private theorem baseL_two (y : ℝ) : Real.log (1 + y) / baseL true = log2p1R y := by
  rw [Log2.baseL_true, log2p1R, Real.logb]

/-- **`log2p1f_pN` with FMA** as a program, around a faithful `f0` (`log2p1f_p0`). -/
theorem l2p1_32Fn_spec {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst true P ch cs φ N) {f0 : Mathri.IR.Fn1} (hs : Log2p1Spec32 f0.run 0)
    (name : String) : Log2p1Spec32 (l1p32Fn P f0.body name).run N := by
  rw [show (l1p32Fn P f0.body name).run = l1p32F (l1p32Fast P) f0.run from
    funext (l1p32Fn_run P (fun _ => rfl) name)]
  refine l2p1_32F_spec (fun x hx hlo hhi h1 => ?_) hs
  have := l1p32Fast_spec hI hx hlo hhi h1
  rwa [baseL_two] at this

/-- **`log2p1f_pN` without FMA** as a program, around a faithful `f0`. -/
theorem l2p1n32Fn_spec {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst true P ch cs φ N) {f0 : Mathri.IR.Fn1} (hs : Log2p1Spec32 f0.run 0)
    (name : String) : Log2p1Spec32 (l1pn32Fn P f0.body name).run N := by
  rw [show (l1pn32Fn P f0.body name).run = l1p32F (l1pn32Fast P) f0.run from
    funext (l1pn32Fn_run P (fun _ => rfl) name)]
  refine l2p1_32F_spec (fun x hx hlo hhi h1 => ?_) hs
  have := l1pn32Fast_spec hI hx hlo hhi h1
  rwa [baseL_two] at this

/-- **`log2p1f_pN_h2`** (`Mathri.Log1p.F32.PnHorn2`) as a program, around a faithful `f0`. -/
theorem l2p1_32H2Fn_spec (nf : Bool) {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst true P ch cs φ N) (hE : horn2OK cs = true) {f0 : Mathri.IR.Fn1}
    (hs : Log2p1Spec32 f0.run 0) (name : String) :
    Log2p1Spec32 (l1p32H2Fn nf P f0.body name).run N := by
  rw [show (l1p32H2Fn nf P f0.body name).run = l1p32F (l1p32H2Fast nf P) f0.run from
    funext (l1p32H2Fn_run nf P (fun _ => rfl) name)]
  refine l2p1_32F_spec (fun x hx hlo hhi h1 => ?_) hs
  have := l1p32H2Fast_spec nf hI hE hx hlo hhi h1
  rwa [baseL_two] at this

end Mathri.Log2p1
