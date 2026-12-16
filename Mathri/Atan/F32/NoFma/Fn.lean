/-
The FMA-free binary32 `atan` programs of round-to-nearest, around a polynomial `pIR`: the shell
`atanfIRN` around the kernel `atNKIR`, rounded to binary32 by the hardware's conversion (`.rnd`).
`atanfFnN_spec`: with the polynomial of `AtPolyOK` and `1/2 + 2^25·c ≤ 2^p`, `c` the kernel's bound
of `Mathri.Atan.atNK_spec`, the program is within `2^p` ulp in round-to-nearest. In the other modes
the registry runs another program (`MATHRI_RM_ALT`).
-/
module

public import Mathri.Atan.F32.NoFma.AtKer
public import Mathri.Atan.F32.NoFma.Shell
import Mathri.F32.LastRnd

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)

/-- `atanf` without FMA around the polynomial `pIR`. -/
def atanfFnN (pIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64) (name : String) : Fn1 :=
  ⟨name, atanfIRN (atNKIR pIR) .rnd⟩

theorem atanfFnN_run {pIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) {Γ : List Ty} (s : Binary64) (ρ : Env Γ),
      pIR.evalP pool (.cons s ρ) = pe s) (name : String) (x : Binary32) :
    (atanfFnN pIR name).run x = atanfGW F64.rndF (atNK pe) x := by
  unfold Fn1.run atanfFnN atanfIRN
  simp only [Exp.eval, Exp.evalP, Env.get, atNKIR_eval _ (hp _), decide_eq_true_eq]
  rfl

/-- **An FMA-free `atanf` is within `2^p` ulp** in round-to-nearest. -/
theorem atanfFnN_spec {pIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) {Γ : List Ty} (s : Binary64) (ρ : Env Γ),
      pIR.evalP pool (.cons s ρ) = pe s) (name : String)
    {l : List ℚ} {EP MP L ε C c : ℝ} {p : ℤ}
    (h : AtPolyOK pe l EP MP L ε) (hMP : MP + EP ≤ 1) (hL0 : 0 ≤ L) (hL : L ≤ 2 ^ 9)
    (hε : 0 ≤ ε)
    (hC : ((1 * (MP + EP) / 2 ^ 53 + 1 * EP) * (1 + 1 / 2 ^ 53) + 1 * MP / 2 ^ 53) *
        (1 + 1 / 2 ^ 53) + (1 + 1 * MP) / 2 ^ 53 ≤ C) (hC0 : 0 ≤ C)
    (hc : 3 / 2 * (ε + C + L / 2 ^ 53 + 1 / 2 ^ 58) + 1 / 2 ^ 49 ≤ c) (hc4 : c ≤ 1 / 4)
    (hp0 : 0 ≤ p) (hpc : 1 / 2 + 2 ^ 25 * c ≤ 2 ^ p) :
    AtanSpec32 (atanfFnN pIR name).run p := by
  rw [show (atanfFnN pIR name).run = atanfGW F64.rndF (atNK pe) from funext (atanfFnN_run hp name)]
  have hc0 : 0 ≤ c := by
    have : 0 ≤ L / 2 ^ 53 := div_nonneg hL0 (by norm_num)
    linarith only [hc, hε, hC0, this]
  exact atanfGW_spec F32.rndF_near hc0 (by linarith only [hc4]) hp0 hpc
    fun x hx h12 => atNK_spec h hMP hL0 hL hε hC hC0 hc hc4 hx h12

end Mathri.Atan
