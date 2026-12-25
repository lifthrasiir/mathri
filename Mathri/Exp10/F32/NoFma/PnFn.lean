/-
The fast path of the binary32 `exp10f_p6` and `exp10f_p16` without FMA as a MathriIR term
(`Mathri.Exp10.F32.NoFma.PnRed`), in the shell `Mathri.Exp10.e10pLIR`, and its promise: within
`2^N` ulp for a kernel within `εk` of `10^r` with `εk + 2^-24 ≤ 2^(N-24)`.
-/
module

public import Mathri.Exp10.F32.NoFma.PnRed
public import Mathri.Exp10.F32.PnFn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F32 Mathri.Exp2 FloatLib.Floats

/-- The fast path without FMA on `x` (variable 0), with the kernel `ker` on `r` (variable 0). -/
def e10pFastNIR {Γ : List Ty} (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) :
    Exp (.f32 :: Γ) .f32 :=
  -- t: context [t, x]
  .note (.rem "Reduction: 10^x = 2^n * 10^r.") <|
  .note (.rem "Adding 1.5*2^23 leaves the integer n in the low bits of t.") <|
  .let_ "t" (.add (.mul (v# 0) (.f32 0x40549a78)) (.f32 0x4b400000))
  -- n: context [n, t, x]
  (.let_ "n" (.sub (v# 0) (.f32 0x4b400000))
  -- r: context [r, n, t, x]
  (.note (.rem "r = x - n*log10(2), in two parts (no FMA).") <|
    .let_ "r" (.sub (.sub (v# 2) (.mul (v# 0) (.f32 0x3e9a2000))) (.mul (v# 0) (.f32 0x369a84fc)))
    (.note (.rem "The result is kernel(r) * 2^n, the power added to the exponent field.") <|
      .mul ker (.ofBits (.shl (.iadd (.bits (v# 2)) (.word wK)) 23)))))

theorem e10pFastNIR_run {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) (x : Binary32) :
    (⟨name, e10pFastNIR ker⟩ : Fn1).run x = e10pFastN K x := by
  unfold Fn1.run Exp.eval e10pFastNIR
  simp only [Exp.evalP, Env.get, hker]
  rfl

/-- **The fast path without FMA within `2^N` ulp**, from the kernel's relative error `εk ≤ 2^-8`
on `|r| ≤ 0.15052`, with `εk + 2^-24 ≤ 2^(N-24)`. -/
theorem e10pFastNIR_spec {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) {N : ℤ} {εk : ℝ} (hε0 : 0 ≤ εk) (hε8 : εk ≤ 1 / 2 ^ 8)
    (hε : εk + 1 / 2 ^ 24 ≤ 2 ^ N * 2 ^ (-24 : ℤ))
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 3763 / 25000 →
      Fin32 (K r) ∧ |val (K r) - (10 : ℝ) ^ val r| ≤ εk * (10 : ℝ) ^ val r)
    (x : Binary32) (hx : Fin32 x) (h : |val x| < 75 / 2) :
    Fin32 ((⟨name, e10pFastNIR ker⟩ : Fn1).run x) ∧
      |val ((⟨name, e10pFastNIR ker⟩ : Fn1).run x) - (10 : ℝ) ^ val x| ≤
        2 ^ N * ulp ((10 : ℝ) ^ val x) := by
  rw [e10pFastNIR_run hker]
  obtain ⟨hf, hb⟩ := e10pFastN_spec hε0 hε8 hK hx h
  exact ⟨hf, rel_ulp (Real.rpow_pos_of_pos (by norm_num) _) hε hb⟩

end Mathri.Exp10
