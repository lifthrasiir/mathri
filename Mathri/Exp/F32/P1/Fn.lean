/-
The binary32 `expf_p1` as a MathriIR program, and its promise: within 2 ulp.

    if (bits(x) & 0x7fffffff) < 0x42ae0000     -- |x| < 87, also excludes NaN and ±∞
      the fast path of `Mathri.Exp.F32.P1.Red`: p(r)·2^n, in binary32, the kernel `p` an
      expression in `r` (`Mathri.Exp2.estrinIR`: Estrin's scheme)
    else
      the faithful `expf_p0` (`Mathri.Exp.F32.Fn`), on the same `x`

On `|x| ≥ 87` and the special inputs the result is the faithful function's, which keeps the ends
of `ExpSpecEnds32` and is within 1 ulp. On `|x| < 87` the fast path is within `εk + 0.347·2^-24`
of `e^x`, relatively, `εk` the kernel's relative error; when that is at most `2^-23`, it is within
2 ulp (`ep1Fn_spec`).
-/
module

public import Mathri.Exp.F32.P1.Red
public import Mathri.Exp.F32.Spec
public import Mathri.Exp2.F32.P1.Fn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F32 Mathri.Kernel Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean model -/

/-- The whole function: the fast path on the kernel `K` below `87` in magnitude, the faithful
function of `E` otherwise. -/
def ep1F (E : EfWords) (K : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x42ae0000#32).toNat then epFast K x
  else efF E [] x

/-! ## The program -/

/-- The fast path on `x` (variable 0), with the kernel `ker` on `r` (variable 0). -/
def epFastIR {Γ : List Ty} (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) : Exp (.f32 :: Γ) .f32 :=
  -- t: context [t, x]
  .note (.rem "Reduction: e^x = 2^n * e^r.") <|
  .note (.rem "Adding 1.5*2^23 leaves the integer n in the low bits of t.") <|
  .let_ "t" (.fma (v# 0) (.f32 0x3fb8aa3b) (.f32 0x4b400000))
  -- n: context [n, t, x]
  (.let_ "n" (.sub (v# 0) (.f32 0x4b400000))
  -- r: context [r, n, t, x]
  (.note (.rem "r = x - n*log(2) by two FMAs, log(2) in two parts.") <|
    .let_ "r" (.fma (v# 0) (.f32 0x3102e308)
      (.fma (v# 0) (.f32 0xbf317218) (v# 2)))
    (.note (.rem "The result is kernel(r) * 2^n, the power added to the exponent field.") <|
      .mul ker
      (.ofBits (.shl (.iadd (.bits (v# 2)) (.word wK)) 23)))))

/-- The whole program. -/
def ep1IR (E : EfWords) (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) : Exp [.f32] .f32 :=
  .note (.rem "Fast path for |x| < 87; else (also NaN, inf) the faithful program.") <|
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x42ae0000#32))
    (epFastIR ker) (e2IRG wHiE32 wLoE32 (efKerIR E) [] .empty)

/-- The function an instance names. -/
def ep1Fn (E : EfWords) (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (name : String) : Fn1 :=
  ⟨name, ep1IR E ker⟩

private theorem ep1Fn_run (E : EfWords) {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32}
    {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) (x : Binary32) :
    (ep1Fn E ker name).run x = ep1F E K x := by
  have h0 := e2IRG_eval wHiE32 wLoE32 (efKerIR_eval E) [] .empty x
  unfold Exp.eval at h0
  unfold ep1Fn Fn1.run Exp.eval ep1IR epFastIR
  simp only [Exp.evalP, Env.get, hker, decide_eq_true_eq, h0]
  rfl

/-! ## The test on the word -/

/-- Below the word of `87`, `x` is finite and `|x| < 87`. -/
private theorem ep1_cond {x : Binary32}
    (h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x42ae0000#32).toNat) : Fin32 x ∧ |val x| < 87 := by
  obtain ⟨hf, hv⟩ := abs_lt_of_word (M := 11403264) (by norm_num) (by norm_num) (h.trans_eq rfl)
  exact ⟨hf, hv.trans_eq (by norm_num)⟩

/-! ## The promise -/

/-- **Within 2 ulp**, from the kernel's relative error `εk` on `|r| ≤ 0.3466`, with
`εk + 0.347·2^-24 ≤ 2^-23`, with no axiom. -/
theorem ep1Fn_spec {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32}
    {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) {εk : ℝ} (hε0 : 0 ≤ εk) (hε : εk + 347 / 1000 / 2 ^ 24 ≤ 1 / 2 ^ 23)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1733 / 5000 →
      Fin32 (K r) ∧ |val (K r) - Real.exp (val r)| ≤ εk * Real.exp (val r)) :
    ExpSpec32 (ep1Fn E ker name).run 1 := by
  have hrun : (ep1Fn E ker name).run = ep1F E K :=
    funext (ep1Fn_run E hker name)
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := efFn_faithful hI name
  have hrun0 : (efFn E [] name).run = efF E [] := funext (efFn_run E [] name _)
  rw [hrun0] at hp0 hhi hlo hnan hinf hninf
  rw [hrun]
  have hL : (69 / 100 : ℝ) ≤ Real.log 2 := by
    obtain ⟨h1, -⟩ := Mathri.Real.ln2_mem
    have : (69 / 100 : ℝ) ≤ (Mathri.Real.ln2Lo : ℝ) := by unfold Mathri.Real.ln2Lo; norm_num
    linarith only [this, h1]
  -- off the fast path, the faithful function
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| < 87) → ep1F E K x = efF E [] x := by
    intro x hx
    unfold ep1F
    rw [ite_eq_right (fun h => hx (ep1_cond h))]
  have hεk : εk ≤ 1 / 2 ^ 23 := by linarith only [hε]
  refine ⟨fun x hx hmax => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x42ae0000#32).toNat
    · obtain ⟨hf, hb⟩ := epFast_spec hε0 hεk hK hx (ep1_cond hc).2
      have he : ep1F E K x = epFast K x := by unfold ep1F; rw [ite_eq_left hc]
      rw [he]
      refine ⟨hf, hb.trans ?_⟩
      have hT := Real.exp_pos (val x)
      have hu := ulp_ge (Real.exp (val x))
      rw [abs_of_pos hT] at hu
      have : (εk + 347 / 1000 / 2 ^ 24) * Real.exp (val x) ≤ 1 / 2 ^ 23 * Real.exp (val x) :=
        mul_le_mul_of_nonneg_right hε hT.le
      have e : (2 : ℝ) ^ (1 : ℤ) = 2 := by norm_num
      have e2 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
      rw [e]; rw [e2] at hu
      linarith only [this, hu]
    · have he : ep1F E K x = efF E [] x := by unfold ep1F; rw [ite_eq_right hc]
      rw [he]
      obtain ⟨hf, hb⟩ := hp0 x hx hmax
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge (Real.exp (val x)))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (1 : ℤ) := by norm_num
      exact mul_le_mul_of_nonneg_right this hu
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).2, h, hL])]
    exact hhi x hx h
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).1, h, hL])]
    exact hlo x hx h
  · intro x hx
    rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf32 (fun hc => absurd hc.1 (by decide))]; exact hninf

end Mathri.Exp
