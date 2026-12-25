/-
The binary32 `exp2f_p1` as a MathriIR program, and its promise: within 2 ulp.

    if (bits(x) & 0x7fffffff) < 0x42fc0000     -- |x| < 126, also excludes NaN and ±∞
      the fast path of `Mathri.Exp2.F32.P1.Red`: p(r)·2^k, in binary32, the kernel `p` by
      Horner's scheme (`hornerIR`) or Estrin's (`estrinIR`)
    else
      the faithful `exp2f_p0` (`Mathri.Exp2.F32.Fn`), on the same `x`

On `|x| ≥ 126` and the special inputs the result is the faithful function's, which keeps the ends
of `Exp2SpecEnds32` and is within 1 ulp. On `|x| < 126` the fast path is within the kernel's
relative error `ε ≤ 2^-23` of `2^x`, so within 2 ulp (`e2p1Fn_spec`).
-/
module

public import Mathri.Exp2.F32.P1.Red
public import Mathri.Exp2.F32.P1.Estrin
public import Mathri.Exp2.F32.Spec

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F32 Mathri.Kernel FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean model -/

/-- The whole function: the fast path on the kernel `K` below `126` in magnitude, the faithful
function of `W` otherwise. -/
def e2p1F (W : E2Words) (K : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x42fc0000#32).toNat then e2pFast K x
  else e2F W [] x

/-! ## The program -/

/-- The kernel by Estrin's scheme on `r` (variable 0), with the coefficient words
`[c1, …, c6]` (`Mathri.Exp2.e2pE`). -/
def estrinIR {Γ : List Ty} : List Nat → Exp (.f32 :: Γ) .f32
  | [c1, c2, c3, c4, c5, c6] =>
    -- s: context [s, r, …]
    .note (.rem "1 + c1*r + ... + c6*r^6 by Estrin, s = r^2; approximates 2^r.") <|
    .let_ "s" (.mul (v# 0) (v# 0))
      (.fma (v# 1) (.fma (v# 0) (.fma (v# 0) (.fma (v# 1) (.f32 c6) (.f32 c5))
        (.fma (v# 1) (.f32 c4) (.f32 c3))) (.fma (v# 1) (.f32 c2) (.f32 c1))) (.f32 0x3f800000))
  | _ => v# 0

theorem estrinIR_eval {Γ : List Ty} (r : Binary32) (ρ : Env Γ) (c1 c2 c3 c4 c5 c6 : Nat) :
    (estrinIR [c1, c2, c3, c4, c5, c6]).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
      e2pE ([c1, c2, c3, c4, c5, c6].map fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) r := by
  simp only [estrinIR, Exp.evalP, Env.get, List.map_cons, List.map_nil]
  rfl

/-- The fast path on `x` (variable 0), with the kernel `ker` on `r` (variable 0). -/
def e2pFastIR {Γ : List Ty} (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) : Exp (.f32 :: Γ) .f32 :=
  -- t: context [t, x]
  .note (.rem "\nFast path in binary32: t = x + 1.5*2^23 rounds x to an integer k; r = x") <|
  .note (.rem "- k; the result is ker(r) times 2^k, the scale built from the bits of t.") <|
  .let_ "t" (.add (v# 0) (.f32 0x4b400000))
  -- r: context [r, t, x]
  (.let_ "r" (.sub (v# 1) (.sub (v# 0) (.f32 0x4b400000)))
    (.mul ker (.ofBits (.shl (.iadd (.bits (v# 1)) (.word wK)) 23))))

/-- The whole program. -/
def e2p1IR (W : E2Words) (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) : Exp [.f32] .f32 :=
  .note (.rem "|x| < 126: the fast path (result and 2^k stay normal); else the full program.") <|
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x42fc0000#32))
    (e2pFastIR ker) (e2IR W [] .empty)

/-- The function an instance names. -/
def e2p1Fn (W : E2Words) (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (name : String) : Fn1 :=
  ⟨name, e2p1IR W ker⟩

private theorem e2p1Fn_run (W : E2Words) {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32}
    {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) (x : Binary32) :
    (e2p1Fn W ker name).run x = e2p1F W K x := by
  have h0 := e2IRG_eval wHi32 wLo32 (e2KerIR_eval W) [] .empty x
  unfold Exp.eval at h0
  unfold e2p1Fn Fn1.run Exp.eval e2p1IR e2pFastIR
  simp only [Exp.evalP, Env.get, hker, decide_eq_true_eq, h0]
  rfl

/-! ## The test on the word -/

/-- Below the word of `126`, `x` is finite and `|x| < 126`. -/
private theorem e2p1_cond {x : Binary32}
    (h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x42fc0000#32).toNat) : Fin32 x ∧ |val x| < 126 := by
  obtain ⟨hf, hv⟩ := abs_lt_of_word (M := 16515072) (by norm_num) (by norm_num) (h.trans_eq rfl)
  exact ⟨hf, hv.trans_eq (by norm_num)⟩

/-! ## The promise -/

/-- **Within 2 ulp**, from the kernel's relative error `ε ≤ 2^-23` on `|r| ≤ 1/2`, with no axiom. -/
theorem e2p1Fn_spec {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) {ε : ℝ} (hε : ε ≤ 1 / 2 ^ 23)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1 / 2 →
      Fin32 (K r) ∧ |val (K r) - (2 : ℝ) ^ val r| ≤ ε * (2 : ℝ) ^ val r) :
    Exp2Spec32 (e2p1Fn W ker name).run 1 := by
  have hrun : (e2p1Fn W ker name).run = e2p1F W K :=
    funext (e2p1Fn_run W hker name)
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := e2Fn_faithful hI name
  have hrun0 : (e2Fn W [] name).run = e2F W [] := funext (e2Fn_run W [] name _)
  rw [hrun0] at hp0 hhi hlo hnan hinf hninf
  rw [hrun]
  -- off the fast path, the faithful function
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| < 126) → e2p1F W K x = e2F W [] x := by
    intro x hx
    unfold e2p1F
    rw [ite_eq_right (fun h => hx (e2p1_cond h))]
  refine ⟨fun x hx h128 => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x42fc0000#32).toNat
    · obtain ⟨hf, hb⟩ := e2pFast_spec hε hK hx (e2p1_cond hc).2
      have he : e2p1F W K x = e2pFast K x := by unfold e2p1F; rw [ite_eq_left hc]
      rw [he]
      refine ⟨hf, hb.trans ?_⟩
      have hT := Mathri.Real.two_rpow_pos (val x)
      have hu := ulp_ge ((2 : ℝ) ^ val x)
      rw [abs_of_pos hT] at hu
      have : ε * (2 : ℝ) ^ val x ≤ 1 / 2 ^ 23 * (2 : ℝ) ^ val x :=
        mul_le_mul_of_nonneg_right hε hT.le
      have e : (2 : ℝ) ^ (1 : ℤ) = 2 := by norm_num
      have e2 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
      rw [e]; rw [e2] at hu
      linarith only [this, hu]
    · have he : e2p1F W K x = e2F W [] x := by unfold e2p1F; rw [ite_eq_right hc]
      rw [he]
      obtain ⟨hf, hb⟩ := hp0 x hx h128
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge ((2 : ℝ) ^ val x))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (1 : ℤ) := by norm_num
      exact mul_le_mul_of_nonneg_right this hu
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).2, h])]
    exact hhi x hx h
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).1, h])]
    exact hlo x hx h
  · intro x hx
    rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf32 (fun hc => absurd hc.1 (by decide))]; exact hninf

end Mathri.Exp2
