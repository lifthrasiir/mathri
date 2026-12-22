/-
The binary32 `exp2f_p6` and `exp2f_p16` as MathriIR programs, and their promise: within `2^N` ulp
for a kernel within `ε ≤ 2^(N-24)` of `2^r`.

    if (bits(x) & 0x7fffffff) < 0x42fa0000     -- |x| < 125, also excludes NaN and ±∞
      the fast path of `Mathri.Exp2.F32.P1.Red` (`e2pFastIR`): p(r)·2^k, in binary32, the kernel
      `p` by Horner's scheme (`Mathri.Exp2.e2pK`)
    else
      the faithful `exp2f_p0` (`Mathri.Exp2.F32.Fn`), on the same `x`

On `|x| ≥ 125` and the special inputs the result is the faithful function's, which keeps the ends
of `Exp2SpecEnds32` and is within 1 ulp. On `|x| < 125` the fast path is within the kernel's
relative error `ε` of `2^x` (`e2pFastL_spec`), so within `2^N` ulp (`e2pLFn_spec`).
-/
module

public import Mathri.Exp2.F32.PnRed
public import Mathri.Exp2.F32.P1.Fn

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F32 Mathri.Kernel FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean model -/

/-- The whole function: the fast path `F` below `125` in magnitude, the faithful function of `W`
otherwise. -/
def e2gLF (W : E2Words) (F : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x42fa0000#32).toNat then F x
  else e2F W [] x

/-- The whole function: the fast path on the kernel `K` below `125` in magnitude, the faithful
function of `W` otherwise. -/
def e2pLF (W : E2Words) (K : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  e2gLF W (e2pFast K) x

/-! ## The program -/

/-- The kernel by Horner's scheme on `r` (variable 0), `1 + r·(c1 + r·(c2 + …))` with the
coefficient words `[c1, …, cn]` (`Mathri.Exp2.e2pK`). -/
def hornerKIR {Γ : List Ty} : List Nat → Exp (.f32 :: Γ) .f32 → Exp (.f32 :: Γ) .f32
  | [], acc => acc
  | c :: cs, acc => .fma (v# 0) (hornerKIR cs (.f32 c)) acc

theorem hornerKIR_eval {Γ : List Ty} (r : Binary32) (ρ : Env Γ) :
    ∀ (cs : List Nat) (acc : Exp (.f32 :: Γ) .f32),
      (hornerKIR cs acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
        hornerF r (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ))
          (cs.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32))
  | [], _ => rfl
  | c :: cs, acc => by
    simp only [hornerKIR, Exp.evalP, Env.get, List.map_cons, hornerF]
    rw [hornerKIR_eval r ρ cs]
    rfl

/-- The kernel: `hornerKIR` closed by the constant term `1`. -/
def e2pKIR {Γ : List Ty} (cs : List Nat) : Exp (.f32 :: Γ) .f32 := hornerKIR cs (.f32 0x3f800000)

theorem e2pKIR_eval {Γ : List Ty} (r : Binary32) (ρ : Env Γ) (cs : List Nat) :
    (e2pKIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
      e2pK (cs.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) r := by
  rw [e2pKIR, hornerKIR_eval]
  rfl

/-- The whole program on a fast path `fast` (variable 0 is `x`). -/
def e2gLIR (W : E2Words) (fast : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x42fa0000#32))
    fast (e2IR W [] .empty)

/-- The whole program. -/
def e2pLIR (W : E2Words) (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) : Exp [.f32] .f32 :=
  e2gLIR W (e2pFastIR ker)

/-- The function a fast path names. -/
def e2gLFn (W : E2Words) (fast : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, e2gLIR W fast⟩

/-- The function an instance names. -/
def e2pLFn (W : E2Words) (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (name : String) : Fn1 :=
  e2gLFn W (e2pFastIR ker) name

/-- A fast path program that evaluates to the model `F`. -/
theorem e2gLFn_run (W : E2Words) {fast : Exp [.f32] .f32} {F : Binary32 → Binary32}
    (hF : ∀ x : Binary32,
      fast.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = F x)
    (name : String) (x : Binary32) :
    (e2gLFn W fast name).run x = e2gLF W F x := by
  have h0 := e2IRG_eval wHi32 wLo32 (e2KerIR_eval W) [] .empty x
  unfold Exp.eval at h0
  unfold e2gLFn Fn1.run Exp.eval e2gLIR
  simp only [Exp.evalP, Env.get, hF, decide_eq_true_eq, h0]
  rfl

private theorem e2pLFn_run (W : E2Words) {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32}
    {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) (x : Binary32) :
    (e2pLFn W ker name).run x = e2pLF W K x :=
  e2gLFn_run W (fun x => by
    unfold e2pFastIR
    simp only [Exp.evalP, Env.get, hker]
    rfl) name x

/-! ## The test on the word -/

/-- Below the word of `125`, `x` is finite and `|x| < 125`. -/
private theorem e2pL_cond {x : Binary32}
    (h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x42fa0000#32).toNat) : Fin32 x ∧ |val x| < 125 := by
  obtain ⟨hf, hv⟩ := abs_lt_of_word (M := 16384000) (by norm_num) (by norm_num) (h.trans_eq rfl)
  exact ⟨hf, hv.trans_eq (by norm_num)⟩

/-! ## The promise -/

/-- **Within `2^N` ulp**, from a fast path `F` within `ε ≤ 2^(N-24)` (relatively) of `2^x` on
`|x| < 125`, with no axiom. -/
theorem e2gLFn_spec {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    {fast : Exp [.f32] .f32} {F : Binary32 → Binary32}
    (hF : ∀ x : Binary32,
      fast.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = F x)
    (name : String) {N : ℤ} (hN : 0 ≤ N) {ε : ℝ} (hε : ε ≤ 2 ^ N * 2 ^ (-24 : ℤ))
    (hK : ∀ x : Binary32, Fin32 x → |val x| < 125 →
      Fin32 (F x) ∧ |val (F x) - (2 : ℝ) ^ val x| ≤ ε * (2 : ℝ) ^ val x) :
    Exp2Spec32 (e2gLFn W fast name).run N := by
  have hrun : (e2gLFn W fast name).run = e2gLF W F :=
    funext (e2gLFn_run W hF name)
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := e2Fn_faithful hI name
  have hrun0 : (e2Fn W [] name).run = e2F W [] := funext (e2Fn_run W [] name _)
  rw [hrun0] at hp0 hhi hlo hnan hinf hninf
  rw [hrun]
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| < 125) → e2gLF W F x = e2F W [] x := by
    intro x hx
    unfold e2gLF
    rw [ite_eq_right (fun h => hx (e2pL_cond h))]
  refine ⟨fun x hx h128 => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x42fa0000#32).toNat
    · obtain ⟨hf, hb⟩ := hK x hx (e2pL_cond hc).2
      have he : e2gLF W F x = F x := by unfold e2gLF; rw [ite_eq_left hc]
      rw [he]
      refine ⟨hf, hb.trans ?_⟩
      have hT := Mathri.Real.two_rpow_pos (val x)
      have hu := ulp_ge ((2 : ℝ) ^ val x)
      rw [abs_of_pos hT] at hu
      have h1 : ε * (2 : ℝ) ^ val x ≤ 2 ^ N * 2 ^ (-24 : ℤ) * (2 : ℝ) ^ val x :=
        mul_le_mul_of_nonneg_right hε hT.le
      have h2 : (2 : ℝ) ^ N * (2 ^ (-24 : ℤ) * (2 : ℝ) ^ val x) ≤ 2 ^ N * ulp ((2 : ℝ) ^ val x) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      linarith only [h1, h2, show (2 : ℝ) ^ N * 2 ^ (-24 : ℤ) * (2 : ℝ) ^ val x =
        2 ^ N * (2 ^ (-24 : ℤ) * (2 : ℝ) ^ val x) by ring]
    · have he : e2gLF W F x = e2F W [] x := by unfold e2gLF; rw [ite_eq_right hc]
      rw [he]
      obtain ⟨hf, hb⟩ := hp0 x hx h128
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge ((2 : ℝ) ^ val x))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ N := zpow_le_zpow_right₀ (by norm_num) hN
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

/-- **Within `2^N` ulp**, from the kernel's relative error `ε ≤ 2^(N-24)`, `ε ≤ 2^-8`, on
`|r| ≤ 1/2`, with no axiom. -/
theorem e2pLFn_spec {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) {N : ℤ} (hN : 0 ≤ N) {ε : ℝ} (hε : ε ≤ 2 ^ N * 2 ^ (-24 : ℤ))
    (hε8 : ε ≤ 1 / 2 ^ 8)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1 / 2 →
      Fin32 (K r) ∧ |val (K r) - (2 : ℝ) ^ val r| ≤ ε * (2 : ℝ) ^ val r) :
    Exp2Spec32 (e2pLFn W ker name).run N :=
  e2gLFn_spec hI (F := e2pFast K) (fun x => by
    unfold e2pFastIR
    simp only [Exp.evalP, Env.get, hker]
    rfl) name hN hε (fun _ hx h => e2pFastL_spec hε8 hK hx h)

end Mathri.Exp2
