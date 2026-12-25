/-
The binary32 `exp10f_p7` and `exp10f_p16` as MathriIR programs, and their promise: within `2^N` ulp
for a kernel within `εk` of `10^r` with `εk + 1/240000 ≤ 2^(N-24)`.

    if (bits(x) & 0x7fffffff) < 0x42160000     -- |x| < 37.5, also excludes NaN and ±∞
      the fast path of `Mathri.Exp10.F32.PnRed`: p(r)·2^n, in binary32, the kernel `p` by
      Horner's scheme (`Mathri.Exp2.e2pK`, `Mathri.Exp2.e2pKIR`)
    else
      a slow program within 1 ulp, `exp10f_p0` (`Mathri.Exp10.F32.Fn`), on the same `x`

The FMA-free tiers (`Mathri.Exp10.F32.NoFma.PnFn`) share the shell (`e10pLIR`), with another fast
path.
-/
module

public import Mathri.Exp10.F32.PnRed
public import Mathri.Exp10.Spec
public import Mathri.Exp2.F32.PnFn
import Mathri.F32.Cmp
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F32 Mathri.Kernel Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The shell -/

/-- The test of the fast path: `|x| < 37.5`, on the word. -/
abbrev e10pCond (x : Binary32) : Prop :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x42160000#32).toNat

/-- The whole program: `fast` on `|x| < 37.5`, `slow` otherwise. -/
def e10pLIR (fast slow : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Fast path for |x| < 37.5; else (also NaN, inf) the slow program.") <|
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x42160000#32)) fast slow

/-- The function an instance names. -/
def e10pLFn (fast slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, e10pLIR fast slow⟩

theorem e10pLFn_run (fast slow : Exp [.f32] .f32) (name : String) (x : Binary32) :
    (e10pLFn fast slow name).run x =
      if e10pCond x then (⟨name, fast⟩ : Fn1).run x else (⟨name, slow⟩ : Fn1).run x := by
  unfold e10pLFn Fn1.run Exp.eval e10pLIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

/-- Below the word of `37.5`, `x` is finite and `|x| < 37.5`. -/
theorem e10p_cond {x : Binary32} (h : e10pCond x) : Fin32 x ∧ |val x| < 75 / 2 := by
  have hw := bits32_lt x
  unfold e10pCond at h
  rw [word_abs_toNat _ hw] at h
  have h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42160000 := h
  have hfin : Fin32 x := (fin_iff_word x).2 (by omega)
  refine ⟨hfin, ((word_cmp32 hfin (by norm_num)).1 h').trans_eq ?_⟩
  norm_num [wordAbs32]

/-- **Within `2^N` ulp**, from a fast path within `2^N` ulp on `|x| < 37.5` and a slow program
within `1` ulp. -/
theorem e10pLFn_spec {fast slow : Exp [.f32] .f32} {name : String} {N : ℤ} (hN : 0 ≤ N)
    (hfast : ∀ x : Binary32, Fin32 x → |val x| < 75 / 2 →
      Fin32 ((⟨name, fast⟩ : Fn1).run x) ∧
        |val ((⟨name, fast⟩ : Fn1).run x) - (10 : ℝ) ^ val x| ≤ 2 ^ N * ulp ((10 : ℝ) ^ val x))
    (hslow : Exp10Spec32 (⟨name, slow⟩ : Fn1).run 0) :
    Exp10Spec32 (e10pLFn fast slow name).run N := by
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hslow
  rw [show (e10pLFn fast slow name).run = _ from funext (e10pLFn_run fast slow name)]
  have hL : (69 / 100 : ℝ) ≤ Real.log 2 := by
    obtain ⟨h1, -⟩ := Mathri.Real.ln2_mem
    have : (69 / 100 : ℝ) ≤ (Mathri.Real.ln2Lo : ℝ) := by unfold Mathri.Real.ln2Lo; norm_num
    linarith only [this, h1]
  have hT : Real.log 10 ≤ 230259 / 100000 := by
    obtain ⟨-, h2⟩ := ln10_mem
    have : (ln10Hi : ℝ) ≤ 230259 / 100000 := by unfold ln10Hi; norm_num
    linarith only [this, h2]
  have hT0 := log10_pos
  have hslowE : ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| < 75 / 2) →
      (if e10pCond x then (⟨name, fast⟩ : Fn1).run x else (⟨name, slow⟩ : Fn1).run x) =
        (⟨name, slow⟩ : Fn1).run x :=
    fun x hx => ite_eq_right_iff.2 (fun h => absurd (e10p_cond h) hx)
  have hsmall : ∀ x : Binary32, |val x| < 75 / 2 → |val x * Real.log 10| < 87 := by
    intro x hx
    rw [abs_mul, abs_of_pos hT0]
    calc |val x| * Real.log 10 ≤ 75 / 2 * Real.log 10 := mul_le_mul_of_nonneg_right hx.le hT0.le
      _ ≤ 75 / 2 * (230259 / 100000) := mul_le_mul_of_nonneg_left hT (by norm_num)
      _ < 87 := by norm_num
  refine ⟨fun x hx hmax => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, ?_⟩ <;> beta_reduce
  · by_cases hc : e10pCond x
    · rw [ite_eq_left hc]
      obtain ⟨-, hb⟩ := e10p_cond hc
      exact hfast x hx hb
    · rw [ite_eq_right hc]
      obtain ⟨hf, hb⟩ := hp0 x hx hmax
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge ((10 : ℝ) ^ val x))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ N := zpow_le_zpow_right₀ (by norm_num) hN
      exact mul_le_mul_of_nonneg_right this hu
  · rw [hslowE x (fun hc => by
      have := abs_lt.1 (hsmall x hc.2); linarith only [this.2, h, hL])]
    exact hhi x hx h
  · rw [hslowE x (fun hc => by
      have := abs_lt.1 (hsmall x hc.2); linarith only [this.1, h, hL])]
    exact hlo x hx h
  · intro x hx
    rw [hslowE x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslowE inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslowE ninf32 (fun hc => absurd hc.1 (by decide))]; exact hninf

/-- A relative error within `2^N·2^-24` is within `2^N` ulp. -/
theorem rel_ulp {v : ℝ} {X : ℝ} (hX : 0 < X) {ε : ℝ} {N : ℤ} (hε : ε ≤ 2 ^ N * 2 ^ (-24 : ℤ))
    (h : |v - X| ≤ ε * X) : |v - X| ≤ 2 ^ N * ulp X := by
  have hu := ulp_ge X
  rw [abs_of_pos hX] at hu
  have h1 : ε * X ≤ 2 ^ N * 2 ^ (-24 : ℤ) * X := mul_le_mul_of_nonneg_right hε hX.le
  have h2 : (2 : ℝ) ^ N * (2 ^ (-24 : ℤ) * X) ≤ 2 ^ N * ulp X :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  exact h.trans (h1.trans (by rw [mul_assoc]; exact h2))

/-! ## The fast path with FMA -/

/-- The fast path on `x` (variable 0), with the kernel `ker` on `r` (variable 0). -/
def e10pFastLIR {Γ : List Ty} (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) :
    Exp (.f32 :: Γ) .f32 :=
  -- t: context [t, x]
  .note (.rem "Reduction: 10^x = 2^n * 10^r.") <|
  .note (.rem "Adding 1.5*2^23 leaves the integer n in the low bits of t.") <|
  .let_ "t" (.fma (v# 0) (.f32 0x40549a78) (.f32 0x4b400000))
  -- r: context [r, t, x]
  (.note (.rem "r = x - n*log10(2) by one FMA.") <|
    .let_ "r" (.fma (.sub (v# 0) (.f32 0x4b400000)) (.f32 0xbe9a209b) (v# 1))
    (.note (.rem "The result is kernel(r) * 2^n, the power added to the exponent field.") <|
      .mul ker (.ofBits (.shl (.iadd (.bits (v# 1)) (.word wK)) 23))))

theorem e10pFastLIR_run {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) (x : Binary32) :
    (⟨name, e10pFastLIR ker⟩ : Fn1).run x = e10pFastL K x := by
  unfold Fn1.run Exp.eval e10pFastLIR
  simp only [Exp.evalP, Env.get, hker]
  rfl

/-- **The fast path with FMA within `2^N` ulp**, from the kernel's relative error `εk ≤ 2^-8` on
`|r| ≤ 0.15052`, with `εk + 1/240000 ≤ 2^(N-24)`. -/
theorem e10pFastLIR_spec {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) {N : ℤ} {εk : ℝ} (hε0 : 0 ≤ εk) (hε8 : εk ≤ 1 / 2 ^ 8)
    (hε : εk + 1 / 240000 ≤ 2 ^ N * 2 ^ (-24 : ℤ))
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 3763 / 25000 →
      Fin32 (K r) ∧ |val (K r) - (10 : ℝ) ^ val r| ≤ εk * (10 : ℝ) ^ val r)
    (x : Binary32) (hx : Fin32 x) (h : |val x| < 75 / 2) :
    Fin32 ((⟨name, e10pFastLIR ker⟩ : Fn1).run x) ∧
      |val ((⟨name, e10pFastLIR ker⟩ : Fn1).run x) - (10 : ℝ) ^ val x| ≤
        2 ^ N * ulp ((10 : ℝ) ^ val x) := by
  rw [e10pFastLIR_run hker]
  obtain ⟨hf, hb⟩ := e10pFastL_spec hε0 hε8 hK hx h
  exact ⟨hf, rel_ulp (Real.rpow_pos_of_pos (by norm_num) _) hε hb⟩

end Mathri.Exp10
