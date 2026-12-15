/-
What the CellPoly `asinhf`, `acoshf` and `atanhf` promise in every rounding mode
(`AsinhSpec32RM`, `AcoshSpec32RM`, `AtanhSpec32RM`), the checks of an instance (`CPOK`), and the
facts about words, signs and sizes that the three proofs share (`AsinhSpec`, `AcoshSpec`,
`AtanhSpec`).

In a mode `m`, on every finite input of the domain (`x ≠ 0` for the odd ones, whose zeros keep
their sign) the result is the rounding of `F(x)` in `m` (`F32.IsRound`); elsewhere the ends of the
family's promise (`AsinhEnds32` and the like). In round-to-nearest that is the family's promise
`.cr` (`Nearest`).
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Main
public import Mathri.Asinh.F32.CR.CellPoly.KerSpec
public import Mathri.Asinh.F32.CR.CellPoly.Tiny
public import Mathri.Asinh.Spec
public import Mathri.F32.Directed
public import Mathri.F32.Cmp
import Mathri.F32.Sign
public import Mathri.F32.Word
import Mathri.F32.Ops
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32)

set_option exponentiation.threshold 2000

/-! ## The promises in every mode -/

/-- What the CellPoly `asinhf` promises in the mode `m`. -/
def AsinhSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 → F32.IsRound m (Real.arsinh (F32.val x)) (f x)) ∧
    AsinhEnds32 f

/-- What the CellPoly `acoshf` promises in the mode `m`. -/
def AcoshSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 1 ≤ F32.val x → F32.IsRound m (Real.arcosh (F32.val x)) (f x)) ∧
    AcoshEnds32 f

/-- What the CellPoly `atanhf` promises in the mode `m`. -/
def AtanhSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → |F32.val x| < 1 → F32.val x ≠ 0 →
    F32.IsRound m (Real.artanh (F32.val x)) (f x)) ∧ AtanhEnds32 f

/-- The checks of one instance, beside the axiom; `ker` is the function's kernel. -/
structure CPOK (ker : Mode → CPWords → BitVec 32 → Binary64) (W : CPWords) (c2 c3 c4 c5 c6 c7 : ℚ)
    (E near : List (ℕ × ℕ)) (ev : List (ℕ × List ℕ)) : Prop where
  words : cpWordsOK W c2 c3 c4 c5 c6 c7 = true
  poly : CPPolyOK c2 c3 c4 c5 c6 c7
  excOK : cpExcOKS E near = true
  evalOK : cpEvalOK near ev = true
  cover : cpCover near (ev.map Prod.fst ++ E.map Prod.fst) = true
  run : ∀ m : Mode, cpEvalRun m (ker m W) ev = true

/-! ## Words -/

/-- `|x|` from its word. -/
theorem cp_absW {x : Binary32} (hx : F32.Fin32 x) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32) =
      |F32.val x| ∧
    ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32) =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have e : (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32) =
      ExecFloat.Binary.abs x := by
    rw [← F32.toNatBits_abs, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [e]
  exact ⟨F32.abs_fin hx, F32.val_abs hx, F32.toNatBits_abs32 x⟩

/-- The sign test of the programs: `ax < ux` when `x < 0`. -/
theorem cp_negW {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0) :
    (F32.wordOf x &&& 0x7fffffff#32).toNat < (F32.wordOf x).toNat ↔ F32.val x < 0 := by
  have hw := F32.bits32_lt x
  rw [F32.ax_toNat, F32.wordOf_toNat]
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  constructor
  · intro h; exact lt_of_le_of_ne (s2 (by omega)) hx0
  · intro h
    by_contra hc
    have := s1 (by omega); linarith only [this, h]

/-- `|x|` against the binary32 of the word `c`. -/
theorem cp_cmpW {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < c → |F32.val x| < F32.wordAbs32 c) ∧
    (c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → F32.wordAbs32 c ≤ |F32.val x|) := by
  have h := F32.word_cmp32 hx hc
  refine ⟨h.1, fun hle => ?_⟩
  rcases Nat.lt_or_ge c (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact (h.2.2 h').le
  · exact (h.2.1 (by omega)).ge

theorem cp_w12 : F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold F32.wordAbs32; norm_num

/-- The odd `F`: `±F(|x|)` with the sign of `x` is `F(x)`. -/
theorem cp_odd {F : ℝ → ℝ} (hodd : ∀ t, F (-t) = -F t) {t : ℝ} (P : Prop) [Decidable P]
    (hP : P ↔ t < 0) : (if P then -F |t| else F |t|) = F t := by
  by_cases h : P
  · rw [ite_eq_left h, abs_of_neg (hP.1 h), hodd, neg_neg]
  · rw [ite_eq_right h, abs_of_nonneg (not_lt.1 (fun h' => h (hP.2 h')))]

/-! ## Sizes -/

private theorem exp130 : (2 : ℝ) ^ 130 ≤ Real.exp 130 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
  have : Real.exp 130 = Real.exp 1 ^ 130 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  exact pow_le_pow_left₀ (by norm_num) h1 130

/-- `arsinh t < 130` below `2^128`. -/
theorem cp_arsinh_le {t : ℝ} (h : t < 2 ^ 128) : Real.arsinh t ≤ 2 ^ 127 := by
  have hs : t < Real.sinh 130 := by
    have := exp130
    have h2 : Real.exp (-130) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    rw [Real.sinh_eq]; linarith only [this, h2, h]
  have := Real.arsinh_lt_arsinh.2 hs
  rw [Real.arsinh_sinh] at this
  linarith only [this]

/-- `arcosh t < 130` below `2^128`. -/
theorem cp_arcosh_le {t : ℝ} (h0 : 1 ≤ t) (h : t < 2 ^ 128) : Real.arcosh t ≤ 2 ^ 127 := by
  have hs : t < Real.cosh 130 := by
    have := exp130
    have h2 : 0 < Real.exp (-130) := Real.exp_pos _
    rw [Real.cosh_eq]; linarith only [this, h2, h]
  have := (Real.arcosh_lt_arcosh (by linarith only [h0]) (Real.cosh_pos 130)).2 hs
  rw [Real.arcosh_cosh (by norm_num)] at this
  linarith only [this]

/-- `artanh t ≤ 2^25` up to `1 - 2^-24`. -/
theorem cp_artanh_le {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 - 1 / 2 ^ 24) : Real.artanh t ≤ 2 ^ 127 := by
  have hd : 0 < 1 - t := by linarith only [h]
  have hq : 0 < (1 + t) / (1 - t) := div_pos (by linarith only [h0]) hd
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hq)
  have hq2 : (1 + t) / (1 - t) ≤ 2 ^ 25 := by
    rw [div_le_iff₀ hd]; linarith only [h]
  have hs : √((1 + t) / (1 - t)) ≤ 2 ^ 25 := Real.sqrt_le_iff.2 ⟨by norm_num, by
    linarith only [hq2]⟩
  unfold Real.artanh
  linarith only [hl, hs]

end Mathri.Asinh
