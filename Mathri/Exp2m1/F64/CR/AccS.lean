/-
The series of the accurate path of the correctly rounded binary64 `2^x - 1` on
`2^-53 ≤ |x| < 23/256`, as a model on natural numbers (`smV`), and its error (`smV_real`): the
series of `tanh`'s accurate path (`Mathri.Sinh.thHc`, `Mathri.Sinh.thHs`), as in `expm1`'s
(`Mathri.Expm1.emSV`), on any `A = a·2^190` in place of the exact `|x|·2^190`: for `exp2m1`,
`A ≈ |x|·log 2·2^190`. With `X1 = 128·Hc ≈ 2^197·cosh a` and `Y1 = ⌊A·Hs/2^183⌋ ≈ 2^197·sinh a`,

    V = ⌊(Y1 + X1 - 2^197)/2^7⌋ ≈ 2^190·(e^a - 1)       (x > 0)
    V = ⌊(Y1 + 2^197 - X1)/2^7⌋ ≈ 2^190·(1 - e^-a)      (x < 0)

within `2^-120·|e^(±a) - 1|·2^190`. A copy of `Mathri.Expm1.emSV_real` with `A` free (merge
candidate: `expm1`'s is the case `A = arcA w`).
-/
module

public import Mathri.Sinh.F64.CR.TanhAcc
public import Mathri.Sinh.F64.CR.TanhAccSer
import Mathri.Atan.F64.CR.AccOut
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (aF arcOut)
open Mathri.Sinh (thSerXY thHc thHs thCe thSo thCRP)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `(X1, Y1)` of the series on `A ≈ a·2^190`: `X1 = 128·Hc ≈ 2^197·cosh a`,
`Y1 = ⌊A·Hs/2^183⌋ ≈ 2^197·sinh a`. -/
def smXY (A : ℕ) : ℕ × ℕ :=
  (thHc (A * A / aF) * 128, A * thHs (A * A / aF) / 2 ^ 183)

/-- `V ≈ 2^190·|e^(±a) - 1|`, for the sign `s` (`true` for `-a`). -/
def smV (s : Bool) (A : ℕ) : ℕ :=
  if s then ((smXY A).2 + 2 ^ 197 - (smXY A).1) / 2 ^ 7
  else ((smXY A).2 + (smXY A).1 - 2 ^ 197) / 2 ^ 7

/-- The core on reals, for `σ = ±1` the sign of `x`: `P = Y1 + σ·(X1 - 2^197)`, `V = ⌊P/128⌋`. -/
private theorem smS_core {a Ce So Hc Hs y1 P V y ε : ℝ} (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (ha0 : 1 / 2 ^ 54 ≤ a) (ha1 : a ≤ 1 / 16)
    (eC : |Hc - 2 ^ 190 * Ce| ≤ 4) (eS : |Hs - 2 ^ 190 * So| ≤ 4)
    (hy1 : y1 ≤ 128 * a * Hs) (hy2 : 128 * a * Hs < y1 + 1)
    (hP : P = y1 + σ * (Hc * 128 - 2 ^ 197)) (hV1 : V * 128 ≤ P) (hV2 : P < V * 128 + 128)
    (hy : y = a * So + σ * (Ce - 1) + ε) (hε : |ε| ≤ a / 2 ^ 153) (hyl : a * (15 / 16) ≤ y) :
    |V / 2 ^ 190 - y| ≤ y / 2 ^ 120 ∧ 2 ^ 134 ≤ V ∧ V ≤ y * 2 ^ 191 := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have k1 := abs_le.1 eC
  have k2 := abs_le.1 eS
  have k3 := abs_le.1 hε
  have m1 : |128 * a * Hs - 128 * a * (2 ^ 190 * So)| ≤ 128 * a * 4 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left eS (by positivity)
  have m1' := abs_le.1 m1
  have hF : (2 : ℝ) ^ 197 = 128 * 2 ^ 190 := by norm_num
  -- `|V - 2^190·y| ≤ 7`
  have hd : |V - 2 ^ 190 * y| ≤ 6 + 2 ^ 190 * |ε| := by
    rcases hσ with h | h <;> subst h <;> rw [abs_le] <;> constructor <;>
      nlinarith only [hy1, hy2, hP, hV1, hV2, hy, k1.1, k1.2, m1'.1, m1'.2, hF, ha, ha1, k3.1, k3.2,
        abs_nonneg ε, le_abs_self ε, neg_abs_le ε]
  have h6 : (6 : ℝ) ≤ a * 2 ^ 190 / 2 ^ 125 := by linarith only [ha0]
  have hd2 := abs_le.1 hd
  obtain ⟨e, he⟩ : ∃ e, |ε| = e := ⟨_, rfl⟩
  rw [he] at hd2 hε
  have hε' : 2 ^ 190 * e ≤ a * 2 ^ 190 / 2 ^ 153 := by linarith only [hε]
  have hyy : a * 2 ^ 190 / 2 ^ 125 + a * 2 ^ 190 / 2 ^ 153 ≤ y * 2 ^ 190 / 2 ^ 121 := by
    linarith only [hyl, ha]
  have hd3 : V - 2 ^ 190 * y ≤ y * 2 ^ 190 / 2 ^ 121 := by linarith only [hd2.2, h6, hε', hyy]
  have hd4 : -(y * 2 ^ 190 / 2 ^ 121) ≤ V - 2 ^ 190 * y := by linarith only [hd2.1, h6, hε', hyy]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [hd3, hd4]
  · have : (2 : ℝ) ^ 135 ≤ y * 2 ^ 190 := by linarith only [hyl, ha0]
    linarith only [this, hd4]
  · linarith only [hd3, hyl, ha]

/-- `e^x - 1` from the series of `exp`: within `|x|^22/2^69` of `Ce - 1 + x·So` at `s = x²`. -/
private theorem sm_ser {x : ℝ} (h : |x| ≤ 1) :
    |(Real.exp x - 1) - (thCe (x ^ 2) - 1 + x * thSo (x ^ 2))| ≤ |x| ^ 22 / 2 ^ 69 := by
  have := Mathri.Sinh.thCR_exp22 h
  rw [show (Real.exp x - 1) - (thCe (x ^ 2) - 1 + x * thSo (x ^ 2)) =
    Real.exp x - (thCRP (fun k => 2 * k) 0 11 (x ^ 2) + x * thCRP (fun k => 2 * k + 1) 0 11 (x ^ 2))
    by unfold thCe thSo; ring]
  exact this

/-- **`V`** against `|e^(±a) - 1|·2^190`, for `A = a·2^190` and the sign `s`. -/
theorem smV_real {sg : Bool} {A : ℕ} {a : ℝ} (hA : (A : ℝ) = a * 2 ^ 190) (ha0 : 1 / 2 ^ 54 ≤ a)
    (ha1 : a < 1 / 16) :
    (smXY A).1 < 2 ^ 199 ∧ (smXY A).2 < 2 ^ 199 ∧ 2 ^ 134 ≤ smV sg A ∧ smV sg A < 2 ^ 192 ∧
      |(smV sg A : ℝ) / 2 ^ 190 - abs (Real.exp ((if sg then -1 else 1) * a) - 1)| ≤
        abs (Real.exp ((if sg then -1 else 1) * a) - 1) / 2 ^ 120 := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hF : (0 : ℝ) < 2 ^ 190 := by positivity
  set U := A * A / aF with hUd
  set s := a ^ 2 with hsd
  have hs0 : 0 ≤ s := sq_nonneg a
  have hs1 : s ≤ 1 / 64 := by rw [hsd]; nlinarith only [ha, ha1]
  -- `U`, as in `Mathri.Sinh.thSer_spec`
  have hU : |(U : ℝ) - s * 2 ^ 190| ≤ 1 := by
    have q1 : ((A * A / aF : ℕ) : ℝ) * 2 ^ 190 ≤ (A : ℝ) * A := by
      have := Nat.div_mul_le_self (A * A) aF
      have : ((A * A / aF * aF : ℕ) : ℝ) ≤ ((A * A : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    have q2 : (A : ℝ) * A < ((A * A / aF : ℕ) : ℝ) * 2 ^ 190 + 2 ^ 190 := by
      have := Nat.lt_div_mul_add (a := A * A) (show 0 < aF by norm_num [aF])
      have : ((A * A : ℕ) : ℝ) < ((A * A / aF * aF + aF : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    rw [hA] at q1 q2
    have e : a * 2 ^ 190 * (a * 2 ^ 190) = s * 2 ^ 190 * 2 ^ 190 := by rw [hsd]; ring
    rw [e] at q1 q2
    have l1 : (U : ℝ) ≤ s * 2 ^ 190 := le_of_mul_le_mul_right q1 hF
    have l2 : s * 2 ^ 190 < (U : ℝ) + 1 := by
      have : s * 2 ^ 190 * 2 ^ 190 < ((U : ℝ) + 1) * 2 ^ 190 := by
        calc s * 2 ^ 190 * 2 ^ 190 < (U : ℝ) * 2 ^ 190 + 2 ^ 190 := q2
          _ = ((U : ℝ) + 1) * 2 ^ 190 := by ring
      exact lt_of_mul_lt_mul_right this hF.le
    rw [abs_le]; constructor <;> linarith only [l1, l2]
  have eC := Mathri.Sinh.thCRHor_err hs0 hs1 hU (fun k => 2 * k) 11 0
  have eS := Mathri.Sinh.thCRHor_err hs0 hs1 hU (fun k => 2 * k + 1) 11 0
  change |(thHc U : ℝ) - 2 ^ 190 * thCe s| ≤ 4 at eC
  change |(thHs U : ℝ) - 2 ^ 190 * thSo s| ≤ 4 at eS
  -- `Y1`
  have hy1 : ((A * thHs U / 2 ^ 183 : ℕ) : ℝ) ≤ 128 * a * thHs U := by
    have := Nat.div_mul_le_self (A * thHs U) (2 ^ 183)
    have : ((A * thHs U / 2 ^ 183 * 2 ^ 183 : ℕ) : ℝ) ≤ ((A * thHs U : ℕ) : ℝ) := by exact_mod_cast this
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this; rw [hA] at this
    have e : a * 2 ^ 190 * (thHs U : ℝ) = 128 * a * thHs U * 2 ^ 183 := by ring
    rw [e] at this; exact le_of_mul_le_mul_right this (by positivity)
  have hy2 : 128 * a * thHs U < ((A * thHs U / 2 ^ 183 : ℕ) : ℝ) + 1 := by
    have := Nat.lt_div_mul_add (a := A * thHs U) (show 0 < 2 ^ 183 by positivity)
    have : ((A * thHs U : ℕ) : ℝ) < ((A * thHs U / 2 ^ 183 * 2 ^ 183 + 2 ^ 183 : ℕ) : ℝ) := by
      exact_mod_cast this
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at this; rw [hA] at this
    have e : a * 2 ^ 190 * (thHs U : ℝ) = 128 * a * thHs U * 2 ^ 183 := by ring
    rw [e] at this
    have : 128 * a * thHs U * 2 ^ 183 < (((A * thHs U / 2 ^ 183 : ℕ) : ℝ) + 1) * 2 ^ 183 := by
      linarith only [this]
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hX : (smXY A).1 = thHc U * 128 := by simp [smXY, hUd]
  have hY : (smXY A).2 = A * thHs U / 2 ^ 183 := by simp [smXY, hUd]
  -- the series
  set σ : ℝ := if sg then -1 else 1 with hσd
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσd]; split_ifs <;> simp
  have hσa : |σ * a| = a := by
    rcases hσ with h | h <;> rw [h] <;> simp [abs_of_pos ha]
  have hsq : (σ * a) ^ 2 = s := by rcases hσ with h | h <;> rw [h, hsd] <;> ring
  have hser := sm_ser (x := σ * a) (by rw [hσa]; linarith only [ha1])
  rw [hσa, hsq] at hser
  have h22 : a ^ 22 / 2 ^ 69 ≤ a / 2 ^ 153 := by
    have : a ^ 21 ≤ (1 / 16) ^ 21 := pow_le_pow_left₀ ha.le ha1.le 21
    have e : a ^ 22 = a * a ^ 21 := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left this ha.le
    norm_num at this ⊢; linarith only [this]
  -- `y = |e^x - 1| = σ·(e^x - 1)` and its range
  have hb := Real.abs_exp_sub_one_sub_id_le (x := σ * a) (by rw [hσa]; linarith only [ha1])
  rw [show (σ * a) ^ 2 = a ^ 2 by rw [hsq]] at hb
  have ha2 : a ^ 2 ≤ a / 16 := by nlinarith only [ha, ha1]
  set E := Real.exp (σ * a) - 1 with hEd
  have hyE : |E| = σ * E ∧ a * (15 / 16) ≤ σ * E := by
    have hb' := abs_le.1 hb
    rcases hσ with h | h <;> rw [h] at hb' ⊢
    · have : 0 ≤ E := by rw [hEd]; linarith only [hb'.1, ha2, ha]
      exact ⟨by rw [abs_of_nonneg this, one_mul], by linarith only [hb'.1, ha2]⟩
    · have : E ≤ 0 := by rw [hEd]; linarith only [hb'.2, ha2, ha]
      exact ⟨by rw [abs_of_nonpos this]; ring, by linarith only [hb'.2, ha2]⟩
  rw [hyE.1]
  -- `P` and `V`
  have eCe : thCe s = 1 / ((2 * 0).factorial : ℝ) + s * (1 / ((2 * 1).factorial : ℝ) +
      s * thCRP (fun k => 2 * k) 2 9 s) := rfl
  have eSo : thSo s = 1 / ((2 * 0 + 1).factorial : ℝ) + s * thCRP (fun k => 2 * k + 1) 1 10 s := rfl
  have hC2 := Mathri.Sinh.thCRP_le (fun k => 2 * k) hs0 hs1 9 2
  have hC0 := Mathri.Sinh.thCRP_nonneg (fun k => 2 * k) hs0 9 2
  have hS0 := Mathri.Sinh.thCRP_nonneg (fun k => 2 * k + 1) hs0 10 1
  norm_num [Nat.factorial] at eCe eSo
  have hCe1 : thCe s - 1 ≤ s := by
    have : s * thCRP (fun k => 2 * k) 2 9 s ≤ 1 / 2 := by nlinarith only [hC2, hs1, hs0]
    rw [eCe]; nlinarith only [this, hs0]
  have hSo1' : 1 ≤ thSo s := by rw [eSo]; nlinarith only [hS0, hs0]
  have hHc : (thHc U : ℝ) * 128 ≤ 2 ^ 197 + 8 * a * 2 ^ 190 + 512 := by
    have := (abs_le.1 eC).2
    have : s ≤ a / 16 := by rw [hsd]; nlinarith only [ha, ha1]
    nlinarith only [‹(thHc U : ℝ) - 2 ^ 190 * thCe s ≤ 4›, hCe1, this]
  have hHc0 : (2 : ℝ) ^ 197 ≤ (thHc U : ℝ) * 128 := by
    have hCe : 1 + s / 2 ≤ thCe s := by
      rw [eCe]; have : 0 ≤ s * (s * thCRP (fun k => 2 * k) 2 9 s) := by positivity
      nlinarith only [this, hs0]
    have hs54 : 1 / 2 ^ 108 ≤ s := by
      have : (1 / 2 ^ 54 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha0 2
      rw [hsd]; norm_num at this ⊢; linarith only [this]
    have := (abs_le.1 eC).1
    nlinarith only [this, hCe, hs54]
  have hSo1 : thSo s ≤ 2 := Mathri.Sinh.thCRP_le (fun k => 2 * k + 1) hs0 hs1 11 0
  have hSo0 : 0 ≤ thSo s := Mathri.Sinh.thCRP_nonneg (fun k => 2 * k + 1) hs0 11 0
  have hHs : (thHs U : ℝ) ≤ 2 ^ 190 * 2 + 4 := by linarith only [(abs_le.1 eS).2, hSo1]
  have hY1r : ((A * thHs U / 2 ^ 183 : ℕ) : ℝ) ≤ 2 ^ 197 / 4 := by
    nlinarith only [hy1, hHs, ha, ha1]
  -- the two signs
  have key : ∀ P : ℕ, (P : ℝ) = ((A * thHs U / 2 ^ 183 : ℕ) : ℝ) + σ * ((thHc U : ℝ) * 128 - 2 ^ 197) →
      smV sg A = P / 2 ^ 7 →
      2 ^ 134 ≤ smV sg A ∧ smV sg A < 2 ^ 192 ∧
        |(smV sg A : ℝ) / 2 ^ 190 - σ * E| ≤ σ * E / 2 ^ 120 := by
    intro P hP hV
    have hV1 : (smV sg A : ℝ) * 128 ≤ P := by
      have := Nat.div_mul_le_self P (2 ^ 7); rw [← hV] at this
      have : ((smV sg A * 2 ^ 7 : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast this
      push_cast at this; linarith only [this]
    have hV2 : (P : ℝ) < (smV sg A : ℝ) * 128 + 128 := by
      have := Nat.lt_div_mul_add (a := P) (show 0 < 2 ^ 7 by positivity); rw [← hV] at this
      have : ((P : ℕ) : ℝ) < ((smV sg A * 2 ^ 7 + 2 ^ 7 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith only [this]
    obtain ⟨k1, k2, k3⟩ := smS_core (a := a) (Ce := thCe s) (So := thSo s) (Hc := thHc U)
      (Hs := thHs U) (y1 := ((A * thHs U / 2 ^ 183 : ℕ) : ℝ)) (P := P) (V := smV sg A) (y := σ * E)
      (ε := σ * E - (a * thSo s + σ * (thCe s - 1))) σ hσ ha0 ha1.le eC eS hy1 hy2 hP hV1 hV2
      (by ring)
      (by
        have : |σ * E - (a * thSo s + σ * (thCe s - 1))| = |E - (thCe s - 1 + σ * a * thSo s)| := by
          rcases hσ with h | h <;> rw [h]
          · ring_nf
          · rw [show -1 * E - (a * thSo s + -1 * (thCe s - 1)) = -(E - (thCe s - 1 + -1 * a * thSo s))
              by ring, abs_neg]
        rw [this]; rw [mul_assoc] at hser ⊢; exact hser.trans h22)
      hyE.2
    refine ⟨by exact_mod_cast k2, ?_, k1⟩
    have hE1 : σ * E ≤ 1 := by
      have t := abs_sub_abs_le_abs_sub E (σ * a)
      rw [hσa] at t
      rw [← hyE.1]; linarith only [t, hb, ha1, ha2]
    have : (smV sg A : ℝ) < 2 ^ 192 := by linarith only [k3, hE1]
    exact_mod_cast this
  have hY1l : 8 * a * 2 ^ 190 + 512 ≤ ((A * thHs U / 2 ^ 183 : ℕ) : ℝ) := by
    have := (abs_le.1 eS).1
    have h1 : 2 ^ 190 - 4 ≤ (thHs U : ℝ) := by linarith only [this, hSo1']
    have h2 : 128 * a * (2 ^ 190 - 4) ≤ 128 * a * thHs U := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (513 : ℝ) ≤ a * 2 ^ 190 := by
      have : (1 / 2 ^ 54 : ℝ) * 2 ^ 190 ≤ a * 2 ^ 190 := by gcongr
      norm_num at this ⊢; linarith only [this]
    linarith only [hy2, h2, h3]
  have hX199 : (smXY A).1 < 2 ^ 199 := by
    rw [hX]
    have : ((thHc U * 128 : ℕ) : ℝ) < ((2 ^ 199 : ℕ) : ℝ) := by
      push_cast; linarith only [hHc, ha1]
    exact_mod_cast this
  have hY199 : (smXY A).2 < 2 ^ 199 := by
    rw [hY]
    have : ((A * thHs U / 2 ^ 183 : ℕ) : ℝ) < ((2 ^ 199 : ℕ) : ℝ) := by
      push_cast; linarith only [hY1r]
    exact_mod_cast this
  refine ⟨hX199, hY199, ?_⟩
  by_cases hs : sg = true
  · have hσv : σ = -1 := by rw [hσd, ite_eq_left hs]
    have hle : (smXY A).1 ≤ (smXY A).2 + 2 ^ 197 := by
      rw [hX, hY]
      have : ((thHc U * 128 : ℕ) : ℝ) ≤ ((A * thHs U / 2 ^ 183 + 2 ^ 197 : ℕ) : ℝ) := by
        push_cast; linarith only [hHc, hY1l]
      exact_mod_cast this
    refine key ((smXY A).2 + 2 ^ 197 - (smXY A).1) ?_ (by unfold smV; rw [ite_eq_left hs])
    rw [Nat.cast_sub hle, hσv, hX, hY]; push_cast; ring
  · have hσv : σ = 1 := by rw [hσd, ite_eq_right hs]
    have hle : 2 ^ 197 ≤ (smXY A).2 + (smXY A).1 := by
      rw [hX, hY]
      have : ((2 ^ 197 : ℕ) : ℝ) ≤ ((A * thHs U / 2 ^ 183 + thHc U * 128 : ℕ) : ℝ) := by
        push_cast; linarith only [hHc0, hY1l, ha]
      exact_mod_cast this
    refine key ((smXY A).2 + (smXY A).1 - 2 ^ 197) ?_ (by unfold smV; rw [ite_eq_right hs])
    rw [Nat.cast_sub hle, hσv, hX, hY]; push_cast; ring

end Mathri.Exp2m1
