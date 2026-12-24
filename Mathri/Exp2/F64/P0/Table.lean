/-
Tables for the fast binary64 `exp2` paths:

* `p0TabOK T`: interleaved 256-entry table `[Th[0], Trel[0], …, Th[255], Trel[255]]` (512 words)
  with `1 ≤ h ≤ 1.995`, `|r| ≤ 2^-53`, `Th[0] = 1`, `Trel[0] = 0`, and `h·(1 + r)` within
  `2^-64` (relatively) of `2^(j/256)` (`p0Tab_spec`), for `exp2_p0`.
* `crTab0OK T`: interleaved 64-entry table `[T0h[0], T0r[0], …, T0h[63], T0r[63]]` (128 words)
  with `1 ≤ h ≤ 1.9785`, `|r| ≤ 2^-53`, `T0h[0] = 1`, `T0r[0] = 0`, and `h·(1 + r)` within
  `2^-100` (relatively) of `2^(j/64)` (`crTab0_spec`), for pre-scaled `exp2_cr` / `exp2_in`.
-/
module

public import Mathri.Exp2.F64.Table

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 5000

/-- Truncate a nonnegative rational to `2^-k` resolution (`≤ x < truncQ x k + 2^-k`), keeping
denominators small before taking high powers in `decide +kernel`. -/
def truncQ (x : ℚ) (k : ℕ) : ℚ :=
  ((x.num * (2 : ℤ) ^ k) / (x.den : ℤ) : ℤ) / (2 : ℚ) ^ k

/-- `truncQ x k` is `x` rounded down to a multiple of `2^-k`. -/
theorem truncQ_bounds {x : ℚ} {k : ℕ} :
    (truncQ x k : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (truncQ x k : ℝ) + 1 / 2 ^ k := by
  have hd : (0 : ℤ) < x.den := Int.natCast_pos.mpr x.pos
  have hdR : (0 : ℝ) < (x.den : ℝ) := by exact_mod_cast hd
  have hkR : (0 : ℝ) < 2 ^ k := by positivity
  set q : ℤ := (x.num * (2 : ℤ) ^ k) / (x.den : ℤ)
  have h1 : q * (x.den : ℤ) ≤ x.num * (2 : ℤ) ^ k := Int.ediv_mul_le _ hd.ne'
  have h2 : x.num * (2 : ℤ) ^ k < (q + 1) * (x.den : ℤ) := by
    have := Int.emod_lt_of_pos (x.num * (2 : ℤ) ^ k) hd
    have hdiv := Int.mul_ediv_add_emod (x.num * (2 : ℤ) ^ k) (x.den : ℤ)
    linarith only [this, hdiv]
  have h1R : (q : ℝ) * (x.den : ℝ) ≤ (x.num : ℝ) * 2 ^ k := by exact_mod_cast h1
  have h2R : (x.num : ℝ) * 2 ^ k ≤ ((q : ℝ) + 1) * (x.den : ℝ) := by
    have : (x.num : ℝ) * 2 ^ k < ((q : ℝ) + 1) * (x.den : ℝ) := by exact_mod_cast h2
    linarith only [this]
  have hxR : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := by rw [Rat.cast_def]
  have htR : (truncQ x k : ℝ) = (q : ℝ) / 2 ^ k := by
    unfold truncQ; push_cast; rfl
  rw [hxR, htR]
  constructor
  · rw [div_le_div_iff₀ hkR hdR]; linarith only [h1R]
  · rw [show (q : ℝ) / 2 ^ k + 1 / 2 ^ k = ((q : ℝ) + 1) / 2 ^ k by ring,
      div_le_div_iff₀ hdR hkR]
    linarith only [h2R]

/-- Interleaved 256-entry `(Th, Trel)` table check for `exp2_p0`. -/
def p0TabOK (T : List (BitVec 64)) : Bool :=
  T.length == 512 && (List.range 256).all fun j =>
    match ExecFloat.Binary.toRat? (tabW T (2 * j)),
          ExecFloat.Binary.toRat? (tabW T (2 * j + 1)) with
    | some h, some r =>
        let v := h * (1 + r)
        let q := truncQ v 70
        decide (1 ≤ h) && decide (h ≤ 1995 / 1000) && decide (|r| ≤ 1 / 2 ^ 53) &&
        (j != 0 || (h == 1 && r == 0)) &&
        decide ((q * (1 - 1 / 2 ^ 65)) ^ 256 ≤ 2 ^ j) &&
        decide ((2 : ℚ) ^ j ≤ ((q + 1 / 2 ^ 70) * (1 + 1 / 2 ^ 65)) ^ 256)
    | _, _ => false

set_option maxRecDepth 10000 in
theorem p0Tab_spec {T : List (BitVec 64)} (h : p0TabOK T = true) :
    T.length = 512 ∧ ∀ j < 256,
      Fin64 (tabW T (2 * j)) ∧ Fin64 (tabW T (2 * j + 1)) ∧
      1 ≤ val (tabW T (2 * j)) ∧ val (tabW T (2 * j)) ≤ 1995 / 1000 ∧
      |val (tabW T (2 * j + 1))| ≤ 1 / 2 ^ 53 ∧
      (j = 0 → val (tabW T (2 * j)) = 1 ∧ val (tabW T (2 * j + 1)) = 0) ∧
      |val (tabW T (2 * j)) * (1 + val (tabW T (2 * j + 1))) - (2 : ℝ) ^ ((j : ℝ) / 256)| ≤
        val (tabW T (2 * j)) * (1 + val (tabW T (2 * j + 1))) / 2 ^ 64 := by
  unfold p0TabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hT, h⟩ := h
  refine ⟨hT, fun j hj => ?_⟩
  have hj' := h j hj
  generalize hv : ExecFloat.Binary.toRat? (tabW T (2 * j)) = o at hj'
  generalize hw : ExecFloat.Binary.toRat? (tabW T (2 * j + 1)) = o' at hj'
  cases o with
  | none => exact absurd hj' (by simp)
  | some a =>
  cases o' with
  | none => exact absurd hj' (by simp)
  | some b =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hj'
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h0⟩, h4⟩, h5⟩ := hj'
    have hf : Fin64 (tabW T (2 * j)) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (tabW T (2 * j))) hv
    have hf' : Fin64 (tabW T (2 * j + 1)) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (tabW T (2 * j + 1))) hw
    have hval : val (tabW T (2 * j)) = a := ExecFloat.Binary.toReal_of_toRat?_eq_some hv
    have hval' : val (tabW T (2 * j + 1)) = b := ExecFloat.Binary.toReal_of_toRat?_eq_some hw
    rw [hval, hval']
    have h1' : (1 : ℝ) ≤ a := by exact_mod_cast h1
    have h2' : (a : ℝ) ≤ 1995 / 1000 := by
      have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
    have h3' : |(b : ℝ)| ≤ 1 / 2 ^ 53 := by
      have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
    have hv1 : (1 / 2 : ℝ) ≤ (a : ℝ) * (1 + b) := by
      have := (abs_le.1 h3').1
      nlinarith only [h1', this]
    obtain ⟨hq1, hq2⟩ := truncQ_bounds (x := a * (1 + b)) (k := 70)
    push_cast at hq1 hq2
    have h4' : ((truncQ (a * (1 + b)) 70 : ℝ) * (1 - 1 / 2 ^ 65)) ^ 256 ≤ 2 ^ j := by
      have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
    have h5' : (2 : ℝ) ^ j ≤ (((truncQ (a * (1 + b)) 70 : ℝ) + 1 / 2 ^ 70) * (1 + 1 / 2 ^ 65)) ^ 256 := by
      have := (Rat.cast_le (K := ℝ)).2 h5; push_cast at this; exact this
    have hlo : ((a : ℝ) * (1 + b) * (1 - 1 / 2 ^ 64)) ^ 256 ≤ 2 ^ j := by
      have hm : (a : ℝ) * (1 + b) * (1 - 1 / 2 ^ 64) ≤
          (truncQ (a * (1 + b)) 70 : ℝ) * (1 - 1 / 2 ^ 65) := by
        linarith only [hq2, hv1]
      exact (pow_le_pow_left₀ (by linarith only [hv1]) hm 256).trans h4'
    have hhi : (2 : ℝ) ^ j ≤ ((a : ℝ) * (1 + b) * (1 + 1 / 2 ^ 64)) ^ 256 := by
      have hm : ((truncQ (a * (1 + b)) 70 : ℝ) + 1 / 2 ^ 70) * (1 + 1 / 2 ^ 65) ≤
          (a : ℝ) * (1 + b) * (1 + 1 / 2 ^ 64) := by
        linarith only [hq1, hv1]
      exact h5'.trans (pow_le_pow_left₀ (by linarith only [hq2, hv1]) hm 256)
    obtain ⟨l, r⟩ := Mathri.Real.two_rpow_div_mem (j := j) (N := 256) (by norm_num)
      (by linarith only [hv1]) hlo hhi
    push_cast at l r
    refine ⟨hf, hf', h1', h2', h3', fun hj0 => ?_, ?_⟩
    · rcases h0 with h0 | ⟨ha1, hb0⟩
      · exact absurd hj0 h0
      · rw [ha1, hb0]; norm_num
    · rw [abs_le]; constructor <;> linarith only [l, r]

/-- Interleaved 64-entry `(T0h, T0r)` table check for pre-scaled `exp2_cr` / `exp2_in`. -/
def crTab0OK (T : List (BitVec 64)) : Bool :=
  T.length == 128 && (List.range 64).all fun j =>
    match ExecFloat.Binary.toRat? (tabW T (2 * j)),
          ExecFloat.Binary.toRat? (tabW T (2 * j + 1)) with
    | some h, some r =>
        let v := h * (1 + r)
        let q := truncQ v 105
        decide (1 ≤ h) && decide (h ≤ 19785 / 10000) && decide (|r| ≤ 1 / 2 ^ 53) &&
        (j != 0 || (h == 1 && r == 0)) &&
        decide ((q * (1 - 1 / 2 ^ 101)) ^ 64 ≤ 2 ^ j) &&
        decide ((2 : ℚ) ^ j ≤ ((q + 1 / 2 ^ 105) * (1 + 1 / 2 ^ 101)) ^ 64)
    | _, _ => false

set_option maxRecDepth 10000 in
theorem crTab0_spec {T : List (BitVec 64)} (h : crTab0OK T = true) :
    T.length = 128 ∧ ∀ j < 64,
      Fin64 (tabW T (2 * j)) ∧ Fin64 (tabW T (2 * j + 1)) ∧
      1 ≤ val (tabW T (2 * j)) ∧ val (tabW T (2 * j)) ≤ 19785 / 10000 ∧
      |val (tabW T (2 * j + 1))| ≤ 1 / 2 ^ 53 ∧
      (j = 0 → val (tabW T (2 * j)) = 1 ∧ val (tabW T (2 * j + 1)) = 0) ∧
      |val (tabW T (2 * j)) * (1 + val (tabW T (2 * j + 1))) - (2 : ℝ) ^ ((j : ℝ) / 64)| ≤
        val (tabW T (2 * j)) * (1 + val (tabW T (2 * j + 1))) / 2 ^ 100 := by
  unfold crTab0OK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hT, h⟩ := h
  refine ⟨hT, fun j hj => ?_⟩
  have hj' := h j hj
  generalize hv : ExecFloat.Binary.toRat? (tabW T (2 * j)) = o at hj'
  generalize hw : ExecFloat.Binary.toRat? (tabW T (2 * j + 1)) = o' at hj'
  cases o with
  | none => exact absurd hj' (by simp)
  | some a =>
  cases o' with
  | none => exact absurd hj' (by simp)
  | some b =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hj'
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h0⟩, h4⟩, h5⟩ := hj'
    have hf : Fin64 (tabW T (2 * j)) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (tabW T (2 * j))) hv
    have hf' : Fin64 (tabW T (2 * j + 1)) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (tabW T (2 * j + 1))) hw
    have hval : val (tabW T (2 * j)) = a := ExecFloat.Binary.toReal_of_toRat?_eq_some hv
    have hval' : val (tabW T (2 * j + 1)) = b := ExecFloat.Binary.toReal_of_toRat?_eq_some hw
    rw [hval, hval']
    have h1' : (1 : ℝ) ≤ a := by exact_mod_cast h1
    have h2' : (a : ℝ) ≤ 19785 / 10000 := by
      have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
    have h3' : |(b : ℝ)| ≤ 1 / 2 ^ 53 := by
      have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
    have hv1 : (1 / 2 : ℝ) ≤ (a : ℝ) * (1 + b) := by
      have := (abs_le.1 h3').1
      nlinarith only [h1', this]
    obtain ⟨hq1, hq2⟩ := truncQ_bounds (x := a * (1 + b)) (k := 105)
    push_cast at hq1 hq2
    have h4' : ((truncQ (a * (1 + b)) 105 : ℝ) * (1 - 1 / 2 ^ 101)) ^ 64 ≤ 2 ^ j := by
      have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
    have h5' : (2 : ℝ) ^ j ≤ (((truncQ (a * (1 + b)) 105 : ℝ) + 1 / 2 ^ 105) * (1 + 1 / 2 ^ 101)) ^ 64 := by
      have := (Rat.cast_le (K := ℝ)).2 h5; push_cast at this; exact this
    have hlo : ((a : ℝ) * (1 + b) * (1 - 1 / 2 ^ 100)) ^ 64 ≤ 2 ^ j := by
      have hm : (a : ℝ) * (1 + b) * (1 - 1 / 2 ^ 100) ≤
          (truncQ (a * (1 + b)) 105 : ℝ) * (1 - 1 / 2 ^ 101) := by
        linarith only [hq2, hv1]
      exact (pow_le_pow_left₀ (by linarith only [hv1]) hm 64).trans h4'
    have hhi : (2 : ℝ) ^ j ≤ ((a : ℝ) * (1 + b) * (1 + 1 / 2 ^ 100)) ^ 64 := by
      have hm : ((truncQ (a * (1 + b)) 105 : ℝ) + 1 / 2 ^ 105) * (1 + 1 / 2 ^ 101) ≤
          (a : ℝ) * (1 + b) * (1 + 1 / 2 ^ 100) := by
        linarith only [hq1, hv1]
      exact h5'.trans (pow_le_pow_left₀ (by linarith only [hq2, hv1]) hm 64)
    obtain ⟨l, r⟩ := Mathri.Real.two_rpow_div_mem (j := j) (N := 64) (by norm_num)
      (by linarith only [hv1]) hlo hhi
    push_cast at l r
    refine ⟨hf, hf', h1', h2', h3', fun hj0 => ?_, ?_⟩
    · rcases h0 with h0 | ⟨ha1, hb0⟩
      · exact absurd hj0 h0
      · rw [ha1, hb0]; norm_num
    · rw [abs_le]; constructor <;> linarith only [l, r]

end Mathri.Exp2
