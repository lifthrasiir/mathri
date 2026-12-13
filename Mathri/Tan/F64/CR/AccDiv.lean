/-
The quotient of the accurate path of the correctly rounded binary64 `tan`, on natural numbers.

The accurate kernels of `sin` and `cos` (`Mathri.Sin.c64Acc`, `Mathri.Cos.c64AccC`) give magnitudes
`Ns`, `Nc` in `[2^162, 2^225)`: `|sin x| ≈ Ns/2^224`, `|cos x| ≈ Nc/2^224`. Each is cut to its top
161 bits, `N = M·2^σ + δ` with `M ∈ [2^160, 2^161)`, `δ < 2^σ` (`tNm`, `tSh`), and the two are
divided by 136 steps of restoring division (`tDiv`), one bit of the quotient per step:

    R ← A;  Q ← 0;  repeat 136 times:  b ← (D ≤ R);  R ← 2·(R - b·D);  Q ← 2·Q + b

That makes `Q = ⌊2^135·A/D⌋ ∈ [2^134, 2^136)` (`tQuo_spec`), and `Q/2^135 · 2^(σs - σc)` is within
`2^-126` of `Ns/Nc`, relative (`tanQ_err`). The output word of `Q·2^64` (`c64Bits`), its exponent
moved by `25 + σs - σc`, rounds it (`tanBits`).
-/
module

public import Mathri.Sin.F64.CR.AccOut

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.F64 FloatLib.Floats Formats.BinaryInterchange FloatLib.Numerics

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Normalization -/

/-- The shift that leaves the top 161 bits of `N`. -/
def tSh (N : ℕ) : ℕ := N.log2 - 160

/-- The top 161 bits of `N`. -/
def tNm (N : ℕ) : ℕ := N / 2 ^ tSh N

theorem tNm_spec {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) :
    2 ^ 160 ≤ tNm N ∧ tNm N < 2 ^ 161 ∧ tSh N ≤ 64 ∧ tNm N * 2 ^ tSh N ≤ N ∧
      N < (tNm N + 1) * 2 ^ tSh N := by
  have hN0 : N ≠ 0 := by positivity
  have hL1 : 162 ≤ N.log2 := (Nat.le_log2 hN0).2 hlo
  have hL2 : N.log2 < 225 := (Nat.log2_lt hN0).2 hhi
  have hlg1 : 2 ^ N.log2 ≤ N := Nat.log2_self_le hN0
  have hlg2 : N < 2 ^ (N.log2 + 1) := Nat.lt_log2_self
  unfold tNm tSh
  set s := N.log2 - 160
  have e1 : 2 ^ N.log2 = 2 ^ 160 * 2 ^ s := by rw [← pow_add]; congr 1; omega
  have e2 : 2 ^ (N.log2 + 1) = 2 ^ 161 * 2 ^ s := by rw [← pow_add]; congr 1; omega
  refine ⟨?_, ?_, by omega, Nat.div_mul_le_self _ _, ?_⟩
  · rw [Nat.le_div_iff_mul_le (by positivity)]; rw [e1] at hlg1; exact hlg1
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [e2] at hlg2; exact hlg2
  · have := Nat.lt_div_mul_add (a := N) (show 0 < 2 ^ s by positivity)
    rw [add_mul, one_mul]; exact this

/-! ## Restoring division -/

/-- One step: if `D ≤ R`, a `1` bit, `R ← 2·(R - D)`; else a `0` bit, `R ← 2·R`. The bits
accumulate in `Q ← 2·Q + bit`. -/
def tStep (D : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if D ≤ p.1 then (2 * (p.1 - D), 2 * p.2 + 1) else (2 * p.1, 2 * p.2)

/-- `n` steps. -/
def tDiv (D : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | n + 1, p => tDiv D n (tStep D p)

theorem tDiv_add (D : ℕ) : ∀ (m n : ℕ) (p : ℕ × ℕ), tDiv D (m + n) p = tDiv D n (tDiv D m p)
  | 0, n, p => by simp [tDiv]
  | m + 1, n, p => by rw [Nat.add_right_comm, tDiv, tDiv, tDiv_add D m n]

/-- **Restoring division**: from `R < 2D`, after `n` steps `R' < 2D` and
`R' + 2D·Q' = 2^n·(R + 2D·Q)`. -/
private theorem tDiv_spec {D : ℕ} : ∀ (n : ℕ) (p : ℕ × ℕ), p.1 < 2 * D →
    (tDiv D n p).1 < 2 * D ∧ (tDiv D n p).1 + 2 * D * (tDiv D n p).2 = 2 ^ n * (p.1 + 2 * D * p.2)
  | 0, p, h => by simp [tDiv, h]
  | n + 1, p, h => by
      have hs : (tStep D p).1 < 2 * D ∧
          (tStep D p).1 + 2 * D * (tStep D p).2 = 2 * (p.1 + 2 * D * p.2) := by
        unfold tStep
        by_cases hDR : D ≤ p.1
        · simp only [hDR, ite_true]
          refine ⟨by omega, ?_⟩
          have : 2 * (p.1 - D) + 2 * D = 2 * p.1 := by omega
          nlinarith
        · simp only [hDR, ite_false]; refine ⟨by omega, by ring⟩
      obtain ⟨h1, h2⟩ := tDiv_spec n (tStep D p) hs.1
      refine ⟨h1, ?_⟩
      rw [tDiv, h2, hs.2, pow_succ]; ring

/-- The number of steps. -/
def tN : ℕ := 136

/-- The quotient of the accurate path: `⌊2^135·A/D⌋` (`tQuo_spec`). -/
def tQuo (A D : ℕ) : ℕ := (tDiv D tN (A, 0)).2

/-- **The quotient** is `⌊2^135·A/D⌋`, in `[2^134, 2^136)` for `A, D ∈ [2^160, 2^161)`. -/
theorem tQuo_spec {A D : ℕ} (hA1 : 2 ^ 160 ≤ A) (hA2 : A < 2 ^ 161) (hD1 : 2 ^ 160 ≤ D)
    (hD2 : D < 2 ^ 161) :
    tQuo A D * D ≤ 2 ^ 135 * A ∧ 2 ^ 135 * A < (tQuo A D + 1) * D ∧
      2 ^ 134 ≤ tQuo A D ∧ tQuo A D < 2 ^ 136 := by
  obtain ⟨h1, h2⟩ := tDiv_spec (D := D) tN (A, 0) (by simp only; omega)
  unfold tQuo
  simp only [mul_zero, add_zero] at h2
  set Q := (tDiv D tN (A, 0)).2
  set R := (tDiv D tN (A, 0)).1
  have e : R + 2 * (Q * D) = 2 * (2 ^ 135 * A) := by
    rw [show 2 * (2 ^ 135 * A) = 2 ^ tN * A by unfold tN; ring, ← h2]; ring
  have k1 : Q * D ≤ 2 ^ 135 * A := by omega
  have k2 : 2 ^ 135 * A < (Q + 1) * D := by rw [add_mul, one_mul]; omega
  refine ⟨k1, k2, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have : (Q + 1) * D ≤ 2 ^ 134 * D := Nat.mul_le_mul_right _ (by omega)
    have : 2 ^ 134 * D < 2 ^ 135 * A := by
      calc 2 ^ 134 * D < 2 ^ 134 * 2 ^ 161 := Nat.mul_lt_mul_of_pos_left hD2 (by positivity)
        _ = 2 ^ 135 * 2 ^ 160 := by norm_num
        _ ≤ 2 ^ 135 * A := Nat.mul_le_mul_left _ hA1
    omega
  · by_contra hc
    push Not at hc
    have : 2 ^ 136 * D ≤ Q * D := Nat.mul_le_mul_right _ hc
    have : 2 ^ 135 * A < 2 ^ 136 * D := by
      calc 2 ^ 135 * A < 2 ^ 135 * 2 ^ 161 := Nat.mul_lt_mul_of_pos_left hA2 (by positivity)
        _ = 2 ^ 136 * 2 ^ 160 := by norm_num
        _ ≤ 2 ^ 136 * D := Nat.mul_le_mul_left _ hD1
    omega

/-! ## The quotient's error -/

set_option maxHeartbeats 1000000 in
/-- **The quotient's error**: for `Ns, Nc ∈ [2^162, 2^225)`, `Q/2^128 · 2^σs/2^σc` is within
`2^-126·Ns/Nc` of `Ns/Nc` (`Q/2^135`, with the floor's error far below that). -/
theorem tanQ_err {Ns Nc : ℕ} (hs1 : 2 ^ 162 ≤ Ns) (hs2 : Ns < 2 ^ 225) (hc1 : 2 ^ 162 ≤ Nc)
    (hc2 : Nc < 2 ^ 225) :
    |(tQuo (tNm Ns) (tNm Nc) : ℝ) / 2 ^ 135 * 2 ^ tSh Ns / 2 ^ tSh Nc - (Ns : ℝ) / Nc| ≤
      (Ns : ℝ) / Nc / 2 ^ 126 := by
  obtain ⟨hA1, hA2, -, hA3, hA4⟩ := tNm_spec hs1 hs2
  obtain ⟨hD1, hD2, -, hD3, hD4⟩ := tNm_spec hc1 hc2
  obtain ⟨hq1, hq2, -, hq4⟩ := tQuo_spec hA1 hA2 hD1 hD2
  set A := tNm Ns
  set D := tNm Nc
  set Q := tQuo A D
  set es := tSh Ns
  set ec := tSh Nc
  have ps : (0 : ℝ) < 2 ^ es := by positivity
  have pc : (0 : ℝ) < 2 ^ ec := by positivity
  -- on the reals
  have rA1 : (2 : ℝ) ^ 160 ≤ A := by exact_mod_cast hA1
  have rD1 : (2 : ℝ) ^ 160 ≤ D := by exact_mod_cast hD1
  have rD2 : (D : ℝ) < 2 ^ 161 := by exact_mod_cast hD2
  have rQ : (Q : ℝ) < 2 ^ 136 := by exact_mod_cast hq4
  have rq1 : (Q : ℝ) * D ≤ 2 ^ 135 * A := by exact_mod_cast hq1
  have rq2 : (2 : ℝ) ^ 135 * A < (Q + 1) * D := by exact_mod_cast hq2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (Ns : ℝ) / 2 ^ es := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Nc : ℝ) / 2 ^ ec := ⟨_, rfl⟩
  have ra1 : (A : ℝ) ≤ a := by
    rw [ha, le_div_iff₀ ps]; exact_mod_cast hA3
  have ra2 : a < A + 1 := by
    rw [ha, div_lt_iff₀ ps]; exact_mod_cast hA4
  have rd1 : (D : ℝ) ≤ d := by
    rw [hd, le_div_iff₀ pc]; exact_mod_cast hD3
  have rd2 : d < D + 1 := by
    rw [hd, div_lt_iff₀ pc]; exact_mod_cast hD4
  have hd0 : 0 < d := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  -- `|Q·d - 2^135·a| ≤ 2^9·a`
  have k1 : (Q : ℝ) * d - 2 ^ 135 * a ≤ 2 ^ 9 * a := by
    have h1 : (Q : ℝ) * d ≤ Q * (D + 1) := mul_le_mul_of_nonneg_left rd2.le hQ0
    have h2 : (Q : ℝ) * (D + 1) = Q * D + Q := by ring
    have h3 : (2 : ℝ) ^ 135 * A ≤ 2 ^ 135 * a := by linarith
    have h4 : (2 : ℝ) ^ 136 ≤ 2 ^ 9 * a := by linarith
    linarith
  have k2 : -(2 ^ 9 * a) ≤ (Q : ℝ) * d - 2 ^ 135 * a := by
    have h1 : (Q : ℝ) * D ≤ Q * d := mul_le_mul_of_nonneg_left rd1 hQ0
    have h2 : ((Q : ℝ) + 1) * D = Q * D + D := by ring
    have h3 : (2 : ℝ) ^ 135 * a < 2 ^ 135 * A + 2 ^ 135 := by linarith
    have h4 : (2 : ℝ) ^ 161 + 2 ^ 135 ≤ 2 ^ 9 * a := by linarith
    linarith
  have key : |(Q : ℝ) / 2 ^ 135 - a / d| ≤ a / d / 2 ^ 126 := by
    have hd' : d ≠ 0 := ne_of_gt hd0
    rw [show (Q : ℝ) / 2 ^ 135 - a / d = (Q * d - 2 ^ 135 * a) / (2 ^ 135 * d) by
        rw [div_sub_div _ _ (by norm_num) hd'],
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 135 * d), div_le_iff₀ (by positivity)]
    have : a / d / 2 ^ 126 * (2 ^ 135 * d) = 2 ^ 9 * a := by
      rw [div_div, div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
    rw [this]
    exact abs_le.2 ⟨k2, k1⟩
  have e1 : (Ns : ℝ) / Nc = a / d * 2 ^ es / 2 ^ ec := by
    have hc0 : (Nc : ℝ) ≠ 0 := by positivity
    rw [ha, hd, div_div_div_eq, div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity)
      (by positivity)]
    ring
  have e2 : (Q : ℝ) / 2 ^ 135 * 2 ^ es / 2 ^ ec - a / d * 2 ^ es / 2 ^ ec =
      ((Q : ℝ) / 2 ^ 135 - a / d) * (2 ^ es / 2 ^ ec) := by ring
  rw [e1, e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ es / 2 ^ ec)]
  calc |(Q : ℝ) / 2 ^ 135 - a / d| * (2 ^ es / 2 ^ ec) ≤ a / d / 2 ^ 126 * (2 ^ es / 2 ^ ec) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = a / d * 2 ^ es / 2 ^ ec / 2 ^ 126 := by ring

/-! ## The output word -/

/-- Rounding a dyadic: `RN(N·2^k) = roundMantissaToLeadingBitEven N 52 · 2^(log₂N + k - 52)`. -/
private theorem round_dyadic64 (N : ℕ) (k : ℤ) (hk : -800 ≤ k) :
    Model.roundAt fmt ((N : ℝ) * (2 : ℝ) ^ k) =
      (Model.roundMantissaToLeadingBitEven N 52 : ℝ) * (2 : ℝ) ^ ((N.log2 : ℤ) + k - 52) := by
  have h := Model.roundAt_dyadic_normal fmt (FloatLib.Numerics.Dyadic.mk false N k) (by
    change (-1022 : ℤ) ≤ _; simp only; omega)
  simp only [FloatLib.Numerics.Dyadic.toReal_mk_false, ite_false, Bool.false_eq_true, one_mul] at h
  rw [h]
  rfl

/-- The word of `±RN(Q/2^135 · 2^σs/2^σc)`: the output word of `Q·2^64` (`c64Bits`, the value
`Q/2^160`), its exponent field moved by `25 + σs - σc`. -/
def tanBits (Q : ℕ) (s : Bool) (es ec : ℕ) : ℕ :=
  c64Bits (Q * 2 ^ 64) s + (es + 25) * 2 ^ 52 - ec * 2 ^ 52

theorem tanBits_spec {Q : ℕ} (hQ1 : 2 ^ 134 ≤ Q) (hQ2 : Q < 2 ^ 136) (s : Bool) {es ec : ℕ}
    (hes : es ≤ 64) (hec : ec ≤ 64) :
    tanBits Q s es ec < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (tanBits Q s es ec) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (tanBits Q s es ec) : Binary64) =
        (if s then -1 else 1) * Model.roundAt fmt ((Q : ℝ) / 2 ^ 135 * 2 ^ es / 2 ^ ec) := by
  set N := Q * 2 ^ 64 with hN
  have hN0 : N ≠ 0 := by positivity
  have hNlo : 2 ^ 198 ≤ N := by rw [hN, show (2 : ℕ) ^ 198 = 2 ^ 134 * 2 ^ 64 by norm_num]; omega
  have hNhi : N < 2 ^ 200 := by rw [hN, show (2 : ℕ) ^ 200 = 2 ^ 136 * 2 ^ 64 by norm_num]; omega
  set L := N.log2 with hL
  have hL1 : 198 ≤ L := (Nat.le_log2 hN0).2 hNlo
  have hL2 : L < 200 := (Nat.log2_lt hN0).2 hNhi
  have hH : roundShiftRightEven (shiftRightJam N (L - 63)) 11 = Model.roundMantissaToLeadingBitEven N 52 := by
    rw [show 11 = (L - 52) - (L - 63) by omega, roundShiftRightEven_shiftRightJam _ _ _ (by omega),
      Model.roundMantissaToLeadingBitEven]
    simp only [show (52 ≤ N.log2) = True from eq_true (by omega), ite_true]
    rfl
  set H := Model.roundMantissaToLeadingBitEven N 52 with hHdef
  have hH1 : 2 ^ 52 ≤ H := by
    have := Model.pow2_le_roundMantissaToLeadingBitEven N 52 hN0; simpa [Model.pow2] using this
  have hH2 : H ≤ 2 ^ 53 := by
    have := Model.roundMantissaToLeadingBitEven_le_pow2_succ N 52; simpa [Model.pow2] using this
  -- the real value
  have hv : (Q : ℝ) / 2 ^ 135 * 2 ^ es / 2 ^ ec = (N : ℝ) * (2 : ℝ) ^ ((es : ℤ) - ec - 199) := by
    rw [hN, zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    push_cast; field_simp; ring
  rw [hv, round_dyadic64 N _ (by omega), ← hL]
  have hw : tanBits Q s es ec = (if s then 2 ^ 63 else 0) + (L + 823 + es - ec) * 2 ^ 52 + H := by
    unfold tanBits c64Bits
    rw [← hN, ← hL, hH]
    split_ifs <;> omega
  rw [hw]
  rcases Nat.lt_or_ge H (2 ^ 53) with h | h
  · obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 824 + es - ec) (H - 2 ^ 52) (by omega) (by omega)
      (by omega)
    rw [show (if s then 2 ^ 63 else 0) + (L + 823 + es - ec) * 2 ^ 52 + H =
      (if s then 2 ^ 63 else 0) + (L + 824 + es - ec) * 2 ^ 52 + (H - 2 ^ 52) by split_ifs <;> omega]
    refine ⟨by split_ifs <;> omega, hf, ?_⟩
    have he : ((L + 824 + es - ec : ℕ) : ℤ) - 1075 = (L : ℤ) + ((es : ℤ) - ec - 199) - 52 := by
      push_cast [show ec ≤ L + 824 + es by omega]; ring
    rw [hv, show 2 ^ 52 + (H - 2 ^ 52) = H by omega, mul_assoc, he]
  · have hH53 : H = 2 ^ 53 := by omega
    obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 825 + es - ec) 0 (by omega) (by omega) (by norm_num)
    rw [show (if s then 2 ^ 63 else 0) + (L + 823 + es - ec) * 2 ^ 52 + H =
      (if s then 2 ^ 63 else 0) + (L + 825 + es - ec) * 2 ^ 52 + 0 by split_ifs <;> omega]
    refine ⟨by split_ifs <;> omega, hf, ?_⟩
    have he : ((L + 825 + es - ec : ℕ) : ℤ) - 1075 = ((L : ℤ) + ((es : ℤ) - ec - 199) - 52) + 1 := by
      push_cast [show ec ≤ L + 825 + es by omega]; ring
    rw [hv, ← hHdef, hH53, mul_assoc, he, zpow_add₀ (by norm_num)]
    rw [show ((2 ^ 52 + 0 : ℕ) : ℝ) = 2 ^ 52 by norm_num, show ((2 ^ 53 : ℕ) : ℝ) = 2 ^ 53 by norm_num]
    ring

end Mathri.Tan
