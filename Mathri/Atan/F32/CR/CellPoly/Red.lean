/-
The reduction of `mathri_atanf_cr` (`Mathri.Atan.F32.CR.CellPoly.Fn`) on the word `w` of
`a = |x|`, `2^-12 ≤ a < ∞`, in any rounding mode (`acpRed_spec`): the computed `h` is finite and
within `δ = 2^-51 + 2^-100` (`0` for `a < 2^-6`) relatively of the rational

    hx = a                        a < 2^-6           (i = 0, C[0] = 0)
       = (a - c)/(1 + a·c)        2^-6 ≤ a < 64      (c = C[i], 1 ≤ i ≤ 192)
       = -1/a                     a ≥ 64             (i = 193)

and `arctan a = base + arctan hx` with `base = 0`, `arctan c`, `π/2`. Also `2^-200 ≤ |hx| ≤
1/64 + 2^-29`, and `|hx| ≤ arctan a / 15` for `a ≥ 2^-6`.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Fn
public import Mathri.Atan.F32.CR.CellPoly.RedReal
import Mathri.F32.Bits
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The value of a word `w` with a nonzero exponent field, below `2^31`. -/
def acpAQ (w : ℕ) : ℚ := ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℚ) * 2 ^ (((w / 2 ^ 23 : ℕ) : ℤ) - 150)

/-- The centre `C[i]`: `0`, then `2^e·(1 + (2j + 1)/32 + 2^-28)` for `k = i + 1935`, the binade
`e = k/16 - 127` and the top four bits `j = k mod 16` of the significand. -/
def acpCQ (i : ℕ) : ℚ :=
  if i = 0 then 0 else
    ((2 ^ 28 + (2 * ((i + 1935) % 16) + 1) * 2 ^ 23 + 1 : ℕ) : ℚ) *
      2 ^ ((((i + 1935) / 16 : ℕ) : ℤ) - 155)

/-- The index of the word `w` of `a`. -/
def acpIx (w : ℕ) : ℕ :=
  if w < 0x3c800000 then 0 else if w < 0x42800000 then w / 2 ^ 19 - 1935 else 193

/-- The exact reduced argument. -/
def acpHQ (w : ℕ) : ℚ :=
  if w < 0x3c800000 then acpAQ w
  else if w < 0x42800000 then
    (acpAQ w - acpCQ (acpIx w)) / (1 + acpAQ w * acpCQ (acpIx w))
  else -1 / acpAQ w

/-- The angle the table entry approximates. -/
noncomputable def acpBase (w : ℕ) : ℝ :=
  if w < 0x3c800000 then 0
  else if w < 0x42800000 then arctan (acpCQ (acpIx w)) else π / 2

/-- The checks of the centres. -/
def acpCOK (C : List (BitVec 64)) : Bool :=
  C.length == 256 && (List.range 193).all fun i => decodes (C.getD i 0).toNat (acpCQ i)

/-! ## The words -/

theorem acpIdx_eq {w : ℕ} (hw : w < 0x7f800000) :
    acpIdx (BitVec.ofNat 32 w) = BitVec.ofNat 32 (acpIx w) := by
  have hw32 : (BitVec.ofNat 32 w).toNat = w := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold acpIdx acpIx
  simp only [hw32, show (0x3c800000#32).toNat = 0x3c800000 from rfl,
    show (0x42800000#32).toNat = 0x42800000 from rfl]
  split_ifs with h1 h2
  · rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, hw32, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  · rfl

/-- The binary32 of a word of `[2^-12, ∞)`, and its binary64. -/
theorem acpA_spec (m : Mode) {w : ℕ} (hw0 : 0x39800000 ≤ w) (hw1 : w < 0x7f800000) :
    Fin64 (extM m (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 w).toNat)) ∧
      val (extM m (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 w).toNat)) = (acpAQ w : ℝ) := by
  have hw32 : (BitVec.ofNat 32 w).toNat = w := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e : w = (if (false : Bool) then 2 ^ 31 else 0) + w / 2 ^ 23 * 2 ^ 23 + w % 2 ^ 23 := by
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
  obtain ⟨hf, hv⟩ := F32.val32_ofNatBits_normal false (w / 2 ^ 23) (w % 2 ^ 23) (by omega)
    (by omega) (Nat.mod_lt _ (by norm_num))
  rw [← e] at hf hv
  rw [hw32]
  obtain ⟨f, v⟩ := extM_spec m hf
  refine ⟨f, ?_⟩
  rw [v, hv, acpAQ]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  push_cast; ring

/-! ## The middle entries -/

/-- The rational facts of a word of `[2^-6, 64)`: `a = 32·A·P`, `c = M·P`, `P = 2^(E-155)`. -/
private theorem acp_mid_words {w : ℕ} (hw0 : 0x3c800000 ≤ w) (hw1 : w < 0x42800000) :
    ∃ (A M : ℕ) (N : ℤ) (E : ℕ), (acpAQ w : ℝ) = ((32 * A : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 155) ∧
      (acpCQ (acpIx w) : ℝ) = (M : ℝ) * 2 ^ ((E : ℤ) - 155) ∧ 2 ^ 23 ≤ A ∧ A < 2 ^ 24 ∧
      2 ^ 28 ≤ M ∧ M < 2 ^ 29 ∧ (N : ℝ) = ((32 * A : ℕ) : ℝ) - M ∧ N ≠ 0 ∧ |N| ≤ 2 ^ 23 + 1 ∧
      121 ≤ E ∧ E ≤ 132 ∧ 1 ≤ acpIx w ∧ acpIx w ≤ 192 := by
  have hix : acpIx w = w / 2 ^ 19 - 1935 := by
    unfold acpIx; rw [ite_eq_right (by omega), ite_eq_left hw1]
  have hk : acpIx w + 1935 = w / 2 ^ 19 := by omega
  obtain ⟨E, hE⟩ : ∃ E, E = w / 2 ^ 23 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = w % 2 ^ 23 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = w / 2 ^ 19 % 16 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = w % 2 ^ 19 := ⟨_, rfl⟩
  have hFjl : F = j * 2 ^ 19 + l := by omega
  have hEk : w / 2 ^ 19 / 16 = E := by omega
  refine ⟨2 ^ 23 + F, 2 ^ 28 + (2 * j + 1) * 2 ^ 23 + 1, 32 * (l : ℤ) - 2 ^ 23 - 1, E, ?_, ?_,
    by omega, by omega, by omega, by omega, ?_, by omega, ?_, by omega, by omega, by omega,
    by omega⟩
  · rw [acpAQ, ← hE, ← hF]
    push_cast
    rw [show ((E : ℕ) : ℤ) - 150 = (((E : ℕ) : ℤ) - 155) + 5 by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  · rw [acpCQ, ite_eq_right (by omega), hk, hEk, ← hj]
    push_cast; ring
  · have h1 : (F : ℝ) = (j : ℝ) * 2 ^ 19 + l := by exact_mod_cast hFjl
    push_cast
    rw [h1]; ring
  · rw [abs_le]; constructor <;> omega

/-- **The reduction of a middle entry.** -/
theorem acpRed_mid (m : Mode) (W : ACPWords) (hC : acpCOK W.C = true) {w : ℕ}
    (hw0 : 0x3c800000 ≤ w) (hw1 : w < 0x42800000) :
    Fin64 (acpRedM m W (BitVec.ofNat 32 w)) ∧
      |val (acpRedM m W (BitVec.ofNat 32 w)) - (acpHQ w : ℝ)| ≤ acpδ * |(acpHQ w : ℝ)| ∧
      1 / 2 ^ 47 ≤ |(acpHQ w : ℝ)| ∧ |(acpHQ w : ℝ)| ≤ 1 / 64 + 1 / 2 ^ 29 ∧
      |(acpHQ w : ℝ)| ≤ arctan (acpAQ w) / 15 ∧
      arctan (acpAQ w) = acpBase w + arctan (acpHQ w) := by
  obtain ⟨A, M, N, E, ha, hc, hA0, hA1, hM0, hM1, hN, hN0, hN1, hE0, hE1, hi0, hi1⟩ :=
    acp_mid_words hw0 hw1
  set P : ℝ := 2 ^ ((E : ℤ) - 155) with hP
  have hPp : 0 < P := by positivity
  have hP0 : 1 / 2 ^ 34 ≤ P := by
    rw [hP, show (1 : ℝ) / 2 ^ 34 = 2 ^ (-34 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hP1 : P ≤ 1 / 2 ^ 23 := by
    rw [hP, show (1 : ℝ) / 2 ^ 23 = 2 ^ (-23 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hA0' : (2 : ℝ) ^ 28 ≤ ((32 * A : ℕ) : ℝ) := by
    have : 2 ^ 28 ≤ 32 * A := by omega
    exact_mod_cast this
  have hA1' : ((32 * A : ℕ) : ℝ) ≤ 2 ^ 29 := by
    have : 32 * A ≤ 2 ^ 29 := by omega
    exact_mod_cast this
  have hM0' : (2 : ℝ) ^ 28 ≤ (M : ℝ) := by exact_mod_cast hM0
  have hM1' : (M : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hM1.le
  have hd : (acpAQ w : ℝ) - acpCQ (acpIx w) = (N : ℝ) * P := by rw [ha, hc, hN]; ring
  have hN0' : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : 1 ≤ |N| := Int.one_le_abs hN0
    exact_mod_cast this
  have hN1' : |(N : ℝ)| ≤ 2 ^ 23 + 1 := by exact_mod_cast hN1
  have hdabs : |(acpAQ w : ℝ) - acpCQ (acpIx w)| = |(N : ℝ)| * P := by
    rw [hd, abs_mul, abs_of_pos hPp]
  obtain ⟨hD, hb1, hb2, hb3⟩ := acp_mid_real (P := P) (a := (acpAQ w : ℝ))
    (c := (acpCQ (acpIx w) : ℝ)) hP0 hP1
    (by rw [ha]; exact mul_le_mul_of_nonneg_right hA0' hPp.le)
    (by rw [ha]; exact mul_le_mul_of_nonneg_right hA1' hPp.le)
    (by rw [hc]; exact mul_le_mul_of_nonneg_right hM0' hPp.le)
    (by rw [hc]; exact mul_le_mul_of_nonneg_right hM1' hPp.le)
    (by rw [hdabs]; nlinarith only [hN0', hPp])
    (by rw [hdabs]; exact mul_le_mul_of_nonneg_right hN1' hPp.le)
  have ha64 : (acpAQ w : ℝ) ≤ 64 := by
    have h1 : (acpAQ w : ℝ) ≤ 2 ^ 29 * P := by rw [ha]; exact mul_le_mul_of_nonneg_right hA1' hPp.le
    have h2 : (2 : ℝ) ^ 29 * P ≤ 2 ^ 29 * (1 / 2 ^ 23) := mul_le_mul_of_nonneg_left hP1 (by norm_num)
    linarith only [h1, h2, show (2 : ℝ) ^ 29 * (1 / 2 ^ 23) = 64 by norm_num]
  have hc64 : (acpCQ (acpIx w) : ℝ) ≤ 64 := by
    have h1 : (acpCQ (acpIx w) : ℝ) ≤ 2 ^ 29 * P := by
      rw [hc]; exact mul_le_mul_of_nonneg_right hM1' hPp.le
    have h2 : (2 : ℝ) ^ 29 * P ≤ 2 ^ 29 * (1 / 2 ^ 23) := mul_le_mul_of_nonneg_left hP1 (by norm_num)
    linarith only [h1, h2, show (2 : ℝ) ^ 29 * (1 / 2 ^ 23) = 64 by norm_num]
  have ha0 : (0 : ℝ) ≤ acpAQ w := by rw [ha]; positivity
  have hc0 : (0 : ℝ) ≤ acpCQ (acpIx w) := by rw [hc]; positivity
  have hHQ : (acpHQ w : ℝ) =
      ((acpAQ w : ℝ) - acpCQ (acpIx w)) / (1 + acpAQ w * acpCQ (acpIx w)) := by
    rw [acpHQ, ite_eq_right (by omega), ite_eq_left hw1]; push_cast; rfl
  -- the rounding
  have key : Fin64 (acpRedM m W (BitVec.ofNat 32 w)) ∧
      |val (acpRedM m W (BitVec.ofNat 32 w)) -
          ((acpAQ w : ℝ) - acpCQ (acpIx w)) / (1 + acpAQ w * acpCQ (acpIx w))| ≤
        acpδ * |((acpAQ w : ℝ) - acpCQ (acpIx w)) / (1 + acpAQ w * acpCQ (acpIx w))| := by
    have hw32 : (BitVec.ofNat 32 w).toNat = w := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨fa, va⟩ := acpA_spec m (by omega : 0x39800000 ≤ w) (by omega : w < 0x7f800000)
    simp only [acpCOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hC
    obtain ⟨hlen, hdec⟩ := hC
    obtain ⟨fc, vc⟩ := of_decodes (hdec (acpIx w) (by omega))
    have htab : acpTab W.C (acpIdx (BitVec.ofNat 32 w)) =
        ExecFloat.Binary.ofNatBits (W.C.getD (acpIx w) 0).toNat := by
      rw [acpIdx_eq (by omega), acpTab, hlen, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : acpIx w < 2 ^ 32), Nat.mod_eq_of_lt (by omega : acpIx w < 256)]
    have hcond : (BitVec.ofNat 32 w).toNat < (0x42800000#32).toNat := by
      rw [hw32]; exact hw1
    unfold acpRedM
    dsimp only
    rw [htab, ite_eq_left hcond]
    -- `a - c`, exact
    obtain ⟨fs, vs⟩ := subM_exact m fa fc
      (by
        rw [va, vc, hdabs]
        have : |(N : ℝ)| * P ≤ (2 ^ 23 + 1) * (1 / 2 ^ 23) :=
          mul_le_mul hN1' hP1 hPp.le (by norm_num)
        have h2 : (2 : ℝ) ^ 23 + 1 ≤ 2 ^ 24 := by norm_num
        have h3 : (2 : ℝ) ^ 24 * (1 / 2 ^ 23) ≤ 2 ^ (1023 : ℤ) := by norm_num
        nlinarith only [this, h2, h3])
      (by
        rw [va, vc, hd]
        exact onGrid_of_int N ((E : ℤ) - 155)
          (by have : |N| < 2 ^ 53 := lt_of_le_of_lt hN1 (by norm_num); exact this) (by omega))
    -- `a·c`, exact
    have hAM : A * M < 2 ^ 53 := by
      calc A * M < 2 ^ 24 * 2 ^ 29 := Nat.mul_lt_mul'' hA1 hM1
        _ = 2 ^ 53 := by norm_num
    have hprod : (acpAQ w : ℝ) * acpCQ (acpIx w) =
        (((A * M : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (2 * (E : ℤ) - 305) := by
      have e2 : (2 : ℝ) ^ (2 * (E : ℤ) - 305) = 32 * (P * P) := by
        rw [hP, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show (32 : ℝ) = 2 ^ (5 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      rw [ha, hc, e2]; push_cast; ring
    obtain ⟨fp, vp⟩ := mulM_exact m fa fc
      (by
        rw [va, vc, abs_of_nonneg (mul_nonneg ha0 hc0)]
        have : (acpAQ w : ℝ) * acpCQ (acpIx w) ≤ 64 * 64 := mul_le_mul ha64 hc64 hc0 (by norm_num)
        have h3 : (64 : ℝ) * 64 ≤ 2 ^ (1023 : ℤ) := by norm_num
        linarith only [this, h3])
      (by
        rw [va, vc, hprod]
        refine onGrid_of_int _ _ ?_ (by omega)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hAM)
    -- `1 + a·c`, rounded
    obtain ⟨f1, v1⟩ := of_decodes (w := wACPOne) (q := 1) (by decide +kernel)
    set D : ℝ := 1 + acpAQ w * acpCQ (acpIx w) with hDdef
    have hD1 : 1 ≤ D := by rw [hDdef]; nlinarith only [ha0, hc0]
    obtain ⟨fd, vd⟩ := addM_spec m f1 fp
      (by
        rw [v1, vp, va, vc]; push_cast
        rw [← hDdef, abs_of_pos (by linarith only [hD1])]
        have : D ≤ 1 + 64 * 64 := by
          rw [hDdef]; nlinarith only [ha64, hc64, ha0, hc0]
        have h3 : (1 : ℝ) + 64 * 64 ≤ 2 ^ (1023 : ℤ) := by norm_num
        linarith only [this, h3])
    have ed : |val (add64M m (f64w wACPOne) (mul64M m (extM m (ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 32 w).toNat)) (ExecFloat.Binary.ofNatBits (W.C.getD (acpIx w) 0).toNat))) - D|
          ≤ 1 / 2 ^ 52 * D := by
      have hz : (2 : ℝ) ^ (-1022 : ℤ) ≤ |D| := by
        rw [abs_of_pos (by linarith only [hD1])]
        exact le_trans (by norm_num) hD1
      have := roundAtM_relErr m hz
      have e1 : val (f64w wACPOne) + val (mul64M m (extM m (ExecFloat.Binary.ofNatBits
          (BitVec.ofNat 32 w).toNat)) (ExecFloat.Binary.ofNatBits (W.C.getD (acpIx w) 0).toNat)) = D := by
        rw [v1, vp, va, vc, hDdef]; push_cast; ring
      have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
      rw [show add64M m _ _ = ExecFloat.Binary.add _ _ m from rfl, vd, e1]
      rw [abs_of_pos (by linarith only [hD1] : (0 : ℝ) < D), hu] at this
      exact this
    -- the quotient
    have hn : val (sub64M m (extM m (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 w).toNat))
        (ExecFloat.Binary.ofNatBits (W.C.getD (acpIx w) 0).toNat)) =
          (acpAQ w : ℝ) - acpCQ (acpIx w) := by
      rw [show sub64M m _ _ = ExecFloat.Binary.sub _ _ m from rfl, vs, va, vc]
    set d := val (add64M m (f64w wACPOne) (mul64M m (extM m (ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 32 w).toNat)) (ExecFloat.Binary.ofNatBits (W.C.getD (acpIx w) 0).toNat)))
      with hd_def
    have hdpos : 1 / 2 ≤ d := by
      have := (abs_le.1 ed).1
      have h2 : 1 / 2 ^ 52 * D ≤ 1 / 2 * D := mul_le_mul_of_nonneg_right (by norm_num)
        (by linarith only [hD1])
      linarith only [this, h2, hD1]
    obtain ⟨fh, eh⟩ := divM_err m fs fd (by rw [← hd_def]; linarith only [hdpos])
      (by
        rw [← hd_def, show val (ExecFloat.Binary.sub _ _ m) = val (sub64M m
          (extM m (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 w).toNat))
          (ExecFloat.Binary.ofNatBits (W.C.getD (acpIx w) 0).toNat)) from rfl, hn, abs_div,
          abs_of_pos (show (0 : ℝ) < d by linarith only [hdpos])]
        rw [div_le_iff₀ (show (0 : ℝ) < d by linarith only [hdpos])]
        have : |(acpAQ w : ℝ) - acpCQ (acpIx w)| ≤ 64 := by
          rw [abs_le]; constructor <;> linarith only [ha64, hc64, ha0, hc0]
        have h3 : (64 : ℝ) ≤ 2 ^ (1023 : ℤ) * (1 / 2) := by norm_num
        have h4 : (2 : ℝ) ^ (1023 : ℤ) * (1 / 2) ≤ 2 ^ (1023 : ℤ) * d :=
          mul_le_mul_of_nonneg_left hdpos (by positivity)
        linarith only [this, h3, h4])
    refine ⟨fh, ?_⟩
    have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
    rw [hu, ← hd_def, show val (ExecFloat.Binary.sub _ _ m) = val (sub64M m
          (extM m (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 w).toNat))
          (ExecFloat.Binary.ofNatBits (W.C.getD (acpIx w) 0).toNat)) from rfl, hn] at eh
    exact acp_div_real hD1 ed eh hb3
  rw [hHQ]
  refine ⟨key.1, key.2, hb3, hb1, hb2, ?_⟩
  -- the angles
  rw [acpBase, ite_eq_right (by omega), ite_eq_left hw1]
  have hac : -1 < (acpAQ w : ℝ) * acpCQ (acpIx w) := by nlinarith only [ha0, hc0]
  have := Mathri.Real.arctan_sub_eq hac
  linarith only [this]

end Mathri.Atan
