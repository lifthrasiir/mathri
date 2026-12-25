/-
The row kernel of `sinf`, `cosf`, `sinpif` and `cospif` in round-to-nearest: `sin(π(j/64 + r))` for
`0 ≤ j < 128` and `|r| ≤ 2^-7 + 2^-16`, by one polynomial in `r` per `j` whose eight coefficients are
one row of `TS`. The program (`ksinIR`), its Lean model (`ksin`) and its error (`ksin_err`),
`7·2^-53` relative.

The table is checked against the enclosures of `sin(jπ/128)` (`Sin.TableEncl`) and of `π`
(`ts_ok`), by the kernel.
-/
module

public import Mathri.Sin.F32.CR.RowData
public import Mathri.F64.Ops
import Mathri.Sin.F32.CR.RowEnt
import Mathri.Sin.F32.CR.RowKernel
import Mathri.Sin.F32.CR.Table
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- The coefficient `i` of the row at `i8 = 8j`. -/
def cf (i8 : BitVec 32) (i : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (TS.getD ((i8 + i).toNat % TS.length) 0).toNat

/-- The kernel at the row that starts at the entry `i8`. -/
def ksin (i8 : BitVec 32) (r : Binary64) : Binary64 :=
  let r2 := r * r
  let r4 := r2 * r2
  let p01 := ExecFloat.Binary.fma (cf i8 1#32) r (cf i8 0#32)
  let p23 := ExecFloat.Binary.fma (cf i8 3#32) r (cf i8 2#32)
  let p45 := ExecFloat.Binary.fma (cf i8 5#32) r (cf i8 4#32)
  let p67 := ExecFloat.Binary.fma (cf i8 7#32) r (cf i8 6#32)
  let lo := ExecFloat.Binary.fma p23 r2 p01
  let hi := ExecFloat.Binary.fma p67 r2 p45
  ExecFloat.Binary.fma hi r4 lo

/-- The coefficient `i` of the row that starts at the entry `a`. -/
def cfIR {Γ : List Ty} (a : Exp Γ .u32) (i : BitVec 32) : Exp Γ .f64 :=
  .ofBits64 (.table "" TS (.iadd a (.word i)))

/-- The kernel, with the row's first entry at variable 0 and `r` at variable 1. -/
def ksinIR {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "sin(pi*(j/64 + r)) by a degree-7 polynomial in r whose coefficients are row j;") <|
  .note (.rem "Estrin's scheme on pairs.") <|
  .let_ "r2" (.mul64 (v# 1) (v# 1))
  (.let_ "r4" (.mul64 (v# 0) (v# 0))
  (.let_ "p01" (.fma64 (cfIR (v# 2) 1#32) (v# 3) (cfIR (v# 2) 0#32))
  (.let_ "p23" (.fma64 (cfIR (v# 3) 3#32) (v# 4) (cfIR (v# 3) 2#32))
  (.let_ "p45" (.fma64 (cfIR (v# 4) 5#32) (v# 5) (cfIR (v# 4) 4#32))
  (.let_ "p67" (.fma64 (cfIR (v# 5) 7#32) (v# 6) (cfIR (v# 5) 6#32))
  (.let_ "lo" (.fma64 (v# 2) (v# 5) (v# 3))
  (.let_ "hi" (.fma64 (v# 1) (v# 6) (v# 2))
    (.fma64 (v# 0) (v# 6) (v# 1)))))))))

theorem ksinIR_eval {Γ : List Ty} (pool : Nat → Binary32) (i8 : BitVec 32) (r : Binary64)
    (ρ : Env Γ) : ksinIR.evalP pool (.cons i8 (.cons r ρ)) = ksin i8 r := rfl

/-! ## The table -/

/-- The entry `n = 8j + i` of the table. -/
private def idxOK (w n : ℕ) : Bool :=
  let r := crRefl (2 * (n / 8))
  if n % 8 % 2 = 0 then
    entOK w ((n % 8 / 2 % 2 == 1) ^^ (r.2.1 == -1)) (piLo.getD (n % 8) 0) (piHi.getD (n % 8) 0) r.1
  else entOK w ((n % 8 / 2 % 2 == 1) ^^ (r.2.2 == -1)) (piLo.getD (n % 8) 0) (piHi.getD (n % 8) 0) (64 - r.1)

private theorem ts_len : TS.length = 1024 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem ts_ok : allOK idxOK TS 0 = true := by decide +kernel

private theorem coef_eq (S C : ℝ) {i : ℕ} (hi : i < 8) :
    coef S C i = ((if i / 2 % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ℝ) *
      (Real.pi ^ i / i.factorial * if i % 2 = 0 then S else C) := by
  interval_cases i <;> norm_num [coef, Nat.factorial]

/-- **The table**: every coefficient, and the least nonzero `|sin(πj/64)|`. -/
private theorem row_spec {j : ℕ} (hj : j < 128) :
    (Real.sin (Real.pi * (j / 64)) = 0 ∨ 0.04906 ≤ |Real.sin (Real.pi * (j / 64))|) ∧
    ∀ i < 8, Fin64 (ExecFloat.Binary.ofNatBits (TS.getD (8 * j + i) 0).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (TS.getD (8 * j + i) 0).toNat : Binary64) -
        coef (Real.sin (Real.pi * (j / 64))) (Real.cos (Real.pi * (j / 64))) i| ≤
      εc * |coef (Real.sin (Real.pi * (j / 64))) (Real.cos (Real.pi * (j / 64))) i| := by
  obtain ⟨hk, hS, hC⟩ := crRefl_spec (i := 2 * j) (by omega)
  have hkk : (crRefl (2 * j)).1 = 0 ∨ 2 ≤ (crRefl (2 * j)).1 := by
    unfold crRefl; split_ifs <;> simp only <;> omega
  have hσ : (crRefl (2 * j)).2.1 = 1 ∨ (crRefl (2 * j)).2.1 = -1 := by
    unfold crRefl; split_ifs <;> simp
  have hτ : (crRefl (2 * j)).2.2 = 1 ∨ (crRefl (2 * j)).2.2 = -1 := by
    unfold crRefl; split_ifs <;> simp
  rw [cos_refl hk] at hC
  rw [show ((2 * j : ℕ) : ℝ) * Real.pi / 128 = Real.pi * (j / 64) by push_cast; ring] at hS hC
  have h : ∀ i < 8, idxOK (TS.getD (8 * j + i) 0).toNat (8 * j + i) = true := by
    intro i hi
    have := allOK_spec ts_ok (i := 8 * j + i) (by rw [ts_len]; omega)
    rwa [zero_add] at this
  have hd : ∀ i < 8, (8 * j + i) / 8 = j ∧ (8 * j + i) % 8 = i := fun i hi => by omega
  have sgn : ∀ {ρ : ℤ} (b : Bool), ρ = 1 ∨ ρ = -1 →
      (if (b ^^ (ρ == -1)) = true then -1 else 1 : ℝ) = (if b = true then -1 else 1) * ρ := by
    rintro ρ (_ | _) (rfl | rfl) <;> norm_num
  refine ⟨?_, ?_⟩
  · rcases hkk with h0 | h0
    · left; rw [hS, h0]; simp
    · right
      have hσa : |((crRefl (2 * j)).2.1 : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
      rw [hS, abs_mul, hσa, one_mul]
      have b : ∀ k < 65, 2 ≤ k → 4906 * 2 ^ 80 ≤ sinLo.getD k 0 * 100000 := by decide +kernel
      have b' := (Nat.cast_le (α := ℝ)).2 (b _ (by omega) h0)
      push_cast at b'
      refine le_trans ?_ ((sin_bounds (by omega)).1.trans (le_abs_self _))
      rw [le_div_iff₀ (by positivity)]
      linarith only [b']
  · intro i hi
    obtain ⟨p1, p2⟩ := pi_bounds hi
    have g := h i hi
    simp only [idxOK, (hd i hi).1, (hd i hi).2] at g
    have hc : (if (i / 2 % 2 == 1) = true then -1 else 1 : ℝ) =
        ((if i / 2 % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ℝ) := by
      rcases Nat.mod_two_eq_zero_or_one (i / 2) with e | e <;> simp [e]
    rw [coef_eq _ _ hi, ← hc]
    split_ifs at g with hp
    · have g := entOK_spec (TS.getD (8 * j + i) 0).isLt (by omega) p1 p2 g
      rw [sgn _ hσ, mul_assoc, mul_left_comm (((crRefl (2 * j)).2.1 : ℤ) : ℝ), ← hS] at g
      simp only [hp, ↓reduceIte]
      exact g
    · have g := entOK_spec (TS.getD (8 * j + i) 0).isLt (by omega) p1 p2 g
      rw [sgn _ hτ, mul_assoc, mul_left_comm (((crRefl (2 * j)).2.2 : ℤ) : ℝ), ← hC] at g
      simp only [hp, ↓reduceIte]
      exact g

/-! ## The kernel -/

theorem cf_eq {i8 i : BitVec 32} {j k : ℕ} (hi8 : i8.toNat = 8 * j) (hi : i.toNat = k) (hj : j < 128)
    (hk : k < 8) : cf i8 i = ExecFloat.Binary.ofNatBits (TS.getD (8 * j + k) 0).toNat := by
  have hl := ts_len
  rw [cf, hl, BitVec.toNat_add, hi8, hi, Nat.mod_eq_of_lt (by omega : 8 * j + k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega)]

private theorem coef_le (x : ℝ) {i : ℕ} (hi : i < 8) :
    |coef (Real.sin x) (Real.cos x) i| ≤ 700 := by
  have h1 := Real.pi_lt_d2
  rw [coef_eq _ _ hi, abs_mul, abs_mul]
  have a1 : |((if i / 2 % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ℝ)| = 1 := by split_ifs <;> simp
  have a2 : |if i % 2 = 0 then Real.sin x else Real.cos x| ≤ 1 := by
    split_ifs
    exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
  have a3 : |Real.pi ^ i / i.factorial| ≤ 700 := by
    rw [abs_of_nonneg (by positivity)]
    have hf : (1 : ℝ) ≤ i.factorial := by exact_mod_cast i.factorial_pos
    have h2 : Real.pi ^ i ≤ 4 ^ i := pow_le_pow_left₀ Real.pi_pos.le (by linarith only [h1]) i
    refine (div_le_div_of_nonneg_right h2 (by positivity)).trans ?_
    interval_cases i <;> norm_num [Nat.factorial]
  rw [a1, one_mul]
  exact (mul_le_mul a3 a2 (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- **The kernel**: finite, and within `7·2^-53` relative (and `100η`) of `sin(π(j/64 + r))`. -/
theorem ksin_err {i8 : BitVec 32} {j : ℕ} (hi8 : i8.toNat = 8 * j) (hj : j < 128) {r : Binary64}
    (hr : Fin64 r) (hrb : |val r| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16) :
    Fin64 (ksin i8 r) ∧ |val (ksin i8 r) - Real.sin (Real.pi * (j / 64 + val r))| ≤
      7 / 2 ^ 53 * |Real.sin (Real.pi * (j / 64 + val r))| + 100 * η := by
  obtain ⟨hS, hT⟩ := row_spec hj
  have hc : ∀ (b : BitVec 32) (i : ℕ), b.toNat = i → i < 8 → Fin64 (cf i8 b) ∧
      |val (cf i8 b)| ≤ 2 ^ 10 ∧ val (cf i8 b) =
        val (ExecFloat.Binary.ofNatBits (TS.getD (8 * j + i) 0).toNat : Binary64) := by
    intro b i hb hi
    obtain ⟨f, e⟩ := hT i hi
    rw [cf_eq hi8 hb hj hi]
    refine ⟨f, ?_, rfl⟩
    have m := coef_le (Real.pi * (j / 64)) hi
    have hε : ((εc : ℚ) : ℝ) ≤ 1 / 10 := by norm_num [εc]
    have a := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.ofNatBits
      (TS.getD (8 * j + i) 0).toNat : Binary64)) (coef (Real.sin (Real.pi * (j / 64)))
        (Real.cos (Real.pi * (j / 64))) i)
    have b := mul_le_mul hε m (abs_nonneg _) (by norm_num)
    linarith only [a, b, e, m]
  obtain ⟨f0, m0, v0⟩ := hc 0#32 0 rfl (by norm_num)
  obtain ⟨f1, m1, v1⟩ := hc 1#32 1 rfl (by norm_num)
  obtain ⟨f2, m2, v2⟩ := hc 2#32 2 rfl (by norm_num)
  obtain ⟨f3, m3, v3⟩ := hc 3#32 3 rfl (by norm_num)
  obtain ⟨f4, m4, v4⟩ := hc 4#32 4 rfl (by norm_num)
  obtain ⟨f5, m5, v5⟩ := hc 5#32 5 rfl (by norm_num)
  obtain ⟨f6, m6, v6⟩ := hc 6#32 6 rfl (by norm_num)
  obtain ⟨f7, m7, v7⟩ := hc 7#32 7 rfl (by norm_num)
  have hr1 : |val r| ≤ 1 / 100 := hrb.trans (by norm_num)
  have hr1' : |val r| ≤ 1 := hr1.trans (by norm_num)
  obtain ⟨fr2, mr2, er2⟩ := mul_step hr hr hr1 hr1
  obtain ⟨fr4, mr4, er4⟩ := mul_step fr2 fr2 mr2 mr2
  obtain ⟨g01, n01, e01⟩ := fma_step f1 hr f0 (k := 10) (by norm_num) m1 hr1' m0
  obtain ⟨g23, n23, e23⟩ := fma_step f3 hr f2 (k := 10) (by norm_num) m3 hr1' m2
  obtain ⟨g45, n45, e45⟩ := fma_step f5 hr f4 (k := 10) (by norm_num) m5 hr1' m4
  obtain ⟨g67, n67, e67⟩ := fma_step f7 hr f6 (k := 10) (by norm_num) m7 hr1' m6
  obtain ⟨glo, nlo, elo⟩ := fma_step g23 fr2 g01 (k := 12) (by norm_num) n23 (mr2.trans (by norm_num)) n01
  obtain ⟨ghi, nhi, ehi⟩ := fma_step g67 fr2 g45 (k := 12) (by norm_num) n67 (mr2.trans (by norm_num)) n45
  obtain ⟨gy, -, ey⟩ := fma_step ghi fr4 glo (k := 14) (by norm_num) nhi (mr4.trans (by norm_num)) nlo
  refine ⟨gy, ?_⟩
  rw [mul_add, Real.sin_add]
  rw [v0, v1] at e01
  rw [v2, v3] at e23
  rw [v4, v5] at e45
  rw [v6, v7] at e67
  exact row_err (Real.sin_sq_add_cos_sq _) hS hrb (by positivity)
    (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    (c := fun i => val (ExecFloat.Binary.ofNatBits (TS.getD (8 * j + i) 0).toNat : Binary64))
    (fun i hi => (hT i hi).2) er2 er4 e01 e23 e45 e67 elo ehi ey

/-- `π|r|` against the sine, for errors of `r` relative to `r`. -/
theorem phi_le_sin {j : ℕ} (hj : j < 128) {r : ℝ} (hr : |r| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16) :
    Real.pi * |r| ≤ 2 * |Real.sin (Real.pi * (j / 64 + r))| := by
  obtain ⟨hS, -⟩ := row_spec hj
  have hφ := phi_le hr
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * (j / 64))
  obtain ⟨p1, p2⟩ := parts_le h1 hS hφ
  rw [mul_add, Real.sin_add]
  rw [abs_mul, abs_of_pos Real.pi_pos] at hφ
  rcases hS with h0 | h0
  · rw [h0] at h1 p2 ⊢
    have hC : |Real.cos (Real.pi * (j / 64))| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; linarith only [h1]
    rw [abs_mul, hC, abs_mul, abs_of_pos Real.pi_pos] at p2
    linarith only [p2, abs_nonneg (0 * Real.cos (Real.pi * r) +
      Real.cos (Real.pi * (j / 64)) * Real.sin (Real.pi * r))]
  · linarith only [p1, h0, hφ]

end Mathri.Sin.Row
