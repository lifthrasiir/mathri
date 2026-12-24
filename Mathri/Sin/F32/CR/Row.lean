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
import Mathri.F64.Bits
import Mathri.Sin.F32.CR.RowKernel
import Mathri.Sin.F32.CR.Table
import Mathri.Sin.TableEncl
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
  .ofBits64 (.table TS (.iadd a (.word i)))

/-- The kernel, with the row's first entry at variable 0 and `r` at variable 1. -/
def ksinIR {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .let_ (.mul64 (v# 1) (v# 1))
  (.let_ (.mul64 (v# 0) (v# 0))
  (.let_ (.fma64 (cfIR (v# 2) 1#32) (v# 3) (cfIR (v# 2) 0#32))
  (.let_ (.fma64 (cfIR (v# 3) 3#32) (v# 4) (cfIR (v# 3) 2#32))
  (.let_ (.fma64 (cfIR (v# 4) 5#32) (v# 5) (cfIR (v# 4) 4#32))
  (.let_ (.fma64 (cfIR (v# 5) 7#32) (v# 6) (cfIR (v# 5) 6#32))
  (.let_ (.fma64 (v# 2) (v# 5) (v# 3))
  (.let_ (.fma64 (v# 1) (v# 6) (v# 2))
    (.fma64 (v# 0) (v# 6) (v# 1)))))))))

theorem ksinIR_eval {Γ : List Ty} (pool : Nat → Binary32) (i8 : BitVec 32) (r : Binary64)
    (ρ : Env Γ) : ksinIR.evalP pool (.cons i8 (.cons r ρ)) = ksin i8 r := rfl

/-! ## The table -/

/-- One entry `w`, with `s` its sign (`true` for `-`): a normal word, or `0`, within `εc` of
`π^i/i!·sin(kπ/128)` in magnitude. -/
private def entOK (w : ℕ) (s : Bool) (i k : ℕ) : Bool :=
  if w = 0 then sinHi.getD k 0 == 0 && sinLo.getD k 0 == 0 else
    let v := (2 ^ 52 + w % 2 ^ 52) * 2 ^ (w / 2 ^ 52 % 2048 - 895) * (1000 * 2 ^ 53)
    decide (w / 2 ^ 63 = if s then 1 else 0) && decide (895 ≤ w / 2 ^ 52 % 2048) &&
      decide (w / 2 ^ 52 % 2048 < 2047) &&
      decide ((1000 * 2 ^ 53 - 1001) * (piHi.getD i 0 * sinHi.getD k 0) ≤ v) &&
      decide (v ≤ (1000 * 2 ^ 53 + 1001) * (piLo.getD i 0 * sinLo.getD k 0))

/-- The entry `n = 8j + i` of the table. -/
private def idxOK (w n : ℕ) : Bool :=
  let r := crRefl (2 * (n / 8))
  if n % 8 % 2 = 0 then entOK w ((n % 8 / 2 % 2 == 1) ^^ (r.2.1 == -1)) (n % 8) r.1
  else entOK w ((n % 8 / 2 % 2 == 1) ^^ (r.2.2 == -1)) (n % 8) (64 - r.1)

private def allOK : List (BitVec 64) → ℕ → Bool
  | [], _ => true
  | w :: l, n => idxOK w.toNat n && allOK l (n + 1)

private theorem allOK_spec {l : List (BitVec 64)} {n : ℕ} (h : allOK l n = true) {i : ℕ}
    (hi : i < l.length) : idxOK (l.getD i 0).toNat (n + i) = true := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons w l ih =>
    simp only [allOK, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [List.getD_cons_succ, show n + (i + 1) = n + 1 + i by omega]
      exact ih h.2 (by simpa using hi)

private theorem ts_len : TS.length = 1024 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem ts_ok : allOK TS 0 = true := by decide +kernel

private theorem sin_bounds {k : ℕ} (hk : k < 65) :
    ((sinLo.getD k 0 : ℕ) : ℝ) / 2 ^ 80 ≤ Real.sin (k * Real.pi / 128) ∧
      Real.sin (k * Real.pi / 128) ≤ ((sinHi.getD k 0 : ℕ) : ℝ) / 2 ^ 80 := by
  have h : ∀ k < 65, ((sinLo.getD k 0 : ℕ) : ℚ) / 2 ^ 80 ≤ TableEncl.sLo.getD k 0 ∧
      TableEncl.sHi.getD k 0 ≤ ((sinHi.getD k 0 : ℕ) : ℚ) / 2 ^ 80 := by decide +kernel
  obtain ⟨e1, e2⟩ := TableEncl.encl k hk
  have h1 := (Rat.cast_le (K := ℝ)).2 (h k hk).1
  have h2 := (Rat.cast_le (K := ℝ)).2 (h k hk).2
  push_cast at h1 h2
  exact ⟨h1.trans e1, e2.trans h2⟩

private theorem pi_bounds {i : ℕ} (hi : i < 8) :
    ((piLo.getD i 0 : ℕ) : ℝ) / 2 ^ 100 ≤ Real.pi ^ i / i.factorial ∧
      Real.pi ^ i / i.factorial ≤ ((piHi.getD i 0 : ℕ) : ℝ) / 2 ^ 100 := by
  have h : ∀ i < 8, ((piLo.getD i 0 : ℕ) : ℚ) / 2 ^ 100 ≤ Mathri.Real.piLo96 ^ i / i.factorial ∧
      Mathri.Real.piHi96 ^ i / i.factorial ≤ ((piHi.getD i 0 : ℕ) : ℚ) / 2 ^ 100 := by
    decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).2 (h i hi).1
  have h2 := (Rat.cast_le (K := ℝ)).2 (h i hi).2
  push_cast at h1 h2
  have p0 : (0 : ℝ) ≤ Mathri.Real.piLo96 := by norm_num [Mathri.Real.piLo96]
  have hfac : (0 : ℝ) ≤ (i.factorial : ℝ) := by positivity
  exact ⟨h1.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ p0 Mathri.Real.piLo96_le i) hfac),
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ Real.pi_pos.le Mathri.Real.le_piHi96 i) hfac).trans
      h2⟩

private theorem entOK_spec {w : ℕ} {s : Bool} {i k : ℕ} (hw : w < 2 ^ 64) (hi : i < 8) (hk : k < 65)
    (h : entOK w s i k = true) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits w : Binary64) -
        (if s then -1 else 1) * (Real.pi ^ i / i.factorial * Real.sin (k * Real.pi / 128))| ≤
          εc * |(if s then -1 else 1) * (Real.pi ^ i / i.factorial * Real.sin (k * Real.pi / 128))| := by
  obtain ⟨s1, s2⟩ := sin_bounds hk
  obtain ⟨p1, p2⟩ := pi_bounds hi
  unfold entOK at h
  by_cases h0 : w = 0
  · rw [ite_eq_left h0] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, Nat.cast_zero, zero_div] at s2
    rw [h.2, Nat.cast_zero, zero_div] at s1
    have e : Real.sin (k * Real.pi / 128) = 0 := by
      exact le_antisymm s2 s1
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [h0, e, v]
    exact ⟨f, by simp⟩
  · rw [ite_eq_right h0] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hs, hE⟩, hE'⟩, h1⟩, h2⟩ := h
    have hwe : w = (if s then 2 ^ 63 else 0) + w / 2 ^ 52 % 2048 * 2 ^ 52 + w % 2 ^ 52 := by
      clear h1 h2 s1 s2 p1 p2
      cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hs ⊢ <;> omega
    obtain ⟨f, v⟩ := val_ofNatBits_normal s (w / 2 ^ 52 % 2048) (w % 2 ^ 52) (by omega) hE'
      (Nat.mod_lt _ (by positivity))
    rw [← hwe] at f v
    refine ⟨f, ?_⟩
    rw [v]
    generalize w / 2 ^ 52 % 2048 = E at *
    generalize 2 ^ 52 + w % 2 ^ 52 = M at *
    obtain ⟨n, rfl⟩ : ∃ n, E = 895 + n := ⟨E - 895, by omega⟩
    rw [Nat.add_sub_cancel_left] at h1 h2
    have hz : (2 : ℝ) ^ (((895 + n : ℕ) : ℤ) - 1075) = 2 ^ n / 2 ^ 180 := by
      rw [show ((895 + n : ℕ) : ℤ) - 1075 = (n : ℤ) - (180 : ℕ) by push_cast; ring,
        zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    rw [hz]
    have h1' := (Nat.cast_le (α := ℝ)).2 h1
    have h2' := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at h1' h2'
    have s0 : (0 : ℝ) ≤ ((sinLo.getD k 0 : ℕ) : ℝ) / 2 ^ 80 := by positivity
    have p0 : (0 : ℝ) ≤ Real.pi ^ i / i.factorial := by positivity
    have l1 := mul_le_mul p1 s1 s0 p0
    have l2 := mul_le_mul p2 s2 (s0.trans s1) (p0.trans p2)
    have hX0 := mul_nonneg p0 (s0.trans s1)
    set X := Real.pi ^ i / i.factorial * Real.sin (k * Real.pi / 128)
    have hεc : ((εc : ℚ) : ℝ) = 1001 / 1000 / 2 ^ 53 := by norm_num [εc]
    have hsa : |(if s then -1 else 1 : ℝ)| = 1 := by cases s <;> simp
    rw [mul_assoc, ← mul_sub, abs_mul, abs_mul, hsa, one_mul, one_mul, abs_of_nonneg hX0, hεc, abs_le]
    generalize ((sinLo.getD k 0 : ℕ) : ℝ) = a at *
    generalize ((sinHi.getD k 0 : ℕ) : ℝ) = b at *
    generalize ((piLo.getD i 0 : ℕ) : ℝ) = c at *
    generalize ((piHi.getD i 0 : ℕ) : ℝ) = d at *
    rw [show (M : ℝ) * (2 ^ n / 2 ^ 180) = M * 2 ^ n / 2 ^ 180 by ring]
    rw [show c / 2 ^ 100 * (a / 2 ^ 80) = c * a / 2 ^ 180 by ring] at l1
    rw [show d / 2 ^ 100 * (b / 2 ^ 80) = d * b / 2 ^ 180 by ring] at l2
    generalize (M : ℝ) * 2 ^ n = V at *
    generalize c * a = A at *
    generalize d * b = B at *
    constructor <;> linarith only [h1', h2', l1, l2]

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
    have g := h i hi
    simp only [idxOK, (hd i hi).1, (hd i hi).2] at g
    have hc : (if (i / 2 % 2 == 1) = true then -1 else 1 : ℝ) =
        ((if i / 2 % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ℝ) := by
      rcases Nat.mod_two_eq_zero_or_one (i / 2) with e | e <;> simp [e]
    rw [coef_eq _ _ hi, ← hc]
    split_ifs at g with hp
    · have g := entOK_spec (TS.getD (8 * j + i) 0).isLt hi (by omega) g
      rw [sgn _ hσ, mul_assoc, mul_left_comm (((crRefl (2 * j)).2.1 : ℤ) : ℝ), ← hS] at g
      simp only [hp, ↓reduceIte]
      exact g
    · have g := entOK_spec (TS.getD (8 * j + i) 0).isLt hi (by omega) g
      rw [sgn _ hτ, mul_assoc, mul_left_comm (((crRefl (2 * j)).2.2 : ℤ) : ℝ), ← hC] at g
      simp only [hp, ↓reduceIte]
      exact g

/-! ## The kernel -/

theorem cf_eq {i8 i : BitVec 32} {j k : ℕ} (hi8 : i8.toNat = 8 * j) (hi : i.toNat = k) (hj : j < 128)
    (hk : k < 8) : cf i8 i = ExecFloat.Binary.ofNatBits (TS.getD (8 * j + k) 0).toNat := by
  have hl := ts_len
  rw [cf, hl, BitVec.toNat_add, hi8, hi, Nat.mod_eq_of_lt (by omega : 8 * j + k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega)]

private theorem fma_step {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    {k : ℕ} (hk : k ≤ 100)
    (ma : |val a| ≤ 2 ^ k) (mb : |val b| ≤ 1) (mc : |val c| ≤ 2 ^ k) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧ |val (ExecFloat.Binary.fma a b c)| ≤ 2 ^ (k + 2) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
        1 / 2 ^ 53 * |val a * val b + val c| + η := by
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hs : |val a * val b + val c| ≤ 2 ^ (k + 1) := by
    have h1 := abs_add_le (val a * val b) (val c)
    have h2 : |val a * val b| ≤ 2 ^ k := by
      rw [abs_mul]; exact (mul_le_mul ma mb (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
    rw [pow_succ]
    linarith only [h1, h2, mc]
  have hf := fma_fin ha hb hc (hs.trans (by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)))
  have he : |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
      1 / 2 ^ 53 * |val a * val b + val c| + η := by
    rw [fma_val hf, ← hu]; exact roundAt_err _
  refine ⟨hf, ?_, he⟩
  have h3 := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c)
  have hη : η ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have h4 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rw [pow_succ] at hs
  rw [pow_add]
  linarith only [h3, he, hs, hη, h4]

private theorem mul_step {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (ma : |val a| ≤ 1 / 100)
    (mb : |val b| ≤ 1 / 100) :
    Fin64 (a * b) ∧ |val (a * b)| ≤ 1 / 100 ∧
      |val (a * b) - val a * val b| ≤ 1 / 2 ^ 53 * |val a * val b| + η := by
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hs : |val a * val b| ≤ 1 / 10000 := by
    rw [abs_mul]; exact (mul_le_mul ma mb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hf := mul_fin ha hb (hs.trans (by
    exact le_trans (by norm_num) (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023))))
  have he : |val (a * b) - val a * val b| ≤ 1 / 2 ^ 53 * |val a * val b| + η := by
    rw [mul_val hf, ← hu]; exact roundAt_err _
  refine ⟨hf, ?_, he⟩
  have h3 := abs_sub_abs_le_abs_sub (val (a * b)) (val a * val b)
  have hη : η ≤ 1 / 1024 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -10)).trans (by norm_num)
  linarith only [h3, he, hs, hη]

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

end Mathri.Sin.Row
