/-
The half-angle kernel of the binary32 `asinh` and `acosh` (`hrKer`): `F = log X = 2·artanh(N/M)`, with

    asinh, a = |x|:  r = √fma(a, a, 1),        N = a,  M = 1 + r,  X = r + a
    acosh:           M = x + 1,  r = √((x - 1)·M),  N = r,          X = r + x

    kk = (bits X + (3/8)·2^23) >> 52,  k = kk - 127,  P = 2^k      X = P·z, z in [0.8125, 1.625]
    s  = (k > 0 ? X - P : N)/(k > 0 ? X + P : M)                    X - P exact
    y  = haEnd(log 2, Q, k, s + s, s)

Near `F = 0`, where `k = 0`, `N/M` has a small relative error, and so has the result: `8·2^-53` in all
(`hrKer_spec`).
-/
module

public import Mathri.Asinh.F32.HalfPoly
public import Mathri.F32.Word
import Mathri.Asinh.HalfSel
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Asinh.F32

open Mathri.Log2 (d32)
open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `log 2`. -/
def wLn2h : Nat := 0x3f317218

/-- `3/8` of the exponent field's unit. -/
def wHrSel : BitVec 32 := 0x00300000#32

def hrKK (X : Binary32) : BitVec 32 := (wordOf X + wHrSel) >>> 23

/-- `(k > 0 ? a : b)`. -/
def hrSel (kk : BitVec 32) (a b : Binary32) : Binary32 :=
  if (0#32).toNat < (kk - 127#32).toNat then a else b

/-- The kernel for `k ≥ 1`, `K` the number `k` that it ends with. -/
def hrBig (Q : Binary32 → Binary32) (K X : Binary32) : Binary32 :=
  let s := (X - haP (hrKK X)) / (X + haP (hrKK X))
  haEnd wLn2h Q K (s + s) s

/-- The kernel with `kk - c` for `k` at its end. -/
def hrKerC (c : BitVec 32) (Q : Binary32 → Binary32) (N M X : Binary32) : Binary32 :=
  let kk := hrKK X
  let s := hrSel kk (X - haP kk) N / hrSel kk (X + haP kk) M
  haEnd wLn2h Q (haKC c kk) (s + s) s

/-- The kernel. -/
def hrKer (Q : Binary32 → Binary32) (N M X : Binary32) : Binary32 :=
  let kk := hrKK X
  let s := hrSel kk (X - haP kk) N / hrSel kk (X + haP kk) M
  haEnd wLn2h Q (haK kk) (s + s) s

private theorem ln2h : ∃ C : ℚ, decodes wLn2h C = true ∧ 0 ≤ C ∧ C ≤ 1 ∧
    |(C : ℝ) - Real.log 2| ≤ 31 / 100 * hU * Real.log 2 := by
  refine ⟨11629080 / 2 ^ 24, by decide +kernel, by norm_num, by norm_num, ?_⟩
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have h3 : 1 / 2 ^ 24 ≤ hU := by unfold hU; norm_num
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith only [h1, h2, h4]

/-- The choice of `k` on `X`. -/
theorem hrKK_spec {X : Binary32} (fX : Fin32 X) (h0 : 1 ≤ val X) (h1 : val X ≤ 2 ^ (125 : ℤ)) :
    ∃ k : ℕ, (hrKK X).toNat = k + 127 ∧ k ≤ 126 ∧
      8125 / 10000 ≤ val X / 2 ^ k ∧ val X / 2 ^ k ≤ 1625 / 1000 := by
  obtain ⟨e, m, w, hm, e1, e2, v⟩ := word_split fX (le_trans (by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-100 : ℤ) ≤ 0)
    simpa using this) h0)
  have f0 : (0 : ℝ) ≤ (m : ℝ) / 2 ^ 23 := by positivity
  have f1 : (m : ℝ) / 2 ^ 23 < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hm
  have hp := two_zpow_pos ((e : ℤ) - 127)
  have lt_of : ∀ {i j : ℤ}, (2 : ℝ) ^ i < 2 ^ j → i < j := fun h =>
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
  have he1 : 127 ≤ e := by
    have : (0 : ℤ) < (e : ℤ) - 127 + 1 := lt_of (by
      rw [zpow_add₀ (by norm_num), zpow_zero, zpow_one]
      have := mul_lt_mul_of_pos_left (show 1 + (m : ℝ) / 2 ^ 23 < 2 by linarith only [f1]) hp
      linarith only [this, v, h0])
    omega
  have he2 : e ≤ 252 := by
    have : (e : ℤ) - 127 < 125 + 1 := lt_of (by
      have := mul_nonneg hp.le f0
      rw [zpow_add_one₀ (by norm_num)]
      have hp5 := two_zpow_pos 125
      linarith only [this, v, h1, hp5])
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = e * 2 ^ 23 + m + 0x00300000 := ⟨_, rfl⟩
  have hT : (hrKK X).toNat = n / 2 ^ 23 := by
    unfold hrKK
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, wordOf_toNat, w,
      show wHrSel.toNat = 0x00300000 from by decide, Nat.shiftRight_eq_div_pow, ← hn,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n / 2 ^ 23 = k + 127 := ⟨n / 2 ^ 23 - 127, by omega⟩
  have a1 : (k + 127) * 2 ^ 23 ≤ n := (Nat.le_div_iff_mul_le (by norm_num)).1 (by omega)
  have a2 : n < (k + 127 + 1) * 2 ^ 23 := (Nat.div_lt_iff_lt_mul (by norm_num)).1 (by omega)
  have b0 : (n : ℝ) = e * 2 ^ 23 + m + 0x00300000 := by rw [hn]; push_cast; ring
  have b1 : ((k : ℝ) + 127) * 2 ^ 23 ≤ n := by exact_mod_cast a1
  have b2 : (n : ℝ) < ((k : ℝ) + 127 + 1) * 2 ^ 23 := by exact_mod_cast a2
  refine ⟨k, by rw [hT, hk], by omega, ?_⟩
  rw [v, ← zpow_natCast (2 : ℝ) k]
  refine sel_one f0 f1 ?_ ?_ <;> push_cast <;> linarith only [b0, b1, b2]

private theorem big125 {v : ℝ} (h : |v| ≤ 4 * 2 ^ (125 : ℤ)) : |v| ≤ 2 ^ (127 : ℤ) := by
  refine h.trans ?_
  rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The quotient for `k = 0`. -/
private theorem quot_zero {N M : Binary32} (fN : Fin32 N) (fM : Fin32 M) {s0 : ℝ} (hN0 : 1 / 2 ^ 14 ≤ val N)
    (hN1 : val N ≤ 2 ^ 62) (hM0 : 1 ≤ val M) (hM1 : val M ≤ 4) (h0 : 0 < s0) (hs1 : s0 ≤ 2733 / 10000)
    (hs : ∀ s : ℝ, Rel hU s (val N / val M) → |s - s0| ≤ 452 / 100 * hU * |s0|) :
    Fin32 (N / M) ∧ |val (N / M) - s0| ≤ 452 / 100 * hU * |s0| ∧ |val (N / M)| ≤ 2735 / 10000 ∧
      1 / 2 ^ 18 ≤ val (N / M) := by
  have hU0 := hU_pos
  have hU1 := hU_le
  have a0 : |s0| = s0 := abs_of_pos h0
  have hMp : 0 < val M := lt_of_lt_of_le one_pos hM0
  have hNp : 0 < val N := lt_of_lt_of_le (by norm_num) hN0
  have q0 : 0 < val N / val M := div_pos hNp hMp
  have q1 : val N / val M ≤ 2 ^ 62 := by
    rw [div_le_iff₀ hMp]
    have := mul_le_mul_of_nonneg_left hM0 (by norm_num : (0 : ℝ) ≤ 2 ^ 62); linarith only [this, hN1]
  have q2 : 1 / 2 ^ 17 ≤ val N / val M := by
    rw [le_div_iff₀ hMp]
    have := mul_le_mul_of_nonneg_left hM1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 17)
    have h2 : (1 : ℝ) / 2 ^ 17 * 4 = 1 / 2 ^ 15 := by norm_num
    linarith only [this, h2, hN0]
  obtain ⟨fs, vs⟩ := div_ok fN fM hMp.ne' (by rw [abs_of_pos q0]; linarith only [q1])
  have rs : Rel hU (val (N / M)) (val N / val M) := by
    rw [vs]; exact rel_round (rel_of_small (n := 17) (by norm_num) (.inr (by rw [abs_of_pos q0]; exact q2)))
  have hse := hs _ rs
  generalize N / M = s at *
  have hη := mul_le_mul_of_nonneg_right (show 452 / 100 * hU ≤ 1 / 2 ^ 17 by linarith only [hU1]) h0.le
  have hse' := hse
  rw [a0] at hse
  have hs3 : |val s| ≤ 2735 / 10000 := by
    have := abs_sub_abs_le_abs_sub (val s) s0
    rw [a0] at this; linarith only [this, hse, hη, hs1]
  have hs5 : 1 / 2 ^ 18 ≤ val s := by
    have h2 := abs_le.1 rs
    have h3 := mul_le_mul_of_nonneg_right hU1 q0.le
    rw [abs_of_pos q0] at h2
    have h4 : (1 : ℝ) / 2 ^ 18 ≤ 1 / 2 ^ 17 / 2 := by norm_num
    linarith only [h2.1, h3, h4, q2]
  exact ⟨fs, hse', hs3, hs5⟩

/-- The quotient for `k ≥ 1`. -/
private theorem quot_big {X P : Binary32} (fX : Fin32 X) (fP : Fin32 P) {k : ℕ} (hX0 : 1 ≤ val X)
    (hX1 : val X ≤ 2 ^ (125 : ℤ)) (vP : val P = 2 ^ k) (z1 : 8125 / 10000 ≤ val X / 2 ^ k)
    (z2 : val X / 2 ^ k ≤ 1625 / 1000) :
    Fin32 ((X - P) / (X + P)) ∧
      |val ((X - P) / (X + P)) - (val X / 2 ^ k - 1) / (val X / 2 ^ k + 1)| ≤
        201 / 100 * hU * |(val X / 2 ^ k - 1) / (val X / 2 ^ k + 1)| ∧
      |val ((X - P) / (X + P))| ≤ 2735 / 10000 ∧
      (val ((X - P) / (X + P)) = 0 ∨ 1 / 2 ^ 30 ≤ |val ((X - P) / (X + P))|) := by
  have hU0 := hU_pos
  have hU1 := hU_le
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  set z := val X / 2 ^ k with hz
  have hXz : val X = 2 ^ k * z := by rw [hz]; field_simp
  have z1' := mul_le_mul_of_nonneg_left z1 hP.le
  have z2' := mul_le_mul_of_nonneg_left z2 hP.le
  rw [← hXz] at z1' z2'
  have f1 : Fin32 (X - P) := sub_fin fX fP (big125 (by
    rw [vP, abs_le]; constructor <;> linarith only [z1', z2', hP, hX1]))
  have v1 : val (X - P) = val X - 2 ^ k := by
    rw [sub_val f1, sterbenz32 (onGrid_val fX) (onGrid_val fP) (by rw [vP]; linarith only [z2', hP])
      (by rw [vP]; linarith only [z1', hP]), vP]
  have hx2 : 0 < val X + 2 ^ k := by linarith only [hP, hX0]
  have f2 : Fin32 (X + P) := add_fin fX fP (big125 (by
    rw [vP, abs_of_pos hx2]; linarith only [hX1, z1', hP]))
  have v2 := add_val f2
  rw [vP] at v2
  have r2 : Rel hU (val (X + P)) (val X + 2 ^ k) := by
    rw [v2]; exact rel_round (rel_of_small (n := 1) (by norm_num) (.inr (by
      rw [abs_of_pos hx2]; linarith only [hP, hX0])))
  have r1 : Rel 0 (val (X - P)) (val X - 2 ^ k) := by rw [Rel, v1, sub_self, abs_zero, zero_mul]
  have hdb : 2 ^ k ≤ val (X + P) ∧ val (X + P) ≤ 4 * 2 ^ k := by
    rw [Rel, abs_of_pos hx2] at r2
    have := mul_le_mul_of_nonneg_right hU1 hx2.le
    constructor
    · linarith only [(abs_le.1 r2).1, this, z1', hP]
    · linarith only [(abs_le.1 r2).2, this, z2', hP]
  have hdp : 0 < val (X + P) := lt_of_lt_of_le hP hdb.1
  -- `X - P` is a multiple of `2^(k - 24)`
  have gx : val X - 2 ^ k = 0 ∨ 1 / 2 ^ 24 * 2 ^ k ≤ |val X - 2 ^ k| := by
    have hk2 : (2 : ℝ) ^ ((k : ℤ) - 1) = 2 ^ k / 2 := by
      rw [zpow_sub_one₀ (by norm_num), zpow_natCast]; rfl
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fX) ((k : ℤ) - 1) (by
      rw [hk2, abs_of_pos (by linarith only [hX0])]; linarith only [z1', hP])
    have e : val X - 2 ^ k = ((m - 2 ^ 24 : ℤ) : ℝ) * (1 / 2 ^ 24 * 2 ^ k) := by
      rw [hm, zpow_sub₀ (by norm_num), hk2]; push_cast; ring
    have hq : (0 : ℝ) < 1 / 2 ^ 24 * 2 ^ k := by positivity
    rw [e]
    by_cases h : (m - 2 ^ 24 : ℤ) = 0
    · left; rw [h]; simp
    · right
      rw [abs_mul, abs_of_pos hq]
      have : (1 : ℝ) ≤ |((m - 2 ^ 24 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      exact le_mul_of_one_le_left hq.le this
  have hq0 : val (X - P) / val (X + P) = 0 ∨
      1 / 2 ^ 26 ≤ |val (X - P) / val (X + P)| := by
    rw [v1]
    rcases gx with h | h
    · left; rw [h, zero_div]
    · right
      rw [abs_div, abs_of_pos hdp, le_div_iff₀ hdp]
      linarith only [h, hdb.2, hP]
  obtain ⟨fs, vs⟩ := div_ok f1 f2 hdp.ne' (by
    rw [abs_div, abs_of_pos hdp, div_le_iff₀ hdp, v1]
    have : |val X - 2 ^ k| ≤ 2 ^ k := by
      rw [abs_le]; constructor <;> linarith only [z1', z2', hP]
    linarith only [this, hdb.1, hP])
  have rs : Rel hU (val ((X - P) / (X + P))) (val (X - P) / val (X + P)) := by
    rw [vs]; exact rel_round (rel_of_small (n := 26) (by norm_num) hq0)
  have hse := rel_div' hU0 le_rfl (by norm_num) hU0 (by linarith only [hU1]) hx2 r1 r2 rs
  have ez : (val X - 2 ^ k) / (val X + 2 ^ k) = (z - 1) / (z + 1) := by
    rw [hXz]; field_simp
  rw [ez] at hse
  set s : Binary32 := (X - P) / (X + P)
  have hzs : |(z - 1) / (z + 1)| ≤ 24 / 100 := by
    have : 0 < z + 1 := by linarith only [z1]
    rw [abs_le]; constructor
    · rw [le_div_iff₀ this]; linarith only [z1]
    · rw [div_le_iff₀ this]; linarith only [z2]
  have hse' : |val s - (z - 1) / (z + 1)| ≤ 201 / 100 * hU * |(z - 1) / (z + 1)| := by
    have := mul_nonneg hU0 (abs_nonneg ((z - 1) / (z + 1)))
    linarith only [hse, this]
  have hs3 : |val s| ≤ 2735 / 10000 := by
    have h2 := abs_sub_abs_le_abs_sub (val s) ((z - 1) / (z + 1))
    have h3 := mul_le_mul_of_nonneg_right (show 201 / 100 * hU ≤ 1 / 2 ^ 17 by linarith only [hU1])
      (abs_nonneg ((z - 1) / (z + 1)))
    linarith only [h2, hse', h3, hzs]
  have hs4 : val s = 0 ∨ 1 / 2 ^ 30 ≤ |val s| := by
    rcases hq0 with h | h
    · left; rw [vs, h]; exact roundAt_of_onGrid onGrid_zero
    · right
      have h2 := abs_sub_abs_le_abs_sub (val (X - P) / val (X + P)) (val s)
      rw [abs_sub_comm] at h2
      have h3 := mul_le_mul_of_nonneg_right hU1 (abs_nonneg (val (X - P) / val (X + P)))
      have h5 : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 26 / 2 := by norm_num
      linarith only [h2, h3, h5, rs, h]
  exact ⟨fs, hse', hs3, hs4⟩

/-- Doubling is exact. -/
private theorem dbl32 {s : Binary32} (fs : Fin32 s) (h : |val s| ≤ 1) :
    Fin32 (s + s) ∧ val (s + s) = 2 * val s := by
  have g : OnGrid (val s + val s) := by rw [← two_mul]; exact onGrid_two_mul32 (onGrid_val fs)
  obtain ⟨f, v⟩ := add_ex fs fs g (by
    have := abs_add_le (val s) (val s); linarith only [this, h])
  exact ⟨f, by rw [v]; ring⟩

/-- **The kernel for `k ≥ 1`**, for `log(2^j·X) ≈ F` and `K = k + j`. -/
theorem hrBig_spec {Q : Binary32 → Binary32} {ε : ℝ} (hQ : HalfQ Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    {X K : Binary32} (fX : Fin32 X) (hX0 : 1 ≤ val X) (hX1 : val X ≤ 2 ^ (125 : ℤ)) {k j : ℕ} (hj : j ≤ 4)
    (hk : (hrKK X).toNat = k + 127) (hk126 : k ≤ 126) (hk0 : 0 < k) (z1 : 8125 / 10000 ≤ val X / 2 ^ k)
    (z2 : val X / 2 ^ k ≤ 1625 / 1000) (fK : Fin32 K) (vK : val K = ((k + j : ℕ) : ℝ)) {F : ℝ}
    (hlog : |Real.log (2 ^ j * val X) - F| ≤ 228 / 100 * hU) :
    Fin32 (hrBig Q K X) ∧ |val (hrBig Q K X) - F| ≤ (101 / 100 * ε + 785 / 100 * hU) * F := by
  have hU0 := hU_pos
  have hU1 := hU_le
  obtain ⟨C, hC, hC0, hC1, hCe⟩ := ln2h
  obtain ⟨fP, vP, -, -⟩ := haPK_spec hk hk126
  unfold hrBig
  simp only []
  have hκ0 : 0 ≤ ε + 132 / 100 * hU := by positivity
  have hκ1 : ε + 132 / 100 * hU ≤ 1 / 2 ^ 12 := by linarith only [hε, hU1]
  have dbl := @dbl32
  rw [zpow_natCast] at vP
  obtain ⟨fs, hse', hs3, hs4⟩ := quot_big fX fP hX0 hX1 vP z1 z2
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  have z1' := mul_le_mul_of_nonneg_left z1 hP.le
  set z := val X / 2 ^ k with hz
  have hXz : val X = 2 ^ k * z := by rw [hz]; field_simp
  rw [← hXz] at z1'
  set s : Binary32 := (X - haP (hrKK X)) / (X + haP (hrKK X))
  obtain ⟨fL, vL⟩ := dbl fs (hs3.trans (by norm_num))
  obtain ⟨fi, bi, ei⟩ := haInner hQ one_le_two le_rfl fs fL vL hs4 hs3
  have hkZ : (1 : ℤ) ≤ ((k + j : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ k + j)
  have hk1 : (1 : ℝ) ≤ ((k + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + j)
  have h5 : 1 / 2 ^ 60 ≤ |((k + j : ℕ) : ℝ) * C +
      val (ExecFloat.Binary.fma ((s + s) * (s * s)) (Q (s * s)) (s + s))| := by
    refine le_trans ?_ (le_abs_self _)
    have hl := Real.log_two_gt_d9
    have c1 : 69 / 100 ≤ (C : ℝ) := by
      have h6 := mul_le_mul_of_nonneg_right hU1 (by linarith only [hl] : 0 ≤ Real.log 2)
      have h7 := Real.log_two_lt_d9
      linarith only [(abs_le.1 hCe).1, h6, hl, h7]
    have c2 := mul_le_mul_of_nonneg_right hk1 (by linarith only [c1] : (0 : ℝ) ≤ C)
    have a1 := artanh_abs_le (hs3.trans (by norm_num))
    have a2 := mul_le_mul hκ1 (show 2 * |val s| ≤ 1 by linarith only [hs3])
      (by positivity) (by norm_num)
    have h7 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 100 := by norm_num
    linarith only [c1, c2, a1, a2, hs3, (abs_le.1 ei).1, (abs_le.1 a1).1, h7]
  obtain ⟨fy, ry⟩ := haEnd_spec hC hC0 hC1 fK vK (by omega) fi bi h5
  refine ⟨fy, ?_⟩
  obtain ⟨g1, g2⟩ := half_big (k := ((k + j : ℕ) : ℤ)) (X := 2 ^ j * val X) (z := z) hU0 hU1 hκ0 hκ1
    (by positivity : 0 ≤ 201 / 100 * hU) (by linarith only [hU1]) (by linarith only [hU1]) hkZ z1 z2
    (by rw [zpow_natCast, hXz, pow_add]; ring) hlog hCe hse' (fun _ => ei) (by rw [Int.cast_natCast]; exact ry)
  refine g1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith only [g2]))
  linarith only [hε0, hU0]

/-- **The kernel**: within `(1.01·ε + 7.85·hU)·F`, for `N/M ≈ s0` with `F = 2·artanh s0` and
`log X ≈ F`. -/
theorem hrKer_spec {Q : Binary32 → Binary32} {ε : ℝ} (hQ : HalfQ Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    {N M X : Binary32} (fN : Fin32 N) (fM : Fin32 M) (fX : Fin32 X) {F s0 : ℝ} (hX0 : 1 ≤ val X)
    (hX1 : val X ≤ 2 ^ (125 : ℤ)) (hN0 : 1 / 2 ^ 14 ≤ val N) (hM0 : 1 ≤ val M) (hF : F = 2 * Real.artanh s0) (h0 : 0 < s0)
    (h1 : val X ≤ 1625 / 1000 → s0 ≤ 2733 / 10000 ∧ val N ≤ 2 ^ 62 ∧ val M ≤ 4) (hlog : 1625 / 1000 ≤ val X → |Real.log (val X) - F| ≤ 228 / 100 * hU)
    (hs : ∀ s : ℝ, Rel hU s (val N / val M) → |s - s0| ≤ 452 / 100 * hU * |s0|) :
    Fin32 (hrKer Q N M X) ∧ |val (hrKer Q N M X) - F| ≤ (101 / 100 * ε + 785 / 100 * hU) * F := by
  have hU0 := hU_pos
  have hU1 := hU_le
  obtain ⟨C, hC, hC0, hC1, hCe⟩ := ln2h
  obtain ⟨k, hk, hk126, z1, z2⟩ := hrKK_spec fX hX0 hX1
  obtain ⟨fP, vP, fK, vK⟩ := haPK_spec hk (hk126.trans (by norm_num))
  unfold hrKer
  simp only []
  set kk := hrKK X
  have hkw : (kk - 127#32).toNat = k := by
    rw [BitVec.toNat_sub, hk]; simp only [BitVec.toNat_ofNat]; omega
  have hκ0 : 0 ≤ ε + 132 / 100 * hU := by positivity
  have hκ1 : ε + 132 / 100 * hU ≤ 1 / 2 ^ 12 := by linarith only [hε, hU1]
  have dbl := @dbl32
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · -- `s = N/M`
    subst hk0
    have e1 : ∀ a b : Binary32, hrSel kk a b = b := fun a b => by
      unfold hrSel; rw [hkw]; exact ite_eq_right (by simp)
    rw [e1, e1]
    rw [pow_zero, div_one] at z2
    obtain ⟨hs1, hN1, hM1⟩ := h1 z2
    have a0 : |s0| = s0 := abs_of_pos h0
    obtain ⟨fs, hse, hs3, hs5⟩ := quot_zero fN fM hN0 hN1 hM0 hM1 h0 hs1 hs
    set s : Binary32 := N / M
    obtain ⟨fL, vL⟩ := dbl fs (hs3.trans (by norm_num))
    obtain ⟨fi, bi, ei⟩ := haInner hQ one_le_two le_rfl fs fL vL (.inr (le_trans (by norm_num)
      (hs5.trans (le_abs_self _)))) hs3
    have hF0 : 0 ≤ F := by
      rw [hF]; have := le_artanh h0.le (by linarith only [hs1]); linarith only [this, h0]
    have h5 : 1 / 2 ^ 60 ≤ |((0 : ℕ) : ℝ) * C +
        val (ExecFloat.Binary.fma ((s + s) * (s * s)) (Q (s * s)) (s + s))| := by
      rw [Nat.cast_zero, zero_mul, zero_add]
      refine le_trans ?_ (le_abs_self _)
      have hsp : 0 < val s := lt_of_lt_of_le (by norm_num) hs5
      rw [abs_of_pos hsp] at hs3
      have la := le_artanh hsp.le (by linarith only [hs3])
      have h6 := mul_le_mul_of_nonneg_right hκ1 (show 0 ≤ 2 * |val s| by positivity)
      rw [abs_of_pos hsp] at h6 ei
      have h7 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 18 / 2 := by norm_num
      linarith only [(abs_le.1 ei).1, h6, la, hs5, h7]
    obtain ⟨fy, ry⟩ := haEnd_spec hC hC0 hC1 fK vK (by norm_num) fi bi h5
    refine ⟨fy, ?_⟩
    rw [Nat.cast_zero] at ry
    have := half_zero hU0 hU1 hκ0 hκ1 (by positivity : 0 ≤ 452 / 100 * hU) (by linarith only [hU1])
      zero_le_two h0.le hs1 hF hse (fun _ => ei) ry
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hF0)
    linarith only [hε0, hU0]
  · have e1 : ∀ a b : Binary32, hrSel kk a b = a := fun a b => by
      unfold hrSel; rw [hkw]; exact ite_eq_left (by simpa using hk0)
    rw [e1, e1]
    have hP : (0 : ℝ) < 2 ^ k := by positivity
    have hX2 : 1625 / 1000 ≤ val X := by
      have h2 : (2 : ℝ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk0
      rw [le_div_iff₀ hP] at z1
      linarith only [z1, h2]
    exact hrBig_spec hQ hε0 hε fX hX0 hX1 (j := 0) (by norm_num) hk hk126 hk0 z1 z2 fK vK
      (by rw [pow_zero, one_mul]; exact hlog hX2)

/-- **The kernel for a large `F ≈ log(16·X)`**, with `k + 4` for `k`. -/
theorem hrKerC_spec {Q : Binary32 → Binary32} {ε : ℝ} (hQ : HalfQ Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    {N M X : Binary32} (fX : Fin32 X) (hX0 : 2 ≤ val X) (hX1 : val X ≤ 2 ^ (125 : ℤ)) {F : ℝ}
    (hlog : |Real.log (2 ^ 4 * val X) - F| ≤ 228 / 100 * hU) :
    Fin32 (hrKerC 123#32 Q N M X) ∧
      |val (hrKerC 123#32 Q N M X) - F| ≤ (101 / 100 * ε + 785 / 100 * hU) * F := by
  have h1 : 1 ≤ val X := by linarith only [hX0]
  obtain ⟨k, hk, hk126, z1, z2⟩ := hrKK_spec fX h1 hX1
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, pow_zero, div_one] at z2; linarith only [z2, hX0]
    · exact h
  have hkw : (hrKK X - 127#32).toNat = k := by
    rw [BitVec.toNat_sub, hk]; simp only [BitVec.toNat_ofNat]; omega
  have hkc : (hrKK X - 123#32).toNat = k + 4 := by
    rw [BitVec.toNat_sub, hk]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨fK, vK⟩ := haKC_spec hkc (by omega)
  have e1 : ∀ a b : Binary32, hrSel (hrKK X) a b = a := fun a b => by
    unfold hrSel; rw [hkw]; exact ite_eq_left (by simpa using hk0)
  unfold hrKerC
  simp only []
  rw [e1, e1]
  exact hrBig_spec hQ hε0 hε fX h1 hX1 (by norm_num) hk hk126 hk0 z1 z2 fK vK hlog

end Mathri.Asinh.F32
