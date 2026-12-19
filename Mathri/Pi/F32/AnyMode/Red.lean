/-
The reduction of the binary32 `sinpi`, `cospi` and `tanpi` in any rounding mode `m`
(`Mathri.Pi.pfRedM`), for `0 ≤ a < 2^24`:

    y   = (double)a · 128            exact
    kf  = y + C                      C + K₁ with K₁ = ⌊y⌋ or ⌈y⌉: the rounding in m lies between
                                     the integers around y + C
    d   = y - (kf - C)               y - K₁ exactly, but where K₁ = 1 > y + 7/8 (then d < -7/8)
    kf' = kf ± 1 where |d| > 1/2     C + K with |y - K| ≤ 1/2
    t   = y - (kf' - C)              exactly 128·a - K

so `pfRedM_spec` says what `Mathri.Pi.pfRed_spec` says in round-to-nearest.
-/
module

public import Mathri.Pi.F32.AnyMode.Fn
public import Mathri.Pi.F32.Red

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (of_decodes)
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `y - K` is a binary64 grid point where `|y - K| ≤ 1`, `y = 128·a`, and `K = 0` or `y ≥ 1/8`. -/
private theorem grid_y_sub {A : ℝ} (hg : F32.OnGrid A) (h0 : 0 ≤ A) {K : ℤ} (hK : |A * 128 - K| ≤ 1)
    (hc : K = 0 ∨ 1 / 8 ≤ A * 128) : OnGrid (A * 128 - K) := by
  rcases hc with hK0 | hy
  · subst hK0
    obtain ⟨n, e, hne, hn, he⟩ := hg
    refine ⟨n, e + 7, ?_, by omega, by omega⟩
    rw [hne, zpow_add₀ (by norm_num)]; push_cast; ring
  have hA : (2 : ℝ) ^ (-10 : ℤ) ≤ |A| := by
    rw [abs_of_nonneg h0, show (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 by norm_num]; linarith
  obtain ⟨n, hn⟩ := F32.exists_int_of_le hg (-10) hA
  refine ⟨n - K * 2 ^ 26, -26, ?_, ?_, by norm_num⟩
  · rw [hn]; push_cast
    rw [show (2 : ℝ) ^ (-33 : ℤ) = 1 / 2 ^ 33 by norm_num,
      show (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 by norm_num]
    field_simp; ring
  · have e : (A * 128 - K) * 2 ^ 26 = ((n - K * 2 ^ 26 : ℤ) : ℝ) := by
      rw [hn]; push_cast
      rw [show (2 : ℝ) ^ (-33 : ℤ) = 1 / 2 ^ 33 by norm_num]
      field_simp; ring
    have : |((n - K * 2 ^ 26 : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [← e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 26)]
      have := mul_le_mul_of_nonneg_right hK (by norm_num : (0 : ℝ) ≤ 2 ^ 26)
      linarith only [this]
    exact_mod_cast this

/-- The constants of the reduction. -/
private theorem pfRedM_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wC : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wC : Binary64) = 6755399441055744) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits w128 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w128 : Binary64) = 128) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wHalfM : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wHalfM : Binary64) = 1 / 2) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wMHalfM : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wMHalfM : Binary64) = -1 / 2) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wOneM : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wOneM : Binary64) = 1) := by
  obtain ⟨-, -, -, ⟨hCf, hCv⟩⟩ := crRed_consts
  obtain ⟨f1, v1⟩ := of_decodes (w := w128) (q := 128) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wHalfM) (q := 1 / 2) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := wMHalfM) (q := -1 / 2) (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := wOneM) (q := 1) (by decide +kernel)
  push_cast at hCv v1 v2 v3 v4
  exact ⟨⟨hCf, hCv⟩, ⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨f4, v4⟩⟩

private theorem pf_big_le {v : ℝ} (h : |v| ≤ 2 ^ 60) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)

/-- An integer `N` of `[2^52, 2^53)` held by a binary64, plus or minus an integer, exactly. -/
private theorem int_add_exact (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) {N j : ℤ}
    (hav : val a = N) (hbv : val b = j) (hN : |N + j| < 2 ^ 53) :
    Fin64 (add64M m a b) ∧ val (add64M m a b) = N + j := by
  have hg := onGrid_int (N + j) hN
  push_cast at hg
  have hb' : |val a + val b| ≤ 2 ^ (1023 : ℤ) := by
    rw [hav, hbv]; refine pf_big_le ?_
    have : |((N + j : ℤ) : ℝ)| < 2 ^ 53 := by exact_mod_cast hN
    push_cast at this; linarith
  obtain ⟨f, v⟩ := addM_spec m ha hb hb'
  exact ⟨f, by rw [v, hav, hbv]; exact roundAtM_of_onGrid m (by rw [← hav, ← hbv, hav, hbv]; exact hg)⟩

private theorem int_sub_exact (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) {N j : ℤ}
    (hav : val a = N) (hbv : val b = j) (hN : |N - j| < 2 ^ 53) :
    Fin64 (sub64M m a b) ∧ val (sub64M m a b) = N - j := by
  have hg := onGrid_int (N - j) hN
  push_cast at hg
  have hb' : |val a - val b| ≤ 2 ^ (1023 : ℤ) := by
    rw [hav, hbv]; refine pf_big_le ?_
    have : |((N - j : ℤ) : ℝ)| < 2 ^ 53 := by exact_mod_cast hN
    push_cast at this; linarith
  obtain ⟨f, v⟩ := subM_spec m ha hb hb'
  exact ⟨f, by rw [v, hav, hbv]; exact roundAtM_of_onGrid m (by rw [hav, hbv] at *; exact hg)⟩

set_option maxHeartbeats 1000000 in
/-- `kf = y + C` in the mode `m`: `C + K₁`, `K₁` an integer within 1 of `y`. -/
private theorem kfM_spec (m : Mode) {y C : Binary64} (hyf : Fin64 y) (hCf : Fin64 C)
    (hCv : val C = 6755399441055744) (hy0 : 0 ≤ val y) (hy : val y ≤ 2 ^ 31) :
    ∃ K₁ : ℤ, 0 ≤ K₁ ∧ (K₁ : ℝ) ≤ 2 ^ 31 + 1 ∧ |val y - K₁| ≤ 1 ∧ (K₁ = 0 ∨ 1 / 8 ≤ val y ∨ K₁ = 1) ∧
      Fin64 (add64M m y C) ∧ val (add64M m y C) = 6755399441055744 + K₁ := by
  set Y := val y
  obtain ⟨hkf, hkv⟩ := addM_spec m hyf hCf (by
    rw [hCv]; refine pf_big_le ?_; rw [abs_of_nonneg (by positivity)]; linarith)
  rw [hCv] at hkv
  set n0 := ⌊Y⌋ with hn0
  have hf0 : (n0 : ℝ) ≤ Y := Int.floor_le _
  have hf1 : Y < n0 + 1 := Int.lt_floor_add_one _
  have hn00 : 0 ≤ n0 := Int.floor_nonneg.2 hy0
  have hn0b : (n0 : ℝ) ≤ 2 ^ 31 := hf0.trans hy
  have hn0b' : n0 ≤ 2 ^ 31 := by exact_mod_cast hn0b
  have g0 := onGrid_int (6755399441055744 + n0) (by rw [abs_lt]; constructor <;> omega)
  have g1 := onGrid_int (6755399441055744 + n0 + 1) (by rw [abs_lt]; constructor <;> omega)
  push_cast at g0 g1
  obtain ⟨b0, b1⟩ := roundAtM_between m g0 g1 (z := Y + 6755399441055744) (by linarith)
    (by linarith)
  rw [← hkv] at b0 b1
  set kf := add64M m y C
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val kf = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hkf) 52 (by
      rw [abs_of_pos (by linarith)]; norm_num; linarith)
    exact ⟨n, by rw [hn]; norm_num⟩
  rw [hN] at b0 b1
  have c0 : 6755399441055744 + n0 ≤ N := by
    have : ((6755399441055744 + n0 : ℤ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have c1 : N ≤ 6755399441055744 + n0 + 1 := by
    have : (N : ℝ) ≤ ((6755399441055744 + n0 + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨N - 6755399441055744, by omega, ?_, ?_, ?_, hkf, by rw [hN]; push_cast; ring⟩
  · have : N - 6755399441055744 ≤ 2 ^ 31 + 1 := by omega
    exact_mod_cast this
  · rcases (show N = 6755399441055744 + n0 ∨ N = 6755399441055744 + n0 + 1 by omega) with e | e <;>
      rw [e] <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  · by_cases h8 : 1 / 8 ≤ Y
    · exact Or.inr (Or.inl h8)
    · have : n0 = 0 := by
        have : (n0 : ℝ) < 1 := by linarith
        have : n0 < 1 := by exact_mod_cast this
        omega
      omega

set_option maxHeartbeats 1000000 in
/-- The correction `kf + ((d > 1/2 ? 1 : 0) - (d < -1/2 ? 1 : 0))` of `pfRedSM`, exactly: `kf`
holds the integer `N`, and the correction is `+1` above `1/2`, `-1` below `-1/2`, else `0`. -/
private theorem kfSel_spec (m : Mode) {kf d : Binary64} (hkf : Fin64 kf) (hd : Fin64 d) {N : ℤ}
    (hkv : val kf = N) (hN : |N| + 1 < 2 ^ 53) :
    Fin64 (add64M m kf (sub64M m
      (if (ExecFloat.Binary.ofNatBits wHalfM : Binary64) < d then ExecFloat.Binary.ofNatBits wOneM
        else ExecFloat.Binary.ofNatBits 0)
      (if d < (ExecFloat.Binary.ofNatBits wMHalfM : Binary64) then ExecFloat.Binary.ofNatBits wOneM
        else ExecFloat.Binary.ofNatBits 0))) ∧
    val (add64M m kf (sub64M m
      (if (ExecFloat.Binary.ofNatBits wHalfM : Binary64) < d then ExecFloat.Binary.ofNatBits wOneM
        else ExecFloat.Binary.ofNatBits 0)
      (if d < (ExecFloat.Binary.ofNatBits wMHalfM : Binary64) then ExecFloat.Binary.ofNatBits wOneM
        else ExecFloat.Binary.ofNatBits 0))) =
      N + ((if 1 / 2 < val d then 1 else 0 : ℤ) - (if val d < -1 / 2 then 1 else 0 : ℤ)) := by
  obtain ⟨-, -, ⟨hHf, hHv⟩, ⟨hMf, hMv⟩, ⟨h1f, h1v⟩⟩ := pfRedM_consts
  obtain ⟨h0f, h0v⟩ := val_sub_word (n := 0) (by norm_num)
  have e1 : (ExecFloat.Binary.ofNatBits wHalfM : Binary64) < d ↔ 1 / 2 < val d := by
    rw [F64.lt_iff hHf hd, hHv]
  have e2 : d < (ExecFloat.Binary.ofNatBits wMHalfM : Binary64) ↔ val d < -1 / 2 := by
    rw [F64.lt_iff hd hMf, hMv]
  -- each select is `1` or `0`, both integers
  have hs : ∀ (c : Prop) [Decidable c], Fin64 (if c then (ExecFloat.Binary.ofNatBits wOneM : Binary64)
      else ExecFloat.Binary.ofNatBits 0) ∧
      val (if c then (ExecFloat.Binary.ofNatBits wOneM : Binary64) else ExecFloat.Binary.ofNatBits 0) =
        ((if c then 1 else 0 : ℤ) : ℝ) := by
    intro c _
    split_ifs
    · exact ⟨h1f, by rw [h1v]; norm_num⟩
    · exact ⟨h0f, by rw [h0v]; norm_num⟩
  obtain ⟨fa, va⟩ := hs ((ExecFloat.Binary.ofNatBits wHalfM : Binary64) < d)
  obtain ⟨fb, vb⟩ := hs (d < (ExecFloat.Binary.ofNatBits wMHalfM : Binary64))
  have ha1 : |(if (ExecFloat.Binary.ofNatBits wHalfM : Binary64) < d then 1 else 0 : ℤ) -
      (if d < (ExecFloat.Binary.ofNatBits wMHalfM : Binary64) then 1 else 0 : ℤ)| < 2 ^ 53 := by
    split_ifs <;> norm_num
  obtain ⟨fc, vc⟩ := int_sub_exact m fa fb va vb ha1
  have hjb : |(if (ExecFloat.Binary.ofNatBits wHalfM : Binary64) < d then 1 else 0 : ℤ) -
      (if d < (ExecFloat.Binary.ofNatBits wMHalfM : Binary64) then 1 else 0 : ℤ)| ≤ 1 := by
    split_ifs <;> norm_num
  obtain ⟨ff, vf⟩ := int_add_exact m hkf fc hkv
    (j := (if (ExecFloat.Binary.ofNatBits wHalfM : Binary64) < d then 1 else 0 : ℤ) -
      (if d < (ExecFloat.Binary.ofNatBits wMHalfM : Binary64) then 1 else 0 : ℤ))
    (by rw [vc, Int.cast_sub]) (by
    have := abs_le.1 hjb
    rw [abs_lt]; constructor <;> linarith [le_abs_self N, neg_abs_le N])
  refine ⟨ff, ?_⟩
  rw [vf]
  simp only [e1, e2]
  rw [Int.cast_sub]

set_option maxHeartbeats 1000000 in
/-- **The reduction with the correction, in any mode**: as `pfRed_spec` in round-to-nearest. -/
theorem pfRedSM_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a)
    (h24 : F32.val a < 2 ^ 24) :
    ∃ K : ℤ, 0 ≤ K ∧ (pfIdx (pfRedSM m a).2).toNat % 256 = (K % 256).toNat ∧
      Fin64 (pfRedSM m a).1 ∧
      val (pfRedSM m a).1 = 128 * F32.val a - K ∧ |128 * F32.val a - K| ≤ 1 / 2 := by
  obtain ⟨⟨hCf, hCv⟩, ⟨h128f, h128v⟩, ⟨hHf, hHv⟩, ⟨hMf, hMv⟩, ⟨h1f, h1v⟩⟩ := pfRedM_consts
  obtain ⟨hadf, hadv⟩ := extM_spec m ha
  set A := F32.val a with hA
  set C : Binary64 := ExecFloat.Binary.ofNatBits wC
  have hgA := F32.onGrid_val ha
  -- y = 128·a exactly
  have hyg : OnGrid (A * 128) := by
    obtain ⟨n, e, hne, hn, he⟩ := hgA
    refine ⟨n, e + 7, ?_, by omega, by omega⟩
    rw [hA, hne, zpow_add₀ (by norm_num)]; norm_num; ring
  obtain ⟨hyf, hyv⟩ := mulM_exact m hadf h128f (by
    rw [hadv, h128v]; refine pf_big_le ?_; rw [abs_of_nonneg (by positivity)]; linarith)
    (by rw [hadv, h128v]; exact hyg)
  rw [hadv, h128v] at hyv
  set y := mul64M m (extM m a) (ExecFloat.Binary.ofNatBits w128) with hy
  -- kf = C + K₁
  obtain ⟨K₁, hK₁0, hK₁b, hK₁, hK₁c, hkff, hkfv⟩ := kfM_spec m hyf hCf hCv
    (by rw [hyv]; positivity) (by rw [hyv]; linarith)
  rw [hyv] at hK₁ hK₁c
  have hK₁33 : K₁ < 2 ^ 33 := by
    have : (K₁ : ℝ) < 2 ^ 33 := by linarith
    exact_mod_cast this
  set kf := add64M m y C with hkf
  -- kf - C = K₁, d = y - K₁
  obtain ⟨hk1f, hk1v⟩ := int_sub_exact m hkff hCf (N := 6755399441055744 + K₁)
    (j := 6755399441055744) (by rw [hkfv]; push_cast; ring) (by rw [hCv]; norm_num)
    (by rw [abs_lt]; constructor <;> omega)
  push_cast at hk1v
  rw [show (6755399441055744 : ℝ) + K₁ - 6755399441055744 = K₁ by ring] at hk1v
  set k1 := sub64M m kf C
  have hdb : |val y - val k1| ≤ 2 ^ (1023 : ℤ) := by
    rw [hyv, hk1v]; exact pf_big_le (by linarith)
  obtain ⟨hdf, hdv⟩ := subM_spec m hyf hk1f hdb
  rw [hyv, hk1v] at hdv
  set d := sub64M m y k1 with hd
  -- the corrected index K and kf' = C + K
  set kf' := add64M m kf (sub64M m
      (if (ExecFloat.Binary.ofNatBits wHalfM : Binary64) < d then ExecFloat.Binary.ofNatBits wOneM
        else ExecFloat.Binary.ofNatBits 0)
      (if d < (ExecFloat.Binary.ofNatBits wMHalfM : Binary64) then ExecFloat.Binary.ofNatBits wOneM
        else ExecFloat.Binary.ofNatBits 0)) with hkf'
  obtain ⟨hkf'f, hkf'v0⟩ := kfSel_spec m hkff hdf (N := 6755399441055744 + K₁)
    (by rw [hkfv]; push_cast; ring) (by rw [abs_of_nonneg (by omega)]; omega)
  obtain ⟨K, hKy, hkf'v⟩ : ∃ K : ℤ, |A * 128 - K| ≤ 1 / 2 ∧ val kf' = 6755399441055744 + K := by
    -- where `y - K₁` is a grid point, `d` is it
    by_cases hG : K₁ = 0 ∨ 1 / 8 ≤ A * 128
    · have hz : val d = A * 128 - K₁ := by rw [hdv]; exact roundAtM_of_onGrid m (grid_y_sub hgA h0 hK₁ hG)
      rw [abs_le] at hK₁
      rw [hz] at hkf'v0
      by_cases c1 : 1 / 2 < A * 128 - K₁
      · have c2 : ¬ A * 128 - K₁ < -1 / 2 := by linarith
        rw [ite_eq_left c1, ite_eq_right c2] at hkf'v0
        refine ⟨K₁ + 1, ?_, by rw [hkf'v0]; push_cast; ring⟩
        push_cast; rw [abs_le]; constructor <;> linarith
      by_cases c2 : A * 128 - K₁ < -1 / 2
      · rw [ite_eq_right c1, ite_eq_left c2] at hkf'v0
        refine ⟨K₁ - 1, ?_, by rw [hkf'v0]; push_cast; ring⟩
        push_cast; rw [abs_le]; constructor <;> linarith
      · rw [ite_eq_right c1, ite_eq_right c2] at hkf'v0
        refine ⟨K₁, ?_, by rw [hkf'v0]; push_cast; ring⟩
        rw [abs_le]; constructor <;> linarith
    · -- otherwise K₁ = 1 and y < 1/8: d ≤ -7/8
      have h1 : K₁ = 1 := by
        rcases hK₁c with h | h | h
        · exact absurd (Or.inl h) hG
        · exact absurd (Or.inr h) hG
        · exact h
      have hy8 : A * 128 < 1 / 8 := by
        by_contra h; exact hG (Or.inr (not_lt.1 h))
      subst h1
      have g78 : OnGrid (-7 / 8 : ℝ) := ⟨-7, -3, by norm_num, by norm_num, by norm_num⟩
      have gm1 : OnGrid (-1 : ℝ) := ⟨-1, 0, by norm_num, by norm_num, by norm_num⟩
      obtain ⟨-, hd78⟩ := roundAtM_between m gm1 g78 (z := A * 128 - ((1 : ℤ) : ℝ))
        (by push_cast; have : 0 ≤ A * 128 := by positivity
            linarith) (by push_cast; linarith)
      rw [← hdv] at hd78
      have c1 : ¬ (1 / 2 : ℝ) < val d := by linarith
      have c2 : val d < -1 / 2 := by linarith
      rw [ite_eq_right c1, ite_eq_left c2] at hkf'v0
      refine ⟨0, ?_, by rw [hkf'v0]; push_cast; ring⟩
      push_cast; rw [sub_zero, abs_of_nonneg (by positivity)]; linarith
  have hK0 : 0 ≤ K := by
    have : (-1 : ℝ) < K := by
      rw [abs_le] at hKy; have : 0 ≤ A * 128 := by positivity
      linarith only [hKy.2, this]
    have : (-1 : ℤ) < K := by exact_mod_cast this
    omega
  have hKb : (K : ℝ) ≤ 2 ^ 31 + 1 := by
    rw [abs_le] at hKy; linarith only [hKy.1, h24]
  have hK33 : K < 2 ^ 33 := by
    have : (K : ℝ) < 2 ^ 33 := by linarith
    exact_mod_cast this
  have hred : pfRedSM m a = (sub64M m y (sub64M m kf' C), kf') := rfl
  rw [hred]
  refine ⟨K, hK0, ?_, ?_⟩
  · have hw := toNatBits_int kf' hkf'f (6755399441055744 + K) (by rw [hkf'v]; push_cast; ring)
      (by omega) (by omega)
    unfold pfIdx
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h1 : ExecFloat.Binary.toNatBits kf' % 2 ^ 64 % 2 ^ 32 % 256 =
        ExecFloat.Binary.toNatBits kf' % 256 := by omega
    change ExecFloat.Binary.toNatBits kf' % 2 ^ 64 % 2 ^ 32 % 256 = (K % 256).toNat
    rw [h1]
    omega
  -- kf' - C = K, t = y - K exactly
  obtain ⟨hkf, hkv⟩ := int_sub_exact m hkf'f hCf (N := 6755399441055744 + K)
    (j := 6755399441055744) (by rw [hkf'v]; push_cast; ring) (by rw [hCv]; norm_num)
    (by rw [abs_lt]; constructor <;> omega)
  push_cast at hkv
  rw [show (6755399441055744 : ℝ) + K - 6755399441055744 = K by ring] at hkv
  have htg : OnGrid (A * 128 - K) := by
    refine grid_y_sub hgA h0 (by rw [abs_le]; constructor <;> linarith [abs_le.1 hKy]) ?_
    by_cases hK0' : K = 0
    · exact Or.inl hK0'
    · right
      have : (1 : ℝ) ≤ K := by exact_mod_cast (show (1 : ℤ) ≤ K by omega)
      linarith [abs_le.1 hKy]
  obtain ⟨htf, htv⟩ := subM_spec m hyf hkf (by rw [hyv, hkv]; exact pf_big_le (by
    have := abs_le.1 hKy; rw [abs_le]; constructor <;> linarith))
  refine ⟨htf, ?_, ?_⟩
  · show val (sub64M m y (sub64M m kf' C)) = 128 * A - K
    rw [htv, hyv, hkv, roundAtM_of_onGrid m htg]; ring
  · rw [show 128 * A - K = A * 128 - K by ring]; exact hKy

/-- **The reduction in any mode** (`pfRedM`): as `pfRed_spec` in round-to-nearest. -/
theorem pfRedM_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a)
    (h24 : F32.val a < 2 ^ 24) :
    ∃ K : ℤ, 0 ≤ K ∧ (pfIdx (pfRedM m a).2).toNat % 256 = (K % 256).toNat ∧ Fin64 (pfRedM m a).1 ∧
      val (pfRedM m a).1 = 128 * F32.val a - K ∧ |128 * F32.val a - K| ≤ 1 / 2 := by
  by_cases hm : m = .nearest
  · subst hm; simp only [pfRedM, ite_true]; exact pfRed_spec ha h0 h24
  · simp only [pfRedM, hm, ite_false]; exact pfRedSM_spec m ha h0 h24

end Mathri.Pi
