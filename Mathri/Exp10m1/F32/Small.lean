/-
The small path of the binary32 `exp10m1` kernel in any rounding mode: for a finite binary32
`x ≠ 0` with `|x| ≤ 1/64`, `y = z·LH + z·S(z)` is within `2^-51·|10^x - 1|` of `10^x - 1`.

`z·LH` is exact (24 + 29 bits); `z·S(z)` and the sum cost one rounding each, and the sum's dominates.
-/
module

public import Mathri.Exp10m1.F32.Fn
public import Mathri.Exp10m1.F32.Poly
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The data of the small path. -/
structure X1SmallInst (W : X1Words) (nLH : ℕ) (cS : List ℚ) : Prop where
  decLH : decodes W.wLH ((nLH : ℚ) / 2 ^ 27) = true
  nLH_lt : nLH < 2 ^ 29
  dec : List.Forall₂ (fun w c => decodes w c = true) W.S cS
  bnd : ∀ c ∈ cS, |c| ≤ 8
  ne : cS ≠ []
  hB : hornerB (1 / 64) cS ≤ 1 / 16
  hE : hornerE (1 / 64) cS ≤ 1 / 2 ^ 54
  poly : SPolyOK ((nLH : ℚ) / 2 ^ 27) cS (1 / 2 ^ 57)

/-- A finite binary32 times a 29-bit multiple of `2^-27` is a binary64. -/
theorem onGrid_mul29 {x : Binary32} (hx : F32.Fin32 x) {n : ℕ} (hn : n < 2 ^ 29) :
    OnGrid (F32.val x * ((n : ℝ) / 2 ^ 27)) := by
  obtain ⟨mm, e, hXm, hm, he⟩ := F32.onGrid_val hx
  refine ⟨mm * n, e - 27, ?_, ?_, by omega⟩
  · rw [hXm, zpow_sub₀ (by norm_num)]; push_cast; ring
  · rw [abs_mul, Int.abs_natCast]
    have : (n : ℤ) < 2 ^ 29 := by exact_mod_cast hn
    calc |mm| * (n : ℤ) ≤ |mm| * (2 ^ 29 - 1) := by
          apply mul_le_mul_of_nonneg_left (by omega) (abs_nonneg _)
      _ < 2 ^ 53 := by
          have : |mm| ≤ 2 ^ 24 - 1 := by omega
          nlinarith

/-- A finite nonzero binary32 is at least `2^-149` in magnitude. -/
theorem abs_ge_tiny {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    1 / 2 ^ 149 ≤ |F32.val x| := by
  obtain ⟨mm, e, hXm, -, he⟩ := F32.onGrid_val hx
  have hm0 : mm ≠ 0 := by rintro rfl; simp [hXm] at h0
  have h1 : (1 : ℝ) ≤ |(mm : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  rw [hXm, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
  have : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
  rw [this]
  have h3 : 1 * (2 : ℝ) ^ (-149 : ℤ) ≤ |(mm : ℝ)| * 2 ^ e :=
    mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
  linarith only [h3]

/-- The last steps, on reals. -/
private theorem small_total {X F a c y h hR : ℝ} (hF : 2 * |X| ≤ |F|) (hX : 1 / 2 ^ 149 ≤ |X|) (hc : |c - X * h| ≤ 1 / 2 ^ 52 * |X * h| + 2 * η)
    (hh : |h| ≤ 1 / 8) (hhR : |h - hR| ≤ 1 / 2 ^ 54) {lh : ℝ}
    (hP : |X * (lh + hR) - F| ≤ (1 / 2 ^ 57 + 1 / 2 ^ 80) * |X|) (hl : a = X * lh)
    (hy : |y - (a + c)| ≤ 1 / 2 ^ 52 * |a + c| + 2 * η) :
    |y - F| ≤ 1 / 2 ^ 51 * |F| := by
  have hη : 2 * η ≤ 1 / 2 ^ 1074 := by unfold η; norm_num
  have hη' : 2 * η ≤ |X| / 2 ^ 900 := by
    have : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 149 / 2 ^ 900 := by norm_num
    have h2 : 1 / 2 ^ 149 / 2 ^ 900 ≤ |X| / 2 ^ 900 := by gcongr
    linarith only [hη, this, h2]
  have hXh : |X * h| ≤ |X| / 8 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hh (abs_nonneg X); linarith only [this]
  have hXd : |X * h - X * hR| ≤ |X| / 2 ^ 54 := by
    rw [← mul_sub, abs_mul]; have := mul_le_mul_of_nonneg_left hhR (abs_nonneg X)
    linarith only [this]
  -- a + c against F
  have e1 : a + c - F = (c - X * h) + (X * h - X * hR) + (X * (lh + hR) - F) := by
    rw [hl]; ring
  have hX0 := abs_nonneg X
  have hacF : |a + c - F| ≤ |X| / 2 ^ 53 := by
    rw [e1]
    have t1 := abs_add_le ((c - X * h) + (X * h - X * hR)) (X * (lh + hR) - F)
    have t2 := abs_add_le (c - X * h) (X * h - X * hR)
    have s1 : 1 / 2 ^ 52 * |X * h| ≤ 1 / 2 ^ 52 * (|X| / 8) :=
      mul_le_mul_of_nonneg_left hXh (by norm_num)
    linarith only [t1, t2, hc, s1, hXd, hP, hη', hX0]
  have hac : |a + c| ≤ |F| + |X| / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub (a + c) F; linarith only [this, hacF]
  have e2 : y - F = (y - (a + c)) + (a + c - F) := by ring
  rw [e2]
  have t3 := abs_add_le (y - (a + c)) (a + c - F)
  have s2 : 1 / 2 ^ 52 * |a + c| ≤ 1 / 2 ^ 52 * (|F| + |X| / 2 ^ 53) :=
    mul_le_mul_of_nonneg_left hac (by norm_num)
  linarith only [t3, hy, s2, hacF, hη', hF, hX0]

set_option maxHeartbeats 1000000 in
/-- **The small path in any mode.** -/
theorem x1Small_spec (m : Mode) {W : X1Words} {nLH : ℕ} {cS : List ℚ} (hI : X1SmallInst W nLH cS)
    {x : Binary32} (hx : F32.Fin32 x) (hs : |F32.val x| ≤ 1 / 64) (h0 : F32.val x ≠ 0) :
    Fin64 (x1SmallM m W x) ∧
      |val (x1SmallM m W x) - ((10 : ℝ) ^ F32.val x - 1)| ≤
        1 / 2 ^ 51 * |(10 : ℝ) ^ F32.val x - 1| := by
  set X := F32.val x with hXd
  obtain ⟨hzf, hzv⟩ := extM_spec m hx
  obtain ⟨fLH, vLH⟩ := of_decodes hI.decLH
  push_cast at vLH
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  -- a = z·LH, exactly
  have hLH : |val (f64w W.wLH)| ≤ 4 := by
    rw [vLH, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have : (nLH : ℝ) < 2 ^ 29 := by exact_mod_cast hI.nLH_lt
    linarith only [this]
  obtain ⟨haf, hav⟩ := mulM_exact m hzf fLH (by
    rw [hzv, abs_mul]
    calc |X| * |val (f64w W.wLH)| ≤ 1 / 64 * 4 := mul_le_mul hs hLH (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num) (by rw [hzv, vLH]; exact onGrid_mul29 hx hI.nLH_lt)
  rw [hzv, vLH] at hav
  -- h = S(z)
  have hR : |val (extM m x)| ≤ ((1 / 64 : ℚ) : ℝ) := by rw [hzv]; push_cast; exact hs
  obtain ⟨hhf, hhe⟩ := hornerM_err m (R := 1 / 64) (by norm_num) (by norm_num) hzf hR hI.dec
    hI.bnd hI.ne
  rw [hzv] at hhe
  have hE : ((hornerE (1 / 64) cS : ℚ) : ℝ) ≤ 1 / 2 ^ 54 := by
    have := (Rat.cast_le (K := ℝ)).2 hI.hE; push_cast at this ⊢; exact this
  have hB : |hornerR X cS| ≤ 1 / 16 := by
    have h1 := hornerR_le (R := 1 / 64) (by norm_num) (by push_cast; exact hs) cS
    have := (Rat.cast_le (K := ℝ)).2 hI.hB; push_cast at this h1 ⊢; linarith only [this, h1]
  have hhR : |val (hornerM m (extM m x) W.S) - hornerR X cS| ≤ 1 / 2 ^ 54 := hhe.trans hE
  have hh : |val (hornerM m (extM m x) W.S)| ≤ 1 / 8 := by
    have := abs_sub_abs_le_abs_sub (val (hornerM m (extM m x) W.S)) (hornerR X cS)
    linarith only [this, hhR, hB]
  -- c = z·h, rounded
  obtain ⟨hcf, hce, hca⟩ := rm_mul m hzf hhf (A := 1 / 64) (B := 1 / 8) (by rw [hzv]; exact hs) hh
    (by norm_num)
  rw [hzv, hu] at hce
  -- y = a + c, rounded
  have haa : |val (mul64M m (extM m x) (f64w W.wLH))| ≤ 1 := by
    have : |val (mul64M m (extM m x) (f64w W.wLH))| = |val (extM m x) * val (f64w W.wLH)| := by
      unfold mul64M; rw [hav, hzv, vLH]
    rw [this, abs_mul, hzv]
    calc |X| * |val (f64w W.wLH)| ≤ 1 / 64 * 4 := mul_le_mul hs hLH (abs_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  obtain ⟨hyf, hye, -⟩ := rm_add m haf hcf (A := 1) (B := 2) haa
    (hca.trans (by norm_num)) (by norm_num)
  rw [hu] at hye
  refine ⟨hyf, ?_⟩
  have hP := sPoly_real hI.poly hs
  push_cast at hP
  exact small_total (e10_abs_ge_small hs) (abs_ge_tiny hx h0) (hR := hornerR X cS) hce hh hhR
    hP hav hye
