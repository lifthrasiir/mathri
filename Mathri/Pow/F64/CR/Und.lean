/-
Where the accurate path of the correctly rounded binary64 `pow` cannot decide (`paOut` returns
`paUnd`), a binary64 midpoint lies within `2^-248·s` of `s` (`paOut_und`): `J+ ≠ J-` puts the grid
point `J+·H` within `64` of `N`, and `J+` odd makes it a midpoint. So where `paAcc` returns
`paUnd`, `x^y` lies within `2^-248·x^y` of a midpoint (`paAcc_und`).
-/
module

public import Mathri.Pow.F64.CR.AccSpec
public import Mathri.Pow.F64.CR.TMD

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The grid point `J·H`, in units of `c`, within `E` of `N`, when `⌊(N ± E)/H⌋` differ. -/
private theorem paJ_mid {N E H : ℕ} (hH : 0 < H) (hEN : E ≤ N) (hne : (N + E) / H ≠ (N - E) / H) :
    N - E < (N + E) / H * H ∧ (N + E) / H * H ≤ N + E := by
  refine ⟨?_, Nat.div_mul_le_self _ _⟩
  have h1 : (N - E) / H ≤ (N + E) / H := Nat.div_le_div_right (by omega)
  have h2 : (N - E) / H < (N + E) / H := lt_of_le_of_ne h1 (Ne.symm hne)
  exact (Nat.div_lt_iff_lt_mul hH).1 h2

set_option maxRecDepth 20000 in
/-- **Where the output cannot decide, a midpoint is near**: for `s` within `64·c` of `N·c`, if
`paOut R ie'` is `paUnd`, some midpoint lies within `2^-248·s` of `s`. -/
private theorem paOut_und {R ie' : ℕ} {s : ℝ} (hR : R < 2 ^ 256)
    (hs : |s - (2 ^ 256 + R : ℕ) * (2 : ℝ) ^ ((ie' : ℤ) - 2304)| < 64 * (2 : ℝ) ^ ((ie' : ℤ) - 2304))
    (h : paOut R ie' = paUnd) :
    ∃ m, IsMid64 m ∧ |s - m| < s / 2 ^ 248 := by
  set c : ℝ := (2 : ℝ) ^ ((ie' : ℤ) - 2304) with hc
  have hc0 : 0 < c := by positivity
  set N := 2 ^ 256 + R with hN
  have hNr : (N : ℝ) = 2 ^ 256 + R := by rw [hN]; push_cast; ring
  have hN1 : 2 ^ 256 ≤ N := by rw [hN]; exact Nat.le_add_right _ _
  have hN2 : N < 2 ^ 257 := by
    rw [hN]
    calc 2 ^ 256 + R < 2 ^ 256 + 2 ^ 256 := Nat.add_lt_add_left hR _
      _ = 2 ^ 257 := by norm_num
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  have hsl : (2 ^ 256 - 64) * c < s := by
    have : 2 ^ 256 * c ≤ N * c :=
      mul_le_mul_of_nonneg_right (by rw [hNr]; linarith only [show (0:ℝ) ≤ R by positivity]) hc0.le
    linarith only [this, hs1]
  unfold paOut at h
  have hov : ¬ 3072 ≤ ie' := fun hov => by rw [ite_eq_left hov] at h; exact absurd h (by decide)
  rw [ite_eq_right hov] at h
  have hun : ¬ ie' < 972 := fun hun => by rw [ite_eq_left hun] at h; exact absurd h (by decide)
  rw [ite_eq_right hun] at h
  set sh := paSh ie' with hshd
  set H := 2 ^ (203 + sh) with hHd
  have hJdiv : ∀ M, M / 2 ^ 203 / 2 ^ sh = M / H := fun M => by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hEu : (paEU : ℕ) = 64 := rfl
  simp only [hJdiv, hEu] at h
  have hH0 : 0 < H := by positivity
  have hH203 : 2 ^ 203 ≤ H := Nat.pow_le_pow_right (by norm_num) (by omega)
  set Jp := (N + 64) / H with hJp
  have hJ : Jp ≠ (N - 64) / H ∧ Jp % 2 = 1 := by
    by_contra hJ
    rw [ite_eq_right hJ] at h
    have hJ1 : Jp ≤ 2 ^ 54 + 1 := by
      have : N + 64 < (2 ^ 54 + 2) * 2 ^ 203 := by clear_value N; omega
      have h2 : (N + 64) / H ≤ (N + 64) / 2 ^ 203 := Nat.div_le_div_left hH203 (by norm_num)
      have h3 : (N + 64) / 2 ^ 203 < 2 ^ 54 + 2 := (Nat.div_lt_iff_lt_mul (by norm_num)).2 this
      omega
    have : (if 1026 ≤ ie' then ie' - 1026 else 0) ≤ 2045 := by split_ifs <;> omega
    have h4 := Nat.mul_le_mul_right (2 ^ 52) this
    unfold paUnd at h
    omega
  obtain ⟨hJm, hJo⟩ := hJ
  obtain ⟨hlo, hhi⟩ := paJ_mid hH0 (show 64 ≤ N by clear_value N; omega) hJm
  rw [← hJp] at hlo hhi
  have hJlt : Jp < 2 ^ 54 := by
    have h1 : N + 64 < (2 ^ 54 + 1) * 2 ^ 203 := by clear_value N; omega
    have h2 : Jp ≤ (N + 64) / 2 ^ 203 := Nat.div_le_div_left hH203 (by norm_num)
    have h3 := lt_of_le_of_lt h2 ((Nat.div_lt_iff_lt_mul (by norm_num)).2 h1)
    have h4 : Jp ≠ 2 ^ 54 := fun h => by rw [h] at hJo; exact absurd hJo (by decide)
    clear_value Jp; omega
  -- the midpoint `Jp·H·c`
  set eb := ie' + sh - 1026 with hebd
  have hsh : sh = if 1026 ≤ ie' then 0 else 1026 - ie' := rfl
  have heb : ((eb : ℤ) - 1075) = 203 + (sh : ℤ) + ((ie' : ℤ) - 2304) := by
    rw [hebd]; split_ifs at hsh <;> omega
  have hHc : (H : ℝ) * c = (2 : ℝ) ^ ((eb : ℤ) - 1075) := by
    rw [hc, hHd, heb]; push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; push_cast; ring_nf
  have hJp2 : Jp = 2 * (Jp / 2) + 1 := by rw [← hJo]; exact (Nat.div_add_mod Jp 2).symm
  refine ⟨((2 * (Jp / 2) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((eb : ℤ) - 1075), ⟨Jp / 2, eb, ?_, ?_, ?_, rfl⟩, ?_⟩
  · clear_value Jp; omega
  · clear_value eb sh; split_ifs at hsh <;> omega
  · by_cases hn : 1026 ≤ ie'
    · left
      have hs0 : sh = 0 := by rw [hsh, ite_eq_left hn]
      have hH : H = 2 ^ 203 := by rw [hHd, hs0]
      rw [hH] at hlo
      have : 2 ^ 53 ≤ Jp := by
        by_contra hc'
        have : Jp * 2 ^ 203 ≤ (2 ^ 53 - 1) * 2 ^ 203 := Nat.mul_le_mul_right _ (by omega)
        omega
      clear_value Jp; omega
    · right; rw [hsh, ite_eq_right hn] at hebd; omega
  · rw [← hJp2]
    have hm : (Jp : ℝ) * 2 ^ ((eb : ℤ) - 1075) = (Jp * H : ℕ) * c := by
      rw [← hHc]; push_cast; ring
    rw [hm]
    have hlo' : (N : ℝ) - 64 < (Jp * H : ℕ) := by
      have := (Nat.cast_lt (α := ℝ)).2 hlo
      push_cast [Nat.cast_sub (show 64 ≤ N by clear_value N; omega)] at this; push_cast; linarith only [this]
    have hhi' : ((Jp * H : ℕ) : ℝ) ≤ N + 64 := by exact_mod_cast hhi
    have hd : |N * c - (Jp * H : ℕ) * c| ≤ 64 * c := by
      rw [← sub_mul, abs_mul, abs_of_pos hc0]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith only [hhi'], by linarith only [hlo']⟩)
        hc0.le
    have htri := abs_sub_le s (N * c) ((Jp * H : ℕ) * c)
    have h128 : 128 * c < s / 2 ^ 248 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith only [hsl, hc0]
    have hs' : |s - N * c| < 64 * c := hs
    linarith only [htri, hs', hd, h128]

/-- **Where the accurate path cannot decide, `x^y` is near a midpoint.** -/
theorem paAcc_und {W : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : Mathri.Log2.L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {DL : Mathri.Log2.L64AccData} (hDL : Mathri.Log2.L64AccOK W DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) {x y : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (hy : Fin64 y) (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val x)| ≤ 1100)
    (hu : paAcc D (Mathri.Log2.l64AccW x) (ExecFloat.Binary.toNatBits y) = paUnd) :
    ∃ m, IsMid64 m ∧ |val x ^ val y - m| < val x ^ val y / 2 ^ 248 :=
  have h := paAcc_nearW hI hDL hD hRn hx hpos hy hbe1 hbe2 hyL
  paOut_und h.1 h.2 hu

end Mathri.Pow
