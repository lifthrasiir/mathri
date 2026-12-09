/-
The reduced argument of the FMA-free binary64 `log2_p0` (`Mathri.Log2.F64.P0.NoFma.Kernel`):
`w = z·R - 1 = wh + ζ` exactly, with `zl = RN(ζ)` and no FMA. `R` is a multiple of `2^-28` of at
most 29 bits, so with `zh = hi(z, 29)` (24 bits), `zo = z - zh`, `rh = hi(R, 31)` (22 bits) and
`rl = R - rh`, the products `zh·R`, `zo·rh` and `zo·rl` are exact:

    A = zh·R - 1                                           exact
    B = RN(zo·R),  ε = zo·rl - (B - zo·rh) = zo·R - B         exact
    wh = RN(A + B),  t = (A - wh) + B = A + B - wh             exact
    zl = RN(t + ε)

Every part is a multiple of `2^-81`, and small enough to be exact (`l64n_red`).
-/
import Mathri.Log2.F64.P1.NoFma.Red
import Mathri.Log2.F64.Err
import Mathri.Log2.F64.Kernel

namespace Mathri.Log2

open Mathri.F64 Mathri.NoFma FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The reduction: `(wh, zl)`. -/
def l64nRed (z r : Binary64) : Binary64 × Binary64 :=
  let zh := hi z 29
  let zo := z - zh
  let rh := hi r 31
  let a := zh * r - d64 wOne64
  let b := zo * r
  let e := zo * (r - rh) - (b - zo * rh)
  let wh := a + b
  (wh, ((a - wh) + b) + e)

/-- A multiple of `2^K` below `2^(K+53)` is a binary64 value. -/
theorem onGrid_isMul {K : ℤ} (hK : -1074 ≤ K) {x B : ℝ} (hx : IsMul K x) (hb : |x| ≤ B)
    (hB : B < 2 ^ (K + 53)) : OnGrid x := by
  obtain ⟨n, rfl⟩ := hx
  refine ⟨n, K, rfl, ?_, hK⟩
  have hp := zpow_pos (by norm_num : (0 : ℝ) < 2) K
  have e : (2 : ℝ) ^ (K + 53) = 2 ^ 53 * 2 ^ K := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
  rw [abs_mul, abs_of_pos hp] at hb
  rw [e] at hB
  have h2 : |(n : ℝ)| < 2 ^ 53 := lt_of_mul_lt_mul_right (hb.trans_lt hB) hp.le
  rw [← Int.cast_abs] at h2; exact_mod_cast h2

/-- A split part `M·2^e` with `|M| < 2^n`, at least `2^E`, is a multiple of `2^L` for
`L + n ≤ E + 1`. -/
theorem isMul_split {v : ℝ} {M e E L : ℤ} {n : ℕ} (hv : v = M * 2 ^ e) (hM : |M| < 2 ^ n)
    (hE : (2 : ℝ) ^ E ≤ |v|) (hL : L + n ≤ E + 1) : IsMul L v := by
  refine IsMul.mono ⟨M, hv⟩ ?_
  by_contra hc
  push Not at hc
  have h1 : (2 : ℝ) ^ (e + n) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hM' : |(M : ℝ)| < 2 ^ n := by rw [← Int.cast_abs]; exact_mod_cast hM
  have hp := zpow_pos (by norm_num : (0 : ℝ) < 2) e
  have : |v| < 2 ^ (e + n) :=
    calc |v| = |(M : ℝ)| * 2 ^ e := by rw [hv, abs_mul, abs_of_pos hp]
      _ < 2 ^ n * 2 ^ e := mul_lt_mul_of_pos_right hM' hp
      _ = 2 ^ (e + n) := by rw [zpow_add₀ (by norm_num), zpow_natCast]; ring
  linarith

set_option maxRecDepth 8000 in
/-- **The error of `B = RN(zo·r)`, exactly**: with `rh` the high part of `r`,
`zo·(r - rh) - (B - zo·rh) = zo·r - B`, every step exact. -/
theorem l64n_zoR {zo r rh : Binary64} (fzo : Fin64 zo) (fr : Fin64 r) (frh : Fin64 rh)
    (gr : OnGrid (val r - val rh)) (mzo : IsMul (-53) (val zo)) (mr : IsMul (-28) (val r))
    (mrh : IsMul (-22) (val rh)) (hzo : |val zo| ≤ 3 / 2 ^ 24)
    (hrl' : |val r - val rh| ≤ 1443 / 1000 / 2 ^ 21)
    (hZR : |val zo * val r| ≤ 257 / 256 / 2 ^ 23) (hBH : |val zo * val rh| ≤ 257 / 256 / 2 ^ 23) :
    Fin64 (zo * r) ∧ IsMul (-81) (val (zo * r)) ∧ |val zo * val r - val (zo * r)| ≤ 1 / 2 ^ 75 ∧
      |val (zo * r)| ≤ 1 / 2 ^ 22 ∧ Fin64 (zo * (r - rh) - (zo * r - zo * rh)) ∧
      val (zo * (r - rh) - (zo * r - zo * rh)) = val zo * val r - val (zo * r) := by
  have frl : Fin64 (r - rh) := sub_fin fr frh (big4096 (by linarith only [hrl']))
  have vrl : val (r - rh) = val r - val rh := sub_exact frl gr
  have mrl : IsMul (-28) (val (r - rh)) := by rw [vrl]; exact mr.sub (mrh.mono (by norm_num))
  -- `C = zo·rl`, exact
  have hC : |val zo * val (r - rh)| ≤ 1 / 2 ^ 42 := by
    rw [abs_mul, vrl]
    have := mul_le_mul hzo hrl' (abs_nonneg _) (by norm_num)
    linarith only [this]
  have fC : Fin64 (zo * (r - rh)) := mul_fin fzo frl (big4096 (by linarith only [hC]))
  have vC : val (zo * (r - rh)) = val zo * val (r - rh) :=
    mul_exact fC (onGrid_isMul (K := -81) (by norm_num) ((mzo.mul mrl).mono (by norm_num)) hC
      (by norm_num))
  -- `zo·rh`, exact
  have fBH : Fin64 (zo * rh) := mul_fin fzo frh (big4096 (by linarith only [hBH]))
  have vBH : val (zo * rh) = val zo * val rh :=
    mul_exact fBH (onGrid_isMul (K := -75) (by norm_num) ((mzo.mul mrh).mono (by norm_num)) hBH
      (by norm_num))
  -- `B = RN(zo·r)`
  have fB : Fin64 (zo * r) := mul_fin fzo fr (big4096 (by linarith only [hZR]))
  have eB := rn64 (val zo * val r)
  rw [← mul_val fB] at eB
  have mB : IsMul (-81) (val (zo * r)) := isMul_mul fB mzo mr (by norm_num) (by norm_num)
  have hBe : |val zo * val r - val (zo * r)| ≤ 1 / 2 ^ 75 := by
    rw [abs_sub_comm]; linarith only [eB, hZR]
  have hBb : |val (zo * r)| ≤ 1 / 2 ^ 22 := by
    have := abs_sub_abs_le_abs_sub (val (zo * r)) (val zo * val r)
    rw [abs_sub_comm (val (zo * r))] at this
    linarith only [this, hBe, hZR]
  -- `D = B - zo·rh`, exact
  have hD : |val (zo * r) - val zo * val rh| ≤ 1 / 2 ^ 40 := by
    have e : val (zo * r) - val zo * val rh =
        -(val zo * val r - val (zo * r)) + val zo * val (r - rh) := by
      rw [vrl]; ring
    rw [e]
    have := abs_add_le (-(val zo * val r - val (zo * r))) (val zo * val (r - rh))
    rw [abs_neg] at this
    linarith only [this, hBe, hC]
  have fD : Fin64 (zo * r - zo * rh) := sub_fin fB fBH (big4096 (by rw [vBH]; linarith only [hD]))
  have vD : val (zo * r - zo * rh) = val (zo * r) - val zo * val rh := by
    rw [sub_exact fD, vBH]
    rw [vBH]
    exact onGrid_isMul (K := -81) (by norm_num) (mB.sub ((mzo.mul mrh).mono (by norm_num))) hD
      (by norm_num)
  -- `ε = C - D = zo·r - B`, exact
  have veq : val zo * val (r - rh) - (val (zo * r) - val zo * val rh) =
      val zo * val r - val (zo * r) := by
    rw [vrl]; ring
  have fE : Fin64 (zo * (r - rh) - (zo * r - zo * rh)) :=
    sub_fin fC fD (big4096 (by rw [vC, vD, veq]; linarith only [hBe]))
  have vE : val (zo * (r - rh) - (zo * r - zo * rh)) = val zo * val r - val (zo * r) := by
    rw [sub_exact fE, vC, vD, veq]
    rw [vC, vD, veq]
    exact onGrid_isMul (K := -81) (by norm_num) (((mzo.mul mr).mono (by norm_num)).sub mB) hBe
      (by norm_num)
  exact ⟨fB, mB, hBe, hBb, fE, vE⟩

set_option maxRecDepth 8000 in
/-- **Fast2Sum** for `A` a multiple of `2^-52` and `B` a multiple of `2^-81` below `2^-22`:
`A - RN(A + B)` is a binary64 value. -/
theorem l64n_f2s_grid {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B) (fW : Fin64 (A + B))
    (mA : IsMul (-52) (val A)) (mB : IsMul (-81) (val B)) (hBb : |val B| ≤ 1 / 2 ^ 22)
    (hAB : |val A + val B| ≤ 1 / 255) : OnGrid (val A - val (A + B)) := by
  rcases mB.ge with hB0 | hB0
  · rw [add_val fW, hB0, add_zero, roundAt_of_onGrid (onGrid_val fA), sub_self]
    exact onGrid_zero
  have hBne : val B ≠ 0 := by
    intro h; rw [h, abs_zero] at hB0
    exact absurd hB0 (not_le.2 (zpow_pos (by norm_num) _))
  obtain ⟨E, hE1, hE2⟩ := exists_binade hBne
  have hEu : E ≤ -22 := by
    have : (2 : ℝ) ^ E ≤ 2 ^ (-22 : ℤ) :=
      hE1.trans (by rw [show (2 : ℝ) ^ (-22 : ℤ) = 1 / 2 ^ 22 by norm_num]; exact hBb)
    exact (zpow_le_zpow_iff_right₀ (by norm_num)).1 this
  have hEl : -82 ≤ E := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hB0.trans_lt hE2)
    omega
  have := sub_round_onGrid (a := val A) (b := -val B) (-52) E mA (onGrid_neg (onGrid_val fB))
    (by rwa [abs_neg]) (by rwa [abs_neg]) (by omega)
    (by rw [sub_neg_eq_add]; exact hAB.trans_lt (by norm_num)) (by omega)
  rwa [sub_neg_eq_add, ← add_val fW] at this

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **The reduced argument**: `wh + ζ = z·R - 1` exactly, `zl = RN(ζ)`, `|ζ| ≤ 2^-59`; `wh` is
zero or at least `2^-81`; `ζ = 0` where `R = 1`, and `wh = zl = 0` at `z = R = 1`. -/
theorem l64n_red {z r : Binary64} (fz : Fin64 z) (fr : Fin64 r) (hz7 : 7 / 10 ≤ val z)
    (hz15 : val z ≤ 3 / 2) (hr0 : 0 < val r) (hnr : ∃ n : ℤ, val r = n / 2 ^ 28)
    (hwb : |val z * val r - 1| ≤ 1 / 256) :
    Fin64 (l64nRed z r).1 ∧ Fin64 (l64nRed z r).2 ∧
      ∃ ζ : ℝ, val (l64nRed z r).1 + ζ = val z * val r - 1 ∧ |ζ| ≤ 1 / 2 ^ 59 ∧
        RE (val (l64nRed z r).2) ζ ∧ (val r = 1 → ζ = 0) ∧
        (val (l64nRed z r).1 = 0 ∨ 1 / 2 ^ 81 ≤ |val (l64nRed z r).1|) ∧
        (val z = 1 → val r = 1 → val (l64nRed z r).1 = 0 ∧ val (l64nRed z r).2 = 0) := by
  simp only [l64nRed]
  -- bounds
  have hzr := abs_le.1 hwb
  have hr1 : val r ≤ 1443 / 1000 := by
    by_contra h
    push Not at h
    have : 7 / 10 * (1443 / 1000) ≤ val z * val r := mul_le_mul hz7 h.le (by norm_num) (by linarith)
    linarith only [this, hzr.2]
  have hr6 : 66 / 100 ≤ val r := by
    by_contra h
    push Not at h
    have : val z * val r ≤ 3 / 2 * (66 / 100) := mul_le_mul hz15 h.le hr0.le (by norm_num)
    linarith only [this, hzr.1]
  obtain ⟨f1, v1⟩ := F64.of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at v1
  have hza : |val z| = val z := abs_of_pos (by linarith only [hz7])
  have hra : |val r| = val r := abs_of_pos hr0
  have nrm : ∀ {v : ℝ}, 6 / 10 ≤ v → v = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := fun h =>
    Or.inr (le_trans (by norm_num) (h.trans (le_abs_self _)))
  obtain ⟨fzh, ⟨M1, e1, hM1e, hM1, -⟩, gz, hzl, hzh⟩ :=
    hi_spec fz (nrm (by linarith only [hz7])) 29 ⟨by norm_num, by norm_num⟩
  obtain ⟨frh, ⟨M2, e2, hM2e, hM2, -⟩, gr, hrl, hrh⟩ :=
    hi_spec fr (nrm (by linarith only [hr6])) 31 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((29 : ℕ) : ℤ) - 52) = 1 / 2 ^ 23 by norm_num, hza] at hzl
  rw [show (2 : ℝ) ^ (((31 : ℕ) : ℤ) - 52) = 1 / 2 ^ 21 by norm_num, hra] at hrl
  rw [hza] at hzh
  rw [hra] at hrh
  set zh := hi z 29 with hzhd
  set rh := hi r 31 with hrhd
  have hzh0 : 69 / 100 ≤ val zh := by
    have := (abs_le.1 hzl).2; linarith only [this, hz7, hz15]
  have hrh0 : 1 / 2 ≤ val rh := by
    have := (abs_le.1 hrl).2; linarith only [this, hr6, hr1]
  have hzhb : val zh ≤ val z := (le_abs_self _).trans hzh
  have hrhb : |val rh| ≤ val r := hrh
  -- multiples
  have mz : IsMul (-53) (val z) := isMul_half (onGrid_val fz) (by rw [hza]; linarith only [hz7])
  obtain ⟨nr, hnr⟩ := hnr
  have mr : IsMul (-28) (val r) :=
    ⟨nr, by rw [hnr, show (2 : ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 by norm_num]; ring⟩
  have mzh : IsMul (-24) (val zh) := isMul_split hM1e (n := 24) (by simpa using hM1) (E := -1)
    (by rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_of_pos (by linarith only [hzh0])]
        linarith only [hzh0]) (by norm_num)
  have mrh : IsMul (-22) (val rh) := isMul_split hM2e (n := 22) (by simpa using hM2) (E := -1)
    (by rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_of_pos (by linarith only [hrh0])]
        linarith only [hrh0]) (by norm_num)
  -- `A = zh·r - 1`, exact
  have hP0 : 0 < val zh * val r := mul_pos (by linarith only [hzh0]) hr0
  have hPu : val zh * val r ≤ val z * val r := mul_le_mul_of_nonneg_right hzhb hr0.le
  have hPl : val z * (1 - 1 / 2 ^ 23) * val r ≤ val zh * val r := by
    refine mul_le_mul_of_nonneg_right ?_ hr0.le
    have := (abs_le.1 hzl).2; linarith only [this]
  have hP : |val zh * val r| ≤ 257 / 256 := by
    rw [abs_of_pos hP0]; linarith only [hPu, hzr.2]
  have fP : Fin64 (zh * r) := mul_fin fzh fr (big4096 (by linarith only [hP]))
  have vP : val (zh * r) = val zh * val r :=
    mul_exact fP (onGrid_isMul (K := -52) (by norm_num) ((mzh.mul mr).mono (by norm_num)) hP
      (by norm_num))
  obtain ⟨fA, vA, -⟩ := l64_sub1 fP f1 v1 (by rw [vP]; linarith only [hPl, hzr.1])
    (by rw [vP]; linarith only [hP, le_abs_self (val zh * val r)])
  rw [vP] at vA
  set A := zh * r - d64 wOne64 with hAd
  have mA : IsMul (-52) (val A) := by
    rw [vA]; exact ((mzh.mul mr).mono (by norm_num)).sub (IsMul.one (by norm_num))
  -- `zo = z - zh`, `rl = r - rh`
  have hzo : |val z - val zh| ≤ 3 / 2 ^ 24 := by linarith only [hzl, hz15]
  have fzo : Fin64 (z - zh) := sub_fin fz fzh (big4096 (by linarith only [hzo]))
  have vzo : val (z - zh) = val z - val zh := sub_exact fzo gz
  set zo := z - zh with hzod
  have mzo : IsMul (-53) (val zo) := by rw [vzo]; exact mz.sub (mzh.mono (by norm_num))
  have hrl' : |val r - val rh| ≤ 1443 / 1000 / 2 ^ 21 := by linarith only [hrl, hr1]
  have hZ1 : |val zo| * val r ≤ 257 / 256 / 2 ^ 23 := by
    rw [vzo]
    have := mul_le_mul_of_nonneg_right hzl hr0.le
    linarith only [this, hzr.2]
  have hBH : |val zo * val rh| ≤ 257 / 256 / 2 ^ 23 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hrhb (abs_nonneg (val zo))
    linarith only [this, hZ1]
  have hZR : |val zo * val r| ≤ 257 / 256 / 2 ^ 23 := by rw [abs_mul, hra]; exact hZ1
  obtain ⟨fB, mB, hBe, hBb, fE, vE⟩ :=
    l64n_zoR fzo fr frh gr mzo mr mrh (by rw [vzo]; exact hzo) hrl' hZR hBH
  set B := zo * r with hBd
  set E := zo * (r - rh) - (B - zo * rh) with hEd
  -- `wh = RN(A + B)`
  have hAB : |val A + val B| ≤ 1 / 255 := by
    have e : val A + val B = (val z * val r - 1) - (val zo * val r - val B) := by
      rw [vA, vzo]; ring
    rw [e]
    have := abs_sub (val z * val r - 1) (val zo * val r - val B)
    linarith only [this, hwb, hBe]
  have fW : Fin64 (A + B) := add_fin fA fB (big4096 (by linarith only [hAB]))
  have eW := rn64 (val A + val B)
  rw [← add_val fW] at eW
  have mW : IsMul (-81) (val (A + B)) := isMul_add fW (mA.mono (by norm_num)) mB (by norm_num)
  set wh := A + B with hwhd
  have hWe : |val A + val B - val wh| ≤ 1 / 2 ^ 60 := by
    rw [abs_sub_comm]; linarith only [eW, hAB]
  -- `A - wh` and `t = (A - wh) + B`, exact
  have hAW : |val A - val wh| ≤ 1 / 2 ^ 21 := by
    have e : val A - val wh = (val A + val B - val wh) - val B := by ring
    rw [e]
    have := abs_sub (val A + val B - val wh) (val B)
    linarith only [this, hWe, hBb]
  have fAW : Fin64 (A - wh) := sub_fin fA fW (big4096 (by linarith only [hAW]))
  -- Fast2Sum: `A` is a multiple of `2^-52`, and `|B| < 1`
  have gAW : OnGrid (val A - val wh) := l64n_f2s_grid fA fB fW mA mB hBb hAB
  have vAW : val (A - wh) = val A - val wh := sub_exact fAW gAW
  have hT : |val A - val wh + val B| ≤ 1 / 2 ^ 60 := by
    rw [show val A - val wh + val B = val A + val B - val wh by ring]; exact hWe
  have fT : Fin64 ((A - wh) + B) := add_fin fAW fB (big4096 (by rw [vAW]; linarith only [hT]))
  have vT : val ((A - wh) + B) = val A - val wh + val B := by
    rw [add_exact fT, vAW]
    rw [vAW]
    exact onGrid_isMul (K := -81) (by norm_num) (((mA.mono (by norm_num)).sub mW).add mB) hT
      (by norm_num)
  -- `zl = RN(t + ε)`
  have hTE := abs_add_le (val A - val wh + val B) (val zo * val r - val B)
  have fZl : Fin64 ((A - wh) + B + E) :=
    add_fin fT fE (big4096 (by rw [vT, vE]; linarith only [hT, hBe, hTE]))
  have vZl := add_val fZl
  rw [vT, vE] at vZl
  have hζ : val wh + (val A - val wh + val B + (val zo * val r - val B)) = val z * val r - 1 := by
    rw [vA, vzo]; ring
  -- `R = 1`: `B = zo`, `wh = z - 1`, `ζ = 0`
  have hR1 : val r = 1 → val wh = val z - 1 := by
    intro hr1'
    have vB : val B = val zo := by
      rw [mul_exact fB (by rw [hr1', mul_one]; exact onGrid_val fzo), hr1', mul_one]
    rw [add_val fW, vA, vB, vzo, hr1', mul_one,
      show val zh - 1 + (val z - val zh) = val z - 1 by ring]
    refine roundAt_of_onGrid (near1_sub_grid (onGrid_val fz) ?_)
    have := hwb; rw [hr1', mul_one] at this; exact this.trans (by norm_num)
  have hζ0 : val r = 1 → val A - val wh + val B + (val zo * val r - val B) = 0 := by
    intro hr1'; rw [hR1 hr1', vA, vzo, hr1']; ring
  refine ⟨fW, fZl, val A - val wh + val B + (val zo * val r - val B), hζ, ?_, ?_, hζ0, ?_, ?_⟩
  · have := abs_add_le (val A - val wh + val B) (val zo * val r - val B)
    linarith only [this, hT, hBe]
  · exact re_of vZl
  · rcases mW.ge with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans (by norm_num) h)
  · intro hz1 hr1'
    refine ⟨by rw [hR1 hr1', hz1, sub_self], ?_⟩
    rw [vZl, hζ0 hr1']
    exact roundAt_of_onGrid onGrid_zero

end Mathri.Log2
