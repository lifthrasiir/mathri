/-
The accurate paths of `compoundn_cr` and `compoundn_in` on naturals (`cnAccW`, `cnAccInW`) and
what they guarantee. From the words of `x`, `X`, `T`, `qw` (`Mathri.Compoundn.CnWords`) and `n`:

    (S1, S2) = cnLog …                        log2(1 + x) ≈ (S1 - S2)/2^320
    Toff = paToff S1 S2 |n| E                 `pow`'s, E = 1075 (+ 2048 for n < 0)
    cr: paOutU (paExp D Toff) (Toff/2^256)    the word of RN((1 + x)^n), or the upper neighbour of a
                                              midpoint within 2^-248 with the top bit set
    in: paOutIn
        (…)                           an enclosure word, or a binary64 within 2^-248 with the
                                              top bit set

The undecided words go to the exact path (`Mathri.Compoundn.CR.Fn`): `powEqM` decides whether
`(1 + x)^n` is the grid point (`T = 0`, `X^n = G`), or lies on the side of `sign(n)` of it
(`x > 0`, `x^n = G`, `cn_side`).
-/
module

public import Mathri.Compoundn.F64.CR.Log
public import Mathri.Pow.F64.CR.AccOutU
public import Mathri.Pow.F64.IN.AccOut
public import Mathri.Rootn.F64.CR.Acc
import Mathri.Pow.F64.CR.AccSpec
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `E`: `1075`, plus `2048` for `n < 0` (the word `n`). -/
def cnE (n : ℕ) : ℕ := if 2 ^ 63 ≤ n then 3123 else 1075

/-- `Toff ≈ (2048 + n·log2(1 + x))·2^256`. -/
def cnT (D : PAccData) (xw Xw Tw qw n : ℕ) : ℕ :=
  paToff (cnLog D xw Xw Tw qw).1 (cnLog D xw Xw Tw qw).2 (Mathri.Rootn.rtN n) (cnE n)

/-- **The accurate word of `compoundn_cr`**: `RN((1 + x)^n)`, or a midpoint's upper neighbour with
the top bit. -/
def cnAccW (D : PAccData) (xw Xw Tw qw n : ℕ) : ℕ :=
  paOutU (paExp D (cnT D xw Xw Tw qw n)) (cnT D xw Xw Tw qw n / 2 ^ 256)

/-- **The accurate word of `compoundn_in`**. -/
def cnAccInW (D : PAccData) (xw Xw Tw qw n : ℕ) : ℕ :=
  paOutIn (paExp D (cnT D xw Xw Tw qw n)) (cnT D xw Xw Tw qw n / 2 ^ 256)

/-- The hypotheses of the accurate path: `x` in its domain, `|n·log2(1 + x)| ≤ 1100`. -/
def CnPre (x : Binary64) (n : BitVec 64) : Prop :=
  Fin64 x ∧ -1 < val x ∧ 1 / 2 ^ 126 ≤ |val x| ∧ n ≠ 0 ∧
    |(n.toInt : ℝ) * Real.logb 2 (1 + val x)| ≤ 1100

/-- `(1 + x)^n` within `64·c` of `(2^256 + R)·c`, `R = paExp D Toff`, `Toff = cnT …`. -/
private theorem cn_near {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} {n : BitVec 64} (hp : CnPre x n) {Xw Tw qw : ℕ} (hw : CnWords x Xw Tw qw) :
    let Toff := cnT D (ExecFloat.Binary.toNatBits x) Xw Tw qw n.toNat
    paExp D Toff < 2 ^ 256 ∧
      |(1 + val x) ^ n.toInt -
          (2 ^ 256 + paExp D Toff : ℕ) * (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304)| <
      64 * (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304) := by
  intro Toff
  obtain ⟨hx, h1, h2, hn0, hnl⟩ := hp
  set L := Real.logb 2 (1 + val x) with hLd
  have hsg := Mathri.Rootn.rt_toInt hn0
  have hN : Mathri.Rootn.rtN n.toNat ≤ 2 ^ 63 := by
    have := n.isLt
    unfold Mathri.Rootn.rtN
    split_ifs <;> omega
  set N := Mathri.Rootn.rtN n.toNat with hNd
  have hNL : (N : ℝ) * |L| ≤ 1100 := by
    rw [hsg, abs_mul, abs_mul, Nat.abs_cast] at hnl
    have e : |(if 2 ^ 63 ≤ n.toNat then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    rwa [e, one_mul] at hnl
  have hS := cnLog_err hI hDL hD hRn hx h1 h2 hw hN hNL
  have hT := (cnToff_err (nneg := decide (2 ^ 63 ≤ n.toNat)) hN hNL hS).1
  have eE : (if decide (2 ^ 63 ≤ n.toNat) then 3123 else 1075) = cnE n.toNat := by
    unfold cnE
    by_cases h : 2 ^ 63 ≤ n.toNat
    · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h]
  have eS : (if decide (2 ^ 63 ≤ n.toNat) then (-1 : ℝ) else 1) =
      (if 2 ^ 63 ≤ n.toNat then (-1 : ℝ) else 1) := by
    simp only [decide_eq_true_eq]
  rw [eE, eS, ← hsg] at hT
  have h := paAcc_near_t hD (t := (n.toInt : ℝ) * L) (Toff := Toff) hT
  have h1x : 0 < 1 + val x := by linarith only [h1]
  have e : (1 + val x) ^ n.toInt = (2 : ℝ) ^ ((n.toInt : ℝ) * L) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos h1x, Mathri.Real.two_rpow_eq, hLd,
      Real.logb]
    congr 1
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    field_simp
  rw [e]
  exact h

/-- A decided `paOut` is a positive word. -/
private theorem paOut_lt63 {R ie' : ℕ} (hR : R < 2 ^ 256) (h : paOut R ie' ≠ paUnd) :
    paOut R ie' < 2 ^ 63 := by
  unfold paOut at h ⊢
  by_cases h1 : 3072 ≤ ie'
  · rw [ite_eq_left h1]; norm_num
  rw [ite_eq_right h1] at h ⊢
  by_cases h2 : ie' < 972
  · rw [ite_eq_left h2]; norm_num
  rw [ite_eq_right h2] at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢ with h3 h4
  · exact absurd rfl h
  all_goals
    have hJ : (2 ^ 256 + R + paEU) / 2 ^ 203 / 2 ^ paSh ie' < 2 ^ 54 + 1 := by
      refine lt_of_le_of_lt (Nat.div_le_self _ _) ?_
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have e : (paEU : ℕ) = 64 := rfl
      rw [e]; omega
    omega

/-- **The accurate path of `compoundn_cr`**: below `2^63` its word is `RN((1 + x)^n)`; from `2^63`
it names (top bit cleared) the upper neighbour of a midpoint within `2^-248` of `(1 + x)^n`. -/
theorem cnAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} {n : BitVec 64} (hp : CnPre x n) {Xw Tw qw : ℕ} (hw : CnWords x Xw Tw qw) :
    let w := cnAccW D (ExecFloat.Binary.toNatBits x) Xw Tw qw n.toNat
    (w < 2 ^ 63 → RN64 (ExecFloat.Binary.ofNatBits w) ((1 + val x) ^ n.toInt)) ∧
      (2 ^ 63 ≤ w → 2 ^ 63 + 1 ≤ w ∧ w - 2 ^ 63 ≤ 0x7ff0000000000000 ∧
        |(1 + val x) ^ n.toInt - (val (ExecFloat.Binary.ofNatBits (w - 2 ^ 63 - 1) : Binary64) +
            (if w - 2 ^ 63 = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
              else val (ExecFloat.Binary.ofNatBits (w - 2 ^ 63) : Binary64))) / 2| <
          (1 + val x) ^ n.toInt / 2 ^ 248) := by
  intro w
  have h := cn_near hI hDL hD hRn hp hw
  set Toff := cnT D (ExecFloat.Binary.toNatBits x) Xw Tw qw n.toNat with hTd
  have hwd : w = paOutU (paExp D Toff) (Toff / 2 ^ 256) := rfl
  clear_value w
  subst hwd
  by_cases hne : paOut (paExp D Toff) (Toff / 2 ^ 256) = paUnd
  · have hm := paOutU_mid h.1 h.2 hne
    refine ⟨fun hlt => ?_, fun _ => hm⟩
    exact absurd hm.1 (by omega)
  · rw [paOutU_eq hne]
    have hlt := paOut_lt63 h.1 hne
    refine ⟨fun _ => (paOut_spec h.1 h.2 hne).2, fun hge => ?_⟩
    exact absurd hge (by omega)

/-- **The accurate path of `compoundn_in`**: below `2^63` an enclosure word; from `2^63` a
binary64 within `2^-248` of `(1 + x)^n`. -/
theorem cnAccIn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} {n : BitVec 64} (hp : CnPre x n) {Xw Tw qw : ℕ} (hw : CnWords x Xw Tw qw) :
    let w := cnAccInW D (ExecFloat.Binary.toNatBits x) Xw Tw qw n.toNat
    (w < 2 ^ 63 → InN64 w ((1 + val x) ^ n.toInt)) ∧
      (2 ^ 63 ≤ w → w - 2 ^ 63 < 0x7ff0000000000000 ∧
        |(1 + val x) ^ n.toInt - val (ExecFloat.Binary.ofNatBits (w - 2 ^ 63) : Binary64)| <
          (1 + val x) ^ n.toInt / 2 ^ 248) := by
  intro w
  have h := cn_near hI hDL hD hRn hp hw
  set Toff := cnT D (ExecFloat.Binary.toNatBits x) Xw Tw qw n.toNat with hTd
  have hwd : w = paOutIn (paExp D Toff) (Toff / 2 ^ 256) := rfl
  clear_value w
  subst hwd
  exact ⟨(paOutIn_spec h.1 h.2).1, fun hge => paOutIn_near h.1 h.2 hge⟩

/-- **The side rule**: for `x > 0` and a grid point `G = x^n` (`n ≠ 0`) within `2^-248` of
`(1 + x)^n`, `(1 + x)^n` lies above `G` for `n > 0` and below for `n < 0`. -/
theorem cn_side {x : ℝ} (hx : 0 < x) {n : ℤ} (hn : n ≠ 0) :
    (0 < n → x ^ n < (1 + x) ^ n) ∧ (n < 0 → (1 + x) ^ n < x ^ n) := by
  have hx1 : x < 1 + x := by linarith only
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    rw [zpow_natCast, zpow_natCast]
    exact pow_lt_pow_left₀ hx1 hx.le (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨(-n).toNat, by omega⟩
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_strictAnti₀ (pow_pos hx k) (pow_lt_pow_left₀ hx1 hx.le (by omega))

/-- **No two grid points are that close**: if `x^n = G` for a grid point `G` and
`|(1 + x)^n - G| < 2^-248·(1 + x)^n`, no other binary64 or midpoint lies between them (they are at
least `2^-54·G` apart). Stated for the neighbours of `G`'s cell: `(1 + x)^n` is strictly inside
the cell next to `G` on the side of `sign(n)`. -/
theorem cn_side_cell {G R : ℝ} (hG : 0 < G) (hR : |R - G| < R / 2 ^ 248) {Gn : ℝ}
    (_hGn : G < Gn) (hsep : Gn - G ≥ G / 2 ^ 54) (hup : G < R) : R < Gn := by
  have h1 := (abs_lt.1 hR).2
  have hR0 : 0 < R := hG.trans hup
  have h2 : R * (1 - 1 / 2 ^ 248) < G := by
    have e : R * (1 - 1 / 2 ^ 248) = R - R / 2 ^ 248 := by ring
    linarith only [h1, e]
  by_contra hc
  have h3 : G * (1 + 1 / 2 ^ 54) ≤ R := by
    have e : G * (1 + 1 / 2 ^ 54) = G + G / 2 ^ 54 := by ring
    linarith only [e, hsep, hc]
  have h4 := mul_le_mul_of_nonneg_right h3
    (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 248 by norm_num)
  have h5 : (1 : ℝ) ≤ (1 + 1 / 2 ^ 54) * (1 - 1 / 2 ^ 248) := by norm_num
  have h6 := mul_le_mul_of_nonneg_left h5 hG.le
  rw [mul_one, ← mul_assoc] at h6
  linarith only [h2, h4, h6]

end Mathri.Compoundn
