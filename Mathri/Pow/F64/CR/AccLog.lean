/-
The logarithm of the accurate path of the correctly rounded binary64 `pow`: `S1 - S2` of `paLog`
against `log2 x·2^320`.

* `paM_spec`: `M = ⌊a·q/2^96⌋` with the sign of `w` is within `2^50·|w| + 1` of
  `2^320·log2(1 + w)`: Horner's `3` units of `q` scaled by `2^32·|w|`, and the series cut after
  `w^34`, `|w|^35/(1 - |w|) ≤ 2^-271·|w|`.
* `paLog_err`: at the interval of `1` with `k = 0` (where `Λ = 2^320` exactly and `S1 - S2 = ±M`),
  `S1 - S2` is within `|log2 x|·2^320/2^270 + 1` of `log2 x·2^320` (`|log2 x| ≥ 1.39·|w|`);
  elsewhere `|log2 x| ≥ 1/512` and `S1 - S2` is within `2^42` of it (`Λ`: `2^30`).
-/
module

public import Mathri.Pow.F64.CR.AccCheck
public import Mathri.Log2.F64.CR.AccSpec

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **`±M` against the logarithm**: for `|w| ≤ 1/256`, `a = |w|·2^128` and `neg` the sign of `w`,
`M = ⌊a·q/2^96⌋` with the sign of `w` is within `2^50·|w| + 1` of `2^320·log2(1 + w)`. -/
private theorem paM_spec {D : PAccData} (hD : paCoefOK D = true) {w : ℝ}
    (hw : |w| ≤ 1 / 256) {a : ℕ} (ha : (a : ℝ) = |w| * 2 ^ 128) (neg : Bool)
    (hneg : neg = true ↔ w < 0) :
    |(if neg then -((a * l64Hor neg a D.C / 2 ^ 96 : ℕ) : ℝ) else ((a * l64Hor neg a D.C / 2 ^ 96 : ℕ) : ℝ)) -
        2 ^ 320 * Real.logb 2 (1 + w)| ≤ |w| * 2 ^ 50 + 1 := by
  obtain ⟨hCl, hC, hH, -⟩ := paCoefOK_spec hD
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hL1 : 69 / 100 ≤ L := by have := Mathri.Real.log2_gt; linarith only [this]
  have hw0 := abs_nonneg w
  have ha120 : a ≤ 2 ^ 120 := by
    have h1 : |w| * 2 ^ 128 ≤ 1 / 256 * 2 ^ 128 := mul_le_mul_of_nonneg_right hw (by positivity)
    have : (a : ℝ) ≤ 2 ^ 120 := by rw [ha]; linarith only [h1]
    exact_mod_cast this
  set γ : ℕ → ℝ := fun j => 2 ^ 288 / (j * L) with hγ
  have hCγ : ∀ i < D.C.length, |(D.C.getD i 0 : ℝ) - γ (1 + i)| ≤ 1 := by
    intro i hi
    rw [hCl] at hi
    have := hC i hi
    simp only [hγ]; rw [show 1 + i = i + 1 by omega]; exact this
  obtain ⟨-, hHS⟩ := l64Hor_spec neg ha120 γ D.C 1 (by intro h; rw [h] at hCl; simp at hCl) hH hCγ
  rw [hCl] at hHS
  set H := l64Hor neg a D.C with hHd
  have hxw : (if neg then (1 : ℝ) else -1) * ((a : ℝ) / 2 ^ 128) = -w := by
    rw [ha]
    cases neg with
    | true =>
      have : w < 0 := hneg.1 rfl
      simp only [ite_true, one_mul]; rw [abs_of_neg this]; ring
    | false =>
      have : 0 ≤ w := by
        by_contra h; push Not at h; exact absurd (hneg.2 h) (by simp)
      simp only [Bool.false_eq_true, ite_false]; rw [abs_of_nonneg this]; ring
  rw [hxw] at hHS
  -- the truncation of `a·H/2^96`
  set m := a * H / 2 ^ 96 with hmd
  have hm1 : (m : ℝ) ≤ (a : ℝ) * H / 2 ^ 96 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a * H) (2 ^ 96)
  have hm2 : (a : ℝ) * H / 2 ^ 96 < m + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have := Nat.lt_div_mul_add (a := a * H) (show 0 < 2 ^ 96 by positivity)
    have h : a * H < (a * H / 2 ^ 96 + 1) * 2 ^ 96 := by rw [add_mul, one_mul]; exact this
    exact_mod_cast h
  -- with the sign: `±(a·H/2^96) = -2^32·(±a/2^128)·H`
  have hsg : |(if neg then -(m : ℝ) else (m : ℝ)) -
      (-2 ^ 32 * ((if neg then (1 : ℝ) else -1) * ((a : ℝ) / 2 ^ 128)) * H)| ≤ 1 := by
    have e : -2 ^ 32 * ((if neg then (1 : ℝ) else -1) * ((a : ℝ) / 2 ^ 128)) * H =
        if neg then -((a : ℝ) * H / 2 ^ 96) else (a : ℝ) * H / 2 ^ 96 := by
      cases neg <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> ring
    rw [e]
    cases neg <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> rw [abs_le] <;>
      constructor <;> linarith only [hm1, hm2]
  rw [hxw] at hsg
  set S := ∑ i ∈ Finset.range 34, γ (1 + i) * (-w) ^ i with hS
  set T := ∑ i ∈ Finset.range 34, (-1) ^ i * w ^ (i + 1) / (i + 1) with hT
  have hST : -2 ^ 32 * -w * S = 2 ^ 320 / L * T := by
    rw [hS, hT, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hγ]
    push_cast
    have hi : (0 : ℝ) < 1 + i := by positivity
    have hi' : (0 : ℝ) < i + 1 := by positivity
    rw [neg_pow w i]
    field_simp
    ring
  have hTay := Mathri.Real.log_one_add_taylor (w := w) (by linarith only [hw]) 34
  have hR : |w| ^ 35 / (1 - |w|) ≤ |w| / 2 ^ 271 := by
    have h34 : |w| ^ 34 ≤ (1 / 256) ^ 34 := pow_le_pow_left₀ hw0 hw 34
    have hd : (255 / 256 : ℝ) ≤ 1 - |w| := by linarith only [hw]
    rw [div_le_div_iff₀ (by linarith only [hd]) (by norm_num)]
    have e : |w| ^ 35 = |w| * |w| ^ 34 := by ring
    rw [e]
    have h3 : |w| * |w| ^ 34 * 2 ^ 271 ≤ |w| * ((1 / 256) ^ 34 * 2 ^ 271) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h34 (by norm_num)) hw0
    have h4 : |w| * ((1 / 256) ^ 34 * 2 ^ 271) ≤ |w| * (1 - |w|) :=
      mul_le_mul_of_nonneg_left (by linarith only [hd]) hw0
    linarith only [h3, h4]
  have e : -2 ^ 32 * -w * H - 2 ^ 320 * Real.logb 2 (1 + w) =
      2 ^ 32 * w * (H - S) + 2 ^ 320 / L * (T - Real.log (1 + w)) := by
    rw [Mathri.Real.logb2_eq, ← hLd]
    have := hST
    field_simp
    field_simp at this
    linear_combination this
  have hmain : |-2 ^ 32 * -w * H - 2 ^ 320 * Real.logb 2 (1 + w)| ≤ |w| * 2 ^ 50 := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32),
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 320 / L)]
    rw [abs_sub_comm] at hTay
    have t1 : 2 ^ 32 * |w| * |(H : ℝ) - S| ≤ 2 ^ 32 * |w| * 3 :=
      mul_le_mul_of_nonneg_left hHS (by positivity)
    have t2 : 2 ^ 320 / L * |T - Real.log (1 + w)| ≤ 2 ^ 320 / L * (|w| / 2 ^ 271) :=
      mul_le_mul_of_nonneg_left (hTay.trans hR) (by positivity)
    have t3 : 2 ^ 320 / L * (|w| / 2 ^ 271) ≤ 2 ^ 49 * |w| * (100 / 69) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
      have : 2 ^ 49 * |w| * (100 / 69) * (69 / 100) ≤ 2 ^ 49 * |w| * (100 / 69) * L :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      have e1 : 2 ^ 49 * |w| * (100 / 69) * (69 / 100) = 2 ^ 49 * |w| := by ring
      have e2 : (2 : ℝ) ^ 320 * (|w| / 2 ^ 271) = 2 ^ 49 * |w| := by ring
      linarith only [this, e1, e2]
    have t4 : 2 ^ 32 * |w| * 3 + 2 ^ 49 * |w| * (100 / 69) ≤ |w| * 2 ^ 50 * 1 + 0 := by
      have hw0' : 0 ≤ |w| := hw0
      linarith only [hw0']
    linarith only [t1, t2, t3, t4]
  have := abs_sub_le (if neg then -(m : ℝ) else (m : ℝ)) (-2 ^ 32 * -w * H)
    (2 ^ 320 * Real.logb 2 (1 + w))
  linarith only [this, hsg, hmain]

end Mathri.Pow

namespace Mathri.Pow

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `S1 - S2` from the outputs of the reduction. -/
private theorem paLog_val (D : PAccData) {Wd K j Zn : ℕ} (h : l64AccRed Wd = (K, j, Zn)) :
    ((paLog D Wd).1 : ℝ) - (paLog D Wd).2 =
      ((K : ℝ) - 2049) * 2 ^ 320 + D.Lam.getD j 0 +
        (if (l64W (Zn * D.Rn.getD j 0)).2 then
          -(((l64W (Zn * D.Rn.getD j 0)).1 *
            l64Hor (l64W (Zn * D.Rn.getD j 0)).2 (l64W (Zn * D.Rn.getD j 0)).1 D.C / 2 ^ 96 : ℕ) : ℝ)
        else (((l64W (Zn * D.Rn.getD j 0)).1 *
            l64Hor (l64W (Zn * D.Rn.getD j 0)).2 (l64W (Zn * D.Rn.getD j 0)).1 D.C / 2 ^ 96 : ℕ) : ℝ)) := by
  unfold paLog
  rw [h]
  dsimp only
  cases (l64W (Zn * D.Rn.getD j 0)).2 <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    push_cast <;> ring

set_option maxHeartbeats 1000000 in
/-- **The logarithm of the accurate path**: at the interval of `1` with `k = 0`, `S1 - S2` is within
`|log2 x|·2^320/2^270 + 1` of `log2 x·2^320`; elsewhere `|log2 x| ≥ 1/512` and `S1 - S2` is within
`2^43` of it. -/
theorem paLog_err {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    (|((paLog D (l64AccW x)).1 : ℝ) - (paLog D (l64AccW x)).2 - Real.logb 2 (val x) * 2 ^ 320| ≤
        |Real.logb 2 (val x)| * 2 ^ 320 / 2 ^ 270 + 1) ∨
      (1 / 512 ≤ |Real.logb 2 (val x)| ∧
        |((paLog D (l64AccW x)).1 : ℝ) - (paLog D (l64AccW x)).2 - Real.logb 2 (val x) * 2 ^ 320| ≤
          2 ^ 43) := by
  obtain ⟨sc, hsc, hW, hy⟩ := l64AccW_eq hx hpos
  have hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x hx).2.1 (by omega); linarith
  obtain ⟨f1, hlo, -, -⟩ := l64Pre_spec hx hpos hw63
  set x' := (l64Pre x).1 with hx'
  set ix := ExecFloat.Binary.toNatBits x' with hixd
  obtain ⟨hix1, hix2, hval⟩ := l64_word f1 hlo
  obtain ⟨q, j, zw, hq1, hq2, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l2_red_word ix hix2
  obtain ⟨bk, bj, bz⟩ := l2_bits ix hix2
  rw [hkk] at bk; rw [hjj] at bj; rw [hzw] at bz
  have hq0 : 2 ≤ q := by omega
  -- the reduction
  have hred := l64AccRed_eq hix1 hix2 (sc := sc)
  rw [← bk, ← bj, ← bz] at hred
  have hZ := l64Z zw (by omega) (by omega)
  -- the tables
  obtain ⟨hRl, -, -, hT⟩ := l2TabP_spec hI.tab
  obtain ⟨r, lh, ll, -, vR, -, -, -, -, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, -, -, -, hlh, hll, hwb, hlam, hone, hother⟩ := l2EntryG_spec hE
  push_cast at hll hlam
  obtain ⟨-, hRnl, hLaml, -, hEnt, -, -⟩ := L64AccOK_spec hDL
  obtain ⟨r', vR', hRn', -, -⟩ := l64AccEntry_spec (hEnt j hj)
  have hrr : (r' : ℝ) = r := by rw [← vR', ← vR]
  rw [hrr] at hRn'
  have hPL := paLamOK_spec (hD.lam j hj)
  set Rn := D.Rn.getD j 0 with hRnd
  have hRnD : (Rn : ℝ) = r * 2 ^ 43 := by rw [hRnd, hRn]; exact hRn'
  have hrR : (Rn : ℝ) / 2 ^ 43 = r := by rw [hRnD]; field_simp
  set Lam := D.Lam.getD j 0 with hLamd
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  set z := wordAbs zw with hzd
  have hzlo : (zLo j : ℝ) ≤ z := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [hzd, show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : z ≤ (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hwb' := hwb z hzlo hzhi
  -- `P = z·R·2^96`
  set Zn := (2 ^ 52 + zw % 2 ^ 52) * (if zw / 2 ^ 52 % 2 = 1 then 2 else 1) with hZnd
  have hP : ((Zn * Rn : ℕ) : ℝ) / 2 ^ 96 = z * r := by
    rw [Nat.cast_mul, hZ, hRnD]; ring
  obtain ⟨ha, hneg⟩ := l64W_spec (Zn * Rn)
  rw [hP] at ha hneg
  set w := z * r - 1 with hwd
  set aw := l64W (Zn * Rn)
  have hM := paM_spec hD.coef hwb' ha aw.2 hneg
  rw [show 1 + w = z * r by rw [hwd]; ring] at hM
  set H := l64Hor aw.2 aw.1 D.C
  set Ms : ℝ := if aw.2 then -((aw.1 * H / 2 ^ 96 : ℕ) : ℝ) else ((aw.1 * H / 2 ^ 96 : ℕ) : ℝ) with hMsd
  -- `S1 - S2`
  have hS : ((paLog D (l64AccW x)).1 : ℝ) - (paLog D (l64AccW x)).2 =
      ((q : ℝ) - 1025 - 52 * sc) * 2 ^ 320 + Lam + Ms := by
    have hK : ((q + 1024 - 52 * sc : ℕ) : ℝ) = ((q : ℝ) + 1024 - 52 * sc) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hW, paLog_val D hred, hK]; ring
  rw [hS]
  -- `log2 x = k + λ + log2 (z·R)`
  have hdec := l2_decomp hz0 hr0' (by rw [hzx, hval]) (w := w) rfl
  rw [show 1 + w = z * r by rw [hwd]; ring] at hdec
  set lam := -Real.log r / Real.log 2 with hlamd
  set ell := Real.logb 2 (z * r) with hell
  set k : ℝ := (q : ℝ) - 1024 - 52 * sc with hkd
  have hyk : Real.logb 2 (val x) = k + lam + ell := by
    rw [hy, hdec, hkd]; push_cast; ring
  rw [hyk]
  have e : ((q : ℝ) - 1025 - 52 * sc) * 2 ^ 320 + Lam + Ms - (k + lam + ell) * 2 ^ 320 =
      (Lam - (1 + lam) * 2 ^ 320) + (Ms - 2 ^ 320 * ell) := by rw [hkd]; ring
  rw [e]
  have hW0 := abs_nonneg w
  -- the table's error
  have hLamE : |(Lam : ℝ) - (1 + lam) * 2 ^ 320| ≤ 2 ^ 30 ∧ (j = iOne → (Lam : ℝ) - (1 + lam) * 2 ^ 320 = 0) := by
    constructor
    · by_cases hjo : j = iOne
      · obtain ⟨hr1, -, -⟩ := hone hjo
        rw [(hPL.1 hjo).2, hlamd, show (r : ℝ) = 1 by rw [hr1]; norm_num, Real.log_one]; norm_num
      · have := (hPL.2 hjo).2
        rw [hrR] at this
        have e2 : (Lam : ℝ) - (1 + lam) * 2 ^ 320 = 2 ^ 320 * ((Lam : ℝ) / 2 ^ 320 - 1 - lam) := by
          field_simp; ring
        rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 320)]
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ 320)
        linarith only [this]
    · intro hjo
      obtain ⟨hr1, -, -⟩ := hone hjo
      rw [(hPL.1 hjo).2, hlamd, show (r : ℝ) = 1 by rw [hr1]; norm_num, Real.log_one]; norm_num
  have hsum := abs_add_le ((Lam : ℝ) - (1 + lam) * 2 ^ 320) (Ms - 2 ^ 320 * ell)
  have hlam' : |lam| ≤ 53 / 100 := by
    have e3 : lam = (lh + ll) - (lh + ll - lam) := by ring
    rw [e3]; have := abs_sub ((lh : ℝ) + ll) (lh + ll - lam); have := abs_add_le (lh : ℝ) ll
    linarith
  have hMw : |Ms - 2 ^ 320 * ell| ≤ 2 ^ 42 + 1 := by
    have := mul_le_mul_of_nonneg_right hwb' (by positivity : (0 : ℝ) ≤ 2 ^ 50)
    have h2 : (1 / 256 : ℝ) * 2 ^ 50 = 2 ^ 42 := by norm_num
    linarith only [hM, this, h2]
  have hB : (2 : ℝ) ^ 30 + (2 ^ 42 + 1) ≤ 2 ^ 43 := by norm_num
  by_cases hk0 : k = 0
  · have hyz : k + lam + ell = Real.logb 2 z := by
      rw [hk0, zero_add, hlamd, hell, Real.logb_mul hz0.ne' hr0'.ne', Mathri.Real.logb2_eq r]; ring
    rw [hyz]
    by_cases hjo : j = iOne
    · left
      obtain ⟨hr1, -, -⟩ := hone hjo
      have hR1 : (r : ℝ) = 1 := by rw [hr1]; norm_num
      have hwz : w = z - 1 := by rw [hwd, hR1, mul_one]
      rw [hwz] at hM hwb' hW0
      have hzn := Mathri.Real.logb2_near hz0 (by linarith [(abs_le.1 hwb').2])
      rw [hLamE.2 hjo, zero_add]
      have h1 : |z - 1| * 2 ^ 50 ≤ |Real.logb 2 z| * 2 ^ 320 / 2 ^ 270 := by
        rw [mul_div_assoc]
        have : |z - 1| ≤ |Real.logb 2 z| := by linarith only [hzn, hW0]
        have h2 : (2 : ℝ) ^ 50 = 2 ^ 320 / 2 ^ 270 := by norm_num
        rw [← h2]
        exact mul_le_mul_of_nonneg_right this (by positivity)
      exact hM.trans (by linarith only [h1])
    · right
      obtain ⟨-, h2⟩ := hother hjo z hzlo hzhi
      have hy9 : 1 / 512 ≤ |Real.logb 2 z| := by
        by_cases hn : |z - 1| ≤ 1 / 32
        · have hzn := Mathri.Real.logb2_near hz0 (by linarith [(abs_le.1 hn).2])
          linarith
        · have hf := Mathri.Real.logb2_far hz0 (le_of_lt (not_le.1 hn))
          linarith
      exact ⟨hy9, hsum.trans ((add_le_add hLamE.1 hMw).trans hB)⟩
  · right
    have hk1 : 1 ≤ |k| := by
      have hki : k = (((q : ℤ) - 1024 - 52 * sc : ℤ) : ℝ) := by rw [hkd]; push_cast; ring
      have hne : (q : ℤ) - 1024 - 52 * sc ≠ 0 := by
        intro h; apply hk0; rw [hki, h]; simp
      rw [hki, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    have hy46 : 46 / 100 ≤ |k + lam + ell| := by
      have := abs_sub_abs_le_abs_sub k (k + lam + ell)
      rw [show k - (k + lam + ell) = -(lam + ell) by ring, abs_neg] at this
      have := abs_add_le lam ell
      have hell' : |ell| ≤ 1449 / 1000 * |w| := by
        have := Mathri.Real.abs_logb2_one_add_le hwb'
        rwa [show 1 + (z * r - 1) = z * r by ring] at this
      linarith [(abs_le.1 hwb').2]
    exact ⟨by linarith only [hy46], hsum.trans ((add_le_add hLamE.1 hMw).trans hB)⟩

end Mathri.Pow
