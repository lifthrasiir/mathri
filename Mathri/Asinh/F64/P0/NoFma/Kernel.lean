/-
The logarithm of the FMA-free binary64 `asinh_p0`, `acosh_p0` and `atanh_p0`: `log X + c`, for a
normal `X > 0` and a small `c`, on the FMA-free kernel of `log2_p0`
(`Mathri.Log2.l64nKer`, within `(1.1·2^-55 + 2^-80)·|log2 X|` with `|l| ≤ (1.5/256 + 2^-30)·|log2 X|`)
and the product by `log 2` of `log_cr`'s FMA-free variant as a head and a tail
(`Mathri.Log.lnHeadD`):

    (h, l) = l64nKer X
    h1 = hi(h, 27),   rh = h1·c                    exact
    d  = l·LH + (h·cr + (h - h1)·c)
    rh + RN(d + c)                                 ≈ log X + c

`lnHeadD_specG` is `Mathri.Log.lnHeadD_spec` for any kernel within `K·|y|` with `|l| ≤ Lr·|y|`:
`rh + d` is within `(K + Lr/2^51 + 2^-65)·|y·log 2|` of `y·log 2` (`Mathri.Log.ln_sumN`). For
`log X + c` within `2^-60·ℓ` of `ℓ ∈ [2^-28, 750]` and `|c| ≤ ℓ/16`, the sum before its last
rounding is within `0.81·2^-54·ℓ` of `ℓ`, so faithful (`lnPN_spec`). No FMA.
-/
module

public import Mathri.Log.F64.NoFma.Core
public import Mathri.Log2.F64.P0.NoFma.Fn
public import Mathri.Asinh.F64.Kernel
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.Sin Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model and the program -/

/-- `log X + c` without FMA, for a normal `X > 0`: `rh + RN(d + c)`. -/
def lnPN (W : L64Words) (X c : Binary64) : Binary64 :=
  let r := l64nKer W X (d64 w1024)
  let q := lnHeadD r.1 r.2
  q.1 + (q.2 + c)

/-- `lnPN` as a program, on `[X, c, …]`. -/
def lnPNIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [A, X, c, …]
  .note (.rem "log(X) + c without FMA, for a normal X > 0 and a small c.\nh + l ~= log2(X) from \
      log2's kernel (a = 1024 is its exponent offset)") <|
  .let_ "A" (.f64 w1024)
  -- [X, A, X, c, …]
  (.let_ "X" (v# 1)
  -- [l, h, X, A, X, c, …]
  (.unpack (names := ["h", "l"]) (l64nKerIR W)
  -- [h1, l, h, X, A, X, c, …]
  (.note (.rem "Times log 2 with a head and a tail: h1*(head) is exact, h1 the high part of h; \
      the\nother terms and c are summed first") <|
  .let_ "h1" (hiIR (v# 1) 27)
  (.add64 (.mul64 (v# 0) (.f64 wLnHa))
    (.add64 (.add64 (.mul64 (v# 1) (.f64 wLnH))
      (.add64 (.mul64 (v# 2) (.f64 wLnHb)) (.mul64 (.sub64 (v# 2) (v# 0)) (.f64 wLnHa))))
      (v# 6))))))

theorem lnPNIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (X c : Binary64)
    (ρ : Env Γ) : (lnPNIR W).evalP pool (.cons X (.cons c ρ)) = lnPN W X c := by
  simp only [lnPNIR, lnPN, lnHeadD, hiIR, hi, hiWord, Exp.evalP, l64nKerIR_eval, Env.pushT,
    List.reverseAux, Env.get]

/-! ## The head and the tail, for any kernel -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **The head and the tail** against `y·log 2`, for `y ≠ 0` and a kernel within `K·|y|` whose
`|l|` is at most `Lr·|y|` (`Mathri.Log.lnHeadD_spec` at `K = 37·2^-69`, `Lr = 2^-12`). -/
theorem lnHeadD_specG {h l : Binary64} {y K Lr : ℝ} (hK : K ≤ 1 / 2 ^ 50) (hLr0 : 0 ≤ Lr)
    (hLr : Lr ≤ 1 / 64) (fh : Fin64 h) (fl : Fin64 l)
    (hk : |val h + val l - y| ≤ K * |y|) (hl : |val l| ≤ Lr * |y|)
    (hy : 1 / 2 ^ 54 ≤ |y|) (hy1 : |y| ≤ 1074) :
    Fin64 (lnHeadD h l).1 ∧ Fin64 (lnHeadD h l).2 ∧
      |val (lnHeadD h l).1 + val (lnHeadD h l).2 - y * Real.log 2| ≤
        (K + Lr / 2 ^ 51 + 1 / 2 ^ 65) * |y * Real.log 2| ∧
      |val (lnHeadD h l).2| ≤ Lr * |y| + 1 / 2 ^ 18 * |y| ∧ |val (lnHeadD h l).1| ≤ 2000 := by
  obtain ⟨fH, -, hL, hLL, hLH1, hLH2⟩ := lnw64_spec
  obtain ⟨fa, fb, hcM, hc1, hc2, hcr, hcrb⟩ := lnSplit_spec
  have hLH : |val (d64 wLnH)| ≤ 7 / 10 := by
    rw [abs_le]; constructor <;> linarith only [hLH1, hLH2]
  unfold lnHeadD
  dsimp only
  have hy0 := abs_nonneg y
  have hKY : K * |y| ≤ 1 / 2 ^ 50 * |y| := mul_le_mul_of_nonneg_right hK hy0
  have hLY : Lr * |y| ≤ 1 / 64 * |y| := mul_le_mul_of_nonneg_right hLr hy0
  have hLY0 : 0 ≤ Lr * |y| := mul_nonneg hLr0 hy0
  have hH1 : |val h| ≤ 1100 := by
    have h1 := abs_sub (val h + val l - y) (val l - y)
    rw [show val h + val l - y - (val l - y) = val h by ring] at h1
    have h2 := abs_sub (val l) y
    linarith only [h1, h2, hk, hl, hy1, hy0, hKY, hLY]
  have hH2 : |val h| ≤ 2 * |y| := by
    have h1 := abs_sub (val h + val l - y) (val l - y)
    rw [show val h + val l - y - (val l - y) = val h by ring] at h1
    have h2 := abs_sub (val l) y
    linarith only [h1, h2, hk, hl, hy0, hKY, hLY]
  have hH0 : 1 / 2 ^ 56 ≤ |val h| := by
    have h1 := abs_sub_abs_le_abs_sub y (val h)
    have h2 : |y - val h| ≤ |val h + val l - y| + |val l| := by
      have := abs_add_le (-(val h + val l - y)) (val l)
      rw [abs_neg, show -(val h + val l - y) + val l = y - val h by ring] at this; exact this
    linarith only [h1, h2, hk, hl, hy, hKY, hLY]
  have hlb : |val l| ≤ 17 := by linarith only [hl, hLY, hy1]
  -- `rh + e1 = h·c`, exact
  obtain ⟨frh, fe1, vre, brh, be1, -⟩ := l64n_th fh fa (Or.inr (le_trans (by norm_num) hH0))
    (hH1.trans (by norm_num)) hcM (by norm_num) hc1 hc2
  -- `t`, `d`
  obtain ⟨fm, em, am⟩ := rn_mul fh fb hH1 (hcrb.trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1))
    (by norm_num)
  obtain ⟨ft, et, at'⟩ := rn_add fm fe1 am (be1.trans (by
    have := mul_le_mul_of_nonneg_left hH1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    exact this.trans (by norm_num : (1 : ℝ) / 2 ^ 24 * 1100 ≤ 1))) (by norm_num)
  obtain ⟨fn, en, an⟩ := rn_mul fl fH hlb (hLH.trans (by norm_num : (7 : ℝ) / 10 ≤ 1))
    (by norm_num)
  obtain ⟨fd, ed, ad⟩ := rn_add fn ft an at' (by norm_num)
  have E := ln_sumN Mathri.Real.log2_gt hK hLr0 hLr hk hl hL hLL hLH
    hcr hcrb vre be1 (weaken_η em) (weaken_η et) (weaken_η en) (weaken_η ed) hy
  -- `|d| ≤ (Lr + 2^-18)·|y|`
  have hd : |val (l * d64 wLnH + (h * d64 wLnHb + (h - hi h 27) * d64 wLnHa))| ≤
      Lr * |y| + 1 / 2 ^ 18 * |y| := by
    have pn : |val l * val (d64 wLnH)| ≤ 7 / 10 * (Lr * |y|) := by
      rw [abs_mul]; exact mul_le_mul hl hLH (abs_nonneg _) hLY0 |>.trans_eq (by ring)
    have pm' : |val h * val (d64 wLnHb)| ≤ 2 * |y| * (1 / 2 ^ 20) := by
      rw [abs_mul]; exact mul_le_mul hH2 hcrb (abs_nonneg _) (by positivity)
    have q1 := abs_le_of_sub (weaken_η en)
    have q2 := abs_le_of_sub (weaken_η em)
    have q3 := abs_le_of_sub (weaken_η et)
    have q4 := abs_le_of_sub (weaken_η ed)
    have r1 := abs_add_le (val (l * d64 wLnH)) (val (h * d64 wLnHb + (h - hi h 27) * d64 wLnHa))
    have r2 := abs_add_le (val (h * d64 wLnHb)) (val ((h - hi h 27) * d64 wLnHa))
    have be1' : |val ((h - hi h 27) * d64 wLnHa)| ≤ 1 / 2 ^ 24 * (2 * |y|) :=
      be1.trans (mul_le_mul_of_nonneg_left hH2 (by norm_num))
    have hη' : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 140 * |y| := by
      have := mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 140)
      linarith only [this]
    linarith only [q1, q2, q3, q4, r1, r2, pn, pm', be1', hη', hy0, hLY0, hLY,
      abs_nonneg (val (l * d64 wLnH)), abs_nonneg (val (h * d64 wLnHb)),
      abs_nonneg (val (h * d64 wLnHb + (h - hi h 27) * d64 wLnHa))]
  refine ⟨frh, fd, E, hd, ?_⟩
  have := mul_le_mul_of_nonneg_left hH1 (by norm_num : (0 : ℝ) ≤ 1443 / 1000)
  linarith only [brh, this]

/-! ## `log X + c` -/

/-- **The sum**, on real numbers: `rh + d` within `0.6·2^-54·L` of `L = y·Λ`, `L + c` within
`2^-60·ℓ` of `ℓ`, `|c| ≤ ℓ/16` and `m = RN(d + c)` give `rh + m` within `ℓ/2^54` of `ℓ`. -/
private theorem pn_real {ℓ y Λ L rh d c m E : ℝ} (hΛ : 6931 / 10000 < Λ) (hy : 0 ≤ y)
    (hL : L = y * Λ) (hℓ : 1 / 2 ^ 28 ≤ ℓ)
    (hs : |rh + d - L| ≤ 6 / 10 / 2 ^ 54 * L) (hd : |d| ≤ 1 / 2 ^ 7 * y)
    (hcl : |L + c - ℓ| ≤ ℓ / 2 ^ 60) (hc : |c| ≤ ℓ / 16)
    (hm : |m - (d + c)| ≤ 1 / 2 ^ 53 * |d + c| + E) (hE : E ≤ 1 / 2 ^ 1000) :
    |rh + m - ℓ| ≤ ℓ / 2 ^ 54 := by
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by norm_num) hℓ
  have hyL : 6931 / 10000 * y ≤ L := by rw [hL]; nlinarith only [hΛ, hy]
  clear hL hΛ
  have hEℓ : E ≤ ℓ / 2 ^ 900 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 28 / 2 ^ 900 := by norm_num
    linarith only [hE, this, hℓ]
  obtain ⟨l1, l2⟩ := abs_le.1 hcl
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have hL1 : L ≤ ℓ + ℓ / 2 ^ 60 + ℓ / 16 := by linarith only [l2, c1]
  have hyb : y ≤ 14428 / 10000 * L := by linarith only [hyL, hy]
  have bdc : |d + c| ≤ 3 / 40 * ℓ := by
    have := abs_add_le d c; linarith only [this, hd, hyb, hL1, hc, hℓ0]
  have em : |m - (d + c)| ≤ 1 / 2 ^ 53 * (3 / 40 * ℓ) + ℓ / 2 ^ 900 := by
    have := mul_le_mul_of_nonneg_left bdc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hm, this, hEℓ]
  have e : rh + m - ℓ = (rh + d - L) + (m - (d + c)) + (L + c - ℓ) := by ring
  rw [e]
  have k := abs_add_three (rh + d - L) (m - (d + c)) (L + c - ℓ)
  have hsL : 6 / 10 / 2 ^ 54 * L ≤ 6 / 10 / 2 ^ 54 * (ℓ + ℓ / 2 ^ 60 + ℓ / 16) :=
    mul_le_mul_of_nonneg_left hL1 (by norm_num)
  linarith only [k, hs, hsL, em, hcl, hℓ0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **`log X + c` without FMA**: for a normal `X > 0` and `c` with `log X + c` within `2^-60·ℓ` of
`ℓ ∈ [2^-28, 750]` and `|c| ≤ ℓ/16`, the result is `RN(v)` with `v` within `ℓ/2^54` of `ℓ`. -/
theorem lnPN_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hc1 : |val c| ≤ ℓ / 16) (hc2 : |Real.log (val X) + val c - ℓ| ≤ ℓ / 2 ^ 60) :
    Fin64 (lnPN W X c) ∧ ∃ v : ℝ, val (lnPN W X c) = Model.roundAt fmt v ∧ |v - ℓ| ≤ ℓ / 2 ^ 54 := by
  obtain ⟨fa, va⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  push_cast at va
  have k := l64KerB_spec (by norm_num) (by norm_num) (l64nBody_ok hI hP) hI.tab fX hlo fa
    (A := 1024) (by rw [va]; norm_num) (Or.inl rfl)
  rw [show Real.logb 2 (val X) + 1024 - ((1024 : ℤ) : ℝ) = Real.logb 2 (val X) by push_cast; ring]
    at k
  obtain ⟨g1, g2, k1, k2, k3⟩ := k
  have hy1 := abs_logb2_normal fX hlo
  have hη := η_tiny
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  set y := Real.logb 2 (val X) with hyd
  have hlog : Real.log (val X) = y * Real.log 2 := Mathri.Real.log_eq_logb2 _
  rw [hlog] at hc2
  have hΛ := Mathri.Real.log2_gt
  have hΛ0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  -- `y > 0`
  have hyl : 0 < y * Real.log 2 := by
    obtain ⟨l1, -⟩ := abs_le.1 hc2
    obtain ⟨-, c1⟩ := abs_le.1 hc1
    have : ℓ / 2 ^ 60 + ℓ / 16 < ℓ := by
      have : ℓ / 2 ^ 60 + ℓ / 16 = ℓ * (1 / 2 ^ 60 + 1 / 16) := by ring
      rw [this]; nlinarith only [hℓ0]
    linarith only [l1, c1, this]
  have hy0 : 0 < y := pos_of_mul_pos_left hyl hΛ0.le
  have hy : 1 / 2 ^ 54 ≤ |y| := by
    rcases k3 with h | h
    · exact absurd h hy0.ne'
    · exact h
  obtain ⟨frh, fd, hs, hd, -⟩ := lnHeadD_specG (K := 11 / 10 * (1 / 2 ^ 55) + 1 / 2 ^ 80)
    (Lr := 3 / 2 * (1 / 256) + 1 / 2 ^ 30) (by norm_num) (by norm_num) (by norm_num) g1 g2 k1 k2
    hy hy1
  rw [abs_of_pos hyl] at hs
  rw [abs_of_pos hy0] at hd
  have hs' : |val (lnHeadD (l64nKer W X (d64 w1024)).1 (l64nKer W X (d64 w1024)).2).1 +
      val (lnHeadD (l64nKer W X (d64 w1024)).1 (l64nKer W X (d64 w1024)).2).2 -
        y * Real.log 2| ≤ 6 / 10 / 2 ^ 54 * (y * Real.log 2) :=
    hs.trans (mul_le_mul_of_nonneg_right (by norm_num) hyl.le)
  have hd' : |val (lnHeadD (l64nKer W X (d64 w1024)).1 (l64nKer W X (d64 w1024)).2).2| ≤
      1 / 2 ^ 7 * y := by
    have : (3 / 2 * (1 / 256) + 1 / 2 ^ 30) * y + 1 / 2 ^ 18 * y ≤ 1 / 2 ^ 7 * y := by
      nlinarith only [hy0]
    linarith only [hd, this]
  unfold lnPN
  dsimp only
  set q := lnHeadD (l64nKer W X (d64 w1024)).1 (l64nKer W X (d64 w1024)).2 with hq
  -- `m = RN(d + c)`
  have bc : |val c| ≤ 64 := by linarith only [hc1, hℓ1]
  have bd : |val q.2| ≤ 9 := by
    have := (abs_le.1 hy1).2; linarith only [hd', this]
  have fm : Fin64 (q.2 + c) := add_fin fd fc (big1023 (by
    have := abs_add_le (val q.2) (val c); linarith only [this, bd, bc]))
  have em := roundAt_err (val q.2 + val c)
  rw [← add_val fm, hu] at em
  have hS := pn_real hΛ hy0.le rfl hℓ hs' hd' hc2 hc1 em hη
  have fy : Fin64 (q.1 + (q.2 + c)) := add_fin frh fm (big1023 (by
    have := abs_sub_abs_le_abs_sub (val q.1 + val (q.2 + c)) ℓ
    rw [abs_of_pos hℓ0] at this
    have : ℓ / 2 ^ 54 ≤ ℓ := div_le_self hℓ0.le (by norm_num)
    linarith only [this, hS, hℓ1, ‹|val q.1 + val (q.2 + c)| - ℓ ≤ _›]))
  exact ⟨fy, val q.1 + val (q.2 + c), add_val fy, hS⟩

end Mathri.Asinh
