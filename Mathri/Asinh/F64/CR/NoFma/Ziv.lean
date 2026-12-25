/-
**Ziv's test without FMA** of the binary64 `asinh_cr`, `acosh_cr` and `atanh_cr` (`asnZiv_spec`):
`asZiv`'s test on `log X + c ≈ ℓ`, with log2's kernel with Dekker's products
(`Mathri.Log2.l64dKer`), the product by `log 2` as a head and a tail (`Mathri.Log.lnHeadD`), and a
wider bound:

    (h, l) = l64dKer X,   (rh, d) = lnHeadD h l
    m = RN(d + c),   e = RN(rh·2^-61)
    lb = rh + (m - e),   ub = rh + (m + e)

`rh + d` is within `117·2^-69·log X` of `log X` (`lnHeadD_spec`), and `rh + m` within about
`143·2^-69·ℓ` of `ℓ`, with `|m| ≤ 1.45·2^-12·ℓ`; `e` is about `256·2^-69·ℓ`, which covers that and
the roundings of `m ∓ e` (`asn_cover`). When the two ends are the same binary64, it is `RN(ℓ)`
(through `Mathri.Sinh.ziv_e`). `asZivN` chooses between the two tests.
-/
module

public import Mathri.Log2.F64.Spec
public import Mathri.Log2.F64.NoFma.Kernel
public import Mathri.Log.F64.NoFma.Core
public import Mathri.Sinh.F64.CR.Ziv
public import Mathri.Asinh.F64.CR.FastZiv
import Mathri.Asinh.F64.CR.FastZivF
import Mathri.Asinh.F64.Kernel
import Mathri.Log2.F64.Core

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `(lb, ub)` of Ziv's test on `log X + c`, without FMA. -/
def asnZiv (W : L64Words) (X c : Binary64) : Binary64 × Binary64 :=
  let r := l64dKer W X (d64 w1024)
  let q := lnHeadD r.1 r.2
  let m := q.2 + c
  let e := q.1 * d64 Mathri.Sinh.wE61
  (q.1 + (m - e), q.1 + (m + e))

/-- `asnZiv` as a program, on `[X, c, …]`: `(lb, ub)`, so that `unpack` binds `ub` on top. -/
def asnZivIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [A, X, c, …]
  .note (.rem "(lb, ub), an interval around log(X) + c, without FMA.\nh + l ~= log2(X) from log2's \
      kernel (a = 1024 is its exponent offset)") <|
  .let_ "A" (.f64 w1024)
  -- [X, A, X, c, …]
  (.let_ "X" (v# 1)
  -- [l, h, X, A, X, c, …]
  (.unpack (names := ["h", "l"]) (l64dKerIR W)
  -- [h1, l, h, X, A, X, c, …]
  (.note (.rem "Times log 2 with a head and a tail: rh = h1*(head of log 2), h1 the high part of \
      h,\nis exact and d collects the other terms") <|
  .let_ "h1" (hiIR (v# 1) 27)
  -- [rh, h1, l, h, X, A, X, c, …]
  (.let_ "rh" (.mul64 (v# 0) (.f64 wLnHa))
  -- [d, rh, h1, l, h, X, A, X, c, …]
  (.let_ "d" (.add64 (.mul64 (v# 2) (.f64 wLnH))
      (.add64 (.mul64 (v# 3) (.f64 wLnHb)) (.mul64 (.sub64 (v# 3) (v# 1)) (.f64 wLnHa))))
  -- [m, d, rh, h1, l, h, X, A, X, c, …]
  (.note (.rem "rh + m ~= log(X) + c, and e = rh*2^-61 covers the error and the rounding of m -+ \
      e") <|
  .let_ "m" (.add64 (v# 0) (v# 8))
  -- [e, m, d, rh, …]
  (.let_ "e" (.mul64 (v# 2) (.f64 Mathri.Sinh.wE61))
  (.tcons (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))
    (.tcons (.add64 (v# 3) (.add64 (v# 1) (v# 0))) .tnil)))))))))

theorem asnZivIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (X c : Binary64)
    (ρ : Env Γ) :
    (asnZivIR W).evalP pool (.cons X (.cons c ρ)) = ((asnZiv W X c).1, (asnZiv W X c).2, ()) := by
  simp only [asnZivIR, asnZiv, lnHeadD, hiIR, hi, hiWord, Exp.evalP, l64dKerIR_eval, Env.pushT,
    List.reverseAux, Env.get]

/-- log2's kernel without FMA on a normal `x > 0`, at `a = 1024` (as `lnKer_spec`). -/
theorem lnKerD_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (hx : Fin64 x)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val x) :
    Fin64 (l64dKer W x (d64 w1024)).1 ∧ Fin64 (l64dKer W x (d64 w1024)).2 ∧
      |val (l64dKer W x (d64 w1024)).1 + val (l64dKer W x (d64 w1024)).2 - Real.logb 2 (val x)| ≤
        37 / 2 ^ 69 * |Real.logb 2 (val x)| ∧
      |val (l64dKer W x (d64 w1024)).2| ≤ 1 / 2 ^ 12 * |Real.logb 2 (val x)| ∧
      (Real.logb 2 (val x) = 0 ∨ 1 / 2 ^ 54 ≤ |Real.logb 2 (val x)|) := by
  obtain ⟨fa, va⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  push_cast at va
  have k := l64KerB_spec (by norm_num) (by norm_num) (l64BodyP_ok (P := dkP) hI l64dTP) hI.tab hx
    hlo fa (A := 1024) (by rw [va]; norm_num) (Or.inl rfl)
  rw [show Real.logb 2 (val x) + 1024 - ((1024 : ℤ) : ℝ) = Real.logb 2 (val x) by push_cast; ring]
    at k
  obtain ⟨g1, g2, e1, e2, e3⟩ := k
  have hy := abs_nonneg (Real.logb 2 (val x))
  exact ⟨g1, g2, e1.trans (mul_le_mul_of_nonneg_right (by norm_num) hy),
    e2.trans (mul_le_mul_of_nonneg_right (by norm_num) hy), e3⟩

/-- **The width covers the error**, on real numbers: `rh + d` within `117·2^-69·L` of `L = y·Λ`,
`L + c` within `2^-68·ℓ` of `ℓ`, `m = RN(d + c)` and `e = RN(rh·2^-61)`. -/
private theorem asn_cover {ℓ y Λ L rh d c m e E : ℝ} (hΛ : 6931 / 10000 < Λ) (hy : 0 ≤ y)
    (hL : L = y * Λ) (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hs : |rh + d - L| ≤ (37 / 2 ^ 69 + 1 / 2 ^ 12 / 2 ^ 51 + 1 / 2 ^ 65) * L)
    (hd : |d| ≤ 1 / 2 ^ 12 * y) (hcl : |L + c - ℓ| ≤ ℓ / 2 ^ 68) (hc : |c| ≤ ℓ / 2 ^ 20)
    (hm : |m - (d + c)| ≤ 1 / 2 ^ 53 * |d + c| + E)
    (he : |e - rh * (1 / 2 ^ 61)| ≤ 1 / 2 ^ 53 * |rh * (1 / 2 ^ 61)| + E)
    (hE : E ≤ 1 / 2 ^ 1000) :
    0 ≤ e ∧ e ≤ 1 ∧ |m| ≤ 2 ^ 34 ∧ |rh| ≤ 2 ^ 41 ∧
      |rh + m - ℓ| + (|m| + e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ e := by
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by norm_num) hℓ
  have hyL : 6931 / 10000 * y ≤ L := by rw [hL]; nlinarith only [hΛ, hy]
  clear hL hΛ
  have hEℓ : E ≤ ℓ / 2 ^ 900 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 28 / 2 ^ 900 := by norm_num
    linarith only [hE, this, hℓ]
  -- `L` against `ℓ`
  obtain ⟨l1, l2⟩ := abs_le.1 hcl
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have hL1 : L ≤ ℓ + ℓ / 2 ^ 19 := by linarith only [l2, c1, hℓ0]
  have hL2 : ℓ - ℓ / 2 ^ 19 ≤ L := by linarith only [l1, c2, hℓ0]
  have hyb : y ≤ 14428 / 10000 * L := by linarith only [hyL, hy]
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  -- `rh`
  have hrh1 : rh ≤ ℓ + ℓ / 2 ^ 10 := by linarith only [s2, d1, hyb, hL1, hℓ0]
  have hrh2 : ℓ - ℓ / 2 ^ 10 ≤ rh := by linarith only [s1, d2, hyb, hL2, hL1, hℓ0]
  have hrh0 : 0 < rh := by linarith only [hrh2, hℓ0]
  rw [abs_of_pos (by positivity : 0 < rh * (1 / 2 ^ 61))] at he
  obtain ⟨e1, e2⟩ := abs_le.1 he
  -- `m`
  have bdc : |d + c| ≤ 14470 / 10000 / 2 ^ 12 * ℓ := by
    have := abs_add_le d c; linarith only [this, hd, hyb, hL1, hc, hℓ0]
  have em : |m - (d + c)| ≤ 2 / 2 ^ 65 * ℓ := by
    have := mul_le_mul_of_nonneg_left bdc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hm, this, hEℓ, hℓ0]
  have bm : |m| ≤ 1448 / 1000 / 2 ^ 12 * ℓ := by
    have := abs_sub_abs_le_abs_sub m (d + c); linarith only [this, em, bdc, hℓ0]
  -- the error of `rh + m`
  have hS : |rh + m - ℓ| ≤ 143 / 2 ^ 69 * ℓ := by
    have e : rh + m - ℓ = (rh + d - L) + (m - (d + c)) + (L + c - ℓ) := by ring
    rw [e]
    have k := abs_add_three (rh + d - L) (m - (d + c)) (L + c - ℓ)
    have em' : |m - (d + c)| ≤ 1 / 2 ^ 53 * (14470 / 10000 / 2 ^ 12 * ℓ) + ℓ / 2 ^ 900 := by
      have := mul_le_mul_of_nonneg_left bdc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [hm, this, hEℓ]
    linarith only [k, hs, em', hcl, hL1, hℓ0]
  refine ⟨by linarith only [e1, hrh2, hEℓ, hℓ0, hℓ1], by linarith only [e2, hrh1, hℓ1, hE],
    by linarith only [bm, hℓ1, hℓ0], by rw [abs_of_pos hrh0]; linarith only [hrh1, hℓ1], ?_⟩
  have he1 : e ≤ ℓ / 2 ^ 59 := by linarith only [e2, hrh1, hEℓ, hℓ0]
  have hm53 : (|m| + e) / 2 ^ 53 ≤ 24 / 2 ^ 69 * ℓ := by
    have : |m| + e ≤ 1448 / 1000 / 2 ^ 12 * ℓ + ℓ / 2 ^ 59 := by linarith only [bm, he1]
    have k : (|m| + e) / 2 ^ 53 ≤ (1448 / 1000 / 2 ^ 12 * ℓ + ℓ / 2 ^ 59) / 2 ^ 53 :=
      div_le_div_of_nonneg_right this (by norm_num)
    linarith only [k, hℓ0]
  have h200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 69 * ℓ := by
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 69 * (1 / 2 ^ 28) := by norm_num
    linarith only [this, hℓ]
  linarith only [hS, hm53, h200, e1, hrh2, hEℓ, hℓ0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **Ziv's test without FMA**: for a normal `X > 0` and `c` with `log X + c` within `2^-68·ℓ` of
`ℓ ∈ [2^-28, 750]` and `|c| ≤ 2^-20·ℓ`, if the two ends agree, they are `RN(ℓ)` (as
`asZiv_spec`). -/
theorem asnZiv_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hc1 : |val c| ≤ ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ ℓ / 2 ^ 68)
    (heq : (asnZiv W X c).1 = (asnZiv W X c).2) :
    Fin64 (asnZiv W X c).1 ∧ val (asnZiv W X c).1 = Model.roundAt fmt ℓ := by
  obtain ⟨g1, g2, k1, k2, k3⟩ := lnKerD_spec hI fX hlo
  have hy1 := abs_logb2_normal fX hlo
  obtain ⟨fE, vE⟩ := Mathri.Sinh.wE61_spec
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
    have : ℓ / 2 ^ 68 + ℓ / 2 ^ 20 < ℓ := by
      have : ℓ / 2 ^ 68 + ℓ / 2 ^ 20 = ℓ * (1 / 2 ^ 68 + 1 / 2 ^ 20) := by ring
      rw [this]; nlinarith only [hℓ0]
    linarith only [l1, c1, this]
  have hy0 : 0 < y := pos_of_mul_pos_left hyl hΛ0.le
  have hy : 1 / 2 ^ 54 ≤ |y| := by
    rcases k3 with h | h
    · exact absurd h hy0.ne'
    · exact h
  obtain ⟨frh, fd, hs, hd, brh⟩ := lnHeadD_spec g1 g2 k1 k2 hy hy1
  rw [abs_of_pos hyl] at hs
  rw [abs_of_pos hy0] at hd
  set q := lnHeadD (l64dKer W X (d64 w1024)).1 (l64dKer W X (d64 w1024)).2 with hq
  -- `m = RN(d + c)`
  have bc : |val c| ≤ 1 := by
    have : ℓ / 2 ^ 20 ≤ 1 := by linarith only [hℓ1]
    linarith only [hc1, this]
  have bd : |val q.2| ≤ 1 := by
    have : 1 / 2 ^ 12 * y ≤ 1 := by
      have := (abs_le.1 hy1).2; linarith only [this]
    linarith only [hd, this]
  have fm : Fin64 (q.2 + c) := add_fin fd fc (Mathri.Sinh.le_2_1023' (by
    have := abs_add_le (val q.2) (val c); linarith only [this, bd, bc]))
  have em := roundAt_err (val q.2 + val c)
  rw [← add_val fm, hu] at em
  -- `e = RN(rh·2^-61)`
  have fe : Fin64 (q.1 * d64 Mathri.Sinh.wE61) := mul_fin frh fE (Mathri.Sinh.le_2_1023' (by
    rw [vE, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 61)]; linarith only [brh]))
  have ee := roundAt_err (val q.1 * (1 / 2 ^ 61))
  rw [← vE, ← mul_val fe, vE, hu] at ee
  obtain ⟨c0, c1, cm, cH, cv⟩ := asn_cover hΛ hy0.le rfl hℓ hℓ1 hs hd hc2 hc1 em ee hη
  exact Mathri.Sinh.ziv_e frh fm fe le_rfl c0 c1 cm cH cv (congrArg val heq)

/-- Ziv's test with FMA (`asZiv`), or without (`nf`: `asnZiv`). -/
def asZivN (nf : Bool) (W : L64Words) (X c : Binary64) : Binary64 × Binary64 :=
  if nf then asnZiv W X c else asZiv W X c

/-- **Ziv's test, with FMA or without.** -/
theorem asZivN_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hc1 : |val c| ≤ ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ ℓ / 2 ^ 68)
    (heq : (asZivN nf W X c).1 = (asZivN nf W X c).2) :
    Fin64 (asZivN nf W X c).1 ∧ val (asZivN nf W X c).1 = Model.roundAt fmt ℓ := by
  cases nf
  · exact asZiv_spec hI fX hlo fc hℓ hℓ1 hc1 hc2 heq
  · exact asnZiv_spec hI fX hlo fc hℓ hℓ1 hc1 hc2 heq

end Mathri.Asinh
