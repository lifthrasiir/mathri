/-
The arguments of the half-angle kernel for the binary64 `asinh` and `acosh`, and its error on them:

    asinh, 2^-26 ≤ a ≤ 2^500:  r = √fma(a, a, 1),               hrKer(a, 1 + r, r + a)    (`asHalf_spec`)
    acosh, 1 < x ≤ 2^500:      M = x + 1,  r = √((x - 1)·M),    hrKer(r, M, r + x)        (`acHalf_spec`)

With roundings at most `hU`, `M`, `N` and `X` are within `2.51`, `2.51` and `2.26` of their real values, and
the quotient within `4.52`.
-/
module

public import Mathri.Asinh.F64.HalfRoot
import Mathri.F64.Exact
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `√(1 + a²)`. -/
def asHR (a : Binary64) : Binary64 := ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (d64 wOne64))

/-- `√(x² - 1)`. -/
def acHR (x : Binary64) : Binary64 := ExecFloat.Binary.sqrt ((x - d64 wOne64) * (x + d64 wOne64))

private theorem p510 : (4 : ℝ) * 2 ^ (500 : ℤ) ≤ 2 ^ (510 : ℤ) := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem b510 {v : ℝ} (h : |v| ≤ 2 ^ (510 : ℤ)) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem p1002 : (4 : ℝ) * (2 ^ (500 : ℤ) * 2 ^ (500 : ℤ)) ≤ 2 ^ (1023 : ℤ) := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem rel_big {v : ℝ} (h : 1 / 2 ^ 60 ≤ v) : Rel hU (Model.roundAt fmt v) v :=
  rel_round (rel_of_small (n := 60) (by norm_num) (.inr (h.trans (le_abs_self _))))

private theorem two_artanh {X : ℝ} (hX : 0 < X) :
    Real.log X = 2 * Real.artanh ((X - 1) / (X + 1)) := by
  have := half_split hX 0
  rw [zpow_zero, one_mul, Int.cast_zero, zero_mul, zero_div, zero_add] at this
  linarith only [this]

/-- The quotient where `k = 0`. -/
private theorem quot_le {X Xh : ℝ} (hX : 1 ≤ X) (h : Rel (3 * hU) Xh X) (h1 : Xh ≤ 1625 / 1000) :
    X ≤ 17 / 10 ∧ (X - 1) / (X + 1) ≤ 2733 / 10000 := by
  rw [Rel, abs_of_pos (show 0 < X by linarith only [hX])] at h
  have h2 := mul_le_mul_of_nonneg_right (show 3 * hU ≤ 1 / 2 ^ 17 by linarith only [hU_le])
    (show 0 ≤ X by linarith only [hX])
  have h3 := (abs_le.1 h).1
  refine ⟨by linarith only [h3, h2, h1], ?_⟩
  rw [div_le_iff₀ (by linarith only [hX])]
  linarith only [h3, h2, h1]

/-- `r + a` from the root and `a`, for `q ≤ c·(q + a)`. -/
private theorem sum_rel {r q a X c v : ℝ} (hv : 0 ≤ v) (hvc : v * c ≤ 1 / 2 ^ 18)
    (hqa : 0 < q + a) (hq : 0 < q) (hr : Rel v r q) (hc : q ≤ c * (q + a)) (hX : Rel hU X (r + a)) :
    Rel (1001 / 1000 * hU + v * c) X (q + a) := by
  refine Rel.trans' hU_pos hvc hX ?_
  rw [Rel, abs_of_pos hqa, show r + a - (q + a) = r - q by ring]
  rw [Rel, abs_of_pos hq] at hr
  have := mul_le_mul_of_nonneg_left hc hv
  linarith only [hr, this]

private theorem rel_mul {u v a b x y : ℝ} (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2 ^ 18) (h1 : Rel u a x)
    (h2 : Rel v b y) : Rel (1001 / 1000 * (u + v)) (a * b) (x * y) := by
  rw [Rel] at *
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have h3 := abs_sub_abs_le_abs_sub b y
  have h4 := mul_le_mul_of_nonneg_right hv hy
  have h5 : |b| ≤ 1001 / 1000 * |y| := by linarith only [h3, h4, h2, hy]
  have m1 := mul_le_mul h1 h5 (abs_nonneg _) (mul_nonneg hu hx)
  have m2 := mul_le_mul_of_nonneg_left h2 hx
  have a1 := abs_add_le ((a - x) * b) (x * (b - y))
  rw [abs_mul, abs_mul, show (a - x) * b + x * (b - y) = a * b - x * y by ring] at a1
  rw [abs_mul]
  have m3 : 0 ≤ v * (|x| * |y|) := by positivity
  linarith only [a1, m1, m2, m3]

/-- The kernel from its three arguments, near `n`, `m` and `X`, `n/m = (X - 1)/(X + 1)`. -/
private theorem hr_of {Q : Binary64 → Binary64} {ε : ℝ} (hQ : HalfQ Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    {N M Xh : Binary64} (fN : Fin64 N) (fM : Fin64 M) (fX : Fin64 Xh) {X n m un um : ℝ} (hX : 1 < X)
    (hm : 0 < m) (hnm : n * (X + 1) = (X - 1) * m) (hun : 0 ≤ un) (hum : 0 ≤ um)
    (hu : 1001 / 1000 * (un + um + hU) ≤ 452 / 100 * hU) (rN : Rel un (val N) n) (rM : Rel um (val M) m)
    (hN0 : 1 / 2 ^ 28 ≤ val N) (hM0 : 1 ≤ val M) (hX0 : 1 ≤ val Xh) (hX1 : val Xh ≤ 2 ^ (510 : ℤ))
    (hNM : X ≤ 17 / 10 → val N ≤ 2 ^ 62 ∧ val M ≤ 2 ^ 62) (rX : Rel (3 * hU) (val Xh) X)
    (hlog : 1625 / 1000 ≤ val Xh → |Real.log (val Xh) - Real.log X| ≤ 228 / 100 * hU) :
    Fin64 (hrKer Q N M Xh) ∧
      |val (hrKer Q N M Xh) - Real.log X| ≤ (101 / 100 * ε + 785 / 100 * hU) * Real.log X := by
  have hX2 : 0 < X + 1 := by linarith only [hX]
  have hU0 := hU_pos
  have hU1 := hU_le
  have e : n / m = (X - 1) / (X + 1) := by rw [div_eq_div_iff hm.ne' hX2.ne']; exact hnm
  refine hrKer_spec hQ hε0 hε fN fM fX hX0 hX1 hN0 hM0 (two_artanh (by linarith only [hX]))
    (div_pos (by linarith only [hX]) hX2) (fun h => ?_) hlog (fun s hs => ?_)
  · obtain ⟨h1, h2⟩ := quot_le hX.le rX h
    exact ⟨h2, hNM h1⟩
  · rw [← e]
    exact (rel_div' hU0 hun (by linarith only [hu, hum, hU0, hU1]) hum
      (by linarith only [hu, hun, hU0, hU1]) hm rN rM hs).trans
      (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

private theorem T500 : (1 : ℝ) ≤ 2 ^ (500 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)

/-- **The kernel on `asinh`.** -/
theorem asHalf_spec {Q : Binary64 → Binary64} {ε : ℝ} (hQ : HalfQ Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a) (h1 : val a ≤ 2 ^ (500 : ℤ)) :
    Fin64 (hrKer Q a (d64 wOne64 + asHR a) (asHR a + a)) ∧
      |val (hrKer Q a (d64 wOne64 + asHR a) (asHR a + a)) - Real.arsinh (val a)| ≤
        (101 / 100 * ε + 785 / 100 * hU) * Real.arsinh (val a) := by
  obtain ⟨fo, vo⟩ := wOne64_spec
  have hU0 := hU_pos
  have hU1 := hU_le
  have T0 := two_zpow_pos 500
  have T1 := T500
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hAA := mul_self_nonneg (val a)
  -- the root
  have hS1 : 1 ≤ val a * val a + 1 := by linarith only [hAA]
  have hAA2 : val a * val a ≤ 2 ^ (500 : ℤ) * 2 ^ (500 : ℤ) := mul_le_mul h1 h1 hA0.le T0.le
  have TT : (1 : ℝ) ≤ 2 ^ (500 : ℤ) * 2 ^ (500 : ℤ) := one_le_mul_of_one_le_of_one_le T1 T1
  have fh : Fin64 (ExecFloat.Binary.fma a a (d64 wOne64)) := fma_fin fa fa fo (by
    rw [vo, abs_of_pos (show 0 < val a * val a + 1 by linarith only [hS1])]
    exact le_trans (by linarith only [hAA2, TT]) p1002)
  have vh := fma_val fh
  rw [vo] at vh
  have rh : Rel hU (val (ExecFloat.Binary.fma a a (d64 wOne64))) (val a * val a + 1) := by
    rw [vh]; exact rel_big (le_trans (by norm_num) hS1)
  have hh1 : 1 ≤ val (ExecFloat.Binary.fma a a (d64 wOne64)) := by rw [vh]; exact rn_ge onGrid_one hS1
  have hh0 : 0 ≤ val (ExecFloat.Binary.fma a a (d64 wOne64)) := by linarith only [hh1]
  have fr : Fin64 (asHR a) := sqrt_fin fh hh0
  have vr : val (asHR a) = _ := sqrt_val fh hh0
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = √(val a * val a + 1) := ⟨_, rfl⟩
  have hqq : q * q = val a * val a + 1 := by rw [hq]; exact Real.mul_self_sqrt (by linarith only [hS1])
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.2 hS1
  have hqA : q ≤ 1 + val a := by
    rw [hq, Real.sqrt_le_left (by linarith only [hA0])]; linarith only [hA0]
  have hs1 : 1 ≤ √(val (ExecFloat.Binary.fma a a (d64 wOne64))) := Real.one_le_sqrt.2 hh1
  have hr1 : 1 ≤ val (asHR a) := by rw [vr]; exact rn_ge onGrid_one hs1
  have rr : Rel (1502 / 1000 * hU) (val (asHR a)) q := by
    have := Rel.trans' hU0 (by linarith only [hU1])
      (show Rel hU (val (asHR a)) _ by rw [vr]; exact rel_big (le_trans (by norm_num) hs1))
      (rel_sqrt (show 0 < val a * val a + 1 by linarith only [hS1]) hh0 (by linarith only [hU1]) rh)
    rw [← hq] at this
    rwa [show 1502 / 1000 * hU = 1001 / 1000 * hU + 501 / 1000 * hU by ring]
  have eF : Real.arsinh (val a) = Real.log (q + val a) := by
    rw [Real.arsinh, hq, sq, add_comm (val a), add_comm (1 : ℝ)]
  rw [eF]
  clear vr rh hh1 hh0 hs1 fh vh hS1 TT hAA2 hq
  generalize asHR a = r at *
  have hr2 : val r ≤ 2 * q := by
    have h2 := rr
    rw [Rel, abs_of_pos (show 0 < q by linarith only [hq1])] at h2
    have h3 := mul_le_mul_of_nonneg_right (show 1502 / 1000 * hU ≤ 1 / 2 ^ 19 by linarith only [hU1])
      (show 0 ≤ q by linarith only [hq1])
    linarith only [(abs_le.1 h2).2, h3, hq1]
  have T8 : (8 : ℝ) ≤ 2 ^ (500 : ℤ) :=
    le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 : ℤ) ≤ 500))
  have T5 := p510
  -- `M`
  have hm0 : 1 ≤ val r + 1 := by linarith only [hr1]
  have fM : Fin64 (d64 wOne64 + r) := add_fin fo fr (b510 (by
    rw [vo, add_comm, abs_of_pos (show 0 < val r + 1 by linarith only [hr1])]
    linarith only [hr2, hqA, h1, T8, T5]))
  have vM := add_val fM
  rw [vo, add_comm (1 : ℝ)] at vM
  have rM := sum_rel (c := 1) (a := 1) (X := val (d64 wOne64 + r)) (by positivity)
    (by linarith only [hU1]) (by linarith only [hq1]) (by linarith only [hq1]) rr (by linarith only [])
    (by rw [vM]; exact rel_big (le_trans (by norm_num) hm0))
  -- `X`
  have hx0 : 1 ≤ val r + val a := by linarith only [hr1, hA0]
  have fX : Fin64 (r + a) := add_fin fr fa (b510 (by
    rw [abs_of_pos (show 0 < val r + val a by linarith only [hx0])]
    linarith only [hr2, hqA, h1, T8, T5]))
  have vX := add_val fX
  have rX' : Rel hU (val (r + a)) (val r + val a) := by rw [vX]; exact rel_big (le_trans (by norm_num) hx0)
  have hqa : 1 < q + val a := by linarith only [hq1, hA0]
  have hqa0 : 0 < q + val a := by linarith only [hqa]
  have hq0 : 0 < q := by linarith only [hq1]
  have rX := (sum_rel (c := 1) (by positivity) (by linarith only [hU1]) hqa0 hq0 rr
    (by linarith only [hA0]) rX').mono (show _ ≤ 3 * hU by linarith only [hU0])
  have uX := rX
  rw [Rel, abs_of_pos hqa0] at uX
  have uX2 := mul_le_mul_of_nonneg_right (show 3 * hU ≤ 1 / 2 ^ 17 by linarith only [hU1]) hqa0.le
  have uM := rM
  rw [Rel, abs_of_pos (show 0 < q + 1 by linarith only [hq1])] at uM
  have uM2 := mul_le_mul_of_nonneg_right
    (show 1001 / 1000 * hU + 1502 / 1000 * hU * 1 ≤ 1 / 2 ^ 17 by linarith only [hU1])
    (show 0 ≤ q + 1 by linarith only [hq1])
  refine hr_of hQ hε0 hε fa fM fX (n := val a) (m := q + 1) (un := 0) hqa (by linarith only [hq1])
    (by linarith only [hqq]) le_rfl (by positivity) (by linarith only [hU0])
    (by rw [Rel, sub_self, abs_zero, zero_mul]) rM (le_trans (by norm_num) h0)
    (by rw [vM]; exact rn_ge onGrid_one hm0) (by rw [vX]; exact rn_ge onGrid_one hx0) ?_ (fun h => ?_) rX
    (fun h => ?_)
  · linarith only [(abs_le.1 uX).2, uX2, hqA, h1, T8, T5]
  · constructor
    · linarith only [h, hq1]
    · linarith only [(abs_le.1 uM).2, uM2, h, hA0]
  · -- `q ≤ 0.7·(q + a)`
    have h3 : 16 / 10 ≤ q + val a := by linarith only [(abs_le.1 uX).2, uX2, h, hqa0]
    have h4 : 48 / 100 ≤ val a := by
      by_contra hc
      push Not at hc
      have h5 := mul_le_mul hc.le hc.le hA0.le (by norm_num)
      have h6 : 112 / 100 ≤ q := by linarith only [h3, hc]
      have h7 := mul_le_mul h6 h6 (by norm_num) hq0.le
      linarith only [h5, h7, hqq]
    have h5 : q ≤ 7 / 3 * val a := by
      by_contra hc
      push Not at hc
      have h6 := mul_le_mul hc.le hc.le (by positivity) hq0.le
      have h7 := mul_le_mul h4 h4 (by norm_num) hA0.le
      linarith only [h6, h7, hqq]
    have h6 := sum_rel (c := 7 / 10) (by positivity) (by linarith only [hU1]) hqa0 hq0 rr
      (by linarith only [h5]) rX'
    refine (rel_log hqa0 (by positivity) (by linarith only [hU1]) h6).2.trans ?_
    linarith only [hU0]

/-- **The kernel on `acosh`.** -/
theorem acHalf_spec {Q : Binary64 → Binary64} {ε : ℝ} (hQ : HalfQ Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    {x : Binary64} (fx : Fin64 x) (h0 : 1 + 1 / 2 ^ 52 ≤ val x) (h1 : val x ≤ 2 ^ (500 : ℤ)) :
    Fin64 (hrKer Q (acHR x) (x + d64 wOne64) (acHR x + x)) ∧
      |val (hrKer Q (acHR x) (x + d64 wOne64) (acHR x + x)) - Real.arcosh (val x)| ≤
        (101 / 100 * ε + 785 / 100 * hU) * Real.arcosh (val x) := by
  obtain ⟨fo, vo⟩ := wOne64_spec
  have hU0 := hU_pos
  have hU1 := hU_le
  have T0 := two_zpow_pos 500
  have T8 : (8 : ℝ) ≤ 2 ^ (500 : ℤ) :=
    le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 : ℤ) ≤ 500))
  have T5 := p510
  have hA0 : 0 < val x := lt_of_lt_of_le (by norm_num) h0
  -- `g = x - 1`, `M = x + 1`
  have hg0 : 1 / 2 ^ 52 ≤ val x - 1 := by linarith only [h0]
  have hgp : 0 < val x - 1 := lt_of_lt_of_le (by norm_num) hg0
  have hm0 : 2 ≤ val x + 1 := by linarith only [h0]
  have hmp : 0 < val x + 1 := by linarith only [hm0]
  have fg : Fin64 (x - d64 wOne64) := sub_fin fx fo (b510 (by
    rw [vo, abs_of_pos hgp]; linarith only [h1, T8, T5]))
  have fM : Fin64 (x + d64 wOne64) := add_fin fx fo (b510 (by
    rw [vo, abs_of_pos hmp]; linarith only [h1, T8, T5]))
  have vM := add_val fM
  have rg : Rel hU (val (x - d64 wOne64)) (val x - 1) := by
    rw [sub_val fg, vo]; exact rel_big (le_trans (by norm_num) hg0)
  rw [vo] at vM
  have rM : Rel hU (val (x + d64 wOne64)) (val x + 1) := by
    rw [vM]; exact rel_big (le_trans (by norm_num) hm0)
  have hM1 : 1 ≤ val (x + d64 wOne64) := by rw [vM]; exact rn_ge onGrid_one (by linarith only [hm0])
  have uM := rM
  rw [Rel, abs_of_pos hmp] at uM
  have uM2 := mul_le_mul_of_nonneg_right hU1 hmp.le
  have ug := rg
  rw [Rel, abs_of_pos hgp] at ug
  have ug2 := mul_le_mul_of_nonneg_right hU1 hgp.le
  have hg1 : 1 / 2 ^ 53 ≤ val (x - d64 wOne64) := by
    have h53 : (1 : ℝ) / 2 ^ 53 = 1 / 2 ^ 52 / 2 := by norm_num
    linarith only [(abs_le.1 ug).1, ug2, hg0, hgp, h53]
  have hg2 : val (x - d64 wOne64) ≤ 2 * 2 ^ (500 : ℤ) := by linarith only [(abs_le.1 ug).2, ug2, h1, T0, hgp]
  have hM2 : val (x + d64 wOne64) ≤ 2 * 2 ^ (500 : ℤ) := by
    linarith only [(abs_le.1 uM).2, uM2, h1, T8, hmp]
  -- the product
  have hp1 : 1 / 2 ^ 53 ≤ val (x - d64 wOne64) * val (x + d64 wOne64) := by
    have := mul_le_mul hg1 hM1 zero_le_one (le_trans (by norm_num) hg1); linarith only [this]
  have hp2 := mul_le_mul hg2 hM2 (by linarith only [hM1]) (by positivity)
  have fh : Fin64 ((x - d64 wOne64) * (x + d64 wOne64)) := mul_fin fg fM (by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hp1)]
    exact le_trans (by linarith only [hp2]) p1002)
  have vh := mul_val fh
  have eS : (val x - 1) * (val x + 1) = val x * val x - 1 := by ring
  have hS : 1 / 2 ^ 52 ≤ val x * val x - 1 := by
    rw [← eS]
    have := mul_le_mul hg0 hm0 zero_le_two hgp.le; linarith only [this]
  have hSp : 0 < val x * val x - 1 := lt_of_lt_of_le (by norm_num) hS
  have rh : Rel (1001 / 1000 * hU + 1001 / 1000 * (hU + hU))
      (val ((x - d64 wOne64) * (x + d64 wOne64))) (val x * val x - 1) := by
    rw [← eS]
    exact Rel.trans' hU0 (by linarith only [hU1])
      (by rw [vh]; exact rel_big (le_trans (by norm_num) hp1))
      (rel_mul hU0 hU0 (by linarith only [hU1]) rg rM)
  have hh1 : 1 / 2 ^ 54 ≤ val ((x - d64 wOne64) * (x + d64 wOne64)) := by
    have h2 := rh
    rw [Rel, abs_of_pos hSp] at h2
    have h3 := mul_le_mul_of_nonneg_right
      (show 1001 / 1000 * hU + 1001 / 1000 * (hU + hU) ≤ 1 / 2 by linarith only [hU1]) hSp.le
    have h54 : (1 : ℝ) / 2 ^ 54 = 1 / 2 ^ 52 / 4 := by norm_num
    linarith only [(abs_le.1 h2).1, h3, hS, h54, hSp]
  have hh0 : 0 ≤ val ((x - d64 wOne64) * (x + d64 wOne64)) := le_trans (by norm_num) hh1
  -- the root
  have fr : Fin64 (acHR x) := sqrt_fin fh hh0
  have vr : val (acHR x) = _ := sqrt_val fh hh0
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = √(val x * val x - 1) := ⟨_, rfl⟩
  have hqq : q * q = val x * val x - 1 := by rw [hq]; exact Real.mul_self_sqrt hSp.le
  have hq1 : 1 / 2 ^ 26 ≤ q := by rw [hq]; exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) hS)
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq1
  have hqA : q ≤ val x := by
    rw [hq, Real.sqrt_le_left hA0.le]; linarith only [sq (val x)]
  have hs1 : 1 / 2 ^ 27 ≤ √(val ((x - d64 wOne64) * (x + d64 wOne64))) :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) hh1)
  have rr : Rel (2506 / 1000 * hU) (val (acHR x)) q := by
    have := Rel.trans' hU0 (by linarith only [hU1])
      (show Rel hU (val (acHR x)) _ by rw [vr]; exact rel_big (le_trans (by norm_num) hs1))
      (rel_sqrt hSp hh0 (by linarith only [hU1]) rh)
    rw [← hq] at this
    exact this.mono (by linarith only [hU0])
  have eF : Real.arcosh (val x) = Real.log (q + val x) := by
    rw [Real.arcosh, hq, sq, add_comm (val x)]
  rw [eF]
  clear vr rh hh1 hh0 hs1 fh vh hq hp1 hp2 rg ug ug2 hg1 hg2 fg
  generalize acHR x = r at *
  have ur := rr
  rw [Rel, abs_of_pos hq0] at ur
  have ur2 := mul_le_mul_of_nonneg_right (show 2506 / 1000 * hU ≤ 1 / 2 by linarith only [hU1]) hq0.le
  have hr1 : 1 / 2 ^ 28 ≤ val r := by
    have h28 : (1 : ℝ) / 2 ^ 28 = 1 / 2 ^ 26 / 4 := by norm_num
    linarith only [(abs_le.1 ur).1, ur2, hq1, h28, hq0]
  have hr2 : val r ≤ 2 * q := by linarith only [(abs_le.1 ur).2, ur2, hq0]
  -- `X`
  have hrp : 0 < val r := lt_of_lt_of_le (by norm_num) hr1
  have hx0 : 1 ≤ val r + val x := by linarith only [hrp, hgp]
  have fX : Fin64 (r + x) := add_fin fr fx (b510 (by
    rw [abs_of_pos (show 0 < val r + val x by linarith only [hx0])]
    linarith only [hr2, hqA, h1, T0, T5]))
  have vX := add_val fX
  have rX' : Rel hU (val (r + x)) (val r + val x) := by rw [vX]; exact rel_big (le_trans (by norm_num) hx0)
  have hqa : 1 < q + val x := by linarith only [hq0, hgp]
  have hqa0 : 0 < q + val x := by linarith only [hqa]
  have r1 := sum_rel (c := 1 / 2) (by positivity) (by linarith only [hU1]) hqa0 hq0 rr
    (by linarith only [hqA]) rX'
  have rX := r1.mono (show _ ≤ 3 * hU by linarith only [hU0])
  have uX := rX
  rw [Rel, abs_of_pos hqa0] at uX
  have uX2 := mul_le_mul_of_nonneg_right (show 3 * hU ≤ 1 / 2 ^ 17 by linarith only [hU1]) hqa0.le
  refine hr_of hQ hε0 hε fr fM fX (n := q) (m := val x + 1) (un := 2506 / 1000 * hU) (um := hU) hqa hmp
    (by linarith only [hqq]) (by positivity) hU0 (by linarith only [hU0])
    rr rM hr1 hM1 (by rw [vX]; exact rn_ge onGrid_one hx0) ?_ (fun h => ?_) rX (fun h => ?_)
  · linarith only [(abs_le.1 uX).2, uX2, hqA, h1, T0, T5]
  · constructor
    · linarith only [h, hr2, hA0]
    · linarith only [(abs_le.1 uM).2, uM2, h, hq0]
  · refine (rel_log hqa0 (by positivity) (by linarith only [hU1]) r1).2.trans ?_
    linarith only [hU0]

end Mathri.Asinh
