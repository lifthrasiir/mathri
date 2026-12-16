/-
The path of the binary64 `tanh_p2` without FMA on `2^-27 ≤ a < 9/16` (`Mathri.Sinh.h2nThPadeF`) is
within 3 ulp of `tanh a` (`h2nThPade_spec`).

`y = (a·w)·(N/D) + a` with `w = a·a` and `N ≈ P(s)`, `D ≈ D(s)` by Horner steps of a product and a
sum (`Mathri.Sinh.h2nHorner`), `s = a²`: `N` within `2^-54` and `D` within `2^-52` as with FMA
(`Mathri.Sinh.h2ThPade_spec`), so the quotient is within `1.54·2^-53` of `P(s)/D(s)`. With the
approximant's `a·s/2^54` and the last product's rounding, `y` is within `2^-53·(tanh a + 3.5·a·s)`,
and `a·s ≤ 0.36·tanh a`. `h2nThC` and `h2nThDiv` are copies of private lemmas of
`Mathri.Sinh.F64.P2.TanhPade`.
-/
module

public import Mathri.Sinh.F64.P2.NoFma.Fn
public import Mathri.Sinh.F64.P2.TanhPade
import Mathri.Sinh.F64.P2.NoFma.Err
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A coefficient's value and bound. -/
private theorem h2nThC {w : ℕ} {q : ℚ} {B : ℚ} (hd : decodes w q = true) (hB : |q| ≤ B) :
    Fin64 (d64 w) ∧ val (d64 w) = q ∧ |val (d64 w)| ≤ B := by
  obtain ⟨f, v⟩ := of_decodes hd
  refine ⟨f, v, ?_⟩
  rw [v]; exact_mod_cast hB

/-- The quotient against the exact one. -/
private theorem h2nThDiv {N Nh Dd Dh : ℝ} (hDh : 1 ≤ Dh) (hDd : |Dd - Dh| ≤ 2 / 2 ^ 53)
    (hN : |N - Nh| ≤ 1 / 2 ^ 54) (hNh : |Nh| ≤ 342 / 1000) :
    |N / Dd - Nh / Dh| ≤ 119 / 100 / 2 ^ 53 := by
  have hDd1 : Dh * (1 - 2 / 2 ^ 53) ≤ Dd := by
    have := (abs_le.1 hDd).1; nlinarith only [this, hDh]
  have hDd0 : 0 < Dd := lt_of_lt_of_le (by nlinarith only [hDh]) hDd1
  have hDh0 : 0 < Dh := by linarith only [hDh]
  rw [div_sub_div _ _ hDd0.ne' hDh0.ne', abs_div, abs_of_pos (mul_pos hDd0 hDh0),
    div_le_iff₀ (mul_pos hDd0 hDh0)]
  have e : N * Dh - Dd * Nh = (N - Nh) * Dh - Nh * (Dd - Dh) := by ring
  rw [e]
  have k1 : |(N - Nh) * Dh| ≤ 1 / 2 ^ 54 * Dh := by
    rw [abs_mul, abs_of_pos hDh0]; exact mul_le_mul_of_nonneg_right hN hDh0.le
  have k2 : |Nh * (Dd - Dh)| ≤ 342 / 1000 * (2 / 2 ^ 53) := pm hNh hDd
  have k3 := abs_sub ((N - Nh) * Dh) (Nh * (Dd - Dh))
  have k4 : Dh * (1 - 2 / 2 ^ 53) * Dh ≤ Dd * Dh := mul_le_mul_of_nonneg_right hDd1 hDh0.le
  have k5 : Dh ≤ Dh * Dh := by nlinarith only [hDh]
  nlinarith only [k1, k2, k3, k4, k5, hDh]

set_option maxHeartbeats 1000000 in
/-- The numerator `N ≈ P(s)`. -/
private theorem h2nThNum {W : H2Words} {w : Binary64} {s : ℝ}
    (gw : Fin64 w) (hws : |val w - s| ≤ 81 / 256 / 2 ^ 53 + 1 / 2 ^ 200)
    (hwR : |val w| ≤ 3165 / 10000) (hsa : |s| ≤ 81 / 256)
    (fp0 : Fin64 (d64 W.wP0)) (fp1 : Fin64 (d64 W.wP1)) (fp2 : Fin64 (d64 W.wP2))
    (fp3 : Fin64 (d64 W.wP3)) (ap0 : |val (d64 W.wP0)| ≤ 33334 / 100000)
    (ap1 : |val (d64 W.wP1)| ≤ 2354 / 100000) (ap2 : |val (d64 W.wP2)| ≤ 375 / 10 ^ 6)
    (ap3 : |val (d64 W.wP3)| ≤ 13 / 10 ^ 7) :
    Fin64 (h2nThN W w) ∧
    |val (h2nThN W w) - (val (d64 W.wP0) + s * (val (d64 W.wP1) +
      s * (val (d64 W.wP2) + s * val (d64 W.wP3))))| ≤ 1 / 2 ^ 54 ∧
    |val (d64 W.wP0) + s * (val (d64 W.wP1) + s * (val (d64 W.wP2) + s * val (d64 W.wP3)))| ≤
      342 / 1000 := by
  have hw1 : |val w| ≤ 1 := hwR.trans (by norm_num)
  have z0 : ∀ v : ℝ, |v - v| ≤ 0 := fun v => by simp
  -- n2
  obtain ⟨gn2, en2, -⟩ := h2nMadd gw fp3 fp2 hw1 ap3 ap2 (by norm_num)
  set n2 := w * d64 W.wP3 + d64 W.wP2
  have en2' : |val n2 - (val w * val (d64 W.wP3) + val (d64 W.wP2))| ≤
      1 / 9007199254740992 * |val w * val (d64 W.wP3) + val (d64 W.wP2)| +
        (1 / 2 ^ 52 * (3165 / 10000 * (13 / 10 ^ 7)) + 1 / 2 ^ 198) := by
    have := pm hwR ap3; linarith only [en2, this]
  have En2 : |val n2 - (val (d64 W.wP2) + s * val (d64 W.wP3))| ≤ 1 / 2 ^ 62 :=
    (h2nHorner hws hwR ap3 (z0 _) ap2 en2').trans (by norm_num)
  have Hn2 : |val (d64 W.wP2) + s * val (d64 W.wP3)| ≤ 376 / 10 ^ 6 :=
    (abs_add_le _ _).trans (by have := pm hsa ap3; linarith only [this, ap2])
  have an2 : |val n2| ≤ 377 / 10 ^ 6 := by have := abs_le_of_sub En2; linarith only [this, Hn2]
  -- n1
  obtain ⟨gn1, en1, -⟩ := h2nMadd gw gn2 fp1 hw1 an2 ap1 (by norm_num)
  set n1 := w * n2 + d64 W.wP1
  set Qn2 := val (d64 W.wP2) + s * val (d64 W.wP3)
  have en1' : |val n1 - (val w * val n2 + val (d64 W.wP1))| ≤
      1 / 9007199254740992 * |val w * val n2 + val (d64 W.wP1)| +
        (1 / 2 ^ 52 * (3165 / 10000 * (377 / 10 ^ 6)) + 1 / 2 ^ 198) := by
    have := pm hwR an2; linarith only [en1, this]
  have En1 : |val n1 - (val (d64 W.wP1) + s * Qn2)| ≤ 1 / 2 ^ 58 :=
    (h2nHorner hws hwR Hn2 En2 ap1 en1').trans (by norm_num)
  have Hn1 : |val (d64 W.wP1) + s * Qn2| ≤ 2366 / 10 ^ 5 :=
    (abs_add_le _ _).trans (by have := pm hsa Hn2; linarith only [this, ap1])
  have an1 : |val n1| ≤ 2367 / 10 ^ 5 := by have := abs_le_of_sub En1; linarith only [this, Hn1]
  -- N
  obtain ⟨gN, eN, -⟩ := h2nMadd gw gn1 fp0 hw1 an1 ap0 (by norm_num)
  set N := w * n1 + d64 W.wP0
  set Qn1 := val (d64 W.wP1) + s * Qn2
  have eN' : |val N - (val w * val n1 + val (d64 W.wP0))| ≤
      1 / 9007199254740992 * |val w * val n1 + val (d64 W.wP0)| +
        (1 / 2 ^ 52 * (3165 / 10000 * (2367 / 10 ^ 5)) + 1 / 2 ^ 198) := by
    have := pm hwR an1; linarith only [eN, this]
  have EN : |val N - (val (d64 W.wP0) + s * Qn1)| ≤ 1 / 2 ^ 54 :=
    (h2nHorner hws hwR Hn1 En1 ap0 eN').trans (by norm_num)
  have HN : |val (d64 W.wP0) + s * Qn1| ≤ 342 / 1000 :=
    (abs_add_le _ _).trans (by have := pm hsa Hn1; linarith only [this, ap0])
  exact ⟨gN, EN, HN⟩

set_option maxHeartbeats 1000000 in
/-- The denominator `D ≈ D(s)`. -/
private theorem h2nThDen {W : H2Words} {w : Binary64} {s : ℝ}
    (gw : Fin64 w) (hws : |val w - s| ≤ 81 / 256 / 2 ^ 53 + 1 / 2 ^ 200)
    (hwR : |val w| ≤ 3165 / 10000) (hsa : |s| ≤ 81 / 256)
    (fd1 : Fin64 (d64 W.wD1)) (fd2 : Fin64 (d64 W.wD2)) (fd3 : Fin64 (d64 W.wD3))
    (fd4 : Fin64 (d64 W.wD4)) (ad1 : |val (d64 W.wD1)| ≤ 4706 / 10 ^ 4)
    (ad2 : |val (d64 W.wD2)| ≤ 2746 / 10 ^ 5) (ad3 : |val (d64 W.wD3)| ≤ 404 / 10 ^ 6)
    (ad4 : |val (d64 W.wD4)| ≤ 14 / 10 ^ 7) :
    Fin64 (h2nThD W w) ∧
    |val (h2nThD W w) - (1 + s * (val (d64 W.wD1) + s * (val (d64 W.wD2) + s * (val (d64 W.wD3) +
        s * val (d64 W.wD4)))))| ≤ 2 / 2 ^ 53 := by
  have hw1 : |val w| ≤ 1 := hwR.trans (by norm_num)
  have z0 : ∀ v : ℝ, |v - v| ≤ 0 := fun v => by simp
  obtain ⟨f1, v1⟩ := wOne64_spec
  have a1 : |val (d64 wOne64)| ≤ 1 := by rw [v1]; norm_num
  -- e3
  obtain ⟨gd3, ed3, -⟩ := h2nMadd gw fd4 fd3 hw1 ad4 ad3 (by norm_num)
  set e3 := w * d64 W.wD4 + d64 W.wD3
  have ed3' : |val e3 - (val w * val (d64 W.wD4) + val (d64 W.wD3))| ≤
      1 / 9007199254740992 * |val w * val (d64 W.wD4) + val (d64 W.wD3)| +
        (1 / 2 ^ 52 * (3165 / 10000 * (14 / 10 ^ 7)) + 1 / 2 ^ 198) := by
    have := pm hwR ad4; linarith only [ed3, this]
  have Ed3 : |val e3 - (val (d64 W.wD3) + s * val (d64 W.wD4))| ≤ 1 / 2 ^ 62 :=
    (h2nHorner hws hwR ad4 (z0 _) ad3 ed3').trans (by norm_num)
  have Hd3 : |val (d64 W.wD3) + s * val (d64 W.wD4)| ≤ 405 / 10 ^ 6 :=
    (abs_add_le _ _).trans (by have := pm hsa ad4; linarith only [this, ad3])
  have ae3 : |val e3| ≤ 406 / 10 ^ 6 := by have := abs_le_of_sub Ed3; linarith only [this, Hd3]
  -- e2
  obtain ⟨gd2, ed2, -⟩ := h2nMadd gw gd3 fd2 hw1 ae3 ad2 (by norm_num)
  set e2 := w * e3 + d64 W.wD2
  set Qd3 := val (d64 W.wD3) + s * val (d64 W.wD4)
  have ed2' : |val e2 - (val w * val e3 + val (d64 W.wD2))| ≤
      1 / 9007199254740992 * |val w * val e3 + val (d64 W.wD2)| +
        (1 / 2 ^ 52 * (3165 / 10000 * (406 / 10 ^ 6)) + 1 / 2 ^ 198) := by
    have := pm hwR ae3; linarith only [ed2, this]
  have Ed2 : |val e2 - (val (d64 W.wD2) + s * Qd3)| ≤ 1 / 2 ^ 58 :=
    (h2nHorner hws hwR Hd3 Ed3 ad2 ed2').trans (by norm_num)
  have Hd2 : |val (d64 W.wD2) + s * Qd3| ≤ 2760 / 10 ^ 5 :=
    (abs_add_le _ _).trans (by have := pm hsa Hd3; linarith only [this, ad2])
  have ae2 : |val e2| ≤ 2761 / 10 ^ 5 := by have := abs_le_of_sub Ed2; linarith only [this, Hd2]
  -- e1
  obtain ⟨gd1, ed1, -⟩ := h2nMadd gw gd2 fd1 hw1 ae2 ad1 (by norm_num)
  set e1 := w * e2 + d64 W.wD1
  set Qd2 := val (d64 W.wD2) + s * Qd3
  have ed1' : |val e1 - (val w * val e2 + val (d64 W.wD1))| ≤
      1 / 9007199254740992 * |val w * val e2 + val (d64 W.wD1)| +
        (1 / 2 ^ 52 * (3165 / 10000 * (2761 / 10 ^ 5)) + 1 / 2 ^ 198) := by
    have := pm hwR ae2; linarith only [ed1, this]
  have Ed1 : |val e1 - (val (d64 W.wD1) + s * Qd2)| ≤ 3 / 2 ^ 55 :=
    (h2nHorner hws hwR Hd2 Ed2 ad1 ed1').trans (by norm_num)
  have Hd1 : |val (d64 W.wD1) + s * Qd2| ≤ 4794 / 10 ^ 4 :=
    (abs_add_le _ _).trans (by have := pm hsa Hd2; linarith only [this, ad1])
  have ae1 : |val e1| ≤ 4795 / 10 ^ 4 := by have := abs_le_of_sub Ed1; linarith only [this, Hd1]
  -- D
  obtain ⟨gD, eD, -⟩ := h2nMadd gw gd1 f1 hw1 ae1 a1 (by norm_num)
  set Dd := w * e1 + d64 wOne64
  set Qd1 := val (d64 W.wD1) + s * Qd2
  have eD' : |val Dd - (val w * val e1 + val (d64 wOne64))| ≤
      1 / 9007199254740992 * |val w * val e1 + val (d64 wOne64)| +
        (1 / 2 ^ 52 * (3165 / 10000 * (4795 / 10 ^ 4)) + 1 / 2 ^ 198) := by
    have := pm hwR ae1; linarith only [eD, this]
  have ED : |val Dd - (val (d64 wOne64) + s * Qd1)| ≤ 2 / 2 ^ 53 :=
    (h2nHorner hws hwR Hd1 Ed1 a1 eD').trans (by norm_num)
  rw [v1] at ED
  exact ⟨gD, ED⟩

set_option maxHeartbeats 1000000 in
/-- The last step on real numbers: `y = RN(RN(aw·R) + a)` with `aw ≈ a·s`, `R ≈ Rh`, against
`T = tanh a`, `a + a·s·Rh` within `a·s/2^54` of `T`. -/
private theorem h2nThTail {A s Rh R aw Y T : ℝ} (hA0 : 0 < A) (hs1 : s ≤ 81 / 256)
    (has0 : 0 ≤ A * s) (haw : |aw - A * s| ≤ 2001 / 1000 * (A * s) / 2 ^ 53)
    (aaw2 : |aw| ≤ A * s + 2001 / 1000 * (A * s) / 2 ^ 53) (hRR : |R - Rh| ≤ 154 / 100 / 2 ^ 53)
    (hRh : |Rh| ≤ 342 / 1000) (aR : |R| ≤ 344 / 1000) (hη : (1 : ℝ) / 2 ^ 200 ≤ A * s / 2 ^ 100)
    (hapT : |A + A * s * Rh - T| ≤ A * s / 2 ^ 54)
    (ey : |Y - (aw * R + A)| ≤ 1 / 9007199254740992 * |aw * R + A| +
      (1 / 2 ^ 52 * |aw * R| + 1 / 2 ^ 198)) :
    |Y - T| ≤ 3 * ulp T := by
  have t2 : |(aw - A * s) * R| ≤ 2001 / 1000 * (A * s) / 2 ^ 53 * (344 / 1000) := pm haw aR
  have t3 : |A * s * (R - Rh)| ≤ A * s * (154 / 100 / 2 ^ 53) := by
    rw [abs_mul, abs_of_nonneg has0]; exact mul_le_mul_of_nonneg_left hRR has0
  have t4 : |A * s * Rh| ≤ A * s * (342 / 1000) := by
    rw [abs_mul, abs_of_nonneg has0]; exact mul_le_mul_of_nonneg_left hRh has0
  have t7 : |aw * R| ≤ (A * s + 2001 / 1000 * (A * s) / 2 ^ 53) * (344 / 1000) := pm aaw2 aR
  have e1 : aw * R + A - T = (aw - A * s) * R + A * s * (R - Rh) + (A + A * s * Rh - T) := by ring
  have hsum : |aw * R + A - T| ≤ A * s * (28 / 10 / 2 ^ 53) := by
    rw [e1]
    have m1 := abs_add_le ((aw - A * s) * R + A * s * (R - Rh)) (A + A * s * Rh - T)
    have m2 := abs_add_le ((aw - A * s) * R) (A * s * (R - Rh))
    linarith only [m1, m2, t2, t3, hapT, has0]
  -- tanh against a·s
  have hAs : A * s ≤ A * (81 / 256) := mul_le_mul_of_nonneg_left hs1 hA0.le
  have hT0 : 89 / 100 * A ≤ T := by
    have h' := (abs_le.1 hapT).2
    have h'' := (abs_le.1 t4).1
    linarith only [has0, hAs, h', h'']
  have hAsT : A * s ≤ 36 / 100 * T := by linarith only [has0, hT0, hAs]
  have hyT : |aw * R + A| ≤ T + A * s * (28 / 10 / 2 ^ 53) := by
    have := abs_le_of_sub hsum
    rw [abs_of_pos (show (0 : ℝ) < T by linarith only [hT0, hA0])] at this; exact this
  have hu := ulp_ge T
  rw [abs_of_pos (by linarith only [hT0, hA0])] at hu
  have : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [this] at hu
  have e2 : Y - T = (Y - (aw * R + A)) + (aw * R + A - T) := by ring
  rw [e2]
  have := abs_add_le (Y - (aw * R + A)) (aw * R + A - T)
  have hη' : (1 : ℝ) / 2 ^ 198 ≤ T / 2 ^ 98 := by linarith only [hη, hAsT]
  have hyT' := mul_le_mul_of_nonneg_left hyT (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
  linarith only [this, ey, hyT', hsum, hAsT, hu, hη', hT0, hA0, has0, t7]

set_option maxHeartbeats 4000000 in
/-- **The path** on finite `2^-27 ≤ a < 9/16`: within 3 ulp of `tanh a`. -/
theorem h2nThPade_spec {W : H2Words} {p0 p1 p2 p3 d1 d2 d3 d4 : ℚ}
    (hT : H2ThInst W p0 p1 p2 p3 d1 d2 d3 d4) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 9 / 16) :
    Fin64 (h2nThPadeF W a) ∧
      |val (h2nThPadeF W a) - Real.tanh (val a)| ≤ 3 * ulp (Real.tanh (val a)) := by
  have hdec := hT.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨⟨dp0, dp1⟩, dp2⟩, dp3⟩, dd1⟩, dd2⟩, dd3⟩, dd4⟩ := hdec
  obtain ⟨bp0, bp1, bp2, bp3, bd1l, bd1, bd2l, bd2, bd3l, bd3, bd4l, bd4⟩ := hT.b
  obtain ⟨fp0, vp0, ap0⟩ := h2nThC dp0 bp0
  obtain ⟨fp1, vp1, ap1⟩ := h2nThC dp1 bp1
  obtain ⟨fp2, vp2, ap2⟩ := h2nThC dp2 bp2
  obtain ⟨fp3, vp3, ap3⟩ := h2nThC dp3 bp3
  obtain ⟨fd1, vd1, ad1⟩ := h2nThC (B := 4706 / 10 ^ 4) dd1
    (by rw [abs_of_nonneg bd1l]; exact bd1)
  obtain ⟨fd2, vd2, ad2⟩ := h2nThC (B := 2746 / 10 ^ 5) dd2
    (by rw [abs_of_nonneg bd2l]; exact bd2)
  obtain ⟨fd3, vd3, ad3⟩ := h2nThC (B := 404 / 10 ^ 6) dd3
    (by rw [abs_of_nonneg bd3l]; exact bd3)
  obtain ⟨fd4, vd4, ad4⟩ := h2nThC (B := 14 / 10 ^ 7) dd4
    (by rw [abs_of_nonneg bd4l]; exact bd4)
  push_cast at ap0 ap1 ap2 ap3 ad1 ad2 ad3 ad4
  set A := val a with hAd
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) h0
  have hAa : |A| ≤ 9 / 16 := by rw [abs_of_pos hA0]; exact h1.le
  have hAA : |A| ≤ A := (abs_of_pos hA0).le
  set s := A * A with hsd
  have hs0 : 0 ≤ s := mul_self_nonneg A
  have hs1 : s ≤ 81 / 256 := by
    have := mul_le_mul h1.le h1.le hA0.le (by norm_num); linarith only [this]
  have hsa : |s| ≤ 81 / 256 := by rw [abs_of_nonneg hs0]; exact hs1
  -- w
  obtain ⟨gw, ew, -⟩ := rn_mul fa fa hAa hAa (by norm_num)
  set w := a * a
  have ew' := weaken_η ew
  rw [← hsd, abs_of_nonneg hs0] at ew'
  have hws : |val w - s| ≤ 81 / 256 / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ew', this]
  have hwR : |val w| ≤ 3165 / 10000 := by
    have := abs_le_of_sub hws; rw [abs_of_nonneg hs0] at this; linarith only [this, hs1]
  have hw1 : |val w| ≤ 1 := hwR.trans (by norm_num)
  obtain ⟨gN, EN, HN⟩ := h2nThNum gw hws hwR hsa fp0 fp1 fp2 fp3 ap0 ap1 ap2 ap3
  obtain ⟨gD, ED⟩ := h2nThDen gw hws hwR hsa fd1 fd2 fd3 fd4 ad1 ad2 ad3 ad4
  set N := h2nThN W w
  set Dd := h2nThD W w
  set Qn1 := val (d64 W.wP1) + s * (val (d64 W.wP2) + s * val (d64 W.wP3))
  set Qd1 := val (d64 W.wD1) + s * (val (d64 W.wD2) + s * (val (d64 W.wD3) + s * val (d64 W.wD4)))
  have aN : |val N| ≤ 1 := by have := abs_le_of_sub EN; linarith only [this, HN]
  -- the exact polynomials
  have ePh : val (d64 W.wP0) + s * Qn1 = h2Ph p0 p1 p2 p3 (A ^ 2) := by
    simp only [Qn1, h2Ph, vp0, vp1, vp2, vp3, hsd]; ring
  have eDh : 1 + s * Qd1 = h2Dh d1 d2 d3 d4 (A ^ 2) := by
    simp only [Qd1, h2Dh, vd1, vd2, vd3, vd4, hsd]; ring
  have hDh1 : 1 ≤ 1 + s * Qd1 := by
    have : 0 ≤ Qd1 := by
      simp only [Qd1, vd1, vd2, vd3, vd4]
      have : (0 : ℝ) ≤ d1 := by exact_mod_cast bd1l
      have : (0 : ℝ) ≤ d2 := by exact_mod_cast bd2l
      have : (0 : ℝ) ≤ d3 := by exact_mod_cast bd3l
      have : (0 : ℝ) ≤ d4 := by exact_mod_cast bd4l
      positivity
    nlinarith only [this, hs0]
  have hDd12 : 1 / 2 ≤ val Dd := by have := (abs_le.1 ED).1; linarith only [this, hDh1]
  -- the quotient
  have hQ := h2nThDiv hDh1 ED EN HN
  obtain ⟨gR, eR, -⟩ := rn_div gN gD aN hDd12 (by norm_num)
  set R := N / Dd
  set Rh := (val (d64 W.wP0) + s * Qn1) / (1 + s * Qd1)
  have hRh : |Rh| ≤ 342 / 1000 := by
    have h0' : (0 : ℝ) < 1 + s * Qd1 := by linarith only [hDh1]
    rw [abs_div, abs_of_pos h0', div_le_iff₀ h0']
    nlinarith only [HN, hDh1]
  have hRR : |val R - Rh| ≤ 154 / 100 / 2 ^ 53 := by
    have k1 := weaken_η eR
    have k2 : |val N / val Dd| ≤ 343 / 1000 := by
      have := abs_le_of_sub hQ; linarith only [this, hRh]
    have e : val R - Rh = (val R - val N / val Dd) + (val N / val Dd - Rh) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [k1, k2, hQ]
  have aR : |val R| ≤ 344 / 1000 := by have := abs_le_of_sub hRR; linarith only [this, hRh]
  -- a·w
  obtain ⟨gaw, eaw, -⟩ := rn_mul fa gw hAa hw1 (by norm_num)
  set aw := a * w
  have hη : (1 : ℝ) / 2 ^ 200 ≤ A * s / 2 ^ 100 := by
    have hs27 : 1 / 2 ^ 54 ≤ s := by
      have := mul_le_mul h0 h0 (by norm_num) hA0.le; norm_num at this ⊢; linarith only [this]
    have m1 := mul_le_mul h0 hs27 (by norm_num) hA0.le
    have m2 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 27 * (1 / 2 ^ 54) / 2 ^ 100 := by norm_num
    linarith only [m1, m2]
  have haw : |val aw - A * s| ≤ 2001 / 1000 * (A * s) / 2 ^ 53 := by
    have k1 := weaken_η eaw
    have hwb : |val w| ≤ s + s / 2 ^ 53 + 1 / 2 ^ 200 := by
      have := abs_le_of_sub ew'; rw [abs_of_nonneg hs0] at this; linarith only [this]
    have k2 : |A * val w| ≤ A * (s + s / 2 ^ 53 + 1 / 2 ^ 200) := by
      rw [abs_mul, abs_of_pos hA0]; exact mul_le_mul_of_nonneg_left hwb hA0.le
    have k2' := mul_le_mul_of_nonneg_left k2 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    have k3 : |A * (val w - s)| ≤ A * (s / 2 ^ 53 + 1 / 2 ^ 200) := by
      rw [abs_mul, abs_of_pos hA0]
      exact mul_le_mul_of_nonneg_left (by linarith only [ew']) hA0.le
    have e : val aw - A * s = (val aw - A * val w) + A * (val w - s) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [k1, k2', k3, hη, hA0, h1]
  have has0 : 0 ≤ A * s := by positivity
  have aaw2 : |val aw| ≤ A * s + 2001 / 1000 * (A * s) / 2 ^ 53 := by
    have := abs_le_of_sub haw; rw [abs_of_nonneg has0] at this; exact this
  have aaw : |val aw| ≤ 1 := by
    have m2 : A * s ≤ 9 / 16 * (81 / 256) := mul_le_mul h1.le hs1 hs0 (by norm_num)
    linarith only [aaw2, m2]
  obtain ⟨gy, ey, -⟩ := h2nMadd gaw gR fa aaw aR hAa (by norm_num)
  have hy : h2nThPadeF W a = aw * R + a := rfl
  rw [hy]
  refine ⟨gy, ?_⟩
  -- the approximant
  have hap := hT.approx A hA0.le h1.le
  rw [← ePh, ← eDh, show A ^ 2 = s by rw [hsd]; ring] at hap
  have hapT : |A + A * s * Rh - Real.tanh A| ≤ A * s / 2 ^ 54 := by
    rw [abs_sub_comm]; simpa [Rh, mul_div_assoc] using hap
  exact h2nThTail hA0 hs1 has0 haw aaw2 hRR hRh aR hη hapT ey

end Mathri.Sinh
