/-
**The pieces of `ddExp2`'s error** (`Mathri.Exp2.ddExp2_err`), third part: the whole series and
TwoSum on the reduced argument.
-/
module

public import Mathri.Exp2.F64.Dd.Fn
public import Mathri.Exp2.F64.Table
import Mathri.Exp2.F64.Dd.Coef
import Mathri.Exp2.F64.Dd.Parts
import Mathri.Exp2.F64.Err
import Mathri.F64.TwoSum
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.Bits
import Mathri.Real.Exp2

public section

namespace Mathri.Exp2.DdExp


open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (DdWords ddQOK)

set_option exponentiation.threshold 2000

attribute [local irreducible] ExecFloat.Binary.add ExecFloat.Binary.sub ExecFloat.Binary.mul
  ExecFloat.Binary.fma ExecFloat.Binary.ofNatBits ddStep tabF

theorem twoSum_fin {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fs : Fin64 (a + b))
    (f1 : Fin64 (a + b - a)) (f2 : Fin64 (a + b - (a + b - a)))
    (f3 : Fin64 (a - (a + b - (a + b - a)))) (f4 : Fin64 (b - (a + b - a)))
    (f5 : Fin64 (a - (a + b - (a + b - a)) + (b - (a + b - a)))) :
    val (a - (a + b - (a + b - a)) + (b - (a + b - a))) = val a + val b - val (a + b) := by
  have h := Mathri.F64.twoSum_real (onGrid_val fa) (onGrid_val fb)
  simp only at h
  rw [← add_val fs, ← sub_val f1, ← sub_val f2, ← sub_val f3, ← sub_val f4, ← add_val f5] at h
  exact h

/-- **`(oh, ol2)` against `2^(rh + rl)`**, and `ddExp2` through them. -/
theorem series_err {Q : DdWords} (hQ : ddQOK Q = true) {rh rl : Binary64} (frh : Fin64 rh)
    (frl : Fin64 rl) (arh' : |val rh| ≤ 1 / 8192 + 1 / 2 ^ 41) (arl : |val rl| ≤ 1 / 2 ^ 64) :
    ∃ oh ol2 : Binary64, Fin64 oh ∧ Fin64 ol2 ∧ |val oh - 1| ≤ 1 / 11000 ∧
      |val ol2| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 58 ∧
      |val oh + val ol2 - (2 : ℝ) ^ val rh * (2 : ℝ) ^ val rl| ≤ (955 / 1000) / 2 ^ 93 ∧
      ∀ (E : E64Words) (Xh Xl : Binary64),
        rh = Xh - (Xh + d64 wSH64 - d64 wSH64) + Xl →
        rl = Xh - (Xh + d64 wSH64 - d64 wSH64) -
            (rh - (rh - (Xh - (Xh + d64 wSH64 - d64 wSH64)))) +
          (Xl - (rh - (Xh - (Xh + d64 wSH64 - d64 wSH64)))) →
        ddExp2 E Q Xh Xl =
          (let sb := word64 (Xh + d64 wSH64)
           let th := tabF E.T0h (sb >>> 6) * tabF E.T1h sb
           let tl := e64TlF (tabF E.T0h (sb >>> 6)) (tabF E.T0l (sb >>> 6)) (tabF E.T1h sb)
             (tabF E.T1l sb)
           (th * oh, ExecFloat.Binary.fma th oh (-(th * oh)) + (th * ol2 + tl * oh), sb)) := by
  obtain ⟨h1, l1, h2, l2, a3, a4, a5, a6, C⟩ := ecoef hQ
  have L0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have L1 : Real.log 2 ≤ 6931472 / 10000000 := by
    have := Real.log_two_lt_d9; linarith only [this]
  have L2 : 6931471 / 10000000 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith only [this]
  -- the values of the coefficients
  have pw : ∀ n : ℕ, (6931471 / 10000000 : ℝ) ^ n ≤ Real.log 2 ^ n ∧
      Real.log 2 ^ n ≤ (6931472 / 10000000) ^ n := fun n =>
    ⟨pow_le_pow_left₀ (by norm_num) L2 n, pow_le_pow_left₀ L0.le L1 n⟩
  have ba : ∀ (a ε lo hi k : ℝ) (n : ℕ), 0 < k → |a - Real.log 2 ^ n / k| ≤ ε →
      lo ≤ (6931471 / 10000000) ^ n / k - ε → (6931472 / 10000000) ^ n / k + ε ≤ hi →
      lo ≤ a ∧ a ≤ hi := by
    intro a ε lo hi k n hk h hl hh
    obtain ⟨u1, u2⟩ := abs_le.1 h
    have m1 := div_le_div_of_nonneg_right (pw n).1 hk.le
    have m2 := div_le_div_of_nonneg_right (pw n).2 hk.le
    constructor <;> linarith only [u1, u2, m1, m2, hl, hh]
  have C3 := C.e3
  rw [pow_zero, one_mul] at C3
  have r3 := ba a3 _ (555 / 10000) (5551 / 100000) 6 3 (by norm_num) C3 (by norm_num)
    (by norm_num)
  have r4 := ba a4 _ (-(963 / 100000)) (963 / 100000) 24 4 (by norm_num) C.e4 (by norm_num)
    (by norm_num)
  have r5 := ba a5 _ (-(134 / 100000)) (134 / 100000) 120 5 (by norm_num) C.e5 (by norm_num)
    (by norm_num)
  have r6 := ba a6 _ (-(16 / 100000)) (16 / 100000) 720 6 (by norm_num) C.e6 (by norm_num)
    (by norm_num)
  have b4 : |val (d64 Q.e4)| ≤ 963 / 100000 := by rw [C.v4]; exact abs_le.2 r4
  have b5 : |val (d64 Q.e5)| ≤ 134 / 100000 := by rw [C.v5]; exact abs_le.2 r5
  have b6 : |val (d64 Q.e6)| ≤ 16 / 100000 := by rw [C.v6]; exact abs_le.2 r6
  have bh2 : 24 / 100 ≤ h2 ∧ h2 ≤ 2403 / 10000 := by
    have := ba (h2 + l2) (1 / 2 ^ 106) (24022 / 100000) (24023 / 100000) 2 2 (by norm_num)
      C.s2 (by norm_num) (by norm_num)
    have b := C.b2
    have h0 : 0 < h2 := by
      by_contra hc
      rw [not_lt] at hc
      rw [abs_of_nonpos hc] at b
      have := (abs_le.1 b).2
      linarith only [this, hc, ‹24022 / 100000 ≤ h2 + l2 ∧ h2 + l2 ≤ 24023 / 100000›.1]
    rw [abs_of_pos h0] at b
    obtain ⟨b1, b2⟩ := abs_le.1 b
    obtain ⟨t1, t2⟩ := ‹24022 / 100000 ≤ h2 + l2 ∧ h2 + l2 ≤ 24023 / 100000›
    constructor <;> linarith only [t1, t2, b1, b2, h0]
  have bh1 : 693 / 1000 ≤ h1 ∧ h1 ≤ 694 / 1000 := by
    have s := C.s1
    have b := C.b1
    obtain ⟨u1, u2⟩ := abs_le.1 s
    have h0 : 0 < h1 := by
      by_contra hc
      rw [not_lt] at hc
      rw [abs_of_nonpos hc] at b
      have := (abs_le.1 b).2
      linarith only [this, hc, u1, L2]
    rw [abs_of_pos h0] at b
    obtain ⟨b1, b2⟩ := abs_le.1 b
    constructor <;> linarith only [u1, u2, b1, b2, h0, L1, L2]
  have al2 : |l2| ≤ 1 / 2 ^ 52 := by
    refine C.b2.trans ?_
    rw [abs_of_pos (by linarith only [bh2.1])]; linarith only [bh2.2]
  have al1 : |l1| ≤ 1 / 2 ^ 52 := by
    refine C.b1.trans ?_
    rw [abs_of_pos (by linarith only [bh1.1])]; linarith only [bh1.2]
  have ar : |val rh| ≤ 1 / 8000 := arh'.trans (by norm_num)
  -- the tail
  have htail := tail_err frh C.f3 C.f4 C.f5 C.f6 ar (by rw [C.v3]; exact r3) b4 b5 b6
  simp only at htail
  rw [C.v3, C.v4, C.v5, C.v6] at htail
  obtain ⟨ft, at4, et⟩ := htail
  obtain ⟨t, htd⟩ : ∃ z, z =
      ExecFloat.Binary.fma (ExecFloat.Binary.fma (ExecFloat.Binary.fma (d64 Q.e6) rh
    (d64 Q.e5)) rh (d64 Q.e4)) rh (d64 Q.e3) := ⟨_, rfl⟩
  rw [← htd] at ft
  rw [← htd] at at4
  rw [← htd] at et
  -- the two double-double steps
  obtain ⟨f0, v0⟩ : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have ar12 : |val rh| ≤ 1 / 2 ^ 12 := arh'.trans (by norm_num)
  have d2 := dd_step C.f2h C.f2l frh ft f0 (by rw [C.v2h]; linarith only [bh2.1])
    (by rw [C.v2h]; linarith only [bh2.2]) (by rw [C.v2l]; exact al2) ar12 at4
    (by rw [v0, abs_zero]; positivity)
  rw [C.v2h, C.v2l, v0, add_zero] at d2
  obtain ⟨p2, hp2⟩ : ∃ z, z = ddStep (d64 Q.e2h) (d64 Q.e2l) rh t (d64 0) := ⟨_, rfl⟩
  rw [← hp2] at d2
  obtain ⟨fa2, fb2, e2, n2, m2⟩ := d2
  have ap2 : |val p2.1| ≤ 1 / 4 := by
    have e : val p2.1 = (val p2.1 - h2) + h2 := by ring
    rw [e]
    refine (abs_le_add n2 (le_of_eq (abs_of_pos (by linarith only [bh2.1])))).trans ?_
    linarith only [bh2.2]
  have d1 := dd_step C.f1h C.f1l frh fa2 fb2 (by rw [C.v1h]; linarith only [bh1.1])
    (by rw [C.v1h]; linarith only [bh1.2]) (by rw [C.v1l]; exact al1) ar12 ap2 m2
  rw [C.v1h, C.v1l] at d1
  obtain ⟨p1, hp1⟩ : ∃ z, z = ddStep (d64 Q.e1h) (d64 Q.e1l) rh p2.1 p2.2 := ⟨_, rfl⟩
  rw [← hp1] at d1
  obtain ⟨fa1, fb1, e1, n1, m1⟩ := d1
  have ap1 : |val p1.1| ≤ 70 / 100 := by
    have e : val p1.1 = (val p1.1 - h1) + h1 := by ring
    rw [e]
    refine (abs_le_add n1 (le_of_eq (abs_of_pos (by linarith only [bh1.1])))).trans ?_
    linarith only [bh1.2]
  have rs : |val rh * val p1.1| ≤ 1 / 11100 := (abs_le_mul arh' ap1).trans (by norm_num)
  -- the head
  have hh := head_err frh fa1 fb1 ar m1 rs
  simp only at hh
  obtain ⟨ph, hph⟩ : ∃ z, z = rh * p1.1 := ⟨_, rfl⟩
  rw [← hph] at hh
  obtain ⟨pl, hpl⟩ : ∃ z, z = ExecFloat.Binary.fma rh p1.1 (-ph) := ⟨_, rfl⟩
  rw [← hpl] at hh
  obtain ⟨pl2, hpl2⟩ : ∃ z, z = ExecFloat.Binary.fma rh p1.2 pl := ⟨_, rfl⟩
  rw [← hpl2] at hh
  obtain ⟨oh, hoh⟩ : ∃ z, z = d64 wOne64 + ph := ⟨_, rfl⟩
  rw [← hoh] at hh
  obtain ⟨oe, hoe⟩ : ∃ z, z = (d64 wOne64 - oh) + ph := ⟨_, rfl⟩
  rw [← hoe] at hh
  obtain ⟨ol, hol⟩ : ∃ z, z = oe + pl2 := ⟨_, rfl⟩
  rw [← hol] at hh
  obtain ⟨foh, fol, boh, bol, ehead⟩ := hh
  -- the series
  have r40 : |val rh| ≤ 1 / 8192 + 1 / 2 ^ 40 := arh'.trans (by norm_num)
  have C1 := C.s1
  have ser := series_real r40 C1 C.s2 C3 C.e4 C.e5 C.e6
  have eol : |val oh + val ol - (2 : ℝ) ^ val rh| ≤ (955 / 1000 - 1 / 2 ^ 10) / 2 ^ 93 := by
    set r := val rh with hrd
    set P := 1 + r * (h1 + l1 + r * (h2 + l2 + r * (a3 + r * (a4 + r * (a5 + r * a6)))))
      with hP
    have eQ : |val oh + val ol - P| ≤ 1 / 2 ^ 103 + 1 / 2 ^ 110 +
        (1 / 8192 + 1 / 2 ^ 40) ^ 3 * (1 / 2 ^ 58 + 1 / 2 ^ 65) := by
      have e : val oh + val ol - P =
          (val oh + val ol - (1 + r * (val p1.1 + val p1.2))) +
          r * (val p1.1 + val p1.2 - (h1 + l1 + r * (val p2.1 + val p2.2))) +
          r ^ 2 * (val p2.1 + val p2.2 - (h2 + l2 + r * val t)) +
          r ^ 3 * (val t - (a3 + r * (a4 + r * (a5 + r * a6)))) := by rw [hP]; ring
      rw [e]
      refine (abs_add4 _ _ _ _).trans ?_
      have x1 := abs_le_mul r40 e1
      have x2 := abs_le_mul (abs_pow r 2 ▸ pow_le_pow_left₀ (abs_nonneg _) r40 2) e2
      have x3 := abs_le_mul (abs_pow r 3 ▸ pow_le_pow_left₀ (abs_nonneg _) r40 3) et
      have n : (1 / 2 ^ 104 + 1 / 2 ^ 105 + 1 / 2 ^ 110 : ℝ) +
          (1 / 8192 + 1 / 2 ^ 40) * (1 / 2 ^ 101) +
          (1 / 8192 + 1 / 2 ^ 40) ^ 2 * (1 / 2 ^ 101) ≤ 1 / 2 ^ 103 + 1 / 2 ^ 110 := by norm_num
      linarith only [ehead, x1, x2, x3, n]
    have e : val oh + val ol - (2 : ℝ) ^ r = (val oh + val ol - P) + (P - (2 : ℝ) ^ r) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have n : (1 / 2 ^ 103 + 1 / 2 ^ 110 + (1 / 8192 + 1 / 2 ^ 40) ^ 3 * (1 / 2 ^ 58 + 1 / 2 ^ 65) +
        (8893 / 10000) / 2 ^ 93 : ℝ) ≤ (955 / 1000 - 1 / 2 ^ 10) / 2 ^ 93 := by norm_num
    linarith only [eQ, ser, n]
  -- times `2^rl`
  have hc : |val (d64 Q.e1h) - Real.log 2| ≤ 1 / 2 ^ 52 := by
    rw [C.v1h]
    have e : h1 - Real.log 2 = (h1 + l1 - Real.log 2) - l1 := by ring
    have al : |l1| ≤ 70 / 100 / 2 ^ 52 := by
      refine C.b1.trans ?_
      rw [abs_of_pos (by linarith only [bh1.1])]; linarith only [bh1.2]
    have n : (1 / 2 ^ 105 + 70 / 100 / 2 ^ 52 : ℝ) ≤ 1 / 2 ^ 52 := by norm_num
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith only [C.s1, al, n]
  have hl80 : |val oh + val ol - (2 : ℝ) ^ val rh| ≤ 1 / 2 ^ 80 := eol.trans (by norm_num)
  have hs := scale_err frl C.f1h foh fol arl hc boh bol hl80
  simp only at hs
  obtain ⟨ol2, hol2⟩ : ∃ z, z = ExecFloat.Binary.fma oh (ExecFloat.Binary.fma (rl * d64 Q.e1h *
    d64 0x3fe0000000000000) (rl * d64 Q.e1h) (rl * d64 Q.e1h)) ol := ⟨_, rfl⟩
  rw [← hol2] at hs
  obtain ⟨fol2, aol2, eN⟩ := hs
  set A := (2 : ℝ) ^ val rh * (2 : ℝ) ^ val rl with hAd
  have eN' : |val oh + val ol2 - A| ≤ (955 / 1000) / 2 ^ 93 := by
    have n : (955 / 1000 - 1 / 2 ^ 10) / 2 ^ 93 + 1 / 2 ^ 103 ≤ ((955 / 1000) / 2 ^ 93 : ℝ) := by
      norm_num
    linarith only [eN, eol, n]
  refine ⟨oh, ol2, foh, fol2, boh, aol2, eN', fun E Xh Xl erh erl => ?_⟩
  unfold ddExp2
  simp only [← erh, ← erl, ← htd, ← hp2, ← hp1, ← hph, ← hpl, ← hpl2, ← hoh, ← hoe, ← hol,
    ← hol2]

end Mathri.Exp2.DdExp
