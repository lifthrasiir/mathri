/-
`h + l` of `Mathri.Sinh.hyK` in any rounding mode: within `10.6·2^-62·cosh a` of `sinh a` and `cosh a` on
`0 ≤ a ≤ 620` (`hySinhV`, `hyCoshV`).
-/
module

public import Mathri.Sinh.F64.AnyMode.HypQ
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.Real.Exp
import Mathri.Sinh.F64.CR.HypQuick

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem rerr (m : Mode) (v : ℝ) :
    |Model.roundAt fmt v m - v| ≤ 1 / 4503599627370496 * |v| + 1 / 2 ^ 199 := weakM (roundAtM_err m v)

/-- `H` is `a + b` rounded in `m`: a sum with `b`, or a difference with `-b`. -/
def IsSum (m : Mode) (a b H : Binary64) : Prop :=
  Fin64 a → |val a + val b| ≤ 2 ^ (1023 : ℤ) → Fin64 H ∧ val H = Model.roundAt fmt (val a + val b) m

/-- `h = RM(P + M)` for `|M| ≤ |P|` (or an exact sum), and `d = RM(RM(P - h) + M)`, `P + M - h` up to its rounding. -/
theorem sumTail (m : Mode) {P M H d : Binary64} (fP : Fin64 P) (fM : Fin64 M) (hP : |val P| ≤ 2 ^ 900)
    (hM : |val M| ≤ 2 ^ 900) (h : OnGrid (val P + val M) ∨ |val M| ≤ |val P| ∧ 1 / 2 ^ 20 ≤ |val P|) (hH : IsSum m P M H)
    (hd : IsSum m (ExecFloat.Binary.sub P H m) M d) :
    Fin64 H ∧ Fin64 d ∧ |val H - (val P + val M)| ≤ 1 / 4503599627370496 * |val P + val M| + 1 / 2 ^ 199 ∧
      |val d - (val P + val M - val H)| ≤
        1 / 4503599627370496 * (1 / 4503599627370496 * |val P + val M| + 1 / 2 ^ 199) + 1 / 2 ^ 199 := by
  have b9 : 1024 * (2 : ℝ) ^ 900 ≤ 2 ^ (1023 : ℤ) := by
    have e : 1024 * (2 : ℝ) ^ 900 = 2 ^ 910 := by rw [show 910 = 10 + 900 by norm_num, pow_add]; norm_num
    rw [e, ← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p0 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have η1 : (1 : ℝ) / 2 ^ 199 ≤ 1 := by norm_num
  have hs := abs_add_le (val P) (val M)
  generalize (2 : ℝ) ^ 900 = B at hP hM b9 p0
  obtain ⟨fH, vH⟩ := hH fP (by linarith only [hs, hP, hM, b9, p0])
  have err := rerr m (val P + val M)
  rw [← vH] at err
  have bH := abs_le_of_sub err
  have g1 : OnGrid (val P - val H) := by
    rcases h with h | ⟨h, h1⟩
    · rw [vH, roundAtM_of_onGrid m h, show val P - (val P + val M) = -val M by ring]
      exact onGrid_neg (onGrid_val fM)
    · rw [vH]
      exact f2s_first_onGrid m (onGrid_val fP) (onGrid_val fM) h (by
        rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by rw [zpow_neg, one_div]; norm_cast]
        refine le_trans ?_ h1
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have hPH := abs_sub (val P) (val H)
  obtain ⟨fD, vD⟩ := subM_exact m fP fH (by linarith only [hPH, bH, hs, hP, hM, b9, p0, η1]) g1
  have e : val (ExecFloat.Binary.sub P H m) + val M = val P + val M - val H := by rw [vD]; ring
  obtain ⟨fd, vd⟩ := hd fD (by
    rw [e, show val P + val M - val H = -(val H - (val P + val M)) by ring, abs_neg]
    linarith only [err, hs, hP, hM, b9, p0, η1])
  refine ⟨fH, fd, err, ?_⟩
  have err2 := rerr m (val (ExecFloat.Binary.sub P H m) + val M)
  rw [← vd, e] at err2
  refine err2.trans ?_
  rw [show val P + val M - val H = -(val H - (val P + val M)) by ring, abs_neg]
  linarith only [err]

theorem isSum_add {m : Mode} {a b : Binary64} (hb : Fin64 b) : IsSum m a b (ExecFloat.Binary.add a b m) :=
  fun ha h => addM_spec m ha hb h

theorem isSum_sub {m : Mode} {a b : Binary64} (hb : Fin64 b) : IsSum m a (-b) (ExecFloat.Binary.sub a b m) :=
  fun ha h => by
    rw [val_neg hb, ← sub_eq_add_neg] at h ⊢
    exact subM_spec m ha hb h

/-- `P + M` against `cosh a`. -/
private theorem sum_real {P qp M qm a : ℝ} (hP0 : 0 < P) (hM0 : 0 < M)
    (hp : |qp| ≤ 1357 / 10 ^ 6) (hq : |qm| ≤ 1357 / 10 ^ 6)
    (hP : |P * qp + P - Real.exp (a - Real.log 2)| ≤ 765 / 100 / 2 ^ 62 * P)
    (hM : |M * qm + M - Real.exp (-a - Real.log 2)| ≤ 765 / 100 / 2 ^ 62 * M) :
    |P + M - Real.cosh a| ≤ 136 / 10 ^ 5 * Real.cosh a ∧ (1 ≤ a → M ≤ P ∧ 1 ≤ P) := by
  have hc : Real.cosh a = Real.exp (a - Real.log 2) + Real.exp (-a - Real.log 2) := by
    rw [exp_half, exp_half, Real.cosh_eq]; ring
  obtain ⟨p1, p2⟩ := abs_le.1 (pm (abs_of_pos hP0).le hp)
  obtain ⟨m1, m2⟩ := abs_le.1 (pm (abs_of_pos hM0).le hq)
  obtain ⟨a1, a2⟩ := abs_le.1 hP
  obtain ⟨b1, b2⟩ := abs_le.1 hM
  constructor
  · rw [hc, abs_le]
    generalize Real.exp (a - Real.log 2) = X at *
    generalize Real.exp (-a - Real.log 2) = Y at *
    norm_num at a1 a2 b1 b2 p1 p2 m1 m2 ⊢
    constructor <;> linarith only [a1, a2, b1, b2, p1, p2, m1, m2, hP0, hM0]
  · intro ha
    have e1 : 27 / 10 ≤ Real.exp a := by
      have := Real.exp_one_gt_d9; have := Real.exp_le_exp.2 ha; linarith
    have e2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [ha])
    rw [exp_half] at a1 a2 b1 b2
    norm_num at a1 a2 b1 b2 p1 p2 m1 m2 e1
    constructor <;> linarith only [a1, a2, b1, b2, p1, p2, m1, m2, e1, e2, hP0, hM0]

/-- The products: `l = RM(P·qp + RM(c·qm + d))`, `c = ±M`. -/
private theorem l_real {P qp M qm c d t g l C : ℝ} (hP0 : 0 < P) (hcM : |c| = M)
    (hp : |qp| ≤ 1357 / 10 ^ 6) (hq : |qm| ≤ 1357 / 10 ^ 6) (hC : 1 ≤ C) (hS : P + M ≤ 1002 / 1000 * C)
    (ht : |t| ≤ 1 / 4503599627370496 * (P + M) + 1 / 2 ^ 199)
    (hd : |d - t| ≤ 1 / 4503599627370496 * (1 / 4503599627370496 * (P + M) + 1 / 2 ^ 199) + 1 / 2 ^ 199)
    (eg : |g - (c * qm + d)| ≤ 1 / 4503599627370496 * |c * qm + d| + 1 / 2 ^ 199)
    (el : |l - (P * qp + g)| ≤ 1 / 4503599627370496 * |P * qp + g| + 1 / 2 ^ 199) :
    |l - (P * qp + (c * qm + t))| ≤ 281 / 100 / 2 ^ 62 * C ∧ |l| ≤ 137 / 10 ^ 5 * C := by
  have mp : |P * qp| ≤ P * (1357 / 10 ^ 6) := pm (abs_of_pos hP0).le hp
  have mm : |c * qm| ≤ M * (1357 / 10 ^ 6) := pm hcM.le hq
  have da := abs_le_of_sub hd
  have s1 := abs_add_le (c * qm) d
  have ga := abs_le_of_sub eg
  have s2 := abs_add_le (P * qp) g
  have la := abs_le_of_sub el
  norm_num [-abs_mul] at mp mm da ga la ht hd eg el ⊢
  constructor
  · have e : l - (P * qp + (c * qm + t)) = (l - (P * qp + g)) + (g - (c * qm + d)) + (d - t) := by ring
    rw [e]
    have a1 := abs_add_le ((l - (P * qp + g)) + (g - (c * qm + d))) (d - t)
    have a2 := abs_add_le (l - (P * qp + g)) (g - (c * qm + d))
    linarith only [a1, a2, mp, mm, da, s1, ga, s2, ht, hd, eg, el, hC, hS, hP0]
  · linarith only [mp, mm, da, s1, ga, s2, la, ht, hC, hS, hP0]

/-- What the two sums share: `P`, `σM` and `l`. -/
private theorem core (m : Mode) {P qp M qm N H d : Binary64} {a σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (HP : HyHalf P qp (a - Real.log 2)) (HM : HyHalf M qm (-a - Real.log 2))
    (fN : Fin64 N) (vN : val N = σ * val M)
    (hg : a ≤ 1 → OnGrid (val P + val N)) (hH : IsSum m P N H)
    (hd : IsSum m (ExecFloat.Binary.sub P H m) N d) :
    let l := ExecFloat.Binary.fma P qp (ExecFloat.Binary.fma N qm d m) m
    Fin64 H ∧ Fin64 l ∧ |val H| ≤ 1002 / 1000 * Real.cosh a ∧ |val l| ≤ 137 / 10 ^ 5 * Real.cosh a ∧
      |val H + val l - (Real.exp a / 2 + σ * (Real.exp (-a) / 2))| ≤ 106 / 10 / 2 ^ 62 * Real.cosh a := by
  intro l
  obtain ⟨fp, fqp, p0, p1, hqp, hP⟩ := HP
  obtain ⟨fm, fqm, m0, m1, hqm, hM⟩ := HM
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have aN : |val N| = val M := by rw [vN, abs_mul, hσa, one_mul, abs_of_pos m0]
  obtain ⟨hS, hbig⟩ := sum_real p0 m0 hqp hqm hP hM
  have hC := Real.one_le_cosh a
  obtain ⟨S1, S2⟩ := abs_le.1 hS
  have hSC : val P + val M ≤ 1002 / 1000 * Real.cosh a := by linarith only [S2, hC]
  obtain ⟨fH, fd, eH, ed⟩ := sumTail m fp fN (by rw [abs_of_pos p0]; exact p1) (by rw [aN]; exact m1) (by
    rcases le_total a 1 with h | h
    · exact .inl (hg h)
    · rw [aN, abs_of_pos p0]; exact .inr ⟨(hbig h).1, le_trans (by norm_num) (hbig h).2⟩) hH hd
  have sS : |val P + val N| ≤ val P + val M := by
    refine (abs_add_le _ _).trans ?_; rw [aN, abs_of_pos p0]
  have et : |val P + val N - val H| ≤ 1 / 4503599627370496 * (val P + val M) + 1 / 2 ^ 199 := by
    rw [abs_sub_comm]
    refine eH.trans ?_
    linarith only [mul_le_mul_of_nonneg_left sS (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)]
  have ed' : |val d - (val P + val N - val H)| ≤
      1 / 4503599627370496 * (1 / 4503599627370496 * (val P + val M) + 1 / 2 ^ 199) + 1 / 2 ^ 199 := by
    refine ed.trans ?_
    linarith only [mul_le_mul_of_nonneg_left sS (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)]
  have b9 : 1024 * (2 : ℝ) ^ 900 ≤ 2 ^ (1023 : ℤ) := by
    have e : 1024 * (2 : ℝ) ^ 900 = 2 ^ 910 := by rw [show 910 = 10 + 900 by norm_num, pow_add]; norm_num
    rw [e, ← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p00 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 900 = B at p1 m1 b9 p00
  have mp := pm (abs_of_pos p0).le hqp
  have mm := pm aN.le hqm
  have da := abs_le_of_sub ed'
  have bg : |val N * val qm + val d| ≤ 2 * B := by
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_mul] at mm da et ⊢; linarith only [mm, da, et, p1, m1, p00, p0, m0]
  obtain ⟨fg, vg⟩ := fmaM_val m fN fqm fd (by linarith only [bg, b9, p00])
  have eg := rerr m (val N * val qm + val d)
  rw [← vg] at eg
  set g := ExecFloat.Binary.fma N qm d m
  have ga : |val g| ≤ 3 * B := by
    have := abs_le_of_sub eg; norm_num at this ⊢; linarith only [this, bg, p00]
  obtain ⟨fl, vl⟩ := fmaM_val m fp fqp fg (by
    refine (abs_add_le _ _).trans ?_; norm_num [-abs_mul] at mp ⊢; linarith only [mp, ga, b9, p00, p1, p0])
  have el := rerr m (val P * val qp + val g)
  rw [← vl] at el
  obtain ⟨L1, L2⟩ := l_real p0 aN hqp hqm hC hSC et ed' eg el
  refine ⟨fH, fl, ?_, L2, ?_⟩
  · have := abs_le_of_sub eH
    norm_num at this ⊢; linarith only [this, sS, S2, hC]
  · have e : val H + val l - (Real.exp a / 2 + σ * (Real.exp (-a) / 2)) =
        (val l - (val P * val qp + (val N * val qm + (val P + val N - val H)))) +
          ((val P * val qp + val P - Real.exp (a - Real.log 2)) +
            σ * (val M * val qm + val M - Real.exp (-a - Real.log 2))) := by
      rw [exp_half, exp_half, vN]; ring
    rw [e]
    have a1 := abs_add_le (val l - (val P * val qp + (val N * val qm + (val P + val N - val H))))
      ((val P * val qp + val P - Real.exp (a - Real.log 2)) +
        σ * (val M * val qm + val M - Real.exp (-a - Real.log 2)))
    have a2 := abs_add_le (val P * val qp + val P - Real.exp (a - Real.log 2))
      (σ * (val M * val qm + val M - Real.exp (-a - Real.log 2)))
    rw [abs_mul, hσa, one_mul] at a2
    norm_num at a1 a2 L1 hP hM ⊢
    linarith only [a1, a2, L1, hP, hM, hSC, hC]

/-- **The kernel of `sinh`** in any mode. -/
theorem hySinhV {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    (m : Mode) {a : Binary64} (ha : Fin64 a) (h0 : 0 ≤ val a) (hxa : val a ≤ 620) :
    Fin64 (hySh m (hyK m T a)).1 ∧ Fin64 (hySh m (hyK m T a)).2 ∧
      |val (hySh m (hyK m T a)).1| ≤ 1002 / 1000 * Real.cosh (val a) ∧
      |val (hySh m (hyK m T a)).2| ≤ 137 / 10 ^ 5 * Real.cosh (val a) ∧
      |val (hySh m (hyK m T a)).1 + val (hySh m (hyK m T a)).2 - Real.sinh (val a)| ≤
        106 / 10 / 2 ^ 62 * Real.cosh (val a) := by
  obtain ⟨HP, HM, hg⟩ := hyK_spec hT hs m ha h0 hxa
  have fm := HM.1
  have vn := val_neg fm
  have := core m (σ := -1) (.inr rfl) HP HM (neg_fin fm) (by rw [vn]; ring) (fun h => by
    obtain ⟨⟨p1, pg⟩, ⟨m1, i, hi⟩⟩ := hg h
    rw [vn]
    refine grid47 pg ⟨-i, by rw [hi]; push_cast; ring⟩ ?_
    have p0 := HP.2.2.1
    have m0 := HM.2.2.1
    rw [abs_le]; constructor <;> linarith only [p0, m0, p1, m1])
    (H := ExecFloat.Binary.sub (hyK m T a).1.1 (hyK m T a).2.1 m)
    (d := ExecFloat.Binary.sub (ExecFloat.Binary.sub (hyK m T a).1.1
      (ExecFloat.Binary.sub (hyK m T a).1.1 (hyK m T a).2.1 m) m) (hyK m T a).2.1 m) (isSum_sub fm) (isSum_sub fm)
  rw [show Real.exp (val a) / 2 + -1 * (Real.exp (-val a) / 2) = Real.sinh (val a) by rw [Real.sinh_eq]; ring] at this
  exact this

/-- **The kernel of `cosh`** in any mode. -/
theorem hyCoshV {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    (m : Mode) {a : Binary64} (ha : Fin64 a) (h0 : 0 ≤ val a) (hxa : val a ≤ 620) :
    Fin64 (hyCh m (hyK m T a)).1 ∧ Fin64 (hyCh m (hyK m T a)).2 ∧
      |val (hyCh m (hyK m T a)).1| ≤ 1002 / 1000 * Real.cosh (val a) ∧
      |val (hyCh m (hyK m T a)).2| ≤ 137 / 10 ^ 5 * Real.cosh (val a) ∧
      |val (hyCh m (hyK m T a)).1 + val (hyCh m (hyK m T a)).2 - Real.cosh (val a)| ≤
        106 / 10 / 2 ^ 62 * Real.cosh (val a) := by
  obtain ⟨HP, HM, hg⟩ := hyK_spec hT hs m ha h0 hxa
  have := core m (σ := 1) (.inl rfl) HP HM HM.1 (by ring) (fun h => by
    obtain ⟨⟨p1, pg⟩, ⟨m1, mg⟩⟩ := hg h
    refine grid47 pg mg ?_
    have p0 := HP.2.2.1
    have m0 := HM.2.2.1
    rw [abs_le]; constructor <;> linarith only [p0, m0, p1, m1]) (isSum_add HM.1) (isSum_add HM.1)
  rw [show Real.exp (val a) / 2 + 1 * (Real.exp (-val a) / 2) = Real.cosh (val a) by rw [Real.cosh_eq]; ring] at this
  exact this

end Mathri.Sinh
