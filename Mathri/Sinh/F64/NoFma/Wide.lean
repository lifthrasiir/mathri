/-
The kernel of the FMA-free `sinh` and `cosh` on tables: `Mathri.Sinh.wideKerIR` with each `fma(a, b, c)` as
`a·b + c`, on the two exponentials of `Mathri.Sinh.nfHF`, for `0 ≤ a ≤ 620`:

    h = tp ∓ tm;  d = (tp - h) ∓ tm;  l = tp·qp + (d ∓ tm·qm)

`h + l` is within `5.56·2^-63·cosh a` of `sinh a` or `cosh a` (`nfSinhV`, `nfCoshV`), where the FMA gives
4.83: the roundings of the two products cost 0.7.
-/
module

public import Mathri.Sinh.F64.NoFma.WideKer
public import Mathri.Sinh.F64.WideFn
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Sinh.F64.CR.HypQuick
import Mathri.Sinh.F64.Wide

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model and its MathriIR -/

/-- `h` for `sinh`. -/
def nfSh (T : List (BitVec 64)) (a : Binary64) : Binary64 := (nfHF T a).1.1 - (nfHF T a).2.1

/-- `h` for `cosh`, `S ≈ cosh a`. -/
def nfHS (T : List (BitVec 64)) (a : Binary64) : Binary64 := (nfHF T a).1.1 + (nfHF T a).2.1

/-- `l` for `sinh`. -/
def nfSl (T : List (BitVec 64)) (a : Binary64) : Binary64 :=
  let p := nfHF T a
  p.1.1 * p.1.2 + (((p.1.1 - (p.1.1 - p.2.1)) - p.2.1) - p.2.1 * p.2.2)

/-- `l` for `cosh`. -/
def nfCl (T : List (BitVec 64)) (a : Binary64) : Binary64 :=
  let p := nfHF T a
  p.1.1 * p.1.2 + (((p.1.1 - (p.1.1 + p.2.1)) + p.2.1) + p.2.1 * p.2.2)

/-- The kernel, as `wideKerIR`. -/
def wideKerNIR (sinh : Bool) (T : List (BitVec 64)) {τ : Ty} (k : Exp WideCtx τ) :
    Exp [.f64, .f64] τ :=
  -- s: [s, a, x]
  .note (.rem "e^a/2 and e^-a/2 from one reduction a = k log2/512 + r") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 wQInv)) (.f64 wQSHb))
  -- k: [k, s, a, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wQSHb))
  -- r: [r, k, s, a, x]
  (.let_ "r" (.sub64 (.sub64 (v# 2) (.mul64 (v# 0) (.f64 wNL2H))) (.mul64 (v# 0) (.f64 wNL2L)))
  -- v: [v, r, k, s, a, x]
  (.let_ "v" (.bits64 (v# 2))
    (quickTabIR T
    -- u: [u, lp, tp, i, v, r, k, s, a, x]
    (.note (.rem "v ends in n - 512, u = -1024 - v in -n - 512: tp, tm = 2^(+-n/512)/2") <|
    .let_ "u" (.isub (.word 0xfffffffffffffc00#64) (v# 3))
      (quickTabIR T
      -- r2: [r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.note (.rem "e^(+-r) - 1 = r^2 (e +- o) +- r: even part e, odd part o") <|
      .let_ "r2" (.mul64 (v# 8) (v# 8))
      -- e: [e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.let_ "e" (.add64 (.mul64 (v# 0) (.f64 wQC4)) (.f64 wQC2))
      -- o: [o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.let_ "o" (.mul64 (.f64 wQC3) (v# 10))
      -- qp: [qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.let_ "qp" (.add64 (.mul64 (v# 2) (.add64 (v# 1) (v# 0)))
          (.add64 (v# 11) (.add64 (.mul64 (v# 7) (v# 11)) (v# 7))))
      -- qm: [qm, qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.let_ "qm" (.add64 (.mul64 (v# 3) (.sub64 (v# 2) (v# 1)))
          (.sub64 (.sub64 (v# 4) (.mul64 (v# 4) (v# 12))) (v# 12)))
      -- S: [S, qm, qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.note (.rem "h + l: (tp + tp qp) - (tm + tm qm) for sinh, the sum of the two for cosh") <|
      .let_ "S" (.add64 (v# 10) (v# 6))
      -- h: [h, S, qm, qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.let_ "h" (if sinh then .sub64 (v# 11) (v# 7) else (v# 0))
      -- l: [l, h, S, qm, qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.let_ "l" (.add64 (.mul64 (v# 12) (v# 3))
          (if sinh then .sub64 (.sub64 (.sub64 (v# 12) (v# 0)) (v# 8)) (.mul64 (v# 8) (v# 2))
            else .add64 (.add64 (.sub64 (v# 12) (v# 0)) (v# 8)) (.mul64 (v# 8) (v# 2))))
        k))))))))))))))

/-! ## The sums -/

private theorem big (n : ℕ) (hn : n ≤ 1023) : (2 : ℝ) ^ n ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hn)

private theorem rerr (v : ℝ) :
    |Model.roundAt fmt v - v| ≤ 1 / 9007199254740992 * |v| + 1 / 2 ^ 200 := weaken_η (roundAt_err v)

/-- `e^a/2 ≥ e^-a/2`, above 1 by enough for the kernel's values. -/
private theorem nfHalf_ge {P M qp qm a : ℝ} (ha : 1 ≤ a) (hP0 : 0 < P) (hM0 : 0 < M)
    (hp : |qp| ≤ 680 / 10 ^ 6) (hq : |qm| ≤ 680 / 10 ^ 6)
    (hP : |P * qp + P - Real.exp (a - Real.log 2)| ≤ 344 / 100 / 2 ^ 63 * P)
    (hM : |M * qm + M - Real.exp (-a - Real.log 2)| ≤ 344 / 100 / 2 ^ 63 * M) : M ≤ P ∧ 1 ≤ P := by
  rw [exp_half] at hP hM
  have e1 : 27 / 10 ≤ Real.exp a := by
    have := Real.exp_one_gt_d9; have := Real.exp_le_exp.2 ha; linarith
  have e2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [ha])
  have m1 := mul_le_mul_of_nonneg_left (abs_le.1 hp).2 hP0.le
  have m2 := mul_le_mul_of_nonneg_left (abs_le.1 hq).1 hM0.le
  have a1 := (abs_le.1 hP).1
  have a2 := (abs_le.1 hM).2
  norm_num at a1 a2 m1 m2 e1
  constructor <;> linarith only [a1, a2, m1, m2, e1, e2, hP0, hM0]

/-- The products: `l = RN(RN(P·qp) + RN(d ± RN(M·qm)))`. -/
private theorem nfL_real {a β β0 c d m l P qp M qm a0 : ℝ} (ha0 : a0 = P * qp) (hb : |β0| = |M * qm|)
    (hP0 : 0 < P) (hM0 : 0 < M) (hS : 98 / 100 ≤ P + M) (hp : |qp| ≤ 680 / 10 ^ 6)
    (hq : |qm| ≤ 680 / 10 ^ 6) (hd : |d| ≤ 1 / 9007199254740992 * (P + M) + 1 / 2 ^ 200)
    (ea : |a - a0| ≤ 1 / 9007199254740992 * |a0| + 1 / 2 ^ 200)
    (eb : |β - β0| ≤ 1 / 9007199254740992 * |β0| + 1 / 2 ^ 200) (hc : c = β + d)
    (em : |m - c| ≤ 1 / 9007199254740992 * |c| + 1 / 2 ^ 200)
    (el : |l - (a + m)| ≤ 1 / 9007199254740992 * |a + m| + 1 / 2 ^ 200) :
    |l - (a0 + (β0 + d))| ≤ 2100 / 1000 / 2 ^ 63 * (P + M) ∧ |l| ≤ 69 / 10 ^ 5 * (P + M) := by
  have ha' : |a0| ≤ P * (680 / 10 ^ 6) := by rw [ha0]; exact pm (abs_of_pos hP0).le hp
  have hb' : |β0| ≤ M * (680 / 10 ^ 6) := by rw [hb]; exact pm (abs_of_pos hM0).le hq
  have ha2 := abs_le_of_sub ea
  have hb2 := abs_le_of_sub eb
  have hc' : |c| ≤ |β| + |d| := by rw [hc]; exact abs_add_le _ _
  have hm : |m| ≤ |c| + (1 / 9007199254740992 * |c| + 1 / 2 ^ 200) := abs_le_of_sub em
  have ham := abs_add_le a m
  have e : l - (a0 + (β0 + d)) = (l - (a + m)) + (m - c) + (a - a0) + (β - β0) := by rw [hc]; ring
  have hE : |l - (a0 + (β0 + d))| ≤ 2100 / 1000 / 2 ^ 63 * (P + M) := by
    rw [e]; refine (abs_add4 _ _ _ _).trans ?_
    norm_num at em el hm ha' hb' hd ha2 hb2 ea eb ⊢
    linarith only [em, el, hm, ham, ha', hb', ha2, hb2, ea, eb, hc', hd, hP0, hM0, hS]
  refine ⟨hE, ?_⟩
  have := abs_le_of_sub hE
  have hab := abs_add_le a0 (β0 + d)
  have hbd := abs_add_le β0 d
  norm_num at this ha' hb' hd ⊢; linarith only [this, hab, hbd, ha', hb', hd, hP0, hM0, hS]

/-- `P + M` against `cosh a`. -/
private theorem nfS_real {P qp M qm a : ℝ} (hP0 : 0 < P) (hM0 : 0 < M)
    (hp : |qp| ≤ 680 / 10 ^ 6) (hq : |qm| ≤ 680 / 10 ^ 6)
    (hP : |P * qp + P - Real.exp (a - Real.log 2)| ≤ 344 / 100 / 2 ^ 63 * P)
    (hM : |M * qm + M - Real.exp (-a - Real.log 2)| ≤ 344 / 100 / 2 ^ 63 * M) :
    |P + M - Real.cosh a| ≤ 69 / 10 ^ 5 * Real.cosh a := by
  have hc : Real.cosh a = Real.exp (a - Real.log 2) + Real.exp (-a - Real.log 2) := by
    rw [exp_half, exp_half, Real.cosh_eq]; ring
  obtain ⟨p1, p2⟩ := abs_le.1 (pm (abs_of_pos hP0).le hp)
  obtain ⟨m1, m2⟩ := abs_le.1 (pm (abs_of_pos hM0).le hq)
  obtain ⟨a1, a2⟩ := abs_le.1 hP
  obtain ⟨b1, b2⟩ := abs_le.1 hM
  rw [hc, abs_le]
  generalize Real.exp (a - Real.log 2) = X at *
  generalize Real.exp (-a - Real.log 2) = Y at *
  norm_num at a1 a2 b1 b2 p1 p2 m1 m2 ⊢
  constructor <;> linarith only [a1, a2, b1, b2, p1, p2, m1, m2, hP0, hM0]

/-- **The kernel of `sinh`** on the whole range. -/
theorem nfSinhV {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {a : Binary64} (ha : Fin64 a) (h0 : 0 ≤ val a) (hxa : val a ≤ 620) :
    Fin64 (nfSh T a) ∧ Fin64 (nfSl T a) ∧ |val (nfSh T a)| ≤ 1001 / 1000 * Real.cosh (val a) ∧
      |val (nfSl T a)| ≤ 70 / 10 ^ 5 * Real.cosh (val a) ∧
      |val (nfSh T a) + val (nfSl T a) - Real.sinh (val a)| ≤ 556 / 100 / 2 ^ 63 * Real.cosh (val a) := by
  have haa : |val a| ≤ 620 := by rw [abs_of_nonneg h0]; exact hxa
  obtain ⟨⟨fp, fqp, p0, p1, hqp, hP⟩, ⟨fm, fqm, m0, m1, hqm, hM⟩,  hgr⟩ := nfHF_spec hT hs ha haa
  have hS := nfS_real p0 m0 hqp hqm hP hM
  have hg : OnGrid (val (nfHF T a).1.1 - val (nfHF T a).2.1) ∨
      |val (nfHF T a).2.1| ≤ |val (nfHF T a).1.1| ∧ 1 ≤ |val (nfHF T a).1.1| := by
    rcases le_total (val a) 1 with h1 | h1
    · left
      obtain ⟨q1, pg, n1, mg⟩ := hgr (by rw [abs_of_nonneg h0]; linarith only [h1])
      obtain ⟨i, hi⟩ := mg
      have := grid47 pg (b := -val (nfHF T a).2.1) ⟨-i, by rw [hi]; push_cast; ring⟩ (by
        rw [abs_le]; constructor <;> linarith only [q1, n1, p0, m0])
      rwa [← sub_eq_add_neg] at this
    · right
      rw [abs_of_pos p0, abs_of_pos m0]
      exact nfHalf_ge h1 p0 m0 hqp hqm hP hM
  unfold nfSh nfSl
  dsimp only
  set tp := (nfHF T a).1.1
  set qp := (nfHF T a).1.2
  set tm := (nfHF T a).2.1
  set qm := (nfHF T a).2.2
  have ap : |val tp| ≤ 2 ^ 900 := by rw [abs_of_pos p0]; exact p1
  have am : |val tm| ≤ 2 ^ 900 := by rw [abs_of_pos m0]; exact m1
  obtain ⟨fh, -, fd, vd⟩ := sub_tail fp fm ap am hg
  set d := (tp - (tp - tm)) - tm
  have hC := Real.one_le_cosh (val a)
  obtain ⟨S1, S2⟩ := abs_le.1 hS
  have hS98 : 98 / 100 ≤ val tp + val tm := by linarith only [S1, hC]
  have hda : |val d| ≤ 1 / 9007199254740992 * (val tp + val tm) + 1 / 2 ^ 200 := by
    have e := rerr (val tp - val tm)
    rw [← sub_val fh, abs_sub_comm, ← vd] at e
    have b : |val tp - val tm| ≤ val tp + val tm := by
      rw [abs_le]; constructor <;> linarith only [p0, m0]
    refine e.trans ?_
    linarith only [mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)]
  have p9 : (2 : ℝ) ^ 910 = 1024 * 2 ^ 900 := by rw [show 910 = 10 + 900 by norm_num, pow_add]; norm_num
  have b9 : (2 : ℝ) ^ 910 ≤ 2 ^ (1023 : ℤ) := big 910 (by norm_num)
  have p00 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have η1 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
  have η2 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 10 ^ 9 := by norm_num
  have hqp' := pm ap hqp
  have hqm' := pm am hqm
  have fa := mul_fin fp fqp (hqp'.trans (by rw [p9] at b9; linarith only [b9, p00]))
  have ea := rerr (val tp * val qp)
  rw [← mul_val fa] at ea
  have fb := mul_fin fm fqm (hqm'.trans (by rw [p9] at b9; linarith only [b9, p00]))
  have eb := rerr (val tm * val qm)
  rw [← mul_val fb] at eb
  have ha2 : |val (tp * qp)| ≤ 2 * 2 ^ 900 := by
    have := abs_le_of_sub ea; linarith only [this, hqp', p00, η1]
  have hb2 : |val (tm * qm)| ≤ 2 * 2 ^ 900 := by
    have := abs_le_of_sub eb; linarith only [this, hqm', p00, η1]
  have hd2 : |val d| ≤ 2 ^ 900 + 1 := hda.trans (by linarith only [p1, m1, p00, η1])
  have hc : |val d - val (tm * qm)| ≤ 4 * 2 ^ 900 :=
    (abs_sub _ _).trans (by linarith only [hd2, hb2, p00])
  have fM := sub_fin fd fb (hc.trans (by rw [p9] at b9; linarith only [b9, p00]))
  have em := rerr (val d - val (tm * qm))
  rw [← sub_val fM] at em
  set m := d - tm * qm
  have hm : |val m| ≤ 9 * 2 ^ 900 := by
    have := abs_le_of_sub em; linarith only [this, hc, p00, η1]
  have fl := add_fin fa fM ((abs_add_le _ _).trans ((add_le_add ha2 hm).trans (by
    rw [p9] at b9; linarith only [b9, p00])))
  have el := rerr (val (tp * qp) + val m)
  rw [← add_val fl] at el
  obtain ⟨L1, L2⟩ := nfL_real (β := -val (tm * qm)) (β0 := -val tm * val qm) (d := val d) rfl
    (by rw [neg_mul, abs_neg]) p0 m0 hS98 hqp hqm hda ea
    (by rw [show -val (tm * qm) - -val tm * val qm = -(val (tm * qm) - val tm * val qm) by ring, abs_neg,
          neg_mul, abs_neg]; exact eb)
    (by ring : val d - val (tm * qm) = -val (tm * qm) + val d) em el
  set l := tp * qp + m
  refine ⟨fh, fl, ?_, ?_, ?_⟩
  · have e := abs_le_of_sub (rerr (val tp - val tm))
    rw [← sub_val fh] at e
    have b : |val tp - val tm| ≤ val tp + val tm := by
      rw [abs_le]; constructor <;> linarith only [p0, m0]
    linarith only [e, b, S2, hC, η2]
  · linarith only [L2, S2, hC]
  · have e : val (tp - tm) + val l - Real.sinh (val a) =
        (val l - (val tp * val qp + (-val tm * val qm + val d))) +
          ((val tp * val qp + val tp - Real.exp (val a - Real.log 2)) -
            (val tm * val qm + val tm - Real.exp (-val a - Real.log 2))) := by
      rw [vd, exp_half, exp_half, Real.sinh_eq]; ring
    rw [e]
    have a1 := abs_add_le (val l - (val tp * val qp + (-val tm * val qm + val d)))
      ((val tp * val qp + val tp - Real.exp (val a - Real.log 2)) -
        (val tm * val qm + val tm - Real.exp (-val a - Real.log 2)))
    have a2 := abs_sub (val tp * val qp + val tp - Real.exp (val a - Real.log 2))
      (val tm * val qm + val tm - Real.exp (-val a - Real.log 2))
    norm_num [-neg_mul] at hP hM L1 ⊢
    linarith only [a1, a2, L1, hP, hM, p0, m0, S2, hC]

/-- **The kernel of `cosh`** on the whole range. -/
theorem nfCoshV {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {a : Binary64} (ha : Fin64 a) (h0 : 0 ≤ val a) (hxa : val a ≤ 620) :
    Fin64 (nfHS T a) ∧ Fin64 (nfCl T a) ∧ |val (nfHS T a)| ≤ 1001 / 1000 * Real.cosh (val a) ∧
      |val (nfCl T a)| ≤ 70 / 10 ^ 5 * Real.cosh (val a) ∧
      |val (nfHS T a) + val (nfCl T a) - Real.cosh (val a)| ≤ 556 / 100 / 2 ^ 63 * Real.cosh (val a) := by
  have haa : |val a| ≤ 620 := by rw [abs_of_nonneg h0]; exact hxa
  obtain ⟨⟨fp, fqp, p0, p1, hqp, hP⟩, ⟨fm, fqm, m0, m1, hqm, hM⟩,  hgr⟩ := nfHF_spec hT hs ha haa
  have hS := nfS_real p0 m0 hqp hqm hP hM
  have hg : OnGrid (val (nfHF T a).1.1 + val (nfHF T a).2.1) ∨
      |val (nfHF T a).2.1| ≤ |val (nfHF T a).1.1| ∧ 1 ≤ |val (nfHF T a).1.1| := by
    rcases le_total (val a) 1 with h1 | h1
    · left
      obtain ⟨q1, pg, n1, mg⟩ := hgr (by rw [abs_of_nonneg h0]; linarith only [h1])
      exact grid47 pg mg (by rw [abs_of_pos (add_pos p0 m0)]; linarith only [q1, n1])
    · right
      rw [abs_of_pos p0, abs_of_pos m0]
      exact nfHalf_ge h1 p0 m0 hqp hqm hP hM
  unfold nfHS nfCl
  dsimp only
  set tp := (nfHF T a).1.1
  set qp := (nfHF T a).1.2
  set tm := (nfHF T a).2.1
  set qm := (nfHF T a).2.2
  have ap : |val tp| ≤ 2 ^ 900 := by rw [abs_of_pos p0]; exact p1
  have am : |val tm| ≤ 2 ^ 900 := by rw [abs_of_pos m0]; exact m1
  obtain ⟨fh, -, fd, vd⟩ := sum_tail fp fm ap am hg
  set d := (tp - (tp + tm)) + tm
  have hC := Real.one_le_cosh (val a)
  obtain ⟨S1, S2⟩ := abs_le.1 hS
  have hS98 : 98 / 100 ≤ val tp + val tm := by linarith only [S1, hC]
  have hda : |val d| ≤ 1 / 9007199254740992 * (val tp + val tm) + 1 / 2 ^ 200 := by
    have e := rerr (val tp + val tm)
    rw [← add_val fh, abs_sub_comm, ← vd] at e
    have b : |val tp + val tm| ≤ val tp + val tm := by
      rw [abs_le]; constructor <;> linarith only [p0, m0]
    refine e.trans ?_
    linarith only [mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)]
  have p9 : (2 : ℝ) ^ 910 = 1024 * 2 ^ 900 := by rw [show 910 = 10 + 900 by norm_num, pow_add]; norm_num
  have b9 : (2 : ℝ) ^ 910 ≤ 2 ^ (1023 : ℤ) := big 910 (by norm_num)
  have p00 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have η1 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
  have η2 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 10 ^ 9 := by norm_num
  have hqp' := pm ap hqp
  have hqm' := pm am hqm
  have fa := mul_fin fp fqp (hqp'.trans (by rw [p9] at b9; linarith only [b9, p00]))
  have ea := rerr (val tp * val qp)
  rw [← mul_val fa] at ea
  have fb := mul_fin fm fqm (hqm'.trans (by rw [p9] at b9; linarith only [b9, p00]))
  have eb := rerr (val tm * val qm)
  rw [← mul_val fb] at eb
  have ha2 : |val (tp * qp)| ≤ 2 * 2 ^ 900 := by
    have := abs_le_of_sub ea; linarith only [this, hqp', p00, η1]
  have hb2 : |val (tm * qm)| ≤ 2 * 2 ^ 900 := by
    have := abs_le_of_sub eb; linarith only [this, hqm', p00, η1]
  have hd2 : |val d| ≤ 2 ^ 900 + 1 := hda.trans (by linarith only [p1, m1, p00, η1])
  have hc : |val d + val (tm * qm)| ≤ 4 * 2 ^ 900 :=
    (abs_add_le _ _).trans (by linarith only [hd2, hb2, p00])
  have fM := add_fin fd fb (hc.trans (by rw [p9] at b9; linarith only [b9, p00]))
  have em := rerr (val d + val (tm * qm))
  rw [← add_val fM] at em
  set m := d + tm * qm
  have hm : |val m| ≤ 9 * 2 ^ 900 := by
    have := abs_le_of_sub em; linarith only [this, hc, p00, η1]
  have fl := add_fin fa fM ((abs_add_le _ _).trans ((add_le_add ha2 hm).trans (by
    rw [p9] at b9; linarith only [b9, p00])))
  have el := rerr (val (tp * qp) + val m)
  rw [← add_val fl] at el
  obtain ⟨L1, L2⟩ := nfL_real (β := val (tm * qm)) (β0 := val tm * val qm) (d := val d) rfl rfl p0 m0
    hS98 hqp hqm hda ea eb (by ring : val d + val (tm * qm) = val (tm * qm) + val d) em el
  set l := tp * qp + m
  refine ⟨fh, fl, ?_, ?_, ?_⟩
  · have e := abs_le_of_sub (rerr (val tp + val tm))
    rw [← add_val fh] at e
    have b : |val tp + val tm| ≤ val tp + val tm := by
      rw [abs_le]; constructor <;> linarith only [p0, m0]
    linarith only [e, b, S2, hC, η2]
  · linarith only [L2, S2, hC]
  · have e : val (tp + tm) + val l - Real.cosh (val a) =
        (val l - (val tp * val qp + (val tm * val qm + val d))) +
          ((val tp * val qp + val tp - Real.exp (val a - Real.log 2)) +
            (val tm * val qm + val tm - Real.exp (-val a - Real.log 2))) := by
      rw [vd, exp_half, exp_half, Real.cosh_eq]; ring
    rw [e]
    have a1 := abs_add_le (val l - (val tp * val qp + (val tm * val qm + val d)))
      ((val tp * val qp + val tp - Real.exp (val a - Real.log 2)) +
        (val tm * val qm + val tm - Real.exp (-val a - Real.log 2)))
    have a2 := abs_add_le (val tp * val qp + val tp - Real.exp (val a - Real.log 2))
      (val tm * val qm + val tm - Real.exp (-val a - Real.log 2))
    norm_num at hP hM L1 ⊢
    linarith only [a1, a2, L1, hP, hM, p0, m0, S2, hC]

end Mathri.Sinh
