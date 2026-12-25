/-
The errors of the kernel on the whole range (`Mathri.Sinh.wideSl`, `wideCl`), `0 ≤ a ≤ 620`:
`h + l` is within `4.83·2^-63·cosh a` of `sinh a` and `cosh a` (`wideSinhV`, `wideCoshV`), as on the
first stages' range. The two halves are those of `Mathri.Sinh.quickHF`; `tp ∓ tm = h + d` exactly
(`sum_tail`), by the grid of the table words below 3.4 and by `tp ≥ tm` above.
-/
module

public import Mathri.Sinh.F64.WideFn
public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.F64.EFT
public import Mathri.F64.Word
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.Err
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.Real.Exp
import Mathri.Sinh.F64.CR.HypQuick

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Large values -/

private theorem big (n : ℕ) (hn : n ≤ 1023) : (2 : ℝ) ^ n ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hn)

private theorem rerr (v : ℝ) :
    |Model.roundAt fmt v - v| ≤ 1 / 9007199254740992 * |v| + 1 / 2 ^ 200 := weaken_η (roundAt_err v)

/-- The sum of two halves and what it rounds off. -/
private theorem sum_tail {P M : Binary64} (fP : Fin64 P) (fM : Fin64 M) (hP : |val P| ≤ 2 ^ 900)
    (hM : |val M| ≤ 2 ^ 900) (h : OnGrid (val P + val M) ∨ |val M| ≤ |val P| ∧ 1 ≤ |val P|) :
    Fin64 (P + M) ∧ Fin64 (P - (P + M)) ∧ Fin64 ((P - (P + M)) + M) ∧
      val ((P - (P + M)) + M) = val P + val M - val (P + M) := by
  have b9 : (2 : ℝ) ^ 910 ≤ 2 ^ (1023 : ℤ) := big 910 (by norm_num)
  have hs := abs_add_le (val P) (val M)
  have p9 : (2 : ℝ) ^ 910 = 1024 * 2 ^ 900 := by rw [show 910 = 10 + 900 by norm_num, pow_add]; norm_num
  have p0 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have η1 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
  rw [p9] at b9
  generalize (2 : ℝ) ^ 900 = B at hP hM b9 p0
  have fs := add_fin fP fM (by linarith only [hs, hP, hM, b9, p0])
  have vs := add_val fs
  have err := rerr (val P + val M)
  rw [← vs] at err
  have bs := abs_le_of_sub err
  have g1 : OnGrid (val P - val (P + M)) := by
    rcases h with h | ⟨h, h1⟩
    · rw [vs, roundAt_of_onGrid h, show val P - (val P + val M) = -val M by ring]
      exact onGrid_neg (onGrid_val fM)
    · rw [vs]
      exact f2s_first_onGrid .nearest (onGrid_val fP) (onGrid_val fM) h (by
        rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by rw [zpow_neg, one_div]; norm_cast]
        refine le_trans ?_ h1
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have hd := abs_sub (val P) (val (P + M))
  have fd := sub_fin fP fs (by linarith only [hd, bs, hs, hP, hM, b9, p0, η1])
  have vd := sub_exact fd g1
  have e : val (P - (P + M)) + val M = val P + val M - val (P + M) := by rw [vd]; ring
  have g2 : OnGrid (val (P - (P + M)) + val M) := by
    rw [e, vs]; exact add_err_onGrid (onGrid_val fP) (onGrid_val fM)
  have ft := add_fin fd fM (by
    rw [e, show val P + val M - val (P + M) = -(val (P + M) - (val P + val M)) by ring, abs_neg]
    linarith only [err, hs, hP, hM, b9, p0, η1])
  exact ⟨fs, fd, ft, by rw [add_val ft, roundAt_of_onGrid g2, e]⟩

/-- The same for the difference. -/
private theorem sub_tail {P M : Binary64} (fP : Fin64 P) (fM : Fin64 M) (hP : |val P| ≤ 2 ^ 900)
    (hM : |val M| ≤ 2 ^ 900) (h : OnGrid (val P - val M) ∨ |val M| ≤ |val P| ∧ 1 ≤ |val P|) :
    Fin64 (P - M) ∧ Fin64 (P - (P - M)) ∧ Fin64 ((P - (P - M)) - M) ∧
      val ((P - (P - M)) - M) = val P - val M - val (P - M) := by
  have b9 : (2 : ℝ) ^ 910 ≤ 2 ^ (1023 : ℤ) := big 910 (by norm_num)
  have hs := abs_sub (val P) (val M)
  have p9 : (2 : ℝ) ^ 910 = 1024 * 2 ^ 900 := by rw [show 910 = 10 + 900 by norm_num, pow_add]; norm_num
  have p0 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have η1 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
  rw [p9] at b9
  generalize (2 : ℝ) ^ 900 = B at hP hM b9 p0
  have fs := sub_fin fP fM (by linarith only [hs, hP, hM, b9, p0])
  have vs := sub_val fs
  have err := rerr (val P - val M)
  rw [← vs] at err
  have bs := abs_le_of_sub err
  have g1 : OnGrid (val P - val (P - M)) := by
    rcases h with h | ⟨h, h1⟩
    · rw [vs, roundAt_of_onGrid h, sub_sub_cancel]
      exact onGrid_val fM
    · rw [vs, sub_eq_add_neg]
      exact f2s_first_onGrid .nearest (onGrid_val fP) (onGrid_neg (onGrid_val fM)) (by rwa [abs_neg]) (by
        rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by rw [zpow_neg, one_div]; norm_cast]
        refine le_trans ?_ h1
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have hd := abs_sub (val P) (val (P - M))
  have fd := sub_fin fP fs (by linarith only [hd, bs, hs, hP, hM, b9, p0, η1])
  have vd := sub_exact fd g1
  have e : val (P - (P - M)) - val M = val P - val M - val (P - M) := by rw [vd]; ring
  have g2 : OnGrid (val (P - (P - M)) - val M) := by
    rw [e, vs, sub_eq_add_neg]; exact add_err_onGrid (onGrid_val fP) (onGrid_neg (onGrid_val fM))
  have ft := sub_fin fd fM (by
    rw [e, show val P - val M - val (P - M) = -(val (P - M) - (val P - val M)) by ring, abs_neg]
    linarith only [err, hs, hP, hM, b9, p0, η1])
  exact ⟨fs, fd, ft, by rw [sub_val ft, roundAt_of_onGrid g2, e]⟩

/-! ## The halves -/

/-- What the kernel gives for one of the exponentials, `X` with `e^X`. -/
private def WHalf (t q : Binary64) (X : ℝ) : Prop :=
  Fin64 t ∧ Fin64 q ∧ 0 < val t ∧ val t ≤ 2 ^ 900 ∧ |val q| ≤ 679 / 10 ^ 6 ∧
    |val t * val q + val t - Real.exp X| ≤ 343 / 100 / 2 ^ 63 * val t

private theorem whalf_of {t q : Binary64} {X z h lam A : ℝ} {n k : ℤ} {j : ℕ} (ft : Fin64 t)
    (fq : Fin64 q) (vt : val t = h * 2 ^ k) (h1 : 1 ≤ h) (h2 : h ≤ 1998 / 1000)
    (hlam : |lam| ≤ 1 / 2 ^ 42) (hA : A = 2 ^ ((j : ℝ) / 512))
    (hT : |h * (1 + lam) - A| ≤ h * (1 + lam) / 2 ^ 74) (hz : |z| ≤ 67691 / 10 ^ 8)
    (hzX : z = X - n * (Real.log 2 / 512)) (hn : n = 512 * k + j) (hk2 : k ≤ 899)
    (hq : |val q - (Real.exp z - 1 + lam * (1 + (Real.exp z - 1)))| ≤ 3425 / 1000 / 2 ^ 63) :
    WHalf t q X := by
  have hk := two_zpow_pos k
  obtain ⟨hqa, hV⟩ := quickHV_err hk h1 hlam hT hz hq
  have vt' : val t = 2 ^ k * h := by rw [vt, mul_comm]
  refine ⟨ft, fq, ?_, ?_, hqa, ?_⟩
  · rw [vt']; exact mul_pos hk (by linarith only [h1])
  · rw [vt']
    have a1 : (2 : ℝ) ^ k ≤ 2 ^ (899 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    have a2 := mul_le_mul a1 (h2.trans (by norm_num : (1998 / 1000 : ℝ) ≤ 2)) (by linarith only [h1])
      (two_zpow_pos 899).le
    refine a2.trans (le_of_eq ?_)
    rw [show (2 : ℝ) ^ (899 : ℤ) = 2 ^ 899 from by norm_cast, ← pow_succ]
  · rw [vt', quickExp hzX hn, ← hA]; exact hV

private theorem wideHF_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 620) :
    WHalf (quickHF T x).1.1 (quickHF T x).1.2 (val x - Real.log 2) ∧
      WHalf (quickHF T x).2.1 (quickHF T x).2.2 (-val x - Real.log 2) := by
  obtain ⟨fS, vS⟩ := wQSHb_spec
  obtain ⟨n, hN, fr, hrz, hz, hmod⟩ := quickERed (b := -512) hx hxa fS vS (by norm_num)
  obtain ⟨n1, n2⟩ : -458001 ≤ n ∧ n ≤ 458001 := by
    obtain ⟨a, b⟩ := abs_le.1 hN
    exact ⟨by have : ((-458001 : ℤ) : ℝ) ≤ n := by push_cast; exact a
              exact_mod_cast this, by exact_mod_cast b⟩
  have hw := toNatBits_lt64 (ExecFloat.Binary.fma x (d64 wQInv) (d64 wQSHb))
  unfold quickHF
  dsimp only
  set w := ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x (d64 wQInv) (d64 wQSHb))
  set r := ExecFloat.Binary.fma (-(ExecFloat.Binary.fma x (d64 wQInv) (d64 wQSHb) - d64 wQSHb))
    (d64 wQL2L) (ExecFloat.Binary.fma
      (-(ExecFloat.Binary.fma x (d64 wQInv) (d64 wQSHb) - d64 wQSHb)) (d64 wQL2H) x)
  have hu : 0xfffffffffffffc00#64 - BitVec.ofNat 64 w = BitVec.ofNat 64 (2 ^ 65 - 1024 - w) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  obtain ⟨k, j, h, lam, m, hj, hnk, -, ft, ftr, vt, vtr, h1, h2, hlam, hTj⟩ :=
    quickTH_spec hT hs w (n - 512) (by omega) (by omega) (by omega)
  obtain ⟨k', j', h', lam', m', hj', hnk', -, ft', ftr', vt', vtr', h1', h2', hlam', hTj'⟩ :=
    quickTH_spec hT hs (2 ^ 65 - 1024 - w) (-n - 512) (by omega) (by omega) (by omega)
  rw [hu]
  constructor
  · obtain ⟨fq, hq⟩ := hypQ_plus fr ftr hz hrz (by rw [vtr]; exact hlam)
    rw [vtr] at hq
    exact whalf_of ft fq vt h1 h2 hlam rfl hTj hz (by push_cast; ring) hnk (by omega) hq
  · obtain ⟨fq, hq⟩ := hypQ_minus fr ftr' hz hrz (by rw [vtr']; exact hlam')
    rw [vtr'] at hq
    exact whalf_of ft' fq vt' h1' h2' hlam' rfl hTj' (by rw [abs_neg]; exact hz)
      (by push_cast; ring) hnk' (by omega) hq

/-- `e^a/2 ≥ e^-a/2`, above 1 by enough for the kernel's values. -/
private theorem half_ge {P M qp qm a : ℝ} (ha : 1 ≤ a) (hP0 : 0 < P) (hM0 : 0 < M)
    (hp : |qp| ≤ 679 / 10 ^ 6) (hq : |qm| ≤ 679 / 10 ^ 6)
    (hP : |P * qp + P - Real.exp (a - Real.log 2)| ≤ 343 / 100 / 2 ^ 63 * P)
    (hM : |M * qm + M - Real.exp (-a - Real.log 2)| ≤ 343 / 100 / 2 ^ 63 * M) : M ≤ P ∧ 1 ≤ P := by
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

/-! ## The sums -/

/-- The products: `l = RN(P·qp + RN(±M·qm + d))`. -/
private theorem wideL_real {a b c d m l P qp M qm : ℝ} (ha : a = P * qp) (hb : |b| = |M * qm|)
    (hP0 : 0 < P) (hM0 : 0 < M) (hS : 98 / 100 ≤ P + M) (hp : |qp| ≤ 679 / 10 ^ 6)
    (hq : |qm| ≤ 679 / 10 ^ 6) (hd : |d| ≤ 1 / 9007199254740992 * (P + M) + 1 / 2 ^ 200) (hc : c = b + d)
    (em : |m - c| ≤ 1 / 9007199254740992 * |c| + 1 / 2 ^ 200)
    (el : |l - (a + m)| ≤ 1 / 9007199254740992 * |a + m| + 1 / 2 ^ 200) :
    |l - (a + c)| ≤ 1394 / 1000 / 2 ^ 63 * (P + M) ∧ |l| ≤ 68 / 10 ^ 5 * (P + M) := by
  have ha' : |a| ≤ P * (679 / 10 ^ 6) := by rw [ha]; exact pm (abs_of_pos hP0).le hp
  have hb' : |b| ≤ M * (679 / 10 ^ 6) := by rw [hb]; exact pm (abs_of_pos hM0).le hq
  have hc' : |c| ≤ |b| + |d| := by rw [hc]; exact abs_add_le _ _
  have hm : |m| ≤ |c| + (1 / 9007199254740992 * |c| + 1 / 2 ^ 200) := abs_le_of_sub em
  have ham := abs_add_le a m
  have e : l - (a + c) = (l - (a + m)) + (m - c) := by ring
  have hE : |l - (a + c)| ≤ 1394 / 1000 / 2 ^ 63 * (P + M) := by
    rw [e]; refine (abs_add_le _ _).trans ?_
    norm_num at em el hm ha' hb' hd ⊢; linarith only [em, el, hm, ham, ha', hb', hc', hd, hP0, hM0, hS]
  refine ⟨hE, ?_⟩
  have := abs_le_of_sub hE
  have hab := abs_add_le a c
  norm_num at this ha' hb' hd ⊢; linarith only [this, hab, ha', hb', hc', hd, hP0, hM0, hS]

/-- `P + M` against `cosh a`. -/
private theorem wideS_real {P qp M qm a : ℝ} (hP0 : 0 < P) (hM0 : 0 < M)
    (hp : |qp| ≤ 679 / 10 ^ 6) (hq : |qm| ≤ 679 / 10 ^ 6)
    (hP : |P * qp + P - Real.exp (a - Real.log 2)| ≤ 343 / 100 / 2 ^ 63 * P)
    (hM : |M * qm + M - Real.exp (-a - Real.log 2)| ≤ 343 / 100 / 2 ^ 63 * M) :
    |P + M - Real.cosh a| ≤ 68 / 10 ^ 5 * Real.cosh a := by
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
theorem wideSinhV {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {a : Binary64} (ha : Fin64 a) (h0 : 0 ≤ val a) (hxa : val a ≤ 620) :
    Fin64 (quickSh T a) ∧ Fin64 (wideSl T a) ∧ |val (quickSh T a)| ≤ 1001 / 1000 * Real.cosh (val a) ∧
      |val (wideSl T a)| ≤ 69 / 10 ^ 5 * Real.cosh (val a) ∧
      |val (quickSh T a) + val (wideSl T a) - Real.sinh (val a)| ≤ 483 / 100 / 2 ^ 63 * Real.cosh (val a) := by
  have haa : |val a| ≤ 620 := by rw [abs_of_nonneg h0]; exact hxa
  obtain ⟨⟨fp, fqp, p0, p1, hqp, hP⟩, ⟨fm, fqm, m0, m1, hqm, hM⟩⟩ := wideHF_spec hT hs ha haa
  have hS := wideS_real p0 m0 hqp hqm hP hM
  have hg : OnGrid (val (quickHF T a).1.1 - val (quickHF T a).2.1) ∨
      |val (quickHF T a).2.1| ≤ |val (quickHF T a).1.1| ∧ 1 ≤ |val (quickHF T a).1.1| := by
    rcases le_total (val a) 1 with h1 | h1
    · left
      obtain ⟨⟨-, -, -, q1, pg, -⟩, ⟨-, -, -, n1, mg, -⟩⟩ :=
        quickHF_spec hT hs ha (by rw [abs_of_nonneg h0]; linarith only [h1])
      obtain ⟨i, hi⟩ := mg
      have := grid47 pg (b := -val (quickHF T a).2.1) ⟨-i, by rw [hi]; push_cast; ring⟩ (by
        rw [abs_le]; constructor <;> linarith only [q1, n1, p0, m0])
      rwa [← sub_eq_add_neg] at this
    · right
      rw [abs_of_pos p0, abs_of_pos m0]
      exact half_ge h1 p0 m0 hqp hqm hP hM
  unfold quickSh wideSl
  dsimp only
  set tp := (quickHF T a).1.1
  set qp := (quickHF T a).1.2
  set tm := (quickHF T a).2.1
  set qm := (quickHF T a).2.2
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
  have vn : val (-tm) = -val tm := val_neg fm
  have hc : |-val tm * val qm + val d| ≤ 2 ^ 900 * (679 / 10 ^ 6) + 2 ^ 900 := by
    refine (abs_add_le _ _).trans (add_le_add (by rw [neg_mul, abs_neg]; exact hqm') (hda.trans ?_))
    linarith only [p1, m1, p00, η1]
  have fM := fma_fin (neg_fin fm) fqm fd (by rw [vn]; exact hc.trans (by rw [p9] at b9; linarith only [b9, p00]))
  have em := rerr (-val tm * val qm + val d)
  rw [← vn, ← fma_val fM, vn] at em
  set m := ExecFloat.Binary.fma (-tm) qm d
  have hm : |val m| ≤ 4 * 2 ^ 900 := by
    have := abs_le_of_sub em; linarith only [this, hc, p00, η1]
  have fl := fma_fin fp fqp fM ((abs_add_le _ _).trans ((add_le_add hqp' hm).trans (by
    rw [p9] at b9; linarith only [b9, p00])))
  have el := rerr (val tp * val qp + val m)
  rw [← fma_val fl] at el
  obtain ⟨L1, L2⟩ := wideL_real (b := -val tm * val qm) rfl (by rw [neg_mul, abs_neg]) p0 m0 hS98 hqp hqm hda rfl em el
  set l := ExecFloat.Binary.fma tp qp m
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
theorem wideCoshV {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {a : Binary64} (ha : Fin64 a) (h0 : 0 ≤ val a) (hxa : val a ≤ 620) :
    Fin64 (quickHS T a) ∧ Fin64 (wideCl T a) ∧ |val (quickHS T a)| ≤ 1001 / 1000 * Real.cosh (val a) ∧
      |val (wideCl T a)| ≤ 69 / 10 ^ 5 * Real.cosh (val a) ∧
      |val (quickHS T a) + val (wideCl T a) - Real.cosh (val a)| ≤ 483 / 100 / 2 ^ 63 * Real.cosh (val a) := by
  have haa : |val a| ≤ 620 := by rw [abs_of_nonneg h0]; exact hxa
  obtain ⟨⟨fp, fqp, p0, p1, hqp, hP⟩, ⟨fm, fqm, m0, m1, hqm, hM⟩⟩ := wideHF_spec hT hs ha haa
  have hS := wideS_real p0 m0 hqp hqm hP hM
  have hg : OnGrid (val (quickHF T a).1.1 + val (quickHF T a).2.1) ∨
      |val (quickHF T a).2.1| ≤ |val (quickHF T a).1.1| ∧ 1 ≤ |val (quickHF T a).1.1| := by
    rcases le_total (val a) 1 with h1 | h1
    · left
      obtain ⟨⟨-, -, -, q1, pg, -⟩, ⟨-, -, -, n1, mg, -⟩⟩ :=
        quickHF_spec hT hs ha (by rw [abs_of_nonneg h0]; linarith only [h1])
      exact grid47 pg mg (by rw [abs_of_pos (add_pos p0 m0)]; linarith only [q1, n1])
    · right
      rw [abs_of_pos p0, abs_of_pos m0]
      exact half_ge h1 p0 m0 hqp hqm hP hM
  unfold quickHS wideCl
  dsimp only
  set tp := (quickHF T a).1.1
  set qp := (quickHF T a).1.2
  set tm := (quickHF T a).2.1
  set qm := (quickHF T a).2.2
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
  have hc : |val tm * val qm + val d| ≤ 2 ^ 900 * (679 / 10 ^ 6) + 2 ^ 900 := by
    refine (abs_add_le _ _).trans (add_le_add (by exact hqm') (hda.trans ?_))
    linarith only [p1, m1, p00, η1]
  have fM := fma_fin fm fqm fd (hc.trans (by rw [p9] at b9; linarith only [b9, p00]))
  have em := rerr (val tm * val qm + val d)
  rw [← fma_val fM] at em
  set m := ExecFloat.Binary.fma tm qm d
  have hm : |val m| ≤ 4 * 2 ^ 900 := by
    have := abs_le_of_sub em; linarith only [this, hc, p00, η1]
  have fl := fma_fin fp fqp fM ((abs_add_le _ _).trans ((add_le_add hqp' hm).trans (by
    rw [p9] at b9; linarith only [b9, p00])))
  have el := rerr (val tp * val qp + val m)
  rw [← fma_val fl] at el
  obtain ⟨L1, L2⟩ := wideL_real (b := val tm * val qm) rfl (by rfl) p0 m0 hS98 hqp hqm hda rfl em el
  set l := ExecFloat.Binary.fma tp qp m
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

/-! ## The range -/

/-- `|x|` through the word, as a value. -/
theorem wideAbs_spec {x : Binary64} (hx : Fin64 x) :
    Fin64 (ExecFloat.Binary.ofNatBits (absW x).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (absW x).toNat) = |val x| := by
  rw [sp64_absW, ← abs_eq_word]; exact ⟨abs_fin hx, val_abs hx⟩

theorem wordAbs_wide : wordAbs wWideHi.toNat = 620 := by
  change wordAbs 0x4083600000000000 = 620; unfold wordAbs; norm_num

theorem cosh_wide {X : ℝ} (h : |X| ≤ 620) : Real.cosh X ≤ 2 ^ 983 := by
  have h1 : Real.cosh X ≤ Real.exp |X| := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_le_exp.2 (neg_le_self (abs_nonneg X)); linarith only [this]
  have h2 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
  have h3 : Real.exp |X| ≤ Real.exp 1 ^ 620 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith only [h])
  exact (h1.trans h3).trans ((pow_le_pow_left₀ (Real.exp_pos 1).le h2 620).trans (by norm_num))

/-- Overflow lies past the range. -/
theorem wide_big {X : ℝ} (h : (2 : ℝ) ^ 1024 ≤ Real.cosh X) : 620 ≤ |X| := by
  by_contra hc
  have := h.trans (cosh_wide (not_le.1 hc).le)
  norm_num at this

/-- `RN(a + b)` is faithful when `a + b` is within `|Y|·2^-54` of `Y`. -/
theorem add_faithful_big {a b : Binary64} {Y : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a + val b| ≤ 2 ^ (1023 : ℤ)) (hV : |val a + val b - Y| ≤ |Y| / 2 ^ 54) :
    Fin64 (a + b) ∧ |val (a + b) - Y| ≤ ulp Y := by
  have f := add_fin fa fb h
  refine ⟨f, ?_⟩
  rw [add_val f]
  refine faithful (hV.trans ?_)
  have := ulp_ge Y
  rw [zpow_neg] at this
  norm_num at this ⊢; linarith only [this]

end Mathri.Sinh
