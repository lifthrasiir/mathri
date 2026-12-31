/-
The contract of the residual (`ConAt`) for `a ≥ 1` (`con_big`).
-/
module

public import Mathri.Special.GammaIncInv.F64.MainOk
public import Mathri.Special.GammaIncInv.F64.SlopeOk
public import Mathri.Special.GammaInc.F64.Ties
public import Mathri.Special.GammaInc.F64.Data
public import Mathri.Special.GammaIncInv.F64.TemFac
public import Mathri.Special.GammaIncInv.F64.ProdFac
public import Mathri.Special.GammaIncInv.F64.SerRows
import Mathri.Special.GammaIncInv.F64.Good
import Mathri.Special.GammaIncInv.F64.TemRows
import Mathri.Special.GammaIncInv.F64.FracRows
import Mathri.Special.GammaIncInv.F64.TieA
import Mathri.Special.GammaIncInv.ExpLe
import Mathri.Special.GammaIncInv.SlopeL
import Mathri.Special.GammaInc.F64.Cert.Rows
import Mathri.Special.GammaInc.FCAll
import Mathri.Special.GammaInc.Vanish
import Mathri.Special.GammaInc.Quot
import Mathri.Special.F64.RootScale
import all Mathri.Special.GammaInc.F64.Prog
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F64

set_option exponentiation.threshold 2000

/-- A given pair near `v`, the value of `P` or `Q` sought. -/
structure VOk (vh vl : Binary64) (v : ℝ) : Prop where
  fh : Fin64 vh
  fl : Fin64 vl
  v0 : 1 / 2 ^ 1074 ≤ val vh
  v1 : val vh ≤ 4
  l1 : |val vl| ≤ 101 / 100 / 2 ^ 53 * val vh
  l0 : val vh < 1 / 2 ^ 460 → val vl = 0
  vp : 0 < v
  hv : |Real.log ((val vh + val vl) / v)| ≤ 1 / 2 ^ 66

/-- Where the exponent is large `P` or `Q` is far below any `v`. -/
theorem far_ok {c : Bool} {a x v W : ℝ} {vh vl E : Binary64} (V : VOk vh vl v) (a0 : 0 < a) (xp : 0 < x) (Pe : pqR c a x ≤ 3 * Real.exp (-W)) (W7 : 759 ≤ W) (fE : Fin64 E) (E1 : 1 ≤ val E)
    (E2 : val E ≤ 2 ^ 200) : RFar c a x v E one := by
  obtain ⟨-, -, v0, -, l1, -, vp, hv⟩ := V
  have P0 := pqR_pos c a0 xp
  have aE : |val E| = val E := abs_of_pos (by linarith only [E1])
  refine ⟨fE, one_val.1, by rw [one_val.2]; norm_num, by rw [one_val.2, abs_one], by rw [one_val.2, abs_one, aE]; exact E1,
    by rw [one_val.2, abs_one, aE]; exact E2.trans (by norm_num), .inl ⟨by linarith only [E1], ?_⟩⟩
  unfold resL
  have vhp : 0 < val vh := lt_of_lt_of_le (by positivity) v0
  have vl2 := (abs_le.1 l1).1
  have s : 1 / 2 ^ 1075 ≤ val vh + val vl := by
    have e : (1 : ℝ) / 2 ^ 1074 = 2 * (1 / 2 ^ 1075) := by rw [pow_succ]; field_simp
    have k := mul_le_mul_of_nonneg_right (by norm_num : (101 : ℝ) / 100 / 2 ^ 53 ≤ 1 / 2) vhp.le
    linarith only [vl2, v0, e, k]
  have sp : 0 < val vh + val vl := lt_of_lt_of_le (by positivity) s
  have ls := Real.log_le_log (by positivity) s
  rw [one_div, Real.log_inv, Real.log_pow] at ls
  push_cast at ls
  rw [Real.log_div sp.ne' vp.ne'] at hv
  have lp := Real.log_le_log P0 Pe
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at lp
  have l3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  rw [Real.log_div vp.ne' P0.ne']
  have hv2 := (abs_le.1 hv).2
  have n : (1 : ℝ) / 2 ^ 66 ≤ 1 := by norm_num
  linarith only [hv2, n, ls, lp, l3, W7, Real.log_two_lt_d9]

private theorem c600 : Fin64 (d64 7309342195222315008) ∧ val (d64 7309342195222315008) = 2 ^ 600 := by
  have := of_decodes (w := 7309342195222315008) (q := 2 ^ 600) (by decide +kernel); push_cast at this; exact this
private theorem c460 : Fin64 (d64 2535526590209589248) ∧ val (d64 2535526590209589248) = 1 / 2 ^ 460 := by
  have := of_decodes (w := 2535526590209589248) (q := 1 / 2 ^ 460) (by decide +kernel); push_cast at this; exact this
private theorem c760 : Fin64 (d64 4649896246515859456) ∧ val (d64 4649896246515859456) = 760 := by
  have := of_decodes (w := 4649896246515859456) (q := 760) (by decide +kernel); push_cast at this; exact this
private theorem c40 : Fin64 (d64 4427038433705197568) ∧ val (d64 4427038433705197568) = 1 / 2 ^ 40 := by
  have := of_decodes (w := 4427038433705197568) (q := 1 / 2 ^ 40) (by decide +kernel); push_cast at this; exact this

/-- `x` scaled into the range of the reduction. -/
theorem sx_ok {x : Binary64} (fx : Fin64 x) (x0 : 1 / 2 ^ 1074 ≤ val x) (x2 : val x ≤ 2 ^ 122) :
    ∃ off : ℕ, off ≤ 600 ∧ (if decide (x < d64 2535526590209589248) = true then 0x258#64 else 0x0#64) = BitVec.ofNat 64 off ∧
      Fin64 (x * (if decide (x < d64 2535526590209589248) = true then d64 7309342195222315008 else d64 4607182418800017408)) ∧
      val (x * (if decide (x < d64 2535526590209589248) = true then d64 7309342195222315008 else d64 4607182418800017408)) = val x * 2 ^ off ∧
      1 / 2 ^ 500 ≤ val x * 2 ^ off ∧ val x * 2 ^ off ≤ 2 ^ 498 := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have gx : OnGrid (val x) := onGrid_val fx
  have L := lt_iff fx c460.1
  rw [c460.2] at L
  by_cases h : x < d64 2535526590209589248
  · have h' := L.1 h
    simp only [h, decide_true, ite_true]
    have b1 : val x * 2 ^ 600 ≤ 2 ^ 140 := by
      have := mul_le_mul_of_nonneg_right h'.le (by positivity : (0 : ℝ) ≤ 2 ^ 600); exact this.trans (by norm_num)
    have b0 : 1 / 2 ^ 474 ≤ val x * 2 ^ 600 := by
      have := mul_le_mul_of_nonneg_right x0 (by positivity : (0 : ℝ) ≤ 2 ^ 600); exact le_trans (by norm_num) this
    have g : OnGrid (val x * 2 ^ 600) := by have := RootFaithful.onGrid_scale_up (m := 600) gx (by norm_num); exact_mod_cast this
    have f := (op_mul fx c600.1 (by rw [c600.2, abs_of_pos (by positivity)]; exact b1.trans (by norm_num))).1
    exact ⟨600, le_refl _, rfl, f, by rw [mul_exact f (by rw [c600.2]; exact g), c600.2], le_trans (by norm_num) b0, b1.trans (by norm_num)⟩
  · have h' := not_lt.1 (L.not.1 h)
    simp only [h, decide_false, Bool.false_eq_true, ite_false]
    have o : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := one_val
    have f := (op_mul fx o.1 (by rw [o.2, mul_one, abs_of_pos xp]; exact x2.trans (by norm_num))).1
    exact ⟨0, by norm_num, rfl, f, by rw [mul_exact f (by rw [o.2, mul_one]; exact gx), o.2, pow_zero], by rw [pow_zero, mul_one]; exact le_trans (by norm_num) h', by rw [pow_zero, mul_one]; exact x2.trans (by norm_num)⟩

/-- The factor for `a ≥ 1`. -/
def pqBig (f : Bool) (T : Tabs) (n : ℕ) (a ia x E El : Binary64) (gt mid : Bool) : Binary64 × Binary64 :=
  if mid = true then temR f ((rowsOf T).S n) (if gt = true then one else d64 13830554455654793216) a ia x E El
  else if gt = true then fracR f ((rowsOf T).C n) a ia x (one / x) else serFR f ((rowsOf T).F n) n a ia x

theorem restT_big (f : Bool) (K : Ker64) {T : Tabs} (hT : T.ErOk) {a ia x E El ph pl qh ql : Binary64} (gt : Bool) (na : ¬ a < one) (n40 : ¬ a < d64 4427038433705197568) {n : ℕ} (hn : n < 5)
    (hr : rowR a x = BitVec.ofNat 32 n) :
    restT f K T a x a ia E El false gt ph pl qh ql =
      (let m := pqBig f T n a ia x E El gt (midF a a x)
       (logRT f T E El m.1 m.2 (if gt = true then qh else ph) (if gt = true then ql else pl), slopeT f K a ia (ExecFloat.Binary.sqrt a) x (m.1 + m.2) (BitVec.ofNat 32 n) false gt, ())) := by
  have R := row_eq a x
  have Fa := far_eq a a x
  simp only [na, decide_false, Bool.false_eq_true, ite_false] at R Fa
  rw [hr] at R
  unfold restT GammaInc.F64.bnd
  simp only [n40, decide_false, Bool.false_eq_true, ite_false]
  rw [R, Fa, se4T_eq f T hn, fr4T_eq f T hn, temT_eq f hT]
  have hn' : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  rw [hn']
  unfold pqBig
  cases midF a a x <;> cases gt <;> rfl

theorem resT_big (f : Bool) (K : Ker64) {T : Tabs} (hL : T.LogOk) {a x ph pl qh ql : Binary64} (na : ¬ a < one) :
    resT f K T a x ph pl qh ql =
      (let e := eF f a a (one / a) x (x * (if decide (x < d64 2535526590209589248) = true then d64 7309342195222315008 else d64 4607182418800017408))
         (if decide (x < d64 2535526590209589248) = true then 0x258#64 else 0x0#64)
       if d64 4649896246515859456 < e.1 then (e.1, one, ()) else restT f K T a x a (one / a) e.1 e.2 false (decide (a < x)) ph pl qh ql) := by
  have hs : decide (a < one) = false := decide_eq_false na
  have h := expoT_eq f hL a a (one / a) x (x * (if decide (x < d64 2535526590209589248) = true then d64 7309342195222315008 else d64 4607182418800017408))
         (if decide (x < d64 2535526590209589248) = true then 0x258#64 else 0x0#64)
  rw [hs] at h
  unfold resT GammaInc.F64.bnd
  rw [show (d64 4607182418800017408 : Binary64) = one from rfl] at *
  beta_reduce
  rw [hs]
  have t : ∀ u v : Binary64, (if false = true then u else v) = v := fun _ _ => rfl
  rw [t, h]
  exact if_congr decide_eq_true_iff rfl rfl

/-- The scale of the step is no more than the slope allows. -/
theorem scS_big (c : Bool) {a x : ℝ} (a1 : 1 ≤ a) (x0 : 0 < x) (hc : if c = true then a ≤ x else x ≤ a) (W1 : a * phi (x / a) ≤ 800) (M5 : Real.exp (a * phi (x / a)) * pqR c a x ≤ 5) :
    scS a x (slp c a x) ≤ 2 ^ 24 * |slp c a x| := by
  have a0 : 0 < a := by linarith only [a1]
  have r0 : 0 < √a := Real.sqrt_pos.2 a0
  have r1 : 1 ≤ √a := Real.one_le_sqrt.2 a1
  have sq := Real.sq_sqrt a0.le
  have G0 := abs_nonneg (slp c a x)
  have G1 : 7 / 100 * √a ≤ |slp c a x| := by
    have h := slp_cof c a0 x0
    have k := mul_le_mul_of_nonneg_left M5 G0
    rw [h] at k
    linarith only [k, cof_ge a1, r0]
  -- `|a - x|`
  have D : |a - x| ≤ 1000 * |slp c a x| := by
    cases c
    · simp only [Bool.false_eq_true, ite_false] at hc
      have l0 : 0 < x / a := div_pos x0 a0
      have l1 : x / a ≤ 1 := (div_le_one a0).2 hc
      have P : 19 / 100 * (1 - x / a) ^ 2 ≤ phi (x / a) := by
        by_cases h : x / a ≤ 1 / 2
        · have := phi_low l0 h
          have s : (1 - x / a) ^ 2 ≤ 1 := pow_le_one₀ (by linarith only [l1]) (by linarith only [l0])
          linarith only [this, s]
        · have := expT_ge (d := x / a - 1) (by linarith only [not_le.1 h]) (by linarith only [l1])
          rw [show 1 + (x / a - 1) = x / a by ring] at this
          have e : expT (x / a) = phi (x / a) := rfl
          rw [e] at this
          have s := mul_nonneg (sq_nonneg (x / a - 1)) (by linarith only [l1] : 0 ≤ 1 - x / a)
          have s2 := sq_nonneg (x / a - 1)
          rw [show (1 - x / a) ^ 2 = (x / a - 1) ^ 2 by ring]
          linarith only [this, s, s2]
      have k := mul_le_mul_of_nonneg_left P a0.le
      have e : a * (19 / 100 * (1 - x / a) ^ 2) * a = 19 / 100 * (a - x) ^ 2 := by field_simp
      have k2 := mul_le_mul_of_nonneg_right (k.trans W1) a0.le
      rw [e] at k2
      have k3 : (a - x) ^ 2 ≤ (66 * √a) ^ 2 := by rw [mul_pow, sq]; linarith only [k2, a0]
      have := abs_le_of_sq_le_sq k3 (by positivity)
      linarith only [this, G1, r0]
    · simp only [ite_true] at hc
      rcases hc.lt_or_eq with h | h
      · have := slpQ_ge a0 h
        rw [abs_sub_comm, abs_of_pos (by linarith only [h])]; linarith only [this, G0]
      · rw [h, sub_self, abs_zero]; positivity
  refine max_le (max_le (by linarith only [G0]) ?_) ?_
  · have := abs_sub (a - x) (slp c a x); linarith only [this, D, G0]
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have x1 : x ≤ a + 1000 * |slp c a x| := by have := (abs_le.1 D).1; linarith only [this]
    have k := pow_le_pow_left₀ (by positivity) G1 2
    rw [mul_pow, sq] at k
    have g7 : 7 / 100 ≤ |slp c a x| := by linarith only [G1, r1]
    have k2 := mul_le_mul_of_nonneg_right g7 G0
    rw [mul_pow]
    rw [← pow_two] at k2
    generalize |slp c a x| = G at *
    norm_num at k k2 ⊢
    linarith only [x1, k, k2, a1, G0]

/-- **The contract for `a ≥ 1`.** -/
theorem con_big (f : Bool) (K : Ker64) {a ph pl qh ql x : Binary64} {X : ℝ} (fa : Fin64 a) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 116) (fx : Fin64 x) (x0 : 1 / 2 ^ 1074 ≤ val x) (x2 : val x ≤ 2 ^ 122)
    (HV : if sideT a x = true then VOk qh ql (pqR true (val a) X) else VOk ph pl (pqR false (val a) X)) : ConAt f K GammaInc.F64.Data.T a ph pl qh ql X x := by
  have na : ¬ a < one := by rw [lt_iff fa one_val.1, one_val.2]; exact not_lt.2 a1
  have n40 : ¬ a < d64 4427038433705197568 := by rw [lt_iff fa c40.1, c40.2]; exact not_lt.2 (le_trans (by norm_num) a1)
  have a0 : 0 < val a := by linarith only [a1]
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have a2' : val a ≤ 2 ^ 498 := a2.trans (by norm_num)
  have x2' : val x ≤ 2 ^ 498 := x2.trans (by norm_num)
  have hS : sideT a x = decide (a < x) := by
    unfold sideT; rw [show (d64 4607182418800017408 : Binary64) = one from rfl]; simp only [na, decide_false, Bool.false_eq_true, ite_false]
  have HV' : VOk (if decide (a < x) = true then qh else ph) (if decide (a < x) = true then ql else pl) (pqR (decide (a < x)) (val a) X) := by
    rw [hS] at HV; revert HV; cases decide (a < x) <;> exact fun h => h
  clear HV
  unfold ConAt
  rw [hS, resT_big f K Cert.Rows.log_ok na]
  obtain ⟨off, ho, eo, fN, hN, n1, n2⟩ := sx_ok fx x0 x2
  rw [eo]
  generalize x * (if decide (x < d64 2535526590209589248) = true then d64 7309342195222315008 else d64 4607182418800017408) = xN at *
  rw [← hN] at n1 n2
  have hl : 1 / 2 ^ 1190 ≤ val x / val a := by
    rw [le_div_iff₀ a0]; exact (mul_le_mul_of_nonneg_left a2 (by positivity)).trans (le_trans (by norm_num) x0)
  obtain ⟨fi, hi⟩ := inv_ok fa a1
  have red := red_near fa fi fx fN a1 a2' hi xp x2' hN n1 n2 ho hl
  have hi' := GammaInc.inv_near fa a1 (a2'.trans (by norm_num)) hi
  obtain ⟨W1, HE⟩ := eAll_near f red hl
  have eA := fun h => eAll_abs f red hl h
  have eE : eF f a a (one / a) x xN (BitVec.ofNat 64 off) = eAll f a (one / a) x (redX (xN * (one / a)) xN) (cvt64F (redK (xN * (one / a)) - BitVec.ofNat 64 off)) (redI (xN * (one / a))).toNat := by
    unfold eF eAll; simp only [na, ite_false]
  change ENear _ _ (val a * phi (val x / val a)) at HE
  change val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a) at W1
  change val x ≤ val a / 2 → |_ - val a * phi (val x / val a)| ≤ 1 / 2 ^ 69 * val a + 1 / 2 ^ 67 * (val a * phi (val x / val a)) at eA
  rw [eE]
  clear red eE
  generalize one / a = ia at *
  generalize eAll f a ia x (redX (xN * ia) xN) (cvt64F (redK (xN * ia) - BitVec.ofNat 64 off)) (redI (xN * ia)).toNat = e at *
  obtain ⟨E, El⟩ := e
  dsimp only at *
  have hgt := lt_iff fa fx
  have W0 := mul_nonneg a0.le (phi_nonneg (div_pos xp a0))
  have L7 := lt_iff c760.1 HE.fE
  rw [c760.2] at L7
  have hc : if decide (a < x) = true then val a ≤ val x else val x ≤ val a := by
    by_cases g : a < x
    · simp only [g, decide_true, ite_true]; exact (hgt.1 g).le
    · simp only [g, decide_false, Bool.false_eq_true, ite_false]; exact not_lt.1 (hgt.not.1 g)
  by_cases h7 : d64 4649896246515859456 < E
  · -- a large exponent
    right
    simp only [h7, ite_true]
    have e7 := L7.1 h7
    have hh := abs_le.1 HE.hi
    have W7 : 759 ≤ val a * phi (val x / val a) := by
      by_contra h
      have h2 := mul_le_mul_of_nonneg_right (by norm_num : (101 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1 / 10000) W0
      linarith only [hh.2, h2, e7, not_le.1 h]
    have Wu : val a * phi (val x / val a) ≤ 2 ^ 128 := by
      have l := Real.log_le_log (by positivity) hl
      rw [one_div, Real.log_inv, Real.log_pow] at l
      push_cast at l
      have p : phi (val x / val a) ≤ val x / val a + 1190 := by unfold phi; linarith only [l, Real.log_two_lt_d9]
      have k := mul_le_mul_of_nonneg_left p a0.le
      rw [mul_add, mul_div_cancel₀ _ a0.ne'] at k
      norm_num at *; linarith only [k, x2, a2]
    have Pe : pqR (decide (a < x)) (val a) (val x) ≤ Real.exp (-(val a * phi (val x / val a))) := by
      by_cases g : a < x
      · rw [decide_eq_true g]; exact Q_le_exp a1 (hgt.1 g) (by linarith only [W7])
      · rw [decide_eq_false g]
        have hne : val x ≠ val a := fun e => by
          rw [e, div_self a0.ne'] at W7
          unfold phi at W7; rw [Real.log_one] at W7; norm_num at W7
        exact P_le_exp a1 xp (lt_of_le_of_ne (not_lt.1 (hgt.not.1 g)) hne) (by linarith only [W7])
    refine far_ok HV' a0 xp (by linarith only [Pe, Real.exp_pos (-(val a * phi (val x / val a)))]) W7 HE.fE (by linarith only [e7]) ?_
    have h2 := mul_le_mul_of_nonneg_right (by norm_num : (101 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1) W0
    norm_num at *; linarith only [hh.2, h2, Wu]
  have E7 : val E ≤ 760 := not_lt.1 (L7.not.1 h7)
  left
  simp only [h7, ite_false]
  obtain ⟨r5, hr⟩ := rowR_big x fa a1 a2'
  obtain ⟨m1, m2⟩ := midF_big fa fx a1 a2' xp x2'
  rw [restT_big f K Cert.Rows.er_ok (decide (a < x)) na n40 r5 (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])]
  generalize (rowR a x).toNat = r at *
  dsimp only
  have l1 : (2 : ℝ) ≤ loR r := by unfold loR; split_ifs <;> norm_num
  have FF : Fac (decide (a < x)) (val a) (val x) E El (pqBig f GammaInc.F64.Data.T r a ia x E El (decide (a < x)) (midF a a x)).1 (pqBig f GammaInc.F64.Data.T r a ia x E El (decide (a < x)) (midF a a x)).2 := by
    unfold pqBig
    cases hm : midF a a x
    · simp only [Bool.false_eq_true, ite_false]
      by_cases g : a < x
      · simp only [g, decide_true, ite_true]
        have g' := hgt.1 g
        have h4 : 4 * val a ≤ val x := (m2 hm).resolve_left fun h => by
          have := div_le_self a0.le (by linarith only [l1] : 1 ≤ loR r); linarith only [h, this, g']
        obtain ⟨fix, vix⟩ := inv_ok fx (by linarith only [a1, g'])
        exact frac_rows f r5 fa fi fx hi' fix vix (x2.trans (by norm_num)) ⟨hr, h4⟩ HE E7
      · simp only [g, decide_false, Bool.false_eq_true, ite_false]
        have g' := not_lt.1 (hgt.not.1 g)
        have h4 : val x ≤ val a / loR r := (m2 hm).resolve_right fun h => by linarith only [h, g', a0]
        exact ser_rows f r5 fa fi fx hi hi' xp hr h4 HE E7 (eA (h4.trans (div_le_div_of_nonneg_left a0.le (by norm_num) l1)))
    · simp only [ite_true]
      obtain ⟨h1, h2⟩ := m1 hm
      have fs : Fin64 (if decide (a < x) = true then one else d64 13830554455654793216) := by split_ifs; exacts [one_val.1, mone_val.1]
      have k := tem_rows f r5 (sg := if decide (a < x) = true then one else d64 13830554455654793216) fa fi fx fs hi' hr h1 h2 HE W1 E7
      by_cases g : a < x
      · simp only [g, decide_true, ite_true] at k ⊢; exact k.1 (hgt.1 g).le one_val.2
      · simp only [g, decide_false, Bool.false_eq_true, ite_false] at k ⊢; exact k.2 (not_lt.1 (hgt.not.1 g)) mone_val.2
  generalize pqBig f GammaInc.F64.Data.T r a ia x E El (decide (a < x)) (midF a a x) = m at *
  obtain ⟨p, q⟩ := m
  dsimp only at *
  have Wle := W_le' HE E7
  have eW : |val E + val El - val a * phi (val x / val a)| ≤ 1 / 2 ^ 51 := by
    refine HE.sum.trans ((mul_le_mul_of_nonneg_left Wle (by positivity)).trans (by norm_num))
  obtain ⟨g1, g2⟩ := slopeT_big f K r5 (decide (a < x)) fa fi hr hi' xp FF eW
  obtain ⟨-, -, -, M5⟩ := fh_near FF eW
  have S := scS_big (decide (a < x)) a1 xp hc (by linarith only [Wle]) M5
  have S1 : 1 / 2 ^ 800 ≤ |slp (decide (a < x)) (val a) (val x)| := by
    have := (scS_spec (a := val a) (G := slp (decide (a < x)) (val a) (val x)) xp).1
    have k := this.trans S
    norm_num at *; linarith only [k]
  obtain ⟨fE, fEl, fp, fq, hpq, P1, M, W, δ, ε, hF, M0, M1, w0, w1, hM, δ1, hE, ε1, hEl, tot⟩ := FF
  obtain ⟨vf, vfl, v0, v1, vl1, vl0, vp, hv⟩ := HV'
  exact logRT_good f Cert.Rows.log_ok fE fEl fp fq vf vfl hpq P1 v0 v1 vl1 vl0 hF M0 M1 w0 w1 hM δ1 hE ε1 hEl vp hv (by norm_num) S1 tot (.inr S) g1 g2

end Mathri.Special.GammaIncInv.F64
