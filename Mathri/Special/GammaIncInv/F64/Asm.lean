/-
**The binary64 inverses of `P` and `Q`** (`invT_spec`): the core on `[2^-460, 2^84)`, the scaled one below, the bisection near a large `a`, and the ends.
-/
module

public import Mathri.Special.GammaIncInv.F64.ConSm
public import Mathri.Special.GammaIncInv.Spec64
public import Mathri.Special.GammaInc.F64.Prog
import Mathri.Special.GammaIncInv.F64.Root
import Mathri.Special.GammaIncInv.F64.Ends
import Mathri.Special.GammaIncInv.F64.Word
import Mathri.Special.GammaIncInv.Exist
import Mathri.F64.ModeDD
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F64
open Mathri.Special.Beta (Pos64)

set_option exponentiation.threshold 2000

/-! ## The given pair -/

private theorem vok_self {v z : Binary64} (fv : Fin64 v) (v0 : 1 / 2 ^ 1074 ≤ val v) (v1 : val v ≤ 1) (hz : Fin64 z ∧ val z = 0) : VOk v z (val v) := by
  have p : 0 < val v := lt_of_lt_of_le (by positivity) v0
  exact ⟨fv, hz.1, v0, by linarith only [v1], by rw [hz.2, abs_zero]; positivity, fun _ => hz.2, p, by rw [hz.2, add_zero, div_self p.ne', Real.log_one, abs_zero]; positivity⟩

/-- `1 - v` as a pair is exact. -/
theorem pair_ok {v : Binary64} (fv : Fin64 v) (v0 : 0 < val v) (v1 : val v ≤ 1 - 1 / 2 ^ 53) :
    VOk (one - v) ((one - (one - v)) - v) (1 - val v) ∧ val (one - v) + val ((one - (one - v)) - v) = 1 - val v := by
  obtain ⟨f1, e1⟩ := one_val
  have n : ∀ {z : ℝ}, |z| ≤ 4 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  have n0 : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
  have fo : Fin64 (one - v) := sub_fin f1 fv (n (by rw [e1, abs_le]; constructor <;> linarith only [v0, v1, n0]))
  have vo : val (one - v) = Model.roundAt fmt (1 - val v) := by rw [sub_val fo, e1]
  have R0 : 0 < 1 - val v := by linarith only [v1, n0]
  have es : |Model.roundAt fmt (1 - val v) - (1 - val v)| ≤ 1001 / 1000 / 2 ^ 53 * (1 - val v) := by
    have := rerr (1 - val v)
    rw [abs_of_pos R0] at this
    norm_num at v1 this ⊢; linarith only [this, v1]
  have es' := abs_le.1 es
  have g1 : OnGrid (1 - val (one - v)) := by
    have := f2s_first_onGrid (s := 1) (t := -val v) .nearest (by simpa using onGrid_int 1 (by norm_num)) (onGrid_neg (onGrid_val fv))
      (by rw [abs_neg, abs_of_pos v0, abs_one]; linarith only [v1, n0]) (by rw [abs_one]; norm_num)
    rw [vo]; exact this
  have ob : |1 - val (one - v)| ≤ 2 := by
    rw [vo, abs_le]; norm_num at es' ⊢; constructor <;> linarith only [es'.1, es'.2, v0, v1]
  have f2 : Fin64 (one - (one - v)) := sub_fin f1 fo (n (by rw [e1]; linarith only [ob]))
  have v2 : val (one - (one - v)) = 1 - val (one - v) := by rw [sub_exact f2 (by rw [e1]; exact g1), e1]
  have g2 : OnGrid (1 - val (one - v) - val v) := by
    obtain ⟨-, h2, h3, h4⟩ := t2s_spec f1 (neg_fin fv) (by rw [e1]; norm_num) (by rw [val_neg fv, abs_neg, abs_of_pos v0]; exact le_trans (by linarith only [v1, n0]) (by norm_num : (1 : ℝ) ≤ 2 ^ 900))
    rw [val_neg fv, e1, ← sub_eq_add_neg] at h3 h4
    rw [h3] at h4
    rw [vo, show 1 - Model.roundAt fmt (1 - val v) - val v = val (t2s one (-v)).2 by linarith only [h4]]
    exact onGrid_val h2
  have f3 : Fin64 ((one - (one - v)) - v) := sub_fin f2 fv (n (by
    rw [v2]; have := abs_le.1 ob; rw [abs_le]; constructor <;> linarith only [this.1, this.2, v0, v1, n0]))
  have v3 : val ((one - (one - v)) - v) = 1 - val (one - v) - val v := by rw [sub_exact f3 (by rw [v2]; exact g2), v2]
  have s : val (one - v) + val ((one - (one - v)) - v) = 1 - val v := by rw [v3]; ring
  have o1 : 99 / 100 * (1 - val v) ≤ val (one - v) := by rw [vo]; norm_num at es'; linarith only [es'.1, R0]
  have o2 : 1 / 2 ^ 60 ≤ val (one - v) := by norm_num at v1 ⊢; linarith only [o1, v1]
  refine ⟨⟨fo, f3, le_trans (by norm_num) o2, ?_, ?_, fun h => absurd h (not_lt.2 (le_trans (by norm_num) o2)), R0, ?_⟩, s⟩
  · rw [vo]; norm_num at es' ⊢; linarith only [es'.2, v0]
  · rw [v3, vo, show 1 - Model.roundAt fmt (1 - val v) - val v = -(Model.roundAt fmt (1 - val v) - (1 - val v)) by ring, abs_neg]
    refine es.trans ?_
    norm_num at es' ⊢; linarith only [es'.1, R0]
  · rw [s, div_self R0.ne', Real.log_one, abs_zero]; positivity

/-! ## The core -/

/-- `mainT` for `2^-460 ≤ a ≤ 2^90`. -/
theorem main_ok (f : Bool) {K : Ker64} (hK : ChKerGood K) {a ph pl qh ql : Binary64} {X : ℝ} (fa : Fin64 a) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 2 ^ 90) (X0 : 0 < X) (X1 : X ≤ 2 ^ 122)
    (HQ : VOk qh ql (igammac (val a) X)) (HP : 1 / 2 ^ 40 ≤ val a → VOk ph pl (igamma (val a) X) ∧ val ph + val pl = igamma (val a) X) :
    Close64 (mainT f K GammaInc.F64.Data.T a ph pl qh ql) X 2 := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have hc : wordVal cap = 2 ^ 122 := by unfold wordVal cap wordAbs; norm_num
  refine mainT_ok fa ap a1 X0 (by rw [hc]; exact X1) (fun {x} _ x0 => slp_le _ ap x0) fun w h1 h2 => ?_
  obtain ⟨fx, vx⟩ := word_num h2
  have x0 : 1 / 2 ^ 1074 ≤ val (ExecFloat.Binary.ofNatBits w.toNat : Binary64) := by
    refine val_min ⟨fx, ?_⟩; rw [vx]; exact wordVal_pos (by omega)
  have x2 : val (ExecFloat.Binary.ofNatBits w.toNat : Binary64) ≤ 2 ^ 122 := by rw [vx, ← hc]; exact wordVal_le h2
  rcases lt_or_ge (val a) 1 with h | h
  · exact con_small f hK fa a0 h fx x0 x2 X0 (fun _ => HQ) fun _ k => HP k
  · refine con_big f K fa h (a1.trans (by norm_num)) fx x0 x2 ?_
    split_ifs
    · exact HQ
    · exact (HP (le_trans (by norm_num) h)).1

private theorem sc_val {w : ℕ} {k : ℕ} (h : decodes w (2 ^ k) = true) : Fin64 (d64 w) ∧ val (d64 w) = 2 ^ k := by
  have := of_decodes h; push_cast at this; exact this

private theorem half_val : Fin64 (d64 4602678819172646912) ∧ val (d64 4602678819172646912) = 1 / 2 := by
  have := of_decodes (w := 4602678819172646912) (q := 1 / 2) (by decide +kernel); push_cast at this; exact this

private theorem t460 : Fin64 (d64 2535526590209589248) ∧ val (d64 2535526590209589248) = 1 / 2 ^ 460 := by
  have := of_decodes (w := 2535526590209589248) (q := 1 / 2 ^ 460) (by decide +kernel); push_cast at this; exact this

private theorem t770 : Fin64 (d64 1139410705724735488) ∧ val (d64 1139410705724735488) = 1 / 2 ^ 770 := by
  have := of_decodes (w := 1139410705724735488) (q := 1 / 2 ^ 770) (by decide +kernel); push_cast at this; exact this

/-- A product with a power of two is exact upwards. -/
private theorem up_ok {x c : Binary64} {k : ℕ} (fx : Fin64 x) (hc : Fin64 c ∧ val c = 2 ^ k) (k2 : k ≤ 620) (h : |val x| ≤ 1) : Fin64 (x * c) ∧ val (x * c) = val x * 2 ^ k := by
  have g : OnGrid (val x * 2 ^ k) := by
    obtain ⟨m, e, h1, h2, h3⟩ := onGrid_val fx
    exact ⟨m, e + k, by rw [h1, zpow_add₀ two_ne_zero, zpow_natCast]; ring, h2, by omega⟩
  have b : |val x * val c| ≤ 2 ^ (1023 : ℤ) := by
    rw [hc.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
    have := mul_le_mul h (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) k2) (by positivity) zero_le_one
    exact this.trans (by norm_num)
  have f := mul_fin fx hc.1 b
  exact ⟨f, by rw [mul_exact f (by rw [hc.2]; exact g), hc.2]⟩

/-- Results within 4 ulp of one number below `2^-1074` are so for any other. -/
private theorem close_small {r : Binary64} {X Y : ℝ} (X0 : 0 < X) (X1 : X < 1 / 2 ^ 1074) (Y0 : 0 < Y) (Y1 : Y < 1 / 2 ^ 1074) (h : Close64 r Y 2) : Close64 r X 2 := by
  have U : ∀ {z : ℝ}, 0 < z → z < 1 / 2 ^ 1074 → ulp z = 1 / 2 ^ 1074 := fun {z} z0 z1 => by
    obtain ⟨c, c1, c2, -⟩ := ulp_spec z
    refine le_antisymm ?_ ?_
    · have := ulp_le_of_lt (v := z) (E := -1021) z0.ne' (by norm_num) (by rw [abs_of_pos z0]; exact z1.trans (by norm_num))
      exact this.trans (le_of_eq (by norm_num))
    · rw [c2]; exact le_trans (le_of_eq (by norm_num)) (zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) c1)
  rcases h with ⟨f, h⟩ | ⟨-, h⟩
  · refine .inl ⟨f, ?_⟩
    rw [U Y0 Y1] at h
    rw [U X0 X1]
    obtain ⟨m, e, h1, -, h3⟩ := onGrid_val f
    have e' : val r = ((m * 2 ^ (e + 1074).toNat : ℤ) : ℝ) * (1 / 2 ^ 1074) := by
      rw [h1]; push_cast
      rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), one_div, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ two_ne_zero]
      congr 2; push_cast; ring
    generalize m * 2 ^ (e + 1074).toNat = n at e'
    rw [e', show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at h ⊢
    have u0 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
    generalize (1 : ℝ) / 2 ^ 1074 = u at *
    have h := abs_le.1 h
    have l1 : n < 5 := by
      have : (n : ℝ) < 5 := lt_of_mul_lt_mul_right (by linarith only [h.2, Y1]) u0.le
      exact_mod_cast this
    have l2 : -4 < n := by
      have : (-4 : ℝ) < n := lt_of_mul_lt_mul_right (by linarith only [h.1, Y0]) u0.le
      exact_mod_cast this
    have k1 : (n : ℝ) ≤ 4 := by exact_mod_cast (by omega : n ≤ 4)
    have k2 : (-3 : ℝ) ≤ n := by exact_mod_cast (by omega : -3 ≤ n)
    have k1 := mul_le_mul_of_nonneg_right k1 u0.le
    have k2 := mul_le_mul_of_nonneg_right k2 u0.le
    exact abs_le.2 ⟨by linarith only [k2, X1], by linarith only [k1, X0]⟩
  · exfalso
    rw [U Y0 Y1, abs_of_pos Y0] at h
    have m : (4 : ℝ) ≤ max64 := by rw [max64_def]; norm_num
    have n : (1 : ℝ) / 2 ^ 1074 * 2 ^ (2 : ℤ) + 1 / 2 ^ 1074 ≤ 1 := by norm_num
    linarith only [h, m, Y1, n]

private theorem pairs_eq (v : Binary64) (s : Bool) : pairsT v s = (if s = true then one - v else v, if s = true then (one - (one - v)) - v else d64 0, if s = true then v else one - v,
    if s = true then d64 0 else (one - (one - v)) - v, ()) := rfl

private theorem c1 : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := by
  have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); push_cast at this; exact this

private theorem mul_one_ok {a : Binary64} (fa : Fin64 a) (h : |val a| ≤ 2 ^ (1023 : ℤ)) : Fin64 (a * d64 4607182418800017408) ∧ val (a * d64 4607182418800017408) = val a := by
  have f := mul_fin fa c1.1 (by rw [c1.2, mul_one]; exact h)
  exact ⟨f, by rw [mul_exact f (by rw [c1.2, mul_one]; exact onGrid_val fa), c1.2, mul_one]⟩

private theorem bnd_to {α β : Type} {x x' : α} {g : α → β} {y : β} (h : x = x') (k : g x' = y) : GammaInc.F64.bnd x g = y := by subst h; exact k

private theorem cw_dec (c : Bool) : decide (cw32 c = 1#32) = c := by cases c <;> decide

/-- `coreT` where `a` is scaled. -/
private theorem coreT_sc (f : Bool) (K : Ker64) (T : Tabs) (c : Bool) {a v F w : Binary64} (s : a < d64 2535526590209589248)
    (eF : (if decide (a < d64 1139410705724735488) = true then d64 7399414187769724928 else d64 6003298303284871168) = F)
    (ew : (if c = true then if decide (v * F < d64 4602678819172646912) = true then v * F else d64 4602678819172646912 else d64 4602678819172646912) = w) :
    coreT f K T a v (cw32 c) = mainT f K T (a * F) (pairsT w true).1 (pairsT w true).2.1 (pairsT w true).2.2.1 (pairsT w true).2.2.2.1 := by
  delta coreT
  refine bnd_to (decide_eq_true s) (bnd_to eF (bnd_to (ite_eq_left rfl) (bnd_to rfl (bnd_to (cw_dec c) (bnd_to rfl (bnd_to rfl (bnd_to ew (bnd_to (ite_eq_left rfl) (bnd_to (x' := true) ?_ ?_)))))))))
  · rw [ite_eq_left rfl]; decide
  · exact bnd_to rfl (bnd_to rfl (bnd_to rfl (bnd_to rfl rfl)))

/-- `coreT` where it is not. -/
private theorem coreT_pl (f : Bool) (K : Ker64) (T : Tabs) (c : Bool) {a v : Binary64} (s : ¬ a < d64 2535526590209589248) :
    coreT f K T a v (cw32 c) = mainT f K T (a * d64 4607182418800017408) (pairsT v c).1 (pairsT v c).2.1 (pairsT v c).2.2.1 (pairsT v c).2.2.2.1 := by
  delta coreT
  refine bnd_to (decide_eq_false s) (bnd_to rfl (bnd_to (ite_eq_right Bool.false_ne_true) (bnd_to rfl (bnd_to rfl (bnd_to rfl (bnd_to rfl (bnd_to rfl (bnd_to (ite_eq_right Bool.false_ne_true) (bnd_to (x' := c) ?_ ?_)))))))))
  · rw [ite_eq_right Bool.false_ne_true]; exact cw_dec c
  · exact bnd_to rfl (bnd_to rfl (bnd_to rfl (bnd_to rfl rfl)))

/-- **The core.** -/
theorem coreT_ok (f : Bool) {K : Ker64} (hK : ChKerGood K) (c : Bool) {a v : Binary64} (ha : Pos64 a) (a2 : val a ≤ 2 ^ 90) (hv : Pos64 v) (v1 : val v ≤ 1 - 1 / 2 ^ 53) {X : ℝ} (X0 : 0 < X)
    (hX : pqR c (val a) X = val v) : Close64 (coreT f K GammaInc.F64.Data.T a v (cw32 c)) X 2 := by
  have a0 := ha.2
  have v0 := val_min hv
  have n0 : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
  have n1 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 53 := by norm_num
  have Qv : igammac (val a) X = if c = true then val v else 1 - val v := by
    cases c
    · change igamma (val a) X = val v at hX; unfold igammac; rw [hX]; rfl
    · exact hX
  have Q0 : 1 / 2 ^ 1074 ≤ igammac (val a) X := by rw [Qv]; split_ifs <;> linarith only [v0, v1, n1]
  have X2 := root_le a0 X0 Q0
  have L := lt_iff ha.1 t460.1
  rw [t460.2] at L
  by_cases s : a < d64 2535526590209589248
  · -- the scaled one
    have s' := L.1 s
    obtain ⟨k, F, hF, k1, k2, eF, lo, hi⟩ : ∃ (k : ℕ) (F : Binary64), (Fin64 F ∧ val F = 2 ^ k) ∧ 310 ≤ k ∧ k ≤ 620 ∧
        (if decide (a < d64 1139410705724735488) = true then d64 7399414187769724928 else d64 6003298303284871168) = F ∧ 1 / 2 ^ 460 ≤ val a * 2 ^ k ∧ val a * 2 ^ k ≤ 1 / 2 ^ 150 := by
      have L' := lt_iff ha.1 t770.1
      rw [t770.2] at L'
      by_cases h : a < d64 1139410705724735488
      · refine ⟨620, d64 7399414187769724928, sc_val (by decide +kernel), by norm_num, le_rfl, ite_eq_left (decide_eq_true h), ?_, ?_⟩
        · exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right (val_min ha) (by positivity))
        · exact (mul_le_mul_of_nonneg_right (L'.1 h).le (by positivity)).trans (by norm_num)
      · refine ⟨310, d64 6003298303284871168, sc_val (by decide +kernel), le_rfl, by norm_num, ite_eq_right (by rwa [decide_eq_true_iff]), ?_, ?_⟩
        · exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right (not_lt.1 (L'.not.1 h)) (by positivity))
        · exact (mul_le_mul_of_nonneg_right s'.le (by positivity)).trans (by norm_num)
    have P : (0 : ℝ) < 2 ^ k := by positivity
    have P1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    obtain ⟨fa1, ea1⟩ := up_ok ha.1 hF k2 (by rw [abs_of_pos a0]; exact s'.le.trans (by norm_num))
    obtain ⟨fs, es⟩ := up_ok hv.1 hF k2 (by rw [abs_of_pos hv.2]; linarith only [v1, n0])
    obtain ⟨hf, eh⟩ := half_val
    have Lv := lt_iff fs hf
    rw [eh, es] at Lv
    -- the value sought
    obtain ⟨w, ew, fw, w0, w1, hw⟩ : ∃ w : Binary64, (if c = true then if decide (v * F < d64 4602678819172646912) = true then v * F else d64 4602678819172646912 else d64 4602678819172646912) = w ∧
        Fin64 w ∧ 1 / 2 ^ 1074 ≤ val w ∧ val w ≤ 1 / 2 ∧
        (igammac (val a) X * (val a * 2 ^ k) = val w * val a ∨ (val w = 1 / 2 ∧ 746 * val a < igammac (val a) X)) := by
      cases c
      · refine ⟨d64 4602678819172646912, rfl, hf, by rw [eh]; norm_num, eh.le, .inr ⟨eh, ?_⟩⟩
        rw [Qv]; simp only [Bool.false_eq_true, ite_false]
        norm_num at s' v1 ⊢; linarith only [s', v1]
      · simp only [ite_true] at Qv ⊢
        by_cases h : v * F < d64 4602678819172646912
        · refine ⟨_, ite_eq_left (decide_eq_true h), fs, ?_, by rw [es]; exact (Lv.1 h).le, .inl (by rw [Qv, es]; ring)⟩
          rw [es]; exact v0.trans (le_mul_of_one_le_right hv.2.le P1)
        · refine ⟨_, ite_eq_right (by rwa [decide_eq_true_iff]), hf, by rw [eh]; norm_num, eh.le, .inr ⟨eh, ?_⟩⟩
          have h := not_lt.1 (Lv.not.1 h)
          rw [Qv]
          refine lt_of_mul_lt_mul_right ?_ P.le
          have n : (746 : ℝ) * (1 / 2 ^ 150) < 1 / 2 := by norm_num
          linarith only [hi, h, n]
    rw [coreT_sc f K _ c s eF ew]
    change Close64 (mainT f K GammaInc.F64.Data.T (a * F) (one - w) ((one - (one - w)) - w) w (d64 0)) X 2
    have wp : 0 < val w := lt_of_lt_of_le (by positivity) w0
    have a150 : val a ≤ 1 / 2 ^ 150 := s'.le.trans (by norm_num)
    obtain ⟨Y, Y0, Y1, Yd, YX⟩ := tiny_root a0 a150 (lt_of_lt_of_le (by positivity) lo) hi X0 Q0 wp w1 hw
    have V := vok_self (z := d64 0) fw w0 (w1.trans (by norm_num)) zero_val
    have M : Close64 (mainT f K GammaInc.F64.Data.T (a * F) (one - w) ((one - (one - w)) - w) w (d64 0)) Y 2 := by
      refine main_ok f hK fa1 (by rw [ea1]; exact lo) (by rw [ea1]; exact hi.trans (by norm_num)) Y0 Y1 ?_ fun h => ?_
      · rw [ea1]
        exact ⟨V.fh, V.fl, V.v0, V.v1, V.l1, V.l0, igammac_pos (lt_of_lt_of_le (by positivity) lo) Y0.le, by rw [zero_val.2, add_zero]; exact Yd⟩
      · rw [ea1] at h; exact absurd (h.trans hi) (by norm_num)
    rcases YX with rfl | ⟨h1, h2⟩
    · exact M
    · exact close_small X0 h1 Y0 h2 M
  · -- as it is
    have s' := not_lt.1 (L.not.1 s)
    obtain ⟨fa1, ea1⟩ := mul_one_ok ha.1 (by rw [abs_of_pos a0]; exact a2.trans (by norm_num))
    rw [coreT_pl f K _ c s, pairs_eq]
    have V := vok_self (z := d64 0) hv.1 v0 (by linarith only [v1, n0]) zero_val
    obtain ⟨W, We⟩ := pair_ok hv.1 hv.2 v1
    refine main_ok f hK fa1 (by rw [ea1]; exact s') (by rw [ea1]; exact a2) X0 (by norm_num at a2 ⊢; linarith only [X2, a2]) ?_ fun _ => ?_
    · rw [ea1, Qv]; cases c
      · exact W
      · exact V
    · rw [ea1, show igamma (val a) X = 1 - igammac (val a) X by unfold igammac; ring, Qv]; cases c
      · simp only [Bool.false_eq_true, ite_false, sub_sub_cancel]; exact ⟨V, by rw [zero_val.2, add_zero]⟩
      · exact ⟨W, We⟩

/-! ## Large `a` -/

private theorem c52 : ((2 ^ 52 : ℕ) : ℝ) = 4503599627370496 := by norm_num
private theorem c17 : ((0x20000 : ℕ) : ℝ) = 131072 := by norm_num
private theorem w1 {r : ℝ} (h : r ≤ 4503599627370496) : 4503599627370496 + (r - 131072) ≤ (4503599627370496 + r) * (1 - 1 / 2 ^ 36) := by norm_num; linarith only [h]
private theorem w2 {r : ℝ} (h : 0 ≤ r) : 4503599627370496 + (4503599627370496 + r - 131072) ≤ (4503599627370496 + r) * (1 - 1 / 2 ^ 36) * 2 := by norm_num; linarith only [h]
private theorem w3 {r : ℝ} (h : r ≤ 4503599627370496) : (4503599627370496 + r) * (1 + 1 / 2 ^ 36) ≤ 4503599627370496 + (r + 131072) := by norm_num; linarith only [h]
private theorem w4 {r : ℝ} (k : 4503599627370496 ≤ r + 131072) :
    (4503599627370496 + r) * (1 + 1 / 2 ^ 36) ≤ (4503599627370496 + (r + 131072 - 4503599627370496)) * 2 := by norm_num; linarith only [k]

/-- `2^17` words on, a number is `2^-36` of it away at least. -/
private theorem word_far {n : ℕ} (h1 : 2 ^ 53 ≤ n) : wordVal (n - 0x20000) ≤ wordVal n * (1 - 1 / 2 ^ 36) ∧ wordVal n * (1 + 1 / 2 ^ 36) ≤ wordVal (n + 0x20000) := by
  have hr := Nat.mod_lt n (by norm_num : 0 < 2 ^ 52)
  have hn := Nat.div_add_mod n (2 ^ 52)
  have hq : 2 ≤ n / 2 ^ 52 := by omega
  unfold wordVal
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold wordAbs
  generalize hR : n % 2 ^ 52 = r at *
  generalize hE : n / 2 ^ 52 = q at *
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have r1 : (r : ℝ) ≤ 4503599627370496 := by rw [← c52]; exact Nat.cast_le.2 hr.le
  have z : (2 : ℝ) ^ ((q : ℤ) - 1075) = 2 * 2 ^ (((q - 1 : ℕ) : ℤ) - 1075) := by
    rw [← zpow_one_add₀ two_ne_zero]; congr 1; omega
  have z' : (2 : ℝ) ^ (((q + 1 : ℕ) : ℤ) - 1075) = 2 * 2 ^ ((q : ℤ) - 1075) := by
    rw [← zpow_one_add₀ two_ne_zero]; congr 1; push_cast; ring
  constructor
  · by_cases h : 0x20000 ≤ r
    · rw [show (n - 0x20000) % 2 ^ 52 = r - 0x20000 by omega, show (n - 0x20000) / 2 ^ 52 = q by omega, mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub h, c52, c17]; exact w1 r1
    · rw [show (n - 0x20000) % 2 ^ 52 = 2 ^ 52 + r - 0x20000 by omega, show (n - 0x20000) / 2 ^ 52 = q - 1 by omega, z, mul_right_comm, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Nat.cast_add, Nat.cast_sub (by omega : 0x20000 ≤ 2 ^ 52 + r), Nat.cast_add, c52, c17]; exact w2 r0
  · by_cases h : r + 0x20000 < 2 ^ 52
    · rw [show (n + 0x20000) % 2 ^ 52 = r + 0x20000 by omega, show (n + 0x20000) / 2 ^ 52 = q by omega, mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, c52, c17]; exact w3 r1
    · rw [show (n + 0x20000) % 2 ^ 52 = r + 0x20000 - 2 ^ 52 by omega, show (n + 0x20000) / 2 ^ 52 = q + 1 by omega, z', mul_right_comm, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have k : ((2 ^ 52 : ℕ) : ℝ) ≤ ((r + 0x20000 : ℕ) : ℝ) := Nat.cast_le.2 (not_lt.1 h)
      rw [Nat.cast_add, c52, c17] at k
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (not_lt.1 h), Nat.cast_add, c52, c17]; exact w4 k

attribute [local irreducible] bsF resT

/-- **The bisection near a large `a`.** -/
theorem bisLT_ok (f : Bool) (K : Ker64) (c : Bool) {a v : Binary64} (ha : Pos64 a) (w1 : 0x4530000000000000 ≤ ExecFloat.Binary.toNatBits a) (w2 : ExecFloat.Binary.toNatBits a < 0x4710000000000000)
    (a1 : 2 ^ 84 ≤ val a) (a2 : val a ≤ 2 ^ 114) (hv : Pos64 v) (v1 : val v ≤ 1 - 1 / 2 ^ 53) {X : ℝ} (X0 : 0 < X) (hX : pqR c (val a) X = val v) (hP : 1 / 2 ^ 1074 ≤ igamma (val a) X)
    (hQ : 1 / 2 ^ 1074 ≤ igammac (val a) X) :
    Close64 (bisLT f K GammaInc.F64.Data.T a (pairsT v c).1 (pairsT v c).2.1 (pairsT v c).2.2.1 (pairsT v c).2.2.2.1) X 2 := by
  have a0 := ha.2
  have n0 : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
  have a11 : 1 ≤ val a := le_trans (by norm_num) a1
  have V := vok_self (z := d64 0) hv.1 (val_min hv) (by linarith only [v1, n0]) zero_val
  obtain ⟨W, We⟩ := pair_ok hv.1 hv.2 v1
  rw [pairs_eq]
  have HV : ∀ s : Bool, if s = true then VOk (if c = true then v else one - v) (if c = true then d64 0 else (one - (one - v)) - v) (pqR true (val a) X)
      else VOk (if c = true then one - v else v) (if c = true then (one - (one - v)) - v else d64 0) (pqR false (val a) X) := fun s => by
    have e : igammac (val a) X = 1 - igamma (val a) X := rfl
    cases c
    · change igamma (val a) X = val v at hX
      cases s
      · change VOk v (d64 0) (igamma (val a) X); rw [hX]; exact V
      · change VOk (one - v) ((one - (one - v)) - v) (igammac (val a) X); rw [e, hX]; exact W
    · change igammac (val a) X = val v at hX
      cases s
      · change VOk (one - v) ((one - (one - v)) - v) (igamma (val a) X); rw [show igamma (val a) X = 1 - val v by linarith only [hX, e]]; exact W
      · change VOk v (d64 0) (igammac (val a) X); rw [hX]; exact V
  dsimp only at HV ⊢
  generalize (if c = true then one - v else v) = ph at *
  generalize (if c = true then (one - (one - v)) - v else d64 0) = pl at *
  generalize (if c = true then v else one - v) = qh at *
  generalize (if c = true then d64 0 else (one - (one - v)) - v) = ql at *
  have hc : wordVal cap = 2 ^ 122 := by unfold wordVal cap wordAbs; norm_num
  obtain ⟨r1, r2⟩ := root_near (δ := 1 / 2 ^ 36) a11 X0 (by positivity) (by norm_num) (by norm_num at a1 ⊢; linarith only [a1]) hP hQ
  have X1 : X ≤ wordVal cap := by rw [hc]; norm_num at a2 r2 ⊢; linarith only [r2, a2]
  have C := belT_cmp (f := f) (K := K) (T := GammaInc.F64.Data.T) (a := a) (ph := ph) (pl := pl) (qh := qh) (ql := ql) a0 X0 (lo := 1) le_rfl fun w h1 h2 => by
    obtain ⟨fx, vx⟩ := word_num h2
    refine con_big f K ha.1 a11 (a2.trans (by norm_num)) fx (val_min ⟨fx, by rw [vx]; exact wordVal_pos (by omega)⟩) (by rw [vx, ← hc]; exact wordVal_le h2) (HV _)
  have va : val a = wordVal (ExecFloat.Binary.toNatBits a) := val_eq_wordVal ha.1 (by omega)
  obtain ⟨b1, b2⟩ := word_far (n := ExecFloat.Binary.toNatBits a) (by omega)
  rw [← va] at b1 b2
  have en : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) - 0x20000#64).toNat = ExecFloat.Binary.toNatBits a - 0x20000 := by
    have := toNatBits_lt64 a
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  unfold bisLT GammaInc.F64.bnd
  generalize ExecFloat.Binary.toNatBits a = n at *
  have I0 : Inv X (BitVec.ofNat 64 n - 0x20000#64).toNat (2 ^ (17 + 1)) := by
    rw [en]
    refine ⟨by omega, by unfold cap; omega, ?_, ?_⟩
    · have := wordVal_nonneg (n - 0x20000)
      have := mul_nonneg this (by positivity : (0 : ℝ) ≤ 29 / 10 / 2 ^ 53)
      linarith only [this, b1, r1]
    · rw [show n - 0x20000 + 2 ^ (17 + 1) = n + 0x20000 by omega]
      have := mul_nonneg (wordVal_nonneg (n + 0x20000)) (by positivity : (0 : ℝ) ≤ 29 / 10 / 2 ^ 53)
      linarith only [this, b2, r2]
  obtain ⟨l1, I1⟩ := bsF_ok X1 C 4 (k := 0x20000#64) (i := 17) (by omega) (by norm_num) (by norm_num) (by rfl) I0
  dsimp only at l1 I1 ⊢
  obtain ⟨-, I2⟩ := bsF_ok X1 C 1 (k := 2#64) (i := 1) l1 (by norm_num) (by norm_num) (by rfl) I1
  exact close_word I2

/-- `a` itself, from `2^114`. -/
theorem self_ok {a : Binary64} (fa : Fin64 a) (a1 : 2 ^ 114 ≤ val a) {X : ℝ} (X0 : 0 < X) (hP : 1 / 2 ^ 1074 ≤ igamma (val a) X) (hQ : 1 / 2 ^ 1074 ≤ igammac (val a) X) : Close64 a X 2 := by
  obtain ⟨r1, r2⟩ := root_near (δ := 3 / 2 / 2 ^ 52) (le_trans (by norm_num) a1) X0 (by positivity) (by norm_num) (by norm_num at a1 ⊢; linarith only [a1]) hP hQ
  have ug := ulp_ge X
  rw [abs_of_pos X0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at ug
  refine .inl ⟨fa, ?_⟩
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num, abs_le]
  norm_num at r1 r2 ug a1 ⊢
  constructor <;> linarith only [r1, r2, ug, a1]

/-! ## All of it -/

/-- **`gamma_p_inv` (`c = false`) and `gamma_q_inv` within 4 ulp.** -/
theorem invT_spec (f : Bool) {K : Ker64} (hK : ChKerGood K) (c : Bool) : Spec64 c (fun a v => invT f K GammaInc.F64.Data.T a v (cw32 c)) 2 := by
  refine ⟨fun a v ha hv h1 => ?_, invT_ends f K _ c⟩
  obtain ⟨X, X0, hX, hu⟩ := exists_pqR c ha.2 hv.2 h1
  refine ⟨X, X0, hu, ?_⟩
  have pv := word_pos hv.1 hv.2
  have hw : ExecFloat.Binary.toNatBits v < 0x3ff0000000000000 := by
    by_contra h
    have := (wT (w := 0x3ff0000000000000) (q := 1) (by decide +kernel) (by norm_num) hv).2.1 (not_lt.1 h)
    push_cast at this; exact absurd h1 (not_lt.2 this)
  have v1 : val v ≤ 1 - 1 / 2 ^ 53 := by
    have := (wT (w := 0x3fefffffffffffff) (q := 1 - 1 / 2 ^ 53) (by decide +kernel) (by norm_num) hv).2.2 (by omega)
    push_cast at this; exact this
  have v0 := val_min hv
  have n1 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 53 := by norm_num
  have hPQ : 1 / 2 ^ 1074 ≤ igamma (val a) X ∧ 1 / 2 ^ 1074 ≤ igammac (val a) X := by
    have e : igammac (val a) X = 1 - igamma (val a) X := rfl
    cases c
    · change igamma (val a) X = val v at hX; constructor <;> linarith only [e, hX, v0, v1, n1]
    · change igammac (val a) X = val v at hX; constructor <;> linarith only [e, hX, v0, v1, n1]
  have A := wT (w := 0x4530000000000000) (q := 2 ^ 84) (by decide +kernel) (by norm_num) ha
  have B := wT (w := 0x4710000000000000) (q := 2 ^ 114) (by decide +kernel) (by norm_num) ha
  push_cast at A B
  dsimp only
  rw [invT_mid f K _ c ha pv.1 hw]
  split_ifs with g1 g2
  · exact coreT_ok f hK c ha ((A.1 g1).le.trans (by norm_num)) hv v1 X0 hX
  · exact bisLT_ok f K c ha (not_lt.1 g1) g2 (A.2.1 (not_lt.1 g1)) (B.1 g2).le hv v1 X0 hX hPQ.1 hPQ.2
  · exact self_ok ha.1 (B.2.1 (not_lt.1 g2)) X0 hPQ.1 hPQ.2

end Mathri.Special.GammaIncInv.F64
