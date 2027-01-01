/-
TwoSum in any rounding mode (`t2sM_spec`), for the sums of `Mathri.Special.Digamma.F64.AnyMode.Fn`: the second value is the
error of the sum but for `2^-98` of the summands. `s - (s - a)` is exact in every mode (`diff_grid`).
-/
module

public import Mathri.Special.Digamma.F64.AnyMode.Fn
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Special.Digamma.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem sterb {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v) (h1 : u ≤ 2 * v) (h2 : v ≤ 2 * u) : OnGrid (u - v) := by
  rw [← sterbenz hu hv h1 h2]; exact onGrid_roundAt _

/-- For `b > 0` and `|a| < b`. -/
private theorem diff_pos (m : Mode) {a b : ℝ} (ga : OnGrid a) (gb : OnGrid b) (h0 : 1 / 2 ^ 900 ≤ b) (hab : |a| ≤ b) :
    OnGrid (Model.roundAt fmt (a + b) m - Model.roundAt fmt (Model.roundAt fmt (a + b) m - a) m) := by
  obtain ⟨a1, a2⟩ := abs_le.1 hab
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) h0
  have lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 901 := by
    rw [show (1 : ℝ) / 2 ^ 901 = 2 ^ (-901 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h01 : (1 : ℝ) / 2 ^ 901 ≤ b / 2 := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h0 (by norm_num)); rw [div_div, ← pow_succ]
  have lob : (2 : ℝ) ^ (-1000 : ℤ) ≤ b := lo.trans (h01.trans (by linarith only [b0]))
  have mono := fun {y z : ℝ} (h : y ≤ z) => Model.roundAt_mono fmt h m
  have gs := onGrid_roundAtM m (a + b)
  set s := Model.roundAt fmt (a + b) m with hs
  have gD := onGrid_roundAtM m (s - a)
  rcases le_or_gt 0 a with h | h
  · -- both nonnegative: `s/2 ≤ d ≤ s`
    have s1 : 2 * a ≤ s := by
      have := mono (show 2 * a ≤ a + b by linarith only [a2])
      rwa [roundAtM_of_onGrid m (onGrid_two_mul ga)] at this
    have s2 : b ≤ s := by
      have := mono (show b ≤ a + b by linarith only [h]); rwa [roundAtM_of_onGrid m gb] at this
    have gh := onGrid_half gs (by rw [abs_of_nonneg (b0.le.trans s2)]; exact lob.trans s2)
    have d1 : s / 2 ≤ Model.roundAt fmt (s - a) m := by
      have := mono (show s / 2 ≤ s - a by linarith only [s1]); rwa [roundAtM_of_onGrid m gh] at this
    have d2 : Model.roundAt fmt (s - a) m ≤ s := by
      have := mono (show s - a ≤ s by linarith only [h]); rwa [roundAtM_of_onGrid m gs] at this
    exact sterb gs gD (by linarith only [d1]) (by linarith only [d2, s2, b0])
  rcases le_or_gt (-a) (b / 2) with h2 | h2
  · have gh := onGrid_half gb (by rw [abs_of_pos b0]; exact lob)
    have s1 : b / 2 ≤ s := by
      have := mono (show b / 2 ≤ a + b by linarith only [h2]); rwa [roundAtM_of_onGrid m gh] at this
    have d1 : s ≤ Model.roundAt fmt (s - a) m := by
      have := mono (show s ≤ s - a by linarith only [h]); rwa [roundAtM_of_onGrid m gs] at this
    have d2 : Model.roundAt fmt (s - a) m ≤ 2 * s := by
      have := mono (show s - a ≤ 2 * s by linarith only [h2, s1]); rwa [roundAtM_of_onGrid m (onGrid_two_mul gs)] at this
    exact sterb gs gD (by linarith only [d1, s1, b0]) d2
  · have g : OnGrid (a + b) := by
      have := sterb gb (onGrid_neg ga) (by linarith only [h2]) (by linarith only [a1, b0])
      rwa [show b - -a = a + b by ring] at this
    rw [show s = a + b from roundAtM_of_onGrid m g, show a + b - a = b by ring, roundAtM_of_onGrid m gb,
      show a + b - b = a by ring]
    exact ga

/-- **`s - (s - a)` is exact**, `s` the sum rounded. -/
private theorem diff_grid (m : Mode) {a b : ℝ} (ga : OnGrid a) (gb : OnGrid b) (h0 : 1 / 2 ^ 900 ≤ |a| ∨ 1 / 2 ^ 900 ≤ |b|) :
    OnGrid (Model.roundAt fmt (a + b) m - Model.roundAt fmt (Model.roundAt fmt (a + b) m - a) m) := by
  have lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 900 := by
    rw [show (1 : ℝ) / 2 ^ 900 = 2 ^ (-900 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rcases le_total |b| |a| with h | h
  · have ha : 1 / 2 ^ 900 ≤ |a| := h0.elim id fun k => k.trans h
    have g := onGrid_neg (f2s_first_onGrid m ga gb h (lo.trans ha))
    rw [neg_sub] at g
    rw [roundAtM_of_onGrid m g, sub_sub_cancel]
    exact ga
  · have hb : 1 / 2 ^ 900 ≤ |b| := h0.elim (fun k => k.trans h) id
    rcases lt_or_ge b 0 with n | p
    · rw [abs_of_neg n] at hb h
      have k := diff_pos m.negate (onGrid_neg ga) (onGrid_neg gb) hb (by rwa [abs_neg])
      have hm : m.negate.negate = m := by cases m <;> rfl
      have e : ∀ z, Model.roundAt fmt (-z) m.negate = -Model.roundAt fmt z m := fun z => by
        rw [Model.roundAt_neg fmt z m.negate]; rw [hm]
      rw [show -a + -b = -(a + b) by ring, e, show ∀ s : ℝ, -s - -a = -(s - a) from fun s => by ring, e] at k
      have := onGrid_neg k
      rwa [show ∀ s d : ℝ, -(-s - -d) = s - d from fun s d => by ring] at this
    · rw [abs_of_nonneg p] at hb h
      exact diff_pos m ga gb hb h

theorem u2_eq : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
theorem eta_le2 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]

/-- **TwoSum.** -/
theorem t2sM_spec (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 1000) (hb : |val b| ≤ 2 ^ 1000)
    (h0 : 1 / 2 ^ 900 ≤ |val a| ∨ 1 / 2 ^ 900 ≤ |val b|) :
    Fin64 (t2sM m a b).1 ∧ Fin64 (t2sM m a b).2 ∧
      |val (t2sM m a b).1 - (val a + val b)| ≤ (|val a| + |val b|) / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (t2sM m a b).2| ≤ (|val a| + |val b|) / 2 ^ 49 + 1 / 2 ^ 997 ∧
      |val (t2sM m a b).1 + val (t2sM m a b).2 - (val a + val b)| ≤ (|val a| + |val b|) / 2 ^ 98 + 1 / 2 ^ 997 := by
  have u0 := u2_eq
  have e0 := eta_le2
  have big : (2 : ℝ) ^ 1005 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 1005 = 2 ^ (1005 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big1 : (2 : ℝ) ^ 1005 = 32 * 2 ^ 1000 := by rw [show (1005 : ℕ) = 5 + 1000 from rfl, pow_add]; norm_num
  have one : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one
  have a0 := abs_nonneg (val a)
  have b0 := abs_nonneg (val b)
  have sab := abs_add_le (val a) (val b)
  obtain ⟨fs, es⟩ := addM_err m fa fb (by linarith only [sab, ha, hb, big, big1, one])
  obtain ⟨-, vs⟩ := addM_spec m fa fb (by linarith only [sab, ha, hb, big, big1, one])
  rw [u0] at es
  have gr := diff_grid m (onGrid_val fa) (onGrid_val fb) h0
  rw [← vs] at gr
  unfold t2sM
  dsimp only
  set s := ExecFloat.Binary.add a b m
  set W := |val a| + |val b| with hW
  have W0 : 0 ≤ W := by linarith only [a0, b0, hW]
  have W1 : W ≤ 2 * 2 ^ 1000 := by linarith only [ha, hb, hW]
  have es1 : |val s - (val a + val b)| ≤ W / 2 ^ 52 + 1 / 2 ^ 1000 := by linarith only [es, e0, sab]
  have hs := abs_le_of_sub es1
  have da := abs_sub (val s) (val a)
  obtain ⟨fd, ed⟩ := subM_err m fs fa (by linarith only [da, hs, sab, a0, b0, W1, big, big1, one, t1, hW])
  obtain ⟨-, vd⟩ := subM_spec m fs fa (by linarith only [da, hs, sab, a0, b0, W1, big, big1, one, t1, hW])
  rw [u0] at ed
  rw [← vd] at gr
  set d := ExecFloat.Binary.sub s a m
  have ed1 : |val d - (val s - val a)| ≤ 21 / 10 * W / 2 ^ 52 + 2 / 2 ^ 1000 := by
    linarith only [ed, e0, da, hs, sab, W0, hW, b0, t1, show (0 : ℝ) < 1 / 2 ^ 1000 by positivity]
  have hd := abs_le_of_sub ed1
  have sd := abs_sub (val s) (val d)
  obtain ⟨fw, vw⟩ := subM_exact m fs fd (by linarith only [sd, hd, da, hs, sab, a0, b0, W1, W0, big, big1, one, t1, hW]) gr
  set w := ExecFloat.Binary.sub s d m
  have i1 : |val a - val w| ≤ 21 / 10 * W / 2 ^ 52 + 2 / 2 ^ 1000 := by
    rw [vw, show val a - (val s - val d) = val d - (val s - val a) by ring]; exact ed1
  have i2 : |val b - val d| ≤ 31 / 10 * W / 2 ^ 52 + 3 / 2 ^ 1000 := by
    rw [show val b - val d = -(val d - (val s - val a)) - (val s - (val a + val b)) by ring]
    have := abs_sub (-(val d - (val s - val a))) (val s - (val a + val b))
    rw [abs_neg] at this
    linarith only [this, ed1, es1]
  obtain ⟨f1, e1⟩ := subM_err m fa fw (by linarith only [i1, W1, W0, big, big1, one, t1])
  obtain ⟨f2, e2⟩ := subM_err m fb fd (by linarith only [i2, W1, W0, big, big1, one, t1])
  rw [u0] at e1 e2
  set r1 := ExecFloat.Binary.sub a w m
  set r2 := ExecFloat.Binary.sub b d m
  have h1 := abs_le_of_sub e1
  have h2 := abs_le_of_sub e2
  have h12 := abs_add_le (val r1) (val r2)
  obtain ⟨f3, e3⟩ := addM_err m f1 f2 (by linarith only [h12, h1, h2, i1, i2, e0, W1, W0, big, big1, one, t1])
  rw [u0] at e3
  have tiny : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have t997 : (1 : ℝ) / 2 ^ 997 = 8 * (1 / 2 ^ 1000) := by
    rw [show (1000 : ℕ) = 3 + 997 from rfl, pow_add]; field_simp; norm_num
  have h3 := abs_le_of_sub e3
  refine ⟨fs, f3, es1, ?_, ?_⟩
  · rw [t997]; linarith only [h3, h12, h1, h2, i1, i2, e0, W0, tiny]
  · rw [show val s + val (ExecFloat.Binary.add r1 r2 m) - (val a + val b) =
      (val (ExecFloat.Binary.add r1 r2 m) - (val r1 + val r2)) + (val r1 - (val a - val w)) + (val r2 - (val b - val d)) by
        rw [vw]; ring, t997]
    have q1 := abs_add_le ((val (ExecFloat.Binary.add r1 r2 m) - (val r1 + val r2)) + (val r1 - (val a - val w)))
      (val r2 - (val b - val d))
    have q2 := abs_add_le (val (ExecFloat.Binary.add r1 r2 m) - (val r1 + val r2)) (val r1 - (val a - val w))
    linarith only [q1, q2, e1, e2, e3, h12, h1, h2, i1, i2, e0, W0, tiny]

end Mathri.Special.Digamma.F64.AnyMode
