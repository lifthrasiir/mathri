/-
`invST` (`invS_spec`), and `scLT`, the root for large parameters (`scL_spec`): the mean, or the root for the larger one scaled down.
-/
module

public import Mathri.Special.BetaincInv.F64.Goal
import Mathri.Special.BetaincInv.F64.ScR
import Mathri.Special.BetaincInv.F64.Pow2
import Mathri.Special.BetaincInv.Large
import Mathri.Special.BetaincReg.F64.KerR
import Mathri.F64.Scale
import Mathri.F64.Mode
import Mathri.F64.EndsX
import Mathri.F64.EnclNeg
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64 Mathri.Special.BetaincInv
open Mathri.Special.GammaInc.F64 (bnd)

set_option exponentiation.threshold 2000

variable {a b vh vl wh wl : Binary64} {P x y : ℝ}

/-- **The choice for a parameter far below the other.** -/
theorem invS_spec (f : Bool) (I : InvOk f) (fa : Fin64 a) (fb : Fin64 b) (a0 : 0 < val a) (b0 : 0 < val b) (hi : max (val a) (val b) ≤ 2 ^ 300)
    (h8 : min (val a) (val b) < 8 → max (val a) (val b) ≤ 2 ^ 91) (hm : min (val a) (val b) < 2 ^ 120) (R : Root (val a) (val b) P x) (H : PQ P vh vl wh wl)
    (N : Nx (1 / 2 ^ 61) x y) (hy : y = x ∨ 1 ≤ max (val a) (val b)) :
    EncF (invST f a b vh vl wh wl) y ∧ (1 ≤ max (val a) (val b) → EncI (invST f a b vh vl wh wl) y) := by
  have E0 : ∀ (X m c : Binary64) (bt sm : Bool), (if (decide (b < a)) = true then a else b) = X → (if (decide (b < a)) = true then b else a) = m →
      (if (decide (X < (d64 0x3ff0000000000000))) = true then X else (d64 0x3ff0000000000000)) = c → decide (X < (d64 0x39b0000000000000)) = bt →
      decide (m < ((c * c) * (d64 0x3870000000000000))) = sm → invST f a b vh vl wh wl = if (if bt = true then true else sm) = true then
        (if bt = true then (scTT f a b vh vl wh wl) else (scRT f a b vh vl wh wl)) else (invT f a b vh vl wh wl) := by
    rintro _ _ _ _ _ rfl rfl rfl rfl rfl; rfl
  obtain ⟨X, hX⟩ : ∃ X, (if (decide (b < a)) = true then a else b) = X := ⟨_, rfl⟩
  obtain ⟨m, hm'⟩ : ∃ m, (if (decide (b < a)) = true then b else a) = m := ⟨_, rfl⟩
  have XM : Fin64 X ∧ val X = max (val a) (val b) ∧ val m = min (val a) (val b) ∧ Fin64 m := by
    by_cases c : val b < val a
    · rw [ite_eq_left (decide_eq_true ((lt_iff fb fa).2 c))] at hX hm'
      subst hX hm'
      exact ⟨fa, (max_eq_left c.le).symm, (min_eq_right c.le).symm, fb⟩
    · rw [ite_eq_right (by rw [decide_eq_true_eq, lt_iff fb fa]; exact c)] at hX hm'
      subst hX hm'
      exact ⟨fb, (max_eq_right (not_lt.1 c)).symm, (min_eq_left (not_lt.1 c)).symm, fa⟩
  obtain ⟨fX, vX, vm, fm⟩ := XM
  obtain ⟨ft, vt⟩ := of_decodes (w := 0x39b0000000000000) (q := 1 / 2 ^ 100) (by decide +kernel)
  push_cast at vt
  by_cases t : val X < 1 / 2 ^ 100
  · have ht : decide (X < (d64 0x39b0000000000000)) = true := decide_eq_true ((lt_iff fX ft).2 (by rw [vt]; exact t))
    have E : invST f a b vh vl wh wl = scTT f a b vh vl wh wl := E0 X m _ true _ hX hm' rfl ht rfl
    have n1 : ¬ 1 ≤ max (val a) (val b) := by rw [← vX, not_le]; exact t.trans (by norm_num)
    obtain rfl := hy.resolve_right n1
    rw [vX] at t
    obtain ⟨x0, x1, eP⟩ := R
    rw [E]
    exact ⟨(scT_spec f fa fb a0 b0 ((le_max_left _ _).trans t.le) ((le_max_right _ _).trans t.le) x0 x1 (by rw [eP]; exact H.hd)).toF, fun h => absurd h n1⟩
  · have ht : decide (X < (d64 0x39b0000000000000)) = false := by rw [decide_eq_false_iff_not, lt_iff fX ft, vt]; exact t
    have X0 := not_lt.1 t
    obtain ⟨c, hc, -, vc, fL, l1, -⟩ := capL fX X0
    have key : EncI (invST f a b vh vl wh wl) y := by
      by_cases s : val m < val ((c * c) * (d64 0x3870000000000000))
      · have hs : decide (m < ((c * c) * (d64 0x3870000000000000))) = true := decide_eq_true ((lt_iff fm fL).2 s)
        have E : invST f a b vh vl wh wl = scRT f a b vh vl wh wl := E0 X m c false true hX hm' hc ht hs
        rw [E]
        have l8 : val m < 8 := by
          obtain ⟨c2, h2, -, -, -, -, l2⟩ := capL fX X0
          rw [hc] at h2
          rw [← h2] at l2
          have c1 : val c ≤ 1 := by rw [vc]; exact min_le_right _ _
          have c0 : 0 ≤ val c := by rw [vc]; exact le_min ((by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100).trans X0) zero_le_one
          have := mul_le_mul c1 c1 c0 zero_le_one
          linarith only [this, l2, s]
        refine scR_spec f I fa fb a0 b0 (by rw [← vX]; exact X0) (h8 (by rw [← vm]; exact l8)) R H N fun X' m' c' h1 h2 h3 => ?_
        have e : X' = X ∧ m' = m := by
          by_cases k : val b < val a
          · rw [ite_eq_left (decide_eq_true ((lt_iff fb fa).2 k))] at hX hm'
            rw [← hX, ← hm']; exact h1 k
          · rw [ite_eq_right (by rw [decide_eq_true_eq, lt_iff fb fa]; exact k)] at hX hm'
            rw [← hX, ← hm']; exact h2 k
        obtain ⟨rfl, rfl⟩ := e
        rw [← h3, hc]; exact s
      · have hs : decide (m < ((c * c) * (d64 0x3870000000000000))) = false := by rw [decide_eq_false_iff_not, lt_iff fm fL]; exact s
        have E : invST f a b vh vl wh wl = invT f a b vh vl wh wl := E0 X m c false false hX hm' hc ht hs
        rw [E]
        refine I a b vh vl wh wl P x y fa fb ⟨a0, b0, by rw [← vX]; exact X0, ?_, hi, h8, hm⟩ R H
          ⟨N.1.trans (mul_le_mul_of_nonneg_right (by norm_num) R.1.le), N.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [R.2.1]))⟩
        rw [← vX, ← vm, ← vc]
        have := mul_self_nonneg (val c)
        linarith only [l1, not_lt.1 s, this]
    exact ⟨key.toF, fun _ => key⟩

/-! ## The scaling -/

theorem ulp_sc {v : ℝ} (v0 : 0 < v) {k : ℤ} (hk : k ≤ 0) : ulp v * 2 ^ k ≤ ulp (v * 2 ^ k) := by
  obtain ⟨c, c0, e, -, -⟩ := ulp_spec v
  obtain ⟨d, d0, e', -, h⟩ := ulp_spec (v * 2 ^ k)
  rw [e, e', ← zpow_add₀ (by norm_num)]
  refine zpow_le_zpow_right₀ (by norm_num) ?_
  rcases c0.lt_or_eq with c1 | c1
  · have g : (2 : ℝ) ^ (c + 52) ≤ |v| := by
      by_contra n
      have n := not_le.1 n
      have := ulp_le_of_lt v0.ne' (E := c + 52) (by omega) n
      rw [e] at this
      have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
      omega
    have := h (c + 52 + k) (by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), zpow_add₀ (by norm_num)]; exact mul_le_mul_of_nonneg_right g (by positivity))
    omega
  · omega

/-- The product with the scale. -/
private theorem prod_sc {z s : Binary64} {k : ℤ} (fz : Fin64 z) (fs : Fin64 s) (vs : val s = 2 ^ k) (hk : k ≤ 0) (h : |val z| ≤ 1) :
    Fin64 (z * s) ∧ |val (z * s) - val z * 2 ^ k| ≤ 1 / 2 ^ 1075 ∧ (k = 0 → val (z * s) = val z) := by
  have p : (0 : ℝ) < 2 ^ k := by positivity
  have p1 : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hk
  have a : |val z * 2 ^ k| ≤ 1 := by rw [abs_mul, abs_of_pos p]; exact (mul_le_mul h p1 p.le zero_le_one).trans (by norm_num)
  obtain ⟨g, w, -⟩ := op_mul fz fs (by rw [vs]; exact a.trans (by norm_num))
  rw [vs] at w
  refine ⟨g, ?_, fun e => by rw [w, e, zpow_zero, mul_one]; exact roundAt_of_onGrid (onGrid_val fz)⟩
  by_cases c : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z * 2 ^ k|
  · have : OnGrid (val z * 2 ^ k) := by
      obtain ⟨m, e, h1, h2, -⟩ := onGrid_val fz
      refine ⟨m, e + k, by rw [h1, zpow_add₀ (by norm_num)]; ring, h2, ?_⟩
      by_contra n
      have m2 : |(m : ℝ)| < 2 ^ (53 : ℤ) := by exact_mod_cast h2
      rw [h1, mul_assoc, ← zpow_add₀ (by norm_num), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (e + k))] at c
      have := mul_lt_mul_of_pos_right m2 (by positivity : (0 : ℝ) < 2 ^ (e + k))
      rw [← zpow_add₀ (by norm_num)] at this
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (c.trans_lt this)
      omega
    rw [w, roundAt_of_onGrid this, sub_self, abs_zero]; positivity
  · rw [w]
    have hmin : Model.minNormalAt fmt = (2 : ℝ) ^ (-1022 : ℤ) := by
      unfold Model.minNormalAt; rw [bpow_two]; congr 1
    refine (Model.abs_roundAt_sub_le fmt _).trans ?_
    rw [Model.halfUlpAt_eq_of_abs_lt_minNormalAt fmt (by rw [hmin]; exact not_le.1 c)]
    exact le_of_eq ((by norm_num [Model.underflowErrorAt, fmt_minSub, bpow_two] : Model.underflowErrorAt fmt = 1 / 2 ^ 1075))

/-- A number on the grid `2^c` scaled by `2^k` stays one if `2^(c+k)` is not below the least number. -/
private theorem grid_scale {v : ℝ} {c k n : ℤ} (g : OnGrid v) (hn : v = n * 2 ^ c) (h : -1074 ≤ c + k) : OnGrid (v * 2 ^ k) := by
  obtain ⟨m, e, m1, m2, m3⟩ := g
  by_cases q : -1074 ≤ e + k
  · exact ⟨m, e + k, by rw [m1, mul_assoc, ← zpow_add₀ (by norm_num)], m2, q⟩
  · -- `e < c`: the multiple of `2^c` is the smaller one
    refine ⟨n, c + k, by rw [hn, mul_assoc, ← zpow_add₀ (by norm_num)], ?_, h⟩
    have k1 : |(n : ℝ)| * 2 ^ c = |(m : ℝ)| * 2 ^ e := by
      have := congrArg abs (hn.symm.trans m1)
      rwa [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ c), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)] at this
    have k2 : (2 : ℝ) ^ e ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have k3 : |(n : ℝ)| ≤ |(m : ℝ)| := by
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ c)
      rw [k1]; exact mul_le_mul_of_nonneg_left k2 (abs_nonneg _)
    have m2' : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast m2
    exact_mod_cast k3.trans_lt m2'

/-- From the root on, the number is on the root's grid: the product is exact, or the errors are far below the ulps of the least numbers. -/
private theorem prod_up {z s : Binary64} {k : ℤ} {Y x : ℝ} (fz : Fin64 z) (fs : Fin64 s) (vs : val s = 2 ^ k) (h : |val z| ≤ 1) (hk : k ≤ 0) (Y0 : 0 < Y)
    (hY : Y ≤ val z) (w : |val (z * s) - val z * 2 ^ k| ≤ 1 / 2 ^ 1075) (h1 : |val z * 2 ^ k - x| ≤ 8 * (ulp Y * 2 ^ k)) (h2 : ulp Y * 2 ^ k ≤ ulp x) :
    |val (z * s) - x| ≤ 8 * ulp x := by
  obtain ⟨c, c0, e, -, -⟩ := ulp_spec Y
  have p : (0 : ℝ) < 2 ^ k := by positivity
  by_cases g : -1074 ≤ c + k
  · have E : val (z * s) = val z * 2 ^ k := by
      have a : |val z * 2 ^ k| ≤ 1 := by
        rw [abs_mul, abs_of_pos p]; exact (mul_le_mul h (zpow_le_one_of_nonpos₀ (by norm_num) hk) p.le zero_le_one).trans (by norm_num)
      rw [(op_mul fz fs (by rw [vs]; exact a.trans (by norm_num))).2.1, vs]
      refine roundAt_of_onGrid ?_
      have z0 : 0 < val z := Y0.trans_le hY
      obtain ⟨m, e1, m1, m2, m3⟩ := onGrid_val fz
      obtain ⟨n, hn⟩ : ∃ n : ℤ, val z = n * 2 ^ c := by
        by_cases q : c ≤ e1
        · refine ⟨m * 2 ^ (e1 - c).toNat, ?_⟩
          push_cast
          rw [m1, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
          congr 2; omega
        · by_cases c1 : c = -1074
          · omega
          · have g1 : (2 : ℝ) ^ (c + 52) ≤ val z := by
              refine le_trans ?_ hY
              by_contra n
              have := ulp_le_of_lt Y0.ne' (E := c + 52) (by omega) (by rw [abs_of_pos Y0]; exact not_le.1 n)
              rw [e] at this
              have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
              omega
            exfalso
            rw [m1] at g1
            have m2' : (m : ℝ) < 2 ^ (53 : ℤ) := (le_abs_self _).trans_lt (by exact_mod_cast m2)
            have := g1.trans_lt (mul_lt_mul_of_pos_right m2' (by positivity : (0 : ℝ) < 2 ^ e1))
            rw [← zpow_add₀ (by norm_num)] at this
            have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
            omega
      exact grid_scale (onGrid_val fz) hn g
    rw [E]; linarith only [h1, h2]
  · have q : ulp Y * 2 ^ k ≤ 1 / 2 ^ 1075 := by
      rw [e, ← zpow_add₀ (by norm_num)]
      exact (zpow_le_zpow_right₀ (by norm_num) (by omega : c + k ≤ -1075)).trans (le_of_eq (by norm_num))
    have h3 := ulp64_ge_min x
    have n9 : (1 : ℝ) / 2 ^ 1075 = 1 / 2 * 2 ^ (-1074 : ℤ) := by norm_num
    rw [n9] at w q
    clear n9
    generalize (2 : ℝ) ^ (-1074 : ℤ) = r at w h3 q
    have h1 := abs_le.1 h1
    have w := abs_le.1 w
    have r0 : 0 ≤ r := by linarith only [w.1, w.2]
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, w.1, w.2, h2, h3, q, r0]

/-- A relative bound in ulps. -/
theorem rel_ulp (v : ℝ) : 1 / 2 ^ 53 * |v| ≤ ulp v := by
  obtain ⟨c, -, e, h, -⟩ := ulp_spec v
  rw [zpow_add₀ (by norm_num)] at h
  rw [e]
  have : (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 := by norm_num
  rw [this] at h
  linarith only [h]

/-- The root with the larger parameter `X` scaled by `S`, and the point next to it that scales to `x`. -/
private theorem scale_pt {B X S x : ℝ} (S0 : 0 < S) (S1 : S ≤ 1) (hA : B + 1000 ≤ X * S / 2 ^ 70) (hB : 0 < B) (hX : 0 < X) (R : Root B X P x) (p0 : 1 / 2 ^ 1075 ≤ P)
    (q0 : 1 / 2 ^ 1075 ≤ 1 - P) : ∃ y, Root B (X * S) P y ∧ Nx (1 / 2 ^ 61) y (x / S) ∧ x / S ≤ 1 / 2 ^ 60 := by
  obtain ⟨y, r⟩ := Root.exists (p := P) hB (mul_pos hX S0) (lt_of_lt_of_le (by positivity) p0) (by linarith only [q0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1075)])
  obtain ⟨h1, h2, h3⟩ := scale_root (mul_le_of_le_one_right hX.le S1) hA hB r R q0
  have x0 := R.1
  have y0 := r.1
  rw [show X * S / X * y - x = (y - x / S) * S by field_simp, abs_mul, abs_of_pos S0, show 1 / 2 ^ 64 * x = 1 / 2 ^ 64 * (x / S) * S by field_simp] at h1
  have h1 := le_of_mul_le_mul_right h1 S0
  obtain ⟨g1, g2⟩ := abs_le.1 h1
  have xs : 0 < x / S := div_pos x0 S0
  refine ⟨y, r, ⟨?_, ?_⟩, by linarith only [g1, h2, xs]⟩ <;> rw [abs_le] <;> constructor <;> linarith only [g1, g2, h2, y0, xs]

/-- The exponent of a large number. -/
private theorem grid_ge' {z : Binary64} (fz : Fin64 z) (hz : 2 ^ 120 ≤ val z) : ∃ n e : ℤ, val z = n * 2 ^ e ∧ |n| < 2 ^ 53 ∧ -1073 ≤ e := by
  obtain ⟨n, e, h1, h2, -⟩ := onGrid_val fz
  refine ⟨n, e, h1, h2, ?_⟩
  by_contra c
  have m2 : |(n : ℝ)| < 2 ^ (53 : ℤ) := by exact_mod_cast h2
  have := mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt m2) (by positivity : (0 : ℝ) < 2 ^ e)
  rw [← h1, ← zpow_add₀ (by norm_num)] at this
  have h3 : (2 : ℝ) ^ (120 : ℤ) < 2 ^ (53 + e) := lt_of_le_of_lt (by exact_mod_cast hz) this
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
  omega

/-- The mean as computed. -/
private theorem mean_val {m : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fm : Fin64 m) (a1 : 2 ^ 120 ≤ val a) (b1 : 2 ^ 120 ≤ val b) (m1 : 2 ^ 120 ≤ val m)
    (hm : val m ≤ val a + val b) : let r := ((d64 0x3fe0000000000000) * m) / (((d64 0x3fe0000000000000) * a) + ((d64 0x3fe0000000000000) * b))
    Fin64 r ∧ 0 < val r ∧ |val r - val m / (val a + val b)| ≤ 5 / 2 / 2 ^ 53 * (val m / (val a + val b)) := by
  intro r
  obtain ⟨fh, vh⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at vh
  have mx : ∀ {z : Binary64}, Fin64 z → |val z| ≤ (Model.posMaxFinite fmt).toReal := fun {z} fz => by
    have := Model.abs_toReal_le_posMaxFinite_of_isFinite (ExecFloat.Binary.toModel z) fz
    exact this
  have hf : ∀ {z : Binary64}, Fin64 z → 2 ^ 120 ≤ val z → Fin64 ((d64 0x3fe0000000000000) * z) ∧ val ((d64 0x3fe0000000000000) * z) = val z / 2 := fun {z} fz hz => by
    have h1 := mx fz
    have z0 : 0 < val z := lt_of_lt_of_le (by positivity) hz
    have h2 := max_lt_two_1024
    have f := mul_fin fh fz (by
      rw [vh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have e : (2 : ℝ) ^ 1024 = 2 * 2 ^ (1023 : ℤ) := by norm_num
      linarith only [h1, h2, e])
    refine ⟨f, ?_⟩
    rw [mul_val f, vh, show 1 / 2 * val z = val z * 2 ^ (-1 : ℤ) by norm_num; ring, roundAt_of_onGrid, show val z * 2 ^ (-1 : ℤ) = val z / 2 by norm_num; ring]
    obtain ⟨n, e, h3, h4⟩ := grid_ge' fz hz
    exact ⟨n, e - 1, by rw [h3, zpow_sub_one₀ (by norm_num)]; norm_num; ring, h4.1, by omega⟩
  obtain ⟨f1, v1⟩ := hf fa a1
  obtain ⟨f2, v2⟩ := hf fb b1
  obtain ⟨f3, v3⟩ := hf fm m1
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) a1
  have b0 : 0 < val b := lt_of_lt_of_le (by positivity) b1
  have m0 : 0 < val m := lt_of_lt_of_le (by positivity) m1
  have su : |val a / 2 + val b / 2| ≤ (Model.posMaxFinite fmt).toReal := by
    have h1 := (le_abs_self _).trans (mx fa)
    have h2 := (le_abs_self _).trans (mx fb)
    rw [abs_of_pos (by positivity)]; linarith only [h1, h2]
  have f4 : Fin64 (((d64 0x3fe0000000000000) * a) + ((d64 0x3fe0000000000000) * b)) := by
    unfold Fin64 ExecFloat.Binary.isFinite
    rw [ExecFloat.Binary.toModel_hAdd]
    refine Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite _ _ fmt_ieee f1 f2 ?_
    have : |val ((d64 0x3fe0000000000000) * a) + val ((d64 0x3fe0000000000000) * b)| ≤ (Model.posMaxFinite fmt).toReal := by rw [v1, v2]; exact su
    exact this
  have r4 := round_err (val ((d64 0x3fe0000000000000) * a) + val ((d64 0x3fe0000000000000) * b))
  have eu : u = 1 / 2 ^ 53 := by norm_num
  have ee : η = 1 / 2 ^ 1075 := by norm_num
  rw [← add_val f4, v1, v2, abs_of_pos (by positivity : 0 < val a / 2 + val b / 2), eu, ee] at r4
  obtain ⟨S, hS⟩ : ∃ S, S = val a + val b := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have Sb : 2 ^ 120 ≤ S := by linarith only [hS, a1, b0]
  have St : S ≤ 2 ^ 1025 := by
    have h1 := (le_abs_self _).trans (mx fa)
    have h2 := (le_abs_self _).trans (mx fb)
    have e : (2 : ℝ) ^ 1025 = 2 * 2 ^ 1024 := by norm_num
    linarith only [h1, h2, max_lt_two_1024, hS, e]
  rw [show val a / 2 + val b / 2 = S / 2 by rw [hS]; ring] at r4
  have n1 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 100 := by norm_num
  have n0 : (1 : ℝ) ≤ 2 ^ 120 := by norm_num
  obtain ⟨g1, g2⟩ := abs_le.1 r4
  obtain ⟨T, hT⟩ : ∃ T, T = val (((d64 0x3fe0000000000000) * a) + ((d64 0x3fe0000000000000) * b)) := ⟨_, rfl⟩
  rw [← hT] at g1 g2
  have T1 : S / 2 * (1 - 1001 / 1000 / 2 ^ 53) ≤ T := by linarith only [g1, n1, Sb, n0]
  have T2 : T ≤ S / 2 * (1 + 1001 / 1000 / 2 ^ 53) := by linarith only [g2, n1, Sb, n0]
  have T0 : 0 < T := by linarith only [T1, S0]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = val m / 2 / T := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = val m / S := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have M1 : M ≤ 1 := by rw [hM, div_le_one S0, hS]; exact hm
  have Mb : 1 / 2 ^ 905 ≤ M := by
    rw [hM, div_le_div_iff₀ (by positivity) S0, one_mul]
    have := mul_le_mul_of_nonneg_right m1 (by positivity : (0 : ℝ) ≤ 2 ^ 905)
    exact St.trans (le_trans (le_of_eq (by norm_num)) this)
  have mS : val m = M * S := by rw [hM]; field_simp
  have Q1 : M * (1 - 1002 / 1000 / 2 ^ 53) ≤ Q := by
    rw [hQ, le_div_iff₀ T0, mS]
    have h1 := mul_le_mul_of_nonneg_left T2 (by positivity : 0 ≤ M * (1 - 1002 / 1000 / 2 ^ 53))
    have h2 := mul_pos M0 S0
    linarith only [h1, h2]
  have Q2 : Q ≤ M * (1 + 1002 / 1000 / 2 ^ 53) := by
    rw [hQ, div_le_iff₀ T0, mS]
    have h1 := mul_le_mul_of_nonneg_left T1 (by positivity : 0 ≤ M * (1 + 1002 / 1000 / 2 ^ 53))
    have h2 := mul_pos M0 S0
    linarith only [h1, h2]
  have Q0 : 0 < Q := by linarith only [Q1, M0]
  have f5 : Fin64 r := div_fin f3 f4 (by rw [← hT]; exact T0.ne') (by
    rw [v3, ← hT, ← hQ, abs_of_pos Q0]; exact le_trans (by linarith only [Q2, M1] : Q ≤ 2) (le_trans (by norm_num) big900))
  have r5 := round_err (val ((d64 0x3fe0000000000000) * m) / val (((d64 0x3fe0000000000000) * a) + ((d64 0x3fe0000000000000) * b)))
  rw [← div_val f4 f5, v3, ← hT, ← hQ, abs_of_pos Q0, eu, ee] at r5
  obtain ⟨k1, k2⟩ := abs_le.1 r5
  have n2 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 905) := by norm_num
  rw [← hS, ← hM]
  refine ⟨f5, by linarith only [k1, Q1, Q2, n2, Mb, M0], ?_⟩
  rw [abs_le]; constructor <;> linarith only [k1, k2, Q1, Q2, n2, Mb, M0]

/-- **Large parameters.** -/
theorem scL_spec (f : Bool) (I : InvOk f) (fa : Fin64 a) (fb : Fin64 b) (a0 : 0 < val a) (b0 : 0 < val b)
    (hl : 2 ^ 300 < max (val a) (val b) ∨ min (val a) (val b) < 8 ∧ 2 ^ 90 < max (val a) (val b) ∨ 2 ^ 120 ≤ min (val a) (val b))
    (R : Root (val a) (val b) P x) (H : PQ P vh vl wh wl) : EncF (scLT f a b vh vl wh wl) x := by
  have E0 : ∀ (sb dd : Bool) (X m t s me : Binary64), decide (b < a) = sb → (if sb = true then a else b) = X → (if sb = true then b else a) = m →
      (if (decide (m < (d64 0x4020000000000000))) = true then (d64 0x4590000000000000) else (d64 0x4f90000000000000)) = t → t / (pw2T f X) = s →
      ((d64 0x3fe0000000000000) * m) / (((d64 0x3fe0000000000000) * a) + ((d64 0x3fe0000000000000) * b)) = me → decide (m < (d64 0x4770000000000000)) = dd →
      scLT f a b vh vl wh wl = if (if dd = true then false else true) = true then (if sb = true then -me else me) else
        invST f (if sb = true then (a * s) else a) (if sb = true then b else (b * s)) vh vl wh wl * s := by
    rintro _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl; rfl
  obtain ⟨sb, hsb⟩ : ∃ sb, decide (b < a) = sb := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, (if sb = true then a else b) = X := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, (if sb = true then b else a) = m := ⟨_, rfl⟩
  have x0 := R.1
  have x1 := R.2.1
  have XM : Fin64 X ∧ val X = max (val a) (val b) ∧ val m = min (val a) (val b) ∧ Fin64 m := by
    by_cases c : val b < val a
    · rw [decide_eq_true ((lt_iff fb fa).2 c)] at hsb
      subst hsb hX hm
      exact ⟨fa, (max_eq_left c.le).symm, (min_eq_right c.le).symm, fb⟩
    · rw [decide_eq_false (by rw [lt_iff fb fa]; exact c)] at hsb
      subst hsb hX hm
      exact ⟨fb, (max_eq_right (not_lt.1 c)).symm, (min_eq_left (not_lt.1 c)).symm, fa⟩
  obtain ⟨fX, vX, vm, fm⟩ := XM
  have m0 : 0 < val m := by rw [vm]; exact lt_min a0 b0
  have mX : val m ≤ val X := by rw [vm, vX]; exact min_le_max
  rw [← vX, ← vm] at hl
  obtain ⟨f20, v20⟩ := of_decodes (w := 0x4770000000000000) (q := 2 ^ 120) (by decide +kernel)
  obtain ⟨f8, v8⟩ := of_decodes (w := 0x4020000000000000) (q := 8) (by decide +kernel)
  obtain ⟨f90, v90⟩ := of_decodes (w := 0x4590000000000000) (q := 2 ^ 90) (by decide +kernel)
  obtain ⟨f250, v250⟩ := of_decodes (w := 0x4f90000000000000) (q := 2 ^ 250) (by decide +kernel)
  push_cast at v20 v8 v90 v250
  by_cases big : val m < 2 ^ 120
  swap
  · -- the mean
    have big := not_lt.1 big
    have ha : 2 ^ 120 ≤ val a := by rw [vm] at big; exact big.trans (min_le_left _ _)
    have hb : 2 ^ 120 ≤ val b := by rw [vm] at big; exact big.trans (min_le_right _ _)
    have hd : decide (m < (d64 0x4770000000000000)) = false := by rw [decide_eq_false_iff_not, lt_iff fm f20, v20]; exact not_lt.2 big
    obtain ⟨me, hme⟩ : ∃ me, ((d64 0x3fe0000000000000) * m) / (((d64 0x3fe0000000000000) * a) + ((d64 0x3fe0000000000000) * b)) = me := ⟨_, rfl⟩
    have E : scLT f a b vh vl wh wl = if sb = true then -me else me := E0 sb false X m _ _ me hsb hX hm rfl rfl hme hd
    have S0 : 0 < val a + val b := add_pos a0 b0
    obtain ⟨fr, r0, r1⟩ := mean_val fa fb fm ha hb big (by rw [vm]; exact (min_le_left _ _).trans (by linarith only [b0]))
    rw [hme] at fr r0 r1
    obtain ⟨M1, M2⟩ := mean_root ha hb R H.p0 H.q0
    rw [E]
    by_cases c : val b < val a
    · have hs : sb = true := by rw [← hsb]; exact decide_eq_true ((lt_iff fb fa).2 c)
      rw [hs, ite_eq_left rfl]
      rw [vm, min_eq_right c.le] at r1
      have k0 : 0 < val b / (val a + val b) := div_pos b0 S0
      have k1 : val b / (val a + val b) ≤ 1 / 2 := by rw [div_le_iff₀ S0]; linarith only [c]
      generalize val b / (val a + val b) = μ at *
      have r1 := abs_le.1 r1
      have M2 := abs_le.1 M2
      have U := rel_ulp x
      rw [abs_of_pos x0] at U
      have er : |1 + val (-me) - x| ≤ 7 * ulp x := by
        rw [val_neg fr]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left U (by norm_num))
        rw [abs_le]; constructor <;> linarith only [r1.1, r1.2, M2.1, M2.2, k0, k1]
      refine ⟨neg_fin fr, .inr ⟨?_, by rw [val_neg fr]; linarith only [r0], er.trans (by linarith only [ulp_pos64 x]), fun _ => er⟩⟩
      rw [signBit_neg, sb_pos fr r0]; rfl
    · have hs : sb = false := by rw [← hsb]; exact decide_eq_false (by rw [lt_iff fb fa]; exact c)
      rw [hs, ite_eq_right (by decide)]
      rw [vm, min_eq_left (not_lt.1 c)] at r1
      have k0 : 0 < val a / (val a + val b) := div_pos a0 S0
      generalize val a / (val a + val b) = μ at *
      have r1 := abs_le.1 r1
      have M1 := abs_le.1 M1
      have U := rel_ulp x
      rw [abs_of_pos x0] at U
      refine ⟨fr, .inl ⟨sb_pos fr r0, r0.le, ?_⟩⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left U (by norm_num))
      rw [abs_le]; constructor <;> linarith only [r1.1, r1.2, M1.1, M1.2, k0]
  · -- the scale
    have hd : decide (m < (d64 0x4770000000000000)) = true := decide_eq_true ((lt_iff fm f20).2 (by rw [v20]; exact big))
    obtain ⟨t, ht⟩ : ∃ t, (if (decide (m < (d64 0x4020000000000000))) = true then (d64 0x4590000000000000) else (d64 0x4f90000000000000)) = t := ⟨_, rfl⟩
    have T : ∃ n : ℤ, Fin64 t ∧ val t = 2 ^ n ∧ (n = 90 ∧ val m < 8 ∧ 2 ^ 90 < val X ∨ n = 250 ∧ 8 ≤ val m ∧ 2 ^ 300 < val X) := by
      by_cases c : val m < 8
      · rw [ite_eq_left (decide_eq_true ((lt_iff fm f8).2 (by rw [v8]; exact c)))] at ht
        refine ⟨90, by rw [← ht]; exact f90, by rw [← ht, v90]; norm_num, .inl ⟨rfl, c, ?_⟩⟩
        rcases hl with h | h | h
        · exact lt_trans (by norm_num) h
        · exact h.2
        · exact absurd h (not_le.2 big)
      · rw [ite_eq_right (by rw [decide_eq_true_eq, lt_iff fm f8, v8]; exact c)] at ht
        refine ⟨250, by rw [← ht]; exact f250, by rw [← ht, v250]; norm_num, .inr ⟨rfl, not_lt.1 c, ?_⟩⟩
        rcases hl with h | h | h
        · exact h
        · exact absurd h.1 c
        · exact absurd h (not_le.2 big)
    obtain ⟨n, ft, vt, hn⟩ := T
    obtain ⟨e, fe, ve, e1, e2, -, e3⟩ := pw2_spec f fX (by
      rcases hn with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> exact le_trans (by norm_num) h.le)
    have ne : n ≤ e := by
      have : (2 : ℝ) ^ n < 2 ^ (e + 1) := by
        rcases hn with ⟨rfl, -, h⟩ | ⟨rfl, -, h⟩
        · exact lt_trans (by exact_mod_cast h) e2
        · exact lt_trans (lt_trans (by norm_num) h) e2
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
      omega
    have n0 : 90 ≤ n ∧ n ≤ 250 := by rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    obtain ⟨fs, vs⟩ := div_p2 ft fe vt ve (by omega) (by omega)
    obtain ⟨s, hs⟩ : ∃ s, t / (pw2T f X) = s := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = n - e := ⟨_, rfl⟩
    have k0 : k ≤ 0 := by omega
    rw [hs] at fs vs
    rw [← hk] at vs
    have S0 : (0 : ℝ) < 2 ^ k := by positivity
    have S1 : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) k0
    have pn : (0 : ℝ) < 2 ^ n := by positivity
    have spl : (2 : ℝ) ^ e * 2 ^ k = 2 ^ n := by rw [← zpow_add₀ (by norm_num)]; congr 1; omega
    have A1 : 2 ^ n ≤ val X * 2 ^ k := by rw [← spl]; exact mul_le_mul_of_nonneg_right e1 S0.le
    have A2 : val X * 2 ^ k < 2 * 2 ^ n := by
      rw [← spl, zpow_add_one₀ (by norm_num)] at *
      have := mul_lt_mul_of_pos_right e2 S0
      linarith only [this]
    have nb : (2 : ℝ) ^ n ≤ 2 ^ 250 := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) n0.2
      exact this.trans (le_of_eq (by norm_num))
    have nl : (2 : ℝ) ^ 90 ≤ 2 ^ n := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) n0.1
      exact le_trans (le_of_eq (by norm_num)) this
    have gX : OnGrid (val X * 2 ^ k) := by
      obtain ⟨i, j, h1, h2, -⟩ := onGrid_val fX
      refine ⟨i, j + k, by rw [h1, zpow_add₀ (by norm_num)]; ring, h2, ?_⟩
      have m2 : |(i : ℝ)| < 2 ^ (53 : ℤ) := by exact_mod_cast h2
      have := mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt m2) (by positivity : (0 : ℝ) < 2 ^ (j + k))
      rw [← zpow_add₀ (by norm_num)] at this
      have h3 : (2 : ℝ) ^ n < 2 ^ (53 + (j + k)) := by
        refine lt_of_le_of_lt A1 (lt_of_eq_of_lt ?_ this)
        rw [h1, zpow_add₀ (by norm_num)]; ring
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
      omega
    obtain ⟨fA, vA⟩ := mul_p2 fX fs vs gX (by
      rw [abs_of_pos (pn.trans_le A1)]; exact A2.le.trans (le_trans (mul_le_mul_of_nonneg_left nb (by norm_num)) (by norm_num)))
    have hA : val m + 1000 ≤ val X * 2 ^ k / 2 ^ 70 := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ A1
      rcases hn with ⟨rfl, h, -⟩ | ⟨rfl, -, -⟩
      · have := mul_le_mul_of_nonneg_right (by linarith only [h] : val m + 1000 ≤ 1008) (by positivity : (0 : ℝ) ≤ 2 ^ 70)
        exact this.trans (by norm_num)
      · have := mul_le_mul_of_nonneg_right (by linarith only [big, (by norm_num : (1000 : ℝ) ≤ 2 ^ 120)] : val m + 1000 ≤ 2 * 2 ^ 120) (by positivity : (0 : ℝ) ≤ 2 ^ 70)
        exact this.trans (by norm_num)
    have X0 : 0 < val X := m0.trans_le mX
    have mA : val m ≤ val (X * s) := by
      rw [vA]
      have : val X * 2 ^ k / 2 ^ 70 ≤ val X * 2 ^ k := div_le_self (by positivity) (by norm_num)
      linarith only [hA, this]
    have hi : val (X * s) ≤ 2 ^ 300 := by
      rw [vA]; exact A2.le.trans (le_trans (mul_le_mul_of_nonneg_left nb (by norm_num)) (by norm_num))
    have h8 : val m < 8 → val (X * s) ≤ 2 ^ 91 := fun h => by
      rw [vA]
      rcases hn with ⟨rfl, -⟩ | ⟨-, h', -⟩
      · exact A2.le.trans (le_of_eq (by norm_num))
      · exact absurd h (not_lt.2 h')
    have one : 1 ≤ val (X * s) := by rw [vA]; exact le_trans (by norm_num) (nl.trans A1)
    by_cases c : val b < val a
    · have hs' : sb = true := by rw [← hsb]; exact decide_eq_true ((lt_iff fb fa).2 c)
      subst hs'
      rw [ite_eq_left rfl] at hX hm
      subst hX hm
      have E : scLT f a b vh vl wh wl = invST f (a * s) b vh vl wh wl * s := E0 true true _ _ t s _ hsb rfl rfl ht hs rfl hd
      obtain ⟨y, r, N, yb⟩ := scale_pt S0 S1 hA b0 a0 (R.symm a0 b0) H.q0 (by rw [sub_sub_cancel]; exact H.p0)
      rw [← vA] at r
      have r' := r.symm b0 (by linarith only [one])
      rw [sub_sub_cancel] at r'
      have G := (invS_spec f I fA fb (by linarith only [one]) b0 (by rw [max_eq_left mA]; exact hi) (by rw [max_eq_left mA, min_eq_right mA]; exact h8)
        (by rw [min_eq_right mA]; exact big) r' H N.symm (.inr (by rw [max_eq_left mA]; exact one))).2 (by rw [max_eq_left mA]; exact one)
      rw [E]
      obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 - x) / 2 ^ k := ⟨_, rfl⟩
      have eY : 1 - x = Y * 2 ^ k := by rw [hY]; field_simp
      rw [← hY] at G yb
      have Y0 : 0 < Y := by rw [hY]; exact div_pos (by linarith only [x1]) S0
      obtain ⟨fz, zb, z⟩ := G
      generalize invST f (a * s) b vh vl wh wl = z' at *
      have uY : ulp (1 - Y) ≤ 1 / 2 ^ 53 := (ulp_le_of_lt (by linarith only [yb]) (E := 0) (by norm_num) (by
        rw [abs_of_pos (by linarith only [yb])]; norm_num; exact Y0)).trans (le_of_eq (by norm_num))
      obtain ⟨g, w, w0⟩ := prod_sc fz fs vs k0 (zb.trans (by norm_num))
      rcases z with ⟨-, z0, ze, -⟩ | ⟨zs, z0, ze, -⟩
      · exfalso
        rw [abs_of_nonneg z0] at zb
        linarith only [(abs_le.1 ze).1, zb, yb, uY]
      · have zsb : signBit (z' * s) = true := by rw [mul_sb fz fs, zs, sb_pos fs (by rw [vs]; exact S0)]; rfl
        have zn : val (z' * s) ≤ 0 := by
          have := (val_word_sign (z' * s) g).2.1
          unfold signBit at zsb
          exact this (of_decide_eq_true zsb)
        refine ⟨g, .inr ⟨zsb, zn, ?_, fun h => ?_⟩⟩
        · by_cases k1 : k = 0
          · rw [w0 k1]
            have : Y = 1 - x := by rw [eY, k1, zpow_zero, mul_one]
            rw [this, sub_sub_cancel] at ze
            exact ze
          · have k2 : (2 : ℝ) ^ k ≤ 1 / 2 := by
              have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k ≤ -1)
              exact this.trans (le_of_eq (by norm_num))
            have h1 : |1 + val z' * 2 ^ k - x| ≤ 15 / 2 * ulp (1 - Y) * 2 ^ k := by
              rw [show 1 + val z' * 2 ^ k - x = (1 + val z' - (1 - Y)) * 2 ^ k by linarith only [eY], abs_mul, abs_of_pos S0]
              exact mul_le_mul_of_nonneg_right ze S0.le
            have h2 := mul_le_mul_of_nonneg_left k2 (by have := ulp_pos64 (1 - Y); positivity : 0 ≤ 15 / 2 * ulp (1 - Y))
            have U := rel_ulp x
            rw [abs_of_pos x0] at U
            have xb : 1 / 2 ≤ x := by
              have := mul_le_mul_of_nonneg_left S1 Y0.le
              linarith only [this, eY, yb]
            have xb' : 1 - x ≤ 1 / 2 ^ 60 := by
              have := mul_le_mul_of_nonneg_left S1 Y0.le
              linarith only [this, eY, yb]
            have n9 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 53 := by norm_num
            have h1 := abs_le.1 h1
            have w := abs_le.1 w
            rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, w.1, w.2, h2, uY, U, xb', n9]
        · exfalso
          have := mul_le_mul_of_nonneg_left S1 Y0.le
          linarith only [this, eY, yb, h]
    · have hs' : sb = false := by rw [← hsb]; exact decide_eq_false (by rw [lt_iff fb fa]; exact c)
      subst hs'
      rw [ite_eq_right (by decide)] at hX hm
      subst hX hm
      have E : scLT f a b vh vl wh wl = invST f a (b * s) vh vl wh wl * s := E0 false true _ _ t s _ hsb rfl rfl ht hs rfl hd
      obtain ⟨y, r, N, yb⟩ := scale_pt S0 S1 hA a0 b0 R H.p0 H.q0
      rw [← vA] at r
      have G := (invS_spec f I fa fA a0 (by linarith only [one]) (by rw [max_eq_right mA]; exact hi) (by rw [max_eq_right mA, min_eq_left mA]; exact h8)
        (by rw [min_eq_left mA]; exact big) r H N (.inr (by rw [max_eq_right mA]; exact one))).2 (by rw [max_eq_right mA]; exact one)
      rw [E]
      obtain ⟨Y, hY⟩ : ∃ Y, Y = x / 2 ^ k := ⟨_, rfl⟩
      have eY : x = Y * 2 ^ k := by rw [hY]; field_simp
      rw [← hY] at G yb
      have Y0 : 0 < Y := by rw [hY]; exact div_pos x0 S0
      obtain ⟨fz, zb, z⟩ := G
      generalize invST f a (b * s) vh vl wh wl = z' at *
      have uY : ulp Y ≤ 1 / 2 ^ 53 := (ulp_le_of_lt Y0.ne' (E := 0) (by norm_num) (by
        rw [abs_of_pos Y0]; norm_num; linarith only [yb])).trans (le_of_eq (by norm_num))
      obtain ⟨g, w, -⟩ := prod_sc fz fs vs k0 (zb.trans (by norm_num))
      rcases z with ⟨zs, z0, ze, zl⟩ | ⟨-, z0, ze, -⟩
      · have zsb : signBit (z' * s) = false := by rw [mul_sb fz fs, zs, sb_pos fs (by rw [vs]; exact S0)]; rfl
        refine ⟨g, .inl ⟨zsb, sb_nn g zsb, ?_⟩⟩
        have h2 := ulp_sc Y0 k0
        rw [← eY] at h2
        by_cases c : val z' < Y
        · have h1 : |val z' * 2 ^ k - x| ≤ 15 / 2 * ulp Y * 2 ^ k := by
            rw [eY, ← sub_mul, abs_mul, abs_of_pos S0]
            exact mul_le_mul_of_nonneg_right (zl c) S0.le
          have h3 := ulp64_ge_min x
          have n9 : (1 : ℝ) / 2 ^ 1075 = 1 / 2 * 2 ^ (-1074 : ℤ) := by norm_num
          rw [n9] at w
          clear n9
          generalize (2 : ℝ) ^ (-1074 : ℤ) = q at w h3
          generalize (2 : ℝ) ^ k = K at *
          have h1 := abs_le.1 h1
          have w := abs_le.1 w
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, w.1, w.2, h2, h3]
        · have h1 : |val z' * 2 ^ k - x| ≤ 8 * (ulp Y * 2 ^ k) := by
            rw [eY, ← sub_mul, abs_mul, abs_of_pos S0, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right ze S0.le
          exact prod_up fz fs vs (zb.trans (by norm_num)) k0 Y0 (not_lt.1 c) w h1 h2
      · exfalso
        rw [abs_of_nonpos z0] at zb
        linarith only [(abs_le.1 ze).2, zb, yb, uY]

end Mathri.Special.BetaincInv.F64
