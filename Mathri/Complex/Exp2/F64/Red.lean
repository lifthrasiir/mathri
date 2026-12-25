/-
The reduction of the angle `y·log B` of `cexp2` and `cexp10` to a multiple of a quarter turn and a
rest `p`, relatively within about `2·2^-53`: from `1/4` up by the window (`Mathri.Complex.Exp2.F64.Win`),
below by a product. The rest is `(H·2^64 + A)·2^-127` half turns, `H` and `A` signed words, each
rounded once: where `H ≠ 0`, `|A| ≤ 2^63` is at most the whole.
-/
module

public import Mathri.Complex.Exp2.F64.Win
public import Mathri.Complex.Err
import Mathri.F64.Word
import Mathri.F64.EndsZ
import Mathri.F64.Scale
import Mathri.F64.Cvt
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Exp2

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val)

/-- `2^-53`. -/
noncomputable def u : ℝ := 1 / 2 ^ 53

/-- `2^-127`. -/
def wM127 : Nat := 0x3800000000000000

theorem wM127_spec : Fin64 (F64.d64 wM127) ∧ val (F64.d64 wM127) = 1 / 2 ^ 127 := by
  have := F64.of_decodes (w := wM127) (q := 1 / 2 ^ 127) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The rest from `X = P₁ + 2^61` and `A = P₂`. -/
def restP (X A : BitVec 64) : Binary64 :=
  F64.cvt64F (redR X + A >>> 63) * F64.d64 wM63 + F64.cvt64F A * F64.d64 wM127

/-- A converted word times `2^-k` is exact. -/
private theorem cvt_scale {w c : Binary64} {n : ℤ} {k : ℕ} (hk : k ≤ 127)
    (hn : |(n : ℝ)| ≤ 2 ^ 63) (hw : Fin64 w ∧ val w = Model.roundAt F64.fmt (n : ℝ)) (hc : Fin64 c)
    (vc : val c = 1 / 2 ^ k) :
    Fin64 (w * c) ∧ |val (w * c) - n / 2 ^ k| ≤ u * |(n : ℝ) / 2 ^ k| ∧
      (|(n : ℝ)| ≤ 2 ^ 53 → val (w * c) = n / 2 ^ k) := by
  have hkp : (0 : ℝ) < 1 / 2 ^ k := by positivity
  have hk1 : (1 : ℝ) / 2 ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hr : Rel w n u := by
    by_cases h0 : n = 0
    · subst h0
      refine ⟨hw.1, ?_⟩
      rw [hw.2, Int.cast_zero, F64.roundAt_of_onGrid F64.onGrid_zero]; simp
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      refine (Rel.of_rn hw (.inr (Nml.low (nml_of (le_trans (by norm_num) h1)
        (hn.trans (by norm_num)))))).mono (by unfold u; norm_num)
  have hw64 : |val w| ≤ 2 ^ 64 := by
    have h1 := abs_sub_abs_le_abs_sub (val w) n
    have h2 := hr.2
    unfold u at h2
    norm_num at h2 hn ⊢
    linarith only [h1, h2, hn]
  have hg : F64.OnGrid (val w * val c) := by
    obtain ⟨m, e, he, hm, hel⟩ := F64.onGrid_val hw.1
    by_cases h0 : n = 0
    · rw [hw.2, h0, Int.cast_zero, F64.roundAt_of_onGrid F64.onGrid_zero, zero_mul]
      exact F64.onGrid_zero
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h2 : (1 : ℝ) / 2 ≤ |val w| := by
      have h3 := abs_sub_abs_le_abs_sub (n : ℝ) (val w)
      rw [abs_sub_comm] at h3
      have h4 := hr.2
      unfold u at h4
      norm_num at h4 ⊢
      linarith only [h1, h3, h4]
    have he2 : -900 ≤ e := by
      by_contra hlt
      have a1 : |(m : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hm.le
      have a2 : (2 : ℝ) ^ e ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have a3 : |val w| ≤ 2 ^ 53 * 2 ^ (-100 : ℤ) := by
        rw [he, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ e by positivity)]
        exact mul_le_mul a1 a2 (by positivity) (by positivity)
      have := h2.trans a3
      norm_num at this
    refine ⟨m, e - k, ?_, hm, by omega⟩
    rw [he, vc, zpow_sub₀ (by norm_num), zpow_natCast]; ring
  have hz : |val w * val c| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, vc, abs_of_pos hkp]
    exact (mul_le_of_le_one_right (abs_nonneg _) hk1).trans (F64.big64 hw64)
  have f := F64.mul_fin hw.1 hc hz
  have v := F64.mul_val f
  rw [F64.roundAt_of_onGrid hg, vc] at v
  have e : ((n : ℝ)) / 2 ^ k = n * (1 / 2 ^ k) := by ring
  refine ⟨f, ?_, fun h => ?_⟩
  · rw [v, e, ← sub_mul, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _)
  · rw [v, hw.2, F64.roundAt_of_onGrid, e]
    have := F64.onGrid_of_int_le n 0 (by exact_mod_cast h) (by norm_num)
    simpa using this

/-- The rounding of the two words: `V = H·2^64 + A`. -/
private theorem rest_real {H A : ℤ} {a b : ℝ} (hA : |(A : ℝ)| ≤ 2 ^ 63)
    (ha : |a - H / 2 ^ 63| ≤ u * |(H : ℝ) / 2 ^ 63|)
    (ha' : |(H : ℝ)| ≤ 2 ^ 53 → a = H / 2 ^ 63) (hb : |b - A / 2 ^ 127| ≤ u * |(A : ℝ) / 2 ^ 127|) :
    |a + b - (H * 2 ^ 64 + A) / 2 ^ 127| ≤ 1001 / 1000 * u * |((H : ℝ) * 2 ^ 64 + A) / 2 ^ 127| := by
  have hu : 0 < u := by unfold u; positivity
  have e : a + b - ((H : ℝ) * 2 ^ 64 + A) / 2 ^ 127 = (a - H / 2 ^ 63) + (b - A / 2 ^ 127) := by
    ring
  have h1 := abs_add_le (a - H / 2 ^ 63) (b - A / 2 ^ 127)
  rw [e]
  have p63 : (0 : ℝ) < 2 ^ 63 := by positivity
  have p127 : (0 : ℝ) < 2 ^ 127 := by positivity
  rw [abs_div, abs_of_pos p63] at ha
  rw [abs_div, abs_of_pos p127] at hb
  rw [abs_div, abs_of_pos p127]
  have t := abs_sub_abs_le_abs_sub ((H : ℝ) * 2 ^ 64) (-(A : ℝ))
  rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 64 by positivity)] at t
  by_cases hH : |(H : ℝ)| ≤ 2 ^ 53
  · rw [ha' hH, sub_self, zero_add]
    have : |(A : ℝ)| ≤ |(H : ℝ) * 2 ^ 64 + A| := by
      by_cases h0 : H = 0
      · rw [h0]; simp
      · have h2 : (1 : ℝ) ≤ |(H : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        norm_num at t hA ⊢
        linarith only [t, h2, hA]
    refine hb.trans ?_
    have h3 : |(A : ℝ)| / 2 ^ 127 ≤ |(H : ℝ) * 2 ^ 64 + A| / 2 ^ 127 :=
      div_le_div_of_nonneg_right this p127.le
    have h4 := mul_le_mul_of_nonneg_left h3 hu.le
    have h5 : 0 ≤ u * (|(H : ℝ) * 2 ^ 64 + A| / 2 ^ 127) := by positivity
    linarith only [h4, h5]
  · have hH' := (not_le.1 hH).le
    refine h1.trans ((add_le_add ha hb).trans ?_)
    rw [← mul_add, mul_comm (1001 / 1000 : ℝ) u, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hu.le
    generalize |(H : ℝ)| = h at *
    generalize |(A : ℝ)| = l at *
    generalize |(H : ℝ) * 2 ^ 64 + A| = V at *
    norm_num at t hA hH' ⊢
    linarith only [t, hA, hH']

/-- What the reduction of `y` promises: `p`, in half turns, and the quadrant `k`. Below `2^-90` the
bound of the error is absolute only. -/
def RedOK64 (g : ℝ) (y : ℝ) (p : Binary64) (k : ℕ) : Prop :=
  Fin64 p ∧ ∃ j : ℤ, j % 4 = (k : ℤ) ∧ |(y * g - j) / 2| ≤ 251 / 1000 ∧
    |val p - (y * g - j) / 2| ≤ 51 / 100 * u ∧
    (1 / 2 ^ 90 ≤ y → 1 / 2 ^ 160 ≤ |(y * g - j) / 2| ∧
      |val p - (y * g - j) / 2| ≤ 201 / 100 * u * |(y * g - j) / 2|)

/-- From the integers of `win_red`. -/
theorem rest_spec {X A : BitVec 64} {m g : ℝ} {j : ℤ} (h1 : 1 / 2 ^ 63 ≤ |m * g - j|)
    (h2 : |m * g - j - (((redR X).toInt * 2 ^ 64 + A.toNat : ℤ) : ℝ) / 2 ^ 126| ≤ 1 / 2 ^ 125)
    (hj : j % 4 = ((X >>> 62).toNat : ℤ)) : RedOK64 g m (restP X A) (X >>> 62).toNat := by
  -- the signed words
  have hR := redR_toInt X
  have hR1 := Int.emod_nonneg (X.toNat : ℤ) (show (2 ^ 62 : ℤ) ≠ 0 by norm_num)
  have hR2 := Int.emod_lt_of_pos (X.toNat : ℤ) (show (0 : ℤ) < 2 ^ 62 by norm_num)
  have hc : (A >>> 63).toNat = A.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hAl := A.isLt
  have hH : (redR X + A >>> 63).toInt = (redR X).toInt + (A.toNat / 2 ^ 63 : ℕ) := by
    have h3 : (A >>> 63).toInt = (A.toNat / 2 ^ 63 : ℕ) := by
      rw [BitVec.toInt_eq_toNat_cond, hc]; split_ifs <;> omega
    rw [BitVec.toInt_add, h3, Int.bmod_eq_of_le] <;> omega
  have hA : A.toInt = A.toNat - 2 ^ 64 * (A.toNat / 2 ^ 63 : ℕ) := by
    rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
  have hV : ((redR X).toInt * 2 ^ 64 + A.toNat : ℤ) =
      ((redR X + A >>> 63).toInt * 2 ^ 64 + A.toInt : ℤ) := by
    rw [hH, hA]; push_cast; ring
  have bH : |(redR X + A >>> 63).toInt| ≤ 2 ^ 61 := by
    rw [hH, hR, abs_le]; constructor <;> omega
  have bA : |A.toInt| ≤ 2 ^ 63 := by rw [hA, abs_le]; constructor <;> omega
  rw [hV] at h2
  have s1 := F64.cvt64_spec (redR X + A >>> 63)
  have s2 := F64.cvt64_spec A
  unfold restP
  generalize (redR X + A >>> 63).toInt = H at *
  generalize A.toInt = L at *
  have bH' : |(H : ℝ)| ≤ 2 ^ 61 := by exact_mod_cast bH
  have bA' : |(L : ℝ)| ≤ 2 ^ 63 := by exact_mod_cast bA
  obtain ⟨f1, a1, a1'⟩ := cvt_scale (k := 63) (by norm_num) (bH'.trans (by norm_num)) s1
    wM63_spec.1 wM63_spec.2
  obtain ⟨f2, a2, -⟩ := cvt_scale (k := 127) (by norm_num) bA' s2 wM127_spec.1 wM127_spec.2
  have hr := rest_real bA' a1 a1' a2
  generalize F64.cvt64F (redR X + A >>> 63) * F64.d64 wM63 = p1 at *
  generalize F64.cvt64F A * F64.d64 wM127 = p2 at *
  -- `V/2^127` against `ρ`
  push_cast at h2
  rw [show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at h2
  have hs : |((H : ℝ) * 2 ^ 64 + L) / 2 ^ 127 - (m * g - j) / 2| ≤ 1 / 2 ^ 126 := by
    rw [show ((H : ℝ) * 2 ^ 64 + L) / 2 ^ 127 - (m * g - j) / 2 =
      -((m * g - j - ((H : ℝ) * 2 ^ 64 + L) / 2 ^ 126) / 2) by ring, abs_neg, abs_div, abs_two,
      show (1 : ℝ) / 2 ^ 126 = 1 / 2 ^ 125 / 2 by norm_num]
    linarith only [h2]
  have hρ : 1 / 2 ^ 64 ≤ |(m * g - j) / 2| := by
    rw [abs_div, abs_two, show (1 : ℝ) / 2 ^ 64 = 1 / 2 ^ 63 / 2 by norm_num]
    linarith only [h1]
  have hq : |((H : ℝ) * 2 ^ 64 + L) / 2 ^ 127| ≤ 1 / 4 + 1 / 2 ^ 60 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 127 by positivity), div_le_iff₀ (by positivity)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 64 by positivity)]
    norm_num at bH' bA' ⊢
    linarith only [bH', bA']
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = (m * g - j) / 2 := ⟨_, rfl⟩
  rw [← hρd] at hs hρ
  generalize ((H : ℝ) * 2 ^ 64 + L) / 2 ^ 127 = q at *
  have t2 := abs_sub_abs_le_abs_sub q ρ
  have t3 := abs_sub_abs_le_abs_sub ρ q
  rw [abs_sub_comm ρ q] at t3
  have hu : u = 1 / 9007199254740992 := by unfold u; norm_num
  have hz : |val p1 + val p2 - ρ| ≤ 1005 / 1000 * u * |ρ| := by
    have t1 := abs_sub_le (val p1 + val p2) q ρ
    rw [hu] at hr ⊢
    norm_num at hs hρ hr ⊢
    linarith only [t1, t2, hr, hs, hρ]
  have hsum : Rel (p1 + p2) ρ (201 / 100 * u) := by
    refine Rel.of_op (k := 1005 / 1000 * u) (by rw [hu]; norm_num) hz (.inr (nml_of ?_ ?_))
      (fun h => ⟨F64.add_fin f1 f2 h, F64.add_val (F64.add_fin f1 f2 h)⟩) (by rw [hu]; norm_num)
    · exact le_trans (by norm_num) hρ
    · norm_num at hq hs ⊢; linarith only [t3, hq, hs]
  have h251 : |ρ| ≤ 251 / 1000 := by norm_num at hq hs ⊢; linarith only [t3, hq, hs]
  refine ⟨hsum.1, j, hj, ?_⟩
  rw [← hρd]
  refine ⟨h251, hsum.2.trans ?_, fun _ => ⟨le_trans (by norm_num) hρ, hsum.2⟩⟩
  rw [hu]; linarith only [h251]

/-! ## The reduction of a word -/

/-- The constants of one base `B`: the words of `⌊2·log B/π·2^1161⌋`, least significant first, and the
word of `log B/π`. -/
structure RedTab64 where
  T : List (BitVec 64)
  cw : ℕ

/-- The rest and the quadrant of `|y|·log B`, `ax` the word of `|y|`. -/
def redP64 (D : RedTab64) (ax : BitVec 64) : Binary64 × BitVec 64 :=
  if decide (ax.toNat < (0x3fd0000000000000#64).toNat) = true then
    (ExecFloat.Binary.ofNatBits ax.toNat * F64.d64 D.cw, 0#64)
  else
    let w := win D.T (2046#64 - ax >>> 52)
    let P := prod ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64) w.1 w.2.1 w.2.2
    (restP (P.1 + 0x2000000000000000#64) P.2, (P.1 + 0x2000000000000000#64) >>> 62)

/-- What the constants satisfy, `g = 2·log B/π`. -/
structure RedTab64.OK (D : RedTab64) (g : ℝ) : Prop where
  G : ∃ G : ℕ, (List.range 1026).all (binOK D.T G) = true ∧ (G : ℝ) ≤ g * 2 ^ 1161 ∧
    g * 2 ^ 1161 < G + 1
  c : Rel (F64.d64 D.cw) (g / 2) (1 / 2 ^ 53)
  g0 : 7 / 16 ≤ g
  g1 : g ≤ 3 / 2

theorem red64_spec {D : RedTab64} {g : ℝ} (hD : D.OK g) {y : Binary64} (hy : Fin64 y)
    {ax : BitVec 64} (hw : ax.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 63) :
    RedOK64 g |val y| (redP64 D ax).1 (redP64 D ax).2.toNat ∧
      (¬ 1 / 2 ^ 90 ≤ |val y| → (redP64 D ax).2 = 0#64) := by
  have hlt := F64.sp64_fin_lt hy
  rw [← hw] at hlt
  have hg0 := hD.g0
  have hg1 := hD.g1
  have hu : u = 1 / 9007199254740992 := by unfold u; norm_num
  unfold redP64
  by_cases hb : ax.toNat < (0x3fd0000000000000#64).toNat
  · rw [ite_eq_left (decide_eq_true hb)]
    have hay : (ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = ExecFloat.Binary.abs y := by
      rw [hw, ← F64.toNatBits_abs64]; exact ExecFloat.Binary.ofNatBits_toNatBits _
    rw [hay]
    have fa := F64.abs_fin hy
    have va := F64.val_abs hy
    have hy2 : |val y| < 1 / 4 := by
      have := F64.abs_lt_of_word hy (T := 1021) (by norm_num) (by
        have : ax.toNat < 0x3fd0000000000000 := hb
        omega)
      norm_num at this ⊢; exact this
    have h0 := abs_nonneg (val y)
    obtain ⟨cf, cv⟩ := hD.c
    rw [abs_of_nonneg (show 0 ≤ g / 2 by linarith only [hg0])] at cv
    norm_num at cv
    have hz : |val (ExecFloat.Binary.abs y) * val (F64.d64 D.cw) - |val y| * (g / 2)| ≤
        u * (|val y| * (g / 2)) := by
      rw [va, ← mul_sub, abs_mul, abs_abs, hu, mul_left_comm]
      exact mul_le_mul_of_nonneg_left cv h0
    have hgy : |val y| * (g / 2) ≤ 1 / 4 * (g / 2) :=
      mul_le_mul_of_nonneg_right hy2.le (by linarith only [hg0])
    have hgy0 : 0 ≤ |val y| * (g / 2) := mul_nonneg h0 (by linarith only [hg0])
    have f := F64.mul_fin fa cf (by
      refine F64.le_2_1023 ?_
      have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.abs y) * val (F64.d64 D.cw))
        (|val y| * (g / 2))
      rw [abs_of_nonneg hgy0] at this
      rw [hu] at hz
      linarith only [this, hz, hgy, hg1])
    have hv := F64.mul_val f
    have e : (|val y| * g - ((0 : ℤ) : ℝ)) / 2 = |val y| * (g / 2) := by push_cast; ring
    refine ⟨⟨f, 0, rfl, ?_, ?_, fun hy90 => ?_⟩, fun _ => rfl⟩ <;> rw [e]
    · rw [abs_of_nonneg hgy0]; linarith only [hgy, hg1]
    · have h1 := rn_abs_err ⟨f, hv⟩
      have h2 := abs_sub_le (val (ExecFloat.Binary.abs y * F64.d64 D.cw))
        (val (ExecFloat.Binary.abs y) * val (F64.d64 D.cw)) (|val y| * (g / 2))
      have h3 := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.abs y) * val (F64.d64 D.cw))
        (|val y| * (g / 2))
      rw [abs_of_nonneg hgy0] at h3
      have h4 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 ^ 100 := by
        rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [hu] at hz ⊢
      generalize (2 : ℝ) ^ (-1074 : ℤ) = d at h1 h4
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 9007199254740992 by norm_num] at h1
      norm_num at h4
      linarith only [h1, h2, h3, h4, hz, hgy, hg1]
    · have h90 : 1 / 2 ^ 90 * (7 / 32) ≤ |val y| * (g / 2) :=
        mul_le_mul hy90 (by linarith only [hg0]) (by norm_num) h0
      rw [abs_of_nonneg hgy0]
      refine ⟨le_trans (by norm_num) h90, ?_⟩
      have hr : Rel (ExecFloat.Binary.abs y * F64.d64 D.cw) (|val y| * (g / 2)) (201 / 100 * u) :=
        Rel.of_op (k := u) (by rw [hu]; norm_num) (by rw [abs_of_nonneg hgy0]; exact hz)
          (.inr (nml_of (by rw [abs_of_nonneg hgy0]; exact le_trans (by norm_num) h90)
            (by rw [abs_of_nonneg hgy0]; refine hgy.trans ?_; norm_num; linarith only [hg1])))
          (fun _ => ⟨f, hv⟩) (by rw [hu]; norm_num)
      have := hr.2
      rwa [abs_of_nonneg hgy0] at this
  · rw [ite_eq_right (fun h => hb (of_decide_eq_true h))]
    replace hb : ¬ ax.toNat < 0x3fd0000000000000 := hb
    obtain ⟨G, hall, G1, G2⟩ := hD.G
    have hs : 2046#64 - ax >>> 52 = BitVec.ofNat 64 (2046 - ax.toNat / 2 ^ 52) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      omega
    have hm : ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64).toNat =
        2 ^ 52 + ax.toNat % 2 ^ 52 := by
      rw [BitVec.toNat_add, BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl]
      omega
    have hbin := List.all_eq_true.1 hall (2046 - ax.toNat / 2 ^ 52) (List.mem_range.2 (by omega))
    have key := win_red hbin G1 G2 (M := (ax &&& 0xfffffffffffff#64) + 0x10000000000000#64)
      (by rw [hm]; omega) (by rw [hm]; omega)
    simp only [] at key
    rw [← hs] at key
    obtain ⟨j, hj, k1, k2⟩ := key
    have hv : |val y| = ((2 ^ 52 + ax.toNat % 2 ^ 52 : ℕ) : ℝ) *
        2 ^ (((ax.toNat / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
      have := F64.val_word hy (by rw [← hw]; omega)
      rw [this, ← hw, abs_mul, abs_of_pos (F64.wordAbs_pos _)]
      unfold F64.wordAbs
      split_ifs <;> simp
    have e : ((((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64).toNat : ℕ) : ℝ) *
        (g * 2 ^ (971 - ((2046 - ax.toNat / 2 ^ 52 : ℕ) : ℤ))) = |val y| * g := by
      rw [hv, hm, show 971 - ((2046 - ax.toNat / 2 ^ 52 : ℕ) : ℤ) =
        ((ax.toNat / 2 ^ 52 : ℕ) : ℤ) - 1075 by omega]
      ring
    rw [e] at k1 k2
    refine ⟨rest_spec k1 k2 hj, fun h => absurd ?_ h⟩
    have := (F64.le_abs_of_word hy (T := 1021) (by norm_num) (by omega)).1
    exact le_trans (by norm_num) this

end Mathri.Complex.Exp2
