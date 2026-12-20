/-
The cases of the fallback of the binary32 `atan2pi` programs (`Mathri.Atanpi.a2pFb_rep`): what
`z` representing `v` means (`Rep`), the exact case `a = b`, the constants near `1/2` and `1`, and
the words and scalings of the accurate path.
-/
module

public import Mathri.Atanpi.F32.CR.Atan2Fb
public import Mathri.Atanpi.F32.CR.Atan2Rep
public import Mathri.Atan2.F32.Kernel
import Mathri.Atan2.F32.Tiny
import Mathri.Atanpi.F32.Atan2Ends
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Interval
import Mathri.F32.Sign
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.F32 (g25 cellIdx)
open Mathri.Atan (ArcAccData ArcAccInst ArcLinOK)
open Mathri.Atan2 (a2fG a2fV A2Pre arcOut32 arcOut32T arcOut32_spec arcOut32T_spec quot_spec
  outRN outT a2fAccIRG)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- `z` represents `v`: `v` itself on the binary32 grid, or in the same open cell. -/
def Rep (v : ℝ) (z : Binary64) : Prop :=
  Fin64 z ∧ 0 < val z ∧ val z ≤ 2 ∧ ((val z = v ∧ F32.OnGrid v) ∨ SameCell v (val z))

/-- The table-maker's-dilemma bound the fallback needs: for `a' = a`, and every binary32 `a' < b`
when `x > 0`, `|y| ≤ |x|`. -/
def A2pFar (xpos inv : Bool) (a b : ℝ) : Prop :=
  ∀ a' : ℝ, F32.OnGrid a' → 0 < a' → a' < b → (a' = a ∨ (xpos = true ∧ inv = false)) →
    ∀ n, g25 n ≠ 1 / 2 → g25 n ≠ 1 →
      a2fG xpos inv (a' / b) * (1 / π) / 2 ^ 80 < |a2fG xpos inv (a' / b) * (1 / π) - g25 n|

/-! ## Constants -/

theorem f64cst {w : ℕ} {q : ℚ} (h : decodes w q = true) {r : ℝ} (hr : (q : ℝ) = r) :
    Fin64 (f64w w) ∧ val (f64w w) = r := by
  obtain ⟨f, v⟩ := of_decodes h; exact ⟨f, v.trans hr⟩

/-! ## Words -/

/-- Positive finite binary64 of the same value have the same word. -/
theorem word64_eq {a b : Binary64} (haf : Fin64 a) (hbf : Fin64 b) (ha : 0 < val a) (hb : 0 < val b)
    (h : val a = val b) : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b := by
  have wa := word_pos haf ha
  have wb := word_pos hbf hb
  rw [val_eq_wordVal haf (by omega), val_eq_wordVal hbf (by omega)] at h
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) with c | c | c
  · exact absurd h (wordVal_lt c).ne
  · exact c
  · exact absurd h (wordVal_lt c).ne'

/-! ## `a = b` -/

theorem a2fG_one (xpos inv : Bool) :
    a2fG xpos inv 1 * (1 / π) = if xpos then 1 / 4 else 3 / 4 := by
  have hp := pi_pos
  cases xpos <;> cases inv <;> simp only [a2fG, arctan_one, Bool.false_eq_true, ite_true,
    ite_false] <;> field_simp <;> ring

theorem fb_exact {a b : Binary64} (h : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b)
    (hb0 : 0 < val b) (xpos inv : Bool) :
    Rep (a2fG xpos inv (val a / val b) * (1 / π)) (if xpos then f64w wQ1d else f64w wQ3d) := by
  have e : a = b := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits a, h, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [e, div_self hb0.ne', a2fG_one]
  cases xpos
  · obtain ⟨f, v⟩ := f64cst (w := wQ3d) (q := 3 / 4) (by decide +kernel) (r := 3 / 4) (by norm_num)
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨f, by rw [v]; norm_num, by rw [v]; norm_num, .inl ⟨v, 3, -2, by norm_num, by norm_num,
      by norm_num⟩⟩
  · obtain ⟨f, v⟩ := f64cst (w := wQ1d) (q := 1 / 4) (by decide +kernel) (r := 1 / 4) (by norm_num)
    simp only [ite_true]
    exact ⟨f, by rw [v]; norm_num, by rw [v]; norm_num, .inl ⟨v, 1, -2, by norm_num, by norm_num,
      by norm_num⟩⟩

/-! ## Near `1/2` and `1` -/

theorem fb_near {Q : ℝ} (hQ0 : 0 < Q) (hQ : Q < 1 / 2 ^ 39) {xpos inv : Bool}
    (hxi : ¬(xpos = true ∧ inv = false)) :
    Rep (a2fG xpos inv Q * (1 / π)) (a2pNear xpos inv) := by
  have hp := pi_gt_three
  have hφ0 : 0 < arctan Q := arctan_pos.2 hQ0
  have hφ1 : arctan Q ≤ Q := arctan_le_self hQ0.le
  have hd : arctan Q * (1 / π) < 1 / 2 ^ 40 := by
    rw [mul_one_div, div_lt_iff₀ (by linarith only [hp])]
    nlinarith only [hφ1, hQ, hp]
  have hd0 : 0 < arctan Q * (1 / π) := by positivity
  have hpp : π / 2 * (1 / π) = 1 / 2 := by field_simp
  have hp1 : π * (1 / π) = 1 := by field_simp
  cases xpos <;> cases inv
  · -- `1 - φ/π`, in `(1 - 2^-25, 1)`
    obtain ⟨f, v⟩ := f64cst (w := wNB3) (q := 1 - 1 / 2 ^ 42) (by decide +kernel) (r := 1 - 1 / 2 ^ 42)
      (by norm_num)
    have e : a2fG false false Q * (1 / π) = 1 - arctan Q * (1 / π) := by
      simp only [a2fG, Bool.false_eq_true, ite_false]; rw [sub_mul, hp1]
    rw [e]
    rw [show a2pNear false false = f64w wNB3 from rfl]
    refine ⟨f, by rw [v]; norm_num, by rw [v]; norm_num, .inr ?_⟩
    rw [v]
    have c1 : ((2 ^ 25 - 1 : ℕ) : ℝ) * 2 ^ (-25 : ℤ) = 1 - 1 / 2 ^ 25 := by norm_num
    have c2 : (((2 ^ 25 - 1 : ℕ) : ℝ) + 1) * 2 ^ (-25 : ℤ) = 1 := by norm_num
    refine sameCell_of_mult (K := -25) (N := 2 ^ 25 - 1) (by norm_num) ?_ ?_ ?_ ?_ ?_ <;>
      (try rw [c1]) <;> (try rw [c2]) <;> linarith only [hd, hd0, show (1 : ℝ) / 2 ^ 42 < 1 / 2 ^ 40 by norm_num,
        show (1 : ℝ) / 2 ^ 40 < 1 / 2 ^ 26 by norm_num, show (0 : ℝ) < 1 / 2 ^ 42 by norm_num]
  · -- `1/2 + φ/π`, in `(1/2, 1/2 + 2^-25)`
    obtain ⟨f, v⟩ := f64cst (w := wNB2) (q := 1 / 2 + 1 / 2 ^ 42) (by decide +kernel)
      (r := 1 / 2 + 1 / 2 ^ 42) (by norm_num)
    have e : a2fG false true Q * (1 / π) = 1 / 2 + arctan Q * (1 / π) := by
      simp only [a2fG, Bool.false_eq_true, ite_false, ite_true]; rw [add_mul, hpp]
    rw [e]
    rw [show a2pNear false true = f64w wNB2 from rfl]
    refine ⟨f, by rw [v]; norm_num, by rw [v]; norm_num, .inr ?_⟩
    rw [v]
    have c1 : ((2 ^ 24 : ℕ) : ℝ) * 2 ^ (-25 : ℤ) = 1 / 2 := by norm_num
    have c2 : (((2 ^ 24 : ℕ) : ℝ) + 1) * 2 ^ (-25 : ℤ) = 1 / 2 + 1 / 2 ^ 25 := by norm_num
    refine sameCell_of_mult (K := -25) (N := 2 ^ 24) (by norm_num) ?_ ?_ ?_ ?_ ?_ <;>
      (try rw [c1]) <;> (try rw [c2]) <;> linarith only [hd, hd0, show (1 : ℝ) / 2 ^ 42 < 1 / 2 ^ 40 by norm_num,
        show (1 : ℝ) / 2 ^ 40 < 1 / 2 ^ 26 by norm_num, show (0 : ℝ) < 1 / 2 ^ 42 by norm_num]
  · exact absurd ⟨rfl, rfl⟩ hxi
  · -- `1/2 - φ/π`, in `(1/2 - 2^-26, 1/2)`
    obtain ⟨f, v⟩ := f64cst (w := wNB1) (q := 1 / 2 - 1 / 2 ^ 42) (by decide +kernel)
      (r := 1 / 2 - 1 / 2 ^ 42) (by norm_num)
    have e : a2fG true true Q * (1 / π) = 1 / 2 - arctan Q * (1 / π) := by
      simp only [a2fG, ite_true]; rw [sub_mul, hpp]
    rw [e]
    rw [show a2pNear true true = f64w wNB1 from rfl]
    refine ⟨f, by rw [v]; norm_num, by rw [v]; norm_num, .inr ?_⟩
    rw [v]
    have c1 : ((2 ^ 25 - 1 : ℕ) : ℝ) * 2 ^ (-26 : ℤ) = 1 / 2 - 1 / 2 ^ 26 := by norm_num
    have c2 : (((2 ^ 25 - 1 : ℕ) : ℝ) + 1) * 2 ^ (-26 : ℤ) = 1 / 2 := by norm_num
    refine sameCell_of_mult (K := -26) (N := 2 ^ 25 - 1) (by norm_num) ?_ ?_ ?_ ?_ ?_ <;>
      (try rw [c1]) <;> (try rw [c2]) <;> linarith only [hd, hd0, show (1 : ℝ) / 2 ^ 42 < 1 / 2 ^ 40 by norm_num,
        show (1 : ℝ) / 2 ^ 40 < 1 / 2 ^ 26 by norm_num, show (0 : ℝ) < 1 / 2 ^ 42 by norm_num]

/-! ## The accurate path -/

/-- The exponent of `q0 = RN(Q)`, `Q ∈ [2^-277, 1]`: `2^(E-1023) ≤ q0 < 2^(E-1022)`, `745 ≤ E ≤ 1023`,
and `Q` within `2^-52` (relative) of `q0`. -/
theorem q0_exp {q : Binary64} (hqf : Fin64 q) {Q : ℝ} (hQlo : 1 / 2 ^ 277 ≤ Q) (hq1 : val q ≤ 1)
    (hqe : |val q - Q| ≤ u * Q + η) :
    745 ≤ ExecFloat.Binary.toNatBits q / 2 ^ 52 ∧ ExecFloat.Binary.toNatBits q / 2 ^ 52 ≤ 1023 ∧
      (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits q / 2 ^ 52 : ℕ) : ℤ) - 1023) ≤ val q ∧
      val q < 2 ^ (((ExecFloat.Binary.toNatBits q / 2 ^ 52 : ℕ) : ℤ) - 1022) ∧
      val q ≤ Q * (1 + 1 / 2 ^ 52) ∧ Q * (1 - 1 / 2 ^ 52) ≤ val q := by
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ Q / 2 ^ 600 := by
    have : (1 : ℝ) / 2 ^ 277 / 2 ^ 600 ≤ Q / 2 ^ 600 := div_le_div_of_nonneg_right hQlo (by norm_num)
    exact le_trans (by norm_num) this
  rw [hu] at hqe
  have hqe' := abs_le.1 hqe
  have hQ0 : 0 < Q := lt_of_lt_of_le (by norm_num) hQlo
  have h1 : val q ≤ Q * (1 + 1 / 2 ^ 52) := by linarith only [hqe'.2, hη, hQ0]
  have h2 : Q * (1 - 1 / 2 ^ 52) ≤ val q := by linarith only [hqe'.1, hη, hQ0]
  have hq278 : (2 : ℝ) ^ (-278 : ℤ) ≤ val q := by
    have : (2 : ℝ) ^ (-278 : ℤ) ≤ 1 / 2 ^ 277 * (1 - 1 / 2 ^ 52) := by norm_num
    have h3 : 1 / 2 ^ 277 * (1 - 1 / 2 ^ 52) ≤ Q * (1 - 1 / 2 ^ 52) :=
      mul_le_mul_of_nonneg_right hQlo (by norm_num)
    exact this.trans (h3.trans h2)
  obtain ⟨-, -, hv⟩ := Mathri.Atan2.word_pos hqf (le_trans (zpow_le_zpow_right₀ (by norm_num)
    (by norm_num)) hq278)
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits q)
  rw [← hv] at b1 b2
  set E := ExecFloat.Binary.toNatBits q / 2 ^ 52
  refine ⟨?_, ?_, b1, b2, h1, h2⟩
  · by_contra h; push Not at h
    have : (2 : ℝ) ^ ((E : ℤ) - 1022) ≤ 2 ^ (-278 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [this, b2, hq278]
  · by_contra h; push Not at h
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ ((E : ℤ) - 1023) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [this, b1, hq1, show (2 : ℝ) ^ (1 : ℤ) = 2 by norm_num]

/-- The shift of the exponent of `a`. -/
theorem ks_val (q : Binary64) (xpos inv : Bool) :
    (a2pKs q xpos inv).toNat =
      (if xpos = true ∧ inv = false ∧ ExecFloat.Binary.toNatBits q / 2 ^ 52 < 976 then
        976 - ExecFloat.Binary.toNatBits q / 2 ^ 52 else 0) * 2 ^ 52 := by
  have hb := toNatBits_lt64 q
  have hE : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) >>> 52).toNat =
      ExecFloat.Binary.toNatBits q / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.shiftRight_eq_div_pow]
  have key : ∀ E : BitVec 64, E.toNat < 4096 →
      (if decide (E.toNat < (976#64).toNat) = true then (976#64 - E) <<< 52 else 0#64).toNat =
        (if E.toNat < 976 then 976 - E.toNat else 0) * 2 ^ 52 := by
    intro E hE4
    by_cases hc : E.toNat < 976
    · rw [ite_eq_left (by simpa using hc), ite_eq_left hc, BitVec.toNat_shiftLeft, BitVec.toNat_sub,
        Nat.shiftLeft_eq]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [ite_eq_right (by simpa using hc), ite_eq_right hc]; rfl
  have hE4 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) >>> 52).toNat < 4096 := by
    rw [hE]; omega
  unfold a2pKs
  cases xpos <;> cases inv
  · simp
  · simp
  · simp only [ite_true, Bool.false_eq_true, ite_false, true_and]
    rw [key _ hE4, hE]
  · simp

/-- `a·2^k` from the word of `a` plus `k·2^52`. -/
theorem scale_a {a : Binary64} (haf : Fin64 a) (ha : 1 / 2 ^ 149 ≤ val a)
    (hb : val a < 2 ^ 128) {k : ℕ} (hk : k ≤ 231) :
    Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits a + k * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits a + k * 2 ^ 52) : Binary64) =
        val a * 2 ^ k ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits a + k * 2 ^ 52) : Binary64)
        = ExecFloat.Binary.toNatBits a + k * 2 ^ 52 := by
  obtain ⟨hs, hE1, hv⟩ := Mathri.Atan2.word_pos haf (le_trans (by norm_num) ha)
  obtain ⟨b1, -⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits a)
  rw [← hv] at b1
  set w := ExecFloat.Binary.toNatBits a
  have hE2 : w / 2 ^ 52 ≤ 1150 := by
    by_contra h; push Not at h
    have : (2 : ℝ) ^ (128 : ℤ) ≤ 2 ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [this, b1, hb, show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num]
  have e : w + k * 2 ^ 52 = (w / 2 ^ 52 + k) * 2 ^ 52 + w % 2 ^ 52 := by omega
  obtain ⟨f, v⟩ := val64_word (E := w / 2 ^ 52 + k) (m := w % 2 ^ 52) (by omega) (by omega)
    (Nat.mod_lt _ (by norm_num))
  rw [← e] at f v
  refine ⟨f, ?_, bits_lt64 _ (by omega)⟩
  rw [v, hv]
  unfold wordAbs
  rw [show (((w / 2 ^ 52 + k : ℕ) : ℤ) - 1075) = (((w / 2 ^ 52 : ℕ) : ℤ) - 1075) + ((k : ℕ) : ℤ) by
    push_cast; ring, zpow_add₀ (by norm_num), zpow_natCast]
  ring

/-- `atan x ≥ x - x³` for `x > 0`. -/
theorem atan_cube {x : ℝ} (hx : 0 < x) : x - x ^ 3 ≤ arctan x := by
  have l := Mathri.Real.div_one_add_sq_le_arctan hx.le
  refine le_trans ?_ l
  rw [le_div_iff₀ (by positivity)]
  have : (x - x ^ 3) * (1 + x ^ 2) = x - x ^ 5 := by ring
  rw [this]
  linarith only [pow_pos hx 5]

/-- **Scaling `Q` by `c ≥ 1`**: `atan(c·Q)` is within `(cQ)³` of `c·atan(Q)`. -/
theorem atan_scale {Q c : ℝ} (hQ : 0 < Q) (hc : 1 ≤ c) :
    |arctan (c * Q) - c * arctan Q| ≤ (c * Q) ^ 3 := by
  have hcQ : 0 < c * Q := by positivity
  have l1 := arctan_le_self hcQ.le
  have l2 := atan_cube hcQ
  have l3 := arctan_le_self hQ.le
  have l4 := atan_cube hQ
  have hc0 : 0 ≤ c := by linarith only [hc]
  have m3 : c * (Q - Q ^ 3) ≤ c * arctan Q := mul_le_mul_of_nonneg_left l4 hc0
  have m4 : c * arctan Q ≤ c * Q := mul_le_mul_of_nonneg_left l3 hc0
  have m5 : c * Q ^ 3 ≤ (c * Q) ^ 3 := by
    have h3 : c ≤ c ^ 3 := by
      have h1 : 1 ≤ c ^ 2 := one_le_pow₀ hc
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * c ^ 2 := mul_le_mul_of_nonneg_left h1 hc0
        _ = c ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right h3 (pow_pos hQ 3).le
    rw [mul_pow]; exact this
  have e : c * (Q - Q ^ 3) = c * Q - c * Q ^ 3 := by ring
  rw [e] at m3
  rw [abs_le]; constructor <;> linarith only [l1, l2, m3, m4, m5]

/-- **The representative's word**: `(t + r)·2^28 + 896·2^52 + 2^27 - k·2^52` is the binary64
`(2M + (r - t) + 1/2)·2^(e - 151 - k)`, `e = t/2^23`, `M = 2^23 + t % 2^23`. -/
theorem rep_word {t r k : ℕ} (ht1 : 2 ^ 23 ≤ t) (ht2 : t + 1 < 0x7f800000) (hr : r = t ∨ r = t + 1)
    (hk : k ≤ 231) {ks : BitVec 64} (hks : ks.toNat = k * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits
        (((((BitVec.ofNat 32 t).setWidth 64 + (BitVec.ofNat 32 r).setWidth 64) <<< 28) + wRepC -
          ks).toNat) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits
        (((((BitVec.ofNat 32 t).setWidth 64 + (BitVec.ofNat 32 r).setWidth 64) <<< 28) + wRepC -
          ks).toNat) : Binary64) =
        (((2 * (2 ^ 23 + t % 2 ^ 23) + (r - t) : ℕ) : ℝ) + 1 / 2) *
          2 ^ (((t / 2 ^ 23 : ℕ) : ℤ) - 151 - k) := by
  have hr2 : r < 2 ^ 32 := by omega
  have hw : (((((BitVec.ofNat 32 t).setWidth 64 + (BitVec.ofNat 32 r).setWidth 64) <<< 28) + wRepC -
      ks).toNat) = (t / 2 ^ 23 + 896 - k) * 2 ^ 52 + ((t % 2 ^ 23) * 2 ^ 29 + (r - t) * 2 ^ 28 + 2 ^ 27) := by
    have h1 : ((BitVec.ofNat 32 t).setWidth 64).toNat = t := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have h2 : ((BitVec.ofNat 32 r).setWidth 64).toNat = r := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hC : wRepC.toNat = 896 * 2 ^ 52 + 2 ^ 27 := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, h1, h2, hC, hks,
      Nat.shiftLeft_eq]
    omega
  rw [hw]
  obtain ⟨f, v⟩ := val64_word (E := t / 2 ^ 23 + 896 - k)
    (m := (t % 2 ^ 23) * 2 ^ 29 + (r - t) * 2 ^ 28 + 2 ^ 27) (by omega) (by omega) (by omega)
  refine ⟨f, ?_⟩
  rw [v]
  have e1 : ((2 ^ 52 + ((t % 2 ^ 23) * 2 ^ 29 + (r - t) * 2 ^ 28 + 2 ^ 27) : ℕ) : ℝ) =
      ((((2 * (2 ^ 23 + t % 2 ^ 23) + (r - t) : ℕ) : ℝ) + 1 / 2)) * 2 ^ 28 := by
    push_cast; ring
  obtain ⟨e, he⟩ : ∃ e, e = t / 2 ^ 23 := ⟨_, rfl⟩
  have hke : k ≤ e + 896 := by omega
  have e2 : (((t / 2 ^ 23 + 896 - k : ℕ) : ℤ) - 1075) = (((t / 2 ^ 23 : ℕ) : ℤ) - 151 - k) - 28 := by
    rw [← he]; omega
  rw [e1, e2, zpow_sub₀ (by norm_num)]
  field_simp

/-- `val32` of a word at most `2^23` is at most `2^-126`. -/
theorem val32_le {t : ℕ} (ht : t ≤ 2 ^ 23) :
    F32.val (ExecFloat.Binary.ofNatBits t : Binary32) ≤ 2 ^ (-126 : ℤ) := by
  have hf := F32.fin_of_word (n := t) (by omega)
  rw [F32.val_eq_wordVal hf (by rw [F32.bits_lt32 t (by omega)]; omega), F32.bits_lt32 t (by omega)]
  have h23 : F32.wordVal (2 ^ 23) = 2 ^ (-126 : ℤ) := by
    unfold F32.wordVal F32.wordAbs32; norm_num
  rcases Nat.lt_or_eq_of_le ht with h | h
  · rw [← h23]; exact (F32.wordVal_lt h).le
  · rw [h, h23]

/-- The words `t`, `r` of the accurate path: `t` normal, `r` positive and finite. -/
theorem tr_words {W : ℕ} (hlo : 2 ^ 130 ≤ W) (hhi : W < 2 ^ 192)
    (hf : 1 / 2 ^ 53 ≤ (W : ℝ) / 2 ^ 190) :
    2 ^ 23 ≤ arcOut32T W ∧ arcOut32 W false < 0x7f800000 := by
  obtain ⟨-, f1, -, -, l1, -⟩ := arcOut32T_spec hlo hhi
  obtain ⟨fr, vr⟩ := arcOut32_spec hlo hhi false
  refine ⟨?_, ?_⟩
  · by_contra h; push Not at h
    have h126 := val32_le (t := arcOut32T W + 1) (by omega)
    have h53 : (1 : ℝ) / 2 ^ 53 < 2 ^ (-126 : ℤ) := lt_of_le_of_lt hf (lt_of_lt_of_le l1 h126)
    norm_num at h53
  · have hlt := Mathri.Atan2.arcOut32_lt hlo hhi false
    have hb := F32.bits_lt32 _ hlt
    have g := F32.word_fin fr
    rw [hb] at g
    have hpos : 0 < F32.val (ExecFloat.Binary.ofNatBits (arcOut32 W false) : Binary32) := by
      rw [vr]
      have g53 : F32.OnGrid (1 / 2 ^ 53) := ⟨1, -53, by norm_num, by norm_num, by norm_num⟩
      have := Model.roundAt_mono (fmt := F32.fmt) (mode := .nearest) hf
      rw [F32.roundAt_of_onGrid g53] at this
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      linarith only [this]
    have hs := (F32.val_word_sign _ fr).2.1
    rw [hb] at hs
    by_contra h; push Not at h
    exact absurd (hs (by omega)) (not_le.2 hpos)

end Mathri.Atanpi
