/-
Rounding to a multiple of `2^e` by adding `1.5·2^(52+e)`, in every rounding mode (`shift_spec`): the multiple is
within a whole `2^e`, and the low bits of the sum's word are its number. With it Schraudolph's trick, the fast
path of `exp2_p49`, `exp_p49` and `exp10_p49`, in every mode (`sch_ratio`).
-/
module

public import Mathri.Exp2.F64.P49.Fn
public import Mathri.IR.Mode64
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Mode
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Exp2.Deg4

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- `s = p + 1.5·2^52·2^e`, rounded in the mode `m`, is `(1.5·2^52 + k)·2^e` with `k·2^e` within `2^e` of `p`. -/
theorem shift_spec (m : Mode) {e : ℤ} (he1 : -900 ≤ e) (he2 : e ≤ 0) {p : ℝ} (hp : |p| ≤ 2 ^ 27 * 2 ^ e)
    {s : Binary64} (fs : Fin64 s)
    (vs : val s = Model.roundAt fmt (p + 6755399441055744 * 2 ^ e) m) :
    ∃ k : ℤ, |(k : ℝ) * 2 ^ e - p| ≤ 2 ^ e ∧ -134217729 ≤ k ∧ k ≤ 134217729 ∧
      val s = (6755399441055744 + k) * 2 ^ e ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + k := by
  have hq : (0 : ℝ) < 2 ^ e := two_zpow_pos e
  obtain ⟨P, hP⟩ : ∃ P : ℝ, p = P * 2 ^ e := ⟨p / 2 ^ e, by field_simp⟩
  have hPa : |P| ≤ 134217728 := by
    rw [hP, abs_mul, abs_of_pos hq] at hp
    have := le_of_mul_le_mul_right hp hq
    norm_num at this; exact this
  obtain ⟨P1, P2⟩ := abs_le.1 hPa
  set n0 : ℤ := ⌊P⌋ with hn0
  have a0 : (n0 : ℝ) ≤ P := Int.floor_le _
  have b0 : P < n0 + 1 := Int.lt_floor_add_one _
  have l0 : -134217729 ≤ n0 := by
    have : (-134217729 : ℝ) ≤ n0 := by linarith only [b0, P1]
    exact_mod_cast this
  have u0 : n0 ≤ 134217728 := by
    have : (n0 : ℝ) ≤ 134217728 := by linarith only [a0, P2]
    exact_mod_cast this
  have g : ∀ a : ℤ, |a| < 2 ^ 53 → OnGrid ((a : ℝ) * 2 ^ e) := fun a ha => ⟨a, e, rfl, ha, by omega⟩
  have g0 := g (6755399441055744 + n0) (by rw [abs_lt]; constructor <;> omega)
  have g1 := g (6755399441055744 + (n0 + 1)) (by rw [abs_lt]; constructor <;> omega)
  have hv : p + 6755399441055744 * 2 ^ e = (P + 6755399441055744) * 2 ^ e := by rw [hP]; ring
  rw [hv] at vs
  obtain ⟨s0, s1⟩ := roundAtM_between m g0 g1 (z := (P + 6755399441055744) * 2 ^ e)
    (mul_le_mul_of_nonneg_right (by push_cast; linarith only [a0]) hq.le)
    (mul_le_mul_of_nonneg_right (by push_cast; linarith only [b0]) hq.le)
  rw [← vs] at s0 s1
  have n0r : (-134217729 : ℝ) ≤ n0 := by exact_mod_cast l0
  have big : (2 : ℝ) ^ (52 + e) ≤ |val s| := by
    have h52 : (2 : ℝ) ^ (52 + e) = 4503599627370496 * 2 ^ e := by
      rw [zpow_add₀ (by norm_num)]; norm_num
    have h1 : 4503599627370496 * (2 : ℝ) ^ e ≤ val s :=
      (mul_le_mul_of_nonneg_right (by push_cast; linarith only [n0r]) hq.le).trans s0
    rw [h52, abs_of_nonneg (le_trans (by positivity) h1)]
    exact h1
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val fs) (52 + e) big
  rw [show 52 + e - 52 = e by ring] at hN
  set k : ℤ := N - 6755399441055744 with hk
  have hsk : val s = (6755399441055744 + k) * 2 ^ e := by rw [hN, hk]; push_cast; ring
  have k0 : n0 ≤ k := by
    rw [hsk] at s0
    have := le_of_mul_le_mul_right s0 hq
    push_cast at this
    have : (n0 : ℝ) ≤ k := by linarith only [this]
    exact_mod_cast this
  have k1 : k ≤ n0 + 1 := by
    rw [hsk] at s1
    have := le_of_mul_le_mul_right s1 hq
    push_cast at this
    have : (k : ℝ) ≤ n0 + 1 := by linarith only [this]
    exact_mod_cast this
  have kr0 : (n0 : ℝ) ≤ k := by exact_mod_cast k0
  have kr1 : (k : ℝ) ≤ n0 + 1 := by exact_mod_cast k1
  refine ⟨k, ?_, by omega, by omega, hsk, ?_⟩
  · rw [hP, ← sub_mul, abs_mul, abs_of_pos hq]
    refine mul_le_of_le_one_left hq.le ?_
    rw [abs_le]; constructor <;> linarith only [kr0, kr1, a0, b0]
  · have := toNatBits_mod_normal s fs N e hN (by omega) (by omega) (by omega)
    rw [this]; omega

/-- Schraudolph's fast path. -/
def schFn (wa : Nat) (name : String) : Fn1D := ⟨name, e2sFast64IR wa⟩

theorem schFn_runM (wa : Nat) (name : String) (m : Mode) (x : Binary64) :
    (schFn wa name).runM m x =
      e2sWord64 (ExecFloat.Binary.add (ExecFloat.Binary.mul x (d64 wa) m) (d64 wSchS) m) := by
  rfl

/-- **Schraudolph's trick in every mode**: within `1/16` of `2^z`, relatively, for `z` near `x·C/2^16`. -/
theorem sch_ratio (m : Mode) (name : String) {wa : Nat} {x : Binary64} {C z : ℝ} (hx : Fin64 x)
    (fa : Fin64 (d64 wa)) (va : val (d64 wa) = C) (hX : |val x| ≤ 1012) (hC : |C| ≤ 217707)
    (hXC : |val x * C| ≤ 66800000) (hz : |val x * C / 65536 - z| ≤ 1 / 128 - 1 / 10000) :
    Fin64 ((schFn wa name).runM m x) ∧
      |val ((schFn wa name).runM m x) - (2 : ℝ) ^ z| ≤ 1 / 16 * (2 : ℝ) ^ z := by
  rw [schFn_runM]
  obtain ⟨fp, ep, -⟩ := rm_mul m hx fa hX (B := 217707) (by rw [va]; exact hC) (by norm_num)
  rw [va] at ep
  have ep' := weakM ep
  set p := ExecFloat.Binary.mul x (d64 wa) m
  have hpd : |val p - val x * C| ≤ 1 / 10 := by
    rw [show (1 : ℝ) / 2 ^ 199 = 1 / 803469022129495137770981046170581301261101496891396417650688 by norm_num] at ep'
    linarith only [ep', hXC]
  have hpa : |val p| ≤ 66800001 := by have := abs_le_of_sub hpd; linarith only [this, hXC]
  obtain ⟨fS, vS⟩ : Fin64 (d64 wSchS) ∧ val (d64 wSchS) = 6755399441055744 := by
    have := of_decodes (w := wSchS) (q := 6755399441055744) (by decide +kernel)
    exact_mod_cast this
  obtain ⟨fs, vs⟩ := addM_spec m fp fS (by
    rw [vS]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744)]
    have : (66800001 : ℝ) + 6755399441055744 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [this, hpa])
  rw [vS] at vs
  obtain ⟨k, hk, -, -, -, hmod⟩ := shift_spec m (e := 0) (by norm_num) le_rfl (p := val p)
    (by rw [zpow_zero, mul_one]; norm_num; linarith only [hpa]) fs (by rw [zpow_zero, mul_one]; exact vs)
  rw [zpow_zero, mul_one] at hk
  have hk2 : |k| ≤ 66900000 := by
    have h1 := abs_le_of_sub hk
    have : |(k : ℝ)| ≤ 66900000 := by linarith only [h1, hpa]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  refine e2sWord64_spec hk2 hmod ?_
  obtain ⟨a1, a2⟩ := abs_le.1 hk
  obtain ⟨b1, b2⟩ := abs_le.1 hpd
  obtain ⟨c1, c2⟩ := abs_le.1 hz
  rw [abs_le]; constructor <;> norm_num at c1 c2 ⊢ <;> linarith only [a1, a2, b1, b2, c1, c2]

/-- `1/16`, relatively, is within `2^49` ulp. -/
theorem sch_ulp {y v : ℝ} (hv : 0 < v) (h : |y - v| ≤ 1 / 16 * v) : |y - v| ≤ 2 ^ (49 : ℤ) * ulp v := by
  refine h.trans ?_
  have hu := ulp_ge v
  rw [abs_of_pos hv] at hu
  have h1 : 1 / 16 * v = 2 ^ (49 : ℤ) * (2 ^ (-53 : ℤ) * v) := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
  rw [h1]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end Mathri.Exp2.Deg4
