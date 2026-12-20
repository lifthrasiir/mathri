/-
**The binary64 `asinpi_p0` is faithful** (`asp64F_faithful`), with and without FMA, with no axiom:

* `|x| < 2^-26`: `RN(x/RN(π))`. `x/RN(π)` lies above `x/π` by at most `0.703·2^-54` relative and
  `arcsin x/π` above `x/π` by at most `0.667·2^-54`, on the same side: `x/RN(π)` is within
  `0.703·2^-54` relative of `asinpi x` (`asp_tiny_real`);
* `2^-26 ≤ |x| < 1`: the fast path of `asin_cr` (`Mathri.Atan.sqAsinCRF_ziv`) times `1/π`, rounded
  (`Mathri.Atanpi.mulS_sum`);
* `±1`: `±1/2`, exact.
-/
module

public import Mathri.Atanpi.Spec64
public import Mathri.Atanpi.F64.AsinFn
import Mathri.Atan.F64.CR.SqSpec
import Mathri.Atan.F64.SpecKer
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Exact
import Mathri.Real.ArcsinTaylor
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

variable {fm : Bool}

open Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000

private theorem asinpiR_neg (t : ℝ) : asinpiR (-t) = -asinpiR t := by
  unfold asinpiR; rw [arcsin_neg, neg_div]

/-- `1/RN(π)` above `1/π` by at most `0.703·2^-54` relative. -/
private theorem ipi_close' :
    0 ≤ 2 ^ 48 / 884279719003555 - 1 / π ∧
      2 ^ 48 / 884279719003555 - 1 / π ≤ 703 / 1000 / 2 ^ 54 * (1 / π) := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hp : 0 < π := pi_pos
  have e : (2 : ℝ) ^ 48 / 884279719003555 - 1 / π =
      (π * 2 ^ 48 / 884279719003555 - 1) * (1 / π) := by field_simp
  rw [e]
  have hip : 0 < 1 / π := by positivity
  constructor
  · exact mul_nonneg (by norm_num at h1 ⊢; linarith only [h1]) hip.le
  · exact mul_le_mul_of_nonneg_right (by norm_num at h2 ⊢; linarith only [h2]) hip.le

/-- The tiny path on `0 < t ≤ 2^-26`. -/
private theorem asp_tiny_pos {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2 ^ 26) :
    |t / (884279719003555 / 2 ^ 48) - asinpiR t| ≤ 703 / 1000 / 2 ^ 54 * asinpiR t ∧
      0 ≤ asinpiR t := by
  obtain ⟨l, u⟩ := Mathri.Real.arcsin_taylor3 h0 (h1.trans (by norm_num))
  have ht2 : t ^ 2 ≤ 1 / 2 ^ 52 := by
    calc t ^ 2 ≤ (1 / 2 ^ 26) ^ 2 := pow_le_pow_left₀ h0.le h1 2
      _ = 1 / 2 ^ 52 := by norm_num
  have ht20 : 0 ≤ t ^ 2 := sq_nonneg t
  have a3 : t ^ 3 ≤ t * (1 / 2 ^ 52) := by
    rw [show t ^ 3 = t * t ^ 2 by ring]; exact mul_le_mul_of_nonneg_left ht2 h0.le
  have a5 : t ^ 5 ≤ t * (1 / 2 ^ 104) := by
    have : (t ^ 2) ^ 2 ≤ 1 / 2 ^ 104 := by
      calc (t ^ 2) ^ 2 ≤ (1 / 2 ^ 52) ^ 2 := pow_le_pow_left₀ ht20 ht2 2
        _ = 1 / 2 ^ 104 := by norm_num
    rw [show t ^ 5 = t * (t ^ 2) ^ 2 by ring]; exact mul_le_mul_of_nonneg_left this h0.le
  have a30 : 0 ≤ t ^ 3 := by positivity
  set s := arcsin t
  have hs0 : 0 ≤ s - t := by linarith only [l, a30]
  have hs1 : s - t ≤ 6668 / 10000 / 2 ^ 54 * t := by linarith only [u, a3, a5, h0]
  have hip : 0 < 1 / π := by positivity
  obtain ⟨d0, d1⟩ := ipi_close'
  set ip := 1 / π
  have hR : asinpiR t = s * ip := by unfold asinpiR; simp only [ip]; ring
  have e1 : t / (884279719003555 / 2 ^ 48) - s * ip =
      t * (2 ^ 48 / 884279719003555 - ip) - (s - t) * ip := by ring
  have g1 : 0 ≤ t * (2 ^ 48 / 884279719003555 - ip) := mul_nonneg h0.le d0
  have g2 : t * (2 ^ 48 / 884279719003555 - ip) ≤ t * (703 / 1000 / 2 ^ 54 * ip) :=
    mul_le_mul_of_nonneg_left d1 h0.le
  have g3 : 0 ≤ (s - t) * ip := mul_nonneg hs0 hip.le
  have g4 : (s - t) * ip ≤ 6668 / 10000 / 2 ^ 54 * t * ip := mul_le_mul_of_nonneg_right hs1 hip.le
  have g5 : t * ip ≤ s * ip := mul_le_mul_of_nonneg_right (by linarith only [hs0]) hip.le
  have g6 : 0 ≤ t * ip := mul_nonneg h0.le hip.le
  rw [hR, e1]
  refine ⟨?_, by linarith only [g5, g6]⟩
  rw [abs_le]; constructor <;> linarith only [g1, g2, g3, g4, g5, g6]

/-- The tiny path on `|X| ≤ 2^-26`. -/
private theorem asp_tiny_real {X : ℝ} (h : |X| ≤ 1 / 2 ^ 26) :
    |X / (884279719003555 / 2 ^ 48) - asinpiR X| ≤ 703 / 1000 / 2 ^ 54 * |asinpiR X| := by
  rcases lt_trichotomy X 0 with hn | h0 | hp
  · obtain ⟨k1, k2⟩ := asp_tiny_pos (t := -X) (by linarith only [hn])
      (by rw [abs_of_neg hn] at h; exact h)
    rw [asinpiR_neg] at k1 k2
    rw [abs_of_nonpos (a := asinpiR X) (by linarith only [k2]),
      show X / (884279719003555 / 2 ^ 48) - asinpiR X =
        -(-X / (884279719003555 / 2 ^ 48) - -asinpiR X) by ring, abs_neg]
    exact k1
  · subst h0; unfold asinpiR; simp
  · obtain ⟨k1, k2⟩ := asp_tiny_pos hp (by rw [abs_of_pos hp] at h; exact h)
    rw [abs_of_nonneg k2]; exact k1

/-- **The tiny path**: `RN(x/RN(π))` is faithful below `2^-26`. -/
private theorem asp64_tiny {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 26) :
    Fin64 (x / d64 wPIh) ∧
      |val (x / d64 wPIh) - asinpiR (val x)| ≤ 2 ^ (0 : ℤ) * ulp (asinpiR (val x)) := by
  obtain ⟨fp, vp⟩ := sp64_PIh
  obtain ⟨fd, vd⟩ := div_ok hx fp (by rw [vp]; norm_num) (by
    rw [vp, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 884279719003555 / 2 ^ 48), div_le_iff₀ (by norm_num)]
    linarith only [h])
  refine ⟨fd, ?_⟩
  rw [vd, vp, zpow_zero, one_mul]
  apply faithful
  have hu := ulp_ge (asinpiR (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have k := asp_tiny_real h
  linarith only [k, hu, abs_nonneg (asinpiR (val x))]

/-- `asinpi` of the positive `a`, `2^-26 ≤ a < 1`. -/
private theorem asp64K {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a < 1)
    (ht : (bits64 a).toNat < (0x3fe0000000000000#64).toNat → val a < 1 / 2)
    (hf : ¬ (bits64 a).toNat < (0x3fe0000000000000#64).toNat → 1 / 2 ≤ val a) :
    Fin64 (a64Sum (ap64MulS fm (sqAsinCRF fm a))) ∧
      |val (a64Sum (ap64MulS fm (sqAsinCRF fm a))) - asinpiR (val a)| ≤ ulp (asinpiR (val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  have hY0 : 0 ≤ arcsin (val a) := arcsin_nonneg.2 hA.le
  have hYa : val a ≤ arcsin (val a) := by
    have := sin_le hY0
    rwa [sin_arcsin (by linarith only [hA]) ha1.le] at this
  have hY2 : arcsin (val a) ≤ 7 / 2 := by
    linarith only [arcsin_le_pi_div_two (val a), pi_le_four]
  have hR : asinpiR (val a) = arcsin (val a) * (1 / π) := by unfold asinpiR; ring
  rw [hR]
  exact mulS_sum fm (sqAsinCRF_ziv fa ha0 ha1 ht hf) (by linarith only [hYa, ha0]) hY2

private theorem wa_half : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num

private theorem half_word' : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 :=
  of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel) |>.imp id
    (fun h => by rw [h]; push_cast; ring)

/-- `asinpi` off its domain, on `±0` and `±1`. -/
private theorem asp64F_ends : AsinpiEnds64 (asp64F fm) := by
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩
  · unfold asp64F; rw [sp64_absW]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
    have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact sp64_isNaN_nan
  · have h := sp64_zero hx h0
    have hw := toNatBits_lt64 x
    unfold asp64F; rw [sp64_absW, h]; norm_num
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63) with e | e <;>
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e] <;> decide +kernel
  · have e : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) =
        0x3ff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)
    unfold asp64F; rw [sp64_absW, e, ite_eq_right (by unfold wOne64; norm_num),
      ite_eq_left (by unfold wOne64; norm_num)]
    decide +kernel
  · have e : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) =
        0xbff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)
    unfold asp64F; rw [sp64_absW, e, ite_eq_right (by unfold wOne64; norm_num),
      ite_eq_left (by unfold wOne64; norm_num)]
    decide +kernel

/-- **`asinpi_p0` is faithful**, with and without FMA, with no axiom. -/
theorem asp64F_faithful : AsinpiSpec64 (asp64F fm) 0 := by
  refine ⟨fun x hx hx1 => ?_, asp64F_ends⟩
  unfold asp64F; rw [sp64_absW]
  split_ifs with h1 h2 h3
  · -- tiny: `x/RN(π)`
    refine asp64_tiny hx ?_
    have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
    rwa [sp64_wa_as, max_eq_left (by norm_num)] at this
  · -- main
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
    have hm := asp64K (fm := fm) fa
      (by rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← sp64_wa_one]; exact sp64_lt hn h1)
      (fun h => by rw [hb, hc] at h; rw [va, ← wa_half]; exact sp64_lt hn h)
      (fun h => by rw [hb, hc] at h; rw [va, ← wa_half]; exact sp64_le (by norm_num) (not_lt.1 h))
    rw [va] at hm
    exact sp64_odd asinpiR_neg hx hn hm.1 hm.2
  · -- `±1`: `±1/2`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    refine sp64_odd asinpiR_neg hx hn half_word'.1 ?_
    rw [he, sp64_wa_one, half_word'.2]
    unfold asinpiR
    rw [arcsin_one, show π / 2 / π = 1 / 2 by field_simp, sub_self, abs_zero]
    exact le_trans (by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) * |1 / 2|) (ulp_ge _)
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

end Mathri.Atanpi
