/-
The ratio arm of the no-FMA atan2pi point programs. Below 2^-60 the cubic
term is negligible. The absolute terms in the rounding bounds keep the
argument valid down to zero, including a subnormal quotient or product.
-/
module

public import Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Fn
public import Mathri.Atanpi.Atan2Spec
import all Mathri.Atanpi.F64.AnyMode.Atan2Spec
import all Mathri.Atanpi.F64.AnyMode.Mul
import all Mathri.Atan2.F64.AnyMode.Spec
import Mathri.F64.ModeDiv
import Mathri.F64.EFT
import Mathri.F64.Sign
import Mathri.F64.Special
import Mathri.Real.Atan
import Mathri.Real.Atan2

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma
open Mathri.IR Mathri.F64 Mathri.Atan2.F64.AnyMode Mathri.Atanpi Mathri.Atanpi.F64.AnyMode
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000
set_option maxRecDepth 16000

/-- The relative loss on replacing arctan by the identity. -/
private theorem ratio_tail {t : ℝ} (h : |t| ≤ 1 / 2^60) :
    |Real.arctan t - t| ≤ |t| / 2^120 := by
  obtain ⟨-, h1, -, h3⟩ := ao_atan (abs_nonneg t) (h.trans (by norm_num))
  have e : |Real.arctan t - t| = |t| - Real.arctan |t| := by
    rcases le_total 0 t with p | p
    · rw [abs_of_nonneg p] at h1 ⊢
      rw [abs_of_nonpos (sub_nonpos.2 h1), neg_sub]
    · rw [abs_of_nonpos p, Real.arctan_neg] at h1 ⊢
      rw [abs_of_nonneg (by linarith only [h1] : 0 ≤ Real.arctan t - t)]
      ring
  rw [e]
  refine h3.trans ?_
  have sq := pow_le_pow_left₀ (abs_nonneg t) h 2
  linarith only [mul_le_mul_of_nonneg_right sq (abs_nonneg t)]

/-- Rounding the quotient costs at most 9 output ulps before multiplying by
1/π. The rounded product fits within 16 ulps in all rounding modes. -/
private theorem ratio_err (m : Mode) {t c q : ℝ} (h : |t| ≤ 1 / 2^60)
    (hc : c = 5734161139222659 / 2^54) (hq : q = Model.roundAt fmt t m) :
    |q * c| ≤ 1 ∧
    |Model.roundAt fmt (q * c) m - Real.arctan t / Real.pi| ≤
      16 * ulp (Real.arctan t / Real.pi) := by
  let z := Real.arctan t / Real.pi
  have p := iv_pi
  have tail := ratio_tail h
  have close : |c - 1 / Real.pi| ≤ 1 / 2^55 := by
    rw [hc, abs_le]
    constructor <;> linarith only [(abs_le.1 iv_close).1, (abs_le.1 iv_close).2]
  have c3 : |c| ≤ 1 / 3 := by rw [hc]; norm_num
  have r : |t| ≤ 4 * |z| := by
    have trs := abs_sub_abs_le_abs_sub t (Real.arctan t)
    rw [abs_sub_comm] at trs
    have a : |z| = |Real.arctan t| * (1 / Real.pi) := by
      dsimp [z]
      rw [abs_div, abs_of_pos Real.pi_pos]
      ring
    rw [a]
    linarith only [trs, tail, mul_le_mul_of_nonneg_left p.1 (abs_nonneg (Real.arctan t)), abs_nonneg t]
  have eh : 2 * η ≤ ulp z := by
    obtain ⟨k, hk, hu, -⟩ := ulp_spec z
    rw [hu]
    exact le_trans (le_of_eq (by norm_num [η] : 2 * η = (2 : ℝ)^(-1074 : ℤ)))
      (zpow_le_zpow_right₀ (by norm_num) hk)
  have eu : |t| ≤ 2^55 * ulp z := by
    have e := ulp_ge z
    rw [show (2 : ℝ)^(-53 : ℤ) = 1 / 2^53 by norm_num] at e
    linarith only [e, r]
  have hu : 0 ≤ ulp z := le_trans (by unfold η; positivity) eh
  have eq : |q - t| ≤ 2 * u * |t| + 2 * η := by rw [hq]; exact roundAtM_err m t
  have eq9 : |q - t| ≤ 9 * ulp z := by
    rw [show u = 1 / 2^53 by norm_num [u]] at eq
    refine eq.trans ((add_le_add (mul_le_mul_of_nonneg_left eu (by positivity)) eh).trans ?_)
    exact le_of_eq (by ring)
  have qc : |q * c| ≤ (|q - t| + |t|) * (1 / 3) := by
    rw [abs_mul]
    apply mul_le_mul _ c3 (abs_nonneg _) (by positivity)
    simpa only [sub_add_cancel] using abs_add_le (q - t) t
  refine ⟨qc.trans ?_, ?_⟩
  · norm_num [u, η] at eq
    linarith only [h, eq]
  have a := roundAtM_err m (q * c)
  rw [show u = 1 / 2^53 by norm_num [u]] at a
  have r1 : |Model.roundAt fmt (q * c) m - q * c| ≤ 5 * ulp z := by
    have b1 : |q * c| ≤ 2^54 * ulp z := by linarith only [qc, eq9, eu, hu]
    refine a.trans ((add_le_add (mul_le_mul_of_nonneg_left b1 (by positivity)) eh).trans ?_)
    exact le_of_eq (by ring)
  have r2 : |q * c - t * c| ≤ 3 * ulp z := by
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul eq9 c3 (abs_nonneg _) (by positivity)).trans (by linarith)
  have r3 : |t * c - t / Real.pi| ≤ ulp z := by
    rw [show t / Real.pi = t * (1 / Real.pi) by ring, ← mul_sub, abs_mul]
    exact (mul_le_mul eu close (abs_nonneg _) (by positivity)).trans (by linarith)
  have r4 : |t / Real.pi - z| ≤ ulp z := by
    dsimp only [z]
    rw [← sub_div, abs_div, abs_of_pos Real.pi_pos, abs_sub_comm]
    refine (div_le_self (abs_nonneg _) (by linarith only [Real.pi_gt_three] : 1 ≤ Real.pi)).trans ?_
    change _ ≤ ulp z
    linarith only [eu, tail, hu]
  change |Model.roundAt fmt (q * c) m - z| ≤ 16 * ulp z
  linarith only [r1, r2, r3, r4, hu, abs_sub_le (Model.roundAt fmt (q * c) m) (q * c) z,
    abs_sub_le (q * c) (t * c) z, abs_sub_le (t * c) (t / Real.pi) z]

/-- For positive x and the y word more than 61 exponents below x. -/
theorem ratio_spec (m : Mode) {x y : Binary64} (ox : aoOk x = true) (oy : aoOk y = true)
    (hx : 0 < val x) (gap : (absW y).toNat + 61 * 2^52 < (absW x).toNat) :
    let r := ExecFloat.Binary.mul (ExecFloat.Binary.div y x m) (d64 wIvH) m
    Fin64 r ∧ |val r - atan2piR (val y) (val x)| ≤ 16 * ulp (atan2piR (val y) (val x)) := by
  obtain ⟨fx, x0, -, -, vx⟩ := ao_ok ox
  obtain ⟨fy, -, -, -, vy⟩ := ao_ok oy
  have h : |val y / val x| ≤ 1 / 2^60 := by
    have g := a2_gap gap
    rw [← vx, ← vy] at g
    rw [abs_div, div_le_iff₀ (abs_pos.2 x0)]
    linarith only [g]
  obtain ⟨fq, vq⟩ := divM_spec m fy fx x0 (h.trans (by norm_num))
  obtain ⟨fc, vc, -⟩ := iv_const
  obtain ⟨b, e⟩ := ratio_err m h vc vq
  obtain ⟨fr, vr⟩ := mulM_spec m fq fc (b.trans (by norm_num))
  dsimp only [atan2piR, Mathri.Real.atan2R]
  rw [ite_eq_left hx]
  refine ⟨fr, ?_⟩
  rw [show d64 wIvH = ExecFloat.Binary.ofNatBits wIvH from rfl, vr]
  exact e

end Mathri.Atanpi.F64.AnyMode.NoFma
