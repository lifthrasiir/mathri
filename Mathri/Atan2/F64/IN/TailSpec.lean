/-
The tail of the general case of the binary64 `atan2_in` (`Q = min/max > 2^-55`): the selection
between `cr`'s fast path and the accurate path's truncation (`Mathri.Atan.arc64InSel_encl`)
encloses the magnitude `a2G xpos inv (arctan Q)` strictly, by the axiom `Mathri.TMD.atan2_in_tmd`
(`a2TailIn_enclX`, `tmdIn_G64`). `A2AccInSpec` states what the accurate path must keep.
-/
module

public import Mathri.Atan2.F64.IN.Fn
public import Mathri.Atan2.Spec
import Mathri.Atan2.F64.Spec
import Mathri.Atan2.F64.IN.TMD
import Mathri.Atan2.F64.CR.TinyRound
import Mathri.Atan.F64.IN.Spec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.EndsX
import Mathri.F64.EndsS
import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Atan2

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Atan (A64CRWords A64K2OK wPI2h wPIh arc64InSel)

set_option exponentiation.threshold 2000

/-! ## The tail -/

/-- What the accurate path of `atan2_in` gives on the tail's inputs: ends of its truncation that
enclose `G` where no binary64 lies within `2^-224·G`. -/
def A2AccInSpec (acc : Binary64 → Binary64 → Bool → Bool → Binary64) : Prop :=
  ∀ (A B : Binary64) (xpos inv : Bool), Fin64 A → Fin64 B → 1 / 2 ≤ val B → val B < 1 →
    val A ≤ val B → 1 / 2 ^ 55 ≤ val A / val B →
    (∀ z : Binary64, Fin64 z → |a2G xpos inv (Real.arctan (val A / val B))| / 2 ^ 224 <
      |val z - a2G xpos inv (Real.arctan (val A / val B))|) →
    Encl (endsSF (acc A B xpos inv) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc A B xpos inv)))).1
      (endsSF (acc A B xpos inv) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc A B xpos inv)))).2
      (a2G xpos inv (Real.arctan (val A / val B)))

/-- On the tail's inputs `arctan(A/B) > 2^-55`: `A` lies a grid step above `B·2^-55`. -/
private theorem tail_atan_ge {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B) (hB1 : 1 / 2 ≤ val B)
    (hB2 : val B < 1) (hQ : 1 / 2 ^ 55 < val A / val B) :
    1 / 2 ^ 55 < Real.arctan (val A / val B) := by
  have hB0 : 0 < val B := lt_of_lt_of_le (by norm_num) hB1
  have hBA : val B < 2 ^ 55 * val A := by
    rw [lt_div_iff₀ hB0] at hQ; linarith only [hQ]
  have hA0 : 0 < val A := by linarith only [hBA, hB0]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fA) (-56) (by
    rw [abs_of_pos hA0]; norm_num; linarith only [hBA, hB1])
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fB) (-1) (by
    rw [abs_of_pos hB0]; norm_num; linarith only [hB1])
  have hu : (2 : ℝ) ^ ((-1 : ℤ) - 52) = 2 ^ 55 * 2 ^ ((-56 : ℤ) - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
  rw [hu] at hm
  set u : ℝ := (2 : ℝ) ^ ((-56 : ℤ) - 52) with hud
  have hu0 : 0 < u := two_zpow_pos _
  have hu1 : u = 1 / 2 ^ 108 := by rw [hud]; norm_num
  have hmn : (m : ℝ) < n := by
    rw [hm, hn] at hBA
    have : (m : ℝ) * u < n * u := by nlinarith only [hBA]
    exact lt_of_mul_lt_mul_right this hu0.le
  have hmn' : (m : ℝ) + 1 ≤ n := by
    have : m + 1 ≤ n := by exact_mod_cast hmn
    exact_mod_cast this
  -- `Q ≥ 2^-55 + 2^-108`
  have hAq : val B / 2 ^ 55 + u ≤ val A := by
    have h3 : ((m : ℝ) + 1) * u ≤ n * u := mul_le_mul_of_nonneg_right hmn' hu0.le
    have e : (m : ℝ) * (2 ^ 55 * u) / 2 ^ 55 = m * u := by field_simp
    have e2 : ((m : ℝ) + 1) * u = m * u + u := by ring
    rw [hn, hm, e, ← e2]
    exact h3
  have hQ0 : 1 / 2 ^ 55 + 1 / 2 ^ 108 < val A / val B := by
    rw [lt_div_iff₀ hB0]
    have : u * val B < u := by nlinarith only [hu0, hB2]
    rw [hu1] at this hAq
    linarith only [this, hAq]
  set Q := val A / val B
  by_cases hs : Q ≤ 1 / 2 ^ 54
  · have := (atan_tiny109 (lt_trans (by norm_num) hQ0) hs).2
    linarith only [this, hQ0]
  · push Not at hs
    have h1 := (atan_tiny109 (Q := 1 / 2 ^ 54) (by norm_num) le_rfl).2
    have h2 := Real.arctan_strictMono.monotone hs.le
    norm_num at h1 ⊢
    linarith only [h1, h2]

/-- The magnitude on the tail lies in `(2^-55, 4]`. -/
private theorem a2G_bnd {Q : ℝ} (h0 : 1 / 2 ^ 55 < Real.arctan Q) (h1 : Q ≤ 1) (xpos inv : Bool) :
    1 / 2 ^ 55 < a2G xpos inv (Real.arctan Q) ∧ a2G xpos inv (Real.arctan Q) ≤ 4 := by
  have hq := Real.arctan_strictMono.monotone h1
  rw [Real.arctan_one] at hq
  have hp := Real.arctan_lt_pi_div_two Q
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have hl : (1 : ℝ) / 2 ^ 55 < 1 := by norm_num
  unfold a2G
  cases xpos <;> cases inv <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    constructor <;> linarith only [hq, hp, p3, p4, hl, h0]

/-- **The tail encloses strictly**, given the accurate path and the axiom's gap. -/
theorem a2TailIn_enclX {W : A64CRWords} (hK : A64K2OK W)
    {acc : Binary64 → Binary64 → Bool → Bool → Binary64} (hacc : A2AccInSpec acc)
    {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B) (hB1 : 1 / 2 ≤ val B) (hB2 : val B < 1)
    (hAB : val A ≤ val B) (hQ : 1 / 2 ^ 55 < val A / val B) (xpos inv : Bool)
    (hax : ∀ z : Binary64, Fin64 z → |a2G xpos inv (Real.arctan (val A / val B))| / 2 ^ 224 <
      |val z - a2G xpos inv (Real.arctan (val A / val B))|) :
    EnclX (a2TailIn fm W acc A B xpos inv).1 (a2TailIn fm W acc A B xpos inv).2
      (a2G xpos inv (Real.arctan (val A / val B))) := by
  have hB0 : 0 < val B := lt_of_lt_of_le (by norm_num) hB1
  obtain ⟨hY0, hY4⟩ := a2G_bnd (tail_atan_ge fA fB hB1 hB2 hQ) ((div_le_one hB0).2 hAB) xpos inv
  have hYa : |a2G xpos inv (Real.arctan (val A / val B))| =
      a2G xpos inv (Real.arctan (val A / val B)) := abs_of_pos (lt_trans (by norm_num) hY0)
  have hE := Mathri.Atan.arc64InSel_encl (a2Fast_zin (fm := fm) hK fA fB hB1 hB2 hAB hQ.le xpos inv)
    (by rw [hYa]; exact hY0.le) (by rw [hYa]; linarith only [hY4])
    (hacc A B xpos inv fA fB hB1 hB2 hAB hQ.le hax)
  unfold a2TailIn
  refine enclX_of_ne hE (fun z fz e => ?_) ?_
  · have h := hax z fz
    rw [e, sub_self, abs_zero] at h
    have : 0 ≤ |a2G xpos inv (Real.arctan (val A / val B))| / 2 ^ 224 := by positivity
    linarith only [h, this]
  · rw [hYa]
    exact le_trans (by norm_num) hY0.le

/-- The axiom on the magnitude `a2F`. -/
theorem tmdIn_G64 {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0)
    (hx0 : val x ≠ 0) (h55 : 1 / 2 ^ 55 ≤ min |val y| |val x| / max |val y| |val x|) :
    ∀ z : Binary64, Fin64 z → a2F (val y) (val x) / 2 ^ 224 < |val z - a2F (val y) (val x)| := by
  intro z hz
  have h0 := a2F_nonneg (val y) (val x)
  have hs := atan2R_sgn64 hy hy0 hx0
  split_ifs at hs with hp
  · have h := Mathri.TMD.atan2_in_tmd y x hy hx hy0 hx0 h55 z hz
    rwa [hs, one_mul, abs_of_nonneg h0] at h
  · have h := Mathri.TMD.atan2_in_tmd y x hy hx hy0 hx0 h55 (-z) (neg_fin hz)
    rwa [hs, val_neg hz, abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg h0,
      show -val z - -1 * a2F (val y) (val x) = -(val z - a2F (val y) (val x)) by ring, abs_neg] at h

end Mathri.Atan2
