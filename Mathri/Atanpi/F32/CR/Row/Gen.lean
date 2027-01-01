/-
`mathri_atanpif_cr` (docs/atanpif.md, "Rows"): the program of `mathri_atanf_cr` (`Mathri.Atan.Row.ir`)
on the rows of `arctan(·)/π`, in the caller's rounding mode, with `x·RN(1/π)` below `2^-25` and
`±(1/2 - 2^-28)` from `2^25` on; the program of `Mathri.Atanpi.F32.CR.Gen` elsewhere, called as a cold
function. Correctly rounded in every rounding mode under `Mathri.TMD.atanpif_cell` (`spec`).
-/
module

public import Mathri.Atanpi.F32.CR.Row.Rows
public import Mathri.Atanpi.F32.CR.Gen
import Mathri.Atan.F32.CR.CellPoly.Spec
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.CellNeg
import Mathri.F32.InM1
import Mathri.F64.Mode
import Mathri.Real.ArcTiny
import Mathri.F32.Dual
import Mathri.F32.Decode
import Mathri.F32.Interval
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Atanpi.F32.CR.Row.Gen

open Mathri.IR Mathri.F64 Mathri.Atanpi Mathri.Atan.Row Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (wordOf)
open Mathri.Atan (acpInCellS acpInCellS_spec)

/-- `x·RN(1/π)` below `2^-25`, `±(1/2 - 2^-28)` from `2^25` on. -/
def E : Ends := ⟨0x33000000#32, 0x4c000000#32, wAtpInvPi, wAtpHalfLo⟩

/-- `mathri_atanpif_cr`. -/
def fn : Fn1 := ⟨"mathri_atanpif_cr", ir Data.T E (CR.Gen.fn.cold "atanpif_cr_slow" (v# 1))⟩

theorem fn_runM (m : Mode) (x : Binary32) : fn.runM m x = model m Data.T E (CR.Gen.fn.runM m) x :=
  ir_evalM m (by decide +kernel) E _ _ (fun _ _ => rfl) x

/-- What is left to the slow path: not finite, or between the ends. -/
theorem mid (x : Binary32) : Mid E (wordOf x &&& 0x7fffffff#32) ↔
    0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4c000000 ∨
      0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := mid_iff (by decide) x

theorem k0_ok : |1 / Real.pi * 2 ^ 256 - Data.k0| ≤ ((2 ^ 130 : ℕ) : ℝ) := by
  obtain ⟨h1, h2⟩ := FloatLib.Numerics.Enclosure.contains_piQuarter 80
  have c : ((Data.k0 : ℚ) - 2 ^ 130) * (4 * (FloatLib.Numerics.Enclosure.piQuarter 80).hi) ≤ 2 ^ 256 ∧
      2 ^ 256 ≤ ((Data.k0 : ℚ) + 2 ^ 130) * (4 * (FloatLib.Numerics.Enclosure.piQuarter 80).lo) ∧
      0 ≤ (Data.k0 : ℚ) - 2 ^ 130 := by decide +kernel
  obtain ⟨c1, c2, c3⟩ := c
  have c1' : ((Data.k0 : ℝ) - 2 ^ 130) * (4 * (FloatLib.Numerics.Enclosure.piQuarter 80).hi) ≤ 2 ^ 256 := by
    exact_mod_cast c1
  have c2' : (2 : ℝ) ^ 256 ≤ ((Data.k0 : ℝ) + 2 ^ 130) * (4 * (FloatLib.Numerics.Enclosure.piQuarter 80).lo) := by
    exact_mod_cast c2
  have c3' : 0 ≤ (Data.k0 : ℝ) - 2 ^ 130 := by exact_mod_cast c3
  have hp := Real.pi_pos
  have d1 := mul_le_mul_of_nonneg_left (by linarith only [h2] :
    Real.pi ≤ 4 * (FloatLib.Numerics.Enclosure.piQuarter 80).hi) c3'
  have d2 := mul_le_mul_of_nonneg_left (by linarith only [h1] :
    4 * (FloatLib.Numerics.Enclosure.piQuarter 80).lo ≤ Real.pi)
    (by linarith only [c3', (by positivity : (0 : ℝ) ≤ 2 ^ 130)] : 0 ≤ (Data.k0 : ℝ) + 2 ^ 130)
  push_cast
  rw [one_div_mul_eq_div, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith only [c1', c2', d1, d2]

/-- At `±1` the program returns what the one it calls elsewhere does, `±1/4`, in every mode. -/
private theorem at_one (m : Mode) : ∀ w ∈ [0x3f800000, 0xbf800000],
    model m Data.T E id (ExecFloat.Binary.ofNatBits w) = 
      atpF m Mathri.Atan.F32.CR.CellPoly.Gen.W CR.Data.X (ExecFloat.Binary.ofNatBits w) := by
  cases m <;> decide +kernel

private theorem one (m : Mode) (f : Binary32 → Binary32) {x : Binary32}
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) : model m Data.T E f x = CR.Gen.fn.runM m x := by
  have h32 := F32.bits32_lt x
  have hx := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  have e : model m Data.T E f x = model m Data.T E id x := by
    unfold model
    dsimp only
    rw [ite_eq_left ((range_iff _).2 (by rw [F32.ax_toNat, hw]; norm_num)),
      ite_eq_left ((range_iff _).2 (by rw [F32.ax_toNat, hw]; norm_num))]
  unfold CR.Gen.fn
  rw [e, atpFn_runM m _ CR.Gen.hashOK, hx]
  refine at_one m _ ?_
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0x3f800000 ∨
    ExecFloat.Binary.toNatBits x = 0xbf800000) with h | h <;> rw [h] <;> decide

private theorem fast (m : Mode) (f : Binary32 → Binary32) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0x3f800000) :
    F32.IsRound m (atanpiR (F32.val x)) (model m Data.T E f x) := by
  have p1 := Real.pi_gt_three
  have p2 := Real.pi_lt_four
  have h4 : 1 / 4 ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos p2.le
  have h := model_isRound m (T := Data.T) (E := E) (κ := 1 / Real.pi) (by positivity) f hx (fun w hw => by
    rw [hw] at hw0 hw1 hw2
    refine inCell_of_near m rows k0_ok (by norm_num) h4
      ((div_le_one Real.pi_pos).2 (by linarith only [p1])) near hw0 hw1 ?_
    obtain ⟨f, v, b⟩ := abs32_word hw0 hw1
    have h2 := abs32_ge hw0
    have h3 := abs32_lt hw1
    have := Mathri.TMD.atanpif_cell _ f (by rw [v]; exact lt_of_lt_of_le (by norm_num) h2)
      (by rw [v]; exact h3.trans (by norm_num)) (by rw [b]; exact hw2)
    rw [b] at this
    unfold Mathri.TMD.atanpifCellB at this
    rw [v] at this
    simp only [one_div_mul_eq_div]
    simp only [one_div_mul_eq_div] at this
    exact this) hw0 hw1
  rwa [one_div_mul_eq_div] at h

/-! ## Tiny arguments -/

/-- `x·RN(1/π)`. -/
private def tinyK (m : Mode) (x : Binary32) : Binary64 := mul64M m (extM m x) (f64w wAtpInvPi)

/-- At the axiom's listed inputs below `2^-25`, of either sign, `tinyK` is in the listed cell. -/
private theorem tiny_near : (Mathri.TMD.atanpifCellNear.all fun p => decide (0x33000000 ≤ p.1) ||
    allModes.all fun m => acpInCellS false p.2 (tinyK m (ExecFloat.Binary.ofNatBits p.1)) &&
      acpInCellS true p.2 (tinyK m (ExecFloat.Binary.ofNatBits (p.1 + 2 ^ 31)))) = true := by
  decide +kernel

private theorem tinyK_acc (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| ≤ 1 / 2 ^ 25) : Fin64 (tinyK m x) ∧
      |val (tinyK m x) - atanpiR (F32.val x)| ≤ 1 / 2 ^ 49 * |atanpiR (F32.val x)| := by
  obtain ⟨fe, ve⟩ := ext_spec hx
  obtain ⟨fk, k1⟩ := invPi_word
  have ha : 0 < |F32.val x| := abs_pos.2 h0
  have hge : (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val x| := F32.abs_ge_m149 hx h0
  unfold tinyK
  rw [extM_eq m hx]
  have hp := Real.pi_pos
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  -- `|x·K - x/π|`
  set v := F32.val x
  set K := val (f64w wAtpInvPi)
  have hq : 1 / 3.5 ≤ 1 / Real.pi :=
    one_div_le_one_div_of_le hp (Real.pi_lt_d2.le.trans (by norm_num))
  have hK4 : 1 / 4 ≤ K := by
    have h2 := (abs_le.1 k1).1
    have h3 : (1 : ℝ) / 2 ^ 55 ≤ 1 / 3.5 - 1 / 4 := by norm_num
    linarith only [h2, h3, hq]
  have hK1 : K ≤ 1 := by
    have : 1 / Real.pi ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) p3.le
    have h2 := (abs_le.1 k1).2
    have h3 : (1 : ℝ) / 2 ^ 55 ≤ 1 / 3 := by norm_num
    linarith only [this, h2, h3]
  have hz : |v * K| = |v| * K := by rw [abs_mul, abs_of_pos (by linarith only [hK4] : 0 < K)]
  have hr : |val (extF x) * K| ≤ 2 ^ (1023 : ℤ) := by
    rw [ve, hz]
    calc |v| * K ≤ 1 / 2 ^ 25 * 1 := mul_le_mul h1 hK1 (by linarith only [hK4]) (by positivity)
      _ ≤ 2 ^ (0 : ℤ) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fz, vz⟩ := mulM_spec m fe fk hr
  refine ⟨fz, ?_⟩
  have e1 := roundAtM_relErr m (z := val (extF x) * K) (by
    rw [ve, hz]
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-149 : ℤ) * (1 / 4) := by
          rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ |v| * K := mul_le_mul hge hK4 (by norm_num) ha.le)
  rw [← vz, ve, hz] at e1
  have e2 : |v * K - v * (1 / Real.pi)| ≤ |v| * (1 / 2 ^ 55) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left k1 ha.le
  have e3 := Mathri.Real.arctan_sub_le (t := v) (lt_of_le_of_lt h1 (by norm_num))
  have e4 : |v| ^ 3 ≤ |v| * (1 / 2 ^ 50) := by
    have := pow_le_pow_left₀ ha.le h1 2
    calc |v| ^ 3 = |v| * |v| ^ 2 := by ring
      _ ≤ |v| * (1 / 2 ^ 50) := mul_le_mul_of_nonneg_left (this.trans (by norm_num)) ha.le
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu] at e1
  unfold atanpiR
  obtain ⟨q, hqd⟩ : ∃ q, 1 / Real.pi = q := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [← hqd]; positivity
  rw [hqd] at e2 hq k1
  rw [div_eq_mul_one_div, hqd, abs_mul, abs_of_pos hq0]
  have a1 := abs_sub_abs_le_abs_sub v (Real.arctan v)
  rw [abs_sub_comm] at a1
  -- everything over `P = |v|·q`
  have hP : |v| ≤ 4 * (|v| * q) := by
    have := mul_le_mul_of_nonneg_left hq ha.le
    linarith only [this, ha]
  have hA : |v| * q - |v| * (1 / 2 ^ 51) * q ≤ |Real.arctan v| * q := by
    rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [a1, e3, e4]) hq0.le
  have hB : |v * q - Real.arctan v * q| ≤ |v| * (1 / 2 ^ 51) * q := by
    rw [← sub_mul, abs_mul, abs_of_pos hq0, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [e3, e4]) hq0.le
  have hC : |v| * K ≤ |v| * q + |v| * (1 / 2 ^ 55) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 k1).2]) ha.le
  have t1 := abs_sub_le (val (mul64M m (extF x) (f64w wAtpInvPi))) (v * K) (Real.arctan v * q)
  have t2 := abs_sub_le (v * K) (v * q) (Real.arctan v * q)
  have hP0 : 0 < |v| * q := mul_pos ha hq0
  have e1' : |val (mul64M m (extF x) (f64w wAtpInvPi)) - v * K| ≤ 1 / 2 ^ 52 * (|v| * K) := e1
  linarith only [t1, t2, e1', e2, hA, hB, hC, hP, hP0]

/-- **`0 < |x| < 2^-25`**: `x·RN(1/π)` rounds like `atanpi x` in every mode. -/
private theorem tiny (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000) :
    F32.IsRound m (atanpiR (F32.val x)) (outerF m E x) := by
  have hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    have := F32.word_nonzero hx h0; omega
  have h1 : |F32.val x| ≤ 1 / 2 ^ 25 := by
    have c := (F32.word_cmp32 hx (c := 0x33000000) (by norm_num)).1 hw
    have cv : F32.wordAbs32 0x33000000 = 1 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
    rw [cv] at c; exact c.le
  have hl : (wordOf x &&& 0x7fffffff#32).toNat < E.lo.toNat := by rw [F32.ax_toNat]; exact hw
  have he : outerF m E x = rndM m (tinyK m x) := by
    unfold outerF; rw [ite_eq_left hl]; rfl
  rw [he]
  obtain ⟨fz, ez⟩ := tinyK_acc m hx h0 h1
  have sg := atp_sign hx h0
  have hV : 0 < |atanpiR (F32.val x)| := by
    rw [atanpiR_abs]; exact div_pos (Real.arctan_pos.2 (abs_pos.2 h0)) Real.pi_pos
  have hV2 := atanpiR_le_half (F32.val x)
  have hax := atp_ax Mathri.TMD.atanpif_cell hx hw0 (by omega) (by omega)
  rw [← atanpiR_abs] at hax
  have ax' := abs_le.1 ez
  have n1 := abs_sub_abs_le_abs_sub (val (tinyK m x)) (atanpiR (F32.val x))
  have n2 := abs_sub_abs_le_abs_sub (atanpiR (F32.val x)) (val (tinyK m x))
  rw [abs_sub_comm] at n2
  have hs : val (tinyK m x) < 0 ↔ atanpiR (F32.val x) < 0 := by
    constructor
    · intro h; by_contra hc
      rw [abs_of_nonneg (not_lt.1 hc)] at ax' hV
      linarith only [ax'.1, h, hV]
    · intro h
      rw [abs_of_neg h] at ax' hV
      linarith only [ax'.2, h, hV]
  cases hlk : Mathri.TMD.atanpifCellNear.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
  | none =>
    rw [hlk] at hax
    obtain ⟨n, a, b⟩ := hax
    refine F32.isRound_of_cell_signed m n fz ?_ hs ?_ ?_ ?_ ?_ ?_
    · intro h; rw [h] at n2 ez; rw [abs_zero] at n2; linarith only [n2, ez, hV]
    · have : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
      linarith only [this, n1, ez, hV2, hV]
    · linarith only [a, n2, ez]
    · linarith only [b, n1, ez]
    · linarith only [a, hV]
    · linarith only [b, hV]
  | some n =>
    rw [hlk] at hax
    have h := List.all_eq_true.1 tiny_near _ (mem_of_lookup hlk)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    have h := List.all_eq_true.1 (h.resolve_left (by omega)) m (mem_allModes m)
    rw [Bool.and_eq_true] at h
    have h32 := F32.bits32_lt x
    have hc : ∃ neg, acpInCellS neg n (tinyK m x) = true := by
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hp | hp
      · have e : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
          rw [Nat.mod_eq_of_lt hp, ExecFloat.Binary.ofNatBits_toNatBits]
        exact ⟨false, by rw [e]; exact h.1⟩
      · have e : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31) := by
          rw [show ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 = ExecFloat.Binary.toNatBits x by omega,
            ExecFloat.Binary.ofNatBits_toNatBits]
        exact ⟨true, by rw [e]; exact h.2⟩
    obtain ⟨neg, hc⟩ := hc
    obtain ⟨-, -, z0, z1, z2, zm⟩ := acpInCellS_spec hc
    exact F32.isRound_of_cell_signed m n fz z0 hs zm z1 z2 hax.1 hax.2

/-- **`mathri_atanpif_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.atanpif_cell`. -/
theorem spec (m : Mode) : AtanpiSpec32RM m (fn.runM m) := by
  rw [show fn.runM m = model m Data.T E (CR.Gen.fn.runM m) from funext (fn_runM m)]
  obtain ⟨s0, s1, s2, s3, s4⟩ := CR.Gen.spec m
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases h : 0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000
    · by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000
      · rw [one m _ h1]; exact s0 x hx h0
      · exact fast m _ hx h.1 h.2 h1
    by_cases hm : Mid E (wordOf x &&& 0x7fffffff#32)
    · rw [model_slow _ _ _ h hm]; exact s0 x hx h0
    rw [model_ends _ _ _ h hm]
    rw [mid] at hm
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x33000000 with ht | ht
    · exact tiny m hx h0 ht
    · have hl : ¬ (wordOf x &&& 0x7fffffff#32).toNat < E.lo.toNat := by
        rw [F32.ax_toNat]; exact not_lt.2 ht
      unfold outerF
      rw [ite_eq_right hl]
      exact atp_half m hx (by omega)
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [model_slow _ _ _ (by omega) (by rw [mid]; omega)]; exact s1 x hx
  · rw [model_slow _ _ _ (by decide) (by decide)]; exact s2
  · rw [model_slow _ _ _ (by decide) (by decide)]; exact s3
  · have hw := F32.word_zero hx h0
    have h32 := F32.bits32_lt x
    rw [model_ends _ _ _ (by omega) (by rw [mid]; omega)]
    have hx' := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
    have z : ∀ w ∈ [0, 0x80000000], outerF m E (ExecFloat.Binary.ofNatBits w) = ExecFloat.Binary.ofNatBits w := by
      cases m <;> decide +kernel
    rw [hx']
    refine z _ ?_
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) with h | h <;>
      rw [h] <;> decide

/-- `mathri_atanpif_cr` in round-to-nearest, as the family promises (`Mathri.Atanpi.atanpif`). -/
def cr : CertifiedAtanpifCR where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.CR.Row.Gen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸
    atanpiSpec32CR_of_RM (spec .nearest)

end Mathri.Atanpi.F32.CR.Row.Gen
