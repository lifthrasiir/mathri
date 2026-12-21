/-
`mathri_atanpif_in` encloses `atanpi x = arctan(x)/π` strictly in every rounding mode
(`atpInFn_spec`), under the axiom of `mathri_atanpif_cr` (`Mathri.TMD.atanpif_cell`) and the checks
of its instance (`Mathri.Atanpi.ATPOK`, `oddExcOKS`, `oddHardOKS`), with no other axiom:

* `4 ≤ |x| / 2^-149`, `|x| < 2^25`, `|x| ≠ 1`: the signed kernel of `mathri_atanpif_cr`, or the
  binary64 listed for the word of `x`, lies strictly inside the cell of `atanpi|x| ≥ 2^-149` with
  the sign of `x` (`odd_main_in`): its ends are those of `atanpi x`;
* `|x| = 1`: `[±1/4, ±1/4]`;
* `|x| = k·2^-149`, `k = 1, 2, 3`: `0 < atanpi|x| < 2^-149`, so `[+0, 2^-149]` or `[-2^-149, -0]`;
* `2^25 ≤ |x| < ∞`: `atanpi|x|` lies in the cell just below `1/2` with `1/2 - 2^-28`;
* `±0`, `±∞` and NaN as `AtanpiSpec32In` has them.
-/
module

public import Mathri.Atanpi.F32.IN.Fn
public import Mathri.Atanpi.F32.IN.Odd
import Mathri.Atanpi.F32.IN.Shell
public import Mathri.Atanpi.F32.CR.Spec
import Mathri.Real.ArcTiny
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.EndsX
import Mathri.F32.InMin
import Mathri.F32.Sign
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.F32 (endsW endsW_eq wordOf)

set_option exponentiation.threshold 2000

/-! ## The values -/

/-- `atanpi a ≥ 2^-149` from `a ≥ 4·2^-149`. -/
theorem atp_ge149 {a : ℝ} (h : 4 * (2 : ℝ) ^ (-149 : ℤ) ≤ a) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ atanpiR a := by
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  have hpi := pi_lt_d2
  have c4 : (2 : ℝ) ^ (-149 : ℤ) * 4 ≤ 1 / 8192 - (1 / 8192) ^ 3 / 2 := by norm_num
  unfold atanpiR
  rw [le_div_iff₀ pi_pos]
  have key : (2 : ℝ) ^ (-149 : ℤ) * 3.15 ≤ arctan a := by
    by_cases ha : a < 1 / 4096
    · have h0 : 0 < a := by linarith only [h, hp]
      have t := (Mathri.Real.arctan_tiny h0 ha).1
      have a2 : a * a ≤ 1 / 2 ^ 24 := by
        have : a * a ≤ (1 / 4096) * (1 / 4096) := mul_le_mul ha.le ha.le h0.le (by norm_num)
        linarith only [this]
      have a3 : a ^ 3 / 2 ≤ a * (1 / 2 ^ 25) := by
        have : a * (a * a) ≤ a * (1 / 2 ^ 24) := mul_le_mul_of_nonneg_left a2 h0.le
        have e : a ^ 3 = a * (a * a) := by ring
        linarith only [this, e]
      have : (2 : ℝ) ^ (-149 : ℤ) * 3.15 ≤ a - a * (1 / 2 ^ 25) := by
        have e : a - a * (1 / 2 ^ 25) = a * (1 - 1 / 2 ^ 25) := by ring
        rw [e]
        have : (2 : ℝ) ^ (-149 : ℤ) * 4 ≤ a := by linarith only [h]
        have g : (2 : ℝ) ^ (-149 : ℤ) * 3.15 ≤ (2 ^ (-149 : ℤ) * 4) * (1 - 1 / 2 ^ 25) := by
          nlinarith only [hp]
        exact g.trans (mul_le_mul_of_nonneg_right this (by norm_num))
      linarith only [this, t, a3]
    · have h1 := (Mathri.Real.arctan_tiny (t := 1 / 8192) (by norm_num) (by norm_num)).1
      have h2 := arctan_strictMono.monotone (show (1 / 8192 : ℝ) ≤ a by
        push Not at ha; linarith only [ha])
      have : (2 : ℝ) ^ (-149 : ℤ) * 3.15 ≤ 2 ^ (-149 : ℤ) * 4 := by
        have := mul_le_mul_of_nonneg_left (by norm_num : (3.15 : ℝ) ≤ 4) hp.le
        exact this
      linarith only [this, c4, h1, h2]
  have := mul_le_mul_of_nonneg_left hpi.le hp.le
  exact this.trans key

/-- `atanpi a < 2^-149` for `0 < a ≤ 3·2^-149`. -/
theorem atp_lt149 {a : ℝ} (h0 : 0 < a) (h : a ≤ 3 * (2 : ℝ) ^ (-149 : ℤ)) :
    atanpiR a < (2 : ℝ) ^ (-149 : ℤ) := by
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  have := arctan_lt_self h0
  have h3 := mul_lt_mul_of_pos_left pi_gt_three hp
  unfold atanpiR
  rw [div_lt_iff₀ pi_pos]
  linarith only [this, h, h3]

/-! ## The words -/

/-- The conditions of `atpInF` on the word `w` of `|x|`. -/
private theorem atpIn_conds (x : Binary32) :
    ((((wordOf x &&& 0x7fffffff#32) - 4#32).toNat < (0x4bfffffc#32).toNat) ↔
      4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4c000000) ∧
    ((wordOf x &&& 0x7fffffff#32) = 0x3f800000#32 ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) ∧
    ((((wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (3#32).toNat) ↔
      1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 3) := by
  refine ⟨(ax_sub_lt x 4#32 0x4bfffffc#32 (by decide)).trans ?_, ax_eq x 0x3f800000#32,
    (ax_sub_lt x 1#32 3#32 (by decide)).trans ?_⟩
  · rw [show (4#32).toNat = 4 from rfl, show (0x4bfffffc#32).toNat = 0x4bfffffc from rfl]
  · rw [show (1#32).toNat = 1 from rfl, show (3#32).toNat = 3 from rfl]
    omega

/-! ## The kernel path -/

/-- **`4·2^-149 ≤ |x| < 2^25`, `|x| ≠ 1`**: the ends of the signed kernel, or of the listed
binary64, enclose `atanpi x` strictly. -/
theorem atpIn_main {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {X E near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ATPOK W c2 c4 c6 d X near hard)
    (hax : Mathri.TMD.AtanpifCell near)
    (hexc : oddExcOKS atpExact E near 0x3f800000 = true) (hok : oddHardOKS near E hard = true)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4c000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0x3f800000) :
    F32.EnclX (F32.cpTail2FM m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (atpKerM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1
      (F32.cpTail2FM m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (atpKerM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).2.1
      (atanpiR (F32.val x)) := by
  have hx0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
  have hu32 := F32.bits32_lt x
  obtain ⟨fr, hV0, er⟩ := atpAbs_acc m h.inst h.poly hx (by omega) (by omega)
  have hV1 : atanpiR |F32.val x| ≤ 1 / 2 := by
    have := atanpiR_le_half |F32.val x|; rwa [abs_of_pos hV0] at this
  have hF : (2 : ℝ) ^ (-149 : ℤ) ≤ atanpiR |F32.val x| := by
    refine atp_ge149 ?_
    have := F32.abs_ge_word hx (k := 4) (by norm_num) hw0
    norm_num at this ⊢
    exact this
  unfold atpKerM
  rw [odd_mask hu32]
  exact odd_main_in m hu32 hw2 (by simp [atpExact]) (atp_sign hx hx0) (atanpiR_abs _) hV0
    (by linarith only [hV1]) hF (by norm_num : (6 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 49) (by norm_num) fr er
    (atp_ax hax hx (by omega) hw1 hw2) hexc h.cover hok
    (fun ys hp => by
      have hev := List.all_eq_true.1 (h.hardEval m) _ hp
      simpa only [decide_eq_true_eq] using hev)

/-! ## The exact values, the tiny inputs and the big ones -/

/-- **`|x| = 1`**: `[±1/4, ±1/4]`. -/
theorem atpIn_pm {x : Binary32} (hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) :
    F32.EnclX (atpPmF (wordOf x) 0x3e800000#32 0xbe800000#32).1
      (atpPmF (wordOf x) 0x3e800000#32 0xbe800000#32).2.1 (atanpiR (F32.val x)) := by
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3e800000) (q := 1 / 4) (by decide +kernel)
  obtain ⟨f2, v2⟩ := F32.of_decodes (w := 0xbe800000) (q := -(1 / 4)) (by decide +kernel)
  exact inPm_enclX (F := atanpiR) (a := 0x3e800000#32) (b := 0xbe800000#32) (q := 1 / 4)
    (q' := -(1 / 4))
    atanpiR_one (by rw [atanpiR_neg, atanpiR_one]) ⟨f1, by
      show F32.val (ExecFloat.Binary.ofNatBits 0x3e800000) = _
      rw [v1]; norm_num⟩
    ⟨f2, by
      show F32.val (ExecFloat.Binary.ofNatBits 0xbe800000) = _
      rw [v2]; norm_num⟩ hw

/-- **`|x| = k·2^-149`, `k = 1, 2, 3`**: `[+0, 2^-149]` or `[-2^-149, -0]`. -/
theorem atpIn_tiny {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 3) :
    F32.EnclX (atpTinyF (wordOf x)).1 (atpTinyF (wordOf x)).2.1 (atanpiR (F32.val x)) :=
  inTiny_enclX atanpiR_neg (fun a h0 h3 => ⟨by
    unfold atanpiR; exact div_pos (arctan_pos.2 h0) pi_pos, atp_lt149 h0 h3⟩) hx hw0 hw1

/-- **`2^25 ≤ |x| < ∞`**: the ends of `±(1/2 - 2^-28)` enclose `atanpi x` strictly. -/
theorem atpIn_half (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw : 0x4c000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    F32.EnclX (F32.tail2FM m (acpSgn (wordOf x) (f64w wAtpHalfLo))).1
      (F32.tail2FM m (acpSgn (wordOf x) (f64w wAtpHalfLo))).2.1 (atanpiR (F32.val x)) := by
  have hx0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
  have hA := (atp_word25 hx).2 hw
  obtain ⟨hv1, hv2⟩ := atanpiR_big hA
  obtain ⟨fz, vz⟩ := of_decodes (w := wAtpHalfLo) (q := 1 / 2 - 1 / 2 ^ 28) (by decide +kernel)
  have hz0 : 0 < val (f64w wAtpHalfLo) := by
    rw [show f64w wAtpHalfLo = ExecFloat.Binary.ofNatBits wAtpHalfLo from rfl, vz]; norm_num
  have hzv : val (f64w wAtpHalfLo) = 1 / 2 - 1 / 2 ^ 28 := by
    rw [show f64w wAtpHalfLo = ExecFloat.Binary.ofNatBits wAtpHalfLo from rfl, vz]; push_cast; ring
  have hu : wordOf x = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) := rfl
  rw [hu]
  obtain ⟨sf, sabs, ssg, -, -⟩ := sgn_spec (F32.bits32_lt x) fz hz0
  obtain ⟨g1, g2⟩ := g25_half
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hf : |atanpiR (F32.val x)| = atanpiR |F32.val x| := atanpiR_abs _
  refine F32.tail2M_enclX_cell_signed m (n := 126 * 2 ^ 24 - 1) sf ?_ ?_
    (ssg.trans (atp_sign hx hx0).symm) ?_ ?_ ?_ ?_
  · rw [sabs, hzv]; linarith only [hM]
  · rw [hf]
    have : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 - 1 / 2 ^ 26 := by norm_num
    exact this.trans hv1.le
  · rw [sabs, hzv, g1]; norm_num
  · rw [sabs, hzv, g2]; norm_num
  · rw [hf, g1]; exact hv1
  · rw [hf, g2]; exact hv2

/-! ## `mathri_atanpif_in` -/

/-- **`mathri_atanpif_in` in every mode**: the strict enclosure of `atanpi x`, from the checks of
`mathri_atanpif_cr`, its axiom, and the open-cell versions of its checks. -/
theorem atpInFn_spec {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {X E near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ATPOK W c2 c4 c6 d X near hard)
    (hax : Mathri.TMD.AtanpifCell near)
    (hexc : oddExcOKS atpExact E near 0x3f800000 = true) (hok : oddHardOKS near E hard = true)
    {H : ExHash} (hH : cpHashOK H E = true) (name : String) (m : Mode) :
    AtanpiSpec32In ((atpInFn W E H name).runM m) := by
  have hrun := atpInFn_runM m W hH name
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [hrun]
    have hfw := (F32.fin_iff_word x).1 hx
    have hfin : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by omega
    obtain ⟨c1, c2, c3⟩ := atpIn_conds x
    obtain ⟨-, d2, d3, -⟩ := atp_conds x
    unfold atpInF
    dsimp only
    by_cases ha : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4c000000
    · rw [ite_eq_left (c1.2 ha)]
      by_cases hone : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000
      · rw [ite_eq_left (c2.2 hone)]
        exact atpIn_pm hone
      · rw [ite_eq_right (fun e => hone (c2.1 e))]
        exact atpIn_main h hax hexc hok m hx ha.1 ha.2 hone
    · rw [ite_eq_right (fun e => ha (c1.1 e))]
      by_cases hs : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 3
      · rw [ite_eq_left (c3.2 hs)]
        exact atpIn_tiny hx hs.1 hs.2
      · rw [ite_eq_right (fun e => hs (c3.1 e))]
        by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
        · rw [ite_eq_left (d2.2 hz)]
          have h0 : F32.val x = 0 := (F32.val_word_sign x hx).2.2.2 hz
          have := F32.enclX_self hx
          rw [h0] at this ⊢
          rw [show atanpiR 0 = 0 by simp [atanpiR]]
          exact this
        · rw [ite_eq_right (fun e => hz (d2.1 e)), ite_eq_left (d3.2 hfin)]
          exact atpIn_half m hx (by omega)
  · rw [hrun]; unfold atpInF atpPmF; simp +decide only [ite_true, ite_false, endsW]
  · rw [hrun]; unfold atpInF atpPmF; simp +decide only [ite_true, ite_false, endsW]
  · rw [hrun]
    have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    obtain ⟨c1, c2, c3⟩ := atpIn_conds x
    obtain ⟨-, d2, d3, d4⟩ := atp_conds x
    unfold atpInF
    dsimp only
    rw [ite_eq_right (fun e => by have := (c1.1 e).2; omega),
      ite_eq_right (fun e => by have := c3.1 e; omega),
      ite_eq_right (fun e => by have := d2.1 e; omega),
      ite_eq_right (fun e => by have := d3.1 e; omega),
      ite_eq_right (fun e => by have := d4.1 e; omega)]
    decide
  · rw [hrun]
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 :=
      by_contra fun h' => (F32.val_word_sign x hx).2.2.1 h' h0
    obtain ⟨c1, c2, c3⟩ := atpIn_conds x
    obtain ⟨-, d2, d3, d4⟩ := atp_conds x
    unfold atpInF
    dsimp only
    rw [ite_eq_right (fun e => by have := (c1.1 e).1; omega),
      ite_eq_right (fun e => by have := c3.1 e; omega), ite_eq_left (d2.2 hz)]

end Mathri.Atanpi
