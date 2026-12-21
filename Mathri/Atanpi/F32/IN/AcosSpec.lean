/-
`mathri_acospif_in` encloses `acospi x = arccos(x)/π` strictly in every rounding mode
(`aqpInFn_spec`), under the axiom of `mathri_acospif_cr` (`Mathri.TMD.acospif_cell`) and the checks
of its instance (`Mathri.Atanpi.AQPOK`, `posExcOKS`, `posHardOKS`), with no other axiom:

* `2^-25 ≤ |x| < 1`: the kernel of `mathri_acospif_cr`, or the binary64 listed for the word of `x`,
  lies strictly inside the cell of `acospi x ≥ 2^-149` (`pos_main_in`): its ends are those of
  `acospi x`;
* `0 < |x| < 2^-25`: `acospi x` lies in the cell of the 25-bit grid next to `1/2` on its side
  (`Mathri.Atanpi.aqp_tiny_cell`), which holds `1/2 - 2^-28` (`x > 0`) or `1/2 + 2^-27` (`x < 0`);
* `±0`: `[1/2, 1/2]`; `1`: `[+0, +0]`; `-1`: `[1, 1]`; NaN, `±∞` and `|x| > 1` as `AcospiSpec32In`
  has them.
-/
module

public import Mathri.Atanpi.F32.IN.AcosFn
public import Mathri.Atanpi.F32.IN.Pos
public import Mathri.Atanpi.F32.CR.AcosSpec
import Mathri.Atanpi.F32.IN.Odd
import Mathri.Atanpi.F32.IN.Shell
import Mathri.Atanpi.F32.CR.AsinSpec
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.EndsX
import Mathri.F32.Sign
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.F32 (endsW wordOf)

set_option exponentiation.threshold 2000

/-! ## The values -/

/-- `acospi x ≥ 2^-149` for the finite binary32 `x ≤ 1 - 2^-24`. -/
theorem acp_ge149 {v : ℝ} (hv : v ≤ 1 - 1 / 2 ^ 24) (hv1 : -1 ≤ v) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ acospiR v := by
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  have hpi := pi_lt_d2
  have hc : (2 : ℝ) ^ (-149 : ℤ) * 3.15 ≤ 1 / 2 ^ 12 := by norm_num
  generalize (2 : ℝ) ^ (-149 : ℤ) = t at *
  set y := arccos v with hy
  have hy0 : 0 ≤ y := arccos_nonneg v
  have hcos : v = cos y := (cos_arccos hv1 (by linarith only [hv])).symm
  have h1 := one_sub_sq_div_two_le_cos (x := y)
  have hy12 : 1 / 2 ^ 12 ≤ y := by
    by_contra hlt
    push Not at hlt
    have : y * y < 1 / 2 ^ 12 * (1 / 2 ^ 12) := mul_self_lt_mul_self hy0 hlt
    have e : y ^ 2 = y * y := by ring
    rw [← hcos] at h1
    linarith only [h1, this, e, hv, (by norm_num : (1 : ℝ) / 2 ^ 12 * (1 / 2 ^ 12) = 1 / 2 ^ 24)]
  unfold acospiR
  rw [le_div_iff₀ pi_pos]
  have := mul_le_mul_of_nonneg_left hpi.le hp.le
  linarith only [this, hc, hy12]

/-- A finite binary32 below the word of `1` is at most `1 - 2^-24`. -/
theorem acp_le {x : Binary32} (hx : F32.Fin32 x)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) : F32.val x ≤ 1 - 1 / 2 ^ 24 := by
  have c := F32.word_cmp32 hx (c := 0x3f7fffff) (by norm_num)
  have cv : F32.wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by unfold F32.wordAbs32; norm_num
  rw [cv] at c
  have : |F32.val x| ≤ 1 - 1 / 2 ^ 24 := by
    rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f7fffff ∨
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f7fffff) with e | e
    · exact (c.1 e).le
    · exact (c.2.1 e).le
  exact (le_abs_self _).trans this

/-- The ends of a binary64 inside the cell `n` of a positive `v ≥ 2^-149`. -/
private theorem aqp_ends_cell (m : Mode) {w : ℕ} {q : ℚ} (hd : decodes w q = true) {v : ℝ} (n : ℕ)
    (hq1 : F32.g25 n < q) (hq2 : (q : ℝ) < F32.g25 (n + 1)) (hq : (q : ℝ) ≤ 1)
    (hv1 : F32.g25 n < v) (hv2 : v < F32.g25 (n + 1)) (hF : (2 : ℝ) ^ (-149 : ℤ) ≤ v) :
    F32.EnclX (F32.tail2FM m (f64w w)).1 (F32.tail2FM m (f64w w)).2.1 v := by
  obtain ⟨fz, vz⟩ := of_decodes hd
  have hv : val (f64w w) = q := by
    rw [show f64w w = ExecFloat.Binary.ofNatBits w from rfl, vz]
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hg := g25_nonneg n
  have hq0 : 0 < (q : ℝ) := by linarith only [hg, hq1]
  have hv0 : 0 < v := by linarith only [hg, hv1]
  refine odd_ends_cell m fz (n := n) ?_ (by rw [abs_of_pos hv0]; exact hF) ?_ ?_ ?_ ?_ ?_
  · rw [hv, abs_of_pos hq0]; linarith only [hq, hM]
  · rw [hv]
    exact ⟨fun h => absurd h (not_lt.2 hq0.le), fun h => absurd h (not_lt.2 hv0.le)⟩
  · rw [hv, abs_of_pos hq0]; exact hq1
  · rw [hv, abs_of_pos hq0]; exact hq2
  · rw [abs_of_pos hv0]; exact hv1
  · rw [abs_of_pos hv0]; exact hv2

/-! ## The kernel path -/

/-- **`2^-25 ≤ |x| < 1`**: the ends of the kernel, or of the listed binary64, enclose `acospi x`
strictly. -/
theorem aqpIn_main {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {Tn : List (BitVec 64)}
    {E' near' X E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : AQPOK W c2 c4 c6 d Tn E' near' X near hard) (hax : Mathri.TMD.AcospifCell near)
    (hexc : posExcOKS E near = true) (hok : posHardOKS near E hard = true)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.EnclX (F32.cpTail2FM m E (wordOf x) (aqpKerM m W Tn (wordOf x))).1
      (F32.cpTail2FM m E (wordOf x) (aqpKerM m W Tn (wordOf x))).2.1 (acospiR (F32.val x)) := by
  have hx0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
  have hu32 := F32.bits32_lt x
  obtain ⟨fr, hV0, er⟩ := aqpKer_acc m h.acos hx hx0 hw1
  have hV1 : acospiR (F32.val x) ≤ 1 := by
    unfold acospiR; rw [div_le_one pi_pos]; exact arccos_le_pi _
  have hF : (2 : ℝ) ^ (-149 : ℤ) ≤ acospiR (F32.val x) :=
    acp_ge149 (acp_le hx hw1) (by have := abs_le.1 ((arc_abs_bounds hx).2.1 hw1).le; exact this.1)
  exact pos_main_in m hu32 hV0 hV1 hF (by norm_num : (10 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 48)
    (by norm_num) fr er (aqp_ax hax hx hw0 hw1) hexc h.cover hok
    (fun ys hp => by
      have hev := List.all_eq_true.1 (h.hardEval m) _ hp
      simpa only [decide_eq_true_eq] using hev)

/-- **`0 < |x| < 2^-25`**: the ends of `1/2 - 2^-28` or `1/2 + 2^-27` enclose `acospi x`. -/
theorem aqpIn_tiny (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000) :
    F32.EnclX (F32.tail2FM m (f64w (if ExecFloat.Binary.toNatBits x < 2 ^ 31
        then wAtpHalfLo else wAqpHalfHi))).1
      (F32.tail2FM m (f64w (if ExecFloat.Binary.toNatBits x < 2 ^ 31
        then wAtpHalfLo else wAqpHalfHi))).2.1 (acospiR (F32.val x)) := by
  obtain ⟨t1, t2⟩ := aqp_tiny_cell hx hw0 hw1
  have g1 : F32.g25 (126 * 2 ^ 24 - 1) = 1 / 2 - 1 / 2 ^ 26 ∧
      F32.g25 (126 * 2 ^ 24 - 1 + 1) = 1 / 2 := by unfold F32.g25; norm_num
  have g2 : F32.g25 (126 * 2 ^ 24) = 1 / 2 ∧
      F32.g25 (126 * 2 ^ 24 + 1) = 1 / 2 + 1 / 2 ^ 25 := by unfold F32.g25; norm_num
  by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · rw [ite_eq_left hp]
    obtain ⟨c1, c2⟩ := t1 hp
    exact aqp_ends_cell m (q := 1 / 2 - 1 / 2 ^ 28) (by decide +kernel) _ (by rw [g1.1]; norm_num)
      (by rw [g1.2]; norm_num) (by norm_num) c1 c2
      (le_trans (by rw [g1.1]; norm_num) c1.le)
  · rw [ite_eq_right hp]
    obtain ⟨c1, c2⟩ := t2 hp
    exact aqp_ends_cell m (q := 1 / 2 + 1 / 2 ^ 27) (by decide +kernel) _ (by rw [g2.1]; norm_num)
      (by rw [g2.2]; norm_num) (by norm_num) c1 c2
      (le_trans (by rw [g2.1]; norm_num) c1.le)

/-! ## `mathri_acospif_in` -/

/-- **`mathri_acospif_in` in every mode**: the strict enclosure of `acospi x`, from the checks of
`mathri_acospif_cr`, its axiom, and the open-cell versions of its checks. -/
theorem aqpInFn_spec {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {Tn : List (BitVec 64)}
    {E' near' X E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : AQPOK W c2 c4 c6 d Tn E' near' X near hard) (hax : Mathri.TMD.AcospifCell near)
    (hexc : posExcOKS E near = true) (hok : posHardOKS near E hard = true)
    {H : ExHash} (hH : cpHashOK H E = true) (name : String) (m : Mode) :
    AcospiSpec32In ((aqpInFn W Tn E H name).runM m) := by
  have hrun := aqpInFn_runM m W Tn hH name
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_⟩
  · rw [hrun]
    obtain ⟨c1, c2, c3, c4, c5⟩ := aqp_conds x
    have hsg := F32.val_word_sign x hx
    have hle : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f800000 := by
      by_contra hc
      have := (arc_abs_bounds hx).2.2.2 (by omega)
      linarith only [this, h1]
    unfold aqpInF
    dsimp only
    by_cases hm : 0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · rw [ite_eq_left (c1.2 hm)]
      exact aqpIn_main h hax hexc hok m hx hm.1 hm.2
    rw [ite_eq_right (fun e => hm (c1.1 e))]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000
    · rw [ite_eq_left (c2.2 ht)]
      by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
      · rw [ite_eq_left (c3.2 hz), hsg.2.2.2 hz]
        obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3f000000) (q := 1 / 2) (by decide +kernel)
        have := F32.enclX_self f1
        simp only [endsW]
        rw [v1] at this
        rw [show acospiR 0 = 1 / 2 by unfold acospiR; rw [arccos_zero]; field_simp]
        norm_num at this ⊢
        exact this
      · rw [ite_eq_right (fun e => hz (c3.1 e))]
        have key := aqpIn_tiny m hx hz ht
        by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
        · rw [ite_eq_left (c5.2 hp)]; rw [ite_eq_left hp] at key; exact key
        · rw [ite_eq_right (fun e => hp (c5.1 e))]; rw [ite_eq_right hp] at key; exact key
    · have he : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := by omega
      rw [ite_eq_right (fun e => ht (c2.1 e)), ite_eq_left (c4.2 he)]
      obtain ⟨f0, v0⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
      obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      exact inPm_enclX (F := acospiR) (a := 0#32) (b := 0x3f800000#32) (q := 0) (q' := 1)
        (by simp [acospiR]) (by unfold acospiR; rw [arccos_neg_one]; field_simp)
        ⟨f0, by
          show F32.val (ExecFloat.Binary.ofNatBits 0) = _
          rw [v0]; norm_num⟩
        ⟨f1, by
          show F32.val (ExecFloat.Binary.ofNatBits 0x3f800000) = _
          rw [v1]; norm_num⟩ he
  · rw [hrun]
    have hbig := asp_big hx
    obtain ⟨c1, c2, -, c4, -⟩ := aqp_conds x
    unfold aqpInF
    dsimp only
    rw [ite_eq_right (fun e => by have := (c1.1 e).2; omega),
      ite_eq_right (fun e => by have := c2.1 e; omega),
      ite_eq_right (fun e => by have := c4.1 e; omega)]
    decide

end Mathri.Atanpi
