/-
`mathri_atanf_cr` (`Mathri.Atan.F32.CR.CellPoly.Fn`) rounds `arctan x` correctly in every rounding
mode (`acpFn_spec`), under the axiom `Mathri.TMD.atanf_cell` and the checks of `ACPOK`:

* `|x| < 2^-12`: `Mathri.Atan.acp_tiny`; `±0` give themselves;
* `2^-12 ≤ |x| < ∞`: the kernel is within `2^-50·arctan|x|` of `arctan|x|` (`acpKer_acc`), so the
  axiom's cell of `arctan|x|` holds it, unless `|x|` is listed. A listed `|x|` is checked
  (`acpNearOK`), a hard input (`x > 0`) by evaluation in each mode, an exception by its value;
* `±∞`: `rnd(±RN(π/2))` (`acp_pi2`), NaN to NaN.

In round-to-nearest that is the family's promise `.cr` (`acpFn_cr`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Acc
public import Mathri.Atan.F32.CR.CellPoly.Near
public import Mathri.Atan.F32.CR.CellPoly.Tiny
public import Mathri.Atan.F32.CR.CellPoly.TMD
public import Mathri.Atan.Spec
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Interval
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.Atan.F32.AtanKer

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The checks of an instance: the words, the polynomial, and the listed inputs. -/
structure ACPOK (W : ACPWords) (c2 c4 c6 : ℚ) (d : ℕ) (E near : List (ℕ × ℕ))
    (hard : List (ℕ × List ℕ)) : Prop where
  inst : ACPInst W c2 c4 c6 d
  poly : ACPPolyOK c2 c4 c6
  nearOK : acpNearOK W c2 c4 c6 E near hard = true
  excOK : acpExcOK E near = true
  hardOK : acpHardOK near hard = true
  hardEval : ∀ m : Mode, acpHardEval m W hard = true

/-- What `mathri_atanf_cr` promises in the mode `m`: the rounding of `arctan x` in `m` on every
finite nonzero input, `±0` to itself, NaN to NaN, and `±∞` to the rounding of `±π/2`. -/
def AtanSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 → F32.IsRound m (arctan (F32.val x)) (f x)) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  F32.IsRound m (π / 2) (f F32.inf32) ∧ F32.IsRound m (-(π / 2)) (f F32.ninf32)

/-- **Round-to-nearest**: with the words of `±RN(π/2)` at `±∞`, the family's promise `.cr`. -/
theorem atanSpec32CR_of_RM {f : Binary32 → Binary32} (h : AtanSpec32RM .nearest f)
    (hi : f F32.inf32 = ExecFloat.Binary.ofNatBits 0x3fc90fdb)
    (hn : f F32.ninf32 = ExecFloat.Binary.ofNatBits 0xbfc90fdb) : AtanSpec32CR f := by
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have h2 : Model.roundAt F32.fmt (2 : ℝ) .nearest = 2 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨1, 1, by norm_num, by norm_num,
      by norm_num⟩) _
  have hm2 : Model.roundAt F32.fmt (-2 : ℝ) .nearest = -2 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨-1, 1, by norm_num,
      by norm_num, by norm_num⟩) _
  have hM : (2 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx => ?_, h.2.2.1, hi, hn, h.2.1⟩
  by_cases h0 : F32.val x = 0
  · rw [h.2.1 x hx h0, h0, arctan_zero, hz]; exact ⟨hx, rfl⟩
  · have hr := h.1 x hx h0
    have p := pi_lt_d2
    have a1 : arctan (F32.val x) ≤ 2 := by
      have := arctan_lt_pi_div_two (F32.val x); linarith only [this, p]
    have a2 : -2 ≤ arctan (F32.val x) := by
      have := neg_pi_div_two_lt_arctan (F32.val x); linarith only [this, p]
    have r1 := (Model.roundAt_mono F32.fmt a1 _ : Model.roundAt F32.fmt _ .nearest ≤ _)
    have r2 := (Model.roundAt_mono F32.fmt a2 _ : Model.roundAt F32.fmt _ .nearest ≤ _)
    rw [h2] at r1
    rw [hm2] at r2
    unfold F32.IsRound at hr
    rw [ite_eq_left (abs_le.2 ⟨by linarith only [r2, hM], by linarith only [r1, hM]⟩)] at hr
    exact ⟨hr.1, hr.2.1⟩

/-! ## The words -/

/-- `|v|` under `arctan`. -/
private theorem acp_abs_arctan (v : ℝ) : |arctan v| = arctan |v| := by
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arctan_nonneg.2 h)]
  · rw [abs_of_neg h, abs_of_neg (arctan_lt_zero.2 h), arctan_neg]

/-- The positive binary32 of the word `w`. -/
private theorem acp_pos {w : ℕ} (hw0 : 0x39800000 ≤ w) (hw1 : w < 0x7f800000) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = (acpAQ w : ℝ) ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w := by
  have e : w = (if (false : Bool) then 2 ^ 31 else 0) + w / 2 ^ 23 * 2 ^ 23 + w % 2 ^ 23 := by
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
  obtain ⟨hf, hv⟩ := F32.val32_ofNatBits_normal false (w / 2 ^ 23) (w % 2 ^ 23) (by omega)
    (by omega) (Nat.mod_lt _ (by norm_num))
  rw [← e] at hf hv
  refine ⟨hf, ?_, F32.bits_lt32 w (by omega)⟩
  rw [hv, acpAQ]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  push_cast; ring

/-- `|x| = a`. -/
private theorem acp_abs {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    |F32.val x| = (acpAQ (ExecFloat.Binary.toNatBits x % 2 ^ 31) : ℝ) := by
  rw [abs_of_word hx (by omega), acpAQ]
  have e1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 % 2 ^ 23 = ExecFloat.Binary.toNatBits x % 2 ^ 23 := by
    omega
  have e2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 / 2 ^ 23 =
      ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 := by omega
  rw [e1, e2]; push_cast; ring

private theorem acp_lo {w : ℕ} (hw0 : 0x39800000 ≤ w) : 1 / 2 ^ 12 ≤ (acpAQ w : ℝ) := by
  have h := (acpAQ_mem w).1
  have hE : (-12 : ℤ) ≤ ((w / 2 ^ 23 : ℕ) : ℤ) - 127 := by omega
  have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hE
  rw [show (2 : ℝ) ^ (-12 : ℤ) = 1 / 2 ^ 12 by norm_num] at this
  linarith only [this, h]

/-- The axiom at a listed word. -/
private theorem acp_ax_some {near : List (ℕ × ℕ)} (hax : Mathri.TMD.AtanfCell near) {w n : ℕ}
    (hw0 : 0x39800000 ≤ w) (hw1 : w < 0x7f800000) (hl : near.lookup w = some n) :
    F32.g25 n < arctan (acpAQ w) ∧ arctan (acpAQ w) < F32.g25 (n + 1) := by
  obtain ⟨f, v, b⟩ := acp_pos hw0 hw1
  have h := hax _ f (by rw [v]; exact acp_lo hw0)
  rw [b, hl, v] at h
  exact h

/-- The axiom at a word that is not listed. -/
private theorem acp_ax_none {near : List (ℕ × ℕ)} (hax : Mathri.TMD.AtanfCell near) {w : ℕ}
    (hw0 : 0x39800000 ≤ w) (hw1 : w < 0x7f800000) (hl : near.lookup w = none) :
    ∃ n : ℕ, F32.g25 n < arctan (acpAQ w) - 1 / 2 ^ 50 * arctan (acpAQ w) ∧
      arctan (acpAQ w) + 1 / 2 ^ 50 * arctan (acpAQ w) < F32.g25 (n + 1) := by
  obtain ⟨f, v, b⟩ := acp_pos hw0 hw1
  have h := hax _ f (by rw [v]; exact acp_lo hw0)
  rw [b, hl] at h
  unfold Mathri.TMD.atanfCellB at h
  rw [v] at h
  exact h

/-- An exception's binary64: finite, of the sign `neg`, its magnitude in the cell `n`. -/
theorem acpInCellS_spec {neg : Bool} {n : ℕ} {z : Binary64} (h : acpInCellS neg n z = true) :
    Fin64 z ∧ (val z < 0 ↔ neg = true) ∧ val z ≠ 0 ∧ F32.g25 n < |val z| ∧
      |val z| < F32.g25 (n + 1) ∧ |val z| ≤ F32.maxR := by
  unfold acpInCellS at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs, h1⟩, h2⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    have r1 := (Rat.cast_lt (K := ℝ)).2 h1
    have r2 := (Rat.cast_lt (K := ℝ)).2 h2
    have r3 := (Rat.cast_le (K := ℝ)).2 h3
    push_cast at r1 r2 r3
    rw [g25Q_eq] at r1 r2
    have hsgn : (q : ℝ) < 0 ↔ neg = true := by
      cases neg
      · simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at hs
        have : (0 : ℝ) < q := by exact_mod_cast hs
        simp only [Bool.false_eq_true, iff_false, not_lt]; exact this.le
      · simp only [ite_true, decide_eq_true_eq] at hs
        have : (q : ℝ) < 0 := by exact_mod_cast hs
        simp only [iff_true]; exact this
    refine ⟨hf, hv ▸ hsgn, ?_, hv ▸ r1, hv ▸ r2, ?_⟩
    · intro h0
      rw [hv] at h0
      rw [h0, abs_zero] at r1
      exact absurd r1 (not_lt.2 (g25_nonneg n))
    · rw [hv, F32.maxR, F32.posMax_eq]
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact r3

/-! ## The kernel path -/

/-- **`2^-12 ≤ |x| < ∞`**: the exceptions around the signed, rounded kernel give the rounding of
`arctan x` in `m`. -/
theorem acp_main {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {E near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ACPOK W c2 c4 c6 d E near hard)
    (hax : Mathri.TMD.AtanfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    F32.IsRound m (arctan (F32.val x))
      (cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (rndM m (acpSgn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
          (acpKerM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)))))) := by
  have habs := acp_abs hx hw0
  have hsg := F32.val_word_sign x hx
  obtain ⟨u, hu⟩ : ∃ u, ExecFloat.Binary.toNatBits x = u := ⟨_, rfl⟩
  have hu32 : u < 2 ^ 32 := hu ▸ F32.bits32_lt x
  rw [hu] at hw0 hw1 habs hsg ⊢
  obtain ⟨w, hwd⟩ : ∃ w, u % 2 ^ 31 = w := ⟨_, rfl⟩
  rw [hwd] at hw0 hw1 habs ⊢
  -- `arctan x = ±A`
  set A := arctan (acpAQ w : ℝ) with hAdef
  obtain ⟨fy, hA, hyA⟩ := acpKer_acc m h.inst h.poly hw0 hw1
  rw [← hAdef] at hA hyA
  have hax0 : (0 : ℝ) < acpAQ w := lt_of_lt_of_le (by norm_num) (acp_lo hw0)
  have hx0 : F32.val x ≠ 0 := by
    intro e; rw [e, abs_zero] at habs; linarith only [habs, hax0]
  have hvabs : |arctan (F32.val x)| = A := by rw [acp_abs_arctan, habs]
  have hneg : arctan (F32.val x) < 0 ↔ 2 ^ 31 ≤ u := by
    rw [arctan_lt_zero]
    constructor
    · intro hl; by_contra hc; have := hsg.1 (by omega); linarith only [this, hl]
    · intro hc; exact lt_of_le_of_ne (hsg.2.1 hc) hx0
  -- the kernel
  set y := acpKerM m W (BitVec.ofNat 32 w)
  have hy := abs_le.1 hyA
  have hy0 : 0 < val y := by
    have : 1 / 2 ^ 50 * A ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right (by norm_num) hA.le
    linarith only [hy.1, this, hA]
  have hA2 : A < 2 := by
    have := arctan_lt_pi_div_two (acpAQ w : ℝ); have p := pi_lt_d2; linarith only [this, p]
  have hymax : val y ≤ F32.maxR := by
    have hM : (4 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    have : 1 / 2 ^ 50 * A ≤ A := by linarith only [hA]
    linarith only [hy.2, this, hA2, hM]
  -- the signed kernel
  have c31 : (0x80000000#32).toNat = 2 ^ 31 := rfl
  have hu' : (BitVec.ofNat 32 u).toNat = u := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]
  have hsF : Fin64 (acpSgn (BitVec.ofNat 32 u) y) ∧ |val (acpSgn (BitVec.ofNat 32 u) y)| = val y ∧
      (val (acpSgn (BitVec.ofNat 32 u) y) < 0 ↔ 2 ^ 31 ≤ u) := by
    unfold acpSgn
    rw [hu', c31]
    by_cases hn : u < 2 ^ 31
    · rw [ite_eq_left hn]
      exact ⟨fy, abs_of_pos hy0, ⟨fun hl => absurd hl (not_lt.2 hy0.le), fun hc => by omega⟩⟩
    · rw [ite_eq_right hn, val_neg fy]
      exact ⟨neg_fin fy, by rw [abs_neg, abs_of_pos hy0],
        ⟨fun _ => by omega, fun _ => by linarith only [hy0]⟩⟩
  obtain ⟨sf, sabs, ssg⟩ := hsF
  have hs0 : val (acpSgn (BitVec.ofNat 32 u) y) ≠ 0 := by
    intro e; rw [e, abs_zero] at sabs; linarith only [sabs, hy0]
  have fin : ∀ n : ℕ, F32.g25 n < val y → val y < F32.g25 (n + 1) → F32.g25 n < A →
      A < F32.g25 (n + 1) →
      F32.IsRound m (arctan (F32.val x)) (rndM m (acpSgn (BitVec.ofNat 32 u) y)) :=
    fun n a1 a2 v1 v2 => F32.isRound_of_cell_signed m n sf hs0 (ssg.trans hneg.symm)
      (by rw [sabs]; exact hymax) (by rw [sabs]; exact a1) (by rw [sabs]; exact a2)
      (by rw [hvabs]; exact v1) (by rw [hvabs]; exact v2)
  rcases cpExc_cases m E (BitVec.ofNat 32 u) (rndM m (acpSgn (BitVec.ofNat 32 u) y))
    with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    cases hl : near.lookup w with
    | none =>
      obtain ⟨n, h1, h2⟩ := acp_ax_none hax hw0 hw1 hl
      have hb0 : 0 < 1 / 2 ^ 50 * A := by positivity
      exact fin n (by linarith only [h1, hy.1]) (by linarith only [h2, hy.2])
        (by linarith only [h1, hb0]) (by linarith only [h2, hb0])
    | some n =>
      obtain ⟨hv1, hv2⟩ := acp_ax_some hax hw0 hw1 hl
      by_cases hh : u < 2 ^ 31 ∧ (hard.map Prod.fst).contains w = true
      · -- a hard input, `x > 0`: its kernel result, evaluated in each mode, lies in the cell
        obtain ⟨hpos, hhw⟩ := hh
        have huw : u = w := by omega
        obtain ⟨ys, hp⟩ : ∃ ys, (w, ys) ∈ hard := by simpa using hhw
        have hys := List.all_eq_true.1 h.hardOK _ hp
        simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at hys
        have hev := List.all_eq_true.1 (h.hardEval m) _ hp
        simp only [decide_eq_true_eq] at hev
        have hc := List.all_eq_true.1 hys.2 m (mem_allModes m)
        rw [← hev] at hc
        obtain ⟨-, apos, -, hr⟩ := acpInCellM_spec hc
        have hsy : acpSgn (BitVec.ofNat 32 u) y = y := by
          unfold acpSgn; rw [hu', c31, ite_eq_left hpos]
        have hvx : arctan (F32.val x) = A := by
          rw [← hvabs]; exact (abs_of_nonneg (arctan_nonneg.2 (hsg.1 hpos))).symm
        rw [hsy, hvx]
        exact rndM_isRound m fy apos hymax hA
          (hr.trans (F32.roundAt_cell m n hv1 hv2).symm)
      · have hskip : acpSkip E hard w = false := by
          unfold acpSkip
          rw [Bool.and_eq_false_iff]
          by_cases hpos : u < 2 ^ 31
          · have huw : u = w := by omega
            left
            rw [Bool.or_eq_false_iff]
            refine ⟨Bool.eq_false_iff.2 (fun hc => hh ⟨hpos, hc⟩), Bool.eq_false_iff.2 ?_⟩
            intro hc
            obtain ⟨b, hb⟩ : ∃ b, (w, b) ∈ E := by simpa using hc
            exact hnone _ hb (by rw [huw])
          · have huw : u = w + 2 ^ 31 := by omega
            right
            refine Bool.eq_false_iff.2 ?_
            intro hc
            obtain ⟨b, hb⟩ : ∃ b, (w + 2 ^ 31, b) ∈ E := by simpa using hc
            exact hnone _ hb (by rw [huw])
        have hc := acpNearOK_spec h.inst h.nearOK (mem_of_lookup hl) hskip
          (acpKer_spec m h.inst hw0 hw1).2
        exact fin n hc.1 hc.2 hv1 hv2
  · -- an exception: its binary64 lies in the cell of `|arctan x|`, with the sign of `x`
    rw [hres]
    have hp := List.all_eq_true.1 h.excOK p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨hp32, -⟩, -⟩, hpc⟩ := hp
    have hpx : u = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32,
        Nat.mod_eq_of_lt hp32] at this
    rw [← hpx, hwd] at hpc
    cases hl : near.lookup w with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc
      simp only at hpc
      obtain ⟨zf, zs, z0, z1, z2, zmax⟩ := acpInCellS_spec hpc
      obtain ⟨hv1, hv2⟩ := acp_ax_some hax hw0 hw1 hl
      refine F32.isRound_of_cell_signed m n zf z0 ?_ zmax z1 z2 (by rw [hvabs]; exact hv1)
        (by rw [hvabs]; exact hv2)
      rw [zs, hneg, decide_eq_true_eq]

/-! ## The shell -/

private theorem acp_c1 : (0x39800000#32).toNat = 0x39800000 := rfl
private theorem acp_c2 : (0x7f800000#32).toNat = 0x7f800000 := rfl

/-- **Every finite nonzero input**: the rounding of `arctan x` in `m`. -/
theorem acpF_isRound {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {E near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ACPOK W c2 c4 c6 d E near hard)
    (hax : Mathri.TMD.AtanfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) :
    F32.IsRound m (arctan (F32.val x)) (acpF m W E x) := by
  have hfw := (F32.fin_iff_word x).1 hx
  have hfin : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by omega
  unfold acpF
  dsimp only
  rw [F32.ax_toNat, acp_c1, acp_c2]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · rw [ite_eq_left ht]; exact acp_tiny m hx h0 ht
  · rw [ite_eq_right ht, ite_eq_left hfin]
    have he : (F32.wordOf x &&& 0x7fffffff#32) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
      apply BitVec.eq_of_toNat_eq
      rw [F32.ax_toNat, BitVec.toNat_ofNat]; omega
    rw [he]
    exact acp_main h hax m hx (by omega) hfin

/-- `±0` give themselves. -/
theorem acpF_zero (m : Mode) (W : ACPWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : acpF m W E x = x := by
  have hw := F32.word_zero hx h0
  have hb := F32.bits32_lt x
  have ht : acpF m W E x = rndM m (mul64M m (extM m x) (f64w wACPTiny)) := by
    unfold acpF
    dsimp only
    rw [F32.ax_toNat, acp_c1, ite_eq_left (by omega)]
  rw [ht]
  have hx' := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 31)
    with e | e <;> rw [e] at hx' <;> rw [hx'] <;>
    cases m <;> float_decide [rndM, extM, f64w, wACPTiny]

/-- `+∞` and `-∞`. -/
theorem acpF_inf (m : Mode) (W : ACPWords) (E : List (ℕ × ℕ)) :
    acpF m W E F32.inf32 = rndM m (f64w wACPPi2) ∧
      acpF m W E F32.ninf32 = rndM m (-f64w wACPPi2) := by
  constructor
  · unfold acpF F32.inf32 acpSgn; simp +decide only [ite_true, ite_false]
  · unfold acpF F32.ninf32 acpSgn; simp +decide only [ite_true, ite_false]

/-- NaN to NaN. -/
theorem acpF_nan (m : Mode) (W : ACPWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) : ExecFloat.Binary.isNaN (acpF m W E x) = true := by
  have hn := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
  unfold acpF
  dsimp only
  rw [F32.ax_toNat, acp_c1, acp_c2, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (fun e => by
      have := congrArg BitVec.toNat e
      rw [F32.ax_toNat, acp_c2] at this
      omega)]
  decide

/-- **`mathri_atanf_cr` in every mode**, from the checks and the axiom's statement. -/
theorem acpFn_spec {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {E near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ACPOK W c2 c4 c6 d E near hard)
    (hax : Mathri.TMD.AtanfCell near) {H : Mathri.IR.ExHash} (hH : cpHashOK H E = true)
    (name : String) (m : Mode) : AtanSpec32RM m ((acpFn W E H name).runM m) := by
  rw [show (acpFn W E H name).runM m = acpF m W E from funext (acpFn_runM m W hH name)]
  obtain ⟨i1, i2⟩ := acpF_inf m W E
  refine ⟨fun x hx h0 => acpF_isRound h hax m hx h0, fun x hx h0 => acpF_zero m W E hx h0,
    fun x hx => acpF_nan m W E hx, ?_, ?_⟩
  · rw [i1]; exact acp_pi2 m false
  · rw [i2]; exact acp_pi2 m true

/-- **Round-to-nearest**: the family's promise `.cr`. -/
theorem acpFn_cr {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {E near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ACPOK W c2 c4 c6 d E near hard)
    (hax : Mathri.TMD.AtanfCell near) {H : Mathri.IR.ExHash} (hH : cpHashOK H E = true)
    (name : String) : AtanSpec32CR (acpFn W E H name).run := by
  have e : (acpFn W E H name).run = (acpFn W E H name).runM .nearest :=
    funext fun x => (Mathri.IR.Fn1.runM_nearest _ x).symm
  obtain ⟨i1, i2⟩ := acpF_inf .nearest W E
  rw [e]
  refine atanSpec32CR_of_RM (acpFn_spec h hax hH name .nearest) ?_ ?_
  · rw [acpFn_runM .nearest W hH, i1]; float_decide [rndM, f64w, wACPPi2]
  · rw [acpFn_runM .nearest W hH, i2]; float_decide [rndM, f64w, wACPPi2]

end Mathri.Atan
