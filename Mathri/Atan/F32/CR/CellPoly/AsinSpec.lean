/-
`mathri_asinf_cr` (`Mathri.Atan.F32.CR.CellPoly.ArcFn`) rounds `arcsin x` correctly in every
rounding mode (`asinCPFn_spec`), under the axiom `Mathri.TMD.asinf_cell` and the checks of `ASOK`:

* `|x| < 2^-12`: `Mathri.Atan.asin_tiny`; `±0` give themselves;
* `2^-12 ≤ |x| < 1`: `t` is within `3·2^-52` of `|x|/√(1 - x²)` (`asinT_spec`) and the kernel within
  `2^-49·arcsin|x|` of `arcsin|x|` (`arcKer_tau`), so the axiom's cell of `arcsin|x|` holds it, unless
  `|x|` is listed. A listed `|x|` is checked by evaluation in each mode, for both signs
  (`asinNearEval`), an exception by its value (`acpExcOK`);
* `±1`: `rnd(±RN(π/2))` (`acp_pi2`); `|x| > 1` and NaN to NaN.

In round-to-nearest that is the family's promise `.cr` (`asinCPFn_cr`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.ArcT
public import Mathri.Atan.F32.CR.CellPoly.ArcTiny
public import Mathri.Atan.F32.CR.CellPoly.Near
public import Mathri.Atan.F32.CR.CellPoly.Tiny
public import Mathri.Atan.F32.CR.CellPoly.TMD
public import Mathri.Atan.Spec
import Mathri.Atan.F32.CR.CellPoly.Spec
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Grid
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The kernel of `asinf` on the word `ax` of `|x|`. -/
def asinKerCP (m : Mode) (W : ACPWords) (ax : BitVec 32) : Binary64 :=
  arcKerM m W W.T false (asinTM m ax)

/-- A listed `|x|` whose both signs are exceptions. -/
def asinSkip (E : List (ℕ × ℕ)) (w : ℕ) : Bool :=
  (E.map Prod.fst).contains w && (E.map Prod.fst).contains (w + 2 ^ 31)

/-- Every listed `|x|` (unless both signs are exceptions): its kernel's result in the mode `m`
rounds in `m` and in `m.negate` as the cell does. -/
def asinNearEval (m : Mode) (W : ACPWords) (E near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => asinSkip E p.1 ||
    (acpInCellM m p.2 (asinKerCP m W (BitVec.ofNat 32 p.1)) &&
      acpInCellM m.negate p.2 (asinKerCP m W (BitVec.ofNat 32 p.1)))

/-- The checks of an `asinf` instance. -/
structure ASOK (W : ACPWords) (c2 c4 c6 : ℚ) (d : ℕ) (E near : List (ℕ × ℕ)) : Prop where
  inst : ACPInst W c2 c4 c6 d
  poly : ACPPolyOK c2 c4 c6
  excOK : acpExcOK E near = true
  nearEval : ∀ m : Mode, asinNearEval m W E near = true

/-- What `mathri_asinf_cr` promises in the mode `m`: the rounding of `arcsin x` in `m` on every
finite nonzero input of `[-1, 1]`, `±0` to itself, NaN elsewhere. -/
def AsinSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ 1 → F32.val x ≠ 0 →
    F32.IsRound m (arcsin (F32.val x)) (f x)) ∧ AsinEnds32 f

/-- **Round-to-nearest**: the family's promise `.cr`. -/
theorem asinSpec32CR_of_RM {f : Binary32 → Binary32} (h : AsinSpec32RM .nearest f) :
    AsinSpec32CR f := by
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
  refine ⟨fun x hx h1 => ?_, h.2⟩
  by_cases h0 : F32.val x = 0
  · rw [h.2.2 x hx h0, h0, arcsin_zero, hz]; exact ⟨hx, rfl⟩
  · have hr := h.1 x hx h1 h0
    have p := pi_lt_d2
    have a1 : arcsin (F32.val x) ≤ 2 := by
      have := arcsin_le_pi_div_two (F32.val x); linarith only [this, p]
    have a2 : -2 ≤ arcsin (F32.val x) := by
      have := neg_pi_div_two_le_arcsin (F32.val x); linarith only [this, p]
    have r1 := (Model.roundAt_mono F32.fmt a1 _ : Model.roundAt F32.fmt _ .nearest ≤ _)
    have r2 := (Model.roundAt_mono F32.fmt a2 _ : Model.roundAt F32.fmt _ .nearest ≤ _)
    rw [h2] at r1
    rw [hm2] at r2
    unfold F32.IsRound at hr
    rw [ite_eq_left (abs_le.2 ⟨by linarith only [r2, hM], by linarith only [r1, hM]⟩)] at hr
    exact ⟨hr.1, hr.2.1⟩

/-! ## The kernel path -/

/-- **The kernel of `asinf`** on `2^-12 ≤ |x| < 1`: within `2^-49·arcsin|x|` of `arcsin|x|`. -/
theorem asinKer_acc (m : Mode) {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d)
    (hP : ACPPolyOK c2 c4 c6) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    Fin64 (asinKerCP m W (F32.wordOf x &&& 0x7fffffff#32)) ∧
      |val (asinKerCP m W (F32.wordOf x &&& 0x7fffffff#32)) - arcsin (|F32.val x|)| ≤
        1 / 2 ^ 49 * arcsin |F32.val x| := by
  obtain ⟨fX, vX⟩ := arcAbs hx
  obtain ⟨b1, b2, -, -⟩ := arc_abs_bounds hx
  have hA0 := b1 hw0
  have hA1 := b2 hw1
  set X := (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32)
  obtain ⟨fa, va⟩ := extM_spec m fX
  rw [vX] at va
  have hg : F32.OnGrid (val (extM m X)) := by rw [va, ← vX]; exact F32.onGrid_val fX
  obtain ⟨ft, et, hτ0, hτ1⟩ := asinT_spec m fa hg (by rw [va]; exact hA0) (by rw [va]; exact hA1)
  rw [va] at et hτ0 hτ1
  obtain ⟨fy, ey⟩ := arcKer_tau m hI hP (arcTabOK_T hI) ft hτ0
    (hτ1.trans (by norm_num)) et
  have e : arcFT false (|F32.val x| / √(1 - |F32.val x| ^ 2)) = arcsin |F32.val x| := by
    rw [arcFT, ite_eq_right Bool.false_ne_true,
      Mathri.Real.arcsin_eq_atan_div (abs_nonneg _) hA1]
  rw [e] at ey
  exact ⟨fy, ey⟩

/-- The axiom at a listed `|x|`. -/
private theorem asin_ax_some {near : List (ℕ × ℕ)} (hax : Mathri.TMD.AsinfCell near)
    {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) {n : ℕ}
    (hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = some n) :
    F32.g25 n < arcsin |F32.val x| ∧ arcsin |F32.val x| < F32.g25 (n + 1) := by
  obtain ⟨b1, b2, -, -⟩ := arc_abs_bounds hx
  have h := hax _ (F32.abs_fin hx) (by rw [F32.val_abs hx]; exact b1 hw0)
    (by rw [F32.val_abs hx]; exact b2 hw1)
  rw [F32.toNatBits_abs32, hl, F32.val_abs hx] at h
  exact h

/-- The axiom at an `|x|` that is not listed. -/
private theorem asin_ax_none {near : List (ℕ × ℕ)} (hax : Mathri.TMD.AsinfCell near)
    {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000)
    (hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = none) :
    ∃ n : ℕ, F32.g25 n < arcsin |F32.val x| - 1 / 2 ^ 49 * arcsin |F32.val x| ∧
      arcsin |F32.val x| + 1 / 2 ^ 49 * arcsin |F32.val x| < F32.g25 (n + 1) := by
  obtain ⟨b1, b2, -, -⟩ := arc_abs_bounds hx
  have h := hax _ (F32.abs_fin hx) (by rw [F32.val_abs hx]; exact b1 hw0)
    (by rw [F32.val_abs hx]; exact b2 hw1)
  rw [F32.toNatBits_abs32, hl] at h
  unfold Mathri.TMD.asinfCellB at h
  rw [F32.val_abs hx] at h
  exact h

/-- **`2^-12 ≤ |x| < 1`**: the exceptions around the signed, rounded kernel give the rounding of
`arcsin x` in `m`. -/
theorem asin_main {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {E near : List (ℕ × ℕ)}
    (h : ASOK W c2 c4 c6 d E near) (hax : Mathri.TMD.AsinfCell near) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound m (arcsin (F32.val x))
      (cpExc m E (F32.wordOf x)
        (rndM m (acpSgn (F32.wordOf x) (asinKerCP m W (F32.wordOf x &&& 0x7fffffff#32))))) := by
  obtain ⟨fy, hyA⟩ := asinKer_acc m h.inst h.poly hx hw0 hw1
  obtain ⟨b1, b2, -, -⟩ := arc_abs_bounds hx
  have hA0 := b1 hw0
  have hA1 := b2 hw1
  have hsg := F32.val_word_sign x hx
  have hax' : (F32.wordOf x &&& 0x7fffffff#32) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.ax_toNat, BitVec.toNat_ofNat]; omega
  have hux : F32.wordOf x = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) := rfl
  set A := arcsin |F32.val x| with hAdef
  have hApos : 0 < |F32.val x| := lt_of_lt_of_le (by norm_num) hA0
  have hA : 0 < A := arcsin_pos.2 hApos
  have hx0 : F32.val x ≠ 0 := fun e => by rw [e, abs_zero] at hApos; exact lt_irrefl _ hApos
  have hvabs : |arcsin (F32.val x)| = A := abs_arcsin _
  obtain ⟨u, hu⟩ : ∃ u, ExecFloat.Binary.toNatBits x = u := ⟨_, rfl⟩
  have hu32 : u < 2 ^ 32 := hu ▸ F32.bits32_lt x
  rw [hux, hax'] at ⊢
  rw [hax'] at fy hyA
  rw [hu] at hw0 hw1 hsg fy hyA ⊢
  obtain ⟨w, hwd⟩ : ∃ w, u % 2 ^ 31 = w := ⟨_, rfl⟩
  rw [hwd] at hw0 hw1 fy hyA ⊢
  have hneg : arcsin (F32.val x) < 0 ↔ 2 ^ 31 ≤ u := by
    constructor
    · intro hl; by_contra hc
      have := arcsin_nonneg.2 (hsg.1 (by omega)); linarith only [this, hl]
    · intro hc
      have hle := hsg.2.1 hc
      have hlt : F32.val x < 0 := lt_of_le_of_ne hle hx0
      by_contra hc'
      exact absurd (arcsin_nonneg.1 (not_lt.1 hc')) (not_le.2 hlt)
  -- the kernel
  set y := asinKerCP m W (BitVec.ofNat 32 w)
  have hy := abs_le.1 hyA
  have hy0 : 0 < val y := by
    have : 1 / 2 ^ 49 * A ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right (by norm_num) hA.le
    linarith only [hy.1, this, hA]
  have hA2 : A < 2 := by
    have := arcsin_le_pi_div_two |F32.val x|; have p := pi_lt_d2; linarith only [this, p]
  have hM : (4 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hymax : val y ≤ F32.maxR := by
    have : 1 / 2 ^ 49 * A ≤ A := by linarith only [hA]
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
      F32.IsRound m (arcsin (F32.val x)) (rndM m (acpSgn (BitVec.ofNat 32 u) y)) :=
    fun n a1 a2 v1 v2 => F32.isRound_of_cell_signed m n sf hs0 (ssg.trans hneg.symm)
      (by rw [sabs]; exact hymax) (by rw [sabs]; exact a1) (by rw [sabs]; exact a2)
      (by rw [hvabs]; exact v1) (by rw [hvabs]; exact v2)
  have hw' : ExecFloat.Binary.toNatBits x % 2 ^ 31 = w := by rw [hu, hwd]
  rcases cpExc_cases m E (BitVec.ofNat 32 u) (rndM m (acpSgn (BitVec.ofNat 32 u) y))
    with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    cases hl : near.lookup w with
    | none =>
      obtain ⟨n, h1, h2⟩ := asin_ax_none hax hx (by omega) (by omega) (by rw [hw']; exact hl)
      have hb0 : 0 < 1 / 2 ^ 49 * A := by positivity
      exact fin n (by linarith only [h1, hy.1]) (by linarith only [h2, hy.2])
        (by linarith only [h1, hb0]) (by linarith only [h2, hb0])
    | some n =>
      obtain ⟨hv1, hv2⟩ := asin_ax_some hax hx (by omega) (by omega) (by rw [hw']; exact hl)
      have hc := List.all_eq_true.1 (h.nearEval m) (w, n) (mem_of_lookup hl)
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with hskip | ⟨hc1, hc2⟩
      · -- both signs are exceptions: impossible here
        exfalso
        obtain ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩ :
            (∃ b, (w, b) ∈ E) ∧ (∃ b, (w + 2 ^ 31, b) ∈ E) := by simpa [asinSkip] using hskip
        by_cases hpos : u < 2 ^ 31
        · exact hnone _ hb1 (by simp only; congr 1; omega)
        · exact hnone _ hb2 (by simp only; congr 1; omega)
      · change acpInCellM m n y = true at hc1
        change acpInCellM m.negate n y = true at hc2
        by_cases hpos : u < 2 ^ 31
        · obtain ⟨-, apos, -, hr⟩ := acpInCellM_spec hc1
          have hsy : acpSgn (BitVec.ofNat 32 u) y = y := by
            unfold acpSgn; rw [hu', c31, ite_eq_left hpos]
          have hvx : arcsin (F32.val x) = A := by
            rw [← hvabs]; exact (abs_of_nonneg (arcsin_nonneg.2 (hsg.1 hpos))).symm
          rw [hsy, hvx]
          exact rndM_isRound m fy apos hymax hA (hr.trans (F32.roundAt_cell m n hv1 hv2).symm)
        · obtain ⟨-, apos, -, hr⟩ := acpInCellM_spec hc2
          have hsy : acpSgn (BitVec.ofNat 32 u) y = -y := by
            unfold acpSgn; rw [hu', c31, ite_eq_right hpos]
          have hvx : arcsin (F32.val x) = -A := by
            have hn : arcsin (F32.val x) < 0 := hneg.2 (by omega)
            rw [← hvabs, abs_of_neg hn, neg_neg]
          rw [hsy, hvx]
          refine rndM_isRound_neg m (neg_fin fy) (by rw [val_neg fy]; linarith only [hy0])
            (by rw [val_neg fy]; linarith only [hymax]) (by linarith only [hA]) ?_
          rw [val_neg fy, Model.roundAt_neg F32.fmt (val y) m, Model.roundAt_neg F32.fmt A m, hr,
            F32.roundAt_cell m.negate n hv1 hv2]
  · -- an exception: its binary64 lies in the cell of `|arcsin x|`, with the sign of `x`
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
      obtain ⟨hv1, hv2⟩ := asin_ax_some hax hx (by omega) (by omega) (by rw [hw']; exact hl)
      refine F32.isRound_of_cell_signed m n zf z0 ?_ zmax z1 z2 (by rw [hvabs]; exact hv1)
        (by rw [hvabs]; exact hv2)
      rw [zs, hneg, decide_eq_true_eq]

/-! ## The shell -/

private theorem as_c1 : (0x39800000#32).toNat = 0x39800000 := rfl
private theorem as_c2 : (0x3f800000#32).toNat = 0x3f800000 := rfl

/-- **Every finite nonzero input of `[-1, 1]`**: the rounding of `arcsin x` in `m`. -/
theorem asinCPF_isRound {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {E near : List (ℕ × ℕ)}
    (h : ASOK W c2 c4 c6 d E near) (hax : Mathri.TMD.AsinfCell near) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) (h0 : F32.val x ≠ 0) :
    F32.IsRound m (arcsin (F32.val x)) (asinCPF m W E x) := by
  obtain ⟨-, -, b3, b4⟩ := arc_abs_bounds hx
  unfold asinCPF
  dsimp only
  rw [F32.ax_toNat, as_c1, as_c2]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · rw [ite_eq_left ht]; exact asin_tiny m hx h0 ht
  rw [ite_eq_right ht]
  by_cases hk : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
  · rw [ite_eq_left hk]
    exact asin_main h hax m hx (by omega) hk
  rw [ite_eq_right hk]
  have he : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := by
    by_contra hc
    have := b4 (by omega); linarith only [this, h1]
  have hw : (F32.wordOf x &&& 0x7fffffff#32) = 0x3f800000#32 := by
    apply BitVec.eq_of_toNat_eq; rw [F32.ax_toNat, he]; rfl
  rw [ite_eq_left hw]
  -- `±1`
  have habs := b3 he
  have hsg := F32.val_word_sign x hx
  have hu32 := F32.bits32_lt x
  have c31 : (0x80000000#32).toNat = 2 ^ 31 := rfl
  have hu' : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
    show (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]
  by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hsgn : acpSgn (F32.wordOf x) (f64w wACPPi2) = f64w wACPPi2 := by
      unfold acpSgn; rw [hu', c31, ite_eq_left hp]
    have hv : F32.val x = 1 := by
      have := hsg.1 hp; rw [abs_of_nonneg this] at habs; exact habs
    have key := acp_pi2 m false
    simp only [Bool.false_eq_true, ↓reduceIte] at key
    rw [hsgn, hv, arcsin_one]
    exact key
  · have hsgn : acpSgn (F32.wordOf x) (f64w wACPPi2) = -f64w wACPPi2 := by
      unfold acpSgn; rw [hu', c31, ite_eq_right hp]
    have hv : F32.val x = -1 := by
      have := hsg.2.1 (by omega); rw [abs_of_nonpos this] at habs; linarith only [habs]
    have key := acp_pi2 m true
    simp only [↓reduceIte] at key
    rw [hsgn, hv, arcsin_neg, arcsin_one]
    exact key

/-- `±0` give themselves. -/
theorem asinCPF_zero (m : Mode) (W : ACPWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : asinCPF m W E x = x := by
  have hw := F32.word_zero hx h0
  have hb := F32.bits32_lt x
  have ht : asinCPF m W E x = rndM m (mul64M m (extM m x) (f64w wArcTiny)) := by
    unfold asinCPF
    dsimp only
    rw [F32.ax_toNat, as_c1, ite_eq_left (by omega)]
  rw [ht]
  have hx' := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 31)
    with e | e <;> rw [e] at hx' <;> rw [hx'] <;>
    cases m <;> float_decide [rndM, extM, f64w, wArcTiny]

/-- NaN off `[-1, 1]`. -/
theorem asinCPF_nan (m : Mode) (W : ACPWords) (E : List (ℕ × ℕ)) :
    ArcNaN32 (asinCPF m W E) := by
  intro x hx
  have hbig : 0x3f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_cases hf : F32.Fin32 x
    · have h1 : ¬ |F32.val x| ≤ 1 := fun h => hx ⟨hf, h⟩
      by_contra hc
      obtain ⟨-, b2, b3, -⟩ := arc_abs_bounds hf
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 ∨
        ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) with e | e
      · exact h1 (b2 e).le
      · exact h1 (b3 e).le
    · have := mt (F32.fin_iff_word x).2 hf
      omega
  unfold asinCPF
  dsimp only
  rw [F32.ax_toNat, as_c1, as_c2, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (fun e => by
      have := congrArg BitVec.toNat e
      rw [F32.ax_toNat, as_c2] at this
      omega)]
  decide

/-- **`mathri_asinf_cr` in every mode**, from the checks and the axiom's statement. -/
theorem asinCPFn_spec {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {E near : List (ℕ × ℕ)}
    (h : ASOK W c2 c4 c6 d E near) (hax : Mathri.TMD.AsinfCell near) {H : Mathri.IR.ExHash}
    (hH : cpHashOK H E = true) (name : String) (m : Mode) :
    AsinSpec32RM m ((asinCPFn W E H name).runM m) := by
  rw [show (asinCPFn W E H name).runM m = asinCPF m W E from funext (asinCPFn_runM m W hH name)]
  exact ⟨fun x hx h1 h0 => asinCPF_isRound h hax m hx h1 h0, asinCPF_nan m W E,
    fun x hx h0 => asinCPF_zero m W E hx h0⟩

/-- **Round-to-nearest**: the family's promise `.cr`. -/
theorem asinCPFn_cr {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {E near : List (ℕ × ℕ)}
    (h : ASOK W c2 c4 c6 d E near) (hax : Mathri.TMD.AsinfCell near) {H : Mathri.IR.ExHash}
    (hH : cpHashOK H E = true) (name : String) : AsinSpec32CR (asinCPFn W E H name).run := by
  have e : (asinCPFn W E H name).run = (asinCPFn W E H name).runM .nearest :=
    funext fun x => (Mathri.IR.Fn1.runM_nearest _ x).symm
  rw [e]
  exact asinSpec32CR_of_RM (asinCPFn_spec h hax hH name .nearest)

end Mathri.Atan
