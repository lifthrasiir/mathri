/-
`mathri_acosf_cr` (`Mathri.Atan.F32.CR.CellPoly.ArcFn`) rounds `arccos x` correctly in every
rounding mode (`acosCPFn_spec`), under the axiom `Mathri.TMD.acosf_cell` and the checks of `ACOK`:

* `±0`: `rnd(RN(π/2))` (`acp_pi2`);
* `0 < |x| < 1`: `t` is within `3·2^-52` of `√(1 - x²)/|x|` (`acosT_spec`), and the kernel, `T[i] + v`
  for `x > 0` and `Tn[i] - v` for `x < 0` (`Tn` checked by `arcTnOK`), within `2^-49·arccos x` of
  `arccos x` (`arcKer_tau`), so the axiom's cell of `arccos x` holds it, unless `x` is listed. A
  listed `x` is checked by evaluation in each mode (`acosNearEval`), an exception by its value
  (`acosExcOK`);
* `1`: `+0`; `-1`: `rnd(RN(π))` (`acos_pi`); `|x| > 1` and NaN to NaN.

In round-to-nearest that is the family's promise `.cr` (`acosCPFn_cr`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.ArcT
public import Mathri.Atan.F32.CR.CellPoly.ArcTiny
public import Mathri.Atan.F32.CR.CellPoly.Near
public import Mathri.Atan.F32.CR.CellPoly.TMD
public import Mathri.Atan.Spec
import Mathri.Atan.F32.CR.CellPoly.Spec
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Decode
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

/-- Every listed `x` that is no exception: its kernel's result in the mode `m` rounds in `m` as
the cell does. -/
def acosNearEval (m : Mode) (W : ACPWords) (Tn : List (BitVec 64)) (E near : List (ℕ × ℕ)) :
    Bool :=
  near.all fun p => (E.map Prod.fst).contains p.1 ||
    acpInCellM m p.2 (acosKerCPM m W Tn (BitVec.ofNat 32 p.1))

/-- Every exception `(u, z)`: a word listed in `near` with a cell `n` that holds the positive `z`. -/
def acosExcOK (E near : List (ℕ × ℕ)) : Bool :=
  E.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => acpInCellS false n (f64w p.2)
    | none => false

/-- The checks of an `acosf` instance. -/
structure ACOK (W : ACPWords) (c2 c4 c6 : ℚ) (d : ℕ) (Tn : List (BitVec 64))
    (E near : List (ℕ × ℕ)) : Prop where
  inst : ACPInst W c2 c4 c6 d
  poly : ACPPolyOK c2 c4 c6
  tn : arcTnOK d Tn = true
  excOK : acosExcOK E near = true
  nearEval : ∀ m : Mode, acosNearEval m W Tn E near = true

/-- What `mathri_acosf_cr` promises in the mode `m`: the rounding of `arccos x` in `m` on every
finite input of `[-1, 1]`, NaN elsewhere. -/
def AcosSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ 1 → F32.IsRound m (arccos (F32.val x)) (f x)) ∧
    ArcNaN32 f

/-- **Round-to-nearest**: the family's promise `.cr`. -/
theorem acosSpec32CR_of_RM {f : Binary32 → Binary32} (h : AcosSpec32RM .nearest f) :
    AcosSpec32CR f := by
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have h4 : Model.roundAt F32.fmt (4 : ℝ) .nearest = 4 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨1, 2, by norm_num, by norm_num,
      by norm_num⟩) _
  have hM : (4 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx h1 => ?_, h.2⟩
  have hr := h.1 x hx h1
  have p := pi_lt_four
  have a1 : arccos (F32.val x) ≤ 4 := by
    have := arccos_le_pi (F32.val x); linarith only [this, p]
  have a2 : 0 ≤ arccos (F32.val x) := arccos_nonneg _
  have r1 := (Model.roundAt_mono F32.fmt a1 _ : Model.roundAt F32.fmt _ .nearest ≤ _)
  have r2 := (Model.roundAt_mono F32.fmt a2 _ : Model.roundAt F32.fmt _ .nearest ≤ _)
  rw [h4] at r1
  rw [hz] at r2
  unfold F32.IsRound at hr
  rw [ite_eq_left (abs_le.2 ⟨by linarith only [r2, hM], by linarith only [r1, hM]⟩)] at hr
  exact ⟨hr.1, hr.2.1⟩

/-! ## The kernel path -/

/-- **The kernel of `acosf`** on `0 < |x| < 1`: within `2^-49·arccos x` of `arccos x`. -/
theorem acosKer_acc (m : Mode) {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {Tn : List (BitVec 64)}
    {E near : List (ℕ × ℕ)} (h : ACOK W c2 c4 c6 d Tn E near) {x : Binary32} (hx : F32.Fin32 x)
    (hx0 : F32.val x ≠ 0)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    Fin64 (acosKerCPM m W Tn (F32.wordOf x)) ∧
      |val (acosKerCPM m W Tn (F32.wordOf x)) - arccos (F32.val x)| ≤
        1 / 2 ^ 49 * arccos (F32.val x) := by
  obtain ⟨fX, vX⟩ := arcAbs hx
  obtain ⟨-, b2, -, -⟩ := arc_abs_bounds hx
  have hA1 := b2 hw1
  have hA0 : 0 < |F32.val x| := abs_pos.2 hx0
  set X := (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32)
  obtain ⟨fa, va⟩ := extM_spec m fX
  rw [vX] at va
  have hg : F32.OnGrid (val (extM m X)) := by rw [va, ← vX]; exact F32.onGrid_val fX
  obtain ⟨ft, et, hτ0, hτ1⟩ := acosT_spec m fa hg (by rw [va]; exact hA0) (by rw [va]; exact hA1)
  rw [va] at et hτ0 hτ1
  have hsg := F32.val_word_sign x hx
  have hu32 := F32.bits32_lt x
  have hu' : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
    show (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]
  have c31 : (0x80000000#32).toNat = 2 ^ 31 := rfl
  have hA : arccos |F32.val x| = arctan (√(1 - |F32.val x| ^ 2) / |F32.val x|) :=
    Mathri.Real.arccos_eq_atan_div hA0
  unfold acosKerCPM
  rw [hu', c31]
  by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · rw [ite_eq_left hp]
    obtain ⟨fy, ey⟩ := arcKer_tau m h.inst h.poly (arcTabOK_T h.inst) ft hτ0 hτ1 et
    have hv : |F32.val x| = F32.val x := abs_of_nonneg (hsg.1 hp)
    have e : arcFT false (√(1 - |F32.val x| ^ 2) / |F32.val x|) = arccos (F32.val x) := by
      rw [arcFT, ite_eq_right Bool.false_ne_true, ← hA, hv]
    rw [e] at ey
    exact ⟨fy, ey⟩
  · rw [ite_eq_right hp]
    obtain ⟨fy, ey⟩ := arcKer_tau m h.inst h.poly (arcTabOK_Tn h.tn) ft hτ0 hτ1 et
    have hv : |F32.val x| = -F32.val x := abs_of_nonpos (hsg.2.1 (by omega))
    have e : arcFT true (√(1 - |F32.val x| ^ 2) / |F32.val x|) = arccos (F32.val x) := by
      rw [arcFT, ite_eq_left rfl, ← hA, hv, arccos_neg, sub_sub_cancel]
    rw [e] at ey
    exact ⟨fy, ey⟩

/-- **`0 < |x| < 1`**: the exceptions around the rounded kernel give the rounding of `arccos x`
in `m`. -/
theorem acos_main {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {Tn : List (BitVec 64)}
    {E near : List (ℕ × ℕ)} (h : ACOK W c2 c4 c6 d Tn E near) (hax : Mathri.TMD.AcosfCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound m (arccos (F32.val x))
      (cpExc m E (F32.wordOf x) (rndM m (acosKerCPM m W Tn (F32.wordOf x)))) := by
  obtain ⟨fy, hyA⟩ := acosKer_acc m h hx hx0 hw1
  obtain ⟨-, b2, -, -⟩ := arc_abs_bounds hx
  have hA1 := b2 hw1
  have hax1 := hax x hx hx0 hA1
  set A := arccos (F32.val x) with hAdef
  have hA : 0 < A := arccos_pos.2 (lt_of_le_of_lt (le_abs_self _) hA1)
  have hAabs : |A| = A := abs_of_pos hA
  have hux : F32.wordOf x = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) := rfl
  obtain ⟨u, hu⟩ : ∃ u, ExecFloat.Binary.toNatBits x = u := ⟨_, rfl⟩
  have hu32 : u < 2 ^ 32 := hu ▸ F32.bits32_lt x
  rw [hux, hu] at fy hyA ⊢
  rw [hu] at hax1
  set y := acosKerCPM m W Tn (BitVec.ofNat 32 u)
  have hy := abs_le.1 hyA
  have hy0 : 0 < val y := by
    have : 1 / 2 ^ 49 * A ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right (by norm_num) hA.le
    linarith only [hy.1, this, hA]
  have hA4 : A < 4 := by
    have := arccos_le_pi (F32.val x); have p := pi_lt_four; linarith only [this, p]
  have hM : (8 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hymax : val y ≤ F32.maxR := by
    have : 1 / 2 ^ 49 * A ≤ A := by linarith only [hA]
    linarith only [hy.2, this, hA4, hM]
  have hyabs : |val y| = val y := abs_of_pos hy0
  have hsgn : val y < 0 ↔ A < 0 :=
    ⟨fun h => absurd h (not_lt.2 hy0.le), fun h => absurd h (not_lt.2 hA.le)⟩
  have fin : ∀ n : ℕ, F32.g25 n < val y → val y < F32.g25 (n + 1) → F32.g25 n < A →
      A < F32.g25 (n + 1) → F32.IsRound m A (rndM m y) :=
    fun n a1 a2 v1 v2 => F32.isRound_of_cell_signed m n fy hy0.ne' hsgn
      (by rw [hyabs]; exact hymax) (by rw [hyabs]; exact a1) (by rw [hyabs]; exact a2)
      (by rw [hAabs]; exact v1) (by rw [hAabs]; exact v2)
  rcases cpExc_cases m E (BitVec.ofNat 32 u) (rndM m y) with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    cases hl : near.lookup u with
    | none =>
      rw [hl] at hax1
      obtain ⟨n, h1, h2⟩ := hax1
      unfold Mathri.TMD.acosfCellB at h1 h2
      have hb0 : 0 < 1 / 2 ^ 49 * A := by positivity
      exact fin n (by linarith only [h1, hy.1]) (by linarith only [h2, hy.2])
        (by linarith only [h1, hb0]) (by linarith only [h2, hb0])
    | some n =>
      rw [hl] at hax1
      obtain ⟨hv1, hv2⟩ := hax1
      have hc := List.all_eq_true.1 (h.nearEval m) (u, n) (mem_of_lookup hl)
      simp only [Bool.or_eq_true] at hc
      rcases hc with hskip | hc
      · exfalso
        obtain ⟨b, hb⟩ : ∃ b, (u, b) ∈ E := by simpa using hskip
        exact hnone _ hb rfl
      · obtain ⟨-, apos, -, hr⟩ := acpInCellM_spec hc
        exact rndM_isRound m fy apos hymax hA (hr.trans (F32.roundAt_cell m n hv1 hv2).symm)
  · -- an exception: its binary64 lies in the cell of `arccos x`
    rw [hres]
    have hp := List.all_eq_true.1 h.excOK p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : u = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32,
        Nat.mod_eq_of_lt hp32] at this
    rw [← hpx] at hpc
    cases hl : near.lookup u with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc hax1
      simp only at hpc
      obtain ⟨hv1, hv2⟩ := hax1
      obtain ⟨zf, zs, z0, z1, z2, zmax⟩ := acpInCellS_spec hpc
      refine F32.isRound_of_cell_signed m n zf z0 ?_ zmax z1 z2 (by rw [hAabs]; exact hv1)
        (by rw [hAabs]; exact hv2)
      rw [zs]
      exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h (not_lt.2 hA.le)⟩

/-! ## The shell -/

private theorem ac_c2 : (0x3f800000#32).toNat = 0x3f800000 := rfl

/-- The rounding of `0` is `+0` in every mode. -/
private theorem isRound_zero (m : Mode) :
    F32.IsRound m 0 (ExecFloat.Binary.ofNatBits (0#32).toNat) := by
  show F32.IsRound m 0 (ExecFloat.Binary.ofNatBits 0)
  obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  have h0 : Model.roundAt F32.fmt (0 : ℝ) m = 0 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _
  unfold F32.IsRound
  rw [h0, abs_zero, ite_eq_left (by rw [F32.maxR, F32.posMax_eq]; positivity)]
  refine ⟨hzf, by rw [hzv]; simp, fun _ => ?_⟩
  simp only [lt_irrefl, iff_false]
  decide

/-- **Every finite input of `[-1, 1]`**: the rounding of `arccos x` in `m`. -/
theorem acosCPF_isRound {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {Tn : List (BitVec 64)}
    {E near : List (ℕ × ℕ)} (h : ACOK W c2 c4 c6 d Tn E near) (hax : Mathri.TMD.AcosfCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) :
    F32.IsRound m (arccos (F32.val x)) (acosCPF m W Tn E x) := by
  obtain ⟨-, -, b3, b4⟩ := arc_abs_bounds hx
  have hsg := F32.val_word_sign x hx
  have hu32 := F32.bits32_lt x
  have hu' : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
    show (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]
  unfold acosCPF
  dsimp only
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · have hw : (F32.wordOf x &&& 0x7fffffff#32) = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [F32.ax_toNat, hz]; rfl
    rw [ite_eq_left hw, hsg.2.2.2 hz, arccos_zero]
    have key := acp_pi2 m false
    simp only [Bool.false_eq_true, ↓reduceIte] at key
    exact key
  have hw : (F32.wordOf x &&& 0x7fffffff#32) ≠ 0#32 := fun e => by
    have := congrArg BitVec.toNat e; rw [F32.ax_toNat] at this; exact hz this
  rw [ite_eq_right hw, F32.ax_toNat, ac_c2]
  by_cases hk : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
  · rw [ite_eq_left hk]
    exact acos_main h hax m hx (hsg.2.2.1 hz) hk
  rw [ite_eq_right hk]
  have he : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := by
    by_contra hc
    have := b4 (by omega); linarith only [this, h1]
  have habs := b3 he
  by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hv : F32.val x = 1 := by
      have := hsg.1 hp; rw [abs_of_nonneg this] at habs; exact habs
    have hw1 : F32.wordOf x = 0x3f800000#32 := by
      apply BitVec.eq_of_toNat_eq; rw [hu']; rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl]
      omega
    rw [ite_eq_left hw1, hv, arccos_one]
    exact isRound_zero m
  · have hv : F32.val x = -1 := by
      have := hsg.2.1 (by omega); rw [abs_of_nonpos this] at habs; linarith only [habs]
    have hw1 : F32.wordOf x ≠ 0x3f800000#32 := fun e => by
      have := congrArg BitVec.toNat e
      rw [hu', show (0x3f800000#32).toNat = 0x3f800000 from rfl] at this; omega
    have hw2 : F32.wordOf x = 0xbf800000#32 := by
      apply BitVec.eq_of_toNat_eq; rw [hu']; rw [show (0xbf800000#32).toNat = 0xbf800000 from rfl]
      omega
    rw [ite_eq_right hw1, ite_eq_left hw2, hv, arccos_neg_one]
    exact acos_pi m

/-- NaN off `[-1, 1]`. -/
theorem acosCPF_nan (m : Mode) (W : ACPWords) (Tn : List (BitVec 64)) (E : List (ℕ × ℕ)) :
    ArcNaN32 (acosCPF m W Tn E) := by
  intro x hx
  have hu32 := F32.bits32_lt x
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
  have hu' : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
    show (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]
  unfold acosCPF
  dsimp only
  have n1 : (F32.wordOf x &&& 0x7fffffff#32) ≠ 0#32 := fun e => by
    have := congrArg BitVec.toNat e; rw [F32.ax_toNat] at this
    rw [this] at hbig; exact absurd hbig (by norm_num)
  have n2 : F32.wordOf x ≠ 0x3f800000#32 := fun e => by
    have := congrArg BitVec.toNat e
    rw [hu', show (0x3f800000#32).toNat = 0x3f800000 from rfl] at this; omega
  have n3 : F32.wordOf x ≠ 0xbf800000#32 := fun e => by
    have := congrArg BitVec.toNat e
    rw [hu', show (0xbf800000#32).toNat = 0xbf800000 from rfl] at this; omega
  rw [ite_eq_right n1, F32.ax_toNat, ac_c2, ite_eq_right (by omega), ite_eq_right n2,
    ite_eq_right n3]
  decide

/-- **`mathri_acosf_cr` in every mode**, from the checks and the axiom's statement. -/
theorem acosCPFn_spec {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {Tn : List (BitVec 64)}
    {E near : List (ℕ × ℕ)} (h : ACOK W c2 c4 c6 d Tn E near) (hax : Mathri.TMD.AcosfCell near)
    {H : Mathri.IR.ExHash} (hH : cpHashOK H E = true) (name : String) (m : Mode) :
    AcosSpec32RM m ((acosCPFn W Tn E H name).runM m) := by
  rw [show (acosCPFn W Tn E H name).runM m = acosCPF m W Tn E from
    funext (acosCPFn_runM m W Tn hH name)]
  exact ⟨fun x hx h1 => acosCPF_isRound h hax m hx h1, acosCPF_nan m W Tn E⟩

/-- **Round-to-nearest**: the family's promise `.cr`. -/
theorem acosCPFn_cr {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {Tn : List (BitVec 64)}
    {E near : List (ℕ × ℕ)} (h : ACOK W c2 c4 c6 d Tn E near) (hax : Mathri.TMD.AcosfCell near)
    {H : Mathri.IR.ExHash} (hH : cpHashOK H E = true) (name : String) :
    AcosSpec32CR (acosCPFn W Tn E H name).run := by
  have e : (acosCPFn W Tn E H name).run = (acosCPFn W Tn E H name).runM .nearest :=
    funext fun x => (Mathri.IR.Fn1.runM_nearest _ x).symm
  rw [e]
  exact acosSpec32CR_of_RM (acosCPFn_spec h hax hH name .nearest)

end Mathri.Atan
