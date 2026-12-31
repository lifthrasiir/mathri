/-
`mathri_acosf_cr` on the square-root reduction (`Mathri.Atan.F32.CR.CellPoly.SqFn`) rounds
`arccos x` correctly in every rounding mode (`acosSqCFn_spec`), under the axiom
`Mathri.TMD.acosf_cell` and the checks of `ACQOK`, as `Mathri.Atan.F32.CR.CellPoly.AcosSpec` does
for the earlier kernel:

* `±0`: `rnd(RN(π/2))` (`acp_pi2`);
* `0 < |x| < 1`: the kernel is within `2^-49·arccos x` of `arccos x` (`asqAcosKer_acc`), so the
  axiom's cell of `arccos x` holds it, unless `x` is listed. A listed `x` is checked by evaluation
  in each mode (`asqAcosNearEval`), an exception by its value (`acosExcOK`);
* `1`: `+0`; `-1`: `rnd(RN(π))` (`acos_pi`); `|x| > 1` and NaN to NaN.

In round-to-nearest that is the family's promise `.cr` (`acosSqCFn_cr`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.AcosSpec
public import Mathri.Atan.F32.CR.CellPoly.SqFn
import Mathri.Atan.F32.CR.CellPoly.SqRun
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.Atan.F32.CR.CellPoly.SqAcc
import Mathri.Atan.F32.CR.CellPoly.Spec
import Mathri.Atan.F32.CR.CellPoly.Tiny
import Mathri.F32.Bits
import Mathri.F32.CellNeg
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Grid
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F64.ModeRound
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

variable (nf : Bool)

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Every listed `x` that is no exception: its kernel's result in the mode `m` rounds in `m` as
the cell does. -/
def asqAcosNearEval (m : Mode) (E near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => (E.map Prod.fst).contains p.1 ||
    acpInCellM m p.2 (asqAcosKerM nf m (BitVec.ofNat 32 p.1))

/-- The checks of an `acosf` instance on the square-root reduction. -/
structure ACQOK (nf : Bool) (E near : List (ℕ × ℕ)) : Prop where
  excOK : acosExcOK E near = true
  nearEval : ∀ m : Mode, asqAcosNearEval nf m E near = true

/-- **`0 < |x| < 1`**: the exceptions around the rounded kernel give the rounding of `arccos x`
in `m`. -/
theorem asq_acos_main {E near : List (ℕ × ℕ)} (h : ACQOK nf E near) (hax : Mathri.TMD.AcosfCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound m (arccos (F32.val x))
      (cpExc m E (F32.wordOf x) (rndM m (asqAcosKerM nf m (F32.wordOf x)))) := by
  obtain ⟨fy, hyA⟩ := asqAcosKer_acc nf m hx hx0 hw1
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
  set y := asqAcosKerM nf m (BitVec.ofNat 32 u)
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

private theorem asq_ac_c2 : (0x3f800000#32).toNat = 0x3f800000 := rfl

/-- The rounding of `0` is `+0` in every mode. -/
private theorem asq_isRound_zero (m : Mode) :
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
theorem acosSqCF_isRound {E near : List (ℕ × ℕ)} (h : ACQOK nf E near) (hax : Mathri.TMD.AcosfCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) :
    F32.IsRound m (arccos (F32.val x)) (acosSqCF nf m E x) := by
  obtain ⟨-, -, b3, b4⟩ := arc_abs_bounds hx
  have hsg := F32.val_word_sign x hx
  have hu32 := F32.bits32_lt x
  have hu' : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
    show (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]
  unfold acosSqCF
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
  rw [ite_eq_right hw, F32.ax_toNat, asq_ac_c2]
  by_cases hk : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
  · rw [ite_eq_left hk]
    exact asq_acos_main nf h hax m hx (hsg.2.2.1 hz) hk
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
    exact asq_isRound_zero m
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
theorem acosSqCF_nan (m : Mode) (E : List (ℕ × ℕ)) :
    ArcNaN32 (acosSqCF nf m E) := by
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
  unfold acosSqCF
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
  rw [ite_eq_right n1, F32.ax_toNat, asq_ac_c2, ite_eq_right (by omega), ite_eq_right n2,
    ite_eq_right n3]
  decide

/-- **`mathri_acosf_cr` in every mode**, from the checks and the axiom's statement. -/
theorem acosSqCFn_spec {E near : List (ℕ × ℕ)} (h : ACQOK nf E near) (hax : Mathri.TMD.AcosfCell near)
    {H : Mathri.IR.ExHash} (hH : E = [] ∨ cpHashOK H E = true) (name : String) (m : Mode) :
    AcosSpec32RM m ((acosSqCFn nf E H name).runM m) := by
  rw [show (acosSqCFn nf E H name).runM m = acosSqCF nf m E from
    funext (acosSqCFn_runM nf m hH name)]
  exact ⟨fun x hx h1 => acosSqCF_isRound nf h hax m hx h1, acosSqCF_nan nf m E⟩

/-- **Round-to-nearest**: the family's promise `.cr`. -/
theorem acosSqCFn_cr {E near : List (ℕ × ℕ)} (h : ACQOK nf E near) (hax : Mathri.TMD.AcosfCell near)
    {H : Mathri.IR.ExHash} (hH : E = [] ∨ cpHashOK H E = true) (name : String) :
    AcosSpec32CR (acosSqCFn nf E H name).run := by
  have e : (acosSqCFn nf E H name).run = (acosSqCFn nf E H name).runM .nearest :=
    funext fun x => (Mathri.IR.Fn1.runM_nearest _ x).symm
  rw [e]
  exact acosSpec32CR_of_RM (acosSqCFn_spec nf h hax hH name .nearest)

end Mathri.Atan
