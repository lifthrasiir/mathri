/-
`mathri_asinf_cr` on the square-root reduction (`Mathri.Atan.F32.CR.CellPoly.SqFn`) rounds
`arcsin x` correctly in every rounding mode (`asinSqCFn_spec`), under the axiom
`Mathri.TMD.asinf_cell` and the checks of `ASQOK`, as `Mathri.Atan.F32.CR.CellPoly.AsinSpec` does
for the earlier kernel:

* `|x| < 2^-12`: `Mathri.Atan.asin_tiny`; `±0` give themselves;
* `2^-12 ≤ |x| < 1`: the signed kernel is within `2^-49·|arcsin x|` of `arcsin x`
  (`asqAsinKer_acc`), so the axiom's cell of `arcsin|x|` holds its magnitude, unless `|x|` is
  listed. A listed `|x|` is checked by evaluation in each mode for both signs
  (`asqAsinNearEval`), an exception by its value (`acpExcOK`);
* `±1`: `rnd(±RN(π/2))` (`acp_pi2`); `|x| > 1` and NaN to NaN.

In round-to-nearest that is the family's promise `.cr` (`asinSqCFn_cr`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.AsinSpec
public import Mathri.Atan.F32.CR.CellPoly.SqFn
import Mathri.Atan.F32.CR.CellPoly.SqRun
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.Atan.F32.CR.CellPoly.SqAcc
import Mathri.Atan.F32.CR.CellPoly.Spec
import Mathri.Atan.F32.CR.CellPoly.Tiny
import Mathri.F32.Bits
import Mathri.F32.CellNeg
import Mathri.F32.Class
import Mathri.F32.Cmp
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

/-- Every listed `|x|`, of either sign unless an exception: the signed kernel's result in the
mode `m` rounds as the cell does (for `x < 0`, its negation in `m.negate`). -/
def asqAsinNearEval (m : Mode) (E near : List (ℕ × ℕ)) : Bool :=
  near.all fun p =>
    ((E.map Prod.fst).contains p.1 ||
      acpInCellM m p.2 (asqAsinKerM nf m (BitVec.ofNat 32 p.1))) &&
    ((E.map Prod.fst).contains (p.1 + 2 ^ 31) ||
      acpInCellM m.negate p.2 (-asqAsinKerM nf m (BitVec.ofNat 32 (p.1 + 2 ^ 31))))

/-- The checks of an `asinf` instance on the square-root reduction. -/
structure ASQOK (nf : Bool) (E near : List (ℕ × ℕ)) : Prop where
  excOK : acpExcOK E near = true
  nearEval : ∀ m : Mode, asqAsinNearEval nf m E near = true

/-- The axiom at a listed `|x|`. -/
private theorem asq_asin_ax_some {near : List (ℕ × ℕ)} (hax : Mathri.TMD.AsinfCell near)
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
private theorem asq_asin_ax_none {near : List (ℕ × ℕ)} (hax : Mathri.TMD.AsinfCell near)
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

/-- **`2^-12 ≤ |x| < 1`**: the exceptions around the rounded signed kernel give the rounding of
`arcsin x` in `m`. -/
theorem asq_asin_main {E near : List (ℕ × ℕ)} (h : ASQOK nf E near)
    (hax : Mathri.TMD.AsinfCell near) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound m (arcsin (F32.val x))
      (cpExc m E (F32.wordOf x) (rndM m (asqAsinKerM nf m (F32.wordOf x)))) := by
  obtain ⟨fy, hyA⟩ := asqAsinKer_acc nf m hx hw0 hw1
  obtain ⟨b1, b2, -, -⟩ := arc_abs_bounds hx
  have hA0 := b1 hw0
  have hA1 := b2 hw1
  have hsg := F32.val_word_sign x hx
  have hux : F32.wordOf x = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) := rfl
  set A := arcsin |F32.val x| with hAdef
  have hApos : 0 < |F32.val x| := lt_of_lt_of_le (by norm_num) hA0
  have hA : 0 < A := arcsin_pos.2 hApos
  have hvabs : |arcsin (F32.val x)| = A := abs_arcsin _
  rw [hvabs] at hyA
  obtain ⟨u, hu⟩ : ∃ u, ExecFloat.Binary.toNatBits x = u := ⟨_, rfl⟩
  have hu32 : u < 2 ^ 32 := hu ▸ F32.bits32_lt x
  rw [hux] at fy hyA ⊢
  rw [hu] at hw0 hw1 hsg fy hyA ⊢
  obtain ⟨w, hwd⟩ : ∃ w, u % 2 ^ 31 = w := ⟨_, rfl⟩
  rw [hwd] at hw0 hw1
  have hneg : arcsin (F32.val x) < 0 ↔ 2 ^ 31 ≤ u := by
    have hx0 : F32.val x ≠ 0 := fun e => by rw [e, abs_zero] at hApos; exact lt_irrefl _ hApos
    constructor
    · intro hl; by_contra hc
      have := arcsin_nonneg.2 (hsg.1 (by omega)); linarith only [this, hl]
    · intro hc
      have hlt : F32.val x < 0 := lt_of_le_of_ne (hsg.2.1 hc) hx0
      by_contra hc'
      exact absurd (arcsin_nonneg.1 (not_lt.1 hc')) (not_le.2 hlt)
  -- the kernel: of the sign of `arcsin x`, its magnitude within `2^-49·A` of `A`
  set y := asqAsinKerM nf m (BitVec.ofNat 32 u)
  set F := arcsin (F32.val x)
  have hFA : |F| = A := hvabs
  have hb0 : 0 < 1 / 2 ^ 49 * A := by positivity
  have hbA : 1 / 2 ^ 49 * A < A := by linarith only [hA]
  have hyabs : |(|val y| - A)| ≤ 1 / 2 ^ 49 * A := by
    have := (abs_abs_sub_abs_le_abs_sub (val y) F).trans hyA; rwa [hFA] at this
  have hy := abs_le.1 hyabs
  have hysg : val y < 0 ↔ F < 0 := by
    have h1 := abs_le.1 hyA
    rcases lt_or_ge F 0 with hF | hF
    · rw [abs_of_neg hF] at hFA
      exact ⟨fun _ => hF, fun _ => by linarith only [h1.2, hFA, hbA]⟩
    · rw [abs_of_nonneg hF] at hFA
      exact ⟨fun hl => by linarith only [h1.1, hFA, hbA, hl], fun hl => absurd hl (not_lt.2 hF)⟩
  have hy0 : val y ≠ 0 := by
    intro e; rw [e, abs_zero] at hy; linarith only [hy.1, hbA]
  have hA2 : A < 2 := by
    have := arcsin_le_pi_div_two |F32.val x|; have p := pi_lt_d2; linarith only [this, p]
  have hM : (4 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hymax : |val y| ≤ F32.maxR := by linarith only [hy.2, hbA, hA2, hM]
  have fin : ∀ n : ℕ, F32.g25 n < |val y| → |val y| < F32.g25 (n + 1) → F32.g25 n < A →
      A < F32.g25 (n + 1) → F32.IsRound m F (rndM m y) :=
    fun n a1 a2 v1 v2 => F32.isRound_of_cell_signed m n fy hy0 hysg hymax a1 a2
      (by rw [hFA]; exact v1) (by rw [hFA]; exact v2)
  have hw' : ExecFloat.Binary.toNatBits x % 2 ^ 31 = w := by rw [hu, hwd]
  rcases cpExc_cases m E (BitVec.ofNat 32 u) (rndM m y) with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    cases hl : near.lookup w with
    | none =>
      obtain ⟨n, h1, h2⟩ := asq_asin_ax_none hax hx (by omega) (by omega) (by rw [hw']; exact hl)
      exact fin n (by linarith only [h1, hy.1]) (by linarith only [h2, hy.2])
        (by linarith only [h1, hb0]) (by linarith only [h2, hb0])
    | some n =>
      obtain ⟨hv1, hv2⟩ := asq_asin_ax_some hax hx (by omega) (by omega) (by rw [hw']; exact hl)
      have hc := List.all_eq_true.1 (h.nearEval m) (w, n) (mem_of_lookup hl)
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      obtain ⟨hcp, hcn⟩ := hc
      by_cases hpos : u < 2 ^ 31
      · have huw : u = w := by omega
        have hFp : F = A := by
          rw [← hFA]; exact (abs_of_nonneg (arcsin_nonneg.2 (hsg.1 hpos))).symm
        rcases hcp with hskip | hc1
        · exfalso
          obtain ⟨b, hb⟩ : ∃ b, (w, b) ∈ E := by simpa using hskip
          exact hnone _ hb (by rw [huw])
        · rw [← huw] at hc1
          obtain ⟨-, apos, -, hr⟩ := acpInCellM_spec hc1
          rw [hFp]
          exact rndM_isRound m fy apos (by rw [abs_of_pos apos] at hymax; exact hymax) hA
            (hr.trans (F32.roundAt_cell m n hv1 hv2).symm)
      · have huw : u = w + 2 ^ 31 := by omega
        have hFn : F = -A := by
          have hn : F < 0 := hneg.2 (by omega)
          rw [← hFA, abs_of_neg hn, neg_neg]
        rcases hcn with hskip | hc2
        · exfalso
          obtain ⟨b, hb⟩ : ∃ b, (w + 2 ^ 31, b) ∈ E := by simpa using hskip
          exact hnone _ hb (by rw [huw])
        · rw [← huw] at hc2
          obtain ⟨-, apos, -, hr⟩ := acpInCellM_spec hc2
          rw [val_neg fy] at apos hr
          have hyn : val y < 0 := by linarith only [apos]
          rw [hFn]
          refine rndM_isRound_neg m fy hyn
            (by rw [abs_of_neg hyn] at hymax; linarith only [hymax]) (by linarith only [hA]) ?_
          have e := Model.roundAt_neg F32.fmt (-val y) m
          rw [neg_neg] at e
          rw [e, hr, Model.roundAt_neg F32.fmt A m, F32.roundAt_cell m.negate n hv1 hv2]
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
      obtain ⟨hv1, hv2⟩ := asq_asin_ax_some hax hx (by omega) (by omega) (by rw [hw']; exact hl)
      refine F32.isRound_of_cell_signed m n zf z0 ?_ zmax z1 z2 (by rw [hFA]; exact hv1)
        (by rw [hFA]; exact hv2)
      rw [zs, hneg, decide_eq_true_eq]

/-! ## The shell -/

private theorem asq_as_c1 : (0x39800000#32).toNat = 0x39800000 := rfl
private theorem asq_as_c2 : (0x3f800000#32).toNat = 0x3f800000 := rfl

/-- **Every finite nonzero input of `[-1, 1]`**: the rounding of `arcsin x` in `m`. -/
theorem asinSqCF_isRound {E near : List (ℕ × ℕ)}
    (h : ASQOK nf E near) (hax : Mathri.TMD.AsinfCell near) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) (h0 : F32.val x ≠ 0) :
    F32.IsRound m (arcsin (F32.val x)) (asinSqCF nf m E x) := by
  obtain ⟨-, -, b3, b4⟩ := arc_abs_bounds hx
  unfold asinSqCF
  dsimp only
  rw [F32.ax_toNat, asq_as_c1, asq_as_c2]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · rw [ite_eq_left ht]; exact asin_tiny m hx h0 ht
  rw [ite_eq_right ht]
  by_cases hk : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
  · rw [ite_eq_left hk]
    exact asq_asin_main nf h hax m hx (by omega) hk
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
theorem asinSqCF_zero (m : Mode) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : asinSqCF nf m E x = x := by
  have hw := F32.word_zero hx h0
  have hb := F32.bits32_lt x
  have ht : asinSqCF nf m E x = rndM m (mul64M m (extM m x) (f64w wArcTiny)) := by
    unfold asinSqCF
    dsimp only
    rw [F32.ax_toNat, asq_as_c1, ite_eq_left (by omega)]
  rw [ht]
  have hx' := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 31)
    with e | e <;> rw [e] at hx' <;> rw [hx'] <;>
    cases m <;> float_decide [rndM, extM, f64w, wArcTiny]

/-- NaN off `[-1, 1]`. -/
theorem asinSqCF_nan (m : Mode) (E : List (ℕ × ℕ)) :
    ArcNaN32 (asinSqCF nf m E) := by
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
  unfold asinSqCF
  dsimp only
  rw [F32.ax_toNat, asq_as_c1, asq_as_c2, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (fun e => by
      have := congrArg BitVec.toNat e
      rw [F32.ax_toNat, asq_as_c2] at this
      omega)]
  decide

/-- **`mathri_asinf_cr` in every mode**, from the checks and the axiom's statement. -/
theorem asinSqCFn_spec {E near : List (ℕ × ℕ)}
    (h : ASQOK nf E near) (hax : Mathri.TMD.AsinfCell near) {H : Mathri.IR.ExHash}
    (hH : E = [] ∨ cpHashOK H E = true) (name : String) (m : Mode) :
    AsinSpec32RM m ((asinSqCFn nf E H name).runM m) := by
  rw [show (asinSqCFn nf E H name).runM m = asinSqCF nf m E from funext (asinSqCFn_runM nf m hH name)]
  exact ⟨fun x hx h1 h0 => asinSqCF_isRound nf h hax m hx h1 h0, asinSqCF_nan nf m E,
    fun x hx h0 => asinSqCF_zero nf m E hx h0⟩

/-- **Round-to-nearest**: the family's promise `.cr`. -/
theorem asinSqCFn_cr {E near : List (ℕ × ℕ)}
    (h : ASQOK nf E near) (hax : Mathri.TMD.AsinfCell near) {H : Mathri.IR.ExHash}
    (hH : E = [] ∨ cpHashOK H E = true) (name : String) :
    AsinSpec32CR (asinSqCFn nf E H name).run := by
  have e : (asinSqCFn nf E H name).run = (asinSqCFn nf E H name).runM .nearest :=
    funext fun x => (Mathri.IR.Fn1.runM_nearest _ x).symm
  rw [e]
  exact asinSpec32CR_of_RM (asinSqCFn_spec nf h hax hH name .nearest)

end Mathri.Atan
