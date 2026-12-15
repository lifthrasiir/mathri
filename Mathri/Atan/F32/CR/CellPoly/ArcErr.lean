/-
The kernel of the CellPoly `mathri_asinf_cr` and `mathri_acosf_cr` (`arcKerM`) on a finite binary64
`2^-13 ≤ t ≤ 2^199`, in any rounding mode (`arcKer_acc`): `T[i] + v` within `2^-51·arctan t` of
`arctan t`, and `Tn[i] - v` within `2^-51·(π - arctan t)` of `π - arctan t`.

* `arcEval_spec`: the evaluation `T + (h + h·q)`, or `T - (h + h·q)`, against
  `T ± h·(1 + P(h))` (`Mathri.Atan.acp_y_real` with `-h` for the minus sign), also at `h = 0`,
  where `t` is a centre and the result is `T` exactly;
* `arcTnOK`: the table `Tn[i]` against FloatLib's enclosures of `π - arctan C[i]` (`π/2` at `193`);
* `arcKer_acc`: the reduction (`arcRed_spec`, `h` within `3·2^-52` of `x`), the Lipschitz bound of
  `h ↦ h·(1 + P(h))` (`acp_lip`), the table and the polynomial (`acpPoly_acc`): about
  `1.83·2^-52` relatively, below `2^-6` without a table entry about `1.26·2^-52`.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.ArcRed
public import Mathri.Atan.F32.CR.CellPoly.Err
public import Mathri.Atan.F32.CR.CellPoly.Poly

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The evaluation, with either sign -/

/-- `h·q` and `h + h·q` at `h = 0`: zero, exactly. -/
private theorem arcV_zero (m : Mode) {h q : Binary64} (hf : Fin64 h) (hq : Fin64 q)
    (h0 : val h = 0) :
    Fin64 (add64M m h (mul64M m h q)) ∧ val (add64M m h (mul64M m h q)) = 0 := by
  obtain ⟨fp, vp⟩ := mulM_exact m hf hq (by rw [h0, zero_mul, abs_zero]; positivity)
    (by rw [h0, zero_mul]; exact onGrid_zero)
  rw [h0, zero_mul] at vp
  obtain ⟨fs, vs⟩ := addM_exact m hf fp (by rw [h0, vp, add_zero, abs_zero]; positivity)
    (by rw [h0, vp, add_zero]; exact onGrid_zero)
  rw [h0, vp, add_zero] at vs
  exact ⟨fs, vs⟩

/-- The last addition `T + s`: exact when `T = 0`, otherwise within `2^-52` relatively. -/
private theorem arc_last (m : Mode) {T s : Binary64} (hT : Fin64 T) (hs : Fin64 s) (hT4 : |val T| ≤ 4)
    (hs1 : |val s| ≤ 1) :
    Fin64 (add64M m T s) ∧ (val T = 0 ∧ val (add64M m T s) = val s ∨
      val T ≠ 0 ∧ |val (add64M m T s) - (val T + val s)| ≤ 1 / 2 ^ 52 * |val T + val s| + 2 * η) := by
  obtain ⟨g, e, -⟩ := rm_add m hT hs hT4 hs1 (by norm_num)
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu] at e
  refine ⟨g, ?_⟩
  by_cases hT0 : val T = 0
  · left
    refine ⟨hT0, ?_⟩
    have := (addM_exact m hT hs (by rw [hT0, zero_add]; exact hs1.trans (by norm_num))
      (by rw [hT0, zero_add]; exact onGrid_val hs)).2
    rw [show add64M m T s = ExecFloat.Binary.add T s m from rfl, this, hT0, zero_add]
  · exact Or.inr ⟨hT0, e⟩

/-- The sign `σ`. -/
def arcSg (neg : Bool) : ℝ := if neg then -1 else 1

theorem abs_arcSg (neg : Bool) : |arcSg neg| = 1 := by unfold arcSg; split_ifs <;> simp

/-- **The evaluation in any mode, with either sign.** -/
theorem arcEval_spec (m : Mode) {W : ACPWords} {c2 c4 c6 : ℚ}
    (hdec : (decodes W.wC2 c2 && decodes W.wC4 c4 && decodes W.wC6 c6) = true)
    (hb : |c2| ≤ 3 / 8 ∧ |c4| ≤ 1 / 4 ∧ |c6| ≤ 1 / 4)
    {h T : Binary64} (hf : Fin64 h) (hh : |val h| ≤ 1 / 63) (hh0 : val h = 0 ∨ 1 / 2 ^ 200 ≤ |val h|)
    (hTf : Fin64 T) (hT : |val T| ≤ 4) (neg : Bool) :
    Fin64 (add64M m T (if neg then -add64M m h (mul64M m h (acpPolyM m W h))
        else add64M m h (mul64M m h (acpPolyM m W h)))) ∧
      |val (add64M m T (if neg then -add64M m h (mul64M m h (acpPolyM m W h))
          else add64M m h (mul64M m h (acpPolyM m W h)))) -
          (val T + arcSg neg * (val h * (1 + acpPolyR c2 c4 c6 (val h))))| ≤
        (1 + 1 / 256) / 2 ^ 52 * |val T + arcSg neg * (val h * (1 + acpPolyR c2 c4 c6 (val h)))| +
          (if val T = 0 then 0 else 101 / 100 / 2 ^ 52 * |val h|) := by
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d2, d4⟩, d6⟩ := hdec
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f6, v6⟩ := of_decodes d6
  obtain ⟨hc2, hc4, hc6⟩ := hb
  have r2' : |val (f64w W.wC2)| ≤ 3 / 8 := by
    rw [v2]; have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r4' : |val (f64w W.wC4)| ≤ 1 / 4 := by
    rw [v4]; have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have r6' : |val (f64w W.wC6)| ≤ 1 / 4 := by
    rw [v6]; have := (Rat.cast_le (K := ℝ)).2 hc6; push_cast at this; exact this
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hh1 : |val h| ≤ 1 := hh.trans (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rm_mul m hf hf hh1 hh1 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rm_mul m g1 f6 a1 r6' (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rm_add m f4 g2 r4' a2 (by norm_num)
  obtain ⟨g4, e4, a4⟩ := rm_mul m g1 g3 a1 a3 (by norm_num)
  obtain ⟨g5, e5, a5⟩ := rm_add m f2 g4 r2' a4 (by norm_num)
  obtain ⟨g6, e6, a6⟩ := rm_mul m g1 g5 a1 a5 (by norm_num)
  have g6' : Fin64 (acpPolyM m W h) := g6
  set v := add64M m h (mul64M m h (acpPolyM m W h)) with hv
  rcases hh0 with h0 | hh0
  · -- `h = 0`: `v = 0` and the result is `T`
    obtain ⟨fv, vv⟩ := arcV_zero m hf g6' h0
    rw [← hv] at fv vv
    have fv' : Fin64 (if neg then -v else v) := by
      split_ifs
      · exact neg_fin fv
      · exact fv
    have vv' : val (if neg then -v else v) = 0 := by
      split_ifs
      · rw [val_neg fv, vv, neg_zero]
      · exact vv
    obtain ⟨fy, vy⟩ := addM_exact m hTf fv' (by rw [vv', add_zero]; exact hT.trans (by norm_num))
      (by rw [vv', add_zero]; exact onGrid_val hTf)
    refine ⟨fy, ?_⟩
    rw [show add64M m T _ = ExecFloat.Binary.add T _ m from rfl, vy, vv', h0]
    simp only [add_zero, zero_mul, mul_zero, sub_self, abs_zero]
    positivity
  -- `h ≠ 0`
  rw [hu] at e1 e2 e3 e4 e5 e6
  have hqP := acp_q_real r2' r4' r6' hh hh0 e1 e2 e3 e4 e5 e6
  have hqP' : |val (acpPolyM m W h) - acpPolyR (c2 : ℝ) c4 c6 (val h)| ≤
      12 / 10 / 2 ^ 52 * (val h * val h) ∧
      |acpPolyR (c2 : ℝ) c4 c6 (val h)| ≤ 376 / 1000 * (val h * val h) := by
    rw [← v2, ← v4, ← v6]; exact hqP
  have a6' : |val (acpPolyM m W h)| ≤ _ := a6
  obtain ⟨g7, e7, a7⟩ := rm_mul m hf g6' hh1 a6' (by norm_num)
  obtain ⟨g8, e8, a8⟩ := rm_add m hf g7 hh1 a7 (by norm_num)
  rw [hu] at e7 e8
  change Fin64 v at g8
  change |val v - _| ≤ _ at e8
  -- `|v| ≤ 1`
  have hv1 : |val v| ≤ 1 := by
    have hP := hqP'.2
    have hqa : |val (acpPolyM m W h)| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (val (acpPolyM m W h)) (acpPolyR (c2 : ℝ) c4 c6 (val h))
      have hhh : val h * val h ≤ 1 / 3969 := by
        rw [← abs_mul_abs_self]; nlinarith only [hh, abs_nonneg (val h)]
      linarith only [this, hqP'.1, hP, hhh]
    have hhq : |val h * val (acpPolyM m W h)| ≤ 1 / 63 := by
      rw [abs_mul]; nlinarith only [hh, hqa, abs_nonneg (val h), abs_nonneg (val (acpPolyM m W h))]
    have h7' : |val (mul64M m h (acpPolyM m W h))| ≤ 1 / 63 + 1 / 63 := by
      have := abs_sub_abs_le_abs_sub (val (mul64M m h (acpPolyM m W h)))
        (val h * val (acpPolyM m W h))
      have hη : 2 * η ≤ 1 / 1000 := by norm_num [η]
      have h2 : 1 / 2 ^ 52 * |val h * val (acpPolyM m W h)| ≤ 1 / 1000 := by
        have : 1 / 2 ^ 52 * |val h * val (acpPolyM m W h)| ≤ 1 / 2 ^ 52 * (1 / 63) :=
          mul_le_mul_of_nonneg_left hhq (by norm_num)
        linarith only [this]
      linarith only [this, e7, hhq, hη, h2]
    have := abs_sub_abs_le_abs_sub (val v) (val h + val (mul64M m h (acpPolyM m W h)))
    have h3 : |val h + val (mul64M m h (acpPolyM m W h))| ≤ 1 / 63 + (1 / 63 + 1 / 63) :=
      (abs_add_le _ _).trans (add_le_add hh h7')
    have hη : 2 * η ≤ 1 / 1000 := by norm_num [η]
    have h4 : 1 / 2 ^ 52 * |val h + val (mul64M m h (acpPolyM m W h))| ≤ 1 / 1000 := by
      have : 1 / 2 ^ 52 * |val h + val (mul64M m h (acpPolyM m W h))| ≤
          1 / 2 ^ 52 * (1 / 63 + (1 / 63 + 1 / 63)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      linarith only [this]
    linarith only [this, e8, h3, hη, h4]
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, arcSg, one_mul]
    obtain ⟨fy, ey⟩ := arc_last m hTf g8 hT hv1
    refine ⟨fy, acp_y_real hh hh0 hqP'.1 hqP'.2 e7 e8 ?_⟩
    rcases ey with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  | true =>
    simp only [↓reduceIte, arcSg]
    have fn := neg_fin g8
    have vn := val_neg g8
    obtain ⟨fy, ey⟩ := arc_last m hTf fn hT (by rw [vn, abs_neg]; exact hv1)
    refine ⟨fy, ?_⟩
    have hh' : |-val h| ≤ 1 / 63 := by rw [abs_neg]; exact hh
    have hh0' : 1 / 2 ^ 200 ≤ |-val h| := by rw [abs_neg]; exact hh0
    have hqP1 : |val (acpPolyM m W h) - acpPolyR (c2 : ℝ) c4 c6 (val h)| ≤
        12 / 10 / 2 ^ 52 * (-val h * -val h) := by rw [neg_mul_neg]; exact hqP'.1
    have hqP2 : |acpPolyR (c2 : ℝ) c4 c6 (val h)| ≤ 376 / 1000 * (-val h * -val h) := by
      rw [neg_mul_neg]; exact hqP'.2
    have e7' : |-val (mul64M m h (acpPolyM m W h)) - -val h * val (acpPolyM m W h)| ≤
        1 / 2 ^ 52 * |-val h * val (acpPolyM m W h)| + 2 * η := by
      rw [neg_mul, ← neg_sub', abs_neg, abs_neg]
      rw [show val h * val (acpPolyM m W h) = val (mul64M m h (acpPolyM m W h)) -
        (val (mul64M m h (acpPolyM m W h)) - val h * val (acpPolyM m W h)) by ring] at e7 ⊢
      simpa [neg_sub] using e7
    have e8' : |-val v - (-val h + -val (mul64M m h (acpPolyM m W h)))| ≤
        1 / 2 ^ 52 * |-val h + -val (mul64M m h (acpPolyM m W h))| + 2 * η := by
      rw [← neg_add, ← neg_add', abs_neg, abs_neg]; exact e8
    have e9 : val T = 0 ∧ val (add64M m T (-v)) = -val v ∨
        val T ≠ 0 ∧ |val (add64M m T (-v)) - (val T + -val v)| ≤
          1 / 2 ^ 52 * |val T + -val v| + 2 * η := by
      rw [← vn]; exact ey
    have key := acp_y_real (h := -val h) (q := val (acpPolyM m W h))
      (P := acpPolyR (c2 : ℝ) c4 c6 (val h)) (hq := -val (mul64M m h (acpPolyM m W h)))
      (s := -val v) (y := val (add64M m T (-v))) (T := val T) hh' hh0' hqP1 hqP2 e7' e8' e9
    rw [abs_neg] at key
    have e : val T + -val h * (1 + acpPolyR (c2 : ℝ) c4 c6 (val h)) =
        val T + -1 * (val h * (1 + acpPolyR (c2 : ℝ) c4 c6 (val h))) := by ring
    rw [e] at key
    exact key

/-! ## The table `Tn` -/

/-- The enclosure of `π - acpTarget i`: `π - arctan C[i]`, or `π/2` at `193` (`π` as `4·arctan 1`). -/
def arcTnE (d i : ℕ) : FloatLib.Numerics.RationalInterval :=
  let P := FloatLib.Numerics.Enclosure.atan 1 d
  if i = 193 then ⟨2 * P.lo, 2 * P.hi⟩
  else
    let E := FloatLib.Numerics.Enclosure.atan (acpCQ i) d
    ⟨4 * P.lo - E.hi, 4 * P.hi - E.lo⟩

/-- An entry `v` within `(1 + 1/64)·2^-53·lo` of both ends of the enclosure, `lo > 0`. -/
def arcTnEntryOK (d i : ℕ) (v : ℚ) : Bool :=
  let E := arcTnE d i
  decide (0 < E.lo) && decide (|v - E.lo| ≤ 65 / 64 / 2 ^ 53 * E.lo) &&
    decide (|v - E.hi| ≤ 65 / 64 / 2 ^ 53 * E.lo)

/-- The table `Tn` has 256 entries, and every entry `i ≤ 193` decodes and passes `arcTnEntryOK`. -/
def arcTnOK (d : ℕ) (Tn : List (BitVec 64)) : Bool :=
  Tn.length == 256 && (List.range 194).all fun i =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Tn.getD i 0).toNat : Binary64) with
    | some v => arcTnEntryOK d i v
    | none => false

/-- The angle a table entry approximates: `acpTarget i`, or `π - acpTarget i` with `neg`. -/
noncomputable def arcTT (neg : Bool) (i : ℕ) : ℝ := if neg then π - acpTarget i else acpTarget i

theorem acpTarget_le (i : ℕ) : acpTarget i ≤ π / 2 := by
  unfold acpTarget; split_ifs
  · exact le_rfl
  · exact (arctan_lt_pi_div_two _).le

theorem arcTT_nonneg (neg : Bool) (i : ℕ) : 0 ≤ arcTT neg i := by
  unfold arcTT; split_ifs
  · have := acpTarget_le i; have := pi_pos; linarith
  · exact acpTarget_nonneg i

theorem arcTT_le (neg : Bool) (i : ℕ) : arcTT neg i ≤ π := by
  unfold arcTT; split_ifs
  · have := acpTarget_nonneg i; linarith
  · have := acpTarget_le i; have := pi_pos; linarith

private theorem arcTnE_contains (d i : ℕ) : (arcTnE d i).Contains (π - acpTarget i) := by
  have hP := FloatLib.Numerics.Enclosure.contains_atan 1 d
  rw [Rat.cast_one, arctan_one] at hP
  obtain ⟨p1, p2⟩ := hP
  unfold arcTnE acpTarget
  split_ifs with h
  · constructor
    · change ((2 * (FloatLib.Numerics.Enclosure.atan 1 d).lo : ℚ) : ℝ) ≤ π - π / 2
      push_cast; linarith only [p1]
    · change π - π / 2 ≤ ((2 * (FloatLib.Numerics.Enclosure.atan 1 d).hi : ℚ) : ℝ)
      push_cast; linarith only [p2]
  · obtain ⟨c1, c2⟩ := FloatLib.Numerics.Enclosure.contains_atan (acpCQ i) d
    constructor
    · change ((4 * (FloatLib.Numerics.Enclosure.atan 1 d).lo -
        (FloatLib.Numerics.Enclosure.atan (acpCQ i) d).hi : ℚ) : ℝ) ≤ π - arctan (acpCQ i)
      push_cast; linarith only [p1, c2]
    · change π - arctan (acpCQ i) ≤ ((4 * (FloatLib.Numerics.Enclosure.atan 1 d).hi -
        (FloatLib.Numerics.Enclosure.atan (acpCQ i) d).lo : ℚ) : ℝ)
      push_cast; linarith only [p2, c1]

/-- A table whose entries `i ≤ 193` are within `(1 + 1/64)·2^-53` of their angles. -/
def ArcTabOK (neg : Bool) (L : List (BitVec 64)) : Prop :=
  L.length = 256 ∧ ∀ i ≤ 193, Fin64 (ExecFloat.Binary.ofNatBits (L.getD i 0).toNat : Binary64) ∧
    |val (ExecFloat.Binary.ofNatBits (L.getD i 0).toNat : Binary64) - arcTT neg i| ≤
      65 / 64 / 2 ^ 53 * arcTT neg i

/-- `T` of an instance. -/
theorem arcTabOK_T {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d) :
    ArcTabOK false W.T := by
  have hT := hI.T
  have hlen : W.T.length = 256 := by
    simp only [acpTOK, Bool.and_eq_true, beq_iff_eq] at hT; exact hT.1
  exact ⟨hlen, fun i hi => acpT_spec hT hi⟩

/-- **The table `Tn`.** -/
theorem arcTabOK_Tn {d : ℕ} {Tn : List (BitVec 64)} (hT : arcTnOK d Tn = true) :
    ArcTabOK true Tn := by
  simp only [arcTnOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hT
  refine ⟨hT.1, fun i hi => ?_⟩
  have h := hT.2 i (by omega)
  cases hv : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Tn.getD i 0).toNat : Binary64) with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some v =>
    rw [hv] at h
    have hf : Fin64 (ExecFloat.Binary.ofNatBits (Tn.getD i 0).toNat : Binary64) :=
      Formats.BinaryInterchange.Model.Algebraic.isFinite_of_toRat?_eq_some
        (value := ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits (Tn.getD i 0).toNat)) hv
    have hval : val (ExecFloat.Binary.ofNatBits (Tn.getD i 0).toNat : Binary64) = v :=
      ExecFloat.Binary.toReal_of_toRat?_eq_some hv
    refine ⟨hf, ?_⟩
    rw [hval]
    unfold arcTnEntryOK at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlo, h1⟩, h2⟩ := h
    obtain ⟨c1, c2⟩ := arcTnE_contains d i
    have hlo' : (0 : ℝ) < (arcTnE d i).lo := by exact_mod_cast hlo
    have h1' : |(v : ℝ) - (arcTnE d i).lo| ≤ 65 / 64 / 2 ^ 53 * (arcTnE d i).lo := by
      have := h1
      rw [← Rat.cast_le (K := ℝ)] at this; push_cast at this; exact this
    have h2' : |(v : ℝ) - (arcTnE d i).hi| ≤ 65 / 64 / 2 ^ 53 * (arcTnE d i).lo := by
      have := h2
      rw [← Rat.cast_le (K := ℝ)] at this; push_cast at this; exact this
    have hl : ((arcTnE d i).lo : ℝ) ≤ π - acpTarget i := c1
    have hh : π - acpTarget i ≤ (arcTnE d i).hi := c2
    rw [arcTT, ite_eq_left rfl]
    rw [abs_le] at h1' h2' ⊢
    constructor <;> nlinarith only [h1'.1, h1'.2, h2'.1, h2'.2, hl, hh, hlo']

/-! ## The kernel against `arctan t` -/

/-- What the kernel approximates: `arctan t`, or `π - arctan t` with `neg`. -/
noncomputable def arcFT (neg : Bool) (t : ℝ) : ℝ := if neg then π - arctan t else arctan t

/-- **The kernel against `arctan t`**, or `π - arctan t`. -/
theorem arcKer_acc (m : Mode) {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d)
    (hP : ACPPolyOK c2 c4 c6) {neg : Bool} {L : List (BitVec 64)} (hL : ArcTabOK neg L)
    {t : Binary64} (hf : Fin64 t) (hlo : 1 / 2 ^ 13 ≤ val t) (hhi : val t ≤ 2 ^ 199) :
    Fin64 (arcKerM m W L neg t) ∧
      |val (arcKerM m W L neg t) - arcFT neg (val t)| ≤ 1 / 2 ^ 51 * arcFT neg (val t) := by
  obtain ⟨hb, fh, eh, hz, hnz, hhi', hρ, hsm, hang⟩ := arcRed_spec m W hI.C hf hlo hhi
  set k := ExecFloat.Binary.toNatBits t / 2 ^ 48 with hk
  set x := arcHX k (val t) with hx
  set h := arcRedM m W t with hhd
  set i := arcIx k with hi
  have hi193 : i ≤ 193 := arcIx_le k
  obtain ⟨hlen, hent⟩ := hL
  obtain ⟨-, htab⟩ := arcTab_eq hb L hlen
  rw [← hk, ← hi] at htab
  obtain ⟨fT, eT⟩ := hent i hi193
  set T := (ExecFloat.Binary.ofNatBits (L.getD i 0).toNat : Binary64) with hTd
  set TT := arcTT neg i with hTT
  have hTT0 : 0 ≤ TT := arcTT_nonneg neg i
  have hTTπ : TT ≤ π := arcTT_le neg i
  have htp : 0 < val t := lt_of_lt_of_le (by norm_num) hlo
  have hδ : (if k < 16272 then (0 : ℝ) else arcδ) ≤ 3 / 2 ^ 52 + 1 / 2 ^ 100 := by
    split_ifs <;> norm_num [arcδ]
  have eh' : |val h - x| ≤ (3 / 2 ^ 52 + 1 / 2 ^ 100) * |x| :=
    eh.trans (mul_le_mul_of_nonneg_right hδ (abs_nonneg _))
  -- `|h|`
  have hh1 : |val h| ≤ 1 / 63 := by
    have := abs_sub_abs_le_abs_sub (val h) x
    have h2 : (3 / 2 ^ 52 + 1 / 2 ^ 100) * |x| ≤ (3 / 2 ^ 52 + 1 / 2 ^ 100) * (1 / 64 + 1 / 2 ^ 29) :=
      mul_le_mul_of_nonneg_left hhi' (by norm_num)
    have h3 : (1 / 64 + 1 / 2 ^ 29) + (3 / 2 ^ 52 + 1 / 2 ^ 100) * (1 / 64 + 1 / 2 ^ 29) ≤
        (1 / 63 : ℝ) := by norm_num
    linarith only [this, eh', h2, hhi', h3]
  have hA : |val h| ≤ (1 + (3 / 2 ^ 52 + 1 / 2 ^ 100)) * |x| := by
    have := abs_sub_abs_le_abs_sub (val h) x
    linarith only [this, eh']
  have hh0 : val h = 0 ∨ 1 / 2 ^ 200 ≤ |val h| := by
    by_cases hx0 : x = 0
    · exact Or.inl (hz hx0)
    · right
      have h1 := hnz hx0
      have := abs_sub_abs_le_abs_sub x (val h)
      rw [abs_sub_comm] at this
      have h2 : (3 / 2 ^ 52 + 1 / 2 ^ 100) * |x| ≤ 1 / 2 * |x| :=
        mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      linarith only [this, eh', h2, h1]
  -- `|T| ≤ 4`
  have hT4 : |val T| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val T) TT
    have h2 := pi_lt_four
    rw [abs_of_nonneg hTT0] at this
    have h3 : 65 / 64 / 2 ^ 53 * TT ≤ 65 / 64 / 2 ^ 53 * 4 :=
      mul_le_mul_of_nonneg_left (by linarith only [hTTπ, h2]) (by norm_num)
    have h5 := pi_lt_d2
    linarith only [this, eT, h3, hTTπ, h5]
  -- the evaluation
  have hker : arcKerM m W L neg t =
      add64M m T (if neg then -add64M m h (mul64M m h (acpPolyM m W h))
        else add64M m h (mul64M m h (acpPolyM m W h))) := by
    unfold arcKerM arcVM; rw [htab]
  rw [hker]
  obtain ⟨hc2, hc4, hc6⟩ := hI.bnd
  have rc2 : |(c2 : ℝ)| ≤ 3 / 8 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have rc4 : |(c4 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have rc6 : |(c6 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc6; push_cast at this; exact this
  obtain ⟨fy, ey⟩ := arcEval_spec m hI.dec ⟨hc2, hc4, hc6⟩ fh hh1 hh0 fT hT4 neg
  refine ⟨fy, ?_⟩
  set y := val (add64M m T (if neg then -add64M m h (mul64M m h (acpPolyM m W h))
    else add64M m h (mul64M m h (acpPolyM m W h))))
  set σ := arcSg neg with hσ
  have hσ1 : |σ| = 1 := abs_arcSg neg
  set g : ℝ → ℝ := fun z => z * (1 + acpPolyR c2 c4 c6 z) with hg
  -- the target as `TT + σ·arctan x`
  have hF : arcFT neg (val t) = TT + σ * arctan x := by
    rw [hTT, hσ, arcFT, arcTT, arcSg]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact hang
    · simp only [↓reduceIte]; rw [hang]; ring
  set F := arcFT neg (val t) with hFd
  -- `|Qx - F|`
  have hx63 : |x| ≤ 1 / 63 := le_trans hhi' (by norm_num)
  have hpoly := acpPoly_acc hP hx63
  have hQF : |val T + σ * g x - F| ≤ 65 / 64 / 2 ^ 53 * TT + 1 / 2 ^ 55 * |x| := by
    have e : val T + σ * g x - F = (val T - TT) + σ * (g x - arctan x) := by rw [hF]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add eT ?_)
    rw [abs_mul, hσ1, one_mul]; exact hpoly
  -- `|Qh - Qx|`
  have hlip := acp_lip rc2 rc4 rc6 hh1 hx63
  have hQQ : |val T + σ * g (val h) - (val T + σ * g x)| ≤ 1001 / 1000 * |val h - x| := by
    have e : val T + σ * g (val h) - (val T + σ * g x) = σ * (g (val h) - g x) := by ring
    rw [e, abs_mul, hσ1, one_mul]; exact hlip
  have hQh : |val T + σ * g (val h)| ≤ F + 65 / 64 / 2 ^ 53 * TT + 1 / 2 ^ 55 * |x| +
      1001 / 1000 * |val h - x| := by
    have := abs_sub_abs_le_abs_sub (val T + σ * g (val h)) F
    have hF0 : 0 ≤ F := by
      rw [hFd, arcFT]; split_ifs
      · have := arctan_lt_pi_div_two (val t); have := pi_pos; linarith
      · exact (arctan_pos.2 htp).le
    rw [abs_of_nonneg hF0] at this
    have e : val T + σ * g (val h) - F =
        (val T + σ * g (val h) - (val T + σ * g x)) + (val T + σ * g x - F) := by ring
    have := abs_add_le (val T + σ * g (val h) - (val T + σ * g x)) (val T + σ * g x - F)
    rw [← e] at this
    linarith only [‹|val T + σ * g (val h)| - F ≤ _›, this, hQQ, hQF]
  have h1 : (1 + 1 / 256) / 2 ^ 52 * |val T + σ * g (val h)| ≤ (1 + 1 / 256) / 2 ^ 52 *
      (F + 65 / 64 / 2 ^ 53 * TT + 1 / 2 ^ 55 * |x| + 1001 / 1000 * |val h - x|) :=
    mul_le_mul_of_nonneg_left hQh (by norm_num)
  have htri : |y - F| ≤ |y - (val T + σ * g (val h))| +
      |val T + σ * g (val h) - (val T + σ * g x)| + |val T + σ * g x - F| := by
    have e : y - F = (y - (val T + σ * g (val h))) +
        (val T + σ * g (val h) - (val T + σ * g x)) + (val T + σ * g x - F) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have ey' : |y - (val T + σ * g (val h))| ≤ (1 + 1 / 256) / 2 ^ 52 * |val T + σ * g (val h)| +
      (if val T = 0 then 0 else 101 / 100 / 2 ^ 52 * |val h|) := ey
  have hite : (if val T = 0 then (0 : ℝ) else 101 / 100 / 2 ^ 52 * |val h|) ≤
      101 / 100 / 2 ^ 52 * |val h| := by
    split_ifs
    · positivity
    · exact le_rfl
  have hx0 := abs_nonneg x
  by_cases hB : neg = false ∧ k < 16272
  · -- below `2^-6`, no table entry: `T = 0`, `h = x = t`, `F = arctan t ≥ t/2`
    obtain ⟨hn, hs⟩ := hB
    have hi0 : i = 0 := by rw [hi]; unfold arcIx; rw [ite_eq_left hs]
    have hTT0' : TT = 0 := by rw [hTT, hn, hi0]; simp [arcTT, acpTarget, acpCQ]
    have hT0 : val T = 0 := by
      rw [hTT0', mul_zero, abs_nonpos_iff, sub_zero] at eT; exact eT
    rw [ite_eq_left hs, zero_mul] at eh
    have hhx : val h - x = 0 := abs_nonpos_iff.1 eh
    have hxt : x = val t := by rw [hx, arcHX, ite_eq_left hs]
    have hFt : F = arctan (val t) := by rw [hFd, arcFT, hn]; simp
    have hx2 : |x| ≤ 2 * F := by
      rw [hxt, abs_of_pos htp, hFt]
      have h0 := Mathri.Real.div_one_add_sq_le_arctan htp.le
      have ht1 : val t ≤ 1 / 63 := by have := hx63; rwa [hxt, abs_of_pos htp] at this
      have hd : 0 < 1 + val t ^ 2 := by positivity
      rw [div_le_iff₀ hd] at h0
      nlinarith only [h0, ht1, htp, arctan_pos.2 htp]
    rw [ite_eq_left hT0] at ey'
    rw [hhx, abs_zero] at hQQ h1
    rw [hTT0'] at h1 hQF
    have h2 : 1 / 2 ^ 55 * |x| ≤ 1 / 2 ^ 55 * (2 * F) := mul_le_mul_of_nonneg_left hx2 (by norm_num)
    have h3 : (1 + 1 / 256) / 2 ^ 52 * (1 / 2 ^ 55 * |x|) ≤ 1 / 2 ^ 60 * F := by
      have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ (1 + 1 / 256) / 2 ^ 52)
      nlinarith only [this, hx2, hx0]
    have hF0 : 0 ≤ F := by rw [hFt]; exact (arctan_pos.2 htp).le
    linarith only [htri, ey', h1, hQQ, hQF, h2, h3, hF0]
  · -- `|x| ≤ F/15` and `TT ≤ F + |x|`
    have hx15 : |x| ≤ F / 15 := by
      cases hn : neg
      · have hs : 16272 ≤ k := by
          by_contra hc; exact hB ⟨hn, by omega⟩
        have := hρ hs
        rw [hFd, arcFT, hn]; simpa using this
      · rw [hFd, arcFT, hn]
        simp only [↓reduceIte]
        have := arctan_lt_pi_div_two (val t)
        have := pi_gt_three
        linarith only [hhi', ‹arctan (val t) < π / 2›, this]
    have hTTF : TT ≤ F + |x| := by
      have hax := Mathri.Real.abs_arctan_le x
      have e : TT = F - σ * arctan x := by rw [hF]; ring
      rw [e]
      have : -(σ * arctan x) ≤ |x| := by
        have := neg_abs_le (σ * arctan x)
        rw [abs_mul, hσ1, one_mul] at this
        linarith only [this, hax]
      linarith only [this]
    have hF0 : 0 ≤ F := by linarith only [hx15, hx0]
    have h2 : 65 / 64 / 2 ^ 53 * TT ≤ 65 / 64 / 2 ^ 53 * (F + |x|) :=
      mul_le_mul_of_nonneg_left hTTF (by norm_num)
    have h3 : 101 / 100 / 2 ^ 52 * |val h| ≤ 101 / 100 / 2 ^ 52 * ((1 + (3 / 2 ^ 52 + 1 / 2 ^ 100)) * |x|) :=
      mul_le_mul_of_nonneg_left hA (by norm_num)
    have h4 : 1001 / 1000 * |val h - x| ≤ 1001 / 1000 * ((3 / 2 ^ 52 + 1 / 2 ^ 100) * |x|) :=
      mul_le_mul_of_nonneg_left eh' (by norm_num)
    have h5 : (1 + 1 / 256) / 2 ^ 52 * (1001 / 1000 * |val h - x|) ≤
        (1 + 1 / 256) / 2 ^ 52 * (1001 / 1000 * ((3 / 2 ^ 52 + 1 / 2 ^ 100) * |x|)) :=
      mul_le_mul_of_nonneg_left h4 (by norm_num)
    have h6 : (1 + 1 / 256) / 2 ^ 52 * (65 / 64 / 2 ^ 53 * TT) ≤
        (1 + 1 / 256) / 2 ^ 52 * (65 / 64 / 2 ^ 53 * (F + |x|)) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    nlinarith only [htri, ey', hite, h1, hQQ, hQF, h2, h3, h4, h5, h6, hx15, hx0, hF0]

end Mathri.Atan
