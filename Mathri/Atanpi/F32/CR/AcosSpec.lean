/-
`mathri_acospif_cr` (`Mathri.Atanpi.F32.CR.AcosFn`) rounds `acospi x = arccos(x)/π` correctly in
every rounding mode (`aqpFn_spec`), under the axiom `Mathri.TMD.acospif_cell` and the checks of
`AQPOK`:

* `2^-25 ≤ |x| < 1`: the kernel is within `10·2^-52·acospi x` of `acospi x` (`aqpKer_acc`), so the
  axiom's cell of `acospi x` holds it, unless `x` is listed. A listed `x` is a hard input whose
  kernel results, evaluated in each mode, round as its cell (`posHardOK`, `oddHardEval`), or an
  exception, whose binary64 does (`posExcOK`, `Mathri.Atanpi.F32.CR.Pos`);
* `0 < |x| < 2^-25`: `acospi x` lies within `2^-26` of `1/2`, below it for `x > 0`, above for
  `x < 0`, in the cell of the 25-bit grid next to `1/2` on that side, and so do `1/2 - 2^-28` and
  `1/2 + 2^-27` (`aqp_tiny`);
* `±0` give `1/2`, `1` gives `+0`, `-1` gives `1`, exact in every mode; `|x| > 1`, `±∞` and NaN
  give NaN.

In round-to-nearest that is the family's promise `.cr` (`aqpFn_cr`).
-/
module

public import Mathri.Atanpi.F32.CR.AcosKer
public import Mathri.Atanpi.F32.CR.AcosTMD
public import Mathri.Atanpi.F32.CR.Pos
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.Real.ArcsinTaylor
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F64.ModeRound
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.CellPoly Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- The checks of an instance: those of `mathri_acosf_cr` without FMA (its kernel's words and
tables), and the listed inputs (`Mathri.Atanpi.F32.CR.Pos`). -/
structure AQPOK (W : ACPWords) (c2 c4 c6 : ℚ) (d : ℕ) (Tn : List (BitVec 64))
    (E' near' : List (ℕ × ℕ)) (X near : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Prop where
  acos : ACOK W c2 c4 c6 d Tn E' near'
  excOK : posExcOK X near = true
  cover : oddCover near hard = true
  hardOK : posHardOK near X hard = true
  hardEval : ∀ m : Mode, oddHardEval m (aqpKerM m W Tn) hard = true

/-- What `mathri_acospif_cr` promises in the mode `m`: the rounding of `acospi x` in `m` on every
finite input of `[-1, 1]`, NaN elsewhere. -/
def AcospiSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ 1 → F32.IsRound m (acospiR (F32.val x)) (f x)) ∧
    ArcNaN32 f

/-! ## The kernel path -/

/-- The axiom on the word of `x`, `2^-25 ≤ |x| < 1`. -/
theorem aqp_ax {near : List (ℕ × ℕ)} (hax : Mathri.TMD.AcospifCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hw0 : 0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => F32.g25 n < acospiR (F32.val x) ∧ acospiR (F32.val x) < F32.g25 (n + 1)
    | none => ∃ n : ℕ, F32.g25 n < acospiR (F32.val x) - 1 / 2 ^ 48 * acospiR (F32.val x) ∧
        acospiR (F32.val x) + 1 / 2 ^ 48 * acospiR (F32.val x) < F32.g25 (n + 1) := by
  have c := F32.word_cmp32 hx (c := 0x33000000) (by norm_num)
  have cv : F32.wordAbs32 0x33000000 = 1 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
  rw [cv] at c
  have h25 : 1 / 2 ^ 25 ≤ |F32.val x| := by
    rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x33000000 ∨
      0x33000000 < ExecFloat.Binary.toNatBits x % 2 ^ 31) with e | e
    · exact (c.2.1 e).ge
    · exact (c.2.2 e).le
  have h := hax x hx h25 ((arc_abs_bounds hx).2.1 hw1)
  unfold Mathri.TMD.acospifCellB at h
  exact h

/-- **`2^-25 ≤ |x| < 1`**: the exceptions around the rounded kernel give the rounding of
`acospi x` in `m`. -/
theorem aqp_main {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {Tn : List (BitVec 64)}
    {E' near' X near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : AQPOK W c2 c4 c6 d Tn E' near' X near hard)
    (hax : Mathri.TMD.AcospifCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound m (acospiR (F32.val x))
      (cpExc m X (F32.wordOf x) (rndM m (aqpKerM m W Tn (F32.wordOf x)))) := by
  have hx0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
  have hu32 := F32.bits32_lt x
  obtain ⟨fr, hV0, er⟩ := aqpKer_acc m h.acos hx hx0 hw1
  have hV1 : acospiR (F32.val x) ≤ 1 := by
    unfold acospiR; rw [div_le_one pi_pos]; exact arccos_le_pi _
  exact pos_main m hu32 hV0 hV1 (by norm_num : (10 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 48) (by norm_num) fr er
    (aqp_ax hax hx hw0 hw1) h.excOK h.cover h.hardOK
    (fun ys hp => by
      have hev := List.all_eq_true.1 (h.hardEval m) _ hp
      simpa only [decide_eq_true_eq] using hev)

/-! ## The shell -/

/-- A binary64 of the value `q > 0` in the cell `n` of `v`: its rounding rounds as `v`. -/
private theorem aqp_cell (m : Mode) {w : ℕ} {q : ℚ} (hd : decodes w q = true)
    {v : ℝ} (n : ℕ) (hq1 : F32.g25 n < q) (hq2 : (q : ℝ) < F32.g25 (n + 1)) (hq : (q : ℝ) ≤ 1)
    (hv1 : F32.g25 n < v) (hv2 : v < F32.g25 (n + 1)) : F32.IsRound m v (rndM m (f64w w)) := by
  obtain ⟨fz, vz⟩ := of_decodes hd
  have hv : val (f64w w) = q := by
    rw [show f64w w = ExecFloat.Binary.ofNatBits w from rfl, vz]
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  exact isRound_of_cell m fz (by rw [hv]; linarith only [hq, hM]) (by rw [hv]; exact hq1)
    (by rw [hv]; exact hq2) hv1 hv2

/-- A binary64 of the binary32 value `q > 0`, `q = v`: its rounding rounds as `v`. -/
private theorem aqp_exact (m : Mode) {w : ℕ} {q : ℚ} (hd : decodes w q = true)
    (hq0 : (0 : ℝ) < q) (hq : (q : ℝ) ≤ 1) {v : ℝ} (hv : v = q) : F32.IsRound m v (rndM m (f64w w)) := by
  obtain ⟨fz, vz⟩ := of_decodes hd
  have hv' : val (f64w w) = q := by
    rw [show f64w w = ExecFloat.Binary.ofNatBits w from rfl, vz]
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  exact rndM_isRound m fz (by rw [hv']; exact hq0) (by rw [hv']; linarith only [hq, hM])
    (by rw [hv]; exact hq0) (by rw [hv', hv])

/-- `arcsin a` below `3/2^26` for `0 < a < 2^-25`. -/
private theorem arcsin_tiny {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 2 ^ 25) :
    0 < arcsin a ∧ arcsin a / π < 1 / 2 ^ 26 := by
  obtain ⟨-, v1⟩ := Mathri.Real.arcsin_taylor3 h0 (by linarith only [h1])
  refine ⟨arcsin_pos.2 h0, ?_⟩
  have hpi := pi_gt_three
  rw [div_lt_iff₀ pi_pos]
  have a3 : a ^ 3 / 6 ≤ a / 2 ^ 50 := by
    have : a ^ 2 ≤ 1 / 2 ^ 50 := by nlinarith only [h0, h1]
    have e : a ^ 3 = a * a ^ 2 := by ring
    rw [e]; nlinarith only [this, h0]
  have a5 : a ^ 5 / 10 ≤ a / 2 ^ 50 := by
    have : a ^ 4 ≤ 1 / 2 ^ 50 := by
      have : a ^ 2 ≤ 1 / 2 ^ 50 := by nlinarith only [h0, h1]
      have e : a ^ 4 = a ^ 2 * a ^ 2 := by ring
      rw [e]; nlinarith only [this, sq_nonneg a]
    have e : a ^ 5 = a * a ^ 4 := by ring
    rw [e]; nlinarith only [this, h0]
  have : 1 / 2 ^ 26 * 3 ≤ 1 / 2 ^ 26 * π := by nlinarith only [hpi]
  linarith only [v1, a3, a5, h1, this]

/-- **`0 < |x| < 2^-25`**: `acospi x` lies in the cell of the 25-bit grid just below `1/2` for
`x > 0`, just above it for `x < 0`. -/
theorem aqp_tiny_cell {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 31 →
      F32.g25 (126 * 2 ^ 24 - 1) < acospiR (F32.val x) ∧
        acospiR (F32.val x) < F32.g25 (126 * 2 ^ 24 - 1 + 1)) ∧
    (¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 →
      F32.g25 (126 * 2 ^ 24) < acospiR (F32.val x) ∧
        acospiR (F32.val x) < F32.g25 (126 * 2 ^ 24 + 1)) := by
  have hsg := F32.val_word_sign x hx
  have hx0 := hsg.2.2.1 hw0
  have c := F32.word_cmp32 hx (c := 0x33000000) (by norm_num)
  have cv : F32.wordAbs32 0x33000000 = 1 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
  rw [cv] at c
  have ha1 := c.1 hw1
  have ha0 : 0 < |F32.val x| := abs_pos.2 hx0
  obtain ⟨s0, s1⟩ := arcsin_tiny ha0 ha1
  have hpi := pi_pos
  have g1 : F32.g25 (126 * 2 ^ 24 - 1) = 1 / 2 - 1 / 2 ^ 26 ∧
      F32.g25 (126 * 2 ^ 24 - 1 + 1) = 1 / 2 := by unfold F32.g25; norm_num
  have g2 : F32.g25 (126 * 2 ^ 24) = 1 / 2 ∧
      F32.g25 (126 * 2 ^ 24 + 1) = 1 / 2 + 1 / 2 ^ 25 := by unfold F32.g25; norm_num
  constructor
  · intro hp
    have hv : 0 ≤ F32.val x := hsg.1 hp
    rw [abs_of_nonneg hv] at s0 s1
    have e : acospiR (F32.val x) = 1 / 2 - arcsin (F32.val x) / π := by
      unfold acospiR; rw [arccos_eq_pi_div_two_sub_arcsin]; field_simp
    have hs : 0 < arcsin (F32.val x) / π := div_pos s0 hpi
    rw [e, g1.1, g1.2]
    constructor <;> linarith only [s1, hs]
  · intro hp
    have hv : F32.val x ≤ 0 := hsg.2.1 (by omega)
    rw [abs_of_nonpos hv] at s0 s1
    have e : acospiR (F32.val x) = 1 / 2 + arcsin (-F32.val x) / π := by
      unfold acospiR; rw [arccos_eq_pi_div_two_sub_arcsin, arcsin_neg]; field_simp; ring
    have hs : 0 < arcsin (-F32.val x) / π := div_pos s0 hpi
    rw [e, g2.1, g2.2]
    constructor
    · linarith only [hs]
    · have : (1 : ℝ) / 2 ^ 26 < 1 / 2 ^ 25 := by norm_num
      linarith only [s1, this]

/-- **`0 < |x| < 2^-25`**: `1/2 - 2^-28` (`x > 0`) or `1/2 + 2^-27` (`x < 0`) rounds as
`acospi x`. -/
theorem aqp_tiny (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000) :
    F32.IsRound m (acospiR (F32.val x)) (rndM m (f64w (if ExecFloat.Binary.toNatBits x < 2 ^ 31
      then wAtpHalfLo else wAqpHalfHi))) := by
  obtain ⟨t1, t2⟩ := aqp_tiny_cell hx hw0 hw1
  have g1 : F32.g25 (126 * 2 ^ 24 - 1) = 1 / 2 - 1 / 2 ^ 26 ∧
      F32.g25 (126 * 2 ^ 24 - 1 + 1) = 1 / 2 := by unfold F32.g25; norm_num
  have g2 : F32.g25 (126 * 2 ^ 24) = 1 / 2 ∧
      F32.g25 (126 * 2 ^ 24 + 1) = 1 / 2 + 1 / 2 ^ 25 := by unfold F32.g25; norm_num
  by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · rw [ite_eq_left hp]
    exact aqp_cell m (q := 1 / 2 - 1 / 2 ^ 28) (by decide +kernel) _ (by rw [g1.1]; norm_num)
      (by rw [g1.2]; norm_num) (by norm_num) (t1 hp).1 (t1 hp).2
  · rw [ite_eq_right hp]
    exact aqp_cell m (q := 1 / 2 + 1 / 2 ^ 27) (by decide +kernel) _ (by rw [g2.1]; norm_num)
      (by rw [g2.2]; norm_num) (by norm_num) (t2 hp).1 (t2 hp).2

/-- The rounding of `0` is `+0` in every mode. -/
private theorem isRound_zero' (m : Mode) : F32.IsRound m 0 (rndM m (f64w 0)) := by
  have hr : rndM m (f64w 0) = ExecFloat.Binary.ofNatBits 0 := by
    cases m <;> float_decide [rndM, f64w]
  rw [hr]
  obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  have h0 : Model.roundAt F32.fmt (0 : ℝ) m = 0 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _
  unfold F32.IsRound
  rw [h0, abs_zero, ite_eq_left (by rw [F32.maxR, F32.posMax_eq]; positivity)]
  refine ⟨hzf, by rw [hzv]; simp, fun _ => ?_⟩
  simp only [lt_irrefl, iff_false]
  decide

/-- The conditions of `aqpF` on the word of `|x|`. -/
theorem aqp_conds (x : Binary32) :
    ((((F32.wordOf x &&& 0x7fffffff#32) - 0x33000000#32).toNat < (0x0c800000#32).toNat) ↔
      0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) ∧
    ((F32.wordOf x &&& 0x7fffffff#32).toNat < (0x33000000#32).toNat ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000) ∧
    ((F32.wordOf x &&& 0x7fffffff#32) = 0#32 ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0) ∧
    ((F32.wordOf x &&& 0x7fffffff#32) = 0x3f800000#32 ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) ∧
    ((F32.wordOf x).toNat < (0x80000000#32).toNat ↔ ExecFloat.Binary.toNatBits x < 2 ^ 31) := by
  have h := F32.ax_toNat x
  have hu32 := F32.bits32_lt x
  have hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have eq : ∀ c : BitVec 32, (F32.wordOf x &&& 0x7fffffff#32) = c ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = c.toNat := by
    intro c; rw [← h]; exact ⟨fun e => by rw [e], fun e => BitVec.eq_of_toNat_eq e⟩
  have hu' : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
    show (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]
  refine ⟨?_, by rw [h]; rfl, by rw [eq]; rfl, by rw [eq]; rfl, by rw [hu']; rfl⟩
  rw [BitVec.toNat_sub, h, show (0x33000000#32).toNat = 0x33000000 from rfl,
    show (0x0c800000#32).toNat = 0x0c800000 from rfl]
  omega

/-- **Every finite input of `[-1, 1]`**: the rounding of `acospi x` in `m`. -/
theorem aqpF_isRound {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {Tn : List (BitVec 64)}
    {E' near' X near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : AQPOK W c2 c4 c6 d Tn E' near' X near hard)
    (hax : Mathri.TMD.AcospifCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : |F32.val x| ≤ 1) :
    F32.IsRound m (acospiR (F32.val x)) (aqpF m W Tn X x) := by
  have hsg := F32.val_word_sign x hx
  have hle : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f800000 := by
    by_contra hc
    have := (arc_abs_bounds hx).2.2.2 (by omega)
    linarith only [this, h1]
  obtain ⟨c1, c2, c3, c4, c5⟩ := aqp_conds x
  unfold aqpF aqpTinyW aqpOneW
  dsimp only
  by_cases hm : 0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
  · rw [ite_eq_left (c1.2 hm)]
    exact aqp_main h hax m hx hm.1 hm.2
  rw [ite_eq_right (fun e => hm (c1.1 e))]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000
  · rw [ite_eq_left (c2.2 ht)]
    by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
    · rw [ite_eq_left (c3.2 hz), hsg.2.2.2 hz]
      exact aqp_exact m (q := 1 / 2) (by decide +kernel) (by norm_num) (by norm_num)
        (by unfold acospiR; rw [arccos_zero]; field_simp; norm_num)
    · rw [ite_eq_right (fun e => hz (c3.1 e))]
      have key := aqp_tiny m hx hz ht
      by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · rw [ite_eq_left (c5.2 hp)]; rw [ite_eq_left hp] at key; exact key
      · rw [ite_eq_right (fun e => hp (c5.1 e))]; rw [ite_eq_right hp] at key; exact key
  have he : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := by omega
  rw [ite_eq_right (fun e => ht (c2.1 e)), ite_eq_left (c4.2 he)]
  have habs := (arc_abs_bounds hx).2.2.1 he
  by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hv : F32.val x = 1 := by
      have := hsg.1 hp; rw [abs_of_nonneg this] at habs; exact habs
    rw [ite_eq_left (c5.2 hp), hv, show acospiR 1 = 0 by simp [acospiR]]
    exact isRound_zero' m
  · have hv : F32.val x = -1 := by
      have := hsg.2.1 (by omega); rw [abs_of_nonpos this] at habs; linarith only [habs]
    rw [ite_eq_right (fun e => hp (c5.1 e)), hv]
    exact aqp_exact m (q := 1) (by decide +kernel) (by norm_num) (by norm_num)
      (by unfold acospiR; rw [arccos_neg_one]; field_simp; norm_num)

/-- NaN off `[-1, 1]`. -/
theorem aqpF_nan (m : Mode) (W : ACPWords) (Tn : List (BitVec 64)) (X : List (ℕ × ℕ)) :
    ArcNaN32 (aqpF m W Tn X) := by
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
  obtain ⟨c1, c2, -, c4, -⟩ := aqp_conds x
  unfold aqpF
  dsimp only
  rw [ite_eq_right (fun e => by have := (c1.1 e).2; omega), ite_eq_right (fun e => by
      have := c2.1 e; omega), ite_eq_right (fun e => by have := c4.1 e; omega)]
  decide

/-- **`mathri_acospif_cr` in every mode**, from the checks and the axiom's statement. -/
theorem aqpFn_spec {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {Tn : List (BitVec 64)}
    {E' near' X near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : AQPOK W c2 c4 c6 d Tn E' near' X near hard)
    (hax : Mathri.TMD.AcospifCell near) {H : Mathri.IR.ExHash} (hH : cpHashOK H X = true)
    (name : String) (m : Mode) : AcospiSpec32RM m ((aqpFn W Tn X H name).runM m) := by
  rw [show (aqpFn W Tn X H name).runM m = aqpF m W Tn X from funext (aqpFn_runM m W Tn hH name)]
  exact ⟨fun x hx h1 => aqpF_isRound h hax m hx h1, aqpF_nan m W Tn X⟩

/-- **Round-to-nearest**: the family's promise `.cr`. -/
theorem acospiSpec32CR_of_RM {f : Binary32 → Binary32} (h : AcospiSpec32RM .nearest f) :
    AcospiSpec32CR f := by
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have h1 : Model.roundAt F32.fmt (1 : ℝ) .nearest = 1 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨1, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx hx1 => ?_, h.2⟩
  have hr := h.1 x hx hx1
  have a1 : acospiR (F32.val x) ≤ 1 := by
    unfold acospiR; rw [div_le_one pi_pos]; exact arccos_le_pi _
  have a2 : 0 ≤ acospiR (F32.val x) := div_nonneg (arccos_nonneg _) pi_pos.le
  have r1 := (Model.roundAt_mono F32.fmt a1 _ : Model.roundAt F32.fmt _ .nearest ≤ _)
  have r2 := (Model.roundAt_mono F32.fmt a2 _ : Model.roundAt F32.fmt _ .nearest ≤ _)
  rw [h1] at r1
  rw [hz] at r2
  unfold F32.IsRound at hr
  rw [ite_eq_left (abs_le.2 ⟨by linarith only [r2, hM], by linarith only [r1, hM]⟩)] at hr
  exact ⟨hr.1, hr.2.1⟩

theorem aqpFn_cr {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {Tn : List (BitVec 64)}
    {E' near' X near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : AQPOK W c2 c4 c6 d Tn E' near' X near hard)
    (hax : Mathri.TMD.AcospifCell near) {H : Mathri.IR.ExHash} (hH : cpHashOK H X = true)
    (name : String) : AcospiSpec32CR (aqpFn W Tn X H name).run := by
  have e : (aqpFn W Tn X H name).run = (aqpFn W Tn X H name).runM .nearest :=
    funext fun x => (Mathri.IR.Fn1.runM_nearest _ x).symm
  rw [e]
  exact acospiSpec32CR_of_RM (aqpFn_spec h hax hH name .nearest)

end Mathri.Atanpi
