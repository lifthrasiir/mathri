/-
`mathri_asinpif_cr` (`Mathri.Atanpi.F32.CR.AsinFn`) rounds `asinpi x = arcsin(x)/π` correctly in
every rounding mode (`aspFn_spec`), under the axiom `Mathri.TMD.asinpif_cell` and the checks of
`ASPOK`:

* `0 < |x| < 1`: the kernel is within `10·2^-52·asinpi|x|` of `asinpi|x|` (`aspAbs_acc`), so the
  axiom's cell of `asinpi|x|` holds it, unless `|x|` is listed. A listed `|x|` is a hard input whose
  kernel results, evaluated in each mode, round as its cell for each sign (`oddHardOK`,
  `oddHardEval`), or an exception for that sign, whose binary64 does (`oddExcOK`,
  `Mathri.Atanpi.F32.CR.Odd`);
* `±1` give `±1/2`, exact in every mode; `±0` give themselves; `|x| > 1`, `±∞` and NaN give NaN.

In round-to-nearest that is the family's promise `.cr` (`aspFn_cr`).
-/
module

public import Mathri.Atanpi.F32.CR.AsinKer
public import Mathri.Atanpi.F32.CR.AsinTMD
public import Mathri.Atanpi.F32.CR.Odd
public import Mathri.Log2.F32.CR.CellPoly.Near
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.CellPoly Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- The checks of an instance: the words and the polynomial of `mathri_atanf_cr`, and the listed
inputs (`Mathri.Atanpi.F32.CR.Odd`; no exact values, nothing skipped). -/
structure ASPOK (W : ACPWords) (c2 c4 c6 : ℚ) (d : ℕ) (X near : List (ℕ × ℕ))
    (hard : List (ℕ × List ℕ)) : Prop where
  inst : ACPInst W c2 c4 c6 d
  poly : ACPPolyOK c2 c4 c6
  excOK : oddExcOK [] X near 0x3f800000 = true
  cover : oddCover near hard = true
  hardOK : oddHardOK near X hard = true
  hardEval : ∀ m : Mode, oddHardEval m (aspAbsM m W) hard = true

/-- What `mathri_asinpif_cr` promises in the mode `m`: the rounding of `asinpi x` in `m` on every
finite nonzero input of `[-1, 1]`, and the ends of `asinpif`. -/
def AsinpiSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ 1 → F32.val x ≠ 0 →
    F32.IsRound m (asinpiR (F32.val x)) (f x)) ∧ AsinpiEnds32 f

/-! ## `asinpi` -/

theorem asinpiR_neg (v : ℝ) : asinpiR (-v) = -asinpiR v := by
  unfold asinpiR; rw [arcsin_neg, neg_div]

theorem asinpiR_abs (v : ℝ) : |asinpiR v| = asinpiR |v| := by
  unfold asinpiR
  rw [abs_div, abs_of_pos pi_pos]
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arcsin_nonneg.2 h)]
  · have h' : arcsin v < 0 := by
      by_contra hc; exact absurd (arcsin_nonneg.1 (not_lt.1 hc)) (not_le.2 h)
    rw [abs_of_neg h, abs_of_neg h', arcsin_neg]

theorem asinpiR_lt_zero {v : ℝ} : asinpiR v < 0 ↔ v < 0 := by
  unfold asinpiR
  rw [div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_lt.2 pi_pos.le)
    · by_contra hc; exact absurd (arcsin_nonneg.2 (not_lt.1 hc)) (not_le.2 h)
  · intro h
    refine Or.inr ⟨?_, pi_pos⟩
    by_contra hc; exact absurd (arcsin_nonneg.1 (not_lt.1 hc)) (not_le.2 h)

theorem asinpiR_le_half (v : ℝ) : |asinpiR v| ≤ 1 / 2 := by
  rw [asinpiR_abs]
  unfold asinpiR
  rw [div_le_iff₀ pi_pos]
  have := arcsin_le_pi_div_two |v|
  linarith

theorem asinpiR_one : asinpiR 1 = 1 / 2 := by
  unfold asinpiR; rw [arcsin_one]; field_simp

/-! ## The kernel path -/

/-- The sign of `asinpi x` from the word of `x`, `x ≠ 0`. -/
theorem asp_sign {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0) :
    (asinpiR (F32.val x) < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) := by
  have hsg := F32.val_word_sign x hx
  rw [asinpiR_lt_zero]
  constructor
  · intro hl; by_contra hc; have := hsg.1 (by omega); linarith only [this, hl]
  · intro hc; exact lt_of_le_of_ne (hsg.2.1 hc) hx0

/-- The axiom on the word `w` of `|x|`, `0 < |x| < 1`. -/
theorem asp_ax {near : List (ℕ × ℕ)} (hax : Mathri.TMD.AsinpifCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    match near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
    | some n => F32.g25 n < asinpiR |F32.val x| ∧ asinpiR |F32.val x| < F32.g25 (n + 1)
    | none => ∃ n : ℕ, F32.g25 n < asinpiR |F32.val x| - 1 / 2 ^ 48 * asinpiR |F32.val x| ∧
        asinpiR |F32.val x| + 1 / 2 ^ 48 * asinpiR |F32.val x| < F32.g25 (n + 1) := by
  obtain ⟨fy, vy⟩ := abs_word hx
  have hw := F32.bits32_lt x
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat : Binary32) =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), F32.bits_lt32 _ (by omega)]
  have hpos : 0 < |F32.val x| := by
    have := (F32.val_word_sign x hx).2.2.1 (by omega)
    exact abs_pos.2 this
  have h := hax _ fy (by rw [vy]; exact hpos) (by rw [vy]; exact (arc_abs_bounds hx).2.1 hw1)
  rw [hb, vy] at h
  unfold Mathri.TMD.asinpifCellB at h
  exact h

/-- **`0 < |x| < 1`**: the exceptions around the signed, rounded kernel give the rounding of
`asinpi x` in `m`. -/
theorem asp_main {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {X near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ASPOK W c2 c4 c6 d X near hard)
    (hax : Mathri.TMD.AsinpifCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound m (asinpiR (F32.val x))
      (cpExc m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (rndM m (aspKerM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) := by
  have hx0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
  have hu32 := F32.bits32_lt x
  obtain ⟨fr, hV0, er⟩ := aspAbs_acc m h.inst h.poly hx hw0 hw1
  have hV1 : asinpiR |F32.val x| ≤ 1 / 2 := by
    have := asinpiR_le_half |F32.val x|; rwa [abs_of_pos hV0] at this
  unfold aspKerM
  rw [odd_mask hu32]
  refine odd_main m hu32 hw1 (asp_sign hx hx0) (asinpiR_abs _) hV0 hV1
    (by norm_num : (10 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 48) (by norm_num) fr er
    (fun _ => asp_ax hax hx hw0 hw1) h.excOK (by simp [oddSkipCover]) h.cover h.hardOK
    (fun ys hp => by
      have hev := List.all_eq_true.1 (h.hardEval m) _ hp
      simpa only [decide_eq_true_eq] using hev) ?_
  intro p hp
  simp at hp

/-! ## The shell -/

/-- **`±1`**: `rnd(±1/2)` rounds like `asinpi x` in every mode. -/
theorem asp_one (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) :
    F32.IsRound m (asinpiR (F32.val x))
      (rndM m (acpSgn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (f64w wAtpHalf))) := by
  have hx0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
  have hA := (arc_abs_bounds hx).2.2.1 hw
  obtain ⟨fz, vz⟩ := of_decodes (w := wAtpHalf) (q := 1 / 2) (by decide +kernel)
  have hzv : val (f64w wAtpHalf) = 1 / 2 := by
    rw [show f64w wAtpHalf = ExecFloat.Binary.ofNatBits wAtpHalf from rfl, vz]; push_cast; ring
  have hz0 : 0 < val (f64w wAtpHalf) := by rw [hzv]; norm_num
  obtain ⟨sf, sabs, ssg, -, -⟩ := sgn_spec (F32.bits32_lt x) fz hz0
  have hM : (1 : ℝ) / 2 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hs := ssg.trans (asp_sign hx hx0).symm
  rcases abs_eq (zero_le_one' ℝ) |>.1 hA with h1 | h1
  · have hv : val (acpSgn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (f64w wAtpHalf)) = 1 / 2 := by
      have hn : ¬ asinpiR (F32.val x) < 0 := by rw [h1, asinpiR_one]; norm_num
      have : ¬ val (acpSgn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (f64w wAtpHalf)) < 0 :=
        fun e => hn (hs.1 e)
      rw [abs_of_nonneg (not_lt.1 this), hzv] at sabs; exact sabs
    rw [h1, asinpiR_one]
    exact rndM_isRound m sf (by rw [hv]; norm_num) (by rw [hv]; exact hM) (by norm_num) (by rw [hv])
  · have hv : val (acpSgn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (f64w wAtpHalf)) = -(1 / 2) := by
      have hn : asinpiR (F32.val x) < 0 := by rw [h1, asinpiR_neg, asinpiR_one]; norm_num
      have : val (acpSgn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (f64w wAtpHalf)) < 0 :=
        hs.2 hn
      rw [abs_of_neg this, hzv] at sabs; linarith only [sabs]
    rw [h1, asinpiR_neg, asinpiR_one]
    exact rndM_isRound_neg m sf (by rw [hv]; norm_num) (by rw [hv]; linarith only [hM])
      (by norm_num) (by rw [hv])

/-- The conditions of `aspF` on the word `a` of `|x|`. -/
private theorem asp_conds (x : Binary32) :
    ((((F32.wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x3f7fffff#32).toNat) ↔
      1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) ∧
    ((F32.wordOf x &&& 0x7fffffff#32) = 0#32 ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0) ∧
    ((F32.wordOf x &&& 0x7fffffff#32) = 0x3f800000#32 ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) := by
  have h := F32.ax_toNat x
  have hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have eq : ∀ c : BitVec 32, (F32.wordOf x &&& 0x7fffffff#32) = c ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = c.toNat := by
    intro c; rw [← h]; exact ⟨fun e => by rw [e], fun e => BitVec.eq_of_toNat_eq e⟩
  refine ⟨?_, by rw [eq]; rfl, by rw [eq]; rfl⟩
  rw [BitVec.toNat_sub, h, show (1#32).toNat = 1 from rfl, show (0x3f7fffff#32).toNat = 0x3f7fffff from rfl]
  omega

/-- **Every finite nonzero input of `[-1, 1]`**: the rounding of `asinpi x` in `m`. -/
theorem aspF_isRound {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {X near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ASPOK W c2 c4 c6 d X near hard)
    (hax : Mathri.TMD.AsinpifCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : |F32.val x| ≤ 1) (h0 : F32.val x ≠ 0) :
    F32.IsRound m (asinpiR (F32.val x)) (aspF m W X x) := by
  have hw0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
    intro e; exact h0 ((F32.val_word_sign x hx).2.2.2 e)
  have hle : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f800000 := by
    by_contra hc
    have := (arc_abs_bounds hx).2.2.2 (by omega)
    linarith only [this, h1]
  obtain ⟨c1, c2, c3⟩ := asp_conds x
  unfold aspF
  dsimp only
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
  · rw [ite_eq_left (c1.2 ⟨by omega, ht⟩)]
    exact asp_main h hax m hx (by omega) ht
  · have he : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := by omega
    rw [ite_eq_right (fun e => ht (c1.1 e).2), ite_eq_right (fun e => hw0 (c2.1 e)),
      ite_eq_left (c3.2 he)]
    exact asp_one m hx he

/-- `±0` give themselves. -/
theorem aspF_zero (m : Mode) (W : ACPWords) (X : List (ℕ × ℕ)) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : aspF m W X x = x := by
  have hw := F32.word_zero hx h0
  obtain ⟨c1, c2, -⟩ := asp_conds x
  unfold aspF
  dsimp only
  rw [ite_eq_right (fun e => by have := (c1.1 e).1; omega), ite_eq_left (c2.2 hw)]

/-- `+1` and `-1`. -/
theorem aspF_one (m : Mode) (W : ACPWords) (X : List (ℕ × ℕ)) :
    aspF m W X (ExecFloat.Binary.ofNatBits 0x3f800000) = ExecFloat.Binary.ofNatBits 0x3f000000 ∧
      aspF m W X (ExecFloat.Binary.ofNatBits 0xbf800000) = ExecFloat.Binary.ofNatBits 0xbf000000 := by
  constructor
  · unfold aspF acpSgn; simp +decide only [ite_true, ite_false]
    cases m <;> float_decide [rndM, f64w, wAtpHalf]
  · unfold aspF acpSgn; simp +decide only [ite_true, ite_false]
    cases m <;> float_decide [rndM, f64w, wAtpHalf]

/-- Off `[-1, 1]` (a NaN, `±∞` or `|x| > 1`) the word of `|x|` is above that of `1`. -/
theorem asp_big {x : Binary32} (hx : ¬ (F32.Fin32 x ∧ |F32.val x| ≤ 1)) :
    0x3f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have hw := F32.bits32_lt x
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

/-- NaN off `[-1, 1]`. -/
theorem aspF_nan (m : Mode) (W : ACPWords) (X : List (ℕ × ℕ)) : ArcNaN32 (aspF m W X) := by
  intro x hx
  have hbig := asp_big hx
  obtain ⟨c1, c2, c3⟩ := asp_conds x
  unfold aspF
  dsimp only
  rw [ite_eq_right (fun e => by have := (c1.1 e).2; omega), ite_eq_right (fun e => by
      have := c2.1 e; omega), ite_eq_right (fun e => by have := c3.1 e; omega)]
  decide

/-- **`mathri_asinpif_cr` in every mode**, from the checks and the axiom's statement. -/
theorem aspFn_spec {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {X near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ASPOK W c2 c4 c6 d X near hard)
    (hax : Mathri.TMD.AsinpifCell near) {H : Mathri.IR.ExHash} (hH : cpHashOK H X = true)
    (name : String) (m : Mode) : AsinpiSpec32RM m ((aspFn W X H name).runM m) := by
  rw [show (aspFn W X H name).runM m = aspF m W X from funext (aspFn_runM m W hH name)]
  obtain ⟨i1, i2⟩ := aspF_one m W X
  exact ⟨fun x hx h1 h0 => aspF_isRound h hax m hx h1 h0, aspF_nan m W X,
    fun x hx h0 => aspF_zero m W X hx h0, i1, i2⟩

/-- **Round-to-nearest**: the family's promise `.cr`. -/
theorem asinpiSpec32CR_of_RM {f : Binary32 → Binary32} (h : AsinpiSpec32RM .nearest f) :
    AsinpiSpec32CR f := by
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have h1 : Model.roundAt F32.fmt (1 : ℝ) .nearest = 1 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨1, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have hm1 : Model.roundAt F32.fmt (-1 : ℝ) .nearest = -1 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨-1, 0, by norm_num,
      by norm_num, by norm_num⟩) _
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx hx1 => ?_, h.2⟩
  by_cases h0 : F32.val x = 0
  · rw [h.2.2.1 x hx h0, h0, show asinpiR 0 = 0 by simp [asinpiR], hz]; exact ⟨hx, rfl⟩
  · have hr := h.1 x hx hx1 h0
    have a := abs_le.1 ((asinpiR_le_half (F32.val x)).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
    have r1 := (Model.roundAt_mono F32.fmt a.2 _ : Model.roundAt F32.fmt _ .nearest ≤ _)
    have r2 := (Model.roundAt_mono F32.fmt a.1 _ : Model.roundAt F32.fmt _ .nearest ≤ _)
    rw [h1] at r1
    rw [hm1] at r2
    unfold F32.IsRound at hr
    rw [ite_eq_left (abs_le.2 ⟨by linarith only [r2, hM], by linarith only [r1, hM]⟩)] at hr
    exact ⟨hr.1, hr.2.1⟩

theorem aspFn_cr {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {X near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ASPOK W c2 c4 c6 d X near hard)
    (hax : Mathri.TMD.AsinpifCell near) {H : Mathri.IR.ExHash} (hH : cpHashOK H X = true)
    (name : String) : AsinpiSpec32CR (aspFn W X H name).run := by
  have e : (aspFn W X H name).run = (aspFn W X H name).runM .nearest :=
    funext fun x => (Mathri.IR.Fn1.runM_nearest _ x).symm
  rw [e]
  exact asinpiSpec32CR_of_RM (aspFn_spec h hax hH name .nearest)

end Mathri.Atanpi
