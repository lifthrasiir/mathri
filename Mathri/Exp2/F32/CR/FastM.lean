/-
A fast path in front of a correctly rounded binary32 program, in every rounding mode (docs/expf.md):

    ux = bits(x)
    lo ≤ ux & 0x7fffffff < hi (one unsigned comparison), and ux & mask ≠ 0 where a mask is given
        → rnd(K(x))
    otherwise → the program `slow`, a cold call

`K` is a binary64 kernel run in the caller's mode, with no rounding test: the table-maker's dilemma
axiom of the function on the 25-bit grid (`Mathri.F32.g25`) leaves a relative margin `b` around
`f(x)` on every input it does not list, and `K` is within `b' < b` (`fast_isRound`). The listed
inputs of the fast path are evaluated in each of the six modes (`hardEval`), and the result is
compared with the binary32 that the mode selects for the listed cell (`hardOK`).

`fastFn_spec`: a property that `slow` has on every input and `rnd(K(x))` on those of the fast path
holds of the program.
-/
module

public import Mathri.F32.CellPoly
public import Mathri.F32.Cmp
import Mathri.F32.CellNeg
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.FastM

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A fast path's inputs: `lo ≤ ux & 0x7fffffff < hi`, and `ux & mask ≠ 0` unless `mask = 0`. -/
structure Range where
  lo : ℕ
  hi : ℕ
  mask : BitVec 32 := 0

/-- The magnitude's test. -/
def Range.mag (R : Range) (ux : BitVec 32) : Prop :=
  ((ux &&& 0x7fffffff#32) - BitVec.ofNat 32 R.lo).toNat < (BitVec.ofNat 32 (R.hi - R.lo)).toNat

instance (R : Range) (ux : BitVec 32) : Decidable (R.mag ux) := by unfold Range.mag; infer_instance

/-- The model in the mode `m`. -/
def fastF (R : Range) (K : Binary32 → Binary64) (slow : Binary32 → Binary32) (m : Mode)
    (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if R.mag ux then (if ux &&& R.mask = 0 ∧ R.mask ≠ 0 then slow x else rndM m (K x)) else slow x

/-- The program `slow` (`mathri_f`) as a cold function `f_slow`, `x` in `v# 1`. -/
def coldIR (slow : Fn1) : Exp [.u32, .f32] .f32 :=
  .call (ps := [.f32]) (params := ["x"]) ((slow.name.drop 7).toString ++ "_slow") .cold slow.body (.tcons (v# 1) .tnil)

/-- The test around the kernel `ker`, with `els` for the inputs outside; the context `[ux, x]`. -/
def branchIR (R : Range) (ker : Exp [.u32, .f32] .f64) (els : Exp [.u32, .f32] .f32) :
    Exp [.u32, .f32] .f32 :=
  .note (.rem "Fast path on lo <= |x| < hi (one unsigned compare), and ux & mask != 0 if there") <|
  .note (.rem "is a mask: round the binary64 kernel to binary32. Else take the other branch.") <|
  .ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo)))
      (.word (BitVec.ofNat 32 (R.hi - R.lo)))) true)
    (if R.mask = 0 then .rnd ker
      else .ite (.expect (.eq (.and (v# 0) (.word R.mask)) (.word 0#32)) false) els (.rnd ker))
    els

/-- The MathriIR; the kernel `ker` in the context `[ux, x]`. -/
def fastIR (R : Range) (ker : Exp [.u32, .f32] .f64) (slow : Fn1) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0)) (branchIR R ker (coldIR slow))

/-- The program. -/
def fastFn (R : Range) (ker : Exp [.u32, .f32] .f64) (slow : Fn1) (name : String) : Fn1 :=
  ⟨name, fastIR R ker slow⟩

/-- The program with a second fast path, tested after the first. -/
def fast2Fn (R : Range) (ker : Exp [.u32, .f32] .f64) (R' : Range) (ker' : Exp [.u32, .f32] .f64)
    (slow : Fn1) (name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) (branchIR R ker (branchIR R' ker' (coldIR slow)))⟩

private theorem coldIR_evalM (m : Mode) (slow : Fn1) (ux : BitVec 32) (x : Binary32) :
    (coldIR slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      slow.runM m x := rfl

theorem branchIR_evalM (m : Mode) (R : Range) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K x) (els : Exp [.u32, .f32] .f32) {g : Binary32 → Binary32} (x : Binary32)
    (hg : els.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = g x) :
    (branchIR R ker els).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      fastF R K g m x := by
  unfold branchIR fastF Range.mag
  by_cases h0 : R.mask = 0
  · simp only [h0, ite_true, Exp.evalM, Env.get, decide_eq_true_eq, hK, hg, ne_eq,
      not_true_eq_false, and_false, ite_false]
    rfl
  · simp only [h0, ite_false, Exp.evalM, Env.get, decide_eq_true_eq, hK, hg, ne_eq,
      not_false_eq_true, and_true]
    rfl

/-- **The program in the mode `m` is the model.** -/
theorem fastFn_runM (m : Mode) (R : Range) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K x) (slow : Fn1) (name : String) (x : Binary32) :
    (fastFn R ker slow name).runM m x = fastF R K (slow.runM m) m x :=
  branchIR_evalM m R hK _ x (coldIR_evalM m slow _ x)

theorem fast2Fn_runM (m : Mode) (R R' : Range) {ker ker' : Exp [.u32, .f32] .f64}
    {K K' : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K x)
    (hK' : ∀ ux x, ker'.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K' x) (slow : Fn1) (name : String) (x : Binary32) :
    (fast2Fn R ker R' ker' slow name).runM m x =
      fastF R K (fastF R' K' (slow.runM m) m) m x :=
  branchIR_evalM m R hK _ x (branchIR_evalM m R' hK' _ x (coldIR_evalM m slow _ x))

/-- Whether a word lies in the fast path. -/
def Range.has (R : Range) (w : ℕ) : Bool :=
  decide (R.lo ≤ w % 2 ^ 31) && decide (w % 2 ^ 31 < R.hi) &&
    (decide (R.mask = 0) || decide (BitVec.ofNat 32 w &&& R.mask ≠ 0))

/-- The ends of a range are words of normal binary32 values. -/
def Range.ok (R : Range) : Prop := 2 ^ 23 ≤ R.lo ∧ R.lo < R.hi ∧ R.hi ≤ 0x7f800000

private theorem mag_iff {R : Range} (hR : R.ok) {w : ℕ} (hw : w < 2 ^ 32) :
    R.mag (BitVec.ofNat 32 w) ↔ R.lo ≤ w % 2 ^ 31 ∧ w % 2 ^ 31 < R.hi := by
  obtain ⟨h1, h2, h3⟩ := hR
  unfold Range.mag
  rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **A property of the model**, from that of `slow` on every input and the kernel's on the fast
path's inputs: finite, with `lo ≤ |x| < hi`. -/
theorem fastF_spec {m : Mode} {R : Range} (hR : R.ok) {K : Binary32 → Binary64}
    {slow : Binary32 → Binary32} {P : Binary32 → Binary32 → Prop} (hslow : ∀ x, P x (slow x))
    (hfast : ∀ x : Binary32, F32.Fin32 x → R.has (ExecFloat.Binary.toNatBits x) = true →
      F32.wordAbs32 R.lo ≤ |F32.val x| → |F32.val x| < F32.wordAbs32 R.hi → P x (rndM m (K x)))
    (x : Binary32) : P x (fastF R K slow m x) := by
  have hw := F32.bits32_lt x
  unfold fastF
  dsimp only
  by_cases h1 : R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · rw [ite_eq_left h1]
    by_cases h2 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& R.mask = 0 ∧ R.mask ≠ 0
    · rw [ite_eq_left h2]; exact hslow x
    · rw [ite_eq_right h2]
      obtain ⟨a, b⟩ := (mag_iff hR hw).1 h1
      obtain ⟨r1, r2, r3⟩ := hR
      have hx : F32.Fin32 x := F32.fin_of_magword (b.trans_le r3)
      refine hfast x hx ?_ ?_ ((F32.word_cmp32 hx (r1.trans r2.le)).1 b)
      · unfold Range.has
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨⟨a, b⟩, ?_⟩
        by_contra hc
        push Not at hc
        exact h2 ⟨hc.2, hc.1⟩
      · obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx r1
        rcases a.eq_or_lt with h | h
        · exact (c2 h.symm).ge
        · exact (c3 h).le
  · rw [ite_eq_right h1]; exact hslow x

/-- Outside the fast path the model is `slow`. -/
theorem fastF_off {m : Mode} {R : Range} (hR : R.ok) (K : Binary32 → Binary64)
    (slow : Binary32 → Binary32) {x : Binary32}
    (hx : ¬ (R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi)) : fastF R K slow m x = slow x := by
  unfold fastF
  dsimp only
  rw [ite_eq_right (fun h => hx ((mag_iff hR (F32.bits32_lt x)).1 h))]

/-- A NaN runs `slow`. -/
theorem fastF_nan {m : Mode} {R : Range} (hR : R.ok) (K : Binary32 → Binary64)
    (slow : Binary32 → Binary32) {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    fastF R K slow m x = slow x := by
  refine fastF_off hR K slow fun h => ?_
  exact F32.nan_not_fin hx (F32.fin_of_magword (h.2.trans_le hR.2.2))

/-- **A property of the program**, as `fastF_spec`. -/
theorem fastFn_spec {m : Mode} {R : Range} (hR : R.ok) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K x) {slow : Fn1} {name : String} {P : Binary32 → Binary32 → Prop}
    (hslow : ∀ x, P x (slow.runM m x))
    (hfast : ∀ x : Binary32, F32.Fin32 x → R.has (ExecFloat.Binary.toNatBits x) = true →
      F32.wordAbs32 R.lo ≤ |F32.val x| → |F32.val x| < F32.wordAbs32 R.hi → P x (rndM m (K x)))
    (x : Binary32) : P x ((fastFn R ker slow name).runM m x) := by
  rw [fastFn_runM m R hK]; exact fastF_spec hR hslow hfast x

/-- Outside the fast path the program is `slow`. -/
theorem fastFn_off {m : Mode} {R : Range} (hR : R.ok) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K x) (slow : Fn1) (name : String) {x : Binary32}
    (hx : ¬ (R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi)) :
    (fastFn R ker slow name).runM m x = slow.runM m x := by
  rw [fastFn_runM m R hK]; exact fastF_off hR K _ hx

/-- A NaN runs `slow`. -/
theorem fastFn_nan {m : Mode} {R : Range} (hR : R.ok) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K x) (slow : Fn1) (name : String) {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    (fastFn R ker slow name).runM m x = slow.runM m x := by
  rw [fastFn_runM m R hK]; exact fastF_nan hR K _ hx

/-! ## The listed inputs -/

/-- The binary32 that the mode `m` selects for a value of the sign `neg` whose magnitude lies in the
cell `n`. -/
def selQ (m : Mode) (neg : Bool) (n : ℕ) : ℚ :=
  if neg then -g25Q (F32.cellSel m.negate n) else g25Q (F32.cellSel m n)

/-- Every hard input `(w, rs)`: listed in `near` with a cell, whose rounding in each mode `m` is
the binary32 word of `rs` at `modeIx m`; the function is negative on negative inputs if `sgn`. -/
def hardOK (sgn : Bool) (near : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p => match near.lookup p.1 with
    | some n => allModes.all fun m =>
      match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (p.2.getD (modeIx m) 0) : Binary32) with
      | some q => decide (q = selQ m (sgn && decide (2 ^ 31 ≤ p.1)) n) && decide (q ≠ 0)
      | none => false
    | none => false

/-- At every hard input the rounded kernel gives the word of `rs` at `modeIx m`. -/
def hardEval (K : Binary32 → Binary64) (m : Mode) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p => decide (rndM m (K (ExecFloat.Binary.ofNatBits p.1)) =
    ExecFloat.Binary.ofNatBits (p.2.getD (modeIx m) 0))

/-- Every listed input of the fast path is a hard input. -/
def hardCover (R : Range) (near : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  near.all fun p => !R.has p.1 || (hard.map Prod.fst).contains p.1

/-- The checks of the listed inputs. -/
structure HardOK (R : Range) (sgn : Bool) (K : Mode → Binary32 → Binary64) (near : List (ℕ × ℕ))
    (hard : List (ℕ × List ℕ)) : Prop where
  cover : hardCover R near hard = true
  ok : hardOK sgn near hard = true
  eval : ∀ m : Mode, hardEval (K m) m hard = true

/-- A binary32 equal to the rounding of `v`, which is not zero, is that rounding. -/
private theorem isRound_of_val {m : Mode} {v : ℝ} {y : Binary32} (hy : F32.Fin32 y)
    (hv : F32.val y = Model.roundAt F32.fmt v m) (h0 : F32.val y ≠ 0) : F32.IsRound m v y := by
  unfold F32.IsRound
  rw [ite_eq_left (hv ▸ F32.abs_val_le_max hy)]
  exact ⟨hy, hv, fun h => absurd (hv.trans h) h0⟩

private theorem roundAt_sel (m : Mode) {n : ℕ} {v : ℝ} {neg : Bool} (hs : v < 0 ↔ neg = true)
    (h1 : F32.g25 n < |v|) (h2 : |v| < F32.g25 (n + 1)) :
    Model.roundAt F32.fmt v m = ((selQ m neg n : ℚ) : ℝ) := by
  cases neg with
  | false =>
    have hv : 0 ≤ v := not_lt.1 fun h => absurd (hs.1 h) (by decide)
    rw [abs_of_nonneg hv] at h1 h2
    simp only [selQ, Bool.false_eq_true, ite_false, g25Q_eq]
    exact F32.roundAt_cell m n h1 h2
  | true =>
    have hv : v < 0 := hs.2 rfl
    rw [abs_of_neg hv] at h1 h2
    have e := Model.roundAt_neg F32.fmt (-v) m
    rw [neg_neg] at e
    simp only [selQ, ite_true, Rat.cast_neg, g25Q_eq]
    rw [e, F32.roundAt_cell m.negate n h1 h2]

/-- **The fast path rounds correctly**: `v` is not zero, its cell is that of the axiom (`near`, the
margin `b`), the kernel is within `b' < b` of it, and the listed inputs are evaluated. -/
theorem fast_isRound {m : Mode} {R : Range} {sgn : Bool} {K : Mode → Binary32 → Binary64}
    {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} (h : HardOK R sgn K near hard) {x : Binary32}
    (hR : R.has (ExecFloat.Binary.toNatBits x) = true) {v b b' : ℝ}
    (hs : v < 0 ↔ (sgn && decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x)) = true)
    (hv0 : v ≠ 0) (hv : |v| ≤ 2 ^ (127 : ℤ)) (hb : b' < b) (hb1 : b ≤ 1 / 2)
    (hcell : match near.lookup (ExecFloat.Binary.toNatBits x) with
      | some n => F32.g25 n < |v| ∧ |v| < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < |v| - b * |v| ∧ |v| + b * |v| < F32.g25 (n + 1))
    (hf : Fin64 (K m x)) (hK : |val (K m x) - v| ≤ b' * |v|) :
    F32.IsRound m v (rndM m (K m x)) := by
  have hva : 0 < |v| := abs_pos.2 hv0
  have hbv : b' * |v| < b * |v| := mul_lt_mul_of_pos_right hb hva
  have hb2 : b * |v| ≤ 1 / 2 * |v| := mul_le_mul_of_nonneg_right hb1 hva.le
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hcell
    obtain ⟨n, h1, h2⟩ := hcell
    have hd := abs_sub_abs_le_abs_sub (val (K m x)) v
    have hd' := abs_sub_abs_le_abs_sub v (val (K m x))
    rw [abs_sub_comm v] at hd'
    have hbv0 : 0 < b * |v| := lt_of_le_of_lt ((abs_nonneg _).trans hK) hbv
    refine F32.isRound_of_cell_signed m n hf ?_ ?_ ?_ (by linarith only [h1, hd', hK, hbv])
      (by linarith only [h2, hd, hK, hbv]) (by linarith only [h1, hbv0])
      (by linarith only [h2, hbv0])
    · intro h0
      rw [h0, zero_sub, abs_neg] at hK
      linarith only [hK, hbv, hb2, hva]
    · have hK' := abs_le.1 hK
      rcases hv0.lt_or_gt with hn | hp
      · rw [abs_of_neg hn] at hK' hbv hb2
        exact ⟨fun _ => hn, fun _ => by linarith only [hK'.2, hbv, hb2, hn]⟩
      · rw [abs_of_pos hp] at hK' hbv hb2
        exact ⟨fun hc => absurd hc (by linarith only [hK'.1, hbv, hb2, hp]),
          fun hc => absurd hc (not_lt.2 hp.le)⟩
    · have : |val (K m x)| ≤ 3 / 2 * 2 ^ (127 : ℤ) := by linarith only [hd, hK, hbv, hb2, hv]
      refine this.trans ?_
      rw [F32.maxR, F32.posMax_eq]; norm_num
  | some n =>
    rw [hl] at hcell
    have hc := List.all_eq_true.1 h.cover _ (mem_of_lookup hl)
    simp only [hR, Bool.not_true, Bool.false_or] at hc
    obtain ⟨rs, hp⟩ : ∃ rs, (ExecFloat.Binary.toNatBits x, rs) ∈ hard := by simpa using hc
    have ho := List.all_eq_true.1 h.ok _ hp
    simp only [hl] at ho
    have ho' := List.all_eq_true.1 ho m (mem_allModes m)
    have he := List.all_eq_true.1 (h.eval m) _ hp
    simp only [decide_eq_true_eq, ExecFloat.Binary.ofNatBits_toNatBits] at he
    rw [← he] at ho'
    generalize hq : ExecFloat.Binary.toRat? (rndM m (K m x)) = o at ho'
    cases o with
    | none => exact absurd ho' (by simp)
    | some q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ho'
      have hyf : F32.Fin32 (rndM m (K m x)) :=
        Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel _) hq
      have hyv : F32.val (rndM m (K m x)) = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
      refine isRound_of_val hyf ?_ (by rw [hyv]; exact_mod_cast ho'.2)
      rw [hyv, ho'.1]
      exact (roundAt_sel m hs hcell.1 hcell.2).symm

/-- A function of the sign of its argument is negative where the word has its sign bit. -/
theorem sgn_iff {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) {v : ℝ}
    (hv : v < 0 ↔ F32.val x < 0) :
    v < 0 ↔ (true && decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x)) = true := by
  rw [hv, Bool.true_and, decide_eq_true_eq]
  obtain ⟨a, b, -, -⟩ := F32.val_word_sign x hx
  constructor
  · intro h
    by_contra hc
    exact absurd (a (by omega)) (not_le.2 h)
  · intro h
    exact lt_of_le_of_ne (b h) h0

end Mathri.FastM
