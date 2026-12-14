/-
`mathri_exp2f_cr` is correctly rounded in every rounding mode (`e2CPF_isRound`), from the axiom
`Mathri.TMD.exp2f_cell` and the checks of `CPOK`:

* away from the 25-bit grid (the axiom's unlisted inputs), the kernel's `y` lies within
  `2^-49·2^x` of `2^x` (`e2CPKer_spec`, `e2CPQ_acc`), so in the cell of `2^x`;
* the listed inputs pass a rational check of `Q(1 ± 2^-51)` against the cell (`cpNearOK`, which
  skips the hard inputs and the exceptions), or are exceptions whose binary64 lies in the cell
  (`cpExcOK`), or hard inputs whose kernel result does in each mode (`cpHardEval` by evaluation,
  `cpHardOK` against the cell);
* at an integer `x` the kernel is exact: `r = 0` and `T[0] = 1`.

A binary64 in the cell of `2^x` on the 25-bit grid rounds like `2^x` in every mode
(`Mathri.F32.roundAt_cell`), and its rounding has the sign and range that `F32.IsRound` asks
(`Mathri.F64.rndM_isRound`).
-/
module

public import Mathri.Exp2.F32.CR.CellPoly.Fn
public import Mathri.Exp2.F32.CR.CellPoly.Near
public import Mathri.Exp2.Spec
public import Mathri.Exp2.F32.CR.CellPoly.Poly
public import Mathri.Exp2.F32.CR.CellPoly.TMD
public import Mathri.F32.Directed
public import Mathri.F32.Special
import Mathri.F32.Class
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.Exp2.F32.CR.CellPoly.Tiny
import Mathri.Exp2.F32.Spec
import Mathri.F32.Cell
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F64.ModeRound
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)
open Mathri.F32 (inf32 ninf32 zero32)

/-! ## The checks -/

/-- A binary64 strictly inside the cell `n` of the 25-bit grid, at most the largest binary32. -/
def cpInCell (n : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q => decide (g25Q n < q) && decide (q < g25Q (n + 1)) && decide (q ≤ 16777215 * 2 ^ 104)
  | none => false

/-- The binary32 of the word `w` is finite and no integer. -/
def cpNonInt (w : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) with
  | some q => q.den != 1
  | none => false

/-- Every exception `(w, z)` is a binary32 word, no integer, listed in `near` with a cell `n` that
holds the binary64 `z`. -/
def cpExcOK (E near : List (ℕ × ℕ)) : Bool :=
  E.all fun p => decide (p.1 < 2 ^ 32) && cpNonInt p.1 &&
    match near.lookup p.1 with
    | some n => cpInCell n (f64w p.2)
    | none => false

/-- The position of the mode `m` in the lists of `cpHardOK`. -/
def modeIx : Mode → ℕ
  | .nearest => 0
  | .nearestAway => 1
  | .down => 2
  | .up => 3
  | .towardZero => 4
  | .away => 5

theorem modeIx_lt (m : Mode) : modeIx m < 6 := by cases m <;> decide

/-- The six modes, in the order of `modeIx`. -/
def allModes : List Mode := [.nearest, .nearestAway, .down, .up, .towardZero, .away]

theorem mem_allModes (m : Mode) : m ∈ allModes := by cases m <;> decide

/-- A positive binary64 in the cell `n`, at most the largest binary32; at the lower end of the
cell for `down` and `towardZero`, at its upper end for `up` and `away`, where it rounds as the
interior (`F32.roundAt_cell_closed`). -/
def cpInCellM (m : Mode) (n : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q =>
    decide (0 < q) &&
    (decide (g25Q n < q) || decide (g25Q n = q ∧ (m = .down ∨ m = .towardZero))) &&
    (decide (q < g25Q (n + 1)) || decide (q = g25Q (n + 1) ∧ (m = .up ∨ m = .away))) &&
    decide (q ≤ 16777215 * 2 ^ 104)
  | none => false

/-- Every hard input `(w, ys)`: `w` is no integer, and listed in `near` with a cell `n` that holds
the binary64 word of `ys` at `modeIx m` in each mode `m` (`cpInCellM`): the kernel's results
(`cpHardEval`). -/
def cpHardOK (near : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  (hard.all fun p => cpNonInt p.1) &&
    hard.all fun p => match near.lookup p.1 with
      | some n => allModes.all fun m => cpInCellM m n (f64w (p.2.getD (modeIx m) 0))
      | none => false

/-- At every hard input `(w, ys)` the kernel's result in the mode `m` is the word of `ys` at
`modeIx m`: a check by evaluation, apart from the rational one of `cpHardOK`. -/
def cpHardEval (m : Mode) (W : E2Words) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p =>
    decide (e2KerM m W (ExecFloat.Binary.ofNatBits p.1) = f64w (p.2.getD (modeIx m) 0))

/-- The checks of one instance of `mathri_exp2f_cr`, beside the axiom. -/
structure CPOK (W : E2Words) (c1 c2 c3 c4 c5 : ℚ) (E near : List (ℕ × ℕ))
    (hard : List (ℕ × List ℕ)) : Prop where
  inst : CPInst W c1 c2 c3 c4 c5
  poly : CPPolyOK c1 c2 c3 c4 c5
  one : decodes (W.T.getD 0 0).toNat 1 = true
  nearOK : cpNearOK W c1 c2 c3 c4 c5 near (hard.map Prod.fst ++ E.map Prod.fst) = true
  excOK : cpExcOK E near = true
  hardOK : cpHardOK near hard = true
  hardEval : ∀ m : Mode, cpHardEval m W hard = true

/-- What `mathri_exp2f_cr` promises in the mode `m`: on every finite input the rounding of
`2^x` in `m` (`F32.IsRound`, overflow and the sign of zero included), and the ends of `exp2f`. -/
def Exp2Spec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.IsRound m ((2 : ℝ) ^ F32.val x) (f x)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = zero32

/-- **Round-to-nearest**: a function that rounds `2^x` in `.nearest` keeps the family's promise
`.cr` (`Exp2Spec32CR`): `+∞` from `128` up and `+0` from `-150` down follow from the rounding. -/
theorem exp2Spec32CR_of_RM {f : Binary32 → Binary32} (h : Exp2Spec32RM .nearest f) :
    Exp2Spec32CR f := by
  have hM : Model.roundAt F32.fmt F32.maxR .nearest = F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    exact Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) _
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have hmax : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx hle => ?_, h.2⟩
  · have hv := e2_range (y := (2 : ℝ) ^ F32.val x) (f32_lt_128 hx hlt)
      (by simpa using (Mathri.Real.two_rpow_pos (F32.val x)).le)
    rw [abs_of_pos (Mathri.Real.two_rpow_pos _)] at hv
    have h1 : Model.roundAt F32.fmt ((2 : ℝ) ^ F32.val x) .nearest ≤ F32.maxR :=
      hM ▸ Model.roundAt_mono F32.fmt hv _
    have h0 : 0 ≤ Model.roundAt F32.fmt ((2 : ℝ) ^ F32.val x) .nearest :=
      hz ▸ Model.roundAt_mono F32.fmt (Mathri.Real.two_rpow_pos _).le _
    have hr := h.1 x hx
    unfold F32.IsRound at hr
    rw [ite_eq_left (by rw [abs_of_nonneg h0]; exact h1)] at hr
    exact ⟨hr.1, hr.2.1⟩
  · have hg : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) .nearest = 2 ^ 128 :=
      Model.roundAt_of_genericFormat F32.fmt
        ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) _
    have hv : (2 : ℝ) ^ 128 ≤ (2 : ℝ) ^ F32.val x := by
      have e : (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ ((128 : ℤ) : ℝ) := by
        rw [Mathri.Real.two_rpow_int]; norm_num
      rw [e]; exact Mathri.Real.two_rpow_le (by push_cast; exact hge)
    have hr' : (2 : ℝ) ^ 128 ≤ Model.roundAt F32.fmt ((2 : ℝ) ^ F32.val x) .nearest :=
      hg ▸ Model.roundAt_mono F32.fmt hv _
    have hr := h.1 x hx
    unfold F32.IsRound at hr
    rw [ite_eq_right (by rw [abs_of_pos (by linarith only [hr'])]; linarith only [hr', hmax]),
      ite_eq_left (by linarith only [hr']), ite_eq_right (by decide)] at hr
    exact hr
  · have hr := h.1 x hx
    unfold F32.IsRound at hr
    rw [roundAt_two_rpow_tiny hle] at hr
    rw [ite_eq_left (by rw [abs_zero, F32.maxR, F32.posMax_eq]; positivity)] at hr
    obtain ⟨hf, hv0, hs⟩ := hr
    have hs' : F32.signBit (f x) = false := by
      have := (hs rfl).not.2 (not_lt.2 (Mathri.Real.two_rpow_pos _).le)
      simpa using this
    have hw := F32.word_zero hf (hv0.trans (by rfl))
    unfold F32.signBit at hs'
    simp only [decide_eq_false_iff_not, not_le] at hs'
    have hb : ExecFloat.Binary.toNatBits (f x) = 0 := by omega
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (f x), hb]; rfl

/-! ## Their meaning -/

private theorem g25_nonneg (n : ℕ) : 0 ≤ F32.g25 n := by
  unfold F32.g25; split_ifs <;> positivity

theorem cpInCell_spec {n : ℕ} {z : Binary64} (h : cpInCell n z = true) :
    Fin64 z ∧ F32.g25 n < val z ∧ val z < F32.g25 (n + 1) ∧ val z ≤ F32.maxR := by
  unfold cpInCell at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    refine ⟨hf, ?_, ?_, ?_⟩
    · rw [hv, ← g25Q_eq]; exact_mod_cast h1
    · rw [hv, ← g25Q_eq]; exact_mod_cast h2
    · rw [hv, F32.maxR, F32.posMax_eq]
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact this

theorem cpInCellM_spec {m : Mode} {n : ℕ} {z : Binary64} (h : cpInCellM m n z = true) :
    Fin64 z ∧ 0 < val z ∧ F32.g25 n ≤ val z ∧ val z ≤ F32.g25 (n + 1) ∧
      (F32.g25 n = val z → m = .down ∨ m = .towardZero) ∧
      (val z = F32.g25 (n + 1) → m = .up ∨ m = .away) ∧ val z ≤ F32.maxR := by
  unfold cpInCellM at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    have c1 : ∀ a b : ℚ, ((a : ℝ) < b ↔ a < b) := fun a b => Rat.cast_lt
    have c2 : ∀ a b : ℚ, ((a : ℝ) = b ↔ a = b) := fun a b => Rat.cast_inj
    rw [hv, ← g25Q_eq, ← g25Q_eq]
    refine ⟨hf, by exact_mod_cast h0, ?_, ?_, ?_, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · exact ((c1 _ _).2 h1).le
      · exact ((c2 _ _).2 h1.1).le
    · rcases h2 with h2 | h2
      · exact ((c1 _ _).2 h2).le
      · exact ((c2 _ _).2 h2.1).le
    · intro he
      rcases h1 with h1 | h1
      · exact absurd ((c2 _ _).1 he) (ne_of_lt h1)
      · exact h1.2
    · intro he
      rcases h2 with h2 | h2
      · exact absurd ((c2 _ _).1 he) (ne_of_lt h2)
      · exact h2.2
    · rw [F32.maxR, F32.posMax_eq]
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact this

theorem cpNonInt_spec {x : Binary32} (h : cpNonInt (ExecFloat.Binary.toNatBits x) = true) :
    ∀ k : ℤ, F32.val x ≠ k := by
  unfold cpNonInt at h
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at h
  generalize hq : ExecFloat.Binary.toRat? x = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    have hv : F32.val x = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    intro k hk
    rw [hv] at hk
    have : q = k := by exact_mod_cast hk
    subst this
    simp at h

private theorem mem_of_lookup {l : List (ℕ × ℕ)} {a b : ℕ} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨p1, p2⟩ := p
    by_cases hp : a = p1
    · subst hp
      simp only [List.lookup, BEq.rfl, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have : (a == p1) = false := by simpa using hp
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The exceptions leave `k` unless the word is listed, and then give that entry's `rnd(z)`. -/
theorem e2CPExc_cases (m : Mode) (E : List (ℕ × ℕ)) (ux : BitVec 32) (k : Binary32) :
    (e2CPExc m E ux k = k ∧ ∀ p ∈ E, ux ≠ BitVec.ofNat 32 p.1) ∨
      ∃ p ∈ E, ux = BitVec.ofNat 32 p.1 ∧ e2CPExc m E ux k = rndM m (f64w p.2) := by
  induction E with
  | nil => exact Or.inl ⟨rfl, by simp⟩
  | cons p E ih =>
    by_cases h : ux = BitVec.ofNat 32 p.1
    · exact Or.inr ⟨p, List.mem_cons_self, h, by simp only [e2CPExc, List.foldr_cons, h, ite_true]⟩
    · rcases ih with ⟨h1, h2⟩ | ⟨q, hq, hq1, hq2⟩
      · refine Or.inl ⟨?_, fun q hq => ?_⟩
        · simp only [e2CPExc, List.foldr_cons, h, ite_false]; exact h1
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact h
          · exact h2 q hq
      · refine Or.inr ⟨q, List.mem_cons_of_mem _ hq, hq1, ?_⟩
        simp only [e2CPExc, List.foldr_cons, h, ite_false]; exact hq2

/-! ## The kernel path -/

/-- The kernel's error against `2^x`, from its error against `Q` and that of `Q`. -/
private theorem err_total {Q y X : ℝ} (hX : 0 < X) (hQ : |Q - X| ≤ 19 / 2 ^ 54 * X)
    (hy : |y - Q| ≤ 1 / 2 ^ 51 * Q) : |y - X| ≤ 7 / 2 ^ 52 * X := by
  have hQ1 := (abs_le.1 hQ).2
  have h1 : 1 / 2 ^ 51 * Q ≤ 1 / 2 ^ 51 * (X + 19 / 2 ^ 54 * X) := by
    have : Q ≤ X + 19 / 2 ^ 54 * X := by linarith only [hQ1]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have e : |y - X| ≤ |y - Q| + |Q - X| := by
    rw [show y - X = (y - Q) + (Q - X) by ring]; exact abs_add_le _ _
  have h2 : 1 / 2 ^ 51 * (X + 19 / 2 ^ 54 * X) + 19 / 2 ^ 54 * X ≤ 7 / 2 ^ 52 * X := by
    have : (1 / 2 ^ 51 * (1 + 19 / 2 ^ 54) + 19 / 2 ^ 54 : ℝ) ≤ 7 / 2 ^ 52 := by norm_num
    nlinarith only [this, hX]
  linarith only [e, hy, hQ, h1, h2]

/-- A binary64 in the cell of `v` rounds like `v`, with the sign and range of `F32.IsRound`. -/
private theorem isRound_of_cell (m : Mode) {a : Binary64} (ha : Fin64 a) (hmax : val a ≤ F32.maxR)
    {v : ℝ} {n : ℕ} (ha1 : F32.g25 n < val a) (ha2 : val a < F32.g25 (n + 1))
    (hv1 : F32.g25 n < v) (hv2 : v < F32.g25 (n + 1)) : F32.IsRound m v (rndM m a) :=
  rndM_isRound m ha ((g25_nonneg n).trans_lt ha1) hmax ((g25_nonneg n).trans_lt hv1)
    (F32.roundAt_eq_of_cell m n ha1 ha2 hv1 hv2)

/-- The cell of `2^x` for a listed input, from the axiom. -/
private theorem cell_of_lookup {near : List (ℕ × ℕ)} (hax : Mathri.TMD.Exp2fCell near)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 < F32.val x) (hhi : F32.val x < 128)
    (hn : 1 / 2 ^ 26 ≤ |F32.val x|) (hni : ∀ k : ℤ, F32.val x ≠ k) {n : ℕ}
    (hl : near.lookup (ExecFloat.Binary.toNatBits x) = some n) :
    F32.g25 n < (2 : ℝ) ^ F32.val x ∧ (2 : ℝ) ^ F32.val x < F32.g25 (n + 1) := by
  have h := hax x hx hlo hhi hn hni
  rw [hl] at h
  exact h

/-- **The kernel path**: for `2^-26 ≤ |x|` and `-150 ≤ x < 128`, the exceptions around the
rounded kernel give the rounding of `2^x` in `m`. -/
theorem e2CP_main {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} {E near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)}
    (h : CPOK W c1 c2 c3 c4 c5 E near hard) (hax : Mathri.TMD.Exp2fCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 ≤ F32.val x) (hhi : F32.val x < 128)
    (hn : 1 / 2 ^ 26 ≤ |F32.val x|) :
    F32.IsRound m ((2 : ℝ) ^ F32.val x)
      (e2CPExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (e2KerM m W x))) := by
  have hX0 := Mathri.Real.two_rpow_pos (F32.val x)
  have hlo' : (∀ k : ℤ, F32.val x ≠ k) → -150 < F32.val x := fun hni =>
    lt_of_le_of_ne hlo (fun e => hni (-150) (by rw [← e]; norm_num))
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rcases e2CPExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (e2KerM m W x))
    with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    have hn' : (2 : ℝ) ^ (-26 : ℤ) ≤ |F32.val x| := by
      rw [show (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 by norm_num]; exact hn
    obtain ⟨k, -, -, hkfc, hkX, hyf, hyQ, hyex⟩ := e2CPKer_spec m h.inst hx hlo hhi hn'
    set y := e2KerM m W x
    have hyX := err_total hX0 (e2CPQ_acc h.inst h.poly hkX) hyQ
    have hmax : val y ≤ F32.maxR := by
      have h45 : |val y - (2 : ℝ) ^ F32.val x| ≤ 1 / 2 ^ 45 * (2 : ℝ) ^ F32.val x :=
        hyX.trans (mul_le_mul_of_nonneg_right (by norm_num) hX0.le)
      exact (le_abs_self _).trans (e2_range45 (f32_lt_128 hx hhi) h45)
    by_cases hint : ∃ N : ℤ, F32.val x = N
    · -- an integer: `r = 0`, and the kernel's result is `T[0]·2^x = 2^x`
      obtain ⟨N, hN⟩ := hint
      have h64 : 64 * F32.val x = ((64 * N : ℤ) : ℝ) := by rw [hN]; push_cast; ring
      have hk64 : k = 64 * N := by
        rcases hkfc with e | e
        · rw [e, h64, Int.floor_intCast]
        · rw [e, h64, Int.ceil_intCast]
      have hxk : F32.val x = k / 64 := by rw [hk64, hN]; push_cast; ring
      have hQv : e2CPQ W c1 c2 c3 c4 c5 k 0 = (2 : ℝ) ^ F32.val x := by
        have hj : (k % 64).toNat = 0 := by rw [hk64]; omega
        have he : k / 64 = N := by rw [hk64]; omega
        have hT : e2TabV W 0 = 1 := by
          unfold e2TabV; rw [(of_decodes h.one).2]; norm_num
        unfold e2CPQ; rw [hj, he, hT, hN, Mathri.Real.two_rpow_int]
        simp [e2PolyR]
      have hyv : val y = (2 : ℝ) ^ F32.val x := (hyex hxk).trans hQv
      exact rndM_isRound m hyf (by rw [hyv]; exact hX0) hmax hX0 (by rw [hyv])
    · push Not at hint
      have hlt := hlo' hint
      cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none =>
        -- far from the grid: the axiom's cell holds `2^x ± 2^-49·2^x`, and with it `y`
        have hc := hax x hx hlt hhi hn hint
        rw [hl] at hc
        obtain ⟨n, h1, h2⟩ := hc
        unfold Mathri.TMD.exp2fCellB at h1 h2
        have hb : 7 / 2 ^ 52 * (2 : ℝ) ^ F32.val x < 1 / 2 ^ 49 * (2 : ℝ) ^ F32.val x :=
          mul_lt_mul_of_pos_right (by norm_num) hX0
        have hb0 : 0 < 1 / 2 ^ 49 * (2 : ℝ) ^ F32.val x := by positivity
        have hy := abs_le.1 hyX
        exact isRound_of_cell m hyf hmax (n := n) (by linarith only [h1, hy.1, hb])
          (by linarith only [h2, hy.2, hb]) (by linarith only [h1, hb0])
          (by linarith only [h2, hb0])
      | some n =>
        obtain ⟨hv1, hv2⟩ := cell_of_lookup hax hx hlt hhi hn hint hl
        by_cases hh : (hard.map Prod.fst).contains (ExecFloat.Binary.toNatBits x) = true
        · -- a hard input: its kernel result, evaluated in each mode, lies in the cell
          obtain ⟨ys, hp⟩ : ∃ ys, (ExecFloat.Binary.toNatBits x, ys) ∈ hard := by simpa using hh
          have hH := h.hardOK
          unfold cpHardOK at hH
          rw [Bool.and_eq_true] at hH
          have hys := List.all_eq_true.1 hH.2 _ hp
          simp only [hl] at hys
          have hev := List.all_eq_true.1 (h.hardEval m) _ hp
          simp only [decide_eq_true_eq, ExecFloat.Binary.ofNatBits_toNatBits] at hev
          have hc := List.all_eq_true.1 hys m (mem_allModes m)
          rw [← hev] at hc
          obtain ⟨-, apos, a1, a2, alo, ahi, -⟩ := cpInCellM_spec hc
          exact rndM_isRound m hyf apos hmax hX0
            ((F32.roundAt_cell_closed m n a1 a2 alo ahi).trans (F32.roundAt_cell m n hv1 hv2).symm)
        · have hskip : (hard.map Prod.fst ++ E.map Prod.fst).contains
              (ExecFloat.Binary.toNatBits x) = false := by
            rw [List.contains_append, Bool.eq_false_iff.2 hh, Bool.false_or, Bool.eq_false_iff]
            intro hc
            obtain ⟨b, hb⟩ : ∃ b, (ExecFloat.Binary.toNatBits x, b) ∈ E := by simpa using hc
            exact hnone _ hb rfl
          have hc := cpNearOK_spec h.nearOK (mem_of_lookup hl) hskip hkfc hyQ
          exact isRound_of_cell m hyf hmax hc.1 hc.2 hv1 hv2
  · -- an exception: its binary64 lies in the cell of `2^x`
    rw [hres]
    have hE := h.excOK
    unfold cpExcOK at hE
    rw [List.all_eq_true] at hE
    have hp := hE p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hp32, hpni⟩, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32] at this
    rw [← hpx] at hpni hpc
    have hni := cpNonInt_spec hpni
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc
      obtain ⟨zf, z1, z2, zmax⟩ := cpInCell_spec hpc
      obtain ⟨hv1, hv2⟩ := cell_of_lookup hax hx (hlo' hni) hhi hn hni hl
      exact isRound_of_cell m zf zmax z1 z2 hv1 hv2

/-! ## The shell -/

/-- `x ≥ 128`: `rnd(2^200)` overflows in the mode `m` as `2^x` does. -/
theorem e2CP_big (m : Mode) {v : ℝ} (hv : 2 ^ 128 ≤ v) :
    F32.IsRound m v (rndM m (f64w wCPBig)) := by
  have hg : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) m = 2 ^ 128 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) m
  have hr : (2 : ℝ) ^ 128 ≤ Model.roundAt F32.fmt v m := hg ▸ Model.roundAt_mono F32.fmt hv m
  have hmax : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := 16777215 * 2 ^ 104) (by decide +kernel)
  have hM : F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) = F32.maxR := by
    rw [hMv, F32.maxR, F32.posMax_eq]; push_cast; norm_num
  unfold F32.IsRound
  rw [ite_eq_right (by rw [abs_of_pos (by linarith only [hr])]; linarith only [hr, hmax]),
    ite_eq_left (by linarith only [hr])]
  split_ifs with hm
  · have hD : rndM m (f64w wCPBig) = ExecFloat.Binary.ofNatBits 0x7f7fffff := by
      rcases hm with rfl | rfl <;> float_decide [rndM, f64w, wCPBig]
    rw [hD]; exact ⟨hMf, hM⟩
  · cases m <;> first | exact (hm (by decide)).elim | float_decide [rndM, f64w, wCPBig, F32.pinf]

/-- `x < -150`: `2^x` and `2^-200` lie in the cell `(0, 2^-150)`. -/
theorem e2CP_under (m : Mode) {v : ℝ} (hv0 : 0 < v) (hv : v < 2 ^ (-150 : ℤ)) :
    F32.IsRound m v (rndM m (f64w wCPTiny)) := by
  obtain ⟨hf, hval⟩ := of_decodes (w := wCPTiny) (q := 1 / 2 ^ 200) (by decide +kernel)
  have g0 : F32.g25 0 = 0 := by unfold F32.g25; norm_num
  have g1 : F32.g25 1 = 2 ^ (-150 : ℤ) := by unfold F32.g25; norm_num
  have hv' : val (f64w wCPTiny) = 1 / 2 ^ 200 := by rw [hval]; push_cast; ring
  exact isRound_of_cell m hf (by rw [hv', F32.maxR, F32.posMax_eq]; norm_num) (n := 0)
    (by rw [g0, hv']; positivity) (by rw [zero_add, g1, hv']; norm_num)
    (by rw [g0]; exact hv0) (by rw [zero_add, g1]; exact hv)

/-- **Every finite input**: the program's result in the mode `m` is the rounding of `2^x` in `m`. -/
theorem e2CPF_isRound {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} {E near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)}
    (h : CPOK W c1 c2 c3 c4 c5 E near hard) (hax : Mathri.TMD.Exp2fCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) :
    F32.IsRound m ((2 : ℝ) ^ F32.val x) (e2CPF m W E x) := by
  have hw := F32.bits32_lt x
  have hc := F32.word_cmp32 hx (c := 0x32800000) (by norm_num)
  have hcv : F32.wordAbs32 0x32800000 = 1 / 2 ^ 26 := by unfold F32.wordAbs32; norm_num
  rw [hcv] at hc
  have hnear : (BitVec.ofNat 32 wCPNear).toNat = 0x32800000 := rfl
  have hfin := e2_finlt hx
  rw [F32.word_abs_toNat _ hw] at hfin
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := F32.of_decodes (w := wM150) (q := -150) (by decide +kernel)
  push_cast at hLv
  unfold e2CPF
  dsimp only
  rw [F32.word_abs_toNat _ hw, hnear]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32800000
  · rw [ite_eq_left hs]; exact e2CP_tiny m hx (hc.1 hs)
  · rw [ite_eq_right hs, ite_eq_left hfin]
    have hn : 1 / 2 ^ 26 ≤ |F32.val x| := by
      rcases Nat.lt_or_ge 0x32800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
      · exact (hc.2.2 h').le
      · exact (hc.2.1 (by omega)).ge
    by_cases h1 : F32.val x < 128
    · rw [ite_eq_left ((F32.lt_iff hx hHf).2 (by rw [hHv]; exact h1))]
      by_cases h2 : F32.val x < -150
      · rw [ite_eq_left ((F32.lt_iff hx hLf).2 (by rw [hLv]; exact h2))]
        refine e2CP_under m (Mathri.Real.two_rpow_pos _) ?_
        rw [← Mathri.Real.two_rpow_int]
        exact Mathri.Real.two_rpow_lt (by push_cast; exact h2)
      · rw [ite_eq_right (fun h' => h2 (by have := (F32.lt_iff hx hLf).1 h'; rwa [hLv] at this))]
        exact e2CP_main h hax m hx (not_lt.1 h2) h1 hn
    · rw [ite_eq_right (fun h' => h1 (by have := (F32.lt_iff hx hHf).1 h'; rwa [hHv] at this))]
      refine e2CP_big m ?_
      have e : (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ ((128 : ℤ) : ℝ) := by
        rw [Mathri.Real.two_rpow_int]; norm_num
      rw [e]
      exact Mathri.Real.two_rpow_le (by push_cast; exact not_lt.1 h1)

/-- The non-finite inputs: NaN to NaN, `+∞` to `+∞`, `-∞` to `+0`. -/
theorem e2CPF_special (m : Mode) (W : E2Words) (E : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (e2CPF m W E x) = true) ∧
    e2CPF m W E inf32 = inf32 ∧ e2CPF m W E ninf32 = zero32 := by
  have hnear : (BitVec.ofNat 32 wCPNear).toNat = 0x32800000 := rfl
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold e2CPF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hnear, hinf]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold e2CPF inf32; simp +decide only [ite_true, ite_false]
  · unfold e2CPF ninf32 zero32; simp +decide only [ite_true, ite_false]

/-- **`mathri_exp2f_cr` in every mode**, from the checks and the axiom's statement. -/
theorem e2CPFn_spec {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} {E near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)}
    (h : CPOK W c1 c2 c3 c4 c5 E near hard) (hax : Mathri.TMD.Exp2fCell near) {H : ExHash}
    (hH : cpHashOK H E = true) (name : String) (m : Mode) :
    Exp2Spec32RM m ((e2CPFn W E H name).runM m) := by
  rw [show (e2CPFn W E H name).runM m = e2CPF m W E from funext (e2CPFn_runM m W hH name)]
  exact ⟨fun x hx => e2CPF_isRound h hax m hx, e2CPF_special m W E⟩

end Mathri.Exp2
