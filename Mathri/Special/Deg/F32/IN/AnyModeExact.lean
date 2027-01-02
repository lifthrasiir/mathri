/-
For `Mathri.Special.Deg.F32.IN.AnyMode` and `AnyModeFma`: what `mathri_{sin,cos,tan}df_in_any` return
where the cut of the kernel value does not decide, in every rounding mode.

Tiny `x` (`sind`, `tand`, `|x| < 2^-113`, `tinyIR`): from 58 words up, the ends around the binary64 product
`x·π/180` (`Mathri.F32.tailIR`, by the axiom of the round-to-nearest program); below, where `|f(x)| < 2^-149`,
`[0, 2^-149]` with the sign of `x`.

The rational values (`exactIR`), with `a = |x|` wrapped below `2^39`, reduced by 360 and then by 90 with
`rintd`, which rounds to nearest in every mode:

                    a = 90 j            the result, from j modulo 4: zeros, ±1, infinities as NaN
    a = U k             U = 30 (`sind`), 60 (`cosd`), 45 (`tand`): ±1/2 or ±1, as the kernel value is near

Poles of `tand` stay NaN: the other program raises divide-by-zero.
-/
module

public import Mathri.Special.Deg.Promise
public import Mathri.Special.Deg.F32.Fn
public import Mathri.Special.Deg.F32.Spec
public import Mathri.Special.Deg.F32.IN.Fn
public import Mathri.Special.Deg.F32.CR.TMD
public import Mathri.F32.Ends
public import Mathri.Special.F32.CutTry
public import Mathri.F32.Ovf
public import Mathri.IR.PrimNear
public import Mathri.IR.Rename
import Mathri.Special.Deg.F32.IN.Spec
import Mathri.Special.Deg.F32.P0.Any
import Mathri.F32.EndsM
import Mathri.IR.RenameMode
import Mathri.F32.CellIn
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.EndsX
import Mathri.F64.Mode
import Mathri.F64.Rint
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.EndsZ

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Deg.F32.IN.AnyMode

open Mathri.IR Mathri.IR.Prim Mathri.Pi Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Deg
open Mathri.F32 (NaNOr nanEnds nanEndsIR tailFM tailIR endsWIR)

/-! ## The promise at one input -/

/-- The clauses of `DegSpec32In fn` at the finite `x`, for the ends `p`. -/
def DegAt (fn : PiFn) (x : Binary32) (p : Binary32 × Binary32) : Prop :=
  match fn with
  | .sin => (∀ n : ℤ, F32.val x ≠ 180 * n) → F32.EnclX p.1 p.2 (Real.sin (Real.pi * (F32.val x / 180)))
  | .cos => (∀ n : ℤ, F32.val x ≠ 180 * n + 90) →
      F32.EnclX p.1 p.2 (Real.cos (Real.pi * (F32.val x / 180)))
  | .tan => (∀ n : ℤ, F32.val x ≠ 90 * n) → F32.EnclX p.1 p.2 (Real.tan (Real.pi * (F32.val x / 180)))

/-- What the promise says at the special points of `x`. -/
def SpecialAt (fn : PiFn) (x : Binary32) (p : Binary32 × Binary32) : Prop :=
  match fn with
  | .sin => ∀ n : ℤ, F32.val x = 180 * n →
      ExecFloat.Binary.toNatBits p.1 = zeroOf32 x ∧ ExecFloat.Binary.toNatBits p.2 = zeroOf32 x
  | .cos => ∀ n : ℤ, F32.val x = 180 * n + 90 →
      ExecFloat.Binary.toNatBits p.1 = 0 ∧ ExecFloat.Binary.toNatBits p.2 = 0
  | .tan =>
    (∀ n : ℤ, F32.val x = 180 * n →
      ExecFloat.Binary.toNatBits p.1 =
          (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits p.2 =
          (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31) ∧
    (∀ n : ℤ, F32.val x = 180 * n + 90 →
      ExecFloat.Binary.toNatBits p.1 = 0x7f800000 + n.natAbs % 2 * 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits p.2 = 0x7f800000 + n.natAbs % 2 * 2 ^ 31)

/-- What a program for `Mathri.TryIn` returns at `x`: NaN, or ends the promise allows at a finite `x`. -/
def OkAt (fn : PiFn) (x : Binary32) (p : Binary32 × Binary32) : Prop :=
  ExecFloat.Binary.isNaN p.1 = true ∨ (F32.Fin32 x ∧ DegAt fn x p ∧ SpecialAt fn x p)

theorem degDom_iff (fn : PiFn) (X : ℝ) : degDom fn X ↔ ¬ difSpecial fn X := by
  cases fn <;> exact not_exists.symm

theorem okAt_of_nanOr {fn : PiFn} {x : Binary32} {p : Binary32 × Binary32}
    (h : NaNOr (degDom fn) (degR fn) x p) : OkAt fn x p := by
  rcases h with h | ⟨hx, hd, he⟩
  · exact .inl h
  refine .inr ⟨hx, ?_, ?_⟩
  · cases fn <;> exact fun _ => he
  · cases fn with
    | sin => exact fun n hn => absurd hn (hd n)
    | cos => exact fun n hn => absurd hn (hd n)
    | tan =>
      refine ⟨fun n hn => absurd ?_ ((degDom_iff _ _).1 hd), fun n hn => absurd ?_ ((degDom_iff _ _).1 hd)⟩
      · exact ⟨2 * n, by rw [hn]; push_cast; ring⟩
      · exact ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩

private theorem nan_ok (fn : PiFn) (x : Binary32) : OkAt fn x nanEnds := .inl F32.nanEnds_nan

/-! ## Tiny arguments -/

/-- `π/180`. -/
def wRad : Nat := 0x3f91df46a2529d39

/-- `sind` and `tand` below `2^-113`, in the context `[ux, x]`. -/
def tinyIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (.isub (v# 0) (.word 58#32)) (.word 0x06ffffc6#32))
    (.note (.rem "Tiny: f(x) is x*pi/180, within the error the ends allow.") <|
      .let_ "v" (.mul64 (.ext (v# 2)) (.f64 wRad)) tailIR)
    (.ite (.ult (v# 0) (.word 58#32))
      (.ite (.eq (v# 0) (.word 0#32)) (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (v# 1)) .tnil))
        (.note (.rem "|f(x)| is below 2^-149.") <|
          .ite (.ult (v# 1) (.word 0x80000000#32)) (endsWIR 0#32 1#32)
            (endsWIR 0x80000001#32 0x80000000#32)))
      nanEndsIR))

noncomputable def tinyF (m : Mode) (x : Binary32) : Binary32 × Binary32 :=
  let ux := F32.wordOf x
  let ax := ux &&& 0x7fffffff#32
  if (ax - 58#32).toNat < (0x06ffffc6#32).toNat then
    ((tailFM m (mul64M m (extM m x) (f64w wRad))).1, (tailFM m (mul64M m (extM m x) (f64w wRad))).2.1)
  else if ax.toNat < (58#32).toNat then
    if ax = 0#32 then (ExecFloat.Binary.ofNatBits ux.toNat, ExecFloat.Binary.ofNatBits ux.toNat)
    else ((dgTinyF ux).1, (dgTinyF ux).2.1)
  else nanEnds

theorem tinyIR_evalM (m : Mode) (x : Binary32) :
    tinyIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (F32.wordOf x) (.cons x .nil)) =
      ((tinyF m x).1, (tinyF m x).2, ()) := by
  unfold tinyIR tinyF dgTinyF
  simp only [F32.endsWIR, Exp.evalM, Env.get, decide_eq_true_eq, F32.tailIR_evalM, F32.nanEndsIR_evalM]
  split_ifs <;> rfl

private theorem lookup_none (l : List (ℕ × ℕ × ℕ)) {n : ℕ} (hn : n < 0x07000000)
    (hl : l.all (fun e => decide (0x07000000 ≤ e.1)) = true) : l.lookup n = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨k, v⟩ := e
    have : (n == k) = false := by
      rw [beq_eq_false_iff_ne]; dsimp only at hl; omega
    rw [List.lookup_cons, this]
    exact ih hl.2

/-- No binary32 lies within `difB` of `f` at a tiny positive argument. -/
private theorem tiny_gap {fn : PiFn} (hc : fn ≠ .cos) {a : Binary32} (ha : F32.Fin32 a)
    (h0 : 0 < F32.val a) (h1 : F32.val a < 1 / 2 ^ 113) (hw : ExecFloat.Binary.toNatBits a < 0x07000000)
    {y : Binary32} (hy : F32.Fin32 y) :
    difB fn (F32.val a / 180) < |F32.val y - pifR fn (F32.val a / 180)| := by
  have hne : ¬ difExactPt fn (F32.val a) := by
    have no : ∀ c : ℝ, ∀ n : ℤ, 1 ≤ c → F32.val a ≠ c * n := by
      intro c n hc1 e
      have hn : (0 : ℝ) < n := by
        have : 0 < c * (n : ℝ) := e ▸ h0
        exact (mul_pos_iff_of_pos_left (by linarith only [hc1])).1 this
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 0 < n by exact_mod_cast hn)
      have := mul_le_mul hc1 this (by norm_num) (by linarith only [hc1])
      linarith only [this, e, h1]
    cases fn with
    | cos => exact absurd rfl hc
    | tan => rintro ⟨n, e⟩; exact no 45 n (by norm_num) e
    | sin =>
      rintro ⟨n, e | e | e⟩
      · exact no 90 n (by norm_num) e
      all_goals
        have : (0 : ℝ) ≤ n := by
          by_contra hn
          have : (n : ℤ) ≤ -1 := by
            have : n < 0 := by exact_mod_cast not_le.1 hn
            omega
          have : (n : ℝ) ≤ -1 := by exact_mod_cast this
          linarith only [this, e, h0]
        linarith only [this, e, h1]
  have key : ∀ hard : List (ℕ × ℕ × ℕ), DifInTMD fn hard →
      hard.all (fun e => decide (0x07000000 ≤ e.1)) = true →
      difB fn (F32.val a / 180) < |F32.val y - pifR fn (F32.val a / 180)| := by
    intro hard h hl
    have h := h a ha h0 (h1.trans (by norm_num)) hne (fun e => absurd e hc)
    rw [lookup_none hard hw hl] at h
    exact h y hy
  cases fn with
  | cos => exact absurd rfl hc
  | sin => exact key _ sindf_in_tmd (by decide)
  | tan => exact key _ tandf_in_tmd (by decide)

private theorem rad_near : Fin64 (f64w wRad) ∧ |val (f64w wRad) - Real.pi / 180| ≤
    1 / 2 ^ 53 * (Real.pi / 180) := by
  obtain ⟨f, e⟩ := of_decodes (w := wRad) (q := 5030569068109113 / 288230376151711744) (by decide +kernel)
  push_cast at e
  refine ⟨f, ?_⟩
  change |val (ExecFloat.Binary.ofNatBits wRad : Binary64) - _| ≤ _
  rw [e, abs_le]
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  constructor
  · linarith only [p1, p2]
  · linarith only [p1, p2]

/-- The difference of `difB` from the error of the product. -/
private theorem tiny_err {fn : PiFn} (hc : fn ≠ .cos) {X v : ℝ} (h0 : 1 / 2 ^ 150 ≤ |X|)
    (h1 : |X| ≤ 1 / 2 ^ 113) (hv : |v - X * (Real.pi / 180)| ≤ 3 / 2 ^ 52 * |X * (Real.pi / 180)|) :
    |v - pifR fn (X / 180)| ≤ difB fn (|X| / 180) ∧
      (0 < X → 0 < pifR fn (X / 180)) ∧ (X < 0 → pifR fn (X / 180) < 0) ∧
      True := by
  have hp := Real.pi_pos
  have ha0 : (0 : ℝ) < |X| := lt_of_lt_of_le (by positivity) h0
  obtain ⟨t1, t2⟩ := tiny_fn hc (A := |X| / 180) (by positivity) (by linarith only [h1])
  set g := pifR fn (|X| / 180) with hg
  set t := Real.pi * (|X| / 180) with ht
  have t0 : 0 < t := by positivity
  have hXt : |X * (Real.pi / 180)| = t := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 180), ht]; ring
  have g0 : 0 < g := lt_of_lt_of_le (by linarith only [t0]) t1
  have hsign : pifR fn (X / 180) = if X < 0 then -g else g := by
    rw [pifR_sign]
    by_cases h : X < 0
    · rw [ite_eq_left ⟨hc, h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun c => h c.2), ite_eq_right h]
  have herr : |v - pifR fn (X / 180)| ≤ 1 / 2 ^ 50 * g := by
    have hXe : |X * (Real.pi / 180) - pifR fn (X / 180)| = |t - g| := by
      rw [hsign]
      split_ifs with h
      · rw [abs_of_neg h] at ht
        rw [show X * (Real.pi / 180) - -g = -(t - g) by rw [ht]; ring, abs_neg]
      · rw [abs_of_nonneg (not_lt.1 h)] at ht
        rw [show X * (Real.pi / 180) - g = t - g by rw [ht]; ring]
    have htg : |t - g| ≤ 1 / 2 ^ 100 * t := by
      rw [abs_le]
      constructor <;> linarith only [t1, t2]
    have h2 := abs_sub_le v (X * (Real.pi / 180)) (pifR fn (X / 180))
    rw [hXe] at h2
    rw [hXt] at hv
    linarith only [h2, hv, htg, t1, t0]
  refine ⟨herr.trans ?_, fun h => ?_, fun h => ?_, trivial⟩
  · cases fn with
    | cos => exact absurd rfl hc
    | sin =>
      change _ ≤ 25 / 2 ^ 54 * |Real.sin (Real.pi * (|X| / 180))| + 1 / 2 ^ 189
      change g = Real.sin (Real.pi * (|X| / 180)) at hg
      rw [← hg, abs_of_pos g0]
      linarith only [g0]
    | tan =>
      change _ ≤ 1 / 2 ^ 48 * |Real.tan (Real.pi * (|X| / 180))| +
        2 * (1 / 2 ^ 189 * (1 + |Real.tan (Real.pi * (|X| / 180))|) / |Real.cos (Real.pi * (|X| / 180))|)
      change g = Real.tan (Real.pi * (|X| / 180)) at hg
      rw [← hg, abs_of_pos g0]
      have : 0 ≤ 2 * (1 / 2 ^ 189 * (1 + g) / |Real.cos (Real.pi * (|X| / 180))|) := by positivity
      linarith only [g0, this]
  · rw [hsign, ite_eq_right (not_lt.2 h.le)]; exact g0
  · rw [hsign, ite_eq_left h]; exact neg_neg_of_pos g0

/-- The ends of the product at a tiny `x` of at least 58 words. -/
private theorem tail_tiny (m : Mode) {fn : PiFn} (hc : fn ≠ .cos) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 58 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x07000000) :
    |F32.val x| < 1 / 2 ^ 113 ∧ 58 / 2 ^ 149 ≤ |F32.val x| ∧
      F32.EnclX (tailFM m (mul64M m (extM m x) (f64w wRad))).1
        (tailFM m (mul64M m (extM m x) (f64w wRad))).2.1 (pifR fn (F32.val x / 180)) := by
  set a := ExecFloat.Binary.abs x with ha
  have fa : F32.Fin32 a := F32.abs_fin hx
  have hav : F32.val a = |F32.val x| := F32.val_abs hx
  have hwa : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.toNatBits_abs32 x
  have hX0 : 58 / 2 ^ 149 ≤ |F32.val x| := by
    have h58 := F32.val_of_word_sub (ExecFloat.Binary.ofNatBits 58 : Binary32) (by
      rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by decide)]; norm_num)
    rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by decide)] at h58
    norm_num at h58
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits a) (2 ^ 23) with h | h
    · have := F32.val_of_word_sub a (by omega)
      rw [ite_eq_right (by omega), one_mul, Nat.mod_eq_of_lt h,
        show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num, hav] at this
      rw [this]
      have : (58 : ℝ) ≤ ExecFloat.Binary.toNatBits a := by exact_mod_cast (hwa ▸ hlo)
      linarith only [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 149)]
    · obtain ⟨-, c2, c3⟩ := F32.word_cmp32 fa (c := 2 ^ 23) le_rfl
      rw [Nat.mod_eq_of_lt (by omega), hav, abs_abs] at c2 c3
      have e : F32.wordAbs32 (2 ^ 23) = 1 / 2 ^ 126 := by unfold F32.wordAbs32; norm_num
      rw [e] at c2 c3
      have : (58 : ℝ) / 2 ^ 149 ≤ 1 / 2 ^ 126 := by norm_num
      rcases h.eq_or_lt with h | h
      · rw [c2 h.symm]; exact this
      · exact this.trans (c3 h).le
  have hX1 : |F32.val x| < 1 / 2 ^ 113 := by
    obtain ⟨c1, -, -⟩ := F32.word_cmp32 fa (c := 0x07000000) (by norm_num)
    rw [Nat.mod_eq_of_lt (by omega), hav, abs_abs] at c1
    have e : F32.wordAbs32 0x07000000 = 1 / 2 ^ 113 := by unfold F32.wordAbs32; norm_num
    rw [e] at c1
    exact c1 (hwa ▸ hhi)
  refine ⟨hX1, hX0, ?_⟩
  set X := F32.val x with hX
  obtain ⟨fe, ee⟩ := extM_spec m hx
  rw [← hX] at ee
  obtain ⟨fk, ek⟩ := rad_near
  set k := val (f64w wRad) with hk
  have hp := Real.pi_pos
  have hp4 := Real.pi_le_four
  have hp3 := Real.pi_gt_three
  set P := Real.pi / 180 with hP
  have P0 : 0 < P := by positivity
  have hk1 : |k| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub k P
    rw [abs_of_pos P0] at this
    linarith only [this, ek, hP, hp4]
  have hXk : |X * k| ≤ 1 := by
    rw [abs_mul]
    have := mul_le_mul hX1.le hk1 (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num)
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨fv, ev⟩ := mulM_err m fe fk (by rw [ee]; exact hXk.trans big)
  rw [ee] at ev
  change Fin64 (mul64M m (extM m x) (f64w wRad)) at fv
  change |val (mul64M m (extM m x) (f64w wRad)) - X * k| ≤ _ at ev
  set v := mul64M m (extM m x) (f64w wRad) with hvd
  rw [← hk] at ev
  have hXP : |X * P| = |X| * P := by rw [abs_mul, abs_of_pos P0]
  have hXPlo : 1 / 2 ^ 150 ≤ |X| * P := by
    have h3 : 1 / 60 ≤ P := by rw [hP]; linarith only [hp3]
    have := mul_le_mul hX0 h3 (by norm_num) (abs_nonneg _)
    exact le_trans (by norm_num) this
  have hXkP : |X * k - X * P| ≤ 1 / 2 ^ 53 * (|X| * P) := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left ek (abs_nonneg _)).trans_eq (by ring)
  have hη : 2 * η ≤ 1 / 2 ^ 600 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 600 = 2 * 2 ^ (-601 : ℤ) by norm_num]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by norm_num)
  have hvP : |val v - X * P| ≤ 3 / 2 ^ 52 * |X * P| := by
    have u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
    rw [u2] at ev
    have h1 : |X * k| ≤ 2 * (|X| * P) := by
      have := abs_sub_abs_le_abs_sub (X * k) (X * P)
      rw [hXP] at this
      linarith only [this, hXkP, mul_nonneg (abs_nonneg X) P0.le]
    have h2 := abs_sub_le (val v) (X * k) (X * P)
    rw [hXP]
    linarith only [h2, ev, hXkP, h1, hη, hXPlo]
  have h150 : 1 / 2 ^ 150 ≤ |X| := le_trans (by norm_num) hX0
  obtain ⟨hb, spos, sneg, -⟩ := tiny_err hc h150 hX1.le hvP
  have hvlo : (2 : ℝ) ^ (-149 : ℤ) ≤ |val v| := by
    rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num]
    have h1 := abs_sub_abs_le_abs_sub (X * P) (val v)
    rw [abs_sub_comm] at h1
    have h2 : 101 / 100 / 2 ^ 149 ≤ |X| * P := by
      have h3 : 314 / 100 / 180 ≤ P := by
        rw [hP]; linarith only [Real.pi_gt_d2]
      have := mul_le_mul hX0 h3 (by norm_num) (abs_nonneg _)
      exact le_trans (by norm_num) this
    rw [hXP] at h1 hvP
    linarith only [h1, hvP, h2]
  have hvmax : |val v| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    have h1 := abs_sub_abs_le_abs_sub (val v) (X * P)
    have h2 : |X * P| ≤ 1 := by
      rw [hXP]
      have := mul_le_mul hX1.le (show P ≤ 1 by rw [hP]; linarith only [hp4]) P0.le (by norm_num)
      exact this.trans (by norm_num)
    have h3 : (2 : ℝ) ≤ (Model.posMaxFinite F32.fmt).toReal := by
      rw [F32.posMax_eq]; norm_num
    linarith only [h1, h2, h3, hvP]
  obtain ⟨hcf, hcv⟩ := F32.rndM_roundAt m fv hvmax
  -- the rounded value does not vanish
  have h0 : F32.val (rndM m v) ≠ 0 := by
    obtain ⟨Pf, Pv⟩ := F32.of_decodes (w := 1) (q := 1 / 2 ^ 149) (by decide +kernel)
    have hP1 : F32.val (ExecFloat.Binary.ofNatBits 1 : Binary32) = 1 / 2 ^ 149 := by
      rw [Pv]; push_cast; norm_num
    have gP := (F32.onGrid_iff _).2 (F32.onGrid_val Pf)
    have gN := (F32.onGrid_iff _).2 (F32.onGrid_val (F32.neg_fin Pf))
    rw [hP1] at gP
    rw [F32.val_neg Pf, hP1] at gN
    rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at hvlo
    have p0 : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
    rw [hcv]
    rcases le_abs.1 hvlo with h | h
    · have := Model.roundAt_mono F32.fmt h m
      rw [Model.roundAt_of_genericFormat F32.fmt gP m] at this
      exact (lt_of_lt_of_le p0 this).ne'
    · have := Model.roundAt_mono F32.fmt (show val v ≤ -(1 / 2 ^ 149) by linarith only [h]) m
      rw [Model.roundAt_of_genericFormat F32.fmt gN m] at this
      exact (lt_of_le_of_lt this (neg_neg_of_pos p0)).ne
  have hr : |val v - F32.val (rndM m v)| ≤ 2 ^ (1023 : ℤ) := by
    have h1 : |F32.val (rndM m v)| ≤ 2 ^ 128 := by
      have := F32.abs_val_le_posMax hcf
      exact this.trans (by rw [F32.posMax_eq]; norm_num)
    have h2 : |val v| ≤ 2 ^ 128 := hvmax.trans (by rw [F32.posMax_eq]; norm_num)
    refine (abs_sub _ _).trans ((add_le_add h2 h1).trans ?_)
    refine le_trans (by norm_num : (2 : ℝ) ^ 128 + 2 ^ 128 ≤ 2 ^ (200 : ℤ)) ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine F32.tailM_enclX m fv hcf hcv (.inr h0) hb hr (fun y hy => ?_)
  -- the gap at `|x|`, and by parity at `x`
  have hap : 0 < F32.val a := by rw [hav]; exact lt_of_lt_of_le (by positivity) h150
  have haw : ExecFloat.Binary.toNatBits a < 0x07000000 := hwa ▸ hhi
  have hf : pifR fn (X / 180) = if X < 0 then -pifR fn (|X| / 180) else pifR fn (|X| / 180) := by
    rw [pifR_sign]
    by_cases h : X < 0
    · rw [ite_eq_left ⟨hc, h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun c => h c.2), ite_eq_right h]
  rw [hf]
  split_ifs with h
  · have := tiny_gap hc fa hap (hav ▸ hX1) haw (F32.neg_fin hy)
    rw [hav, F32.val_neg hy] at this
    rwa [sub_neg_eq_add, show F32.val y + pifR fn (|X| / 180) = -(-F32.val y - pifR fn (|X| / 180)) by ring,
      abs_neg]
  · have := tiny_gap hc fa hap (hav ▸ hX1) haw hy
    rwa [hav] at this

private theorem ne_mul_of_lt {X c : ℝ} (hne : X ≠ 0) (hc : 1 ≤ c) (h : |X| < c) (n : ℤ) : X ≠ c * n := by
  intro e
  have hn : n ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero, mul_zero] at e; exact hne e
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hc] : (0 : ℝ) ≤ c)
  rw [e, abs_mul, abs_of_nonneg (by linarith only [hc] : (0 : ℝ) ≤ c)] at h
  linarith only [h, h2]

private theorem sign_word {w : ℕ} (h1 : w < 4294967296) (h2 : w = w / 2147483648 * 2147483648) :
    w = (w / 2147483648 + Int.natAbs 0) % 2 * 2147483648 := by
  rw [Int.natAbs_zero, Nat.add_zero, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h1)]
  exact h2

/-- `tinyF` keeps the promise. -/
theorem tinyF_ok (m : Mode) {fn : PiFn} (hc : fn ≠ .cos) (x : Binary32) : OkAt fn x (tinyF m x) := by
  have hw := F32.bits32_lt x
  have hax := F32.ax_toNat x
  have hsub : ((F32.wordOf x &&& 0x7fffffff#32) - 58#32).toNat =
      (2 ^ 32 - 58 + ExecFloat.Binary.toNatBits x % 2 ^ 31) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, hax]; rfl
  unfold tinyF
  dsimp only
  split_ifs with h1 h2 h3
  · rw [hsub, show (0x06ffffc6#32).toNat = 0x06ffffc6 from rfl] at h1
    have hlo : 58 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
    have hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x07000000 := by omega
    have hx : F32.Fin32 x := F32.fin_of_magword (hhi.trans (by norm_num))
    obtain ⟨b1, b2, e⟩ := tail_tiny m hc hx hlo hhi
    have hne : F32.val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) b2)
    refine okAt_of_nanOr (.inr ⟨hx, (degDom_iff _ _).2 (fun s => ?_), ?_⟩)
    · have key : ∀ c : ℝ, ∀ n : ℤ, 1 ≤ c → F32.val x ≠ c * n := fun c n hc1 =>
        ne_mul_of_lt hne hc1 (b1.trans_le (le_trans (by norm_num) hc1)) n
      cases fn with
      | cos => exact hc rfl
      | sin => obtain ⟨n, hn⟩ := s; exact key 180 n (by norm_num) hn
      | tan => obtain ⟨n, hn⟩ := s; exact key 90 n (by norm_num) hn
    · cases fn <;> exact e
  · -- a zero
    have h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      have := congrArg BitVec.toNat h3
      rwa [hax] at this
    have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
    have hv : F32.val x = 0 := (F32.val_word_sign x hx).2.2.2 h0
    have eb : (ExecFloat.Binary.ofNatBits (F32.wordOf x).toNat : Binary32) = x := by
      rw [F32.wordOf_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [eb]
    have hz : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits x / 2 ^ 31 * 2 ^ 31 := by omega
    refine .inr ⟨hx, ?_, ?_⟩
    · cases fn with
      | cos => exact absurd rfl hc
      | sin => exact fun c => absurd (by rw [hv]; simp) (c 0)
      | tan => exact fun c => absurd (by rw [hv]; simp) (c 0)
    · cases fn with
      | cos => exact absurd rfl hc
      | sin => exact fun _ _ => ⟨hz, hz⟩
      | tan =>
        have nz : ∀ n : ℤ, F32.val x = 180 * n → n = 0 := fun n hn => by
          rw [hv] at hn
          have : (n : ℝ) = 0 := by linarith only [hn]
          exact_mod_cast this
        refine ⟨fun n hn => ?_, fun n hn => ?_⟩
        · have e : ExecFloat.Binary.toNatBits x =
              (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31 := by
            rw [nz n hn]
            exact sign_word hw hz
          exact ⟨e, e⟩
        · rw [hv] at hn
          have h2 : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith only [hn]
          have : 2 * n + 1 = 0 := by exact_mod_cast h2
          omega
  · -- below `2^-149`
    rw [hax, show (58#32).toNat = 58 from rfl] at h2
    have h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun c =>
      h3 (BitVec.eq_of_toNat_eq (by rw [hax, c]; rfl))
    have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
    have fa := F32.abs_fin hx
    have hav := F32.val_abs hx
    have hwa : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) =
        ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.toNatBits_abs32 x
    have hval := F32.val_of_word_sub (ExecFloat.Binary.abs x) (by rw [hwa]; omega)
    rw [hwa, ite_eq_right (by omega), one_mul, Nat.mod_eq_of_lt (by omega),
      show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num, hav] at hval
    have hA0 : 0 < |F32.val x| := by
      have : (0 : ℝ) < (ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      rw [hval]; positivity
    have hA1 : |F32.val x| ≤ 57 / 2 ^ 149 := by
      have : ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) ≤ 57 := by
        exact_mod_cast (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 57)
      rw [hval]
      linarith only [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 149)]
    obtain ⟨t1, t2⟩ := tiny_fn hc (A := |F32.val x| / 180) (by positivity) (by linarith only [hA1])
    have hP : 0 < pifR fn (|F32.val x| / 180) := by
      refine lt_of_lt_of_le ?_ t1
      have := mul_pos Real.pi_pos (by positivity : 0 < |F32.val x| / 180)
      linarith only [this]
    have hU : pifR fn (|F32.val x| / 180) < 1 / 2 ^ 149 := by
      refine lt_of_le_of_lt t2 ?_
      have h3 : Real.pi * (|F32.val x| / 180) ≤ 315 / 100 * (57 / 2 ^ 149 / 180) :=
        mul_le_mul (by linarith only [Real.pi_lt_d2]) (by linarith only [hA1]) (by positivity)
          (by norm_num)
      have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 100)
      exact this.trans_lt (by norm_num)
    have hne : F32.val x ≠ 0 := abs_pos.1 hA0
    have e : (F32.wordOf x).toNat < (0x80000000#32).toNat ↔ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      rw [F32.wordOf_toNat]; rfl
    have enc : F32.EnclX (dgTinyF (F32.wordOf x)).1 (dgTinyF (F32.wordOf x)).2.1
        (pifR fn (F32.val x / 180)) := by
      obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · have hv := s1 hs
        have hf : pifR fn (F32.val x / 180) = pifR fn (|F32.val x| / 180) := by rw [abs_of_nonneg hv]
        rw [hf]
        exact dgTiny_enclX (by rw [abs_of_pos hP]; exact hP) (by rw [abs_of_pos hP]; exact hU)
          (by rw [ite_eq_left (e.2 hs)]; exact hP)
      · have hv := s2 (not_lt.1 hs)
        have hf : pifR fn (F32.val x / 180) = -pifR fn (|F32.val x| / 180) := by
          rw [pifR_sign, ite_eq_left ⟨hc, lt_of_le_of_ne hv hne⟩]
        rw [hf]
        exact dgTiny_enclX (by rw [abs_neg, abs_of_pos hP]; exact hP)
          (by rw [abs_neg, abs_of_pos hP]; exact hU)
          (by rw [ite_eq_right (fun g => absurd (e.1 g) hs)]; exact neg_neg_of_pos hP)
    have hA2 : |F32.val x| < 1 := lt_of_le_of_lt hA1 (by norm_num)
    refine okAt_of_nanOr (.inr ⟨hx, (degDom_iff _ _).2 (fun s => ?_), ?_⟩)
    · have key : ∀ c : ℝ, ∀ n : ℤ, 1 ≤ c → F32.val x ≠ c * n := fun c n hc1 =>
        ne_mul_of_lt hne hc1 (hA2.trans_le hc1) n
      cases fn with
      | cos => exact hc rfl
      | sin => obtain ⟨n, hn⟩ := s; exact key 180 n (by norm_num) hn
      | tan => obtain ⟨n, hn⟩ := s; exact key 90 n (by norm_num) hn
    · cases fn <;> exact enc
  · exact nan_ok _ _

/-! ## The reductions of the rational points -/

/-- `d - U·rint(d·c)`, with `c` near `1/U`, of `d` at variable 0. -/
def redIR {Γ : List Ty} (c U : Nat) : Exp (.f64 :: Γ) .f64 :=
  .sub64 (v# 0) (.mul64 (.prim rintd (.tcons (.mul64 (v# 0) (.f64 c)) .tnil)) (.f64 U))

noncomputable def redF (m : Mode) (c U : Nat) (X : Binary64) : Binary64 :=
  ExecFloat.Binary.sub X (mul64M m (rintdS (mul64M m X (f64w c))) (f64w U)) m

private theorem redIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (c U : Nat) (X : Binary64)
    (ρ : Env Γ) : (redIR c U).evalM m pool (.cons X ρ) = redF m c U X := rfl

/-- A reduction word: `c` within `2^-53` of `1/U`, relatively. -/
private def RedW (c U : Nat) (u : ℕ) : Prop :=
  Fin64 (f64w c) ∧ Fin64 (f64w U) ∧ val (f64w U) = u ∧
    |val (f64w c) - 1 / u| ≤ 1 / 2 ^ 53 * (1 / u) ∧ 30 ≤ u ∧ u ≤ 360

private theorem redW_of (c U u : ℕ) (qc : ℚ) (h1 : decodes c qc = true) (h2 : decodes U u = true)
    (h3 : |qc - 1 / u| ≤ 1 / 2 ^ 53 * (1 / u)) (h4 : 30 ≤ u) (h5 : u ≤ 360) : RedW c U u := by
  obtain ⟨f1, v1⟩ := of_decodes h1
  obtain ⟨f2, v2⟩ := of_decodes h2
  refine ⟨f1, f2, by rw [show val (f64w U) = ((u : ℚ) : ℝ) from v2, Rat.cast_natCast], ?_, h4, h5⟩
  have := (Rat.cast_le (K := ℝ)).2 h3
  push_cast at this
  change |val (ExecFloat.Binary.ofNatBits c : Binary64) - _| ≤ _
  rw [v1]; exact this

def c360 : Nat := 0x3f66c16c16c16c17
def c90 : Nat := 0x3f86c16c16c16c17
def d360 : Nat := 0x4076800000000000
def d90 : Nat := 0x4056800000000000

/-- `1/U` and `U` for `U = 30` (`sind`), `60` (`cosd`), `45` (`tand`). -/
def cU : PiFn → Nat
  | .sin => 0x3fa1111111111111
  | .cos => 0x3f91111111111111
  | .tan => 0x3f96c16c16c16c17

def dU : PiFn → Nat
  | .sin => 0x403e000000000000
  | .cos => 0x404e000000000000
  | .tan => 0x4046800000000000

def uU : PiFn → ℕ
  | .sin => 30
  | .cos => 60
  | .tan => 45

private theorem red360 : RedW c360 d360 360 :=
  redW_of _ _ _ (6405119470038039 / 2305843009213693952) (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num) (by norm_num)

private theorem red90 : RedW c90 d90 90 :=
  redW_of _ _ _ (6405119470038039 / 576460752303423488) (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num) (by norm_num)

private theorem redU : ∀ fn, RedW (cU fn) (dU fn) (uU fn)
  | .sin => redW_of _ _ _ (4803839602528529 / 144115188075855872) (by decide +kernel) (by decide +kernel)
      (by rw [abs_le]; constructor <;> norm_num [uU]) (by norm_num [uU]) (by norm_num [uU])
  | .cos => redW_of _ _ _ (4803839602528529 / 288230376151711744) (by decide +kernel) (by decide +kernel)
      (by rw [abs_le]; constructor <;> norm_num [uU]) (by norm_num [uU]) (by norm_num [uU])
  | .tan => redW_of _ _ _ (6405119470038039 / 288230376151711744) (by decide +kernel) (by decide +kernel)
      (by rw [abs_le]; constructor <;> norm_num [uU]) (by norm_num [uU]) (by norm_num [uU])

/-- A multiple of `2^-20` from 14 on. -/
private def Fine (v : ℝ) : Prop := 14 ≤ |v| → ∃ k : ℤ, v = k / 2 ^ 20

/-- The reduction is exact, by an integer whose low bits `rintw` gives. -/
private theorem red_step (m : Mode) {c U u : ℕ} (hr : RedW c U u) {X : Binary64} (fX : Fin64 X)
    (hX : |val X| * (1 / u) ≤ 2 ^ 39 / 360)
    (hg : Fine (val X)) :
    ∃ K : ℤ, ((rintwS (mul64M m X (f64w c))).toNat : ℤ) % 128 = K % 128 ∧ Fin64 (redF m c U X) ∧
      val (redF m c U X) = val X - K * u ∧ |val (redF m c U X)| ≤ u ∧ Fine (val (redF m c U X)) := by
  obtain ⟨fc, fU, vU, ec, u30, u360⟩ := hr
  have u30' : (30 : ℝ) ≤ u := by exact_mod_cast u30
  have u360' : (u : ℝ) ≤ 360 := by exact_mod_cast u360
  have u0 : (0 : ℝ) < u := by linarith only [u30']
  set v := val X with hv
  have big : ∀ z : ℝ, |z| ≤ 2 ^ 100 → |z| ≤ 2 ^ (1023 : ℤ) := fun z h =>
    h.trans (le_trans (by norm_num : (2 : ℝ) ^ 100 ≤ 2 ^ (100 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hη : 2 * η ≤ 1 / 2 ^ 600 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 600 = 2 * 2 ^ (-601 : ℤ) by norm_num]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by norm_num)
  set q := v * (1 / u) with hq
  have hqv : |q| = |v| * (1 / u) := by rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / u)]
  have hq1 : |q| ≤ 2 ^ 39 / 360 := hqv ▸ hX
  have hdq : |v * val (f64w c) - q| ≤ 1 / 2 ^ 53 * |q| := by
    rw [hq, ← mul_sub, abs_mul, ← hq, hqv]
    exact (mul_le_mul_of_nonneg_left ec (abs_nonneg _)).trans_eq (by ring)
  have hp : |v * val (f64w c)| ≤ 2 * |q| := by
    have := abs_sub_abs_le_abs_sub (v * val (f64w c)) q
    linarith only [this, hdq, abs_nonneg q]
  obtain ⟨fz, ez⟩ := mulM_err m fX fc (big _ (le_trans hp (le_trans
    (mul_le_mul_of_nonneg_left hq1 (by norm_num)) (by norm_num))))
  have u52 : 2 * Mathri.F64.u = 1 / 2 ^ 52 := by unfold Mathri.F64.u; norm_num
  rw [u52, ← hv] at ez
  change Fin64 (mul64M m X (f64w c)) at fz
  change |val (mul64M m X (f64w c)) - v * val (f64w c)| ≤ _ at ez
  set z := mul64M m X (f64w c) with hz
  have hzq : |val z - q| ≤ 1 / 2 ^ 50 * |q| + 2 * η := by
    have t := abs_sub_le (val z) (v * val (f64w c)) q
    linarith only [t, ez, hdq, hp, abs_nonneg q]
  have hzq' : |val z - q| ≤ 1 / 2 ^ 16 := by
    linarith only [hzq, hq1, hη]
  have hz31 : |val z| < 2147483648 := by
    have := abs_sub_abs_le_abs_sub (val z) q
    linarith only [this, hzq', hq1]
  obtain ⟨K, hK, fn, vn, hk⟩ := rint_spec fz hz31
  have hqK : |q - K| ≤ 1 / 2 + 1 / 2 ^ 16 := by
    have t := abs_sub_le q (val z) K
    rw [abs_sub_comm q (val z)] at t
    linarith only [t, hzq', hK]
  have hKZ : |K| ≤ 2 ^ 35 := by
    have : |(K : ℝ)| ≤ 2 ^ 35 := by
      have := abs_sub_abs_le_abs_sub (K : ℝ) q
      rw [abs_sub_comm] at this
      linarith only [this, hqK, hq1]
    exact_mod_cast this
  have hKu : |K * (u : ℤ)| ≤ 2 ^ 44 := by
    rw [abs_mul, Nat.abs_cast]
    have : (u : ℤ) ≤ 2 ^ 9 := by exact_mod_cast (u360.trans (by norm_num))
    exact (mul_le_mul hKZ this (by positivity) (by norm_num)).trans_eq (by norm_num)
  have eKu : (K : ℝ) * val (f64w U) = ((K * u : ℤ) : ℝ) := by rw [vU]; push_cast; ring
  have gKu : OnGrid ((K : ℝ) * val (f64w U)) := by
    have := onGrid_of_int_le (K * u) 0 (hKu.trans (by norm_num)) (by norm_num)
    rw [eKu]; simpa using this
  have hKub : |(K : ℝ) * val (f64w U)| ≤ 2 ^ 44 := by rw [eKu]; exact_mod_cast hKu
  obtain ⟨fp, ep⟩ := mulM_exact m fn fU (by rw [vn]; exact big _ (hKub.trans (by norm_num)))
    (by rw [vn]; exact gKu)
  rw [vn, vU] at ep
  have hvK : v - K * u = u * (q - K) := by rw [hq]; field_simp
  have hyb : |v - K * u| ≤ u * (1 / 2 + 1 / 2 ^ 16) := by
    rw [hvK, abs_mul, abs_of_pos u0]
    exact mul_le_mul_of_nonneg_left hqK u0.le
  have hyu : |v - K * u| ≤ u := hyb.trans (by
    have := mul_le_mul_of_nonneg_left (show (1 / 2 + 1 / 2 ^ 16 : ℝ) ≤ 1 by norm_num) u0.le
    linarith only [this])
  -- `K ≠ 0` only from `|v| ≥ 14` on
  have hbig : K ≠ 0 → 14 ≤ |v| := by
    intro hK0
    have h1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
    have h2 := abs_sub_abs_le_abs_sub (K : ℝ) q
    rw [abs_sub_comm] at h2
    have h3 : 49 / 100 ≤ |v| * (1 / u) := by rw [← hqv]; linarith only [h1, h2, hqK]
    rw [mul_one_div, le_div_iff₀ u0] at h3
    linarith only [h3, u30']
  have hfine : K ≠ 0 → ∃ k : ℤ, v - K * u = k / 2 ^ 20 := by
    intro hK0
    obtain ⟨k, hk⟩ := hg (hbig hK0)
    exact ⟨k - K * u * 2 ^ 20, by rw [hk]; push_cast; ring⟩
  have gy : OnGrid (v - K * u) := by
    by_cases hK0 : K = 0
    · rw [hK0, Int.cast_zero, zero_mul, sub_zero, hv]; exact F64.onGrid_val fX
    obtain ⟨k, hk⟩ := hfine hK0
    have hk' : |k| ≤ 2 ^ 53 := by
      have h1 : |(k : ℝ) / 2 ^ 20| ≤ 360 := hk ▸ hyu.trans u360'
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 20), div_le_iff₀ (by positivity)] at h1
      have : |(k : ℝ)| ≤ 2 ^ 53 := h1.trans (by norm_num)
      exact_mod_cast this
    have := onGrid_of_int_le k (-20) hk' (by norm_num)
    rw [hk]
    simpa [zpow_neg, div_eq_mul_inv] using this
  obtain ⟨fy, ey⟩ := subM_exact m fX fp
    (by rw [← hv, ep]; exact big _ (hyu.trans (u360'.trans (by norm_num))))
    (by rw [← hv, ep]; exact gy)
  rw [← hv, ep] at ey
  refine ⟨K, hk, fy, ey, ?_, ?_⟩
  · change |val (ExecFloat.Binary.sub X _ m)| ≤ _
    rw [ey]; exact hyu
  · change Fine (val (ExecFloat.Binary.sub X _ m))
    rw [ey]
    intro h14
    by_cases hK0 : K = 0
    · rw [hK0, Int.cast_zero, zero_mul, sub_zero] at h14 ⊢; exact hg h14
    · exact hfine hK0

/-! ## The results at the rational points -/

/-- The result at `a = 90 j`, from the low bits of `j`; NaN at a pole. -/
def zeroW (fn : PiFn) (ux j : BitVec 32) : BitVec 32 :=
  let s := (j >>> 1) <<< 31
  let sx := ux &&& 0x80000000#32
  match fn with
  | .sin => if j &&& 1#32 = 1#32 then 0x3f800000#32 ||| (s ^^^ sx) else sx
  | .cos => if j &&& 1#32 = 1#32 then 0#32 else 0x3f800000#32 ||| s
  | .tan => if j &&& 1#32 = 1#32 then 0x7fc00000#32 else s ^^^ sx

/-- `±1` or `±1/2`, the one the kernel value of word `b` is near, or NaN. -/
def halfW (b : BitVec 64) : BitVec 32 :=
  let q := b &&& 0x7fffffffffffffff#64
  let sy := (b >>> 32).setWidth 32 &&& 0x80000000#32
  if (q - 0x3fefffffc0000000#64).toNat < (0x80000000#64).toNat then 0x3f800000#32 ||| sy
  else if (q - 0x3fdfffffc0000000#64).toNat < (0x80000000#64).toNat then 0x3f000000#32 ||| sy
  else 0x7fc00000#32

/-- `zeroW`, in the context `[ux, j]`. -/
def zeroWIR {Γ : List Ty} (fn : PiFn) : Exp (.u32 :: .u32 :: Γ) .u32 :=
  .let_ "s" (.shl (.shr (v# 1) 1) 31)
  (.let_ "sx" (.and (v# 1) (.word 0x80000000#32))
  (match fn with
   | .sin => .ite (.eq (.and (v# 3) (.word 1#32)) (.word 1#32))
       (.or (.word 0x3f800000#32) (.xor (v# 1) (v# 0))) (v# 0)
   | .cos => .ite (.eq (.and (v# 3) (.word 1#32)) (.word 1#32)) (.word 0#32)
       (.or (.word 0x3f800000#32) (v# 1))
   | .tan => .ite (.eq (.and (v# 3) (.word 1#32)) (.word 1#32)) (.word 0x7fc00000#32)
       (.xor (v# 1) (v# 0))))

def halfWIR {Γ : List Ty} : Exp (.u64 :: Γ) .u32 :=
  .let_ "q" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.let_ "sy" (.and (.trunc (.shr (v# 1) 32)) (.word 0x80000000#32))
  (.ite (.ult (.isub (v# 1) (.word 0x3fefffffc0000000#64)) (.word 0x80000000#64))
    (.or (.word 0x3f800000#32) (v# 0))
    (.ite (.ult (.isub (v# 1) (.word 0x3fdfffffc0000000#64)) (.word 0x80000000#64))
      (.or (.word 0x3f000000#32) (v# 0)) (.word 0x7fc00000#32))))

private theorem zeroWIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (fn : PiFn)
    (ux j : BitVec 32) (ρ : Env Γ) :
    (zeroWIR fn).evalM m pool (.cons ux (.cons j ρ)) = zeroW fn ux j := by
  cases fn <;> simp only [zeroWIR, zeroW, Exp.evalM, Env.get, decide_eq_true_eq]

private theorem halfWIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (b : BitVec 64) (ρ : Env Γ) :
    halfWIR.evalM m pool (.cons b ρ) = halfW b := by
  simp only [halfWIR, halfW, Exp.evalM, Env.get, decide_eq_true_eq]

/-- `j` is the quotient modulo 2 for `sind` and `tand`, whose other multiples of `U` are not rational
values of this size. -/
def oddOK (fn : PiFn) (k : BitVec 32) : Bool :=
  match fn with
  | .cos => true
  | _ => k &&& 1#32 == 1#32

/-- The word of the result where the cut does not decide: the wrapped `|x|` is `d` modulo 360, `b` the
word of the kernel value. -/
noncomputable def exactW (m : Mode) (fn : PiFn) (ux : BitVec 32) (d : Binary64) (b : BitVec 64) :
    BitVec 32 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (redF m c90 d90 d)) <<< 1 = 0#64 then
    zeroW fn ux (rintwS (mul64M m d (f64w c90)))
  else if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (redF m (cU fn) (dU fn) d)) <<< 1 = 0#64 ∧
      oddOK fn (rintwS (mul64M m d (f64w (cU fn)))) = true then halfW b
  else 0x7fc00000#32

/-- The part of `exactIR` off the multiples of 90, in the context `[d, a, aw, b, y, ux, x]`. -/
def unitIR (fn : PiFn) : Exp [.f64, .f64, .u32, .u64, .f64, .u32, .f32] .u32 :=
  .let_ "z" (.mul64 (v# 0) (.f64 (cU fn)))
  (.let_ "d3" (.sub64 (v# 1) (.mul64 (.prim rintd (.tcons (v# 0) .tnil)) (.f64 (dU fn))))
  (.ite (.eq (.shl (.bits64 (v# 0)) 1) (.word 0#64))
    (match fn with
     | .cos => .let_ "" (v# 5) halfWIR
     | _ => .ite (.eq (.and (.prim rintw (.tcons (v# 1) .tnil)) (.word 1#32)) (.word 1#32))
         (.let_ "" (v# 5) halfWIR) (.word 0x7fc00000#32))
    (.word 0x7fc00000#32)))

private theorem unitIR_evalM (m : Mode) (pool : Nat → Binary32) (fn : PiFn) (d a : Binary64)
    (aw ux : BitVec 32) (b : BitVec 64) (y : Binary64) (x : Binary32) :
    (unitIR fn).evalM m pool
        (.cons d (.cons a (.cons aw (.cons b (.cons y (.cons ux (.cons x .nil))))))) =
      if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (redF m (cU fn) (dU fn) d)) <<< 1 = 0#64 ∧
          oddOK fn (rintwS (mul64M m d (f64w (cU fn)))) = true then halfW b
      else 0x7fc00000#32 := by
  have e : (unitIR fn).evalM m pool
        (.cons d (.cons a (.cons aw (.cons b (.cons y (.cons ux (.cons x .nil))))))) =
      if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (redF m (cU fn) (dU fn) d)) <<< 1 = 0#64 then
        if oddOK fn (rintwS (mul64M m d (f64w (cU fn)))) = true then halfW b else 0x7fc00000#32
      else 0x7fc00000#32 := by
    cases fn <;>
    · simp only [unitIR, oddOK, Exp.evalM, Env.get, decide_eq_true_eq, halfWIR_evalM, beq_iff_eq,
        ite_true]
      rfl
  rw [e, ite_and]

/-- `unitIR`'s context from that of `exactIR` off the multiples of 90. -/
def unitRen : Ren [.f64, .f64, .u32, .u64, .f64, .u32, .f32]
    [.f64, .f64, .f64, .f64, .f64, .u32, .u64, .f64, .u32, .f32]
  | _, .zero => .zero
  | _, .succ w => .succ (.succ (.succ (.succ w)))

/-- The result where the cut does not decide, in the context `[b, y, ux, x]`. -/
def exactIR (fn : PiFn) : Exp [.u64, .f64, .u32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "y is near a float. Rational values: a = |x| modulo 360 is exact, and so is its remainder") <|
  .note (.rem "modulo 90 or the unit below.") <|
  .let_ "r" (.let_ "aw" (.let_ "" (.and (v# 2) (.word 0x7fffffff#32)) dgWIR)
    (.let_ "a" (.ext (.ofBits (v# 0)))
    (.let_ "d" (redIR c360 d360)
    (.let_ "z" (.mul64 (v# 0) (.f64 c90))
    (.let_ "d2" (.sub64 (v# 1) (.mul64 (.prim rintd (.tcons (v# 0) .tnil)) (.f64 d90)))
    (.ite (.eq (.shl (.bits64 (v# 0)) 1) (.word 0#64))
      (.let_ "j" (.prim rintw (.tcons (v# 1) .tnil))
        (.let_ "" (v# 8) (zeroWIR fn)))
      (.let_ "" (v# 2) ((unitIR fn).rename unitRen))))))))
  (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (v# 0)) .tnil))

noncomputable def exactF (m : Mode) (fn : PiFn) (x : Binary32) (y : Binary64) : Binary32 × Binary32 :=
  let w := exactW m fn (F32.wordOf x) (redF m c360 d360 (extM m (dgB x)))
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
  (ExecFloat.Binary.ofNatBits w.toNat, ExecFloat.Binary.ofNatBits w.toNat)

theorem exactIR_evalM (m : Mode) (fn : PiFn) (x : Binary32) (y : Binary64) :
    (exactIR fn).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
          (.cons y (.cons (F32.wordOf x) (.cons x .nil)))) =
      ((exactF m fn x y).1, (exactF m fn x y).2, ()) := by
  have e : ExecFloat.Binary.ofNatBits (dgW (F32.wordOf x &&& 0x7fffffff#32)).toNat = dgB x := rfl
  have hu : ∀ (d2 z d a : Binary64) (aw ux : BitVec 32) (b : BitVec 64),
      ((unitIR fn).rename unitRen).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons d (.cons d2 (.cons z (.cons d (.cons a (.cons aw (.cons b (.cons y
          (.cons ux (.cons x .nil)))))))))) =
      (unitIR fn).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons d (.cons a (.cons aw (.cons b (.cons y (.cons ux (.cons x .nil))))))) := by
    intro d2 z d a aw ux b
    refine Exp.rename_evalM m _ (unitIR fn) unitRen _ _ (fun v => ?_)
    rcases v with _ | w <;> rfl
  unfold exactIR exactF exactW
  simp only [Exp.evalM, Env.get, Mathri.Special.Deg.F32.P0.Any.wIR_evalM, e, redIR_evalM,
    zeroWIR_evalM, hu, unitIR_evalM, decide_eq_true_eq]
  rfl

/-! ## The proof of the rational points -/

/-- The words of `±1` and `±1/2`. -/
private def pmW (neg half : Bool) : Nat :=
  match neg, half with
  | false, false => 0x3f800000
  | true, false => 0xbf800000
  | false, true => 0x3f000000
  | true, true => 0xbf000000

/-- A result at a rational value: `[v, v]` with `v` the value. -/
private theorem pm_spec (neg half : Bool) :
    F32.EnclX (ExecFloat.Binary.ofNatBits (pmW neg half)) (ExecFloat.Binary.ofNatBits (pmW neg half))
      ((if neg then -1 else 1) * (if half then 1 / 2 else 1)) := by
  have key : ∀ (w : ℕ) (q : ℚ), F32.decodes w q = true →
      F32.EnclX (ExecFloat.Binary.ofNatBits w) (ExecFloat.Binary.ofNatBits w) (q : ℝ) := by
    intro w q h
    obtain ⟨f, v⟩ := F32.of_decodes h
    rw [← v]; exact F32.enclX_self f
  cases neg <;> cases half
  · have := key (pmW false false) 1 (by decide +kernel)
    simpa using this
  · have := key (pmW false true) (1 / 2) (by decide +kernel)
    simpa using this
  · have := key (pmW true false) (-1) (by decide +kernel)
    simpa using this
  · have := key (pmW true true) (-1 / 2) (by decide +kernel)
    have e : ((-1 / 2 : ℚ) : ℝ) = -1 * (1 / 2) := by push_cast; ring
    rw [e] at this
    simpa using this

private theorem neg_one_zpow_mod (k : ℤ) (j : ℕ) (h : k % 2 = (j : ℤ) % 2) :
    (-1 : ℝ) ^ k = if j % 2 = 0 then 1 else -1 := by
  rw [neg_one_zpow_eq_ite]
  exact if_congr (by rw [Int.even_iff]; omega) rfl rfl

/-- **At `|x| = 90 J`**, from `j ≡ J` modulo 4. -/
private theorem zero_ok (fn : PiFn) {x : Binary32} (hx : F32.Fin32 x) {J : ℤ} (hJ : |F32.val x| = 90 * J)
    {j : BitVec 32} (hj : (j.toNat : ℤ) % 4 = J % 4) :
    OkAt fn x (ExecFloat.Binary.ofNatBits (zeroW fn (F32.wordOf x) j).toNat,
      ExecFloat.Binary.ofNatBits (zeroW fn (F32.wordOf x) j).toNat) := by
  have hw := F32.bits32_lt x
  set w := ExecFloat.Binary.toNatBits x with hwd
  have hsx : F32.wordOf x &&& 0x80000000#32 = if w < 2 ^ 31 then 0#32 else 0x80000000#32 :=
    F32.sign_mask32 w hw
  have hs : (j >>> 1) <<< 31 = if j.toNat / 2 % 2 = 0 then 0#32 else 0x80000000#32 := by
    apply BitVec.eq_of_toNat_eq
    have := j.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    split_ifs with h
    · rw [show (0#32).toNat = 0 from rfl]; omega
    · rw [show (0x80000000#32).toNat = 2147483648 from rfl]; omega
  have hodd : (j &&& 1#32 = 1#32) ↔ j.toNat % 2 = 1 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and, show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hJ0 : (0 : ℝ) ≤ J := by
    have := abs_nonneg (F32.val x)
    linarith only [this, hJ]
  -- the value with its sign
  have hv : F32.val x = if w < 2 ^ 31 then (90 * J : ℝ) else -(90 * J : ℝ) := by
    obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
    split_ifs with h
    · rw [← hJ, abs_of_nonneg (s1 h)]
    · rw [← hJ, abs_of_nonpos (s2 (not_lt.1 h)), neg_neg]
  have hvZ : ∃ V : ℤ, F32.val x = (90 * V : ℤ) ∧ (V = J ∨ V = -J) := by
    rw [hv]
    split_ifs
    · exact ⟨J, by push_cast; ring, .inl rfl⟩
    · exact ⟨-J, by push_cast; ring, .inr rfl⟩
  obtain ⟨V, eV, hV⟩ := hvZ
  have zx : zeroOf32 x = if w < 2 ^ 31 then 0 else 2147483648 := by
    unfold zeroOf32; rw [← hwd]; split_ifs <;> omega
  have bits : ∀ r : BitVec 32, ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits r.toNat : Binary32) = r.toNat := fun r =>
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by exact r.isLt)
  have nat90 : ∀ n : ℤ, F32.val x = 180 * n → 90 * V = 180 * n := fun n h => by
    rw [eV] at h; exact_mod_cast h
  have nat270 : ∀ n : ℤ, F32.val x = 180 * n + 90 → 90 * V = 180 * n + 90 := fun n h => by
    rw [eV] at h; exact_mod_cast h
  have natz : ∀ n : ℤ, F32.val x = 90 * n → 90 * V = 90 * n := fun n h => by
    rw [eV] at h; exact_mod_cast h
  -- `sin` and `cos` of `±πJ/2`
  have eθ : Real.pi * (F32.val x / 180) =
      if w < 2 ^ 31 then Real.pi * J / 2 else -(Real.pi * J / 2) := by
    rw [hv]; split_ifs <;> ring
  rcases Int.even_or_odd J with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hj2 : j.toNat % 2 = 0 := by omega
    have hno : ¬ j &&& 1#32 = 1#32 := fun h => by rw [hodd] at h; omega
    have hkj : k % 2 = ((j.toNat / 2 : ℕ) : ℤ) % 2 := by omega
    have eJ : Real.pi * J / 2 = k * Real.pi := by rw [hk]; push_cast; ring
    refine .inr ⟨hx, ?_, ?_⟩
    · cases fn with
      | sin =>
        intro h
        obtain ⟨n, hn⟩ : ∃ n : ℤ, V = 2 * n := ⟨if V = J then k else -k, by split_ifs <;> omega⟩
        exact absurd (show F32.val x = 180 * n by rw [eV, hn]; push_cast; ring) (h n)
      | cos =>
        intro _
        have ec : Real.cos (Real.pi * (F32.val x / 180)) =
            (if j.toNat / 2 % 2 = 0 then -1 else 1) * -1 * 1 := by
          have : Real.cos (Real.pi * (F32.val x / 180)) = (-1 : ℝ) ^ k := by
            rw [eθ, eJ]
            split_ifs
            · exact Real.cos_int_mul_pi k
            · rw [Real.cos_neg, Real.cos_int_mul_pi]
          rw [this, neg_one_zpow_mod k _ hkj]
          split_ifs <;> ring
        change F32.EnclX _ _ (Real.cos (Real.pi * (F32.val x / 180)))
        dsimp only [zeroW]
        rw [ite_eq_right hno, hs, ec]
        split_ifs with h
        · have := pm_spec false false
          simpa [pmW] using this
        · have := pm_spec true false
          simpa [pmW] using this
      | tan =>
        intro h
        exact absurd (show F32.val x = 90 * V by rw [eV]; push_cast; ring) (h V)
    · cases fn with
      | sin =>
        intro n _
        have e : (zeroW .sin (F32.wordOf x) j).toNat = zeroOf32 x := by
          dsimp only [zeroW]
          rw [ite_eq_right hno, hsx, zx]
          split_ifs <;> rfl
        exact ⟨(bits _).trans e, (bits _).trans e⟩
      | cos =>
        intro n hn
        exact absurd (nat270 n hn) (by rcases hV with h | h <;> omega)
      | tan =>
        refine ⟨fun n hn => ?_, fun n hn => ?_⟩
        · have h2 := nat90 n hn
          have hnk : n.natAbs % 2 = j.toNat / 2 % 2 := by rcases hV with h | h <;> omega
          have e : (zeroW .tan (F32.wordOf x) j).toNat = (w / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31 := by
            dsimp only [zeroW]
            rw [ite_eq_right hno, hs, hsx]
            split_ifs with a b b
            · rw [show (0#32 ^^^ 0#32).toNat = 0 from rfl]; omega
            · rw [show (0#32 ^^^ 0x80000000#32).toNat = 2147483648 from rfl]; omega
            · rw [show (0x80000000#32 ^^^ 0#32).toNat = 2147483648 from rfl]; omega
            · rw [show (0x80000000#32 ^^^ 0x80000000#32).toNat = 0 from rfl]; omega
          exact ⟨(bits _).trans e, (bits _).trans e⟩
        · exact absurd (nat270 n hn) (by rcases hV with h | h <;> omega)
  · have hj2 : j.toNat % 2 = 1 := by omega
    have hyes : j &&& 1#32 = 1#32 := hodd.2 hj2
    have hkj : k % 2 = ((j.toNat / 2 : ℕ) : ℤ) % 2 := by omega
    have eJ : Real.pi * J / 2 = Real.pi / 2 + k * Real.pi := by rw [hk]; push_cast; ring
    have hVodd : ∀ n : ℤ, 90 * V ≠ 180 * n := fun n h => by rcases hV with h' | h' <;> omega
    cases fn with
    | tan =>
      left
      dsimp only [zeroW]
      rw [ite_eq_left hyes]
      exact F32.nanEnds_nan
    | sin =>
      refine .inr ⟨hx, fun _ => ?_, fun n hn => absurd (nat90 n hn) (hVodd n)⟩
      have es : Real.sin (Real.pi * (F32.val x / 180)) =
          (if w < 2 ^ 31 then 1 else -1) * (if j.toNat / 2 % 2 = 0 then 1 else -1) := by
        have e1 : Real.sin (Real.pi * J / 2) = (-1 : ℝ) ^ k := by
          rw [eJ, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
        rw [eθ, ← neg_one_zpow_mod k _ hkj, ← e1]
        split_ifs
        · rw [one_mul]
        · rw [Real.sin_neg, neg_one_mul]
      change F32.EnclX _ _ (Real.sin (Real.pi * (F32.val x / 180)))
      dsimp only [zeroW]
      rw [ite_eq_left hyes, hs, hsx, es]
      split_ifs with a b b
      · have := pm_spec false false
        simpa [pmW] using this
      · have := pm_spec true false
        simpa [pmW] using this
      · have := pm_spec true false
        simpa [pmW] using this
      · have := pm_spec false false
        simpa [pmW] using this
    | cos =>
      refine .inr ⟨hx, fun h => ?_, fun n _ => ?_⟩
      · obtain ⟨n, hn⟩ : ∃ n : ℤ, V = 2 * n + 1 :=
          ⟨if V = J then k else -k - 1, by split_ifs <;> omega⟩
        exact absurd (show F32.val x = 180 * n + 90 by rw [eV, hn]; push_cast; ring) (h n)
      · have e : (zeroW .cos (F32.wordOf x) j).toNat = 0 := by
          dsimp only [zeroW]; rw [ite_eq_left hyes]; rfl
        exact ⟨(bits _).trans e, (bits _).trans e⟩

private theorem abs_cos_third (k : ℤ) :
    |Real.cos (k * Real.pi / 3)| = 1 / 2 ∨ |Real.cos (k * Real.pi / 3)| = 1 := by
  obtain ⟨q, s, s0, s1, e⟩ : ∃ q s : ℤ, 0 ≤ s ∧ s < 6 ∧ k = 6 * q + s :=
    ⟨k / 6, k % 6, by omega, by omega, by omega⟩
  have ec : Real.cos (k * Real.pi / 3) = Real.cos (s * Real.pi / 3) := by
    rw [e, show ((6 * q + s : ℤ) : ℝ) * Real.pi / 3 = s * Real.pi / 3 + q * (2 * Real.pi) by
      push_cast; ring, Real.cos_add_int_mul_two_pi]
  rw [ec]
  have c3 := Real.cos_pi_div_three
  interval_cases s
  · right; norm_num
  · left; norm_num [c3]
  · left
    rw [show ((2 : ℤ) : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_pi_sub, c3]
    norm_num
  · right
    rw [show ((3 : ℤ) : ℝ) * Real.pi / 3 = Real.pi by push_cast; ring, Real.cos_pi]
    norm_num
  · left
    rw [show ((4 : ℤ) : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by push_cast; ring, Real.cos_add_pi, c3]
    norm_num
  · left
    rw [show ((5 : ℤ) : ℝ) * Real.pi / 3 = -(Real.pi / 3) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg, c3]
    norm_num

/-- The rational values at the multiples of `U` that `halfW` is for. -/
private theorem unit_value (fn : PiFn) {K : ℤ} (hK : fn ≠ .cos → K % 2 = 1) :
    |degR fn (K * uU fn)| = 1 / 2 ∨ |degR fn (K * uU fn)| = 1 := by
  cases fn with
  | sin =>
    have hK := hK (by decide)
    change |Real.sin (Real.pi * (K * (30 : ℕ) / 180))| = 1 / 2 ∨
      |Real.sin (Real.pi * (K * (30 : ℕ) / 180))| = 1
    rw [show Real.pi * (K * ((30 : ℕ) : ℝ) / 180) = K * Real.pi / 6 by push_cast; ring]
    have h2 : Real.sin (K * Real.pi / 6) ^ 2 = (1 - Real.cos (K * Real.pi / 3)) / 2 := by
      have := Real.sin_sq_eq_half_sub (K * Real.pi / 6)
      rw [show 2 * (K * Real.pi / 6) = K * Real.pi / 3 by ring] at this
      rw [this]; ring
    -- at an odd `K` the cosine is `1/2` or `-1`
    have hc : Real.cos (K * Real.pi / 3) = 1 / 2 ∨ Real.cos (K * Real.pi / 3) = -1 := by
      obtain ⟨q, s, e, hs⟩ : ∃ q s : ℤ, K = 6 * q + s ∧ (s = 1 ∨ s = 3 ∨ s = 5) :=
        ⟨K / 6, K % 6, by omega, by omega⟩
      have ec : Real.cos (K * Real.pi / 3) = Real.cos (s * Real.pi / 3) := by
        rw [e, show ((6 * q + s : ℤ) : ℝ) * Real.pi / 3 = s * Real.pi / 3 + q * (2 * Real.pi) by
          push_cast; ring, Real.cos_add_int_mul_two_pi]
      rw [ec]
      have c3 := Real.cos_pi_div_three
      rcases hs with h | h | h <;> rw [h]
      · left; norm_num [c3]
      · right
        rw [show ((3 : ℤ) : ℝ) * Real.pi / 3 = Real.pi by push_cast; ring, Real.cos_pi]
      · left
        rw [show ((5 : ℤ) : ℝ) * Real.pi / 3 = -(Real.pi / 3) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_neg, c3]
    rcases hc with c | c <;> rw [c] at h2
    · left
      have : |Real.sin (K * Real.pi / 6)| ^ 2 = (1 / 2) ^ 2 := by rw [sq_abs, h2]; norm_num
      exact (pow_left_inj₀ (abs_nonneg _) (by norm_num) two_ne_zero).1 this
    · right
      have : |Real.sin (K * Real.pi / 6)| ^ 2 = 1 ^ 2 := by rw [sq_abs, h2]; norm_num
      exact (pow_left_inj₀ (abs_nonneg _) (by norm_num) two_ne_zero).1 this
  | cos =>
    change |Real.cos (Real.pi * (K * (60 : ℕ) / 180))| = 1 / 2 ∨
      |Real.cos (Real.pi * (K * (60 : ℕ) / 180))| = 1
    rw [show Real.pi * (K * ((60 : ℕ) : ℝ) / 180) = K * Real.pi / 3 by push_cast; ring]
    exact abs_cos_third K
  | tan =>
    have hK := hK (by decide)
    right
    change |Real.tan (Real.pi * (K * (45 : ℕ) / 180))| = 1
    obtain ⟨q, s, e, hs⟩ : ∃ q s : ℤ, K = 4 * q + s ∧ (s = 1 ∨ s = 3) :=
      ⟨K / 4, K % 4, by omega, by omega⟩
    rw [show Real.pi * (K * ((45 : ℕ) : ℝ) / 180) = s * Real.pi / 4 + q * Real.pi by
      rw [e]; push_cast; ring, Real.tan_add_int_mul_pi]
    rcases hs with h | h <;> rw [h]
    · rw [show ((1 : ℤ) : ℝ) * Real.pi / 4 = Real.pi / 4 by push_cast; ring, Real.tan_pi_div_four, abs_one]
    · rw [show ((3 : ℤ) : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by push_cast; ring, Real.tan_pi_sub,
        Real.tan_pi_div_four, abs_neg, abs_one]

private theorem special_zero (fn : PiFn) {X : ℝ} (h : difSpecial fn X) : degR fn X = 0 := by
  cases fn with
  | sin =>
    obtain ⟨n, hn⟩ := h
    change Real.sin (Real.pi * (X / 180)) = 0
    rw [show Real.pi * (X / 180) = n * Real.pi by rw [hn]; ring, Real.sin_int_mul_pi]
  | cos =>
    obtain ⟨n, hn⟩ := h
    change Real.cos (Real.pi * (X / 180)) = 0
    rw [show Real.pi * (X / 180) = Real.pi / 2 + n * Real.pi by rw [hn]; ring,
      Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  | tan =>
    obtain ⟨n, hn⟩ := h
    change Real.tan (Real.pi * (X / 180)) = 0
    exact Real.tan_eq_zero_iff.2 ⟨n, by rw [hn]; ring⟩

/-- `halfW` of a value near `±1` or `±1/2` is that value, or NaN. -/
private theorem half_ok {y : Binary64} (fy : Fin64 y) {f : ℝ} (hf : |f| = 1 / 2 ∨ |f| = 1)
    (hy : |val y - f| ≤ 1 / 2 ^ 40 * |f|) :
    let r : Binary32 := ExecFloat.Binary.ofNatBits
      (halfW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))).toNat
    ExecFloat.Binary.isNaN r = true ∨ F32.EnclX r r f := by
  intro r
  set n := ExecFloat.Binary.toNatBits y with hn
  have hn64 := toNatBits_lt64 y
  rw [← hn] at hn64
  have hq : (BitVec.ofNat 64 n &&& 0x7fffffffffffffff#64).toNat = n % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hsy : (BitVec.ofNat 64 n >>> 32).setWidth 32 &&& 0x80000000#32 =
      if n < 2 ^ 63 then 0#32 else 0x80000000#32 := by
    have e : (BitVec.ofNat 64 n >>> 32).setWidth 32 = BitVec.ofNat 32 (n / 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn64, Nat.shiftRight_eq_div_pow]
    rw [e, F32.sign_mask32 _ (by omega)]
    exact if_congr (by omega) rfl rfl
  have hab : |val y| = F64.wordVal (n % 2 ^ 63) := F64.abs_val_word fy
  -- the window of `|y|` around `c`
  have window : ∀ (L : ℕ) (lo hi : ℝ), F64.wordVal L = lo → F64.wordVal (L + 2 ^ 31) = hi →
      L < 2 ^ 63 - 2 ^ 31 →
      ((BitVec.ofNat 64 n &&& 0x7fffffffffffffff#64) - BitVec.ofNat 64 L).toNat < (0x80000000#64).toNat →
      lo ≤ |val y| ∧ |val y| ≤ hi := by
    intro L lo hi e1 e2 hL h
    rw [BitVec.toNat_sub, hq, BitVec.toNat_ofNat, show (0x80000000#64).toNat = 2 ^ 31 from rfl] at h
    have h1 : L ≤ n % 2 ^ 63 := by omega
    have h2 : n % 2 ^ 63 ≤ L + 2 ^ 31 := by omega
    rw [hab, ← e1, ← e2]
    exact ⟨F64.wordVal_le h1, F64.wordVal_le h2⟩
  have value : ∀ (half : Bool) (c : ℝ), c = (if half then 1 / 2 else 1) →
      c - 1 / 2 ^ 20 ≤ |val y| → |val y| ≤ c + 1 / 2 ^ 20 →
      f = (if (if n < 2 ^ 63 then false else true) then -1 else 1) * (if half then 1 / 2 else 1) := by
    intro half c hc l u'
    have hfc : |f| = c := by
      have t1 := abs_sub_abs_le_abs_sub (val y) f
      have t2 := abs_sub_abs_le_abs_sub f (val y)
      rw [abs_sub_comm] at t2
      cases half <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hc <;> rcases hf with h | h <;>
        rw [h] at hy t1 t2 ⊢ <;> linarith only [hc, l, u', t1, t2, hy]
    have hc0 : 1 / 2 ≤ c := by rw [← hfc]; rcases hf with h | h <;> rw [h]; norm_num
    rw [← hc]
    have hy' : |val y - f| ≤ 1 / 2 ^ 40 := hy.trans (by rcases hf with h | h <;> rw [h] <;> norm_num)
    have b := abs_le.1 hy'
    obtain ⟨s1, s2, -, -⟩ := F64.val_word_sign y fy
    rw [← hn] at s1 s2
    by_cases hs : n < 2 ^ 63
    · have h0 := s1 hs
      rw [abs_of_nonneg h0] at l
      have : 0 < f := by linarith only [l, b.2, hc0]
      rw [abs_of_pos this] at hfc
      simp only [hs, ite_true, Bool.false_eq_true, ite_false, one_mul, hfc]
    · have h0 := s2 (not_lt.1 hs)
      rw [abs_of_nonpos h0] at l
      have : f < 0 := by linarith only [l, b.1, hc0]
      rw [abs_of_neg this] at hfc
      simp only [hs, ite_false, ite_true]
      linarith only [hfc]
  have done : ∀ (half : Bool) (c : ℝ), c = (if half then 1 / 2 else 1) →
      c - 1 / 2 ^ 20 ≤ |val y| → |val y| ≤ c + 1 / 2 ^ 20 →
      r = ExecFloat.Binary.ofNatBits (pmW (if n < 2 ^ 63 then false else true) half) →
      ExecFloat.Binary.isNaN r = true ∨ F32.EnclX r r f := by
    intro half c hc l u' e
    right
    rw [e, value half c hc l u']
    exact pm_spec _ _
  by_cases h1 : ((BitVec.ofNat 64 n &&& 0x7fffffffffffffff#64) - 0x3fefffffc0000000#64).toNat <
      (0x80000000#64).toNat
  · obtain ⟨l, u'⟩ := window 0x3fefffffc0000000 (1 - 1 / 2 ^ 23) (1 + 1 / 2 ^ 22)
      (by norm_num [F64.wordVal, F64.wordAbs]) (by norm_num [F64.wordVal, F64.wordAbs]) (by norm_num) h1
    refine done false 1 rfl (le_trans (by norm_num) l) (u'.trans (by norm_num)) ?_
    change ExecFloat.Binary.ofNatBits (halfW (BitVec.ofNat 64 n)).toNat = _
    unfold halfW
    dsimp only
    rw [ite_eq_left h1, hsy]
    split_ifs <;> rfl
  by_cases h2 : ((BitVec.ofNat 64 n &&& 0x7fffffffffffffff#64) - 0x3fdfffffc0000000#64).toNat <
      (0x80000000#64).toNat
  · obtain ⟨l, u'⟩ := window 0x3fdfffffc0000000 (1 / 2 - 1 / 2 ^ 24) (1 / 2 + 1 / 2 ^ 23)
      (by norm_num [F64.wordVal, F64.wordAbs]) (by norm_num [F64.wordVal, F64.wordAbs]) (by norm_num) h2
    refine done true (1 / 2) rfl (le_trans (by norm_num) l) (u'.trans (by norm_num)) ?_
    change ExecFloat.Binary.ofNatBits (halfW (BitVec.ofNat 64 n)).toNat = _
    unfold halfW
    dsimp only
    rw [ite_eq_right h1, ite_eq_left h2, hsy]
    split_ifs <;> rfl
  left
  change ExecFloat.Binary.isNaN
    (ExecFloat.Binary.ofNatBits (halfW (BitVec.ofNat 64 n)).toNat : Binary32) = true
  unfold halfW
  dsimp only
  rw [ite_eq_right h1, ite_eq_right h2]
  exact F32.nanEnds_nan

private theorem isZ_val {d : Binary64} (h : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) <<< 1 = 0#64) :
    val d = 0 := by
  have hb := toNatBits_lt64 d
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.shiftLeft_eq,
    show (0#64).toNat = 0 from rfl] at h'
  exact (Mathri.F64.zero_of_magword (x := d) (by omega)).2

/-- **The results at the rational points keep the promise**, for a kernel value `y` near the function. -/
theorem exactF_ok (m : Mode) (fn : PiFn) {x : Binary32} (hx : F32.Fin32 x) {y : Binary64}
    (hy : ¬ difSpecial fn (F32.val x) →
      Fin64 y ∧ |val y - degR fn (F32.val x)| ≤ 1 / 2 ^ 40 * |degR fn (F32.val x)|) :
    OkAt fn x (exactF m fn x y) := by
  have hb := dgB_spec hx
  obtain ⟨fa, va⟩ := extM_spec m hb.fin
  obtain ⟨q, hq⟩ := hb.per
  set a := extM m (dgB x) with ha
  have hfine : Fine (val a) := by
    intro h
    rw [va] at h ⊢
    obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hb.fin) 3 (le_trans (by norm_num) h)
    exact ⟨n, by rw [hn]; norm_num; ring⟩
  have habs : |val a| ≤ 2 ^ 39 := by rw [va, abs_of_nonneg hb.nonneg]; exact hb.lt.le
  obtain ⟨K1, -, fd, ed, hd, gd⟩ := red_step m red360 fa
    (by rw [show ((360 : ℕ) : ℝ) = 360 by norm_num]; linarith only [habs]) hfine
  set d := redF m c360 d360 a with hdd
  have small : ∀ u : ℕ, 30 ≤ u → |val d| * (1 / u) ≤ 2 ^ 39 / 360 := fun u hu => by
    have : 1 / (u : ℝ) ≤ 1 / 30 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hu)
    refine (mul_le_mul hd this (by positivity) (by positivity)).trans (by norm_num)
  obtain ⟨K2, k2, -, e2, -, -⟩ := red_step m red90 fd (small 90 (by norm_num)) gd
  obtain ⟨K3, k3, -, e3, -, -⟩ := red_step m (redU fn) fd
    (small (uU fn) (by cases fn <;> decide)) gd
  -- `|x|` is an integer multiple of the unit where the last remainder is zero
  have hX : ∀ (u : ℕ) (K : ℤ), val d - K * u = 0 → |F32.val x| = K * u + ((K1 + q : ℤ) : ℝ) * 360 := by
    intro u K h
    rw [va, show ((360 : ℕ) : ℝ) = 360 by norm_num] at ed
    rw [hq]; push_cast; linarith only [h, ed]
  unfold exactF exactW
  dsimp only
  rw [← ha, ← hdd]
  split_ifs with h1 h2
  · have h0 := isZ_val h1
    rw [e2] at h0
    have e := hX 90 K2 h0
    refine zero_ok fn hx (J := K2 + 4 * (K1 + q)) (by rw [e]; push_cast; ring) (by omega)
  · obtain ⟨h2, hodd⟩ := h2
    have h0 := isZ_val h2
    rw [e3] at h0
    have e := hX (uU fn) K3 h0
    have hK : fn ≠ .cos → K3 % 2 = 1 := by
      intro hc
      have hodd' : rintwS (mul64M m d (f64w (cU fn))) &&& 1#32 = 1#32 := by
        cases fn with
        | cos => exact absurd rfl hc
        | sin => exact eq_of_beq hodd
        | tan => exact eq_of_beq hodd
      have := congrArg BitVec.toNat hodd'
      rw [BitVec.toNat_and, show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod] at this
      omega
    have habsf : |degR fn (F32.val x)| = |degR fn (K3 * uU fn)| := by
      have e1 : degR fn (F32.val x) = pifR fn (F32.val x / 180) := by cases fn <;> rfl
      have e2 : degR fn (K3 * uU fn) = pifR fn (K3 * uU fn / 180) := by cases fn <;> rfl
      have per : pifR fn (|F32.val x| / 180) = pifR fn (K3 * uU fn / 180) := by
        rw [e, mul_comm (((K1 + q : ℤ) : ℝ)), pifR_period]
      rw [e1, e2, pifR_sign, per]
      split_ifs
      · rw [abs_neg]
      · rfl
    have hf := unit_value fn hK
    rw [← habsf] at hf
    have hns : ¬ difSpecial fn (F32.val x) := fun s => by
      rw [special_zero fn s, abs_zero] at hf
      rcases hf with h | h <;> norm_num at h
    obtain ⟨fy, ey⟩ := hy hns
    rcases half_ok fy hf ey with h | h
    · exact .inl h
    refine okAt_of_nanOr (.inr ⟨hx, (degDom_iff _ _).2 hns, h⟩)
  · exact .inl F32.nanEnds_nan

end Mathri.Special.Deg.F32.IN.AnyMode
