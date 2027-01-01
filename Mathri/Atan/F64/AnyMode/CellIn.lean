/-
The binary64 `asin_in` and `acos_in` with FMA of every rounding mode, for the directed modes: in scalar code the
kernels on cells of `x²` (`Mathri.Atan.F64.AnyMode.CellFn`) with a test that gives both ends (`asinCellIn_spec`,
`acosCellIn_spec`), before the double-double programs, which the SPMD versions run alone (`asinDDIn_spec`,
`acosDDIn_spec`).

Where the rounding test passes, `lb` is the value rounded in the caller's mode. If moreover `d = (s - lb) + L` is
larger than the width `e` of the test, its sign tells on which side of `lb` the value lies, so `lb` and its neighbour
there are the ends, the same ones in every mode.
-/
module

public import Mathri.Atan.F64.AnyMode.CellSpec
public import Mathri.Atan.F64.AnyMode.NoFma.ArcIn
public import Mathri.Promise.AnyModeIn
public import Mathri.Atan.Promise
import Mathri.Atan.F64.AnyMode.CellCert
import Mathri.Atan.F64.AnyMode.ArcSpec
import Mathri.Atan.F64.CR.SqSpec
import Mathri.Atan.F64.IN.Strict
import Mathri.Atan.F64.SpecWord
import Mathri.Exp.F64.CR.QuickH
import Mathri.F64.Interval
import Mathri.F64.MagExact
import Mathri.F64.ModeZiv
import Mathri.F64.Word
import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.Atan.Cell

open Mathri.IR Mathri.F64 Mathri.Atan.Geo Mathri.ArcGeo Mathri.Atan.F64.AnyMode.NoFma.Pn FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (quickShellF)
open Mathri.Exp (quickShell_ge)
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The double-double programs -/

/-- `asin_in` on `asinHL`. -/
def asinDDInFn (name : String) : Fn1DI := asinInOfFn asinHLIR "asin_hl_any" name

/-- `acos_in` on `acosHL`. -/
def acosDDInFn (name : String) : Fn1DI := acosInOfFn acosHLIR "acos_hl_any" name

/-- **`asin_in` on `asinHL`**, in every mode (axiom `Mathri.TMD.asin_in_tmd`). -/
theorem asinDDIn_spec (name : String) (m : Mode) : AsinSpec64In ((asinDDInFn name).runM m) :=
  asinInOf_spec m (HL := asinHL m) (asinHLIR_evalM m _) (asinHL_spec m) _ name

/-- **`acos_in` on `acosHL`**, in every mode (axiom `Mathri.TMD.acos_in_tmd`). -/
theorem acosDDIn_spec (name : String) (m : Mode) : AcosSpec64In ((acosDDInFn name).runM m) :=
  acosInOf_spec m (HL := acosHL m) (acosHLIR_evalM m _) (acosHL_spec m) _ name

/-! ## The programs on cells -/

section
variable {Γ : List Ty}

/-- The two ends from `s` and `L`, around `x`. -/
def tryInIR (co : Bool) (s L x : Var Γ .f64) (slow : Fn1DI) (cold : String) : Exp Γ (.tup [.f64, .f64]) :=
  -- [e, …], [lb, e, …], [ub, lb, e, …], [d, ub, lb, e, …]
  .note (.rem "\nRounding test: lb and ub are s + L moved down and up by more than its error. If they are equal, no
      double lies strictly between lb and the result, whatever the rounding mode.") <|
  .let_ "e" (.fma64 (absIR (.var L)) (.f64 wK1)
      (if co then .f64 wK0c else .mul64 (absIR (.var s)) (.f64 wK0)))
  (.let_ "lb" (.add64 (.var s.succ) (.sub64 (.var L.succ) (v# 0)))
  (.let_ "ub" (.add64 (.var s.succ.succ) (.add64 (.var L.succ.succ) (v# 1)))
  (.note (.rem "If d, what lb lacks of s + L, exceeds e too, its sign tells on which side of lb the result lies. Else
      the slow path decides.") <|
  .let_ "d" (.add64 (.sub64 (.var s.succ.succ.succ) (v# 1)) (.var L.succ.succ.succ))
  (.ite (.expect (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
        (.ite (.eq (.bits64 (v# 2)) (.bits64 (v# 1)))
          (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64))) true)
      (.let_ "c" (v# 2) (.let_ "dw" (.bits64 (v# 1)) endsSIR)) (slow.cold cold (.var x.succ.succ.succ.succ))))))

end

/-- The kernel and its test. -/
def kerInIR (co : Bool) (T U : List (BitVec 64)) (slow : Fn1DI) (cold : String) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  match co with
  | false => kerIR true (cols9 T U) ops9
    (tryInIR (Γ := SL.Ctx [.u32, .f64, .f64] 27) false (nth 24 2) (nth 26 0) (nth 0 26) slow cold)
  | true => kerIR true (cols9 T U) ops9c
    (tryInIR (Γ := SL.Ctx [.u32, .f64, .f64] 31) true (nth 26 4) (nth 30 0) (nth 0 30) slow cold)

/-- `e` for `|x| < lo`, tested for first, the cells for `|x|` in `[lo, hi)`, and `slow`. -/
def cellInFn (co : Bool) (lo hi : BitVec 64) (e : Exp [.f64] (.tup [.f64, .f64])) (slow : Fn1DI)
    (cold name : String) : Fn1DI :=
  ⟨name, .note (.rem "The two neighboring doubles around the result, the lower one first. The float operations may
      round in any mode. Below the range of the table the ends are known; inside it the polynomial of the cell.") <|
   .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo)) e
    (.ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
      (.word (hi - lo))) true) (kerInIR co F64.CR.GeoAsinData.T F64.CR.GeoAsinData.U slow cold)
      (slow.cold cold (v# 0)))⟩

/-- `asin_in` below `2^-26`: `x` and its neighbour away from zero. -/
def asinTinyIn : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "asin x is just beyond x (zeros: both ends are x).") <|
    .let_ "c" (v# 0) (.let_ "xw" (.bits64 (v# 0)) endsSIR)

/-- `acos_in` below `2^-55`. -/
def acosTinyIn : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "acos x is just above RN(pi/2).") (.tcons (.f64 wPI2h) (.tcons (.f64 wPI2hU) .tnil))

/-- `asin_in`. -/
def asinCellInFn (name : String) : Fn1DI :=
  cellInFn false wLoS wHiS asinTinyIn (asinDDInFn "mathri_asin_in_dd") "asin_in_dd_any" name

/-- `acos_in`. -/
def acosCellInFn (name : String) : Fn1DI :=
  cellInFn true wLoC wHiS acosTinyIn (acosDDInFn "mathri_acos_in_dd") "acos_in_dd_any" name

/-! ## The test -/

/-- `tryInIR`. -/
noncomputable def tryInM (m : Mode) (co : Bool) (s L : Binary64) (z : Binary64 × Binary64) : Binary64 × Binary64 :=
  let e := tolM m co s L
  let lb := ExecFloat.Binary.add s (ExecFloat.Binary.sub L e m) m
  let ub := ExecFloat.Binary.add s (ExecFloat.Binary.add L e m) m
  let d := ExecFloat.Binary.add (ExecFloat.Binary.sub s lb m) L m
  if bits64 lb = bits64 ub ∧ (bits64 e &&& 0x7fffffffffffffff#64).toNat < (bits64 d &&& 0x7fffffffffffffff#64).toNat
    then endsSF lb (bits64 d) else z

private theorem ite_flat {A : Prop} [Decidable A] {w d : BitVec 64} {α : Type} (p q : α) :
    (if w.toNat < (if A then d else 0#64).toNat then p else q) = if A ∧ w.toNat < d.toNat then p else q := by
  by_cases h : A
  · simp only [h, ↓reduceIte, true_and]
  · simp only [h, ↓reduceIte, false_and, show (0#64).toNat = 0 from rfl, Nat.not_lt_zero]

theorem tryInIR_evalM {Γ : List Ty} (m : Mode) (co : Bool) (s L x : Var Γ .f64) (slow : Fn1DI) (cold : String)
    (ρ : Env Γ) :
    (((tryInIR co s L x slow cold).evalM m pool ρ).1, ((tryInIR co s L x slow cold).evalM m pool ρ).2.1) =
      tryInM m co (ρ.get s) (ρ.get L) (slow.runM m (ρ.get x)) := by
  have free : ∀ Γ' : List Ty, (endsSIR (Γ := Γ')).noRnd = true := fun _ => rfl
  unfold tryInIR tryInM tolM absIR absW64
  cases co
  all_goals
    simp only [Exp.evalM, Env.get, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      Exp.evalM_of_noRnd m _ _ (free _), endsSIR_eval, ite_flat]
    split_ifs <;> rfl

/-- **The ends from `s + L` in any mode.** -/
private theorem tryInM_spec (m : Mode) (co : Bool) {s L : Binary64} {z : Binary64 × Binary64} {f : ℝ}
    (fs : Fin64 s) (fL : Fin64 L) (hs : |val s| ≤ 8) (hL : |val L| ≤ 1)
    (hs0 : co = true ∨ 1 / 2 ^ 70 ≤ |val s|) (hf0 : 1 / 2 ^ 80 ≤ |f|)
    (hE : |val s + val L - f| ≤ 1223 / 100 / 2 ^ 53 * |val L| +
      if co then 9 / 10 / 2 ^ 61 else 9 / 10 / 2 ^ 60 * |val s|)
    (hz : EnclX z.1 z.2 f) : EnclX (tryInM m co s L z).1 (tryInM m co s L z).2 f := by
  unfold tryInM
  dsimp only
  split_ifs with h
  swap; · exact hz
  obtain ⟨h1, h2⟩ := h
  have hb := congrArg BitVec.toNat h1
  rw [sp64_bits, sp64_bits] at hb
  obtain ⟨fe, e0, e1, E⟩ := tolM_spec m co fs fL hs hL hs0 hE
  have l0 := abs_nonneg (val L)
  have s0 := abs_nonneg (val s)
  have R := testM m fs fL fe hs hL (by rw [abs_of_nonneg e0]; linarith only [e1]) hf0
    (by rw [abs_of_nonneg e0]; linarith only [E, e0, s0, l0]) hb
  set e := tolM m co s L
  have a1 := abs_sub (val L) (val e)
  rw [abs_of_nonneg e0] at a1
  obtain ⟨fa, va⟩ := subM_spec m fL fe (big20 (a1.trans (by linarith only [hL, e1])))
  have ea := weakM m (val L - val e)
  rw [← va] at ea
  have ba := abs_le_of_sub ea
  set a := ExecFloat.Binary.sub L e m
  have a2 := abs_add_le (val s) (val a)
  obtain ⟨fy, vy⟩ := addM_spec m fs fa (big20 (a2.trans (by linarith only [ba, a1, hs, hL, e1])))
  have ey := weakM m (val s + val a)
  rw [← vy] at ey
  set y := ExecFloat.Binary.add s a m
  -- `y` is `f` rounded
  have fb : |f| ≤ 16 := by
    have := abs_sub (val s + val L) (val s + val L - f)
    rw [sub_sub_cancel] at this
    have k := abs_add_le (val s) (val L)
    linarith only [this, k, hs, hL, E, e1, l0, e0, s0]
  have ry : val y = Model.roundAt fmt f m := by
    unfold IsRound at R
    have hr : |Model.roundAt fmt f m| ≤ maxR := by
      have := abs_le_of_sub (weakM m f)
      have big : (32 : ℝ) ≤ maxR := by
        rw [maxR, posMax_eq]
        have : (32 : ℝ) ≤ 2 ^ (1022 : ℤ) := by
          rw [show (32 : ℝ) = 2 ^ (5 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        refine this.trans ?_
        norm_num
      linarith only [this, fb, big]
    rw [ite_eq_left hr] at R
    exact R.2.1
  -- `d` has the sign of `D = s - y + L`
  have bsy : |val s - val y| ≤ |val a| + (1 / 2 ^ 52 * (|val s| + |val a|) + 1 / 2 ^ 200) := by
    rw [show val s - val y = -(val y - (val s + val a)) - val a by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]; linarith only [ey, a2]
  obtain ⟨f1, v1⟩ := subM_spec m fs fy (big20 (bsy.trans (by linarith only [ba, a1, hs, hL, e1])))
  have ed1 := weakM m (val s - val y)
  rw [← v1] at ed1
  have b1 := abs_le_of_sub ed1
  set d1 := ExecFloat.Binary.sub s y m
  have a3 := abs_add_le (val d1) (val L)
  obtain ⟨fd, vd⟩ := addM_spec m f1 fL (big20 (a3.trans (by linarith only [b1, bsy, ba, a1, hs, hL, e1])))
  have ed := weakM m (val d1 + val L)
  rw [← vd] at ed
  set d := ExecFloat.Binary.add d1 L m
  have hmag : |val e| < |val d| := by
    refine abs_lt_of_mag fe fd ?_
    have := h2
    rwa [show bits64 e = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) from rfl,
      show bits64 d = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) from rfl,
      word64_abs_toNat, word64_abs_toNat] at this
  rw [abs_of_nonneg e0] at hmag
  set D := val s - val y + val L
  have hdD : |val d - D| ≤ 1 / 2 ^ 52 * |val s - val y| + 1 / 2 ^ 52 * |val d1 + val L| + 1 / 2 ^ 199 := by
    rw [show val d - D = (val d - (val d1 + val L)) + (val d1 - (val s - val y)) by ring]
    exact (abs_add_le _ _).trans (by linarith only [ed, ed1])
  have hdd : |val d1 + val L| ≤ 101 / 100 * |val d| + 1 / 2 ^ 199 := by
    have := abs_sub_abs_le_abs_sub (val d1 + val L) (val d)
    rw [abs_sub_comm] at this
    linarith only [this, ed, abs_nonneg (val d)]
  -- `|D|` exceeds the error of `s + L`
  have key : |val s + val L - f| + |val d - D| < |val d| := by
    linarith only [E, hdD, hdd, hmag, bsy, ba, a1, l0, e0, s0]
  have hfy : f - val y = D - (val s + val L - f) := by ring
  have hpos : 0 < val d → 0 < f - val y := fun hp => by
    rw [abs_of_pos hp] at key
    have k1 := (abs_le.1 (le_refl |val s + val L - f|)).2
    have k2 := (abs_le.1 (le_refl |val d - D|)).2
    rw [hfy]; linarith only [key, k1, k2]
  have hneg : val d < 0 → f - val y < 0 := fun hn => by
    rw [abs_of_neg hn] at key
    have k1 := (abs_le.1 (le_refl |val s + val L - f|)).1
    have k2 := (abs_le.1 (le_refl |val d - D|)).1
    rw [hfy]; linarith only [key, k1, k2]
  have hd0 : val d ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hmag; exact absurd hmag (not_lt.2 e0)
  have hne : f ≠ val y := fun h0 => by
    rcases lt_or_gt_of_ne hd0 with h | h
    · have := hneg h; linarith only [this, h0]
    · have := hpos h; linarith only [this, h0]
  refine enclX_ends ⟨fy, fun h0 => ?_, fun w fw => ⟨fun hz => ?_, fun hz => ?_⟩, signW_of_val fd hd0 hpos hneg,
    fun w fw hw => hne ?_⟩
  · have g : OnGrid (1 / 2 ^ 80 : ℝ) := by
      have := onGrid_of_int 1 (-80) (by norm_num) (by norm_num); norm_num at this ⊢; exact this
    rw [ry] at h0
    rcases le_total 0 f with p | n
    · rw [abs_of_nonneg p] at hf0
      have := Model.roundAt_mono fmt hf0 m
      rw [roundAtM_of_onGrid m g, h0] at this; norm_num at this
    · rw [abs_of_nonpos n] at hf0
      have := Model.roundAt_mono fmt (show f ≤ -(1 / 2 ^ 80) by linarith only [hf0]) m
      rw [roundAtM_of_onGrid m (onGrid_neg g), h0] at this; norm_num at this
  · by_contra hn
    have := Model.roundAt_mono fmt (not_le.1 hn).le m
    rw [roundAtM_of_onGrid m (onGrid_val fw), ← ry] at this
    linarith only [this, hz]
  · by_contra hn
    have := Model.roundAt_mono fmt (not_le.1 hn).le m
    rw [roundAtM_of_onGrid m (onGrid_val fw), ← ry] at this
    linarith only [this, hz]
  · rw [ry, ← hw, roundAtM_of_onGrid m (onGrid_val fw)]

/-! ## The programs in the mode `m` -/

private theorem try27 {Γ : List Ty} (m : Mode) (co : Bool) (slow : Fn1DI) (cold : String)
    (σ : Env (SL.Ctx Γ 27)) {vs : List Binary64} (h : SL.vals 27 σ = vs) :
    (((tryInIR (Γ := SL.Ctx Γ 27) co (nth 24 2) (nth 26 0) (nth 0 26) slow cold).evalM m pool σ).1,
      ((tryInIR (Γ := SL.Ctx Γ 27) co (nth 24 2) (nth 26 0) (nth 0 26) slow cold).evalM m pool σ).2.1) =
      tryInM m co (vs.getD 2 (SL.word 0)) (vs.getD 0 (SL.word 0)) (slow.runM m (vs.getD 26 (SL.word 0))) := by
  rw [tryInIR_evalM, ← h]
  exact congr (congrArg₂ (tryInM m co) (nth_get 24 2 σ) (nth_get 26 0 σ)) (congrArg (slow.runM m) (nth_get 0 26 σ))

private theorem try31 {Γ : List Ty} (m : Mode) (co : Bool) (slow : Fn1DI) (cold : String)
    (σ : Env (SL.Ctx Γ 31)) {vs : List Binary64} (h : SL.vals 31 σ = vs) :
    (((tryInIR (Γ := SL.Ctx Γ 31) co (nth 26 4) (nth 30 0) (nth 0 30) slow cold).evalM m pool σ).1,
      ((tryInIR (Γ := SL.Ctx Γ 31) co (nth 26 4) (nth 30 0) (nth 0 30) slow cold).evalM m pool σ).2.1) =
      tryInM m co (vs.getD 4 (SL.word 0)) (vs.getD 0 (SL.word 0)) (slow.runM m (vs.getD 30 (SL.word 0))) := by
  rw [tryInIR_evalM, ← h]
  exact congr (congrArg₂ (tryInM m co) (nth_get 26 4 σ) (nth_get 30 0 σ)) (congrArg (slow.runM m) (nth_get 0 30 σ))

/-- The kernel and its test, as a function. -/
noncomputable def cellInM (m : Mode) (co : Bool) (T U : List (BitVec 64)) (z : Binary64 × Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  let vs := SL.runM m (if co then ops9c else ops9) (inputsF m (cols9 T U) x)
  tryInM m co (vs.getD (iS co) (SL.word 0)) (vs.getD 0 (SL.word 0)) z

private theorem kerInIR_evalM (m : Mode) (co : Bool) (T U : List (BitVec 64)) (slow : Fn1DI) (cold : String)
    (x : Binary64) :
    (((kerInIR co T U slow cold).evalM m pool (.cons x .nil)).1,
      ((kerInIR co T U slow cold).evalM m pool (.cons x .nil)).2.1) = cellInM m co T U (slow.runM m x) x := by
  have hl : ((cols9 T U).map (·.at (rowJ true (uFM m x)))).reverse.length = 11 := by simp [cols9]
  cases co
  · obtain ⟨τ, h1, h2⟩ := kerIR_evalM (cs := cols9 T U) (os := ops9) m
      (tryInIR (Γ := SL.Ctx [.u32, .f64, .f64] 27) false (nth 24 2) (nth 26 0) (nth 0 26) slow cold) x
    refine (congrArg (fun p : Binary64 × Binary64 × Unit => (p.1, p.2.1)) h1).trans
      ((try27 m _ slow cold _ ((SL.vals_runEnvM m ops9 _ τ).trans (congrArg (SL.runM m ops9) h2))).trans ?_)
    unfold inputsF
    rw [runM_last9 m _ x hl]
    rfl
  · obtain ⟨τ, h1, h2⟩ := kerIR_evalM (cs := cols9 T U) (os := ops9c) m
      (tryInIR (Γ := SL.Ctx [.u32, .f64, .f64] 31) true (nth 26 4) (nth 30 0) (nth 0 30) slow cold) x
    refine (congrArg (fun p : Binary64 × Binary64 × Unit => (p.1, p.2.1)) h1).trans
      ((try31 m _ slow cold _ ((SL.vals_runEnvM m ops9c _ τ).trans (congrArg (SL.runM m ops9c) h2))).trans ?_)
    unfold inputsF
    rw [runM_last9c m _ x hl]
    rfl

private theorem cellInFn_runM (m : Mode) (co : Bool) {lo hi : BitVec 64} (hlh : lo.toNat ≤ hi.toNat)
    (e : Exp [.f64] (.tup [.f64, .f64])) (slow : Fn1DI) (cold name : String) (x : Binary64) :
    (cellInFn co lo hi e slow cold name).runM m x =
      quickShellF lo hi (cellInM m co F64.CR.GeoAsinData.T F64.CR.GeoAsinData.U (slow.runM m x))
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < lo.toNat
          then ((e.evalM m pool (.cons x .nil)).1, (e.evalM m pool (.cons x .nil)).2.1) else slow.runM m x) x := by
  unfold quickShellF
  rw [← kerInIR_evalM (cold := cold)]
  unfold cellInFn Fn1DI.runM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs with h1 h2 <;> first | rfl | exact absurd h2 (F64.AnyMode.NoFma.Pn.not_in_of_lt le_rfl hlh h1)

/-! ## The functions -/

private theorem asinTinyIn_evalM (m : Mode) (x : Binary64) :
    ((asinTinyIn.evalM m pool (.cons x .nil)).1, (asinTinyIn.evalM m pool (.cons x .nil)).2.1) =
      endsSF x (bits64 x) := by
  have free : ∀ Γ' : List Ty, (endsSIR (Γ := Γ')).noRnd = true := fun _ => rfl
  simp only [asinTinyIn, Exp.evalM, Env.get, Exp.evalM_of_noRnd m _ _ (free _), endsSIR_eval]

/-- **`asin_in` on cells**, in every mode (axiom `Mathri.TMD.asin_in_tmd`). -/
theorem asinCellIn_spec (name : String) (m : Mode) : AsinSpec64In ((asinCellInFn name).runM m) := by
  have sl := asinDDIn_spec "mathri_asin_in_dd" m
  have old : AsinSpec64In (asin64SqInF false (asinAccInF F64.CR.AccData.D)) :=
    asin64SqInF_spec F64.IN.Inst.accInAsin
  set slow := (asinDDInFn "mathri_asin_in_dd").runM m
  -- the cells, or what one of the two other programs gives
  have key : ∀ x, (Fin64 x ∧ |val x| ≤ 1 ∧ val x ≠ 0 ∧
      EnclX ((asinCellInFn name).runM m x).1 ((asinCellInFn name).runM m x).2 (Real.arcsin (val x))) ∨
      (asinCellInFn name).runM m x = slow x ∨
      (asinCellInFn name).runM m x = asin64SqInF false (asinAccInF F64.CR.AccData.D) x := by
    intro x
    unfold asinCellInFn
    rw [cellInFn_runM m _ (by decide)]
    rcases quickShell_ge (lo := wLoS) (hi := wHiS) (Lo := 1 / 2 ^ 26) (by decide) (by decide) (by decide)
      (by change wordAbs 0x3e50000000000000 = _; unfold wordAbs; norm_num) hi_word
      (cellInM m false F64.CR.GeoAsinData.T F64.CR.GeoAsinData.U (slow x))
      (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLoS.toNat
        then ((asinTinyIn.evalM m pool (.cons x .nil)).1, (asinTinyIn.evalM m pool (.cons x .nil)).2.1) else slow x) x
      with ⟨fx, a1, a2, e⟩ | e <;> rw [e]
    · obtain ⟨h1, hx⟩ := in_range a2
      refine .inl ⟨fx, h1, fun h0 => ?_, ?_⟩
      · rw [h0, abs_zero] at a1; norm_num at a1
      · obtain ⟨f1, f2, b1, b2, b3, E⟩ := ker9M m (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok F64.AnyMode.CellCert.ok fx h1
          (le_trans (by norm_num) a1) hx
        have t := tryInM_spec m false (z := slow x) f1 f2 b1 b2 (.inr b3) (asin_big h1 a1) (by simpa using E) (sl.1 x fx h1)
        exact t
    · right
      split_ifs with h
      · right
        rw [asinTinyIn_evalM]
        unfold asin64SqInF
        have h' : (absW x).toNat < 0x3e50000000000000 := h
        rw [ite_eq_left (h'.trans (by decide)), ite_eq_left h']
      · exact .inl rfl
  refine ⟨fun x fx h1 => ?_, fun x hx => ?_, fun x fx h0 => ?_⟩
  · rcases key x with k | k | k
    · exact k.2.2.2
    · rw [k]; exact sl.1 x fx h1
    · rw [k]; exact old.1 x fx h1
  · rcases key x with k | k | k
    · exact absurd ⟨k.1, k.2.1⟩ hx
    · rw [k]; exact sl.2.1 x hx
    · rw [k]; exact old.2.1 x hx
  · rcases key x with k | k | k
    · exact absurd h0 k.2.2.1
    · rw [k]; exact sl.2.2 x fx h0
    · rw [k]; exact old.2.2 x fx h0

/-- **`acos_in` on cells**, in every mode (axiom `Mathri.TMD.acos_in_tmd`). -/
theorem acosCellIn_spec (name : String) (m : Mode) : AcosSpec64In ((acosCellInFn name).runM m) := by
  have sl := acosDDIn_spec "mathri_acos_in_dd" m
  have old : AcosSpec64In (acos64SqInF false (acosAccInF F64.CR.AccData.D)) :=
    acos64SqInF_spec F64.IN.Inst.accIn
  set slow := (acosDDInFn "mathri_acos_in_dd").runM m
  have key : ∀ x, (Fin64 x ∧ |val x| ≤ 1 ∧
      EnclX ((acosCellInFn name).runM m x).1 ((acosCellInFn name).runM m x).2 (Real.arccos (val x))) ∨
      (acosCellInFn name).runM m x = slow x ∨
      (acosCellInFn name).runM m x = acos64SqInF false (acosAccInF F64.CR.AccData.D) x := by
    intro x
    unfold acosCellInFn
    rw [cellInFn_runM m _ (by decide)]
    rcases quickShell_ge (lo := wLoC) (hi := wHiS) (Lo := 1 / 2 ^ 55) (by decide) (by decide) (by decide)
      (by change wordAbs 0x3c80000000000000 = _; unfold wordAbs; norm_num) hi_word
      (cellInM m true F64.CR.GeoAsinData.T F64.CR.GeoAsinData.U (slow x))
      (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLoC.toNat
        then ((acosTinyIn.evalM m pool (.cons x .nil)).1, (acosTinyIn.evalM m pool (.cons x .nil)).2.1) else slow x) x
      with ⟨fx, a1, a2, e⟩ | e <;> rw [e]
    · obtain ⟨h1, hx⟩ := in_range a2
      refine .inl ⟨fx, h1, ?_⟩
      obtain ⟨f1, f2, b1, b2, E⟩ := ker9cM m (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok F64.AnyMode.CellCert.okc fx h1
        (le_trans (by norm_num) a1) hx
      have t := tryInM_spec m true (z := slow x) f1 f2 b1 b2 (.inl rfl) (acos_big h1 a2) (by simpa using E)
        (sl.1 x fx h1)
      exact t
    · right
      split_ifs with h
      · right
        unfold acos64SqInF
        have h' : (absW x).toNat < 0x3c80000000000000 := h
        rw [ite_eq_left (h'.trans (by decide)), ite_eq_left h']
        rfl
      · exact .inl rfl
  refine ⟨fun x fx h1 => ?_, fun x hx => ?_⟩
  · rcases key x with k | k | k
    · exact k.2.2
    · rw [k]; exact sl.1 x fx h1
    · rw [k]; exact old.1 x fx h1
  · rcases key x with k | k | k
    · exact absurd ⟨k.1, k.2.1⟩ hx
    · rw [k]; exact sl.2 x hx
    · rw [k]; exact old.2 x hx

/-! ## The entries of `Mathri.Registry.AnyNoFma.ins` -/

theorem asinIn_iff (f : Fn1DI) : AsinSpec64In f.run ↔ AsinSpec64In (f.runM .nearest) := by
  rw [f.runM_nearest]

theorem acosIn_iff (f : Fn1DI) : AcosSpec64In f.run ↔ AcosSpec64In (f.runM .nearest) := by
  rw [f.runM_nearest]

/-- `mathri_asin_in` with FMA in the directed modes, the scalar program. -/
def asinInAny : AnyModeIn where
  F := asinIn
  onRun f := AsinSpec64In f
  promise_iff := asinIn_iff
  fn := asinCellInFn "mathri_asin_in"
  implThm := "Mathri.Atan.Cell.asinCellIn_spec"
  anyMode := asinCellIn_spec "mathri_asin_in"
  theorem_ := "Mathri.Atan.Cell.asinCellIn_spec"

/-- The SPMD program. -/
def asinInAnyV : AnyModeIn where
  F := asinIn
  onRun f := AsinSpec64In f
  promise_iff := asinIn_iff
  fn := asinDDInFn "mathri_asin_in"
  implThm := "Mathri.Atan.Cell.asinDDIn_spec"
  anyMode := asinDDIn_spec "mathri_asin_in"
  theorem_ := "Mathri.Atan.Cell.asinDDIn_spec"

/-- `mathri_acos_in` with FMA in the directed modes, the scalar program. -/
def acosInAny : AnyModeIn where
  F := acosIn
  onRun f := AcosSpec64In f
  promise_iff := acosIn_iff
  fn := acosCellInFn "mathri_acos_in"
  implThm := "Mathri.Atan.Cell.acosCellIn_spec"
  anyMode := acosCellIn_spec "mathri_acos_in"
  theorem_ := "Mathri.Atan.Cell.acosCellIn_spec"

/-- The SPMD program. -/
def acosInAnyV : AnyModeIn where
  F := acosIn
  onRun f := AcosSpec64In f
  promise_iff := acosIn_iff
  fn := acosDDInFn "mathri_acos_in"
  implThm := "Mathri.Atan.Cell.acosDDIn_spec"
  anyMode := acosDDIn_spec "mathri_acos_in"
  theorem_ := "Mathri.Atan.Cell.acosDDIn_spec"

end Mathri.Atan.Cell
