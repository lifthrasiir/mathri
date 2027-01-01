/-
The programs of the caller's rounding mode for `mathri_atan2pif_*`: the `TryMode` of each `_pN` program.
With FMA it runs the correctly rounded program on the rows (`Mathri.Atanpi.F32.CR.Atan2Row.Any`); without
(`NoFma`) a faithful one (the angle of `Mathri.Atan2.F32.AnyMode.Ziv` over `pi`, rounded on the words).
`atan2pifDirNoFma` is the `TryDir` of the FMA-free `_cr` (`Mathri.Atan2.F32.AnyMode.CrFn`).
-/
module

public import Mathri.Promise.TrySplit
public import Mathri.Atanpi.Promise
public import Mathri.Atan2.F32.AnyMode.CrFn
public import Mathri.Atanpi.F32.P0.Atan2Gen
public import Mathri.Atanpi.F32.P0.Atan2Row
public import Mathri.Atanpi.F32.P0.NoFma.Atan2Row
public import Mathri.Atanpi.F32.P12.Atan2Row
public import Mathri.Atanpi.F32.P12.NoFma.Atan2Row
public import Mathri.Atanpi.F32.P13.Atan2NoFma
public import Mathri.Atanpi.F32.P2.Atan2NoFma
public import Mathri.Atanpi.F32.P3.Atan2Gen
public import Mathri.Atanpi.F32.P6.Atan2Gen
public import Mathri.Atanpi.F32.CR.Atan2Row.Any
import Mathri.Atan2.F32.P0.RowAny
import Mathri.F32.RoundUlp
import Mathri.F32.Class
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Atanpi.F32.Any

open Mathri.IR Mathri.Atan2.Any Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf nan32)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- Rounding on the words for the table path. -/
def onWords (nf : Bool) (m : Mode) (y x : Binary32) : Binary32 :=
  let ux := wordOf x
  let uy := wordOf y
  let ax := ux &&& 0x7fffffff#32
  let ay := uy &&& 0x7fffffff#32
  if domW ax ay then
    if ax = ay then diagM m ux uy
    else Mathri.F32.rndWF (mul64M m (angM nf m true ux ax ay) (sgnM uy))
  else nan32

/-- **The faithful program** is NaN, or on finite nonzero `y`, `x` a finite result within an ulp of
`atan2(y, x)/pi`. -/
theorem onWords_spec (nf : Bool) (m : Mode) (y x : Binary32) :
    ExecFloat.Binary.isNaN (onWords nf m y x) = true ∨
      F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ F32.Fin32 (onWords nf m y x) ∧
        |F32.val (onWords nf m y x) - atan2piR (F32.val y) (F32.val x)| ≤
          F32.ulp (atan2piR (F32.val y) (F32.val x)) := by
  unfold onWords
  dsimp only
  by_cases d : domW (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32)
  swap
  · rw [ite_eq_right d]; exact .inl Mathri.F32.nan32_isNaN
  rw [ite_eq_left d]
  obtain ⟨fx, x0⟩ := (dom_iff x).1 d.1
  obtain ⟨fy, y0⟩ := (dom_iff y).1 d.2
  right
  refine ⟨fy, fx, y0, x0, ?_⟩
  unfold atan2piR
  by_cases c : wordOf x &&& 0x7fffffff#32 = wordOf y &&& 0x7fffffff#32
  · rw [ite_eq_left c]
    obtain ⟨f, v⟩ := diag_spec m fy fx y0 x0 c
    refine ⟨f, ?_⟩
    rw [v, sub_self, abs_zero]
    exact le_trans (by positivity) (F32.ulp_ge _)
  rw [ite_eq_right c]
  obtain ⟨A, hA, ft, fe, h, e0, -, e2, e3, t4, -⟩ := ang_spec nf true m fy fx y0 x0
  dsimp only at hA
  obtain ⟨s, sv⟩ := sgn_spec y
  generalize angM nf m true (wordOf x) (wordOf x &&& 0x7fffffff#32)
    (wordOf y &&& 0x7fffffff#32) = t at ft h e2 e3 t4 ⊢
  generalize errM m (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) = e
    at h e0 e2 e3
  have t0 : 0 ≤ F64.val t := by linarith only [e0, e2]
  obtain ⟨fm, vm⟩ := mul_sign m ft (by rw [abs_of_nonneg t0]; linarith only [t4]) s
  have as : |F64.val (sgnM (wordOf y))| = 1 := by
    rcases s.2 with a | a <;> rw [a] <;> norm_num
  have tA : |F64.val t - A| ≤ 1 / 2 ^ 26 * F64.val t := by
    refine h.trans ?_
    norm_num at e3 ⊢
    linarith only [e3, t0]
  have ab := abs_le.1 tA
  have A0 : 0 ≤ A := by
    norm_num at ab
    linarith only [ab.2, t0]
  have tA' : |F64.val t - A| ≤ 2 ^ (-25 : ℤ) * |A| := by
    rw [abs_of_nonneg A0, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    refine tA.trans ?_
    norm_num at ab ⊢
    linarith only [ab.1, ab.2, t0]
  have := Mathri.F32.rndWF_faithful (F := F64.val (sgnM (wordOf y)) * A) fm
    (by
      rw [vm, abs_mul, as, mul_one, abs_of_nonneg t0,
        show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]
      exact t4.trans (by norm_num))
    (by
      rw [vm, show F64.val t * F64.val (sgnM (wordOf y)) - F64.val (sgnM (wordOf y)) * A =
        F64.val (sgnM (wordOf y)) * (F64.val t - A) by ring, abs_mul, abs_mul, as, one_mul,
        one_mul]
      exact tA')
  rwa [hA]

/-- Choose both ends before rounding them. Near 1/2 or 1 the
representative lies on the correct side and is used for both ends. -/
def pairEndIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f32 :=
    .note (.rem "Next to 1/2 or 1, atan2pi is strictly on the side of rep, and rounds like it.") <|
    .let_ "d" (.add64 (.mul64 (v# 0) (.f64 wE45)) (v# 1)) <|
    .let_ "z" (.mul64 (.sub64 (v# 1) (v# 4)) (.sub64 (v# 1) (v# 4))) <|
    .let_ "l" (.sub64 (v# 2) (v# 1)) <|
    .let_ "h" (.add64 (v# 3) (v# 2)) <|
    .let_ "lo" (.rnd (.mul64 (.ite (.lt64 (v# 2) (.f64 wT60)) (v# 7) (v# 1)) (v# 6)))
      (.ite (.eq (.bits (v# 0)) (.bits (.rnd (.mul64
        (.ite (.lt64 (v# 3) (.f64 wT60)) (v# 8) (v# 1)) (v# 7)))))
        (v# 0) (.ofBits (.word 0x7fc00000#32)))

private theorem pairEndIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (t e s r : Binary64)
    (ρ : Env Γ) : pairEndIR.evalM m pool (.cons t (.cons e (.cons s (.cons r ρ)))) =
      endM m true t e s r := by
  simp only [pairEndIR, endM, zivPiM, Exp.evalM, Env.get, decide_eq_true_eq]
  by_cases h : mul64M m (sub64M m t r) (sub64M m t r) < f64w wT60
  · simp only [h, ite_true]
    rfl
  · simp only [h, ite_false]
    rfl

/-- For scalar-only programs and the scalar p0, round on the words for the
table path (positive absolute error term). Use the Ziv test for small ratios. Programs
shared with SPMD always use the same test as their vector versions. -/
def pnEndIR (scalar : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f32 :=
  if scalar then
    .ite (.lt64 (.f64 0) (v# 1)) (F32.rndWIR (.mul64 (v# 0) (v# 2))) pairEndIR
  else pairEndIR

def pnFn (scalar nf : Bool) (name : String) : Fn2 := ⟨name, shellIR nf true (pnEndIR scalar)⟩

def pnM (scalar nf : Bool) (m : Mode) (y x : Binary32) : Binary32 :=
  if scalar = true ∧ f64w 0 < errM m (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) then
    onWords nf m y x
  else crM nf m true y x

private theorem pnEndIR_evalM (scalar : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (t e s r : Binary64)
    (ρ : Env Γ) : (pnEndIR scalar).evalM m pool (.cons t (.cons e (.cons s (.cons r ρ)))) =
      if scalar = true ∧ f64w 0 < e then Mathri.F32.rndWF (mul64M m t s) else endM m true t e s r := by
  cases scalar <;> simp only [pnEndIR, Bool.false_eq_true, false_and, true_and, ↓reduceIte,
    Exp.evalM, Env.get, Mathri.F32.rndWIR_evalM, pairEndIR_evalM,
    decide_eq_true_eq]

theorem pnFn_runM (scalar nf : Bool) (m : Mode) (name : String) (y x : Binary32) :
    (pnFn scalar nf name).runM m y x = pnM scalar nf m y x := by
  refine (shellIR_evalM nf true m (pnEndIR scalar) (fun t e s r =>
    if scalar = true ∧ f64w 0 < e then Mathri.F32.rndWF (mul64M m t s) else endM m true t e s r)
    (fun t e s r ρ => pnEndIR_evalM scalar m _ t e s r ρ) y x).trans ?_
  unfold pnM onWords crM
  simp only [true_and]
  split_ifs <;> rfl

/-- **The faithful program** is NaN, or on finite nonzero `y`, `x` a finite result within an ulp of
`atan2(y, x)/pi`. -/
theorem pn_spec (scalar nf : Bool) (m : Mode) (y x : Binary32) :
    ExecFloat.Binary.isNaN (pnM scalar nf m y x) = true ∨
      F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ F32.Fin32 (pnM scalar nf m y x) ∧
        |F32.val (pnM scalar nf m y x) - atan2piR (F32.val y) (F32.val x)| ≤
          F32.ulp (atan2piR (F32.val y) (F32.val x)) := by
  unfold pnM
  split
  · exact onWords_spec nf m y x
  · exact cr_faithful nf true m y x

/-- On NaN, zeros and infinities a patched program is the program under it. -/
private theorem ends_patch {f g : Binary32 → Binary32 → Binary32} (hf : Atan2piEnds32 f)
    (h : ∀ y x, ¬(F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0) → g y x = f y x) :
    Atan2piEnds32 g := by
  have nf : ∀ z : Binary32, ExecFloat.Binary.isNaN z = true → ¬F32.Fin32 z := fun z hz f =>
    Bool.false_ne_true ((Mathri.F32.not_nan_of_fin f).symm.trans hz)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  refine ⟨fun y x c => ?_, fun y x a b c => ?_, fun y x a b c d => ?_, fun y x a b c => ?_,
    fun y x a b => ?_⟩
  · rw [h y x fun d => c.elim (fun n => nf y n d.1) fun n => nf x n d.2.1]
    exact h1 y x c
  · rw [h y x fun d => d.2.2.1 b]; exact h2 y x a b c
  · rw [h y x fun e => e.2.2.2 d]; exact h3 y x a b c d
  · rw [h y x fun d => Bool.false_ne_true (c.1.symm.trans d.2.1)]; exact h4 y x a b c
  · rw [h y x fun d => Bool.false_ne_true (a.1.symm.trans d.1)]; exact h5 y x a b

/-- A `_pN` program of `atan2pif` with the faithful program outside round-to-nearest. -/
def tryAtan2pif (scalar : Bool) (c : CertifiedAtan2pif) (hp : 0 ≤ c.p) (nf : Bool) (name thm : String) :
    TryMode where
  F := Atanpi.atan2pif
  onRun f _ a := match a with
    | .cr => Atan2piSpec32CR fun y x => f (y, x)
    | .p n => Atan2piSpec32 (fun y x => f (y, x)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofAtan2pif c
  alt := pnFn scalar nf name
  anyMode m _ := by
    change Atan2piSpec32 (fun y x => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((pnFn scalar nf name).runM m y x) = false
      then (pnFn scalar nf name).runM m y x else c.fn.run y x) c.p
    refine ⟨fun y x hy hx y0 x0 => ?_, ends_patch c.sound.2 fun y x d => ?_⟩
    · dsimp only
      split_ifs with h
      · rw [pnFn_runM] at h ⊢
        rcases pn_spec scalar nf m y x with n | ⟨-, -, -, -, f, e⟩
        · exact (Bool.false_ne_true (h.2.symm.trans n)).elim
        · exact ⟨f, e.trans (le_mul_of_one_le_left (le_trans (by positivity) (F32.ulp_ge _))
            (one_le_zpow₀ (by norm_num) hp))⟩
      · exact c.sound.1 y x hy hx y0 x0
    · split_ifs with h
      · rw [pnFn_runM] at h
        rcases pn_spec scalar nf m y x with n | ⟨a, b, a0, b0, -⟩
        · exact (Bool.false_ne_true (h.2.symm.trans n)).elim
        · exact (d ⟨a, b, a0, b0⟩).elim
      · rfl
  theorem_ := thm

/-- Keep the same rounding promise under the two evaluation strategies. -/
def tryAtan2pifSplit (c : CertifiedAtan2pif) (hp : 0 ≤ c.p) (nf : Bool) (name thm : String) :
    TrySplit :=
  ⟨tryAtan2pif true c hp nf name thm, pnFn false nf name,
    (tryAtan2pif false c hp nf name thm).anyMode⟩

/-- A `_pN` program of `atan2pif` with FMA with the correctly rounded program on the rows
(`Mathri.Atanpi.F32.CR.Atan2Row.Any.anyFn`) in the directed modes. -/
def tryRow (c : CertifiedAtan2pif) (hp : 0 ≤ c.p) (name thm : String) : TryMode where
  F := Atanpi.atan2pif
  onRun f _ a := match a with
    | .cr => Atan2piSpec32CR fun y x => f (y, x)
    | .p n => Atan2piSpec32 (fun y x => f (y, x)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofAtan2pif c
  alt := CR.Atan2Row.Any.anyFn name
  anyMode m hm := by
    change Atan2piSpec32 (fun y x => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((CR.Atan2Row.Any.anyFn name).runM m y x) = false
      then (CR.Atan2Row.Any.anyFn name).runM m y x else c.fn.run y x) c.p
    have sp := fun (h : m ≠ .nearest) => CR.Atan2Row.Any.anyFn_spec name (hm.resolve_left h)
    refine ⟨fun y x hy hx y0 x0 => ?_, ends_patch c.sound.2 fun y x d => ?_⟩
    · dsimp only
      split_ifs with h
      · rcases sp h.1 y x with n | ⟨-, -, -, -, r⟩
        · exact (Bool.false_ne_true (h.2.symm.trans n)).elim
        · obtain ⟨f, e⟩ := r.err_ulp (by
            have h4 := Atan2.F32.P0.RowAny.abs_atan2R_le hy y0 x0
            have p3 := Real.pi_gt_three
            unfold atan2piR
            rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
            linarith only [h4, p3])
          exact ⟨f, e.trans (le_mul_of_one_le_left (le_trans (by positivity) (F32.ulp_ge _))
            (one_le_zpow₀ (by norm_num) hp))⟩
      · exact c.sound.1 y x hy hx y0 x0
    · split_ifs with h
      · rcases sp h.1 y x with n | ⟨a, b, a0, b0, -⟩
        · exact (Bool.false_ne_true (h.2.symm.trans n)).elim
        · exact (d ⟨a, b, a0, b0⟩).elim
      · rfl
  theorem_ := thm

/-- `mathri_atan2pif_cr` outside round-to-nearest without FMA (`nf`), or with it, a work version. -/
def atan2pifTryDir (nf : Bool) (name thm : String) : TryDir where
  k := .f32x2
  func := "atan2pif"
  F := .mk fun p : ℝ × ℝ => atan2piR p.1 p.2
  dom p := p.1 ≠ 0 ∧ p.2 ≠ 0
  alt := crFn nf true name
  anyMode m _ d := by
    change ExecFloat.Binary.isNaN ((crFn nf true name).runM m d.1 d.2) = true ∨ _
    rw [crFn_runM]
    refine (cr_spec nf true m d.1 d.2).imp_right fun ⟨fy, fx, y0, x0, r⟩ => ?_
    refine ⟨⟨fy, fx⟩, ⟨y0, x0⟩, ?_⟩
    change F32.IsRound m ((Erased.mk fun p : ℝ × ℝ => atan2piR p.1 p.2).out
      (F32.val d.1, F32.val d.2)) ((crFn nf true name).runM m d.1 d.2)
    rw [Erased.out_mk, crFn_runM]; exact r
  theorem_ := thm

/-- The FMA-free `mathri_atan2pif_cr` outside round-to-nearest. -/
def atan2pifDirNoFma : TryDir :=
  atan2pifTryDir true "mathri_atan2pif_cr_nofma_any" "Mathri.Atanpi.F32.Any.atan2pifDirNoFma"

/-! ## With FMA -/

def atan2pif_p0 : TryMode := tryRow F32.P0.Atan2Row.atan2pif_p0 (by decide)
  "mathri_atan2pif_p0_any" "Mathri.Atanpi.F32.Any.atan2pif_p0"
def atan2pif_p0_scalar : TryMode := tryRow F32.P0.Atan2Gen.p0 (by decide)
  "mathri_atan2pif_p0_scalar_any" "Mathri.Atanpi.F32.Any.atan2pif_p0_scalar"
def atan2pif_p3 : TryMode := tryRow F32.P3.Atan2Gen.atan2pif_p3 (by decide)
  "mathri_atan2pif_p3_any" "Mathri.Atanpi.F32.Any.atan2pif_p3"
def atan2pif_p6 : TryMode := tryRow F32.P6.Atan2Gen.atan2pif_p6 (by decide)
  "mathri_atan2pif_p6_any" "Mathri.Atanpi.F32.Any.atan2pif_p6"
def atan2pif_p12 : TryMode := tryRow F32.P12.Atan2Row.atan2pif_p12 (by decide)
  "mathri_atan2pif_p12_any" "Mathri.Atanpi.F32.Any.atan2pif_p12"

/-! ## Without FMA -/

namespace NoFma

def atan2pif_p0 : TrySplit := tryAtan2pifSplit F32.P0.NoFma.Atan2Row.atan2pif_p0 (by decide) true
  "mathri_atan2pif_p0_nofma_any" "Mathri.Atanpi.F32.Any.NoFma.atan2pif_p0"
def atan2pif_p2 : TryMode := tryAtan2pif false F32.P2.Atan2NoFma.atan2pif_p2 (by decide) true
  "mathri_atan2pif_p2_nofma_any" "Mathri.Atanpi.F32.Any.NoFma.atan2pif_p2"
def atan2pif_p12 : TryMode := tryAtan2pif true F32.P12.NoFma.Atan2Row.atan2pif_p12 (by decide) true
  "mathri_atan2pif_p12_nofma_any" "Mathri.Atanpi.F32.Any.NoFma.atan2pif_p12"
def atan2pif_p13 : TryMode := tryAtan2pif false F32.P13.Atan2NoFma.atan2pif_p13 (by decide) true
  "mathri_atan2pif_p13_nofma_any" "Mathri.Atanpi.F32.Any.NoFma.atan2pif_p13"

end NoFma

end Mathri.Atanpi.F32.Any
