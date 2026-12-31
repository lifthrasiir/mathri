/-
`atan2f` (and, with `pi`, `atan2pif`) correctly rounded in any rounding mode `m`, or NaN: on finite
`y ≠ 0`, `x ≠ 0`, the angle `t ± e` of `Mathri.Atan2.F32.AnyMode.Ziv` (divided by `pi` when `pi`),
`d = 2^-45 t + e`, and the common value of `s (t - d)` and `s (t + d)` rounded to binary32 in `m`,
`s` the sign of `y`. `atan2pif` is exact at `|y| = |x|`, where the two ends would differ: `±1/4` and
`±3/4` are returned there. NaN leaves the rest to the program of round-to-nearest.

`atan2fCrFn_runM` is what the program computes, `atan2M_spec` its result; `atan2fDir` is the
`TryDir` of `mathri_atan2f_cr`.
-/
module

public import Mathri.Atan2.F32.AnyMode.CrEnd
public import Mathri.Promise.Try
public import Mathri.Atan2.Spec
public import Mathri.F32.Directed
public import Mathri.F32.RndW
import Mathri.Atan.F32.AnyMode.Kernel
import Mathri.Atan2.F32.Spec
import Mathri.F32.Class
import Mathri.F32.RoundUlp
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeRound
import Mathri.F32.CellNeg

@[expose] public section

namespace Mathri.Atan2.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf nan32)
open Mathri.Real (atan2R)
open Mathri.Atan (atKIR atKFmaIR ofWM ofWM_spec wOne wPI2 wPI wOne_spec)
open Mathri.Atan.F32.Data (W)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `q0 = a/b`, `a <= b` the magnitudes. -/
def qM (m : Mode) (_ux ax ay : BitVec 32) : Binary64 :=
  div64M m (ofWM m (if decide (ax.toNat < ay.toNat) then ax else ay))
    (ofWM m (if decide (ax.toNat < ay.toNat) then ay else ax))

/-- The angle, over `pi` when `pi`. -/
def angM (nf : Bool) (m : Mode) (pi : Bool) (ux ax ay : BitVec 32) : Binary64 :=
  let t := tM nf m (decide (ux.toNat < (0x80000000#32).toNat)) (decide (ax.toNat < ay.toNat))
    (qM m ux ax ay)
  match pi with
  | false => t
  | true => mul64M m t (f64w wInvPi)

/-- Its error `e`. -/
def errM (m : Mode) (ux ax ay : BitVec 32) : Binary64 :=
  eM (qM m ux ax ay)

/-- `±1` by the sign of the word `uy`. -/
def sgnM (uy : BitVec 32) : Binary64 :=
  if decide (uy.toNat < (0x80000000#32).toNat) then f64w wOne else f64w wM1'

/-- Both finite and nonzero. -/
def domW (ax ay : BitVec 32) : Prop :=
  (ax - 1#32).toNat < (0x7f7fffff#32).toNat ∧ (ay - 1#32).toNat < (0x7f7fffff#32).toNat

instance (ax ay : BitVec 32) : Decidable (domW ax ay) := by unfold domW; infer_instance

/-- The exact value of `atan2pi` at `|y| = |x|`. -/
def diagM (m : Mode) (ux uy : BitVec 32) : Binary32 :=
  rndM m (mul64M m
    (if decide (ux.toNat < (0x80000000#32).toNat) then f64w wQ1 else f64w wQ3) (sgnM uy))

/-- The ending of `atan2` or of `atan2pi`. -/
def endM (m : Mode) (pi : Bool) (t e s r : Binary64) : Binary32 :=
  match pi with
  | false => zivM m s t e
  | true => zivPiM m s r t e

/-- The correctly rounded program. -/
def crM (nf : Bool) (m : Mode) (pi : Bool) (y x : Binary32) : Binary32 :=
  let ux := wordOf x
  let uy := wordOf y
  let ax := ux &&& 0x7fffffff#32
  let ay := uy &&& 0x7fffffff#32
  if domW ax ay then
    if pi = true ∧ ax = ay then diagM m ux uy
    else endM m pi (angM nf m pi ux ax ay) (errM m ux ax ay) (sgnM uy)
      (repM (decide (ux.toNat < (0x80000000#32).toNat)) (decide (ax.toNat < ay.toNat)))
  else nan32

/-! ## The program -/

/-- The ending on `[t, e, s, …]`. -/
def zivIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f32 :=
  .note (.rem "\nThe error of t is at most 2^-47 t + e/2: with d = 2^-45 t + e, the result is") <|
  .note (.rem "decided when s*(t - d) and s*(t + d) round to one float in the current mode.") <|
    .let_ "d" (.add64 (.mul64 (v# 0) (.f64 wE45)) (v# 1))
    (.let_ "lo" (.rnd (.mul64 (.sub64 (v# 1) (v# 0)) (v# 3)))
    (.ite (.eq (.bits (v# 0)) (.bits (.rnd (.mul64 (.add64 (v# 2) (v# 1)) (v# 4)))))
      (v# 0) (.ofBits (.word 0x7fc00000#32))))

/-- Over `pi` when `pi`. -/
def overPiIR {Γ : List Ty} (pi : Bool) (a : Exp Γ .f64) : Exp Γ .f64 :=
  match pi with
  | false => a
  | true => .mul64 a (.f64 wInvPi)

/-- `±1/4`, `±3/4` at `|y| = |x|` when `pi`, on `[ay, ax, uy, ux, …]`; else `k`. -/
def diagIR {Γ : List Ty} (pi : Bool) (k : Exp (.u32 :: .u32 :: .u32 :: .u32 :: Γ) .f32) :
    Exp (.u32 :: .u32 :: .u32 :: .u32 :: Γ) .f32 :=
  match pi with
  | false => k
  | true =>
    .note (.rem "|y| = |x|: atan2pi is +-1/4 or +-3/4, exact") <|
    .ite (.eq (v# 1) (v# 0))
      (.rnd (.mul64 (.ite (.ult (v# 3) (.word 0x80000000#32)) (.f64 wQ1) (.f64 wQ3))
        (.ite (.ult (v# 2) (.word 0x80000000#32)) (.f64 wOne) (.f64 wM1'))))
      k

/-- `zivPiM` or `zivM` on `[t, e, s, rep, …]`. -/
def endIR (pi : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f32 :=
  match pi with
  | false => zivIR
  | true =>
    .note (.rem "Next to 1/2 or 1, atan2pi is strictly on the side of rep, and rounds like it.") <|
    .ite (.lt64 (.mul64 (.sub64 (v# 0) (v# 3)) (.sub64 (v# 0) (v# 3))) (.f64 wT60))
      (.rnd (.mul64 (v# 3) (v# 2)))
      zivIR

/-- The angle over `pi` or not, and its error, on `[sy, xpos, q0, inv, …]`, then `k` on
`[t, e, sy, rep, …]`. -/
def angIR (nf pi : Bool) {τ : Ty}
    (k : ∀ {Γ' : List Ty}, Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ') τ) {Γ : List Ty} :
    Exp (.f64 :: .bool :: .f64 :: .bool :: Γ) τ :=
  .note (.rem "\nUse q0 - q0^3/3 for every q0 < 2^-12, in all four quadrants.") <|
  .note (.rem "Only the table path needs the extra 2^-47 in the error bound.") <|
  .let_ "tiny" (.lt64 (v# 2) (.f64 wT12))
  (.let_ "rep" (.ite (v# 4) (.ite (v# 2) (.f64 wHm) (.f64 wHp)) (.f64 wOm))
  (.let_ "s" (v# 2)
  (.let_ "e" (.ite (v# 2) (.f64 0) (.f64 wE))
  -- [t, e, s, rep, tiny, sy, xpos, q0, inv]
  (.let_ "t" (overPiIR pi
      (.let_ "q" (v# 6)
      (.let_ "k" (.ite (v# 4)
        (.sub64 (v# 0) (.mul64 (.mul64 (.mul64 (v# 0) (v# 0)) (v# 0)) (.f64 wThird)))
        (kIR nf))
      (.let_ "u" (.sub64 (.f64 wPI2) (v# 0))
      (.let_ "v" (.add64 (.f64 wPI2) (v# 1))
      (.let_ "w" (.sub64 (.f64 wPI) (v# 2))
        -- [w, v, u, k, q, e, s, rep, tiny, sy, xpos, q0, inv]
        (.ite (v# 10)
          (.ite (v# 12) (v# 2) (v# 3))
          (.ite (v# 12) (v# 1) (v# 0)))))))))
    k))))

/-- The shell on `[x, y]`: finite nonzero `x`, `y`, and `diag` at `|y| = |x|` when `pi`; then `k` on
`[t, e, sy, rep, …]`. -/
def shellIR (nf pi : Bool)
    (k : ∀ {Γ' : List Ty}, Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ') .f32) : Exp [.f32, .f32] .f32 :=
  .note (.rem "Only finite nonzero x and y; NaN leaves the rest to the round-to-nearest
      program.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "uy" (.bits (v# 2))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  (.ite (.ult (.isub (v# 1) (.word 1#32)) (.word 0x7f7fffff#32))
    (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
      (diagIR pi
        (.note (.rem "\nq0 = a/b in binary64, a <= b the magnitudes |x|, |y|. inv: |y| > |x|.") <|
        .let_ "a" (.ext (.ofBits (.ite (.ult (v# 1) (v# 0)) (v# 1) (v# 0))))
        (.let_ "b" (.ext (.ofBits (.ite (.ult (v# 2) (v# 1)) (v# 1) (v# 2))))
        (.let_ "inv" (.ult (v# 3) (v# 2))
        (.let_ "q0" (.div64 (v# 2) (v# 1))
        (.let_ "xpos" (.ult (v# 7) (.word 0x80000000#32))
        (.let_ "sy" (.ite (.ult (v# 7) (.word 0x80000000#32)) (.f64 wOne) (.f64 wM1'))
        (angIR nf pi k))))))))
      (.ofBits (.word 0x7fc00000#32)))
    (.ofBits (.word 0x7fc00000#32))))))

def crIR (nf pi : Bool) : Exp [.f32, .f32] .f32 := shellIR nf pi (endIR pi)

/-! ## The program computes the model -/

theorem angIR_evalM (nf pi : Bool) (m : Mode) (pool : Nat → Binary32) {τ : Ty}
    (k : ∀ {Γ' : List Ty}, Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ') τ)
    (F : Binary64 → Binary64 → Binary64 → Binary64 → τ.denote)
    (hk : ∀ {Γ' : List Ty} (t e s r : Binary64) (ρ : Env Γ'),
      k.evalM m pool (.cons t (.cons e (.cons s (.cons r ρ)))) = F t e s r)
    {Γ : List Ty} (sy q0 : Binary64) (xpos inv : Bool) (ρ : Env Γ) :
    (angIR nf pi k).evalM m pool (.cons sy (.cons xpos (.cons q0 (.cons inv ρ)))) =
      F (match pi with
          | false => tM nf m xpos inv q0
          | true => mul64M m (tM nf m xpos inv q0) (f64w wInvPi)) (eM q0) sy
        (repM xpos inv) := by
  cases pi <;>
  · simp only [angIR, overPiIR, Exp.evalM, Env.get, kIR_evalM, hk, decide_eq_true_eq]
    rfl

private theorem zivIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (t e s : Binary64)
    (ρ : Env Γ) : zivIR.evalM m pool (.cons t (.cons e (.cons s ρ))) = zivM m s t e := by
  simp only [zivIR, zivM, loM, hiM, dM, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

private theorem endIR_evalM (pi : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (t e s r : Binary64) (ρ : Env Γ) :
    (endIR pi).evalM m pool (.cons t (.cons e (.cons s (.cons r ρ)))) = endM m pi t e s r := by
  cases pi
  · exact zivIR_evalM m pool t e s _
  · simp only [endIR, Exp.evalM, Env.get, decide_eq_true_eq, zivIR_evalM]
    rfl

/-- The pool of `runM`. -/
local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

/-- The shell's value, for a continuation computing `F`. -/
theorem shellIR_evalM (nf pi : Bool) (m : Mode)
    (k : ∀ {Γ' : List Ty}, Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ') .f32)
    (F : Binary64 → Binary64 → Binary64 → Binary64 → Binary32)
    (hk : ∀ {Γ' : List Ty} (t e s r : Binary64) (ρ : Env Γ'),
      k.evalM m consts (.cons t (.cons e (.cons s (.cons r ρ)))) = F t e s r)
    (y x : Binary32) :
    (shellIR nf pi k).evalM m consts (.cons x (.cons y .nil)) =
      (let ux := wordOf x
      let uy := wordOf y
      let ax := ux &&& 0x7fffffff#32
      let ay := uy &&& 0x7fffffff#32
      if domW ax ay then
        if pi = true ∧ ax = ay then diagM m ux uy
        else F (angM nf m pi ux ax ay) (errM m ux ax ay) (sgnM uy)
          (repM (decide (ux.toNat < (0x80000000#32).toNat)) (decide (ax.toNat < ay.toNat)))
      else nan32) := by
  cases pi
  · simp only [shellIR, diagIR, Exp.evalM, Env.get, angIR_evalM nf false m consts k F hk,
      decide_eq_true_eq, Bool.false_eq_true, false_and, ite_false]
    unfold domW angM errM qM ofWM sgnM repM
    simp only [decide_eq_true_eq]
    rw [ite_and]
    rfl
  · simp only [shellIR, diagIR, Exp.evalM, Env.get, angIR_evalM nf true m consts k F hk,
      decide_eq_true_eq, true_and]
    unfold domW angM errM qM ofWM diagM sgnM repM
    simp only [decide_eq_true_eq]
    rw [ite_and]
    rfl

/-- The correctly rounded program. -/
def crFn (nf pi : Bool) (name : String) : Fn2 := ⟨name, crIR nf pi⟩

theorem crFn_runM (nf pi : Bool) (m : Mode) (name : String) (y x : Binary32) :
    (crFn nf pi name).runM m y x = crM nf m pi y x :=
  shellIR_evalM nf pi m (endIR pi) (endM m pi)
    (fun t e s r ρ => endIR_evalM pi m _ t e s r ρ) y x

/-! ## The result -/

private theorem third_one : Fin64 (f64w wM1') ∧ val (f64w wM1') = -1 := by
  obtain ⟨f, v⟩ := dec (w := wM1') (q := -1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem q_spec : (Fin64 (f64w wQ1) ∧ val (f64w wQ1) = 1 / 4) ∧
    (Fin64 (f64w wQ3) ∧ val (f64w wQ3) = 3 / 4) := by
  obtain ⟨f1, v1⟩ := dec (w := wQ1) (q := 1 / 4) (by decide +kernel)
  obtain ⟨f3, v3⟩ := dec (w := wQ3) (q := 3 / 4) (by decide +kernel)
  exact ⟨⟨f1, by rw [v1]; norm_num⟩, ⟨f3, by rw [v3]; norm_num⟩⟩

private theorem invPi_spec : Fin64 (f64w wInvPi) ∧ |val (f64w wInvPi) - 1 / Real.pi| ≤ 1 / 2 ^
    55 := by
  obtain ⟨f, v⟩ := dec (w := wInvPi) (q := 5734161139222659 / 18014398509481984)
    (by decide +kernel)
  refine ⟨f, ?_⟩
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  have p : (0 : ℝ) < Real.pi := Real.pi_pos
  have l : 1 / 3.14159265358979323847 ≤ 1 / Real.pi := one_div_le_one_div_of_le p b.le
  have h : 1 / Real.pi ≤ 1 / 3.14159265358979323846 :=
    one_div_le_one_div_of_le (by norm_num) a.le
  rw [v, abs_le]
  generalize 1 / Real.pi = r at l h ⊢
  norm_num at l h ⊢
  constructor <;> linarith only [l, h]

theorem sgn_spec (y : Binary32) :
    Sgn (sgnM (wordOf y)) ∧
      val (sgnM (wordOf y)) = if ExecFloat.Binary.toNatBits y < 2 ^ 31 then 1 else -1 := by
  have w : (wordOf y).toNat = ExecFloat.Binary.toNatBits y := Mathri.F32.word32_toNat y
  have c : (0x80000000#32).toNat = 2 ^ 31 := rfl
  unfold sgnM
  rw [w, c]
  by_cases h : ExecFloat.Binary.toNatBits y < 2 ^ 31
  · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
    obtain ⟨f, v⟩ := wOne_spec
    exact ⟨⟨f, .inl v⟩, v⟩
  · rw [ite_eq_right (by rwa [decide_eq_true_iff]), ite_eq_right h]
    exact ⟨⟨third_one.1, .inr third_one.2⟩, third_one.2⟩

/-- The words in the domain are those of finite nonzero floats. -/
theorem dom_iff (x : Binary32) :
    ((wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat ↔
      F32.Fin32 x ∧ F32.val x ≠ 0 := by
  have hw : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    Mathri.F32.word_abs_toNat _ (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have c1 : (1#32).toNat = 1 := rfl
  have c2 : (0x7f7fffff#32).toNat = 0x7f7fffff := rfl
  have key : ((wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
    rw [BitVec.toNat_sub, hw, c1, c2]
    omega
  rw [key]
  constructor
  · rintro ⟨h0, h1⟩
    have f := Mathri.F32.fin_of_magword h1
    exact ⟨f, (F32.val_word_sign x f).2.2.1 h0⟩
  · rintro ⟨f, v⟩
    have h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h =>
      v ((F32.val_word_sign x f).2.2.2 h)
    have h1 := (Mathri.F32.fin_iff_word x).1 f
    have h2 := Mathri.F32.bits32_lt x
    exact ⟨h0, by omega⟩

/-- What the shell's two magnitudes are. -/
theorem mags (m : Mode) {y x : Binary32} (hy : F32.Fin32 y) (hx : F32.Fin32 x)
    (hy0 : F32.val y ≠ 0) (hx0 : F32.val x ≠ 0) :
    let ux := wordOf x
    let ax := ux &&& 0x7fffffff#32
    let ay := wordOf y &&& 0x7fffffff#32
    let inv := decide (ax.toNat < ay.toNat)
    let xpos := decide (ux.toNat < (0x80000000#32).toNat)
    let a := ofWM m (if inv then ax else ay)
    let b := ofWM m (if inv then ay else ax)
    Fin64 a ∧ Fin64 b ∧ F32.OnGrid (val a) ∧ 0 < val a ∧ val b < 2 ^ (128 : ℤ) ∧ val a ≤ val b ∧
      atan2R (F32.val y) (F32.val x) =
        (if ExecFloat.Binary.toNatBits y < 2 ^ 31 then 1 else -1) *
          a2fG xpos inv (val a / val b) := by
  intro ux ax ay inv xpos a b
  obtain ⟨fX, vX, gX⟩ := ofWM_spec m hx
  obtain ⟨fY, vY, gY⟩ := ofWM_spec m hy
  have hX := abs_pos.2 hx0
  have hY := abs_pos.2 hy0
  have hX1 := F32.abs_val_lt x hx
  have hY1 := F32.abs_val_lt y hy
  have hxpos : xpos = true ↔ 0 < F32.val x := by
    have sign_nonneg := fun h => (F32.val_word_sign x hx).1 h
    have sign_nonpos := fun h => (F32.val_word_sign x hx).2.1 h
    have w : ux.toNat = ExecFloat.Binary.toNatBits x := Mathri.F32.word32_toNat x
    have c : (0x80000000#32).toNat = 2 ^ 31 := rfl
    simp only [xpos, w, c, decide_eq_true_iff]
    constructor
    · intro h; exact lt_of_le_of_ne (sign_nonneg h) (Ne.symm hx0)
    · intro h; by_contra g; have := sign_nonpos (not_lt.1 g); linarith only [this, h]
  have hwx : ax.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    Mathri.F32.word_abs_toNat _ (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hwy : ay.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31 :=
    Mathri.F32.word_abs_toNat _ (ExecFloat.Binary.toModel y).toNatBits_lt_two_pow
  have hfacts : Fin64 a ∧ Fin64 b ∧ F32.OnGrid (val a) ∧
      val a = (if inv then |F32.val x| else |F32.val y|) ∧
      val b = (if inv then |F32.val y| else |F32.val x|) ∧ val a ≤ val b := by
    cases hi : inv
    · have hle : ExecFloat.Binary.toNatBits y % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
        have : ¬ ax.toNat < ay.toNat := by simpa [inv] using hi
        omega
      simp only [a, b, hi, Bool.false_eq_true, ite_false]
      exact ⟨fY, fX, gY, vY, vX, by rw [vY, vX]; exact abs_mono32 hy hx hle⟩
    · have hle : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 := by
        have : ax.toNat < ay.toNat := by simpa [inv] using hi
        omega
      simp only [a, b, hi, ite_true]
      exact ⟨fX, fY, gX, vX, vY, by rw [vX, vY]; exact abs_mono32 hx hy hle⟩
  obtain ⟨fa, fb, ga, va, vb, hab⟩ := hfacts
  have a0 : 0 < val a := by rw [va]; split_ifs <;> assumption
  have b1 : val b < 2 ^ (128 : ℤ) := by rw [vb]; split_ifs <;> assumption
  have hG := a2fG_eq hx0 hy0 xpos inv hxpos
  rw [← va, ← vb] at hG
  refine ⟨fa, fb, ga, a0, b1, hab, ?_⟩
  rw [atan2R_sgn hy hy0 hx0, hG]

/-- **The angle** of the program: within `t/2^47 + e/2` of `|atan2(y, x)|`, over `pi` when `pi`. -/
theorem ang_spec (nf pi : Bool) (m : Mode) {y x : Binary32} (hy : F32.Fin32 y) (hx : F32.Fin32 x)
    (hy0 : F32.val y ≠ 0) (hx0 : F32.val x ≠ 0) :
    let ux := wordOf x
    let ax := ux &&& 0x7fffffff#32
    let ay := wordOf y &&& 0x7fffffff#32
    let t := angM nf m pi ux ax ay
    let e := errM m ux ax ay
    ∃ A : ℝ, (match pi with
        | false => atan2R (F32.val y) (F32.val x)
        | true => atan2R (F32.val y) (F32.val x) / Real.pi) = val (sgnM (wordOf y)) * A ∧
      Fin64 t ∧ Fin64 e ∧ |val t - A| ≤ val t / 2 ^ 47 + val e / 2 ∧ 0 ≤ val e ∧
      val e ≤ 1 / 2 ^ 46 ∧ val e ≤ val t * (8 / 10) ∧ val e ≤ val t / 2 ^ 26 ∧ val t ≤ 4 ∧
      (pi = true → Fin64 (repM (decide (ux.toNat < (0x80000000#32).toNat))
          (decide (ax.toNat < ay.toNat))) ∧
        Side (val (repM (decide (ux.toNat < (0x80000000#32).toNat))
          (decide (ax.toNat < ay.toNat)))) A) ∧ 1 / 2 ^ 310 ≤ val t := by
  intro ux ax ay t e
  obtain ⟨fa, fb, ga, a0, b1, hab, hA⟩ := mags m hy hx hy0 hx0
  obtain ⟨ft, fe, h, e0, e1, e2, t4, t3⟩ := tM_spec nf m fa fb ga a0 b1 hab
    (decide (ux.toNat < (0x80000000#32).toNat)) (decide (ax.toNat < ay.toNat))
  rw [(sgn_spec y).2]
  change Fin64 (tM nf m _ _ (qM m ux ax ay)) at ft
  change Fin64 e at fe
  change |val (tM nf m _ _ (qM m ux ax ay)) - _| ≤
    val (tM nf m _ _ (qM m ux ax ay)) / 2 ^ 48 + val e / 2 at h
  change 0 ≤ val e at e0
  change val e ≤ _ at e1
  change 2 ^ 28 * val e ≤ val (tM nf m _ _ (qM m ux ax ay)) at e2
  change val (tM nf m _ _ (qM m ux ax ay)) ≤ 4 at t4
  change 1 / 2 ^ 300 ≤ val (tM nf m _ _ (qM m ux ax ay)) at t3
  generalize hT : tM nf m (decide (ux.toNat < (0x80000000#32).toNat))
    (decide (ax.toNat < ay.toNat)) (qM m ux ax ay) = T at ft h e2 t4 t3
  have tT : t = match pi with
      | false => T
      | true => mul64M m T (f64w wInvPi) := by
    cases pi <;> (rw [← hT]; rfl)
  have side : ∀ xpos inv : Bool, Fin64 (repM xpos inv) ∧
      Side (val (repM xpos inv)) (a2fG xpos inv (val (ofWM m (if decide (ax.toNat < ay.toNat)
        then ax else ay)) / val (ofWM m (if decide (ax.toNat < ay.toNat) then ay else ax))) /
          Real.pi) := by
    intro xpos inv
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = val (ofWM m (if decide (ax.toNat < ay.toNat) then ax else ay)) /
        val (ofWM m (if decide (ax.toNat < ay.toNat) then ay else ax)) := ⟨_, rfl⟩
    rw [← hQ]
    have Q0 : 0 < Q := by rw [hQ]; exact div_pos a0 (a0.trans_le hab)
    have Q1 : Q ≤ 1 := by rw [hQ, div_le_one (a0.trans_le hab)]; exact hab
    have A0 : 0 < Real.arctan Q := by
      have := Real.arctan_strictMono Q0; rwa [Real.arctan_zero] at this
    have A4 : Real.arctan Q ≤ Real.pi / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone Q1
    have p0 := Real.pi_pos
    have hm : Fin64 (f64w wHm) ∧ val (f64w wHm) = 1 / 2 - 1 / 2 ^ 31 := by
      obtain ⟨f, v⟩ := dec (w := wHm) (q := 1 / 2 - 1 / 2 ^ 31) (by decide +kernel)
      exact ⟨f, by rw [v]; norm_num⟩
    have hp : Fin64 (f64w wHp) ∧ val (f64w wHp) = 1 / 2 + 1 / 2 ^ 31 := by
      obtain ⟨f, v⟩ := dec (w := wHp) (q := 1 / 2 + 1 / 2 ^ 31) (by decide +kernel)
      exact ⟨f, by rw [v]; norm_num⟩
    have om : Fin64 (f64w wOm) ∧ val (f64w wOm) = 1 - 1 / 2 ^ 31 := by
      obtain ⟨f, v⟩ := dec (w := wOm) (q := 1 - 1 / 2 ^ 31) (by decide +kernel)
      exact ⟨f, by rw [v]; norm_num⟩
    unfold repM Side a2fG
    cases xpos <;> cases inv <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · refine ⟨om.1, .inr (.inr ⟨om.2, ?_⟩)⟩
      rw [div_lt_one p0]; linarith only [A0]
    · refine ⟨hp.1, .inr (.inl ⟨hp.2, ?_⟩)⟩
      rw [lt_div_iff₀ p0]; linarith only [A0]
    · refine ⟨om.1, .inr (.inr ⟨om.2, ?_⟩)⟩
      rw [div_lt_one p0]; linarith only [A4, p0]
    · refine ⟨hm.1, .inl ⟨hm.2, ?_⟩⟩
      rw [div_lt_iff₀ p0]; linarith only [A0]
  have side' := side (decide (ux.toNat < (0x80000000#32).toNat))
    (decide (ax.toNat < ay.toNat))
  generalize a2fG _ _ _ = G at h hA side'
  have T0 : 0 ≤ val T := le_trans (by positivity) e2
  cases pi
  · refine ⟨G, hA, ?_⟩
    have tT' : t = T := tT
    rw [tT']
    have low : (1 : ℝ) / 2 ^ 310 ≤ val T := le_trans (by norm_num) t3
    refine ⟨ft, fe, h.trans ?_, e0, e1, ?_, ?_, t4, fun c => absurd c Bool.false_ne_true, low⟩
    · norm_num; linarith only [T0]
    · norm_num at e2 ⊢; linarith only [e2, e0]
    · norm_num at e2 ⊢; linarith only [e2, e0]
  · have tT' : t = mul64M m T (f64w wInvPi) := tT
    refine ⟨G / Real.pi, by rw [hA, mul_div_assoc], ?_⟩
    rw [tT']
    obtain ⟨fc, ec⟩ := invPi_spec
    have p3 := Real.pi_gt_d2
    have p4 := Real.pi_lt_d4
    have p0 := Real.pi_pos
    have r1 : 318 / 1000 ≤ 1 / Real.pi := by
      rw [le_div_iff₀ p0]; norm_num at p4 ⊢; linarith only [p4]
    have r2 : 1 / Real.pi ≤ 319 / 1000 := by
      rw [div_le_iff₀ p0]; norm_num at p3 ⊢; linarith only [p3]
    have dG : G / Real.pi = G * (1 / Real.pi) := by ring
    rw [dG]
    obtain ⟨r, hr⟩ : ∃ r, r = 1 / Real.pi := ⟨_, rfl⟩
    rw [← hr] at r1 r2 ec ⊢
    have ec' := abs_le.1 ec
    generalize hc : f64w wInvPi = C at fc ec ec' ⊢
    have cl : 317 / 1000 ≤ val C := by
      norm_num at ec' r1 ⊢; linarith only [ec'.1, r1]
    have cu : val C ≤ 320 / 1000 := by
      norm_num at ec' r2 ⊢; linarith only [ec'.2, r2]
    have eta : (η : ℝ) ≤ 1 / 2 ^ 900 := eta_small
    have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
    -- `T` is `0` or at least `2^-300`
    have pr0 : 0 ≤ val T * val C := mul_nonneg T0 (le_trans (by norm_num) cl)
    have pr4 : val T * val C ≤ 4 * (320 / 1000) :=
      mul_le_mul t4 cu (le_trans (by norm_num) cl) (by norm_num)
    obtain ⟨fm, em⟩ := mulM_err m ft fc (by
      rw [abs_of_nonneg pr0]
      exact le_trans (pr4.trans (by norm_num : (4 : ℝ) * (320 / 1000) ≤ 2 ^ (1 : ℤ)))
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    change Fin64 (mul64M m T C) at fm
    change |val (mul64M m T C) - _| ≤ _ at em
    rw [abs_of_nonneg pr0, hu] at em
    have em' := abs_le.1 em
    have eq : 2 * (η : ℝ) ≤ val T / 2 ^ 500 := by
      have : (1 : ℝ) / 2 ^ 300 / 2 ^ 500 ≤ val T / 2 ^ 500 :=
        div_le_div_of_nonneg_right t3 (by positivity)
      refine le_trans ?_ this
      norm_num at eta ⊢
    generalize (η : ℝ) = h' at em' eq
    generalize val (mul64M m T C) = M at em' ⊢
    have Mlo : val T * (316 / 1000) ≤ M := by
      have a := mul_le_mul_of_nonneg_left cl T0
      norm_num at em' eq a pr0 ⊢
      linarith only [em'.1, eq, a, pr0, T0]
    have Mhi : M ≤ val T * (321 / 1000) := by
      have a := mul_le_mul_of_nonneg_left cu T0
      norm_num at em' eq a pr0 ⊢
      linarith only [em'.2, eq, a, T0]
    have low : (1 : ℝ) / 2 ^ 310 ≤ M := by
      have a : (1 : ℝ) / 2 ^ 310 ≤ 1 / 2 ^ 300 * (316 / 1000) := by norm_num
      exact a.trans (le_trans (mul_le_mul_of_nonneg_right t3 (by norm_num)) Mlo)
    refine ⟨fm, fe, ?_, e0, e1, ?_, ?_, ?_, fun _ => by rwa [dG, ← hr] at side', low⟩
    · have d1 : |M - val T * val C| ≤ val T / 2 ^ 52 := by
        have a := mul_le_mul_of_nonneg_left cu T0
        rw [abs_le]
        norm_num at em' eq a pr0 ⊢
        constructor <;> linarith only [em'.1, em'.2, eq, a, T0, pr0]
      have d2 : |val T * val C - val T * r| ≤ val T / 2 ^ 55 := by
        rw [← mul_sub, abs_mul, abs_of_nonneg T0]
        exact (mul_le_mul_of_nonneg_left ec T0).trans (le_of_eq (by ring))
      have d3 : |val T * r - G * r| ≤ (val T / 2 ^ 48 + val e / 2) * (319 / 1000) := by
        have r0 : 0 ≤ r := le_trans (by norm_num) r1
        rw [← sub_mul, abs_mul, abs_of_nonneg r0]
        exact mul_le_mul h r2 r0 (by
          have := div_nonneg T0 (by positivity : (0 : ℝ) ≤ 2 ^ 48)
          linarith only [this, e0])
      have t1 := abs_sub_le M (val T * val C) (val T * r)
      have t2 := abs_sub_le M (val T * r) (G * r)
      norm_num at d1 d2 d3 t1 t2 Mlo ⊢
      linarith only [d1, d2, d3, t1, t2, Mlo, e0, T0]
    · norm_num at e2 ⊢
      linarith only [e2, Mlo, e0, T0]
    · norm_num at e2 ⊢
      linarith only [e2, Mlo, e0, T0]
    · linarith only [Mhi, t4]

/-- **The program** is NaN, or on finite nonzero arguments `atan2(y, x)` (over `pi` when `pi`)
rounded in `m`. -/
theorem cr_spec (nf pi : Bool) (m : Mode) (y x : Binary32) :
    ExecFloat.Binary.isNaN (crM nf m pi y x) = true ∨
      F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        F32.IsRound m (match pi with
          | false => atan2R (F32.val y) (F32.val x)
          | true => atan2R (F32.val y) (F32.val x) / Real.pi) (crM nf m pi y x) := by
  unfold crM
  dsimp only
  by_cases d : domW (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32)
  swap
  · rw [ite_eq_right d]; exact .inl Mathri.F32.nan32_isNaN
  rw [ite_eq_left d]
  obtain ⟨fx, x0⟩ := (dom_iff x).1 d.1
  obtain ⟨fy, y0⟩ := (dom_iff y).1 d.2
  by_cases c : pi = true ∧ wordOf x &&& 0x7fffffff#32 = wordOf y &&& 0x7fffffff#32
  · rw [ite_eq_left c]
    obtain ⟨hp, he⟩ := c
    subst hp
    right
    refine ⟨fy, fx, y0, x0, ?_⟩
    dsimp only
    obtain ⟨fa, fb, -, a0, -, -, hA⟩ := mags m fy fx y0 x0
    have inv : decide ((wordOf x &&& 0x7fffffff#32).toNat <
        (wordOf y &&& 0x7fffffff#32).toNat) = false := by
      rw [he]; simp
    rw [inv] at fa fb a0 hA
    simp only [Bool.false_eq_true, ite_false] at fa fb a0 hA
    rw [he, div_self a0.ne'] at hA
    obtain ⟨s, sv⟩ := sgn_spec y
    rw [hA, ← sv, mul_div_assoc]
    unfold diagM
    obtain ⟨⟨f1, v1⟩, ⟨f3, v3⟩⟩ := q_spec
    have p0 := Real.pi_ne_zero
    cases hx : decide ((wordOf x).toNat < (0x80000000#32).toNat)
    · have G : a2fG false false 1 / Real.pi = val (f64w wQ3) := by
        rw [v3]; simp [a2fG, Real.arctan_one]; field_simp; ring
      simp only [Bool.false_eq_true, ite_false]
      rw [G]
      exact sign_bracket m f3 f3 s (by rw [v3]; norm_num) le_rfl le_rfl (by rw [v3]; norm_num) rfl
    · have G : a2fG true false 1 / Real.pi = val (f64w wQ1) := by
        rw [v1]; simp [a2fG, Real.arctan_one]; field_simp
      simp only [ite_true]
      rw [G]
      exact sign_bracket m f1 f1 s (by rw [v1]; norm_num) le_rfl le_rfl (by rw [v1]; norm_num) rfl
  rw [ite_eq_right c]
  obtain ⟨A, hA, ft, fe, h, e0, e1, e2, -, t4, side, tl⟩ := ang_spec nf pi m fy fx y0 x0
  have s := (sgn_spec y).1
  cases pi
  · rcases zivM_spec m s ft fe h e0 e1 e2 t4 tl with n | r
    · exact .inl n
    · exact .inr ⟨fy, fx, y0, x0, by dsimp only at hA ⊢; rw [hA]; exact r⟩
  · rcases zivPiM_spec m s (side rfl).1 ft fe (side rfl).2 h e0 e1 e2 t4 tl with n | r
    · exact .inl n
    · exact .inr ⟨fy, fx, y0, x0, by dsimp only at hA ⊢; rw [hA]; exact r⟩

/-- A successful rounding test gives the one-ulp bound needed by every pN tier.
The pN fallback is its ordinary nearest program, so no accurate-path assumption is needed. -/
theorem cr_faithful (nf pi : Bool) (m : Mode) (y x : Binary32) :
    ExecFloat.Binary.isNaN (crM nf m pi y x) = true ∨
      F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        F32.Fin32 (crM nf m pi y x) ∧
        (let v := if pi then atan2R (F32.val y) (F32.val x) / Real.pi
                  else atan2R (F32.val y) (F32.val x)
         |F32.val (crM nf m pi y x) - v| ≤ F32.ulp v) := by
  refine (cr_spec nf pi m y x).imp_right fun ⟨fy, fx, y0, x0, h⟩ => ?_
  have h4 : |atan2R (F32.val y) (F32.val x)| ≤ 4 := by
    obtain ⟨lo, hi⟩ := a2fF_bnd (F32.val y) (F32.val x)
    rw [atan2R_sgn fy y0 x0, abs_mul, abs_of_nonneg lo]
    split <;> simpa using hi
  refine ⟨fy, fx, y0, x0, ?_⟩
  cases pi
  · exact h.err_ulp h4
  · refine h.err_ulp ?_
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
    linarith only [h4, Real.pi_gt_three]

/-- At `|y| = |x|` the value of `atan2pi` is exact. -/
theorem diag_spec (m : Mode) {y x : Binary32} (hy : F32.Fin32 y) (hx : F32.Fin32 x)
    (hy0 : F32.val y ≠ 0) (hx0 : F32.val x ≠ 0)
    (he : wordOf x &&& 0x7fffffff#32 = wordOf y &&& 0x7fffffff#32) :
    F32.Fin32 (diagM m (wordOf x) (wordOf y)) ∧
      F32.val (diagM m (wordOf x) (wordOf y)) =
        atan2R (F32.val y) (F32.val x) / Real.pi := by
  obtain ⟨-, -, -, a0, -, -, hA⟩ := mags m hy hx hy0 hx0
  have inv : decide ((wordOf x &&& 0x7fffffff#32).toNat <
      (wordOf y &&& 0x7fffffff#32).toNat) = false := by
    rw [he]; simp
  rw [inv] at a0 hA
  simp only [Bool.false_eq_true, ite_false] at a0 hA
  rw [he, div_self a0.ne'] at hA
  obtain ⟨s, sv⟩ := sgn_spec y
  rw [hA, ← sv, mul_div_assoc]
  unfold diagM
  obtain ⟨⟨f1, v1⟩, ⟨f3, v3⟩⟩ := q_spec
  have p0 := Real.pi_ne_zero
  have exact_ : ∀ (c : Binary64) (n : ℤ), Fin64 c → val c = n * 2 ^ (-2 : ℤ) → |n| < 2 ^ 24 →
      0 < val c → val c ≤ 1 →
      F32.Fin32 (rndM m (mul64M m c (sgnM (wordOf y)))) ∧
        F32.val (rndM m (mul64M m c (sgnM (wordOf y)))) =
          val (sgnM (wordOf y)) * val c := by
    intro c n fc vc hn c0 c1
    obtain ⟨fm, vm⟩ := mul_sign m fc (by rw [abs_of_pos c0]; linarith only [c1]) s
    have g : F32.OnGrid (val c * val (sgnM (wordOf y))) := by
      have g0 : F32.OnGrid (val c) := vc ▸ F32.onGrid_of_int n (-2) hn (by norm_num)
      rcases s.2 with e | e <;> rw [e]
      · rwa [mul_one]
      · rw [mul_neg_one]; exact F32.onGrid_neg g0
    have b : |val (mul64M m c (sgnM (wordOf y)))| ≤ F32.maxR := by
      refine le_trans ?_ maxR_ge
      rw [vm]
      rcases s.2 with e | e <;> rw [e] <;> simp [abs_of_pos c0] <;> linarith only [c1]
    obtain ⟨h1, -⟩ := Model.cast_finite_roundAt F32.fmt_ieee m fm b
    refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
    rw [rndM_roundAt m fm b, vm, mul_comm (val (sgnM _))]
    exact Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 g) m
  cases hx' : decide ((wordOf x).toNat < (0x80000000#32).toNat)
  · have G : a2fG false false 1 / Real.pi = val (f64w wQ3) := by
      rw [v3]; simp [a2fG, Real.arctan_one]; field_simp; ring
    simp only [Bool.false_eq_true, ite_false]
    rw [G]
    exact exact_ _ 3 f3 (by rw [v3]; norm_num) (by norm_num) (by rw [v3]; norm_num)
      (by rw [v3]; norm_num)
  · have G : a2fG true false 1 / Real.pi = val (f64w wQ1) := by
      rw [v1]; simp [a2fG, Real.arctan_one]; field_simp
    simp only [ite_true]
    rw [G]
    exact exact_ _ 1 f1 (by rw [v1]; norm_num) (by norm_num) (by rw [v1]; norm_num)
      (by rw [v1]; norm_num)

/-! ## `atan2f` -/

/-- `mathri_atan2f_cr` outside round-to-nearest: with FMA, or without (`nf`). -/
def atan2fTryDir (nf : Bool) (name thm : String) : TryDir where
  k := .f32x2
  func := "atan2f"
  F := .mk fun p : ℝ × ℝ => atan2R p.1 p.2
  dom p := p.1 ≠ 0 ∧ p.2 ≠ 0
  alt := crFn nf false name
  anyMode m _ d := by
    change ExecFloat.Binary.isNaN ((crFn nf false name).runM m d.1 d.2) = true ∨ _
    rw [crFn_runM]
    refine (cr_spec nf false m d.1 d.2).imp_right fun ⟨fy, fx, y0, x0, r⟩ => ?_
    refine ⟨⟨fy, fx⟩, ⟨y0, x0⟩, ?_⟩
    change F32.IsRound m ((Erased.mk fun p : ℝ × ℝ => atan2R p.1 p.2).out (F32.val d.1, F32.val
        d.2)) ((crFn nf false name).runM m d.1 d.2)
    rw [Erased.out_mk, crFn_runM]; exact r
  theorem_ := thm

def atan2fDir : TryDir := atan2fTryDir false "mathri_atan2f_cr_any" "Mathri.Atan2.Any.atan2fDir"

/-- The FMA-free `mathri_atan2f_cr` outside round-to-nearest. -/
def atan2fDirNoFma : TryDir :=
  atan2fTryDir true "mathri_atan2f_cr_nofma_any" "Mathri.Atan2.Any.atan2fDirNoFma"

end Mathri.Atan2.Any
