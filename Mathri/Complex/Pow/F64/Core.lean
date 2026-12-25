/-
The binary64 complex powers, one program for the four functions (`coreFn`): `cexp(w·clog(z))`, or with
`clog1p`, from any `clog`, `clog1p` and `cexp` within 8 ulp in each part.

* The parts of `w·ℓ` are plain products and sums: their errors are relative to `|w|·|ℓ|`, as the
  promise is.
* At `x = 1` and `|y| < 2^-500` the logarithm is `iy` (`logF`): a subnormal `y` has no relative
  accuracy that a general `clog` promises, and `w` may be `2^1023`.
* The special values are in a function of their own (`specialE`).
-/
module

public import Mathri.Complex.Pow.Spec
public import Mathri.Complex.Exp.Spec
public import Mathri.Complex.Log.F64.Near

@[expose] public section

namespace Mathri.Complex.Pow.F64

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Log (off absE absF)

/-! ## The program -/

def andE {Γ : List Ty} (a b : Exp Γ .bool) : Exp Γ .bool := .ite a b (.bconst false)
def orE {Γ : List Ty} (a b : Exp Γ .bool) : Exp Γ .bool := .ite a (.bconst true) b
def notE {Γ : List Ty} (a : Exp Γ .bool) : Exp Γ .bool := .ite a (.bconst false) (.bconst true)

/-- `x = 0`, or `1 + x = 0`. -/
def zeroUE {Γ : List Ty} (one : Bool) (x : Exp Γ .f64) : Exp Γ .bool :=
  if one then .eq (.bits64 x) (.word 0xbff0000000000000#64) else isZero64E x

/-- `z` is finite and `u = z` or `1 + z` is not zero. -/
def regE {Γ : List Ty} (one : Bool) (x y : Exp Γ .f64) : Exp Γ .bool :=
  andE (andE (isFin64E x) (isFin64E y)) (notE (andE (zeroUE one x) (isZero64E y)))

/-- `w` is finite and not zero. -/
def expE {Γ : List Ty} (c d : Exp Γ .f64) : Exp Γ .bool :=
  andE (andE (isFin64E c) (isFin64E d)) (notE (andE (isZero64E c) (isZero64E d)))

/-- A call of a complex function. Its copy in C is named after the parts it works on, as the header
declares the name itself on complex numbers. -/
def callC {Γ : List Ty} (f : Fn2DI) (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (f.name ++ "_parts") .dontCare f.body (.tcons a (.tcons b .tnil))
    (params := ["x", "y"])

/-- `log u` in the context `[d, c, y, x]`. -/
def logE (one : Bool) (lg : Fn2DI) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  if one then callC lg (v# 3) (v# 2)
  else .note (.rem "x = 1, |y| < 2^-500: log(1 + iy) = iy") <|
    .ite (.expect (andE (.eq (.bits64 (v# 3)) (.word 0x3ff0000000000000#64))
      (.lt64 (absE (.succ (.succ .zero))) (.f64 0x20b0000000000000))) false)
    (pairE (.f64 0) (v# 2)) (callC lg (v# 3) (v# 2))

/-- `exp(w·log u)` in the context `[d, c, y, x]`; under the `unpack`, `[Q, P, d, c, y, x]`. -/
def mainE (one : Bool) (lg ex : Fn2DI) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "the power: exp(w*(P + iQ)), P + iQ = log z") <|
  .unpack (names := ["P", "Q"]) (logE one lg)
    (callC ex (.sub64 (.mul64 (v# 3) (v# 1)) (.mul64 (v# 2) (v# 0)))
      (.add64 (.mul64 (v# 3) (v# 0)) (.mul64 (v# 2) (v# 1))))

/-- The words of `1`, `+∞` and a NaN. -/
def wOneW : ℕ := 0x3ff0000000000000
def wInfW : ℕ := 0x7ff0000000000000
def wNaNW : ℕ := 0x7ff8000000000000

/-- NaN + i NaN in the context `[d, c, y, x]`, raising invalid unless an argument is a NaN. -/
def nan2E : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "q" (.flag .invalid
    (.add64 (.add64 (.mul64 (v# 3) (.f64 0)) (.mul64 (v# 2) (.f64 0)))
      (.add64 (.mul64 (v# 1) (.f64 0)) (.mul64 (v# 0) (.f64 0)))) (.f64 wNaNW))
    (pairE (v# 0) (v# 0))

/-- The value where the power is 0 for `p`, infinite (`i`) for `q`, else NaN. -/
def limE (p q : Exp [.f64, .f64, .f64, .f64] .bool) (i : Exp [.f64, .f64, .f64, .f64] .f64) :
    Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .ite p (pairE (.f64 0) (.f64 0)) (.ite q (pairE i (.f64 wNaNW)) nan2E)

/-- `z` is finite; `z` has an infinite part. -/
def finZE : Exp [.f64, .f64, .f64, .f64] .bool := andE (isFin64E (v# 3)) (isFin64E (v# 2))
def infZE : Exp [.f64, .f64, .f64, .f64] .bool := orE (isInf64E (v# 3)) (isInf64E (v# 2))

/-- `w` is finite; it is zero. -/
def finWE : Exp [.f64, .f64, .f64, .f64] .bool := andE (isFin64E (v# 1)) (isFin64E (v# 0))
def zeroWE : Exp [.f64, .f64, .f64, .f64] .bool := andE (isZero64E (v# 1)) (isZero64E (v# 0))

/-- `Re w > 0`; `Re w < 0`. -/
def posE : Exp [.f64, .f64, .f64, .f64] .bool := .lt64 (.f64 0) (v# 1)
def negE : Exp [.f64, .f64, .f64, .f64] .bool := .lt64 (v# 1) (.f64 0)

/-- The special values for a finite `w ≠ 0`. -/
def restE : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "w finite, nonzero: 0, infinity or NaN by the sign of Re w, for an infinite or zero base") <|
  .ite infZE (limE negE posE (.f64 wInfW))
    (.ite finZE (limE posE negE (.flag .divByZero (v# 2) (.f64 wInfW))) nan2E)

/-- The value for `w = 0`. -/
def unitE (powr : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  if powr then .ite (regE false (v# 3) (v# 2)) (pairE (.f64 wOneW) (.f64 0)) nan2E
  else pairE (.f64 wOneW) (.f64 0)

/-- Whatever `mainE` is not for, in the context `[d, c, y, x]`. -/
def specialE (powr : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "w infinite or NaN: NaN; w = 0: the power is 1 (cpowr: NaN for z zero or infinite)") <|
  .ite finWE (.ite zeroWE (unitE powr) restE) nan2E

/-- `u^w`; `sp` is the name of the function of the special values. -/
def coreE (one powr : Bool) (sp : String) (lg ex : Fn2DI) :
    Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "z and w = u + iv finite, z and w not zero; else the special values") <|
  .ite (.expect (andE (expE (v# 1) (v# 0)) (regE one (v# 3) (v# 2))) true) (mainE one lg ex)
    (.call (ps := [.f64, .f64, .f64, .f64]) sp .cold (specialE powr)
      (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
      (params := ["x", "y", "u", "v"]))

/-- `cpow` (`powr = false`) and `cpowr` on a `clog` and a `cexp`. -/
def coreFn (name : String) (one powr : Bool) (sp : String) (lg ex : Fn2DI) : Fn4DI where
  name := name
  body := coreE one powr sp lg ex

/-! ## Its meaning -/

/-- `log u` as computed. -/
def logF (one : Bool) (lg : Binary64 → Binary64 → Binary64 × Binary64) (x y : Binary64) :
    Binary64 × Binary64 :=
  if one = false ∧ x = d64 0x3ff0000000000000 ∧ absF y < d64 0x20b0000000000000 then (d64 0, y)
  else lg x y

/-- `z` is finite and `u ≠ 0`. -/
def Reg (one : Bool) (x y : Binary64) : Prop :=
  Fin64 x ∧ Fin64 y ∧ (off one + val x ≠ 0 ∨ val y ≠ 0)

/-- `w` is finite. -/
def FinW (c d : Binary64) : Prop := Fin64 c ∧ Fin64 d

/-- `w ≠ 0`. -/
def NzW (c d : Binary64) : Prop := val c ≠ 0 ∨ val d ≠ 0

section

variable {Γ : List Ty} {ρ : Env Γ}

theorem ite_t {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} (h : b.eval ρ = true) :
    (Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

theorem ite_f {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} (h : ¬ b.eval ρ = true) :
    (Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

theorem andE_iff {a b : Exp Γ .bool} :
    (andE a b).eval ρ = true ↔ a.eval ρ = true ∧ b.eval ρ = true := by
  change (if a.eval ρ = true then b.eval ρ else false) = true ↔ _
  cases a.eval ρ <;> simp

theorem orE_iff {a b : Exp Γ .bool} :
    (orE a b).eval ρ = true ↔ a.eval ρ = true ∨ b.eval ρ = true := by
  change (if a.eval ρ = true then true else b.eval ρ) = true ↔ _
  cases a.eval ρ <;> simp

theorem notE_iff {a : Exp Γ .bool} : (notE a).eval ρ = true ↔ ¬ a.eval ρ = true := by
  change (if a.eval ρ = true then false else true) = true ↔ _
  cases a.eval ρ <;> simp

theorem expE_iff {c d : Exp Γ .f64} :
    (expE c d).eval ρ = true ↔ FinW (c.eval ρ) (d.eval ρ) ∧ NzW (c.eval ρ) (d.eval ρ) := by
  unfold expE FinW NzW
  rw [andE_iff, andE_iff, notE_iff, andE_iff, isFin64E_iff, isFin64E_iff, isZero64E_iff,
    isZero64E_iff]
  tauto

/-- A nonzero value has one word. -/
theorem eq_of_val {x w : Binary64} (h : val x = val w) (h0 : val w ≠ 0) : x = w := by
  have := Formats.BinaryInterchange.Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel w) h (fun h' => h0 (h.symm.trans h'))
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← ExecFloat.Binary.ofNatBits_toNatBits w]
  change ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toModel x).bits.toNat = _
  rw [this]; rfl

theorem bits_iff {x : Binary64} (w : ℕ) (hw : w < 2 ^ 64)
    (hb : ExecFloat.Binary.toNatBits (d64 w) = w) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 64 w ↔ x = d64 w := by
  have h' : ExecFloat.Binary.toNatBits x < 2 ^ 64 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h',
    Nat.mod_eq_of_lt hw]
  constructor
  · intro h; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
  · intro h; rw [h]; exact hb

theorem mone_spec : Fin64 (d64 0xbff0000000000000) ∧ val (d64 0xbff0000000000000) = -1 := by
  have := F64.of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem regE_iff {one : Bool} {x y : Exp Γ .f64} :
    (regE one x y).eval ρ = true ↔ Reg one (x.eval ρ) (y.eval ρ) := by
  have hz : Fin64 (x.eval ρ) →
      ((zeroUE one x).eval ρ = true ↔ off one + val (x.eval ρ) = 0) := by
    intro hx
    cases one
    · refine (isZero64E_iff ρ x).trans ?_
      simp only [off, Bool.false_eq_true, ite_false, zero_add]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    · refine (decide_eq_true_iff.trans
        (bits_iff (x := x.eval ρ) 0xbff0000000000000 (by norm_num) (by decide))).trans ?_
      simp only [off, ite_true]
      constructor
      · intro h; rw [h, mone_spec.2]; norm_num
      · intro h
        exact eq_of_val (by rw [mone_spec.2]; linarith only [h]) (by rw [mone_spec.2]; norm_num)
  unfold regE Reg
  rw [andE_iff, andE_iff, notE_iff, andE_iff, isFin64E_iff, isFin64E_iff, isZero64E_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [hz h1] at h3
    exact ⟨h1, h2, by tauto⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [hz h1]; tauto

end

section

variable {one powr : Bool} {sp name : String} {lg ex : Fn2DI} {x y c d : Binary64}

abbrev env4 (x y c d : Binary64) : Env [.f64, .f64, .f64, .f64] :=
  .cons d (.cons c (.cons y (.cons x .nil)))

private theorem absE_ev : (absE (.succ (.succ .zero)) : Exp [.f64, .f64, .f64, .f64] .f64).eval
    (env4 x y c d) = absF y := rfl

private theorem logE_eval : (logE one lg).eval (env4 x y c d) =
    ((logF one lg.run x y).1, (logF one lg.run x y).2, ()) := by
  cases one
  · have hc : (Exp.expect (andE (.eq (.bits64 (v# 3)) (.word 0x3ff0000000000000#64))
        (.lt64 (absE (.succ (.succ .zero))) (.f64 0x20b0000000000000))) false :
          Exp [.f64, .f64, .f64, .f64] .bool).eval (env4 x y c d) = true ↔
        x = d64 0x3ff0000000000000 ∧ absF y < d64 0x20b0000000000000 := by
      refine andE_iff.trans (and_congr ?_ ?_)
      · exact decide_eq_true_iff.trans (bits_iff (x := x) 0x3ff0000000000000 (by norm_num) (by decide))
      · exact decide_eq_true_iff
    unfold logF
    by_cases h : x = d64 0x3ff0000000000000 ∧ absF y < d64 0x20b0000000000000
    · rw [ite_eq_left ⟨rfl, h⟩]
      exact ite_t (hc.2 h)
    · rw [ite_eq_right (fun k => h k.2)]
      exact ite_f (fun k => h (hc.1 k))
  · unfold logF; rw [ite_eq_right (by simp)]; rfl

private theorem cond_iff : (Exp.expect (andE (expE (v# 1) (v# 0)) (regE one (v# 3) (v# 2))) true :
    Exp [.f64, .f64, .f64, .f64] .bool).eval (env4 x y c d) = true ↔
      (FinW c d ∧ NzW c d) ∧ Reg one x y :=
  (andE_iff (ρ := env4 x y c d) (a := expE (v# 1) (v# 0)) (b := regE one (v# 3) (v# 2))).trans
    (and_congr (expE_iff (ρ := env4 x y c d) (c := v# 1) (d := v# 0))
      (regE_iff (ρ := env4 x y c d) (x := v# 3) (y := v# 2)))

/-- **The main path.** -/
theorem core_main (h1 : FinW c d) (h2 : NzW c d) (h3 : Reg one x y) :
    (coreFn name one powr sp lg ex).run x y c d =
      let l := logF one lg.run x y
      ex.run (c * l.1 - d * l.2) (c * l.2 + d * l.1) := by
  have hc : (Exp.expect (andE (expE (v# 1) (v# 0)) (regE one (v# 3) (v# 2))) true :
      Exp [.f64, .f64, .f64, .f64] .bool).eval (env4 x y c d) = true :=
    cond_iff.2 ⟨⟨h1, h2⟩, h3⟩
  have e : (mainE one lg ex).eval (env4 x y c d) =
      ((ex.run (c * (logF one lg.run x y).1 - d * (logF one lg.run x y).2)
        (c * (logF one lg.run x y).2 + d * (logF one lg.run x y).1)).1,
        (ex.run (c * (logF one lg.run x y).1 - d * (logF one lg.run x y).2)
        (c * (logF one lg.run x y).2 + d * (logF one lg.run x y).1)).2, ()) := by
    change (callC ex (.sub64 (.mul64 (v# 3) (v# 1)) (.mul64 (v# 2) (v# 0)))
      (.add64 (.mul64 (v# 3) (v# 0)) (.mul64 (v# 2) (v# 1))) :
        Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64])).eval
      (Env.pushT (ts := [.f64, .f64]) ((logE one lg).eval (env4 x y c d)) (env4 x y c d)) = _
    rw [logE_eval]; rfl
  change (((coreE one powr sp lg ex).eval (env4 x y c d)).1,
    ((coreE one powr sp lg ex).eval (env4 x y c d)).2.1) = _
  have e' := (ite_t (p := mainE one lg ex) (q := .call (ps := [.f64, .f64, .f64, .f64]) sp .cold
    (specialE powr) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    (params := ["x", "y", "u", "v"])) hc)
  rw [show (coreE one powr sp lg ex).eval (env4 x y c d) = _ from e', e]

private theorem call4 (b : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64])) {ns : List String} :
    (Exp.call (ps := [.f64, .f64, .f64, .f64]) sp .cold b
      (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))) ns :
        Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64])).eval (env4 x y c d) =
      b.eval (env4 x y c d) := rfl

/-- Elsewhere. -/
theorem core_special (h : ¬ (FinW c d ∧ NzW c d ∧ Reg one x y)) :
    (coreFn name one powr sp lg ex).run x y c d =
      (((specialE powr).eval (env4 x y c d)).1, ((specialE powr).eval (env4 x y c d)).2.1) := by
  have hc : ¬ (Exp.expect (andE (expE (v# 1) (v# 0)) (regE one (v# 3) (v# 2))) true :
      Exp [.f64, .f64, .f64, .f64] .bool).eval (env4 x y c d) = true := fun k =>
    h (and_assoc.1 (cond_iff.1 k))
  exact congrArg (fun r : (Ty.tup [.f64, .f64]).denote => (r.1, r.2.1)) ((ite_f hc).trans (call4 _))

end

end Mathri.Complex.Pow.F64
