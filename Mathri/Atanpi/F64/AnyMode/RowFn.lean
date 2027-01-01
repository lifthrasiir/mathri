/-
**The first stage of `mathri_asinpi_cr` and `mathri_acospi_cr` in the directed modes**: the table kernel of
`Mathri.Atan.rkKer` on the rows over `π`, with every operation in the caller's mode `m`, and the rounding
test `Mathri.F64.zivDD`, NaN where it does not decide. Against the program for round-to-nearest:

* the row `j/128` next to `w = u·v` comes from the leading bits of `fma(u, v, 1 + 1/256)`, which are within
  `2^-52` of the nearest one in every mode, where a shift by rounding would be up to a whole row away;
* `asinpi` runs on `x`, not `|x|`, as the modes are not symmetric: `C + m·S(w)` with both of its sign.

`asinpi` and `acospi` share the reduction and differ in the sign of `m` and in `C` (`RowC`).
-/
module

public import Mathri.Atan.F64.CR.RowFn
public import Mathri.Atanpi.F64.CR.RowData
public import Mathri.Atanpi.F64.AnyMode.QuickFn
public import Mathri.F64.ModeOut
public import Mathri.Atanpi.F64.AnyMode.ArcFn
public import Mathri.Atanpi.F64.AnyMode.NoFma.WordRound

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open Mathri.IR (Mode)

/-- `1 + 1/256`. -/
def wRowI : Nat := 0x3ff0100000000000

/-- The constants of a function: `C` below `1/2`, from there for `x > 0` and for `x < 0`; whether `m` is
`-x` below `1/2` (`acospi`). -/
structure RowC where
  lo : Nat
  pos : Nat
  neg : Nat
  acos : Bool

/-! ## The model -/

/-- The bits that hold the row. -/
noncomputable def rowB (m : Mode) (u v : Binary64) : BitVec 64 :=
  bits64 (ExecFloat.Binary.fma u v (d64 wRowI) m)

/-- The index word of the row. -/
def rowJ (b : BitVec 64) : BitVec 64 := (b >>> 42) &&& 0x1f8#64

/-- `t = w - j/128`. -/
noncomputable def rowT' (m : Mode) (u v : Binary64) : Binary64 :=
  ExecFloat.Binary.fma u v (ExecFloat.Binary.sub (d64 wOne64)
    (.ofNatBits (rowB m u v &&& 0xffffe00000000000#64).toNat) m) m

/-- The polynomial without its first coefficient, on the entries `c`. -/
noncomputable def rowFl (m : Mode) (c : ℕ → Binary64) (t : Binary64) : Binary64 :=
  let t2 := ExecFloat.Binary.mul t t m
  let P := ExecFloat.Binary.fma t2
    (ExecFloat.Binary.fma t2 (ExecFloat.Binary.fma t (c 7) (c 6) m) (ExecFloat.Binary.fma t (c 5) (c 4) m) m)
    (ExecFloat.Binary.fma t (c 3) (c 2) m) m
  ExecFloat.Binary.fma t P (c 1) m

/-- `s` and the rest. -/
noncomputable def rowSum (m : Mode) (c0 fl mm ml C : Binary64) : Binary64 × Binary64 :=
  let ph := ExecFloat.Binary.mul mm c0 m
  let pl := ExecFloat.Binary.fma mm c0 (-ph) m
  let s := ExecFloat.Binary.add C ph m
  (s, ExecFloat.Binary.fma mm fl (ExecFloat.Binary.add (ExecFloat.Binary.fma ml c0 pl m)
    (ExecFloat.Binary.add (ExecFloat.Binary.sub C s m) ph m) m) m)

/-- The kernel. -/
noncomputable def rowKer (m : Mode) (T : List (BitVec 64)) (u v mm ml C : Binary64) : Binary64 × Binary64 :=
  let c := fun i => a64Tab T (rowJ (rowB m u v) + BitVec.ofNat 64 i)
  rowSum m (c 0) (rowFl m c (rowT' m u v)) mm ml C

/-- The arguments of the kernel: `m` with its correction, and `C`, on `a = |x|`. -/
noncomputable def rowM (m : Mode) (c : RowC) (a x : Binary64) : Binary64 :=
  if decide (a < d64 wHalf64) = true then (if c.acos = true then -x else x)
  else if decide (x < d64 wZero64) = c.acos then -qkM m a else qkM m a
noncomputable def rowMl (m : Mode) (c : RowC) (a x : Binary64) : Binary64 :=
  if decide (a < d64 wHalf64) = true then d64 wZero64
  else if decide (x < d64 wZero64) = c.acos then -qkMl m a else qkMl m a
def rowCc (c : RowC) (a x : Binary64) : Binary64 :=
  if decide (a < d64 wHalf64) = true then d64 c.lo
  else if decide (x < d64 wZero64) = true then d64 c.neg else d64 c.pos

/-- The double-double of the function. -/
noncomputable def rowHL (m : Mode) (T : List (BitVec 64)) (c : RowC) (a x : Binary64) : Binary64 × Binary64 :=
  rowKer m T (if decide (a < d64 wHalf64) = true then a else qkOma m a)
    (if decide (a < d64 wHalf64) = true then a else d64 wHalf64) (rowM m c a x) (rowMl m c a x) (rowCc c a x)

/-- `15/16·2^-61`: times `|m|`, over the error of the kernel and of the test. -/
def wRowE : Nat := 0x3c1e000000000000

/-- The rounding test with a margin of `E·|mm|`. -/
def zivM (m : Mode) (E mm h l : Binary64) : Binary64 :=
  let lb := ExecFloat.Binary.add h (ExecFloat.Binary.fma mm (-E) l m) m
  let ub := ExecFloat.Binary.add h (ExecFloat.Binary.fma mm E l m) m
  if bits64 lb = bits64 ub then lb else d64 0x7ff8000000000000

/-- The width of the test over `E`: `m`, but `1/2` where `acospi` is next to `1/2` and `m` may be tiny. -/
noncomputable def rowWd (c : RowC) (a mm : Binary64) : Binary64 :=
  if c.acos = true then (if decide (a < d64 wHalf64) = true then d64 wHalf64 else mm) else mm

/-- The function above its tiny arguments, on `a = |x|`. -/
noncomputable def rowF (m : Mode) (T : List (BitVec 64)) (c : RowC) (x : Binary64) : Binary64 :=
  let a := d64 (absW x).toNat
  zivM m (d64 wRowE) (rowWd c a (rowM m c a x)) (rowHL m T c a x).1 (rowHL m T c a x).2

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The kernel, on `[C, ml, m, v, u, …]`: `s`, the rest and `m`. -/
def rowKerIR (T : List (BitVec 64)) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  -- [b, C, ml, m, v, u]
  .note (.rem "f = C + (m + ml)*S(w), w = u*v. The bits of 1 + 1/256 + w hold the row: j/128 next to w.") <|
  .let_ "b" (.bits64 (.fma64 (v# 4) (v# 3) (.f64 wRowI)))
  -- [j, b, C, ml, m, v, u]
  (.let_ "j" (.and (.shr (v# 0) 42) (.word 0x1f8#64))
  -- [t, j, b, C, ml, m, v, u]
  (.let_ "t" (.fma64 (v# 6) (v# 5) (.sub64 (.f64 wOne64)
      (.ofBits64 (.and (v# 1) (.word 0xffffe00000000000#64)))))
  -- [t2, t, j, b, C, ml, m, v, u]
  (.let_ "t2" (.mul64 (v# 0) (v# 0))
  -- [P, t2, t, j, b, C, ml, m, v, u]
  (.note (.rem "S(w) = arcsin(sqrt w)/(pi*sqrt w) from the row: polynomial in t = w - j/128, degree 7.") <|
  .let_ "P" (.fma64 (v# 0)
    (.fma64 (v# 0) (.fma64 (v# 1) (row 7 (v# 2)) (row 6 (v# 2)))
      (.fma64 (v# 1) (row 5 (v# 2)) (row 4 (v# 2))))
    (.fma64 (v# 1) (row 3 (v# 2)) (row 2 (v# 2))))
  -- [fl, P, t2, t, j, b, C, ml, m, v, u]
  (.let_ "fl" (.fma64 (v# 2) (v# 0) (row 1 (v# 3)))
  -- [c0, fl, P, t2, t, j, b, C, ml, m, v, u]
  (.let_ "c0" (row 0 (v# 4))
  -- [ph, c0, fl, P, t2, t, j, b, C, ml, m, v, u]
  (.note (.rem "s + L = C + (m + ml)*(c0 + t*P), with s = C + ph and L the rest.") <|
  .let_ "ph" (.mul64 (v# 9) (v# 0))
  -- [pl, ph, c0, fl, P, t2, t, j, b, C, ml, m, v, u]
  (.let_ "pl" (.fma64 (v# 10) (v# 1) (.neg64 (v# 0)))
  -- [s, pl, ph, c0, fl, P, t2, t, j, b, C, ml, m, v, u]
  (.let_ "s" (.add64 (v# 9) (v# 1))
  (.tcons (v# 0) (.tcons (.fma64 (v# 12) (v# 4)
    (.add64 (.fma64 (v# 11) (v# 3) (v# 1)) (.add64 (.sub64 (v# 10) (v# 0)) (v# 2))))
    (.tcons (v# 12) .tnil))))))))))))
where
  /-- The entry `i` of the row at `j`. -/
  row {Δ : List Ty} (i : ℕ) (j : Exp Δ .u64) : Exp Δ .f64 :=
    .ofBits64 (.table "" T (.trunc (.iadd j (.word (BitVec.ofNat 64 i)))))

/-- The reduction and the kernel, on `[a, x, …]`. -/
def rowRedIR (T : List (BitVec 64)) (c : RowC) : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  .note (.rem "a < 1/2: u = v = a, m = +-x. Else u = 1 - a, v = 1/2, m = +-sqrt(2(1 - a)).") <|
  rkSqrtIR
  -- [nm0, ml0, m0, q, oma, a, x]
  (.let_ "nm0" (.neg64 (v# 1))
  -- [nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "nl0" (.neg64 (v# 1))
  -- [nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "nx" (match c.acos with | true => .neg64 (v# 7) | false => v# 7)
  -- [nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "nm" (match c.acos with
      | true => .ite (.lt64 (v# 8) (.f64 wZero64)) (v# 2) (v# 4)
      | false => .ite (.lt64 (v# 8) (.f64 wZero64)) (v# 4) (v# 2))
  -- [nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "nl" (match c.acos with
      | true => .ite (.lt64 (v# 9) (.f64 wZero64)) (v# 2) (v# 4)
      | false => .ite (.lt64 (v# 9) (.f64 wZero64)) (v# 4) (v# 2))
  -- [hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "hC" (.ite (.lt64 (v# 10) (.f64 wZero64)) (.f64 c.neg) (.f64 c.pos))
  -- [u, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "u" (.ite (.lt64 (v# 10) (.f64 wHalf64)) (v# 10) (v# 9))
  -- [v, u, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "v" (.ite (.lt64 (v# 11) (.f64 wHalf64)) (v# 11) (.f64 wHalf64))
  -- [m, v, u, hC, nl, nm, nx, …, a, x]
  (.let_ "m" (.ite (.lt64 (v# 12) (.f64 wHalf64)) (v# 5) (v# 4))
  -- [ml, m, v, u, hC, nl, nm, nx, …, a, x]
  (.let_ "ml" (.ite (.lt64 (v# 13) (.f64 wHalf64)) (.f64 wZero64) (v# 4))
  -- [C, ml, m, v, u, hC, …, a, x]
  (.let_ "C" (.ite (.lt64 (v# 14) (.f64 wHalf64)) (.f64 c.lo) (v# 4))
    (rowKerIR T))))))))))))

end

theorem rowKerIR_evalM (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64)) {Γ : List Ty}
    (u v mm ml C : Binary64) (ρ : Env Γ) :
    (rowKerIR T).evalM m pool (.cons C (.cons ml (.cons mm (.cons v (.cons u ρ))))) =
      ((rowKer m T u v mm ml C).1, (rowKer m T u v mm ml C).2, mm, ()) := by
  unfold rowKerIR
  simp only [Exp.evalM, Env.get, rowKerIR.row]
  rfl

theorem rowRedIR_evalM (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64)) (c : RowC) {Γ : List Ty}
    (a x : Binary64) (ρ : Env Γ) :
    (rowRedIR T c).evalM m pool (.cons a (.cons x ρ)) =
      ((rowHL m T c a x).1, (rowHL m T c a x).2, rowM m c a x, ()) := by
  obtain ⟨lo, pos, neg, acos⟩ := c
  unfold rowRedIR rkSqrtIR rowHL rowM rowMl rowCc
  cases acos <;>
    simp only [Exp.evalM, Env.get, rowKerIR_evalM, Bool.false_eq_true, ite_false, ite_true] <;>
    cases decide (x < d64 wZero64) <;> rfl

/-- The program on `[x]`, `tiny` below the word `lo`. -/
def rowIR (T : List (BitVec 64)) (c : RowC) (lo : BitVec 64) (tiny : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo)) false) tiny
    (.let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    -- [m, l, h, a, x]
    (.unpack (names := ["h", "l", "m"]) (rowRedIR T c)
    (.note (.rem "Rounding test: lb and ub are h + l moved by more than its error either way. If they \
        differ, return NaN (undecided).") <|
    -- [w, m, l, h, a, x]
    .let_ "w" (match c.acos with
      | true => .ite (.lt64 (v# 3) (.f64 wHalf64)) (.f64 wHalf64) (v# 0)
      | false => v# 0)
    (.let_ "lb" (.add64 (v# 3) (.fma64 (v# 0) (.neg64 (.f64 wRowE)) (v# 2)))
    (.let_ "ub" (.add64 (v# 4) (.fma64 (v# 1) (.f64 wRowE) (v# 3)))
      (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true) (v# 1)
        (.ofBits64 (.word 0x7ff8000000000000#64))))))))

private theorem row_unpack {m : Mode} {pool : Nat → Binary32} {Γ : List Ty} {nms : List String} {ts : List Ty}
    {t : Ty} (c : Exp Γ (.tup ts)) (b : Exp (ts.reverseAux Γ) t) (ρ : Env Γ) :
    (Exp.unpack c b nms).evalM m pool ρ = b.evalM m pool (Env.pushT (c.evalM m pool ρ) ρ) := by
  simp only [Exp.evalM]

theorem rowIR_evalM (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64)) (c : RowC) (lo : BitVec 64)
    (tiny : Exp [.f64] .f64) (x : Binary64) :
    (rowIR T c lo tiny).evalM m pool (.cons x .nil) =
      if (absW x).toNat < lo.toNat then tiny.evalM m pool (.cons x .nil) else rowF m T c x := by
  unfold rowIR
  by_cases h : (absW x).toNat < lo.toNat
  · rw [ite_eq_left h]
    refine (qk_T _ _ ?_)
    exact decide_eq_true h
  · rw [ite_eq_right h]
    refine (qk_F _ _ ?_).trans ?_
    · exact decide_eq_false h
    rw [qk_let]
    refine (row_unpack _ _ _).trans ?_
    refine (congrArg (fun k => Exp.evalM m pool _ (Env.pushT k _))
      (rowRedIR_evalM m pool T c (d64 (absW x).toNat) x .nil)).trans ?_
    obtain ⟨c0, c1, c2, acos⟩ := c
    unfold rowF zivM rowWd
    cases acos <;>
      simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, Bool.false_eq_true,
        ite_false, ite_true] <;> rfl

/-- The words of `asinpi` and of `acospi`. -/
def cAsin : RowC := ⟨wZero64, 0x3fe0000000000000, 0xbfe0000000000000, false⟩
def cAcos : RowC := ⟨0x3fe0000000000000, wZero64, wOne64, true⟩

/-- `asinpi`: the high product of `Mathri.Atanpi.F64.AnyMode.WordTiny` below `2^-32`. -/
def asnRowFn (name : String) : Fn1D := ⟨name, rowIR CR.RowData.T cAsin 0x3df0000000000000#64 WordTiny.directedIR⟩

/-- `1/2 - x`, which rounds like `acospi x` for `|x| < 2^-61`. -/
def acNearIR : Exp [.f64] .f64 := .sub64 (.f64 wHalf64) (v# 0)

/-- `acospi`. -/
def acsRowFn (name : String) : Fn1D := ⟨name, rowIR CR.RowData.T cAcos 0x3c20000000000000#64 acNearIR⟩

end Mathri.Atanpi.F64.AnyMode
