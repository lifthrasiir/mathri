/-
The two-stage correctly rounded binary64 `asin`, `acos`, `asinpi` and `acospi` with FMA, as Lean models
and MathriIR programs, and the proof that the programs compute the models (`asinRkIR_run`,
`acosRkIR_run`). The four share one kernel; the words `RkW` are the table (`S(w) = arcsin(√w)/√w`, over
`π` for the last two) and the constants `π/2`, `π` (or `1/2`, `1`). For `a = |x| < 1`:

    a < 1/2: u = v = a;   else u = 1 - a, v = 1/2            w = u·v
    s0 = fma(u, v, 1.5·2^45), its low bits the row j,        t = fma(u, v, 1.5·2^45 - s0)
    q = 2·(1 - a), m0 = √q, ml0 = fma(-m0, m0, q)·(m0·(0.5/q))      m0 + ml0 ≈ 2·√w from 1/2 up
    f(x) = (C + Cl) + (m + ml)·S(w):
      asin (on a):  a < 1/2: C = 0, m = a;      else C = π/2, m = -m0
      acos (on x):  a < 1/2: C = π/2, m = -x;   else x > 0: C = 0, m = m0;  x < 0: C = π, m = -m0
    P = fma(t², fma(t², fma(t, c7, c6), fma(t, c5, c4)), fma(t, c3, c2)),  fl = fma(t, P, c1)
    ph = m·c0,  pl = fma(m, c0, -ph),  s = C + ph,  e = (C - s) + ph
    L = fma(m, fl, (Cl + e) + fma(ml, c0, pl))
    y = s + L,  accepted when fma(L - (y - s), c, y) = y,  c by the side of 1/2

Every choice is a select. A rejected input (about 1.5% of `asin`'s and 0.6% of `acos`') and every other
`x` take the program `rest`, a cold call.
-/
module

public import Mathri.Atan.F64.CR.RowRed
public import Mathri.Atan.F64.CR.ZFn
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of a function: the table and the constants. -/
structure RkW where
  T : List (BitVec 64)
  /-- `π/2` as a double-double (or `1/2`). -/
  wCh : Nat
  wCl : Nat
  /-- `π` (or `1`). -/
  wDh : Nat
  wDl : Nat

/-- The constants of the tests: for errors of `1.4·2^-61`, `2.68·2^-61` and `0.67·2^-61`. -/
def wCrA : Nat := 0x3ff02d8000000000
def wCrB : Nat := 0x3ff0580000000000
def wCrC : Nat := 0x3ff0160000000000

/-! ## The model -/

/-- The entry `i` of the row that `s0` ends in. -/
def rkC (T : List (BitVec 64)) (s0 : Binary64) (i : ℕ) : Binary64 :=
  a64Tab T (rkJ s0 + BitVec.ofNat 64 i)

/-- `fl`, on the row of `s0`. -/
def rkFl (T : List (BitVec 64)) (s0 t : Binary64) : Binary64 :=
  let t2 := t * t
  let P := ExecFloat.Binary.fma t2
    (ExecFloat.Binary.fma t2 (ExecFloat.Binary.fma t (rkC T s0 7) (rkC T s0 6))
      (ExecFloat.Binary.fma t (rkC T s0 5) (rkC T s0 4)))
    (ExecFloat.Binary.fma t (rkC T s0 3) (rkC T s0 2))
  ExecFloat.Binary.fma t P (rkC T s0 1)

/-- `s` and `L`, from the products and the constant. -/
def rkSum (c0 fl m ml C Cl : Binary64) : Binary64 × Binary64 :=
  let ph := m * c0
  let pl := ExecFloat.Binary.fma m c0 (-ph)
  let s := C + ph
  (s, ExecFloat.Binary.fma m fl ((Cl + ((C - s) + ph)) + ExecFloat.Binary.fma ml c0 pl))

/-- The kernel on `u`, `v`, `m`, `ml`, `C`, `Cl`. -/
def rkKer (T : List (BitVec 64)) (u v m ml C Cl : Binary64) : Binary64 × Binary64 :=
  let s0 := ExecFloat.Binary.fma u v (d64 wM45)
  let t := ExecFloat.Binary.fma u v (d64 wM45 - s0)
  rkSum (rkC T s0 0) (rkFl T s0 t) m ml C Cl

/-- Whether `a < 1/2`. -/
def rkLo (a : Binary64) : Bool := decide (a < d64 wHalf64)

/-- `asin` on `a = |x|`. -/
def asinRkK (W : RkW) (a : Binary64) : Binary64 × Binary64 :=
  let nm := -rkM a
  let nl := -rkMl a
  rkKer W.T (if rkLo a = true then a else d64 wOne64 - a) (if rkLo a = true then a else d64 wHalf64)
    (if rkLo a = true then a else nm) (if rkLo a = true then d64 wZero64 else nl)
    (if rkLo a = true then d64 wZero64 else d64 W.wCh)
    (if rkLo a = true then d64 wZero64 else d64 W.wCl)

/-- `acos` on `x`, `a = |x|`. -/
def acosRkK (W : RkW) (a x : Binary64) : Binary64 × Binary64 :=
  let neg := decide (x < d64 wZero64)
  let m0 := rkM a
  let ml0 := rkMl a
  let nm0 := -m0
  let nl0 := -ml0
  let nx := -x
  let nm := if neg = true then nm0 else m0
  let nl := if neg = true then nl0 else ml0
  let hC := if neg = true then d64 W.wDh else d64 wZero64
  let hCl := if neg = true then d64 W.wDl else d64 wZero64
  rkKer W.T (if rkLo a = true then a else d64 wOne64 - a) (if rkLo a = true then a else d64 wHalf64)
    (if rkLo a = true then nx else nm) (if rkLo a = true then d64 wZero64 else nl)
    (if rkLo a = true then d64 W.wCh else hC) (if rkLo a = true then d64 W.wCl else hCl)

/-- The two-stage `asin`: `rest` outside `2^-26 ≤ |x| < 1` and on a rejected input. -/
def asinRkF (W : RkW) (rest : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x - 0x3e50000000000000#64).toNat < 0x01a0000000000000 then
    let a := d64 (absW x).toNat
    let k := asinRkK W a
    if bits64 (ztT k.1 k.2 (if rkLo a = true then d64 wCrA else d64 wCrB)) = bits64 (ztY k.1 k.2)
    then a64Sgn (ztY k.1 k.2) x else rest x
  else rest x

/-- The two-stage `acos`: `rest` outside `2^-55 ≤ |x| < 1` and on a rejected input. -/
def acosRkF (W : RkW) (rest : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x - 0x3c80000000000000#64).toNat < 0x0370000000000000 then
    let k := acosRkK W (d64 (absW x).toNat) x
    if bits64 (ztT k.1 k.2 (if rkLo x = true then d64 wCrC else d64 wCrA)) = bits64 (ztY k.1 k.2)
    then ztY k.1 k.2 else rest x
  else rest x

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- The kernel, on `[Cl, C, ml, m, v, u, …]`. -/
def rkKerIR (T : List (BitVec 64)) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [s0, Cl, C, ml, m, v, u]
  .note (.rem "f = (C + Cl) + (m + ml)*S(w), w = u*v. Row of the table: j/128 nearest to w.") <|
  .let_ "s0" (.fma64 (v# 5) (v# 4) (.f64 wM45))
  -- [j, s0, Cl, C, ml, m, v, u]
  (.let_ "j" (.shl (.and (.bits64 (v# 0)) (.word 63#64)) 3)
  -- [t, j, s0, Cl, C, ml, m, v, u]
  (.note (.rem "t = w - j/128, nearly exact.") <|
  .let_ "t" (.fma64 (v# 7) (v# 6) (.sub64 (.f64 wM45) (v# 1)))
  -- [t2, t, j, s0, Cl, C, ml, m, v, u]
  (.let_ "t2" (.mul64 (v# 0) (v# 0))
  -- [P, t2, t, j, s0, Cl, C, ml, m, v, u]
  (.note (.rem "S(w) = arcsin(sqrt w)/sqrt w from the row: polynomial in t, degree 7.") <|
  .let_ "P" (.fma64 (v# 0)
    (.fma64 (v# 0) (.fma64 (v# 1) (row 7 (v# 2)) (row 6 (v# 2)))
      (.fma64 (v# 1) (row 5 (v# 2)) (row 4 (v# 2))))
    (.fma64 (v# 1) (row 3 (v# 2)) (row 2 (v# 2))))
  -- [fl, P, t2, t, j, s0, Cl, C, ml, m, v, u]
  (.let_ "fl" (.fma64 (v# 2) (v# 0) (row 1 (v# 3)))
  -- [c0, fl, P, t2, t, j, s0, Cl, C, ml, m, v, u]
  (.let_ "c0" (row 0 (v# 4))
  -- [ph, c0, fl, P, t2, t, j, s0, Cl, C, ml, m, v, u]
  (.note (.rem "s + L = C + Cl + (m + ml)*(c0 + t*P), with s = C + ph and L the rest.") <|
  .let_ "ph" (.mul64 (v# 10) (v# 0))
  -- [pl, ph, c0, fl, P, t2, t, j, s0, Cl, C, ml, m, v, u]
  (.let_ "pl" (.fma64 (v# 11) (v# 1) (.neg64 (v# 0)))
  -- [s, pl, ph, c0, fl, P, t2, t, j, s0, Cl, C, ml, m, v, u]
  (.let_ "s" (.add64 (v# 10) (v# 1))
  (.tcons (v# 0) (.tcons (.fma64 (v# 13) (v# 4)
    (.add64 (.add64 (v# 10) (.add64 (.sub64 (v# 11) (v# 0)) (v# 2)))
      (.fma64 (v# 12) (v# 3) (v# 1)))) .tnil)))))))))))
where
  /-- The entry `i` of the row at `j`. -/
  row {Δ : List Ty} (i : ℕ) (j : Exp Δ .u64) : Exp Δ .f64 :=
    .ofBits64 (.table "" T (.trunc (.iadd j (.word (BitVec.ofNat 64 i)))))

/-- The square root and its correction, on `[a, …]`: `[ml0, m0, oma, …]` for `body`. -/
def rkSqrtIR {t : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: Γ) t :=
  -- [oma, a]
  .note (.rem "m0 + ml0 is 2*sqrt((1 - a)/2) = sqrt(2 - 2a) with ml0 the correction of m0.") <|
  .let_ "oma" (.sub64 (.f64 wOne64) (v# 0))
  -- [q, oma, a]
  (.let_ "q" (.add64 (v# 0) (v# 0))
  -- [m0, q, oma, a]
  (.let_ "m0" (.sqrt64 (v# 0))
  -- [ml0, m0, q, oma, a]
  (.let_ "ml0" (.mul64 (.fma64 (.neg64 (v# 0)) (v# 0) (v# 1))
    (.mul64 (v# 0) (.div64 (.f64 wHalf64) (v# 1)))) body)))

/-- The kernel of `asin`, on `[a, …]`. -/
def asinRkIRK (W : RkW) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "asin a: a < 1/2: C = 0, m = a. Else u = 1 - a, v = 1/2, C = pi/2, m = -m0.") <|
  rkSqrtIR
  -- [nm, ml0, m0, q, oma, a]
  (.let_ "nm" (.neg64 (v# 1))
  -- [nl, nm, ml0, m0, q, oma, a]
  (.let_ "nl" (.neg64 (v# 1))
  -- [u, nl, nm, ml0, m0, q, oma, a]
  (.let_ "u" (.ite (.lt64 (v# 6) (.f64 wHalf64)) (v# 6) (v# 5))
  -- [v, u, nl, nm, ml0, m0, q, oma, a]
  (.let_ "v" (.ite (.lt64 (v# 7) (.f64 wHalf64)) (v# 7) (.f64 wHalf64))
  -- [m, v, u, nl, nm, ml0, m0, q, oma, a]
  (.let_ "m" (.ite (.lt64 (v# 8) (.f64 wHalf64)) (v# 8) (v# 3))
  -- [ml, m, v, u, nl, nm, ml0, m0, q, oma, a]
  (.let_ "ml" (.ite (.lt64 (v# 9) (.f64 wHalf64)) (.f64 wZero64) (v# 3))
  -- [C, ml, m, v, u, nl, nm, …, a]
  (.let_ "C" (.ite (.lt64 (v# 10) (.f64 wHalf64)) (.f64 wZero64) (.f64 W.wCh))
  -- [Cl, C, ml, m, v, u, nl, nm, …, a]
  (.let_ "Cl" (.ite (.lt64 (v# 11) (.f64 wHalf64)) (.f64 wZero64) (.f64 W.wCl))
    (rkKerIR W.T)))))))))

/-- The kernel of `acos`, on `[a, x, …]`. -/
def acosRkIRK (W : RkW) : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "acos x: below 1/2, u = v = a, m = -x, C = pi/2; else C = 0 or pi, m = +-m0.") <|
  rkSqrtIR
  -- [nm0, ml0, m0, q, oma, a, x]
  (.let_ "nm0" (.neg64 (v# 1))
  -- [nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "nl0" (.neg64 (v# 1))
  -- [nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "nx" (.neg64 (v# 7))
  -- [nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "nm" (.ite (.lt64 (v# 8) (.f64 wZero64)) (v# 2) (v# 4))
  -- [nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "nl" (.ite (.lt64 (v# 9) (.f64 wZero64)) (v# 2) (v# 4))
  -- [hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "hC" (.ite (.lt64 (v# 10) (.f64 wZero64)) (.f64 W.wDh) (.f64 wZero64))
  -- [hCl, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "hCl" (.ite (.lt64 (v# 11) (.f64 wZero64)) (.f64 W.wDl) (.f64 wZero64))
  -- [u, hCl, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "u" (.ite (.lt64 (v# 11) (.f64 wHalf64)) (v# 11) (v# 10))
  -- [v, u, hCl, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "v" (.ite (.lt64 (v# 12) (.f64 wHalf64)) (v# 12) (.f64 wHalf64))
  -- [m, v, u, hCl, hC, nl, nm, nx, …, a, x]
  (.let_ "m" (.ite (.lt64 (v# 13) (.f64 wHalf64)) (v# 6) (v# 5))
  -- [ml, m, v, u, hCl, hC, nl, nm, nx, …, a, x]
  (.let_ "ml" (.ite (.lt64 (v# 14) (.f64 wHalf64)) (.f64 wZero64) (v# 5))
  -- [C, ml, m, v, u, hCl, hC, nl, nm, nx, …, a, x]
  (.let_ "C" (.ite (.lt64 (v# 15) (.f64 wHalf64)) (.f64 W.wCh) (v# 5))
  -- [Cl, C, ml, m, v, u, hCl, hC, nl, nm, nx, …, a, x]
  (.let_ "Cl" (.ite (.lt64 (v# 16) (.f64 wHalf64)) (.f64 W.wCl) (v# 5))
    (rkKerIR W.T))))))))))))))

end

/-- The two-stage `asin`. -/
def asinRkIR (W : RkW) (name : String) (rest : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "a = |x|; fast path for 2^-26 <= a < 1, else the other program.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3e50000000000000#64))
      (.word 0x01a0000000000000#64)) true)
    -- [a, ax, ux, x], then [L, s, a, ax, ux, x]
    (.let_ "a" (.ofBits64 (v# 0)) (.unpack (names := ["s", "L"]) (asinRkIRK W)
    -- [y, L, s, a, ax, ux, x], then [c, y, L, s, a, ax, ux, x]
    (.let_ "y" (.add64 (v# 1) (v# 0))
    (.note (.rem "Rounding test: y = s + L is taken if fma(L - (y - s), c, y) = y.") <|
    .let_ "c" (.ite (.lt64 (v# 3) (.f64 wHalf64)) (.f64 wCrA) (.f64 wCrB))
    (.ite (.expect (.eq (.bits64 (.fma64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3))) (v# 0) (v# 1)))
        (.bits64 (v# 1))) true)
      (a64SgnIR (v# 1) (v# 6))
      (.call (ps := [.f64]) (params := ["x"]) name .cold rest (.tcons (v# 7) .tnil)))))))
    (.call (ps := [.f64]) (params := ["x"]) name .cold rest (.tcons (v# 2) .tnil))))

/-- The two-stage `acos`. -/
def acosRkIR (W : RkW) (name : String) (rest : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "a = |x|; fast path for 2^-55 <= a < 1, else the other program.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3c80000000000000#64))
      (.word 0x0370000000000000#64)) true)
    -- [x, ax, ux, x], then [a, x, ax, ux, x], then [L, s, a, x, ax, ux, x]
    (.let_ "x" (v# 2) (.let_ "a" (.ofBits64 (v# 1)) (.unpack (names := ["s", "L"]) (acosRkIRK W)
    -- [y, L, s, a, x, …], then [c, y, L, s, a, x, …]
    (.let_ "y" (.add64 (v# 1) (v# 0))
    (.note (.rem "Rounding test: y = s + L is taken if fma(L - (y - s), c, y) = y.") <|
    .let_ "c" (.ite (.lt64 (v# 4) (.f64 wHalf64)) (.f64 wCrC) (.f64 wCrA))
    (.ite (.expect (.eq (.bits64 (.fma64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3))) (v# 0) (v# 1)))
        (.bits64 (v# 1))) true)
      (v# 1)
      (.call (ps := [.f64]) (params := ["x"]) name .cold rest (.tcons (v# 5) .tnil))))))))
    (.call (ps := [.f64]) (params := ["x"]) name .cold rest (.tcons (v# 2) .tnil))))

/-! ## The programs compute the models -/

private theorem rkKerIR_eval {Γ : List Ty} (T : List (BitVec 64)) (u v m ml C Cl : Binary64)
    (ρ : Env Γ) :
    (rkKerIR T).evalP a64XPool (.cons Cl (.cons C (.cons ml (.cons m (.cons v (.cons u ρ)))))) =
      ((rkKer T u v m ml C Cl).1, (rkKer T u v m ml C Cl).2, ()) := by
  unfold rkKerIR rkKer rkSum rkFl; rfl

private theorem rkSqrtIR_eval {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) (a : Binary64) (ρ : Env Γ) :
    (rkSqrtIR body).evalP a64XPool (.cons a ρ) = body.evalP a64XPool
      (.cons (rkMl a) (.cons (rkM a) (.cons (rkQ a) (.cons (d64 wOne64 - a) (.cons a ρ))))) := rfl

private theorem asinRkIRK_eval {Γ : List Ty} (W : RkW) (a : Binary64) (ρ : Env Γ) :
    (asinRkIRK W).evalP a64XPool (.cons a ρ) = ((asinRkK W a).1, (asinRkK W a).2, ()) := by
  unfold asinRkIRK asinRkK rkLo
  rw [a64note_eval, rkSqrtIR_eval]
  simp only [Exp.evalP, Env.get, rkKerIR_eval]

private theorem acosRkIRK_eval {Γ : List Ty} (W : RkW) (a x : Binary64) (ρ : Env Γ) :
    (acosRkIRK W).evalP a64XPool (.cons a (.cons x ρ)) =
      ((acosRkK W a x).1, (acosRkK W a x).2, ()) := by
  unfold acosRkIRK acosRkK rkLo
  rw [a64note_eval, rkSqrtIR_eval]
  simp only [Exp.evalP, Env.get, rkKerIR_eval]

theorem asinRkIR_run (W : RkW) (cold : String) (rest : Exp [.f64] .f64) (name : String) :
    (⟨name, asinRkIR W cold rest⟩ : Fn1D).run =
      asinRkF W (fun x => rest.evalP a64XPool (.cons x .nil)) := by
  funext x
  show (asinRkIR W cold rest).evalP a64XPool (.cons x .nil) = _
  unfold asinRkIR asinRkF
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h : (absW x - 0x3e50000000000000#64).toNat < 0x01a0000000000000
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · rw [a64let_eval, a64unpack_eval]
      refine (congrArg (fun k => Exp.evalP a64XPool _ (Env.pushT k _)) (asinRkIRK_eval W
        (d64 (absW x).toNat) _)).trans ?_
      dsimp only
      generalize asinRkK W (d64 (absW x).toNat) = k
      by_cases h2 : bits64 (ztT k.1 k.2 (if rkLo (d64 (absW x).toNat) = true then d64 wCrA else d64 wCrB)) =
          bits64 (ztY k.1 k.2)
      · refine Eq.trans ?_ (ite_eq_left h2).symm
        refine (a64ite_T _ ?_).trans ?_
        · exact decide_eq_true h2
        · rfl
      · refine Eq.trans ?_ (ite_eq_right h2).symm
        refine (a64ite_F _ ?_).trans ?_
        · exact decide_eq_false h2
        · rfl
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans ?_
    · exact decide_eq_false h
    · rfl

theorem acosRkIR_run (W : RkW) (cold : String) (rest : Exp [.f64] .f64) (name : String) :
    (⟨name, acosRkIR W cold rest⟩ : Fn1D).run =
      acosRkF W (fun x => rest.evalP a64XPool (.cons x .nil)) := by
  funext x
  show (acosRkIR W cold rest).evalP a64XPool (.cons x .nil) = _
  unfold acosRkIR acosRkF
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h : (absW x - 0x3c80000000000000#64).toNat < 0x0370000000000000
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · rw [a64let_eval, a64let_eval, a64unpack_eval]
      refine (congrArg (fun k => Exp.evalP a64XPool _ (Env.pushT k _))
        (acosRkIRK_eval W (d64 (absW x).toNat) x _)).trans ?_
      dsimp only
      generalize acosRkK W (d64 (absW x).toNat) x = k
      by_cases h2 : bits64 (ztT k.1 k.2 (if rkLo x = true then d64 wCrC else d64 wCrA)) =
          bits64 (ztY k.1 k.2)
      · refine Eq.trans ?_ (ite_eq_left h2).symm
        refine (a64ite_T _ ?_).trans ?_
        · exact decide_eq_true h2
        · rfl
      · refine Eq.trans ?_ (ite_eq_right h2).symm
        refine (a64ite_F _ ?_).trans ?_
        · exact decide_eq_false h2
        · rfl
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans ?_
    · exact decide_eq_false h
    · rfl

end Mathri.Atan
