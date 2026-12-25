/-
The kernel of the fast paths of the binary64 powers (`Mathri.Pow.F64.Fs`, `FastKer`) as programs
behind any reduction `Red`: a program for `(y, r, s0, ll)` and the real `X` whose power of two it
prepares.

* `Red.cr`: the correctly rounded `2^X`, with the rounding test of `pow_cr`'s fast path;
* `Red.p0`: `2^X` within an ulp, with no test but the range;
* `Red.enc`: the two ends of a strict enclosure, by the neighbour test of `Mathri.F64.NbrW`, whose
  width is the kernel's own error bound.

Each gives a flag as well, `0` where its result is proved (`cr_spec`, `p0_spec`, `enc_spec`).
-/
module

public import Mathri.Pow.F64.CR.FastStage
public import Mathri.Pow.F64.CR.FastLog
public import Mathri.F64.NbrWN
public import Mathri.Pow.F64.Down
import Mathri.Pow.F64.CR.FastKer
import Mathri.F64.TQ
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (wSH44 p0TabOK wP1)
open Mathri.Pow.F64.Dd (ddExpOK)

set_option exponentiation.threshold 2000

/-- The pool of a binary64 program. -/
abbrev P0 : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

/-! ## The models -/

/-- `896`, `1020`, `15/1024` and `1/64`. -/
def wTh : BitVec 64 := 0x408c000000000000#64
def wTh0 : BitVec 64 := 0x408fe00000000000#64
def wTlIn : BitVec 64 := 0x3f8e000000000000#64
def wTl : BitVec 64 := 0x3f90000000000000#64
/-- `1000`, the bound of `p0` without FMA, where `T·q` must not lose its precision, and `11/1024`. -/
def wThN : BitVec 64 := 0x408f400000000000#64
def wTlN : BitVec 64 := 0x3f86000000000000#64
/-- `1.25·2^-61`, without FMA `1.25·2^-60`. -/
def wW3 (nf : Bool) : Nat := if nf then 0x3c34000000000000 else 0x3c24000000000000

/-- The program's end, `last T q tl re`, on the range `|th| < a`, `|tl| < b`, and `far v tl th` off it. -/
def fkRun {β : Type} (nf : Bool) (E : List (BitVec 64)) (a b : BitVec 64)
    (Q : Binary64 → Binary64 → Binary64 → Binary64) (last : Binary64 → Binary64 → Binary64 → Binary64 → β)
    (far : Binary64 → Binary64 → Binary64 → β) (y r s0 ll : Binary64) : β :=
  let th := y * fsSh r s0
  let tl := fsTl nf y (fsSh r s0) (fsLo nf r s0 ll)
  let v := fsV nf y (fsM nf r s0)
  if fsRangeW a b th tl then last (fsT E v) (Q (th - (v - d64 wSH44)) tl (fsTt E v)) tl
    (th - (v - d64 wSH44) + tl) else far v tl th

def crLast (nf : Bool) (T q tl _re : Binary64) : Binary64 × BitVec 64 := fsEnd nf T q (fse nf tl)
def p0Last (nf : Bool) (T q _tl _re : Binary64) : Binary64 × BitVec 64 := (ma nf T q T, 0#64)

/-- The width of the interval version. -/
def fseIn (nf : Bool) (tl : Binary64) : Binary64 :=
  ma nf (ExecFloat.Binary.abs tl) (d64 (wW1 nf)) (d64 (wW3 nf))

def inLast (nf : Bool) (T q tl re : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let p := nbrTQF nf T q (nbrWF nf T re (fseIn nf tl))
  (p.1, p.2, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.2) -
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1) - 1#64) |||
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.2)) >>> 52))

/-- The bound of `|tl|` for `enc`. -/
def bTl (nf : Bool) : BitVec 64 := if nf then wTlN else wTlIn
noncomputable def rTl (nf : Bool) : ℝ := if nf then 11 / 1024 else 15 / 1024

theorem fseIn_spec (nf : Bool) {tl : Binary64} (ft : Fin64 tl) (ht : |val tl| < rTl nf) :
    Fin64 (fseIn nf tl) ∧ kE nf |val tl| + 1 / 2 ^ 88 + 15 / 10000 / 2 ^ (if nf then 52 else 53) + 1 / 2 ^ 90 ≤ val (fseIn nf tl) ∧
      val (fseIn nf tl) ≤ 1 / 2 ^ 56 - 1 / 2 ^ 90 := by
  have t0 := abs_nonneg (val tl)
  cases nf
  · rw [rTl, ite_eq_right (by decide)] at ht
    obtain ⟨f, e⟩ := width false ft (ht.trans (by norm_num)) (a := wW1 false) (b := wW3 false) (A := 1 / 2 ^ 50)
      (B := 5 / 4 / 2 ^ 61)
      (by have := of_decodes (w := wW1 false) (q := 1 / 2 ^ 50) (by decide +kernel)
          exact ⟨this.1, by rw [this.2]; norm_num⟩)
      (by have := of_decodes (w := wW3 false) (q := 5 / 4 / 2 ^ 61) (by decide +kernel)
          exact ⟨this.1, by rw [this.2]; norm_num⟩) (by positivity) (by norm_num) (by positivity) (by norm_num)
    obtain ⟨e1, e2⟩ := abs_le.1 e
    refine ⟨f, ?_, by unfold fseIn; linarith only [e2, ht]⟩
    rw [kE, ite_eq_right (by decide), ite_eq_right (by decide)]; unfold fseIn; linarith only [e1, t0]
  · rw [rTl, ite_eq_left rfl] at ht
    obtain ⟨f, e⟩ := width true ft (ht.trans (by norm_num)) (a := wW1 true) (b := wW3 true) (A := 21 / 2 / 2 ^ 53)
      (B := 5 / 4 / 2 ^ 60)
      (by have := of_decodes (w := wW1 true) (q := 21 / 2 / 2 ^ 53) (by decide +kernel)
          exact ⟨this.1, by rw [this.2]; norm_num⟩)
      (by have := of_decodes (w := wW3 true) (q := 5 / 4 / 2 ^ 60) (by decide +kernel)
          exact ⟨this.1, by rw [this.2]; norm_num⟩) (by positivity) (by norm_num) (by positivity) (by norm_num)
    obtain ⟨e1, e2⟩ := abs_le.1 e
    refine ⟨f, ?_, by unfold fseIn; linarith only [e2, ht]⟩
    rw [kE, ite_eq_left rfl, ite_eq_left rfl]; unfold fseIn; linarith only [e1, t0]

/-! ## The programs -/

/-- `(th, tl, v)` on `[ll, s0, r, y, …]`. -/
def fkPIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  -- ph: [ll, s0, r, y]; sh: [ph, ll, s0, r, y]; r2: [sh, ph, ll, s0, r, y]
  .note (.rem "th + tl = y*log2 x; v holds th rounded to a multiple of 2^-8") <|
  .let_ "ph" (.mul64 (v# 2) (.f64 wC1h))
  (.let_ "sh" (.add64 (v# 2) (v# 0))
  (.let_ "r2" (.mul64 (v# 4) (v# 4))
  -- lo: [r2, sh, ph, ll, s0, r, y]
  (.let_ "lo" (fsLoIR nf (v# 0) (v# 5) (v# 1) (v# 4) (v# 2) (v# 3))
  -- th: [lo, r2, sh, ph, ll, s0, r, y]; then [th, lo, r2, sh, …]
  (.let_ "th" (.mul64 (v# 7) (v# 2))
  (.tcons (v# 0) (.tcons (maIR nf (v# 8) (v# 1) (pdTPIR nf (v# 8) (v# 3) (v# 0)))
    (.tcons (maIR nf (v# 8) (maIR nf (v# 2) (.f64 wC2) (v# 3)) (.f64 wSH44)) .tnil)))))))

def fkRangeIR {Γ : List Ty} (a b : BitVec 64) (th tl : Exp Γ .f64) : Exp Γ .bool :=
  .eq (.or
    (.ite (.ult (.and (.bits64 th) (.word 0x7fffffffffffffff#64)) (.word a)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.and (.bits64 tl) (.word 0x7fffffffffffffff#64)) (.word b)) (.word 0#64)
      (.word 1#64))) (.word 0#64)

/-- `fsq0`, from `rr`, `re`, `re²`, `tl` and `Tt`. -/
def fsq0IR (nf : Bool) {Γ : List Ty} (rr re e2 tl Tt : Exp Γ .f64) : Exp Γ .f64 :=
  maIR nf rr (.f64 wLN) (maIR nf e2
    (maIR nf e2 (maIR nf re (.f64 wE5) (.f64 wE4)) (maIR nf re (.f64 wE3) (.f64 wE2)))
    (maIR nf tl (.f64 wLN) Tt))

/-- The context of the last step: `q, T` and what precedes, down to `tl` at `7`. -/
abbrev EndCtx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .u64 :: .u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ

/-- The exponential on `[v, tl, th, …]`, then `last` on `[q, T, j, b, e2, re, rr, v, tl, th, …]`. -/
def fkEIR (E : List (BitVec 64)) {Γ : List Ty} {t : Ty}
    (q : ∀ {Δ : List Ty}, Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64)
    (last : Exp (EndCtx Γ) t) : Exp (.f64 :: .f64 :: .f64 :: Γ) t :=
  .note (.rem "2^(th + tl) = T*(1 + q): T from the table, q a polynomial in the rest re") <|
  .let_ "rr" (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wSH44)))
  (.let_ "re" (.add64 (v# 0) (v# 2))
  (.let_ "e2" (.mul64 (v# 0) (v# 0))
  (.let_ "b" (.bits64 (v# 3))
  (.let_ "j" (.shl (.and (v# 0) (.word 255#64)) 1)
  (.let_ "T" (.ofBits64 (.iadd (.shl (v# 1) 44) (.table "" E (.trunc (v# 0)))))
  (.let_ "q" (q (v# 5) (v# 4) (v# 3) (v# 7) (.ofBits64 (.table "" E (.trunc (.iadd (v# 1) (.word 1#64))))))
    last))))))

/-- `|tl|·2^-50 + w`, or with the factor for `nf`. -/
def widthIR (nf : Bool) {Γ : List Ty} (tl : Exp Γ .f64) (w : Nat) : Exp Γ .f64 :=
  maIR nf (.ofBits64 (.and (.bits64 tl) (.word 0x7fffffffffffffff#64))) (.f64 (wW1 nf)) (.f64 w)

def crLastIR (nf : Bool) {Γ : List Ty} : Exp (EndCtx Γ) (.tup [.f64, .u64]) := match nf with
  | false => .note (.rem "Ziv's test: T*(1 + q -+ e), the two ends of the error bound, round alike") <|
.let_ "e" (widthIR false (v# 8) (wW2 false))
    (.tcons (.fma64 (v# 2) (v# 1) (v# 2))
      (.tcons (.ite (.eq (.bits64 (.fma64 (v# 2) (.sub64 (v# 1) (v# 0)) (v# 2)))
        (.bits64 (.fma64 (v# 2) (.add64 (v# 1) (v# 0)) (v# 2)))) (.word 0#64) (.word 1#64)) .tnil))
  | true => .note (.rem "Ziv's test: T*(1 + q -+ e), the two ends of the error bound, round alike") <|
.let_ "e" (widthIR true (v# 8) (wW2 true))
    (.let_ "hi" (maIR true (v# 2) (.add64 (v# 1) (v# 0)) (v# 2))
    (.tcons (v# 0) (.tcons (.ite (.eq (.bits64 (maIR true (v# 3) (.sub64 (v# 2) (v# 1)) (v# 3)))
        (.bits64 (v# 0))) (.word 0#64) (.word 1#64)) .tnil)))

theorem crLastIR_eval (nf : Bool) (q T : Binary64) (j b : BitVec 64) (e2 re rr v tl : Binary64)
    {Γ : List Ty} (ρ : Env (.f64 :: Γ)) :
    (crLastIR nf (Γ := Γ)).evalP P0 (.cons q (.cons T (.cons j (.cons b (.cons e2 (.cons re (.cons rr (.cons v
      (.cons tl ρ))))))))) = ((crLast nf T q tl re).1, (crLast nf T q tl re).2, ()) := by
  cases nf <;> simp only [crLastIR, widthIR, maIR_eval, Exp.evalP, Env.get, Mathri.Pow.ofBits_abs] <;> rfl

def p0LastIR (nf : Bool) {Γ : List Ty} : Exp (EndCtx Γ) (.tup [.f64, .u64]) :=
  .tcons (maIR nf (v# 1) (v# 0) (v# 1)) (.tcons (.word 0#64) .tnil)

/-- `w` from `T`, `e` and `h` (`nbrWF`). -/
def nbrWIR (nf : Bool) {Γ : List Ty} (T e h : Exp Γ .f64) : Exp Γ .f64 := match nf with
  | false => .fma64 T (.neg64 e) h
  | true => .sub64 h (.mul64 T e)

/-- The lower end (`nbrTQF`). -/
def nbrLoIR (nf : Bool) {Γ : List Ty} (T q w : Exp Γ .f64) : Exp Γ .f64 := match nf with
  | false => .add64 T (.fma64 T q (.neg64 w))
  | true => .add64 T (.sub64 (.mul64 T q) w)

theorem nbrWIR_eval (nf : Bool) {pool : Nat → Binary32} {Γ : List Ty} (T e h : Exp Γ .f64) (ρ : Env Γ) (s : Binary64)
    (hh : h.evalP pool ρ = ExecFloat.Binary.ofNatBits
      ((nbrD (T.evalP pool ρ) s &&& 0x7ff0000000000000#64) - 0x0350000000000001#64).toNat) :
    (nbrWIR nf T e h).evalP pool ρ = nbrWF nf (T.evalP pool ρ) s (e.evalP pool ρ) := by
  cases nf <;> simp only [nbrWIR, nbrWF, nbrWE, Exp.evalP, hh]

theorem nbrLoIR_eval (nf : Bool) {pool : Nat → Binary32} {Γ : List Ty} (T q w : Exp Γ .f64) (ρ : Env Γ) :
    (nbrLoIR nf T q w).evalP pool ρ = (nbrTQF nf (T.evalP pool ρ) (q.evalP pool ρ) (w.evalP pool ρ)).1 := by
  cases nf <;> rfl

theorem nbrHi_eq (nf : Bool) (T q w : Binary64) : T + ma nf T q w = (nbrTQF nf T q w).2 := by cases nf <;> rfl

def inLastIR (nf : Bool) {Γ : List Ty} : Exp (EndCtx Γ) (.tup [.f64, .f64, .u64]) :=
  -- e: [q, T, …]; w: [e, q, T, …]; lo: [w, e, q, T, …]; hi: [lo, w, e, q, T, …]
  .note (.rem "The neighbours of the result, accepted when they are one ulp apart") <|
  .let_ "e" (widthIR nf (v# 8) (wW3 nf))
  (.let_ "w" (nbrWIR nf (v# 2) (v# 0) (.ofBits64 (.isub (.and (.isub (.bits64 (v# 2)) (.shr (.bits64 (v# 6)) 63))
    (.word 0x7ff0000000000000#64)) (.word 0x0350000000000001#64))))
  (.let_ "lo" (nbrLoIR nf (v# 3) (v# 2) (v# 0))
  (.let_ "hi" (.add64 (v# 4) (maIR nf (v# 4) (v# 3) (v# 1)))
  (.tcons (v# 1) (.tcons (v# 0) (.tcons (.or (.isub (.isub (.bits64 (v# 0)) (.bits64 (v# 1)))
    (.word 1#64)) (.shr (.xor (.bits64 (v# 1)) (.bits64 (v# 0))) 52)) .tnil))))))

/-! ### Off the range -/

/-- `1033` and `-1085`: beyond them `2^X` overflows, or is below half of the least binary64. -/
def wHi : Nat := 0x4090240000000000
def wLo : Nat := 0xc090f40000000000

/-- `hi` for `th > a`, `lo` for `th < b`, else `mid`. -/
def farE {β : Type} (a b : Nat) (hi lo mid : β) (th : Binary64) : β :=
  if decide (d64 a < th) then hi else if decide (th < d64 b) then lo else mid

def farIR {Γ : List Ty} {t : Ty} (a b : Nat) (th : Exp Γ .f64) (hi lo mid : Exp Γ t) : Exp Γ t :=
  .ite (.lt64 (.f64 a) th) hi (.ite (.lt64 th (.f64 b)) lo mid)

/-- `+∞` or `+0`, raising their flags; else the flag of the cold path. For `cr`: the others promise no exceptions,
and an underflow can cost more than the whole program. -/
def farIR1 {Γ : List Ty} (a b : Nat) (th : Exp Γ .f64) : Exp Γ (.tup [.f64, .u64]) :=
  farIR a b th (.tcons (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word 0x7ff0000000000000#64)))
      (.tcons (.word 0#64) .tnil))
    (.tcons (.flag .underflow (.f64 1) (.f64 0)) (.tcons (.word 0#64) .tnil))
    (.tcons (.f64 0) (.tcons (.word 1#64) .tnil))

/-- `2^X` for `th < 0` down to `-1085`, scaled down at the end (`Mathri.Pow.F64.Down`), on `[v, tl, th, …]`; else the
flag of the cold path. -/
def dnIR (nf : Bool) (E : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  .ite (.lt64 (v# 2) (.f64 0))
    (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wTl))
      -- rr: [v, tl, th]; re: [rr, v, tl]; e2: [re, rr, v, tl]; b: [e2, re, rr, v, tl]; j: [b, e2, re, rr, v, tl];
      -- T: [j, b, e2, re, rr, v, tl]; q: [T, j, b, e2, re, rr, v, tl]
      (.note (.rem "A subnormal result: computed scaled up, rounded once at the end") <|
      .let_ "rr" (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wSH44)))
      (.let_ "re" (.add64 (v# 0) (v# 2))
      (.let_ "e2" (.mul64 (v# 0) (v# 0))
      (.let_ "b" (.iadd (.bits64 (v# 3)) (.word 32768#64))
      (.let_ "j" (.shl (.and (v# 0) (.word 255#64)) 1)
      (.let_ "T" (.ofBits64 (.iadd (.shl (v# 1) 44) (.table "" E (.trunc (v# 0)))))
      (.let_ "q" (fsq0IR nf (v# 5) (v# 4) (v# 3) (v# 7) (.ofBits64 (.table "" E (.trunc (.iadd (v# 1) (.word 1#64))))))
      (.tcons (.mul64 (maIR nf (v# 1) (v# 0) (v# 1)) (.f64 wDn)) (.tcons (.word 0#64) .tnil)))))))))
      (.tcons (.f64 0) (.tcons (.word 1#64) .tnil)))
    (.tcons (.f64 0) (.tcons (.word 1#64) .tnil))

/-- For `p0`: subnormal results too, and no exceptions. -/
def farIR0 (nf : Bool) (E : List (BitVec 64)) {Γ : List Ty} (a b : Nat) :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  farIR a b (v# 2) (.tcons (.ofBits64 (.word 0x7ff0000000000000#64)) (.tcons (.word 0#64) .tnil))
    (.tcons (.f64 0) (.tcons (.word 0#64) .tnil)) (dnIR nf E)

/-- Their enclosures. -/
def farIR2 {Γ : List Ty} (a b : Nat) (th : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64]) :=
  farIR a b th (.tcons (.f64 0x7fefffffffffffff)
      (.tcons (.ofBits64 (.word 0x7ff0000000000000#64)) (.tcons (.word 0#64) .tnil)))
    (.tcons (.f64 0) (.tcons (.f64 1) (.tcons (.word 0#64) .tnil)))
    (.tcons (.f64 0) (.tcons (.f64 0) (.tcons (.word 1#64) .tnil)))

/-- What they compute. -/
def farV (a b : Nat) : Binary64 → Binary64 × BitVec 64 × Unit :=
  farE a b (d64 0x7ff0000000000000, 0#64, ()) (d64 0, 0#64, ()) (d64 0, 1#64, ())
def dnRun (nf : Bool) (E : List (BitVec 64)) (v tl th : Binary64) : Binary64 :=
  dn (ma nf (fsTd E v) (fsq0 nf (th - (v - d64 wSH44)) tl (fsTtd E v)) (fsTd E v))
def dnV (nf : Bool) (E : List (BitVec 64)) (v tl th : Binary64) : Binary64 × BitVec 64 × Unit :=
  if decide (th < d64 0) then
    if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits tl) &&& 0x7fffffffffffffff#64).toNat < wTl.toNat) then
      (dnRun nf E v tl th, 0#64, ()) else (d64 0, 1#64, ())
  else (d64 0, 1#64, ())
def farV0 (nf : Bool) (E : List (BitVec 64)) (v tl th : Binary64) : Binary64 × BitVec 64 × Unit :=
  farE wHi wLo (d64 0x7ff0000000000000, 0#64, ()) (d64 0, 0#64, ()) (dnV nf E v tl th) th
def farIn : Binary64 → Binary64 × Binary64 × BitVec 64 × Unit :=
  farE wHi wLo (d64 0x7fefffffffffffff, d64 0x7ff0000000000000, 0#64, ()) (d64 0, d64 1, 0#64, ())
    (d64 0, d64 0, 1#64, ())

/-! ### The whole -/

/-- The whole on `[ll, s0, r, y, …]`. -/
def fkIR (nf : Bool) (E : List (BitVec 64)) (a b : BitVec 64) {Γ : List Ty} {t : Ty}
    (q : ∀ {Δ : List Ty}, Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64)
    (last : Exp (EndCtx (.f64 :: .f64 :: .f64 :: .f64 :: Γ)) t)
    (dead : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t :=
  .unpack (names := ["th", "tl", "v"]) (fkPIR nf) (.ite (fkRangeIR a b (v# 2) (v# 1)) (fkEIR E q last) dead)

private theorem fkPIR_eval (nf : Bool) {pool : Nat → Binary32} {Γ : List Ty} (y r s0 ll : Binary64) (ρ : Env Γ) :
    (fkPIR nf (Γ := Γ)).evalP pool (.cons ll (.cons s0 (.cons r (.cons y ρ)))) =
      (y * fsSh r s0, fsTl nf y (fsSh r s0) (fsLo nf r s0 ll), fsV nf y (fsM nf r s0), ()) := by
  simp only [fkPIR, fsLoIR, maIR_eval, pdTPIR_eval, Exp.evalP, Env.get]
  rfl

theorem fkIR_eval (nf : Bool) (E : List (BitVec 64)) (a b : BitVec 64) {pool : Nat → Binary32} {Γ : List Ty} {t : Ty}
    (q : ∀ {Δ : List Ty}, Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64)
    (last : Exp (EndCtx (.f64 :: .f64 :: .f64 :: .f64 :: Γ)) t)
    (dead : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t)
    (Q : Binary64 → Binary64 → Binary64 → Binary64) (last' : Binary64 → Binary64 → Binary64 → Binary64 → t.denote)
    (dead' : Binary64 → Binary64 → Binary64 → t.denote)
    (hq : ∀ {Δ : List Ty} (ρ : Env Δ) (rr re e2 tl Tt : Exp Δ .f64),
      re.evalP pool ρ = rr.evalP pool ρ + tl.evalP pool ρ →
      e2.evalP pool ρ = re.evalP pool ρ * re.evalP pool ρ →
      (q rr re e2 tl Tt).evalP pool ρ = Q (rr.evalP pool ρ) (tl.evalP pool ρ) (Tt.evalP pool ρ))
    (hl : ∀ q T j b e2 re rr v tl (ρ : Env (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ)),
      last.evalP pool (.cons q (.cons T (.cons j (.cons b (.cons e2 (.cons re (.cons rr (.cons v
        (.cons tl ρ))))))))) = last' T q tl re)
    (hd : ∀ v tl th ρ, dead.evalP pool (.cons v (.cons tl (.cons th ρ))) = dead' v tl th) (y r s0 ll : Binary64) (ρ : Env Γ) :
    (fkIR nf E a b q last dead).evalP pool (.cons ll (.cons s0 (.cons r (.cons y ρ)))) =
      fkRun nf E a b Q last' dead' y r s0 ll := by
  have he : ∀ v tl th : Binary64, (fkEIR E q last).evalP pool
      (.cons v (.cons tl (.cons th (.cons ll (.cons s0 (.cons r (.cons y ρ))))))) =
        last' (fsT E v) (Q (th - (v - d64 wSH44)) tl (fsTt E v)) tl (th - (v - d64 wSH44) + tl) := fun v tl th => by
    simp only [fkEIR, Exp.evalP, Env.get]
    rw [hl, hq _ _ _ _ _ _ rfl rfl]
    simp only [Exp.evalP, Env.get]
    rfl
  simp only [fkIR, fkRangeIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, fkPIR_eval, hd, he]
  unfold fkRun
  simp only []
  change (if fsRangeW a b _ _ then _ else _) = _
  split_ifs <;> rfl

end Mathri.Pow.F64.Fs
