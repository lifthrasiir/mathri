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
public import Mathri.F64.NbrW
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
/-- `1.25·2^-61`. -/
def wW3 : Nat := 0x3c24000000000000

/-- The program's end, `last T q tl re`, on the range `|th| < a`, `|tl| < b`, and `far v tl th` off it. -/
def fkRun {β : Type} (E : List (BitVec 64)) (a b : BitVec 64)
    (Q : Binary64 → Binary64 → Binary64 → Binary64) (last : Binary64 → Binary64 → Binary64 → Binary64 → β)
    (far : Binary64 → Binary64 → Binary64 → β) (y r s0 ll : Binary64) : β :=
  let th := y * fsSh r s0
  let tl := fsTl y (fsSh r s0) (fsLo r s0 ll)
  let v := fsV y (fsM r s0)
  if fsRangeW a b th tl then last (fsT E v) (Q (th - (v - d64 wSH44)) tl (fsTt E v)) tl
    (th - (v - d64 wSH44) + tl) else far v tl th

def crLast (T q tl _re : Binary64) : Binary64 × BitVec 64 := fsEnd T q (fse tl)
def p0Last (T q _tl _re : Binary64) : Binary64 × BitVec 64 := (ExecFloat.Binary.fma T q T, 0#64)

/-- The width of the interval version. -/
def fseIn (tl : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.abs tl) (d64 wW1) (d64 wW3)

def inLast (T q tl re : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let p := nbrTQW T q (nbrWE T re (fseIn tl))
  (p.1, p.2, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.2) -
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1) - 1#64) |||
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.2)) >>> 52))

theorem fseIn_spec {tl : Binary64} (ft : Fin64 tl) (ht : |val tl| < 15 / 1024) :
    Fin64 (fseIn tl) ∧ 8 / 2 ^ 53 * |val tl| * (1 - 1 / 2 ^ 50) + 5 / 2 / 2 ^ 62 * (1 - 1 / 2 ^ 50) ≤ val (fseIn tl) ∧
      val (fseIn tl) ≤ 1 / 2 ^ 56 - 1 / 2 ^ 90 := by
  have h1 : Fin64 (d64 wW1) ∧ val (d64 wW1) = 1 / 2 ^ 50 := by
    have := of_decodes (w := wW1) (q := 1 / 2 ^ 50) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have h2 : Fin64 (d64 wW3) ∧ val (d64 wW3) = 5 / 4 / 2 ^ 61 := by
    have := of_decodes (w := wW3) (q := 5 / 4 / 2 ^ 61) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have t0 := abs_nonneg (val tl)
  obtain ⟨f, e, -⟩ := rn_fma (abs_fin ft) h1.1 h2.1 (A := 1) (B := 1) (C := 1)
    (by rw [val_abs ft, abs_abs]; linarith only [ht])
    (by rw [h1.2, abs_of_pos (by positivity)]; norm_num)
    (by rw [h2.2, abs_of_pos (by positivity)]; norm_num) (by norm_num)
  have e := weaken_η e
  rw [val_abs ft, h1.2, h2.2, abs_of_nonneg (show 0 ≤ |val tl| * (1 / 2 ^ 50) + 5 / 4 / 2 ^ 61 by positivity)] at e
  exact ⟨f, by unfold fseIn; linarith only [(abs_le.1 e).1, t0], by unfold fseIn; linarith only [(abs_le.1 e).2, ht]⟩

/-! ## The programs -/

/-- `(th, tl, v)` on `[ll, s0, r, y, …]`. -/
def fkPIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  -- ph: [ll, s0, r, y]; sh: [ph, ll, s0, r, y]; r2: [sh, ph, ll, s0, r, y]
  .let_ (.mul64 (v# 2) (.f64 wC1h))
  (.let_ (.add64 (v# 2) (v# 0))
  (.let_ (.mul64 (v# 4) (v# 4))
  -- lo: [r2, sh, ph, ll, s0, r, y]
  (.let_ (fsLoIR (v# 0) (v# 5) (v# 1) (v# 4) (v# 2) (v# 3))
  -- th: [lo, r2, sh, ph, ll, s0, r, y]; then [th, lo, r2, sh, …]
  (.let_ (.mul64 (v# 7) (v# 2))
  (.tcons (v# 0) (.tcons (.fma64 (v# 8) (v# 1) (.fma64 (v# 8) (v# 3) (.neg64 (v# 0))))
    (.tcons (.fma64 (v# 8) (.fma64 (v# 2) (.f64 wC2) (v# 3)) (.f64 wSH44)) .tnil)))))))

def fkRangeIR {Γ : List Ty} (a b : BitVec 64) (th tl : Exp Γ .f64) : Exp Γ .bool :=
  .eq (.or
    (.ite (.ult (.and (.bits64 th) (.word 0x7fffffffffffffff#64)) (.word a)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.and (.bits64 tl) (.word 0x7fffffffffffffff#64)) (.word b)) (.word 0#64)
      (.word 1#64))) (.word 0#64)

/-- `fsq0`, from `rr`, `re`, `re²`, `tl` and `Tt`. -/
def fsq0IR {Γ : List Ty} (rr re e2 tl Tt : Exp Γ .f64) : Exp Γ .f64 :=
  .fma64 rr (.f64 wLN) (.fma64 e2
    (.fma64 e2 (.fma64 re (.f64 wE5) (.f64 wE4)) (.fma64 re (.f64 wE3) (.f64 wE2)))
    (.fma64 tl (.f64 wLN) Tt))

/-- The context of the last step: `q, T` and what precedes, down to `tl` at `7`. -/
abbrev EndCtx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .u64 :: .u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ

/-- The exponential on `[v, tl, th, …]`, then `last` on `[q, T, j, b, e2, re, rr, v, tl, th, …]`. -/
def fkEIR (E : List (BitVec 64)) {Γ : List Ty} {t : Ty}
    (q : ∀ {Δ : List Ty}, Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64)
    (last : Exp (EndCtx Γ) t) : Exp (.f64 :: .f64 :: .f64 :: Γ) t :=
  .let_ (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wSH44)))
  (.let_ (.add64 (v# 0) (v# 2))
  (.let_ (.mul64 (v# 0) (v# 0))
  (.let_ (.bits64 (v# 3))
  (.let_ (.shl (.and (v# 0) (.word 255#64)) 1)
  (.let_ (.ofBits64 (.iadd (.shl (v# 1) 44) (.table E (.trunc (v# 0)))))
  (.let_ (q (v# 5) (v# 4) (v# 3) (v# 7) (.ofBits64 (.table E (.trunc (.iadd (v# 1) (.word 1#64))))))
    last))))))

/-- `|tl|·2^-50 + w`. -/
def widthIR {Γ : List Ty} (tl : Exp Γ .f64) (w : Nat) : Exp Γ .f64 :=
  .fma64 (.ofBits64 (.and (.bits64 tl) (.word 0x7fffffffffffffff#64))) (.f64 wW1) (.f64 w)

def crLastIR {Γ : List Ty} : Exp (EndCtx Γ) (.tup [.f64, .u64]) :=
  .let_ (widthIR (v# 8) wW2)
  (.tcons (.fma64 (v# 2) (v# 1) (v# 2))
    (.tcons (.ite (.eq (.bits64 (.fma64 (v# 2) (.sub64 (v# 1) (v# 0)) (v# 2)))
      (.bits64 (.fma64 (v# 2) (.add64 (v# 1) (v# 0)) (v# 2)))) (.word 0#64) (.word 1#64)) .tnil))

def p0LastIR {Γ : List Ty} : Exp (EndCtx Γ) (.tup [.f64, .u64]) :=
  .tcons (.fma64 (v# 1) (v# 0) (v# 1)) (.tcons (.word 0#64) .tnil)

def inLastIR {Γ : List Ty} : Exp (EndCtx Γ) (.tup [.f64, .f64, .u64]) :=
  -- e: [q, T, …]; w: [e, q, T, …]; lo: [w, e, q, T, …]; hi: [lo, w, e, q, T, …]
  .let_ (widthIR (v# 8) wW3)
  (.let_ (.fma64 (v# 2) (.neg64 (v# 0)) (.ofBits64 (.isub (.and (.isub (.bits64 (v# 2)) (.shr (.bits64 (v# 6)) 63))
    (.word 0x7ff0000000000000#64)) (.word 0x0350000000000001#64))))
  (.let_ (.add64 (v# 3) (.fma64 (v# 3) (v# 2) (.neg64 (v# 0))))
  (.let_ (.add64 (v# 4) (.fma64 (v# 4) (v# 3) (v# 1)))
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
def dnIR (E : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  .ite (.lt64 (v# 2) (.f64 0))
    (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wTl))
      -- rr: [v, tl, th]; re: [rr, v, tl]; e2: [re, rr, v, tl]; b: [e2, re, rr, v, tl]; j: [b, e2, re, rr, v, tl];
      -- T: [j, b, e2, re, rr, v, tl]; q: [T, j, b, e2, re, rr, v, tl]
      (.let_ (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wSH44)))
      (.let_ (.add64 (v# 0) (v# 2))
      (.let_ (.mul64 (v# 0) (v# 0))
      (.let_ (.iadd (.bits64 (v# 3)) (.word 32768#64))
      (.let_ (.shl (.and (v# 0) (.word 255#64)) 1)
      (.let_ (.ofBits64 (.iadd (.shl (v# 1) 44) (.table E (.trunc (v# 0)))))
      (.let_ (fsq0IR (v# 5) (v# 4) (v# 3) (v# 7) (.ofBits64 (.table E (.trunc (.iadd (v# 1) (.word 1#64))))))
      (.tcons (.mul64 (.fma64 (v# 1) (v# 0) (v# 1)) (.f64 wDn)) (.tcons (.word 0#64) .tnil)))))))))
      (.tcons (.f64 0) (.tcons (.word 1#64) .tnil)))
    (.tcons (.f64 0) (.tcons (.word 1#64) .tnil))

/-- For `p0`: subnormal results too, and no exceptions. -/
def farIR0 (E : List (BitVec 64)) {Γ : List Ty} (a b : Nat) :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  farIR a b (v# 2) (.tcons (.ofBits64 (.word 0x7ff0000000000000#64)) (.tcons (.word 0#64) .tnil))
    (.tcons (.f64 0) (.tcons (.word 0#64) .tnil)) (dnIR E)

/-- Their enclosures. -/
def farIR2 {Γ : List Ty} (a b : Nat) (th : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64]) :=
  farIR a b th (.tcons (.f64 0x7fefffffffffffff)
      (.tcons (.ofBits64 (.word 0x7ff0000000000000#64)) (.tcons (.word 0#64) .tnil)))
    (.tcons (.f64 0) (.tcons (.f64 1) (.tcons (.word 0#64) .tnil)))
    (.tcons (.f64 0) (.tcons (.f64 0) (.tcons (.word 1#64) .tnil)))

/-- What they compute. -/
def farV (a b : Nat) : Binary64 → Binary64 × BitVec 64 × Unit :=
  farE a b (d64 0x7ff0000000000000, 0#64, ()) (d64 0, 0#64, ()) (d64 0, 1#64, ())
def dnRun (E : List (BitVec 64)) (v tl th : Binary64) : Binary64 :=
  dn (ExecFloat.Binary.fma (fsTd E v) (fsq0 (th - (v - d64 wSH44)) tl (fsTtd E v)) (fsTd E v))
def dnV (E : List (BitVec 64)) (v tl th : Binary64) : Binary64 × BitVec 64 × Unit :=
  if decide (th < d64 0) then
    if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits tl) &&& 0x7fffffffffffffff#64).toNat < wTl.toNat) then
      (dnRun E v tl th, 0#64, ()) else (d64 0, 1#64, ())
  else (d64 0, 1#64, ())
def farV0 (E : List (BitVec 64)) (v tl th : Binary64) : Binary64 × BitVec 64 × Unit :=
  farE wHi wLo (d64 0x7ff0000000000000, 0#64, ()) (d64 0, 0#64, ()) (dnV E v tl th) th
def farIn : Binary64 → Binary64 × Binary64 × BitVec 64 × Unit :=
  farE wHi wLo (d64 0x7fefffffffffffff, d64 0x7ff0000000000000, 0#64, ()) (d64 0, d64 1, 0#64, ())
    (d64 0, d64 0, 1#64, ())

/-! ### The whole -/

/-- The whole on `[ll, s0, r, y, …]`. -/
def fkIR (E : List (BitVec 64)) (a b : BitVec 64) {Γ : List Ty} {t : Ty}
    (q : ∀ {Δ : List Ty}, Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64 → Exp Δ .f64)
    (last : Exp (EndCtx (.f64 :: .f64 :: .f64 :: .f64 :: Γ)) t)
    (dead : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t :=
  .unpack fkPIR (.ite (fkRangeIR a b (v# 2) (v# 1)) (fkEIR E q last) dead)

private theorem fkPIR_eval {pool : Nat → Binary32} {Γ : List Ty} (y r s0 ll : Binary64) (ρ : Env Γ) :
    (fkPIR (Γ := Γ)).evalP pool (.cons ll (.cons s0 (.cons r (.cons y ρ)))) =
      (y * fsSh r s0, fsTl y (fsSh r s0) (fsLo r s0 ll), fsV y (fsM r s0), ()) := by
  simp only [fkPIR, fsLoIR, Exp.evalP, Env.get]
  rfl

theorem fkIR_eval (E : List (BitVec 64)) (a b : BitVec 64) {pool : Nat → Binary32} {Γ : List Ty} {t : Ty}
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
    (fkIR E a b q last dead).evalP pool (.cons ll (.cons s0 (.cons r (.cons y ρ)))) =
      fkRun E a b Q last' dead' y r s0 ll := by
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
