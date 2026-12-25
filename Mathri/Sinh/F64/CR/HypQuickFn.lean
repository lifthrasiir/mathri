/-
The correctly rounded binary64 `sinh` and `cosh` in two stages, as MathriIR programs and their Lean
models. One reduction of the signed `x` serves `e^x/2` and `e^-x/2`:

    if lo ≤ |x| < 3.4                         lo = 1/16 (sinh), 2^-26 (cosh)
      s = fma(x, INV, SH);  k = s - SH        SH = 1.5·2^52 - 512, which halves both exponentials
      r = fma(-k, L2L, fma(-k, L2H, x))       `Mathri.Exp.quickERed`
      v = bits(s);  u = -1024 - v             end in n - 512 and -n - 512
      tp, lp;  tm, lm                         2^(±n/512)/2 from the words v and u, with 42 bits
      e = fma(r², C4, 1/2);  o = C3·r         the even and the odd part of the polynomial
      qp = fma(r², e + o, r + fma(lp, r, lp))
      qm = fma(r², e - o, fma(-lm, r, lm) - r)
      S = tp + tm;  h = tp - tm (sinh), S (cosh)                  exact
      l = fma(tp, qp, ∓(tm·qm));  g = S·0x1.64p-61
      if h + (l - g) = h + (l + g) then h + l else slow(x)
    else slow(x)

`slow` is a whole correctly rounded program, called cold.
-/
module

public import Mathri.Exp.F64.CR.QuickFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.F64 (d64)

/-- The words of `1/16`, `2^-26` and `3.4`. -/
def wQuickLoS : BitVec 64 := 0x3fb0000000000000#64
def wQuickLoC : BitVec 64 := 0x3e50000000000000#64
def wQuickHiH : BitVec 64 := 0x400b333333333333#64
/-- `1.5·2^52 - 512`. -/
def wQSHb : Nat := 0x4337fffffffffe00
/-- `0x1.64p-61`, the half width of the rounding test relative to `S`. -/
def wQuickG : Nat := 0x3c26400000000000

/-! ## The Lean models -/

/-- `e ± o`: the factor of `r²`. -/
def quickHPF (sub : Bool) (r : Binary64) : Binary64 :=
  let e := ExecFloat.Binary.fma (r * r) (d64 wQC4) (d64 wQC2)
  let o := d64 wQC3 * r
  if sub then e - o else e + o

/-- The kernel: `(tp, qp, tm, qm)` with `tp + tp·qp ≈ e^x/2` and `tm + tm·qm ≈ e^-x/2`. -/
def quickHF (T : List (BitVec 64)) (x : Binary64) : (Binary64 × Binary64) × (Binary64 × Binary64) :=
  let s := ExecFloat.Binary.fma x (d64 wQInv) (d64 wQSHb)
  let k := s - d64 wQSHb
  let r := ExecFloat.Binary.fma (-k) (d64 wQL2L) (ExecFloat.Binary.fma (-k) (d64 wQL2H) x)
  let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let u := 0xfffffffffffffc00#64 - v
  let lp := quickTrF T v
  let lm := quickTrF T u
  ((quickTF T v, ExecFloat.Binary.fma (r * r) (quickHPF false r) (r + ExecFloat.Binary.fma lp r lp)),
    (quickTF T u,
      ExecFloat.Binary.fma (r * r) (quickHPF true r) (ExecFloat.Binary.fma (-lm) r lm - r)))

/-- `RN(h + l)` when it passes the rounding test of width `S·0x1.64p-61`, else `z`. -/
def quickHEndF (S h l z : Binary64) : Binary64 :=
  let g := S * d64 wQuickG
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l - g))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l + g))) then h + l else z

/-- `S ≈ cosh x`, the scale of the errors. -/
def quickHS (T : List (BitVec 64)) (x : Binary64) : Binary64 := (quickHF T x).1.1 + (quickHF T x).2.1

/-- `h` for `sinh`. -/
def quickSh (T : List (BitVec 64)) (x : Binary64) : Binary64 := (quickHF T x).1.1 - (quickHF T x).2.1

/-- `l` for `sinh`: `h + l ≈ sinh x`. -/
def quickSl (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (quickHF T x).1.1 (quickHF T x).1.2 (-((quickHF T x).2.1 * (quickHF T x).2.2))

/-- `l` for `cosh`: `S + l ≈ cosh x`. -/
def quickCl (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (quickHF T x).1.1 (quickHF T x).1.2 ((quickHF T x).2.1 * (quickHF T x).2.2)

/-- `sinh`'s first stage. -/
def quickSinhF (T : List (BitVec 64)) (x z : Binary64) : Binary64 :=
  quickHEndF (quickHS T x) (quickSh T x) (quickSl T x) z

/-- `cosh`'s first stage. -/
def quickCoshF (T : List (BitVec 64)) (x z : Binary64) : Binary64 :=
  quickHEndF (quickHS T x) (quickHS T x) (quickCl T x) z

/-! ## The programs -/

/-- What the kernel leaves in scope: `[l, h, S, …, x]`. -/
abbrev QuickHCtx : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64,
  .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64]

/-- The kernel of `sinh` or `cosh` on `x`, then `k`, which finds `l`, `h` and `S` in the variables 0,
1 and 2 and `x` in the variable 19. -/
def quickHKerIR (sinh : Bool) (T : List (BitVec 64)) {τ : Ty} (k : Exp QuickHCtx τ) : Exp [.f64] τ :=
  -- s: [s, x]
  .note (.rem "First stage: e^x/2 and e^-x/2 from one reduction x = k log2/512 + r.") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wQInv) (.f64 wQSHb))
  -- k: [k, s, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wQSHb))
  -- r: [r, k, s, x]
  (.let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 wQL2L) (.fma64 (.neg64 (v# 0)) (.f64 wQL2H) (v# 2)))
  -- v: [v, r, k, s, x]
  (.note (.rem "v ends in n - 512, u = -1024 - v in -n - 512: tp, tm = 2^(+-n/512)/2") <|
  .let_ "v" (.bits64 (v# 2))
    (quickTabIR T
    -- u: [u, lp, tp, i, v, r, k, s, x]
    (.let_ "u" (.isub (.word 0xfffffffffffffc00#64) (v# 3))
      (quickTabIR T
      -- r2: [r2, lm, tm, i', u, lp, tp, i, v, r, k, s, x]
      (.note (.rem "e^(+-r) - 1 = r^2 (e +- o) +- r: even part e, odd part o") <|
      .let_ "r2" (.mul64 (v# 8) (v# 8))
      -- e: [e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, x]
      (.let_ "e" (.fma64 (v# 0) (.f64 wQC4) (.f64 wQC2))
      -- o: [o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, x]
      (.let_ "o" (.mul64 (.f64 wQC3) (v# 10))
      -- qp: [qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, x]
      (.let_ "qp" (.fma64 (v# 2) (.add64 (v# 1) (v# 0)) (.add64 (v# 11) (.fma64 (v# 7) (v# 11) (v# 7))))
      -- qm: [qm, qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, x]
      (.let_ "qm" (.fma64 (v# 3) (.sub64 (v# 2) (v# 1))
          (.sub64 (.fma64 (.neg64 (v# 4)) (v# 12) (v# 4)) (v# 12)))
      -- S: [S, qm, qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, x]
      (.note (.rem "h + l: (tp + tp qp) - (tm + tm qm) for sinh, the sum of the two for cosh") <|
      .let_ "S" (.add64 (v# 10) (v# 6))
      -- h: [h, S, qm, qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, x]
      (.let_ "h" (if sinh then .sub64 (v# 11) (v# 7) else (v# 0))
      -- l: [l, h, S, qm, qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, x]
      (.let_ "l" (.fma64 (v# 12) (v# 3)
          (if sinh then .neg64 (.mul64 (v# 8) (v# 2)) else .mul64 (v# 8) (v# 2)))
        k))))))))))))))

/-- The first stage of `sinh` or `cosh` on `x`, then `slow`. -/
def quickHypIR (sinh : Bool) (T : List (BitVec 64)) (slow : Fn1D) (slowName : String) :
    Exp [.f64] .f64 :=
  quickHKerIR sinh T
    -- g: [g, l, h, S, …, x]
    (.note (.rem "rounding test, half width g = S 0x1.64p-61; else the slow path") <|
    .let_ "g" (.mul64 (v# 2) (.f64 wQuickG))
      (.ite (.eq (.bits64 (.add64 (v# 2) (.sub64 (v# 1) (v# 0))))
          (.bits64 (.add64 (v# 2) (.add64 (v# 1) (v# 0)))))
        (.add64 (v# 2) (v# 1))
        (slow.cold slowName (v# 20))))

/-- `sinh`. -/
def quickSinhFn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoS wQuickHiH (quickHypIR true T slow slowName) (slow.cold slowName (v# 0))⟩

/-- `cosh`. -/
def quickCoshFn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoC wQuickHiH (quickHypIR false T slow slowName) (slow.cold slowName (v# 0))⟩

theorem quickSinhFn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (quickSinhFn T slow slowName name).run x =
      quickShellF wQuickLoS wQuickHiH (fun x => quickSinhF T x (slow.run x)) slow.run x := by
  unfold quickSinhFn quickHypIR quickHKerIR quickShellIR quickTabIR quickShellF Fn1D.cold Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, ite_true]
  rfl

theorem quickCoshFn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (quickCoshFn T slow slowName name).run x =
      quickShellF wQuickLoC wQuickHiH (fun x => quickCoshF T x (slow.run x)) slow.run x := by
  unfold quickCoshFn quickHypIR quickHKerIR quickShellIR quickTabIR quickShellF Fn1D.cold Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, Bool.false_eq_true,
    ite_false]
  rfl

end Mathri.Sinh
