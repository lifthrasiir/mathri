/-
The binary64 powers within `2^12` ulp: the Lean models and the programs of their cores, on the
magnitude word `ax` of `x` (finite, nonzero) and the exponent `y` (`pqMagW`) or `n` (`pqnMagW`):

    |y| ≥ 2^64                    → as p0 (`+∞`, `+0` or `1`, exactly)
    x' = a, or a·2^52 below 2^-1022
    L' = the fast path of log2_p1 (`Mathri.Log2.lq64Fast`) on x'
    L  = L', or L' - 52 below 2^-1022      ≈ log2 a, within 4u·|log2 a|
    t  = y·L
    |t| < 1012                    → the fast path of exp2_p1 (`Mathri.Exp2.p1Fast`) on t
    otherwise                     → exp2_p0 on t, cold (`+∞`, `+0`, or the scaled result)

`pown` runs the same core on `(double)n` for `|n| ≤ 2^53`, where the conversion is exact, and
p0's core (`Mathri.Pow.pnMagW`), cold, beyond. The core's word is masked with `0x7fff…` as p0's.
-/
module

public import Mathri.Pow.F64.FnN
public import Mathri.Log2.F64.P1.Fn
public import Mathri.Exp2.F64.P1.Fn

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (LQ64Words lq64Fast lq64FastIR wMinN w2p52 L64Words)
open Mathri.Exp2 (E64Words e64p1F p1Fast p1FastIR wP1 e64F e64ShellIRG wHi64 wLo64 e64MainIR)

/-- `52`. -/
def wD52 : Nat := 0x404a000000000000

/-! ## The models -/

/-- `log2 a` for the magnitude word `ax` of a finite nonzero `x`. -/
def p12Log (P : LQ64Words) (ax : BitVec 64) : Binary64 :=
  let s := decide (ax.toNat < wMinN.toNat)
  let L' := lq64Fast P (if s then ofW64 ax * d64 w2p52 else ofW64 ax)
  if s then L' - d64 wD52 else L'

/-- The core below `|y| = 2^64`: `2^(y·L)` by `exp2_p1`. -/
def pqMagS (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (ax : BitVec 64) (y : Binary64) :
    Binary64 :=
  e64p1F W T (y * p12Log P ax)

/-- **The core's word**: `|x|^y` for the magnitude word `ax` of a finite nonzero `x` and a finite
`y`, below `2^63`. -/
def pqMagW (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (ax : BitVec 64) (y : Binary64) :
    BitVec 64 :=
  if decide ((word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat) then
    word64 (pqMagS P W T ax y) &&& 0x7fffffffffffffff#64
  else if decide (ax = 0x3ff0000000000000#64) then 0x3ff0000000000000#64
  else if decide ((if decide (ax.toNat < (0x3ff0000000000000#64).toNat) then 1#64 else 0#64) =
      (if decide ((0x7fffffffffffffff#64).toNat < (word64 y).toNat) then 1#64 else 0#64)) then
    0x7ff0000000000000#64
  else 0#64

/-- `|n| ≤ 2^53`, on the word: `n + 2^53 ≤ 2^54` modulo `2^64`. -/
def pqnSmall (n : BitVec 64) : Bool :=
  decide ((n + 0x20000000000000#64).toNat < (0x40000000000001#64).toNat)

/-- **`pown`'s core's word**: `pqMagW` on `(double)n` for `|n| ≤ 2^53`, p0's core beyond. -/
def pqnMagW (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words) (E : E64Words)
    (ax n : BitVec 64) : BitVec 64 :=
  if pqnSmall n then pqMagW P W T ax (cvt64F n) else pnMagW false L E ax n

/-! ## The programs -/

/-- `2^t` by `exp2_p1`, `t` on top of the context: the fast path below `1012`, `exp2_p0` cold. -/
def pqExpIR (W : E64Words) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "2^t: the fast path of exp2 for |t| < 1012, else a cold call (overflow,") <|
  .note (.rem "underflow)") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wP1))
    (p1FastIR W T)
    (.call (ps := [.f64]) (params := ["t"]) "pow_exp2_p12" .cold (e64ShellIRG wHi64 wLo64
      (e64MainIR W) true)
      (.tcons (v# 0) .tnil))

/-- The core, context `[y, ax]`. -/
def p12MagIR (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) : Exp [.f64, .u64] .u64 :=
  .note (.rem "|x|^y as a binary64 word, ax = bits of |x| (finite, nonzero).") <|
  .note (.rem "For |y| < 2^64 it is 2^(y*L), L ~ log2|x|.") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wBig64))
    -- s: [y, ax]
    (.note (.rem "Subnormal |x| is scaled by 2^52 first, and 52 is subtracted from the log")
    (.let_ "s" (.ult (v# 1) (.word wMinN))
    -- x': [s, y, ax]
    (.let_ "xp" (.ite (v# 0) (.mul64 (.ofBits64 (v# 2)) (.f64 w2p52)) (.ofBits64 (v# 2)))
    -- L': [x', s, y, ax]
    (.let_ "Lp" (lq64FastIR P)
    -- L: [L', x', s, y, ax]
    (.let_ "L" (.ite (v# 2) (.sub64 (v# 0) (.f64 wD52)) (v# 0))
    -- t: [L, L', x', s, y, ax]
    (.note (.rem "\nt = y*L") <|
    .let_ "t" (.mul64 (v# 4) (v# 0))
    -- [t, L, L', x', s, y, ax]
    (.and (.bits64 (pqExpIR W T)) (.word 0x7fffffffffffffff#64))))))))
    (.note (.rem "\n|y| >= 2^64: 1 if |x| = 1, else +inf if (|x| < 1) equals (y < 0), else +0")
    (.ite (.eq (v# 1) (.word 0x3ff0000000000000#64)) (.word 0x3ff0000000000000#64)
    (.ite (.eq (.ite (.ult (v# 1) (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))
        (.ite (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 0))) (.word 1#64) (.word 0#64)))
      (.flag .overflow (.f64 0x7fe0000000000000) (.word 0x7ff0000000000000#64))
      (.flag .underflow (.f64 1) (.word 0#64)))))

/-- The call of the core on `(ax, y)`, as the C function `pow_core_p12`. -/
def pqCallIR (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) {Γ : List Ty} (ax : Exp Γ .u64)
    (y : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.u64, .f64]) (params := ["ax", "y"]) "pow_core_p12" .hot (p12MagIR P W T) (.tcons ax
    (.tcons y .tnil))

/-- `pown`'s core, context `[n, ax]`. -/
def pqnMagIR (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words) (E : E64Words) :
    Exp [.u64, .u64] .u64 :=
  .note (.rem "|x|^n: for |n| <= 2^53 the conversion to double is exact and the core of pow") <|
  .note (.rem "runs on it; larger n take a cold general core") <|
  .ite (.ult (.iadd (v# 0) (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
    (pqCallIR P W T (v# 1) (.cvt64 (v# 0)))
    (.call (ps := [.u64, .u64]) (params := ["ax", "n"]) "pown_core_p12_big" .cold
      (pnMagWIR false L E)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- The call of `pown`'s core on `(ax, n)`, as the C function `pown_core_p12`. -/
def pqnCallIR (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words) (E : E64Words)
    {Γ : List Ty} (ax : Exp Γ .u64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64]) (params := ["ax", "n"]) "pown_core_p12" .hot (pqnMagIR P W T L E)
    (.tcons ax (.tcons n .tnil))

/-! ## The programs compute the models -/

set_option maxRecDepth 100000 in
theorem pqExpIR_eval (W : E64Words) (T : List (BitVec 64)) {Γ : List Ty} (t : Binary64)
    (ρ : Env Γ) :
    (pqExpIR W T).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t ρ) = e64p1F W T t := by
  have h0 := Mathri.Exp2.e64Fn_run W "" t
  unfold Mathri.Exp2.e64Fn Fn1D.run Exp.eval at h0
  unfold pqExpIR e64p1F p1FastIR
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, h0]
  rfl

set_option maxRecDepth 100000 in
theorem lq64FastIR_eval' (P : LQ64Words) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (lq64FastIR P).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = lq64Fast P x := by
  simp only [lq64FastIR, Mathri.Log2.l64TabIR, Exp.evalP, Env.get]
  rfl

set_option maxRecDepth 100000 in
private theorem p12MagIR_eval (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (ax : BitVec 64)
    (y : Binary64) :
    (p12MagIR P W T).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons ax .nil)) =
      pqMagW P W T ax y := by
  simp only [p12MagIR, Exp.evalP, Env.get, lq64FastIR_eval', pqExpIR_eval]
  unfold pqMagW pqMagS p12Log
  by_cases hs : ax.toNat < wMinN.toNat <;> simp [hs, word64, ofW64]

theorem pqCallIR_ok (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) :
    PdMagOK (fun ax y => pqCallIR P W T ax y) (pqMagW P W T) := by
  intro Γ' ax y ρ
  unfold pqCallIR
  rw [pdCall_eval, p12MagIR_eval]

set_option maxRecDepth 100000 in
private theorem pqnMagIR_eval (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words)
    (E : E64Words) (ax n : BitVec 64) :
    (pqnMagIR P W T L E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ax .nil)) =
      pqnMagW P W T L E ax n := by
  have hc := pqCallIR_ok P W T (Γ' := [.u64, .u64]) (v# 1) (.cvt64 (v# 0)) (.cons n (.cons ax .nil))
  have hb : (Exp.call (ps := [.u64, .u64]) (params := ["ax", "n"]) "pown_core_p12_big" .cold
      (pnMagWIR false L E)
      (.tcons (v# 1) (.tcons (v# 0) .tnil))).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons ax .nil)) = pnMagW false L E ax n :=
    pnCallIR_ok (nf := false) "pown_core_p12_big" L E (Γ' := [.u64, .u64]) (v# 1) (v# 0)
      (.cons n (.cons ax .nil))
  unfold pqnMagIR
  beta_reduce at hc
  generalize pqCallIR P W T (v# 1) (.cvt64 (v# 0)) = C at hc ⊢
  generalize (Exp.call (ps := [.u64, .u64]) (params := ["ax", "n"]) "pown_core_p12_big" .cold
      (pnMagWIR false L E)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)) : Exp [.u64, .u64] .u64) = D at hb ⊢
  simp only [Exp.evalP, Env.get] at hc ⊢
  rw [hc, hb]
  rfl

theorem pqnCallIR_ok (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words)
    (E : E64Words) : PnMagOK (fun ax n => pqnCallIR P W T L E ax n) (pqnMagW P W T L E) := by
  intro Γ' ax n ρ
  unfold pqnCallIR
  rw [show ∀ (B : Exp [.u64, .u64] .u64),
      (Exp.call (ps := [.u64, .u64]) (params := ["ax", "n"]) "pown_core_p12" .hot B (.tcons ax
        (.tcons n .tnil))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      B.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (.cons (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil)) from fun _ => rfl,
    pqnMagIR_eval]

end Mathri.Pow
