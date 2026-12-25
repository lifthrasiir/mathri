/-
The program of the interval version of the binary64 `tgamma` (`tgInProg nf`, without FMA when
`nf`), by the cases of `Mathri.Tgamma.tgCrProg`:

* NaN, `±∞`, `±0`, and `x ≥ tgammaTop`: `[M, +∞]`;
* integers: `NaN` below `0`; above, the table's cell, exact up to `23`;
* `|x| < 2^-106` and `x ≤ -184`: the ends of the cell of `|Γ(x)|`;
* else the fast path with its nearness test (`tg64InIR`), around the accurate path
  (`tgamma_cell`, cold; `_in` takes the ends of its cell, `tgInAcc`).

No `fail` node. Its correctness is `Mathri.Tgamma.F64.IN.Spec`.
-/
module

public import Mathri.Tgamma.F64.CR.Fn
public import Mathri.F64.CellIn

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow Mathri.IR Mathri.Lgamma FloatLib.Floats

set_option maxRecDepth 20000

/-- The ends of the cell `n` with the sign word `s`, context `[s, n, …]` (`tgInW`). -/
def tgInCellIR {Γ : List Ty} : Exp (.u64 :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  -- [n', s, n]; [s, n', s, n]
  .note (.rem "The ends of the cell n with sign s; the overflowing cell is replaced by the") <|
  .note (.rem "largest.") <|
  .let_ "np" (.ite (.eq (v# 1) (.word 0xffe0000000000000#64)) (.word 0xffdfffffffffffff#64)
    (v# 1)) <|
  .let_ "s" (v# 1) cellInIR

theorem tgInCellIR_eval {Γ : List Ty} (s n : BitVec 64) (ρ : Env Γ) :
    tgInCellIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons s (.cons n ρ)) =
      (ExecFloat.Binary.ofNatBits (tgInW s n).1.toNat,
        ExecFloat.Binary.ofNatBits (tgInW s n).2.toNat, ()) := by
  unfold tgInCellIR tgInW
  rw [ev_note, ev_note, ev_let, ev_let, ev_var, getS, get0, ev_ite, ev_eq, ev_var, getS, get0, ev_word, ev_word,
    cellInIR_eval]
  simp only [decide_eq_true_eq]

/-- `_in`'s accurate path: the ends of the cell of `tgamma_cell`. -/
def tgInAcc : Exp [.f64] (.tup [.f64, .f64]) :=
  -- [n, s, x]; [s, n, s, x]
  .unpack (names := ["s", "n"]) (tgCellCall (v# 0)) (.let_ "s" (v# 1) tgInCellIR)

/-- The quiet NaNs with the invalid flag. -/
def tgBadInIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .flag .invalid x (.tcons (.ofBits64 (.word 0x7ff8000000000000#64))
    (.tcons (.ofBits64 (.word 0x7ff8000000000000#64)) .tnil))

/-- Both ends the word `w`. -/
def tgPointIR {Γ : List Ty} (w : Exp Γ .u64) : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.ofBits64 w) (.tcons (.ofBits64 w) .tnil)

/-- The program, context `[x]`. -/
def tgInProg (nf : Bool) : Exp [.f64] (.tup [.f64, .f64]) :=
  -- [b, x]; [a, b, x]
  .note (.rem "Enclosure of Gamma(x): b = bits of x, a = bits of |x|. Zero, overflow and") <|
  .note (.rem "integers") <|
  .note (.rem "are special; (n - 1)! is exact for n <= 23 (table).") <|
  .let_ "b" (.bits64 (v# 0)) <|
  .let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.eq (v# 0) (.word 0#64))
      (.flag .divByZero (.f64 0)
        (tgPointIR (.or (.word 0x7ff0000000000000#64)
          (.and (v# 1) (.word 0x8000000000000000#64)))))
      (.ite (.lt64 (v# 2) (.f64 0x406573fae561f648))
        (.ite (yNotIntDIR (v# 0))
          (.ite (.ult (v# 0) (.word 0x3950000000000000#64))
            (.note (.rem "|x| < 2^-106: the cell of 1/|x|. x <= -184: Gamma(x) underflows.") <|
             .let_ "n" (tgTinyIR (v# 2)) <|
              .let_ "s" (.and (v# 2) (.word 0x8000000000000000#64)) tgInCellIR)
            (.ite (.lt64 (.f64 0xc067000000000000) (v# 2))
              (.call (ps := [.f64]) (params := ["x"]) (nm nf "gam64_tgin_main") .dontCare
                (tg64InIR nf "gam64_tgin_acc" tgInAcc) (.tcons (v# 2) .tnil))
              (.flag .underflow (.f64 1)
                (.let_ "n" (.word 0#64) <| .let_ "s" (tgUnderIR (v# 1)) tgInCellIR))))
          (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
            (.ite (.lt64 (v# 2) (.f64 0x4038000000000000))
              (.let_ "n" (tgTableIR (v# 2)) <| .let_ "s" (.word 0#64) cellExIR)
              (.let_ "n" (tgTableIR (v# 2)) <| .let_ "s" (.word 0#64) tgInCellIR))
            (tgBadInIR (v# 2))))
        (.flag .overflow (.f64 0x7fe0000000000000)
          (.tcons (.ofBits64 (.word 0x7fefffffffffffff#64))
            (.tcons (.ofBits64 (.word 0x7ff0000000000000#64)) .tnil)))))
    (.ite (.eq (v# 1) (.word 0xfff0000000000000#64)) (tgBadInIR (v# 2))
      (.tcons (.add64 (v# 2) (v# 2)) (.tcons (.add64 (v# 2) (v# 2)) .tnil)))

/-- The C function. -/
def tg64InFn (nf : Bool) : Fn1DI := ⟨"mathri_tgamma_in", tgInProg nf⟩

end Mathri.Tgamma
