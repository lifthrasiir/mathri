/-
The program of the correctly rounded binary64 `tgamma` (`tgCrProg nf`, without FMA when `nf`):

* NaN, `±∞`, `±0` and `x ≥ tgammaTop` (overflow);
* integers: `NaN` below `0`, the table `tgInt` of the cells of `(n - 1)!` above;
* `|x| < 2^-106`: the cell of `|Γ(x)|` from the quotient (`tgTinyIR`), rounded;
* `x ≤ -184`: `Γ(x)` rounds to the signed zero;
* else the fast path with Ziv's test (`tgCrIR`), around the accurate path
  (`tgamma_cell`, cold; `_cr` rounds its cell to nearest, `tgCrAcc`).

No `fail` node. Its correctness is `Mathri.Tgamma.F64.CR.Spec`.
-/
module

public import Mathri.Tgamma.F64.CR.AccIR
public import Mathri.Pow.F64.Fn

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow Mathri.IR Mathri.Lgamma FloatLib.Floats

set_option maxRecDepth 20000

/-- `tgRnW s n`: the word of the rounding of the cell `n` with the sign word `s`. -/
def tgRnIR {Γ : List Ty} (s : Exp (.u64 :: Γ) .u64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  .note (.rem "Round the cell to nearest (ties to even) and add the sign word s.") <|
  .let_ "n" n (.iadd (.shr (.iadd (v# 0) (.and (v# 0) (.word 1#64))) 1) s)

theorem tgRnIR_eval {Γ : List Ty} (s : Exp (.u64 :: Γ) .u64) (n : Exp Γ .u64)
    (pool : Nat → Binary32) (ρ : Env Γ) {v : BitVec 64}
    (hs : s.evalP pool (.cons (n.evalP pool ρ) ρ) = v) :
    (tgRnIR s n).evalP pool ρ = tgRnW v (n.evalP pool ρ) := by
  unfold tgRnIR tgRnW
  rw [ev_note, ev_let, ev_iadd, ev_shr, ev_iadd, ev_and, ev_var, get0, ev_word, hs]

/-- The end of the accurate path of `_cr` in `[s, n, …]`, with the underflow flag of a result below
the least normal. -/
def tgCrFin {Γ : List Ty} : Exp (.u64 :: .u64 :: Γ) .f64 :=
  .note (.rem "Round the cell to nearest even, add the sign; flag underflow below 2^-1022.") <|
  .let_ "w" (.iadd (.shr (.iadd (v# 1) (.and (v# 1) (.word 1#64))) 1) (v# 0)) <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x0010000000000000#64))
    (.flag .underflow (.f64 1) (.ofBits64 (v# 0))) (.ofBits64 (v# 0))

/-- `r`, `_cr`'s result below `|x| = 2^-106`, with the overflow flag up to `|x| = 2^-1024`, where
it is `±∞`; `a` is the word of `|x|`, on top of the context below `r`'s. -/
def tgTinyFlagIR {Γ : List Ty} (r : Exp (.u64 :: Γ) .f64) : Exp (.u64 :: Γ) .f64 :=
  .note (.rem "Overflow flag: for |x| <= 2^-1024 the result is +-inf.") <|
  .let_ "y" r <|
  .ite (.ult (v# 1) (.word 0x0004000000000001#64))
    (.flag .overflow (.f64 0x7fe0000000000000) (v# 0)) (v# 0)

theorem tgTinyFlagIR_eval {Γ : List Ty} (r : Exp (.u64 :: Γ) .f64) (pool : Nat → Binary32)
    (ρ : Env (.u64 :: Γ)) : (tgTinyFlagIR r).evalP pool ρ = r.evalP pool ρ := by
  simp only [tgTinyFlagIR, Exp.evalP]
  exact ite_self _

/-- `_cr`'s accurate path: the cell of `tgamma_cell`, rounded. -/
def tgCrAcc : Exp [.f64] .f64 :=
  -- [n, s, x]; [s, n, s, x]
  .unpack (names := ["s", "n"]) (tgCellCall (v# 0)) (.let_ "" (v# 1) tgCrFin)

/-- The quiet NaN with the invalid flag. -/
def tgBadIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .flag .invalid x (.ofBits64 (.word 0x7ff8000000000000#64))

/-- The program, context `[x]`. -/
def tgCrProg (nf : Bool) : Exp [.f64] .f64 :=
  -- [b, x]; [a, b, x]
  .note (.rem "b = bits of x, a = bits of |x|. Zero, overflow (x above about 171.62) and") <|
  .note (.rem "negative") <|
  .note (.rem "integers are special; positive integers come from a table, (n - 1)!.") <|
  .let_ "b" (.bits64 (v# 0)) <|
  .let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.eq (v# 0) (.word 0#64))
      (.flag .divByZero (.f64 0)
        (.ofBits64 (.or (.word 0x7ff0000000000000#64)
          (.and (v# 1) (.word 0x8000000000000000#64)))))
      (.ite (.lt64 (v# 2) (.f64 0x406573fae561f648))
        (.ite (yNotIntDIR (v# 0))
          (.note (.rem "|x| < 2^-106: Gamma(x) ~ 1/x, rounded from the quotient. x <= -184:") <|
           .note (.rem "Gamma(x)") <|
           .note (.rem "underflows to a signed zero. Else the fast path with its test.") <|
           .ite (.ult (v# 0) (.word 0x3950000000000000#64))
            (tgTinyFlagIR (.ofBits64 (tgRnIR (.and (v# 2) (.word 0x8000000000000000#64))
              (tgTinyIR (v# 2)))))
            (.ite (.lt64 (.f64 0xc067000000000000) (v# 2))
              (.call (ps := [.f64]) (params := ["x"]) (nm nf "gam64_tgcr_main") .dontCare
                (tgCrIR nf "gam64_tgcr_acc" tgCrAcc) (.tcons (v# 2) .tnil))
              (.flag .underflow (.f64 1) (.ofBits64 (tgUnderIR (v# 0))))))
          (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
            (.ofBits64 (tgRnIR (.word 0#64) (tgTableIR (v# 2))))
            (tgBadIR (v# 2))))
        (.flag .overflow (.f64 0x7fe0000000000000)
          (.ofBits64 (.word 0x7ff0000000000000#64)))))
    (.note (.rem "-inf gives NaN (invalid); +inf and NaN give x + x.") <|
     .ite (.eq (v# 1) (.word 0xfff0000000000000#64)) (tgBadIR (v# 2)) (.add64 (v# 2) (v# 2)))

/-- The C function. -/
def tgCrFn (nf : Bool) : Fn1D := ⟨"mathri_tgamma_cr", tgCrProg nf⟩

/-! ## No `fail` -/

theorem tgCellBody_nofail : tgCellBody.hasFail = false := by
  have h : ∀ Γ : List Ty, (tgAccIR Mathri.Pow.F64.CR.AccData.D Γ).hasFail = false := fun Γ =>
    lgEngineIR_hasFail _ _ fun _ => Lin.compile_nf _ (fun _ _ h => h) _ _ _
  simp only [tgCellBody, tgL64IR, tgL64B, tgSignIRB, absD, Exp.hasFail, h, Bool.or_false]

theorem tgCellCall_nofail {Γ : List Ty} (x : Exp Γ .f64) (h : x.hasFail = false) :
    (tgCellCall x).hasFail = false := by
  change (tgCellBody.hasFail || (x.hasFail || false)) = false
  rw [tgCellBody_nofail, h]
  rfl

theorem tgCrProg_nofail (nf : Bool) : (tgCrProg nf).hasFail = false := by
  have c : ∀ (name : String) (acc : Exp [.f64] .f64), acc.hasFail = false →
      (tgCrIR nf name acc).hasFail = false := fun name acc h => by
    have p : (crPB nf).hasFail = false := crPB_nofail nf
    simp [tgCrIR, tgCrBody, tgAccCall, crPIR, tgZivIR, tgRangeIR, tgScaleIR, absD,
      Exp.hasFail, h, p]
  have a : tgCrAcc.hasFail = false := by
    have h := tgCellCall_nofail (Γ := [.f64]) (v# 0) rfl
    simp only [tgCrAcc, tgCrFin, Exp.hasFail, h, Bool.or_false]
  have m := c "gam64_tgcr_acc" _ a
  simp [tgCrProg, tgTinyFlagIR, tgRnIR, tgBadIR, tgTinyIR, tgTinyB, tgTableIR, tgUnderIR,
    yNotIntDIR, absD, Exp.hasFail, m]

theorem tgCr_noFail (nf : Bool) (x : Binary64) : (tgCrFn nf).fails x = false :=
  Exp.failsP_of_hasFail _ _ (tgCrProg_nofail nf) _

end Mathri.Tgamma
