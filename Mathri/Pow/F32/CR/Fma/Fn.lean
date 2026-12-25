/-
The core of the correctly rounded binary32 powers with FMA (`mathri_powf_cr`, `mathri_pownf_cr`,
`mathri_powrf_cr` on targets with hardware FMA): the core of `Mathri.Pow.pwMag` with the same
tables and coefficients, and one FMA per step of each polynomial instead of a product and a sum.

    L = log2|x|    the tables of `log2f`, then
                   w·(C1 + w·((C2 + w·C3) + w²·((C4 + w·C5) + w²·(C6 + w·C7))))
                   with `fma(w, a1, Ll)` for the last product and the sum with `Ll` (`pgLog`)
    t = RN(yd·L)
    E ≈ 2^t        the core of `exp2f` with FMA (`Mathri.Exp2.e2CoreCPFmaM`): `te·r`, Horner's
                   scheme one FMA per step, `fma(te·r, h, te)` (`pgE`)

The thresholds, the Ziv test and the accurate path are those of `Mathri.Pow.pwMag`. The error
bounds are those of the FMA-free core (`Mathri.Pow.PwLogSpec` for `L`, `|E - 2^t| ≤ 2^-50·2^t`).
-/
module

public import Mathri.Pow.F32.Fn
public import Mathri.Exp2.F32.CR.CoreFma

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L2Words L2Ctx l2KerG l2KerIRG)
open Mathri.Exp2 (E2Words e2CoreCPFmaM e2CoreCPFmaIR wSH wBias)

/-! ## The logarithm -/

/-- Estrin's scheme with FMA: `p23 = C2 + w·C3`, `p45 = C4 + w·C5`, `p67 = C6 + w·C7`, each
one FMA. -/
def pgP23 (W : L2Words) (w : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w (f64w W.wC3) (f64w W.wC2)
def pgP45 (W : L2Words) (w : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w (f64w W.wC5) (f64w W.wC4)
def pgP67 (W : L2Words) (w : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w (f64w W.wC7) (f64w W.wC6)
/-- `q47 = p45 + w²·p67`, `q27 = p23 + w²·q47`, `a1 = C1 + w·q27`. -/
def pgQ47 (W : L2Words) (w : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (w * w) (pgP67 W w) (pgP45 W w)
def pgQ27 (W : L2Words) (w : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (w * w) (pgQ47 W w) (pgP23 W w)
def pgA1 (W : L2Words) (w : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w (pgQ27 W w) (f64w W.wC1)

/-- The FMA tail of the logarithm: `fma(w, a1, ll)`. -/
def pgLogTail (W : L2Words) (w ll : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w (pgA1 W w) ll

/-- The logarithm kernel with FMA on `L2Words`. -/
abbrev pgLog (W : L2Words) : Binary32 → Binary64 := l2KerG W (pgLogTail W)

/-- The FMA tail as a program with `w` on top of `L2Ctx`. -/
def pgLogTailIR (W : L2Words) (ll : Exp L2Ctx .f64) : Exp L2Ctx .f64 :=
  -- ll: [ll, w, …]
  .note (.rem "log2 of |x| is ll + w*a1(w): ll from the table and") <|
  .note (.rem "a1 = C1 + w*C2 + ... + w^6*C7 by Estrin's scheme with FMA.") <|
  .let_ "ll" ll
  -- w2: [w2, ll, w, …]
  (.let_ "w2" (.mul64 (v# 1) (v# 1))
    (.fma64 (v# 2)
      (.fma64 (v# 2)
        (.fma64 (v# 0)
          (.fma64 (v# 0) (.fma64 (v# 2) (.f64 W.wC7) (.f64 W.wC6))
            (.fma64 (v# 2) (.f64 W.wC5) (.f64 W.wC4)))
          (.fma64 (v# 2) (.f64 W.wC3) (.f64 W.wC2)))
        (.f64 W.wC1))
      (v# 1)))

/-- The FMA logarithm program on `[ux, x]`. -/
abbrev pgLogIR (W : L2Words) : Exp [.u32, .f32] .f64 := l2KerIRG W (pgLogTailIR W)

theorem pgLogIR_ok (W : L2Words) : PwLogOK (pgLogIR W) (pgLog W) := fun ux x =>
  Mathri.Log2.l2KerIRG_eval W (tlF := pgLogTail W) (fun e ρ => by
    cases ρ
    simp only [pgLogTailIR, Exp.evalP, Env.get, pgLogTail, pgA1, pgQ27, pgQ47, pgP23, pgP45,
      pgP67]) ux x

/-! ## The exponential -/

/-- `E ≈ 2^t`, by the core of `exp2f` with FMA. -/
def pgE (E : E2Words) (t : Binary64) : Binary64 :=
  let s := t + f64w wSH
  e2CoreCPFmaM .nearest E (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) (t - (s - f64w wSH))

theorem e2CoreCPFmaIR_evalP (W : E2Words) (pool : Nat → Binary32) {Γ : List Ty} (sb : BitVec 64)
    (r : Binary64) (ρ : Env Γ) :
    (e2CoreCPFmaIR W (Γ := Γ)).evalP pool (.cons sb (.cons r ρ)) =
      e2CoreCPFmaM .nearest W sb r := by
  simp only [e2CoreCPFmaIR, Exp.evalP, Env.get]
  rfl

/-! ## The core -/

/-- The magnitude word of `|x|^y`, with the tail `tl E yd ax` and the exponential `ef`. -/
def pgMag (lg : Binary32 → Binary64) (ef : Binary64 → Binary64)
    (tl : Binary64 → Binary64 → BitVec 32 → BitVec 32) (ax : BitVec 32) (yd : Binary64) :
    BitVec 32 :=
  let t := pwT lg ax yd
  if decide (t < f64w wM151) then 0#32
  else if decide (t < f64w w128) then tl (ef t) yd ax
  else 0x7f800000#32

/-- The core is `pwMag` with a tail that recomputes `E` (for the cases that never reach it). -/
theorem pgMag_eq_pwMag (lg : Binary32 → Binary64) (ef : Binary64 → Binary64)
    (tl : Binary64 → Binary64 → BitVec 32 → BitVec 32) (E : E2Words) :
    pgMag lg ef tl = pwMag lg E (fun _ yd ax => tl (ef (pwT lg ax yd)) yd ax) := rfl

/-- The core, as the body of a function of `(ax, yd)` (context `[yd, ax]`), with the tail `tl`. -/
def pgMagIR (lg : Exp [.u32, .f32] .f64) (E : E2Words)
    (tl : ∀ {Γ' : List Ty}, Exp (PwTailCtx Γ') .u32) : Exp [.f64, .u32] .u32 :=
  -- L: [yd, ax]
  .note (.rem "The magnitude of |x|^y, as binary32 bits: 2^(yd*log2|x|).") <|
  .let_ "L" (.call (ps := [.f32, .u32]) (params := ["x", "ux"]) "powf_log2_fma" .hot lg
    (.tcons (.ofBits (v# 1)) (.tcons (v# 1) .tnil)))
  -- t: [L, yd, ax]
  (.note (.rem "t = yd*log2|x|, the binary exponent of the result.") <|
  .let_ "t" (.mul64 (v# 1) (v# 0))
  -- [t, L, yd, ax]
  (.note (.rem "t < -151: the result underflows to zero.") <|
  .ite (.lt64 (v# 0) (.f64 wM151)) (.flag .underflow (.f32 1) (.word 0#32))
    (.ite (.lt64 (v# 0) (.f64 w128))
      -- s: [t, L, yd, ax]; r: [s, t, …]; sb: [r, s, t, …]
      (.note (.rem "s = t + shift rounds t for the exp2 core; r = t - (s - shift) remains.") <|
      .let_ "s" (.add64 (v# 0) (.f64 wSH))
      (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
      (.let_ "sb" (.bits64 (v# 1))
      -- E: [sb, r, s, t, L, yd, ax]
      (.note (.rem "E = 2^t as in exp2f; the tail rounds it to binary32.") <|
      .let_ "E" (e2CoreCPFmaIR E)
      -- [E, sb, r, s, t, L, yd, ax] → [ax, …] → [yd, ax, …] → [E, yd, ax, …]
      (.let_ "" (v# 7) (.let_ "" (v# 7) (.let_ "" (v# 2) tl)))))))
      (.note (.rem "t >= 128: overflow to infinity.") <|
      .flag .overflow (.f32 0x7f000000) (.word 0x7f800000#32)))))

/-- The call of the core on `(ax, yd)`, as the C function `name` (one per tail). -/
def pgCallIR (name : String) (lg : Exp [.u32, .f32] .f64) (E : E2Words)
    (tl : ∀ {Γ' : List Ty}, Exp (PwTailCtx Γ') .u32) {Γ : List Ty} (ax : Exp Γ .u32)
    (yd : Exp Γ .f64) : Exp Γ .u32 :=
  .call (ps := [.u32, .f64]) (params := ["ax", "yd"]) name .hot (pgMagIR lg E tl)
    (.tcons ax (.tcons yd .tnil))

private theorem pgMagIR_eval {lg : Exp [.u32, .f32] .f64} {lgF : Binary32 → Binary64}
    (hlg : PwLogOK lg lgF) (E : E2Words) {tl : ∀ {Γ' : List Ty}, Exp (PwTailCtx Γ') .u32}
    {tF : Binary64 → Binary64 → BitVec 32 → BitVec 32}
    (htl : PwTailOK (fun w => ExecFloat.Binary.ofNatBits w) tl tF) (yd : Binary64)
    (ax : BitVec 32) :
    (pgMagIR lg E tl).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons yd (.cons ax .nil)) =
      pgMag lgF (pgE E) tF ax yd := by
  unfold PwTailOK at htl
  unfold PwLogOK at hlg
  simp only [pgMagIR, Exp.evalP, Env.get, Env.pushT, htl, e2CoreCPFmaIR_evalP]
  erw [hlg]
  rfl

theorem pgCallIR_ok (name : String) {lg : Exp [.u32, .f32] .f64} {lgF : Binary32 → Binary64}
    (hlg : PwLogOK lg lgF) (E : E2Words) {tl : ∀ {Γ' : List Ty}, Exp (PwTailCtx Γ') .u32}
    {tF : Binary64 → Binary64 → BitVec 32 → BitVec 32}
    (htl : PwTailOK (fun w => ExecFloat.Binary.ofNatBits w) tl tF) :
    PwMagOK (fun ax yd => pgCallIR name lg E tl ax yd) (pgMag lgF (pgE E) tF) := by
  intro Γ' ax yd ρ
  unfold pgCallIR
  have : (Exp.call (ps := [.u32, .f64]) (params := ["ax", "yd"]) name .hot (pgMagIR lg E tl)
      (.tcons ax (.tcons yd .tnil))).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (pgMagIR lg E tl).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (yd.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (.cons (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil)) := rfl
  rw [this, pgMagIR_eval hlg E htl]

end Mathri.Pow
