/-
The two-stage correctly rounded binary64 `atanpi` with FMA, as a Lean model and as a MathriIR
program, and the proof that the program computes the model (`atanpi64ZIR_run`): `atan`'s first stage
(`Mathri.Atan.a64KZ`) with `1/π` folded into its table and coefficients
(`Mathri.Atanpi.F64.CR.ZData`). With `t`, `j`, `n`, `dh`, `dl`, `zh`, `S`, `res` as there, `P` on the
coefficients over `π` and `K + Kl ≈ 1/π`:

    ph = zh·K,  pl = fma(zh, K, -ph),  (s, e) = Fast2Sum(Th[j], ph)
    low = fma(zh, Kl, Tl[j]) + pl
    L = fma(zh·S, P, fma((1/dh)·K, res, low)) + e

and for `2^-27 ≤ a < 2^-8·(1 + 2^-7)`, `S = a·a`: `s = a·K`,
`L = fma(a·S, P, fma(a, Kl, fma(a, K, -s)))`. The test, the accurate path and the program outside
`2^-27 ≤ |x| < 255` are used as in `atan`.
-/
module

public import Mathri.Atan.F64.CR.ZFn
public import Mathri.Atanpi.F64.Fn
public import Mathri.Atanpi.F64.CR.ZData
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-! ## The model -/

/-- The polynomial of the first stage, on `S`. -/
def ap64ZP (S : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (S * S)
    (ExecFloat.Binary.fma S (d64 F64.CR.ZData.wC9) (d64 F64.CR.ZData.wC7))
    (ExecFloat.Binary.fma S (d64 F64.CR.ZData.wC5) (d64 F64.CR.ZData.wC3))

/-- The first stage on `a`, `2^-8·(1 + 2^-7) ≤ a < 255`: `s` and `L`. -/
def ap64KZ (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 × Binary64 :=
  let tw := a64TW a
  let t := d64 tw.toNat
  let j := (tw - BitVec.ofNat 64 wT02) >>> 46
  let n := a - t
  let dh := ExecFloat.Binary.fma a t (d64 wOne64)
  let dl := ExecFloat.Binary.fma a t (d64 wOne64 - dh)
  let zh := n / dh
  let S := zh * zh
  let P := ap64ZP S
  let res := ExecFloat.Binary.fma (-zh) dl (ExecFloat.Binary.fma (-zh) dh n)
  let ph := zh * d64 wIPh
  let pl := ExecFloat.Binary.fma zh (d64 wIPh) (-ph)
  let s := a64F2S (a64Tab Th j) ph
  let low := ExecFloat.Binary.fma zh (d64 wIPl) (a64Tab Tl j) + pl
  (s.1, ExecFloat.Binary.fma (zh * S) P
    (ExecFloat.Binary.fma (d64 wOne64 / dh * d64 wIPh) res low) + s.2)

/-- The first stage on `a`, `2^-27 ≤ a < 2^-8·(1 + 2^-7)`: `s` and `L`. -/
def ap64KZ0 (a : Binary64) : Binary64 × Binary64 :=
  let S := a * a
  let s := a * d64 wIPh
  (s, ExecFloat.Binary.fma (a * S) (ap64ZP S)
    (ExecFloat.Binary.fma a (d64 wIPl) (ExecFloat.Binary.fma a (d64 wIPh) (-s))))

/-- The two-stage `atanpi` `cr` around the accurate path `acc` and the program `rest`. -/
def atanpi64ZF (acc : BitVec 64 → Binary64) (rest : Binary64 → Binary64) (x : Binary64) :
    Binary64 :=
  if (absW x - 0x3e40000000000000#64).toNat < 0x022fe00000000000 then
    if (absW x).toNat < 0x3f70200000000000 then a64ZSel wCy (ap64KZ0 (d64 (absW x).toNat)) acc x
    else a64ZSel wCz (ap64KZ F64.CR.ZData.Th F64.CR.ZData.Tl (d64 (absW x).toNat)) acc x
  else rest x

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The polynomial, on `[S, …]`. -/
def ap64ZPIR : Exp (.f64 :: Γ) .f64 :=
  .fma64 (.mul64 (v# 0) (v# 0))
    (.fma64 (v# 0) (.f64 F64.CR.ZData.wC9) (.f64 F64.CR.ZData.wC7))
    (.fma64 (v# 0) (.f64 F64.CR.ZData.wC5) (.f64 F64.CR.ZData.wC3))

/-- The first stage, on `[a, …]`. -/
def ap64KZIR (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [tw, a, …]
  .let_ "tw"
      (.note (.rem "First stage with table: t = a rounded to 6 fraction bits, j = its index.")
        (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64)))
  -- [t, tw, a, …]
  (.let_ "t" (.ofBits64 (v# 0))
  -- [j, t, tw, a, …]
  (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
  -- [n, j, t, tw, a, …]
  (.let_ "n"
      (.note
        (.rem "atan(a) = atan(t) + atan(z), z = (a - t)/(1 + a*t): n = a - t, dh + dl = 1 + a*t.")
      (.sub64 (v# 3) (v# 1)))
  -- [dh, n, j, t, tw, a, …]
  (.let_ "dh" (.fma64 (v# 4) (v# 2) (.f64 wOne64))
  -- [dl, dh, n, j, t, tw, a, …]
  (.let_ "dl" (.fma64 (v# 5) (v# 3) (.sub64 (.f64 wOne64) (v# 0)))
  -- [zh, dl, dh, n, j, …]
  (.let_ "zh" (.note (.rem "\nzh = n/dh approximates z, S = zh^2, P = the polynomial in S.")
      (.div64 (v# 2) (v# 1)))
  -- [S, zh, dl, dh, n, j, …]
  (.let_ "S" (.mul64 (v# 0) (v# 0))
  -- [P, S, zh, dl, dh, n, j, …]
  (.let_ "P" ap64ZPIR
  -- [res, P, S, zh, dl, dh, n, j, …]
  (.let_ "res" (.note (.rem "res = the remainder n - zh*(dh + dl) of the division.")
      (.fma64 (.neg64 (v# 2)) (v# 3) (.fma64 (.neg64 (v# 2)) (v# 4) (v# 5))))
  -- [ph, res, P, S, zh, dl, dh, n, j, …]
  (.let_ "ph"
      (.note
        (.rem "\nph + pl = zh*K, K ~= 1/pi. (s, e) = Th[j] + ph exactly; the table is atan(t)/pi.")
      (.mul64 (v# 3) (.f64 wIPh)))
  -- [pl, ph, res, P, S, zh, dl, dh, n, j, …]
  (.let_ "pl" (.fma64 (v# 4) (.f64 wIPh) (.neg64 (v# 0)))
  -- [th, pl, ph, res, P, S, zh, dl, dh, n, j, …]
  (.let_ "th" (.ofBits64 (.table "" Th (v# 9)))
  -- [e, s, th, pl, ph, res, P, S, zh, dl, dh, n, j, …]
  (.unpack (names := ["s", "e"]) (a64F2SIR (v# 0) (v# 2))
  -- [low, e, s, th, pl, ph, res, P, S, zh, dl, dh, n, j, …]
  (.let_ "low"
      (.note
        (.rem "The result is s + L: L collects the polynomial, the remainder and the low parts.")
      (.add64 (.fma64 (v# 8) (.f64 wIPl) (.ofBits64 (.table "" Tl (v# 12)))) (v# 3)))
  (.tcons (v# 2) (.tcons (.add64
    (.fma64 (.mul64 (v# 9) (v# 8)) (v# 7)
      (.fma64 (.mul64 (.div64 (.f64 wOne64) (v# 11)) (.f64 wIPh)) (v# 6) (v# 0)))
    (v# 1)) .tnil))))))))))))))))

/-- The first stage below the table, on `[a, …]`. -/
def ap64KZ0IR : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [S, a, …], then [P, S, a, …], then [s, P, S, a, …]
  .let_ "S"
      (.note
        (.rem "\nBelow the table, a < 2^-8*(1 + 2^-7): s = a*K, L = polynomial and low part.")
      (.mul64 (v# 0) (v# 0)))
  (.let_ "P" ap64ZPIR
  (.let_ "s" (.mul64 (v# 2) (.f64 wIPh))
  (.tcons (v# 0) (.tcons (.fma64 (.mul64 (v# 3) (v# 2)) (v# 1)
    (.fma64 (v# 3) (.f64 wIPl) (.fma64 (v# 3) (.f64 wIPh) (.neg64 (v# 0))))) .tnil))))

end

/-- The two-stage `atanpi` `cr`: `rest` on `x` outside the first stage's range. -/
def atanpi64ZIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (rest : Exp [.f64] .f64) :
    Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "atanpi(x) with FMA: first stage for 2^-27 <= |x| < 255.")
      (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3e40000000000000#64))
      (.word 0x022fe00000000000#64)) true)
    (.ite (.expect (.ult (v# 0) (.word 0x3f70200000000000#64)) false)
      -- [ux, ax, ux, x], then [a, ux, ax, ux, x]
      (.let_ "ux" (v# 1) (a64ZSelIR wCy acc (.let_ "a" (.ofBits64 (v# 1)) ap64KZ0IR)))
      (.let_ "" (v# 1)
        (a64ZSelIR wCz acc
          (.let_ "a" (.ofBits64 (v# 1)) (ap64KZIR F64.CR.ZData.Th F64.CR.ZData.Tl)))))
    (.note (.rem "\nOther inputs: |x| < 2^-27 or |x| >= 255, infinities and NaN.")
      (.call (ps := [.f64]) (params := ["x"]) "atanpi_rest" .cold rest (.tcons (v# 2) .tnil)))))

/-! ## The program computes the model -/

/-- On tables given as variables, so that `rfl` never unfolds them. -/
private theorem ap64KZIR_eval {Γ : List Ty} (pool : Nat → Binary32) (Th Tl : List (BitVec 64))
    (a : Binary64) (ρ : Env Γ) :
    (ap64KZIR Th Tl).evalP pool (.cons a ρ) = ((ap64KZ Th Tl a).1, (ap64KZ Th Tl a).2, ()) := by
  unfold ap64KZIR ap64KZ; rfl

private theorem ap64KZ0IR_eval {Γ : List Ty} (pool : Nat → Binary32) (a : Binary64) (ρ : Env Γ) :
    ap64KZ0IR.evalP pool (.cons a ρ) = ((ap64KZ0 a).1, (ap64KZ0 a).2, ()) := by
  unfold ap64KZ0IR ap64KZ0; rfl

theorem atanpi64ZIR_run {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (rest : Exp [.f64] .f64)
    (name : String) :
    (⟨name, atanpi64ZIR acc rest⟩ : Fn1D).run =
      atanpi64ZF accF (fun x => rest.evalP a64XPool (.cons x .nil)) := by
  funext x
  show (atanpi64ZIR acc rest).evalP a64XPool (.cons x .nil) = _
  unfold atanpi64ZIR atanpi64ZF
  rw [a64let_eval, a64let_eval]
  by_cases h : (absW x - 0x3e40000000000000#64).toNat < 0x022fe00000000000
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · by_cases h2 : (absW x).toNat < 0x3f70200000000000
      · rw [ite_eq_left h2]
        refine (a64ite_T _ ?_).trans ?_
        · exact decide_eq_true h2
        · rw [a64let_eval]
          exact a64ZSelIR_eval _ hacc _ x _ ((a64let_eval _ _ _ _).trans (ap64KZ0IR_eval _ _ _))
      · rw [ite_eq_right h2]
        refine (a64ite_F _ ?_).trans ?_
        · exact decide_eq_false h2
        · rw [a64let_eval]
          exact a64ZSelIR_eval _ hacc _ x _
            ((a64let_eval _ _ _ _).trans (ap64KZIR_eval _ _ _ _ _))
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans ?_
    · exact decide_eq_false h
    · rfl

end Mathri.Atanpi
