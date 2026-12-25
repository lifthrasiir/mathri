/-
The cores of the binary64 `atanpi_p0` with FMA: the reduction of the first stage of `atanpi_cr`
(`Mathri.Atanpi.ap64KZ`) in plain binary64, on its table `Th + Tl ≈ arctan(t)/π`. With `t` the point
of the table next to `a`, `K + Kl ≈ 1/π` and the coefficients over `π`:

    z = RN(a - t)/RN(a·t + 1),  S = z·z,  Q = fma(S, fma(S, C5, C3), K)
    Th[j] + fma(z, Q, Tl[j])

`z` is at most `2^-6.9·arctan a`, so that every error but the last rounding's is small against an
ulp of the result. Below the table, `S = a·a`: `fma(a, K, fma(a·S, P(S), a·Kl))`. Beyond it, the form
of the table at `t = ∞`: `z = -1/a`, `1/2 + fma(z, Q, 0)`.

* `ap64Q`: below the table and on it, `a < 255`;
* `ap64W`: every `a`, the division shared by the last two;
* `ap64U`: every `a` in one form with selects, `h + fma(z, K, fma(z·S, P(S), l))`: for SPMD, where
  one lane below the table would cost `ap64W` a second evaluation.
-/
module

public import Mathri.Atanpi.F64.CR.ZFn
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- `-1`. -/
def wMOneW : Nat := 0xbff0000000000000

/-- The core on the table, `2^-8·(1 + 2^-7) ≤ a < 255`. -/
def ap64QT (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 :=
  let tw := a64TW a
  let t := d64 tw.toNat
  let j := (tw - BitVec.ofNat 64 wT02) >>> 46
  let z := (a - t) / ExecFloat.Binary.fma a t (d64 wOne64)
  let S := z * z
  let Q := ExecFloat.Binary.fma S
    (ExecFloat.Binary.fma S (d64 F64.CR.ZData.wC5) (d64 F64.CR.ZData.wC3)) (d64 wIPh)
  a64Tab Th j + ExecFloat.Binary.fma z Q (a64Tab Tl j)

/-- The core below the table, `2^-27 ≤ a < 2^-8·(1 + 2^-7)`. -/
def ap64Q0 (a : Binary64) : Binary64 :=
  let S := a * a
  ExecFloat.Binary.fma a (d64 wIPh)
    (ExecFloat.Binary.fma (a * S) (ap64ZP S) (a * d64 wIPl))

/-- The core. -/
def ap64Q (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < 0x3f70200000000000 then ap64Q0 a else ap64QT Th Tl a

/-- `ap64QT`'s form at `t = ∞`, `255 ≤ a`. -/
def ap64QB (a : Binary64) : Binary64 :=
  let z := d64 wMOneW / a
  let S := z * z
  let Q := ExecFloat.Binary.fma S
    (ExecFloat.Binary.fma S (d64 F64.CR.ZData.wC5) (d64 F64.CR.ZData.wC3)) (d64 wIPh)
  d64 wHalf64 + ExecFloat.Binary.fma z Q (d64 wZero64)

/-- The core on every `a`. -/
def ap64W (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < 0x3f70200000000000 then ap64Q0 a
  else if (bits64 a).toNat < 0x406fe00000000000 then ap64QT Th Tl a else ap64QB a

/-- `h + κ·arctan z + l`. -/
def ap64UK (h z l : Binary64) : Binary64 :=
  h + ExecFloat.Binary.fma z (d64 wIPh) (ExecFloat.Binary.fma (z * (z * z)) (ap64ZP (z * z)) l)

/-- The core on every `a` in one form. -/
def ap64U (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < 0x3f70200000000000 then
    ap64UK (d64 wZero64) (a / d64 wOne64) (a * d64 wIPl)
  else if (bits64 a).toNat < 0x406fe00000000000 then
    let tw := a64TW a
    let t := d64 tw.toNat
    let j := (tw - BitVec.ofNat 64 wT02) >>> 46
    ap64UK (a64Tab Th j) ((a - t) / ExecFloat.Binary.fma a t (d64 wOne64)) (a64Tab Tl j)
  else ap64UK (d64 wHalf64) (d64 wMOneW / a) (d64 wZero64)

section
variable {Γ : List Ty}

/-- `ap64QT`, on `[a, …]`. -/
def ap64QTIR (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) .f64 :=
  -- [tw, a, …]
  .let_ "tw" (.note (.rem "atan(a)/pi = Th[j] + z*Q(z^2) + Tl[j], z = (a - t)/(1 + a*t), t the table point near a.")
      (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64)))
  -- [t, tw, a, …]
  (.let_ "t" (.ofBits64 (v# 0))
  -- [j, t, tw, a, …]
  (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
  -- [z, j, t, tw, a, …]
  (.let_ "z" (.div64 (.sub64 (v# 3) (v# 1)) (.fma64 (v# 3) (v# 1) (.f64 wOne64)))
  -- [S, z, j, …]
  (.let_ "S" (.mul64 (v# 0) (v# 0))
  -- [Q, S, z, j, …]
  (.let_ "Q" (.fma64 (v# 0) (.fma64 (v# 0) (.f64 F64.CR.ZData.wC5) (.f64 F64.CR.ZData.wC3)) (.f64 wIPh))
  (.add64 (.ofBits64 (.table "" Th (v# 3))) (.fma64 (v# 2) (v# 0) (.ofBits64 (.table "" Tl (v# 3))))))))))

/-- `ap64Q0`, on `[a, …]`. -/
def ap64Q0IR : Exp (.f64 :: Γ) .f64 :=
  -- [S, a, …], then [P, S, a, …]
  .let_ "S" (.note (.rem "Below the table: a/pi + a^3*P(a^2), 1/pi in two words.") (.mul64 (v# 0) (v# 0)))
  (.let_ "P" ap64ZPIR
  (.fma64 (v# 2) (.f64 wIPh)
    (.fma64 (.mul64 (v# 2) (v# 1)) (v# 0) (.mul64 (v# 2) (.f64 wIPl)))))

/-- `ap64Q`, on `[a, …]`. -/
def ap64QIR (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) .f64 :=
  .ite (.expect (.ult (.bits64 (v# 0)) (.word 0x3f70200000000000#64)) false) ap64Q0IR
    (ap64QTIR Th Tl)

/-- `ap64QT` or `ap64QB`, on `[a, …]`. -/
def ap64QTBIR (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) .f64 :=
  -- [tw, a, …]
  .let_ "tw" (.note (.rem "atan(a)/pi = Th[j] + z*Q(z^2) + Tl[j], z = (a - t)/(1 + a*t), t the table point near a.")
      (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64)))
  -- [t, tw, a, …]
  (.let_ "t" (.ofBits64 (v# 0))
  -- [j, t, tw, a, …]
  (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
  -- [n, j, t, tw, a], [d, n, j, t, tw, a]
  (.let_ "n" (.sub64 (v# 3) (v# 1))
  (.let_ "d" (.fma64 (v# 4) (v# 2) (.f64 wOne64))
  -- [n', d, n, j, t, tw, a], [d', n', d, n, j, t, tw, a]
  (.let_ "np" (.note (.rem "From 255 on: z = -1/a and 1/2 for the table.") <| .ite (.ult (.bits64 (v# 5)) (.word 0x406fe00000000000#64)) (v# 1) (.f64 wMOneW))
  (.let_ "dp" (.ite (.ult (.bits64 (v# 6)) (.word 0x406fe00000000000#64)) (v# 1) (v# 6))
  -- [z, d', n', d, n, j, t, tw, a]
  (.let_ "z" (.div64 (v# 1) (v# 0))
  -- [S, z, …]
  (.let_ "S" (.mul64 (v# 0) (v# 0))
  -- [Q, S, z, d', n', d, n, j, t, tw, a]
  (.let_ "Q" (.fma64 (v# 0) (.fma64 (v# 0) (.f64 F64.CR.ZData.wC5) (.f64 F64.CR.ZData.wC3)) (.f64 wIPh))
  -- [h0, Q, …], [l0, h0, Q, …]
  (.let_ "h0" (.ofBits64 (.table "" Th (v# 7)))
  (.let_ "l0" (.ofBits64 (.table "" Tl (v# 8)))
  -- [h, l0, h0, Q, S, z, d', n', d, n, j, t, tw, a]
  (.let_ "h" (.ite (.ult (.bits64 (v# 12)) (.word 0x406fe00000000000#64)) (v# 1) (.f64 wHalf64))
  -- [l, h, l0, h0, Q, S, z, …]
  (.let_ "l" (.ite (.ult (.bits64 (v# 13)) (.word 0x406fe00000000000#64)) (v# 1) (.f64 wZero64))
  (.add64 (v# 1) (.fma64 (v# 6) (v# 4) (v# 0))))))))))))))))

/-- `ap64W`, on `[a, …]`. -/
def ap64WIR (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) .f64 :=
  .ite (.expect (.ult (.bits64 (v# 0)) (.word 0x3f70200000000000#64)) false) ap64Q0IR
    (ap64QTBIR Th Tl)

/-- `ap64U`, on `[a, …]`. -/
def ap64UIR (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) .f64 :=
  -- [tw, a], [t, tw, a]
  .let_ "tw" (.note (.rem "atan(a)/pi = h + z/pi + z^3*P(z^2) + l in three ranges, chosen without a branch.")
      (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64)))
  (.let_ "t" (.ofBits64 (v# 0))
  -- [j, t, tw, a]
  (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
  -- [d, n, j, t, tw, a]
  (.let_ "n" (.note (.rem "z: (a - t)/(1 + a*t); -1/a from 255 on; a below the table.") (.sub64 (v# 3) (v# 1)))
  (.let_ "d" (.fma64 (v# 4) (v# 2) (.f64 wOne64))
  -- [d1, n1, d, n, j, t, tw, a]
  (.let_ "n1" (.ite (.ult (.bits64 (v# 5)) (.word 0x406fe00000000000#64)) (v# 1) (.f64 wMOneW))
  (.let_ "d1" (.ite (.ult (.bits64 (v# 6)) (.word 0x406fe00000000000#64)) (v# 1) (v# 6))
  -- [d2, n2, d1, n1, d, n, j, t, tw, a]
  (.let_ "n2" (.ite (.ult (.bits64 (v# 7)) (.word 0x3f70200000000000#64)) (v# 7) (v# 1))
  (.let_ "d2" (.ite (.ult (.bits64 (v# 8)) (.word 0x3f70200000000000#64)) (.f64 wOne64) (v# 1))
  -- [z, …], [S, z, d2, n2, d1, n1, d, n, j, t, tw, a]
  (.let_ "z" (.div64 (v# 1) (v# 0))
  (.let_ "S" (.mul64 (v# 0) (v# 0))
  -- [P, S, z, d2, n2, d1, n1, d, n, j, t, tw, a]
  (.let_ "P" ap64ZPIR
  -- [l0, h0, P, S, z, d2, n2, d1, n1, d, n, j, t, tw, a]
  (.let_ "h0" (.note (.rem "h and l: the table; 1/2 and 0; 0 and a*Kl, Kl the low word of 1/pi.")
      (.ofBits64 (.table "" Th (v# 9))))
  (.let_ "l0" (.ofBits64 (.table "" Tl (v# 10)))
  -- [al, l0, h0, P, S, z, d2, n2, d1, n1, d, n, j, t, tw, a]
  (.let_ "al" (.mul64 (v# 14) (.f64 wIPl))
  -- [l1, h1, al, l0, h0, P, S, z, d2, n2, d1, n1, d, n, j, t, tw, a]
  (.let_ "h1" (.ite (.ult (.bits64 (v# 15)) (.word 0x406fe00000000000#64)) (v# 2) (.f64 wHalf64))
  (.let_ "l1" (.ite (.ult (.bits64 (v# 16)) (.word 0x406fe00000000000#64)) (v# 2) (.f64 wZero64))
  -- [l, h, l1, h1, al, l0, h0, P, S, z, …]
  (.let_ "h" (.ite (.ult (.bits64 (v# 17)) (.word 0x3f70200000000000#64)) (.f64 wZero64) (v# 1))
  (.let_ "l" (.ite (.ult (.bits64 (v# 18)) (.word 0x3f70200000000000#64)) (v# 3) (v# 1))
  (.add64 (v# 1) (.fma64 (v# 9) (.f64 wIPh) (.fma64 (.mul64 (v# 9) (v# 8)) (v# 7) (v# 0))))))))))))))))))))))

/-- On tables given as variables, so that `rfl` never unfolds them. -/
private theorem ap64QTIR_eval (pool : Nat → Binary32) (Th Tl : List (BitVec 64)) (a : Binary64)
    (ρ : Env Γ) : (ap64QTIR Th Tl).evalP pool (.cons a ρ) = ap64QT Th Tl a := by
  unfold ap64QTIR ap64QT; rfl

private theorem ap64Q0IR_eval (pool : Nat → Binary32) (a : Binary64) (ρ : Env Γ) :
    ap64Q0IR.evalP pool (.cons a ρ) = ap64Q0 a := by
  unfold ap64Q0IR ap64Q0; rfl

private theorem ap64QTBIR_eval_lo (pool : Nat → Binary32) (Th Tl : List (BitVec 64)) (a : Binary64)
    (ρ : Env Γ) (h : (bits64 a).toNat < 0x406fe00000000000) :
    (ap64QTBIR Th Tl).evalP pool (.cons a ρ) = ap64QT Th Tl a := by
  have hc : decide ((bits64 a).toNat < (0x406fe00000000000#64).toNat) = true := decide_eq_true h
  unfold ap64QTBIR ap64QT
  simp only [Exp.evalP, Env.get, hc, ↓reduceIte]
  rfl

private theorem ap64QTBIR_eval_hi (pool : Nat → Binary32) (Th Tl : List (BitVec 64)) (a : Binary64)
    (ρ : Env Γ) (h : ¬ (bits64 a).toNat < 0x406fe00000000000) :
    (ap64QTBIR Th Tl).evalP pool (.cons a ρ) = ap64QB a := by
  have hc : decide ((bits64 a).toNat < (0x406fe00000000000#64).toNat) = false := decide_eq_false h
  unfold ap64QTBIR ap64QB
  simp only [Exp.evalP, Env.get, hc, Bool.false_eq_true, ↓reduceIte]

theorem ap64WIR_eval (pool : Nat → Binary32) (Th Tl : List (BitVec 64)) (a : Binary64) (ρ : Env Γ) :
    (ap64WIR Th Tl).evalP pool (.cons a ρ) = ap64W Th Tl a := by
  unfold ap64WIR ap64W
  by_cases h : (bits64 a).toNat < 0x3f70200000000000
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans (ap64Q0IR_eval _ _ _)
    exact decide_eq_true h
  · rw [ite_eq_right h]
    refine (a64ite_F _ (by exact decide_eq_false h)).trans ?_
    by_cases h1 : (bits64 a).toNat < 0x406fe00000000000
    · rw [ite_eq_left h1]; exact ap64QTBIR_eval_lo _ _ _ _ _ h1
    · rw [ite_eq_right h1]; exact ap64QTBIR_eval_hi _ _ _ _ _ h1

theorem ap64UIR_eval (pool : Nat → Binary32) (Th Tl : List (BitVec 64)) (a : Binary64) (ρ : Env Γ) :
    (ap64UIR Th Tl).evalP pool (.cons a ρ) = ap64U Th Tl a := by
  unfold ap64UIR ap64U
  by_cases h : (bits64 a).toNat < 0x3f70200000000000
  · have hc : decide ((bits64 a).toNat < (0x3f70200000000000#64).toNat) = true := decide_eq_true h
    rw [ite_eq_left h]
    simp only [Exp.evalP, Env.get, hc, ↓reduceIte]
    rfl
  · have hc : decide ((bits64 a).toNat < (0x3f70200000000000#64).toNat) = false := decide_eq_false h
    rw [ite_eq_right h]
    by_cases h1 : (bits64 a).toNat < 0x406fe00000000000
    · have hc1 : decide ((bits64 a).toNat < (0x406fe00000000000#64).toNat) = true := decide_eq_true h1
      rw [ite_eq_left h1]
      simp only [Exp.evalP, Env.get, hc, hc1, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have hc1 : decide ((bits64 a).toNat < (0x406fe00000000000#64).toNat) = false := decide_eq_false h1
      rw [ite_eq_right h1]
      simp only [Exp.evalP, Env.get, hc, hc1, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem ap64QIR_eval (pool : Nat → Binary32) (Th Tl : List (BitVec 64)) (a : Binary64) (ρ : Env Γ) :
    (ap64QIR Th Tl).evalP pool (.cons a ρ) = ap64Q Th Tl a := by
  unfold ap64QIR ap64Q
  by_cases h : (bits64 a).toNat < 0x3f70200000000000
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans (ap64Q0IR_eval _ _ _)
    exact decide_eq_true h
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans (ap64QTIR_eval _ _ _ _ _)
    exact decide_eq_false h

end

end Mathri.Atanpi
