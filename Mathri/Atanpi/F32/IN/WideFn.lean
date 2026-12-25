/-
The binary32 `atanpif_in`, `asinpif_in` and `acospif_in` on every ordinary input
without a call: in SPMD code a call of the slow path runs once per lane.

* `atanpif_in`: a core in the manner of the binary64 `atanpi_p0` (one division, a table and a polynomial of
  degree 2 in `z²`) on every `a = |x|` from `2^-122` up to where `atanpi` comes within an ulp of `1/2`,
  `2^25/π`; from there on the ends are constants. The rows of the scalar `atanpif_cr` would take less in
  scalar code, but an interval version has one program for scalar and SPMD code, whose lanes would read eight
  coefficients each;
* `asinpif_in`, `acospif_in`: below `2^-6`, where the rows of `cr` end, a polynomial of degree 3 in `x²`
  (`smallG`), from `2^-122`; for `acospi x` within an ulp of `1/2` the ends are constants.

`Rest S s`: `S` is a program of the slow path `s`, constants included.
-/
module

public import Mathri.Atanpi.F32.IN.Row
public import Mathri.Atanpi.F64.P0.ZFn
public import Mathri.Atanpi.F64.P0.AsinPoly
import Mathri.F64.Word
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats
open Mathri.F32 (wordOf nbrF32IR)

/-! ## The slow path -/

/-- `slow` with the constants `c`, from the word of `x`, on the words `[lo, lo + len)` of `|x|`. -/
def constF (lo len : BitVec 32) (c : BitVec 32 → Binary32 × Binary32) (slow : Binary32 → Binary32 × Binary32)
    (x : Binary32) : Binary32 × Binary32 :=
  if ((wordOf x &&& 0x7fffffff#32) - lo).toNat < len.toNat then c (wordOf x) else slow x

section
variable {Γ : List Ty}

/-- The pair of `a` for a negative word, `b` for the others; each a pair of words. -/
def constIR (a b : BitVec 32 × BitVec 32) (x : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .let_ "ux" (.note (.rem "Constant ends, by the sign of x.") (.bits x))
    (.tcons (.ofBits (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (.word a.1) (.word b.1)))
      (.tcons (.ofBits (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (.word a.2) (.word b.2))) .tnil))

/-- `constF` around the slow path, called cold. -/
def constSlowIR (lo len : BitVec 32) (a b : BitVec 32 × BitVec 32) (slow : Fn1I) (cold : String)
    (x : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .ite (.expect (.ult (.isub (.and (.bits x) (.word 0x7fffffff#32)) (.word lo)) (.word len)) true)
    (constIR a b x) (slow.cold cold x)

end

/-! ## The kernels -/

/-- `arctan(z)/(π·z)` for `|z| ≤ 1/127`, on `z`. -/
def smallQ (z : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (z * z) (ExecFloat.Binary.fma (z * z) (d64 F64.CR.ZData.wC5) (d64 F64.CR.ZData.wC3))
    (d64 wIPh)

/-- The word of the point `t` of the table next to `a`: its last point `254` for every `a` beyond. -/
def wideTW (a : Binary64) : BitVec 64 :=
  if (bits64 a).toNat < (0x406fe00000000000#64).toNat then a64TW a else 0x406fc00000000000#64

/-- `atanpi a`: `h + z·Q(z²)`, `z = (a - t)/(1 + a·t)`, `h = Th[t]`; `t = 0` and `h = 0` below the table. From
`255` on `t = 254`: `z < 1/254`. -/
def wideAt (Th : List (BitVec 64)) (a : Binary64) : Binary64 :=
  let tw := wideTW a
  let t := if (bits64 a).toNat < (0x3f70200000000000#64).toNat then d64 wZero64 else d64 tw.toNat
  let z := (a - t) / ExecFloat.Binary.fma a t (d64 wOne64)
  ExecFloat.Binary.fma z (smallQ z)
    (if (bits64 a).toNat < (0x3f70200000000000#64).toNat then d64 wZero64 else
      a64Tab Th ((tw - BitVec.ofNat 64 wT02) >>> 46))

/-- `wideAt` on `|x|`, with the sign of `x`. -/
def coreW (Th : List (BitVec 64)) (_ : BitVec 32) (w : BitVec 64) : Binary64 :=
  Atan.Row.withSign w (wideAt Th (Atan.Row.magn w))

/-- Its program, on `[w, aw, x]`. -/
def coreWKIR (Th : List (BitVec 64)) : Exp [.u64, .u32, .f32] .f64 :=
  -- [aw64, w, aw, x], [a, aw64, w, …]
  .let_ "aw64" (.note (.rem "atan(a)/pi = T[t] + z*Q(z^2), z = (a - t)/(1 + a*t), t a table point near a (0 below them).")
      (.and (v# 0) (.word 0x7fffffffffffffff#64)))
  (.let_ "a" (.ofBits64 (v# 0))
  -- [tw, a, aw64, w]
  (.let_ "tw" (.ite (.ult (v# 1) (.word 0x406fe00000000000#64))
    (.and (.iadd (v# 1) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64))
    (.word 0x406fc00000000000#64))
  -- [t, tw, a, aw64, w]
  (.let_ "t" (.ofBits64 (.ite (.ult (v# 2) (.word 0x3f70200000000000#64)) (.word 0#64) (v# 0)))
  -- [z, t, tw, a, aw64, w], [S, z, …]
  (.let_ "z" (.div64 (.sub64 (v# 2) (v# 0)) (.fma64 (v# 2) (v# 0) (.f64 wOne64)))
  (.let_ "S" (.mul64 (v# 0) (v# 0))
  -- [Q, S, z, t, tw, a, aw64, w]
  (.let_ "Q" (.fma64 (v# 0) (.fma64 (v# 0) (.f64 F64.CR.ZData.wC5) (.f64 F64.CR.ZData.wC3)) (.f64 wIPh))
  -- [T, Q, S, z, t, tw, a, aw64, w], [h, T, …]
  (.let_ "T" (.table "" Th (.trunc (.shr (.isub (v# 4) (.word 0x3f70000000000000#64)) 46)))
  (.let_ "h" (.ofBits64 (.ite (.ult (v# 7) (.word 0x3f70200000000000#64)) (.word 0#64) (v# 0)))
  (.ofBits64 (.or (.bits64 (.fma64 (v# 4) (v# 2) (v# 0)))
    (.and (v# 9) (.word 0x8000000000000000#64))))))))))))

theorem coreWKIR_eval (Th : List (BitVec 64)) (aw : BitVec 32) (w : BitVec 64) (x : Binary32) :
    (coreWKIR Th).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw (.cons x .nil))) =
      coreW Th aw w := by
  have hb : bits64 (Atan.Row.magn w) = w &&& 0x7fffffffffffffff#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [sp64_bits]
    exact toNatBits_ofNatBits_lt _ (BitVec.isLt _)
  unfold coreW wideAt wideTW a64TW smallQ
  rw [hb]
  simp only [coreWKIR, Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases h : (w &&& 0x7fffffffffffffff#64).toNat < (0x3f70200000000000#64).toNat
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h]; rfl

/-- `arcsin(z)/(π·z)` for `|z| < 2^-6`, on `z`. -/
def smallG (z : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (z * z) (ExecFloat.Binary.fma (z * z) (ExecFloat.Binary.fma (z * z)
    (d64 F64.P0.AsinPoly.wD3) (d64 F64.P0.AsinPoly.wD2)) (d64 F64.P0.AsinPoly.wD1)) (d64 wIPh)

def smallGIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "S" (.mul64 (v# 0) (v# 0))
  (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 F64.P0.AsinPoly.wD3) (.f64 F64.P0.AsinPoly.wD2))
    (.f64 F64.P0.AsinPoly.wD1)) (.f64 wIPh))

/-- The kernel of the rows, or the polynomial below `2^-6`, on `[w, aw, x]`. -/
def arcWideKIR (T : List (BitVec 64)) (H : Option Nat) : Exp [.u64, .u32, .f32] .f64 :=
  .ite (.ult (v# 1) (.word 0x3c800000#32))
    (.let_ "z" (.note (.rem "|x| < 2^-6: the series z*G(z^2) of asin(z)/pi.") (.ofBits64 (v# 0))) (.let_ "G" smallGIR (match H with
      | none => .mul64 (v# 1) (v# 0)
      | some _ => .fma64 (.neg64 (v# 1)) (v# 0) (.f64 wHalf64))))
    (arcRowKIR T H)

theorem smallGIR_eval {Γ : List Ty} (pool : Nat → Binary32) (z : Binary64) (ρ : Env Γ) :
    smallGIR.evalP pool (.cons z ρ) = smallG z := rfl

/-- The model of `arcWideKIR`. -/
def arcWideK (T : List (BitVec 64)) (H : Option Nat) (aw : BitVec 32) (w : BitVec 64) : Binary64 :=
  if aw.toNat < (0x3c800000#32).toNat then
    match H with
    | none => ExecFloat.Binary.ofNatBits w.toNat * smallG (ExecFloat.Binary.ofNatBits w.toNat)
    | some _ => ExecFloat.Binary.fma (-(ExecFloat.Binary.ofNatBits w.toNat))
        (smallG (ExecFloat.Binary.ofNatBits w.toNat)) (d64 wHalf64)
  else Atan.ArcRow.ker T H aw w

theorem arcWideKIR_eval {T : List (BitVec 64)} (hT : T.length = 1024) (H : Option Nat) (aw : BitVec 32)
    (w : BitVec 64) (x : Binary32) (h : aw.toNat < 0x3f800000) :
    (arcWideKIR T H).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw (.cons x .nil))) =
      arcWideK T H aw w := by
  unfold arcWideKIR arcWideK
  by_cases hc : aw.toNat < (0x3c800000#32).toNat
  · rw [ite_eq_left hc]
    refine (Atan.a64ite_T _ (by exact decide_eq_true hc)).trans ?_
    cases H <;> rfl
  · rw [ite_eq_right hc]
    refine (Atan.a64ite_F _ (by exact decide_eq_false hc)).trans ?_
    refine arcRowKIR_eval hT H aw w x ?_
    have : (0x3c800000#32).toNat = 0x3c800000 := rfl
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega

/-! ## The programs -/

/-- `S` computes the slow path `s`, in round-to-nearest. -/
def Rest (S : {Γ : List Ty} → Exp Γ .f32 → Exp Γ (.tup [.f32, .f32])) (s : Binary32 → Binary32 × Binary32) :
    Prop :=
  ∀ {Γ : List Ty} (e : Exp Γ .f32) (ρ : Env Γ) (x : Binary32),
    e.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = x →
      (S e).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = ((s x).1, (s x).2, ())

theorem rest_cold (slow : Fn1I) (cold : String) : Rest (slow.cold cold) slow.run := by
  intro Γ e ρ x h
  subst h; rfl

theorem rest_const {lo len : BitVec 32} {a b : BitVec 32 × BitVec 32} {c : BitVec 32 → Binary32 × Binary32}
    (hc : ∀ ux, c ux = if (0x7fffffff#32).toNat < ux.toNat then
      (ExecFloat.Binary.ofNatBits a.1.toNat, ExecFloat.Binary.ofNatBits a.2.toNat) else
      (ExecFloat.Binary.ofNatBits b.1.toNat, ExecFloat.Binary.ofNatBits b.2.toNat)) (slow : Fn1I) (cold : String) :
    Rest (constSlowIR lo len a b slow cold) (constF lo len c slow.run) := by
  intro Γ e ρ x h
  unfold constSlowIR constF constIR
  subst h
  by_cases h : ((wordOf (e.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) &&& 0x7fffffff#32) - lo).toNat < len.toNat
  · rw [ite_eq_left h]
    refine (Atan.a64ite_T _ (by exact decide_eq_true h)).trans ?_
    rw [hc]
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    split_ifs <;> rfl
  · rw [ite_eq_right h]
    refine (Atan.a64ite_F _ (by exact decide_eq_false h)).trans ?_
    rfl

/-- The program in round-to-nearest; `P` is the kernel on `[w, aw, x]`, `S` the program of the slow path. -/
def wideIn32RN (lo len : BitVec 32) (P : Exp [.u64, .u32, .f32] .f64)
    (S : {Γ : List Ty} → Exp Γ .f32 → Exp Γ (.tup [.f32, .f32])) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ax" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
    (.ite (.expect (.ult (.isub (v# 0) (.word lo)) (.word len)) true)
      (.let_ "w" (.note (.rem "The kernel in binary64, then its two binary32 neighbours; near one, the slow path.")
          (.bits64 (.ext (v# 1)))) (.let_ "y" P (nbrF32IR wNbrRow .zero (S (v# 6)))))
      (S (v# 1)))

/-- The program for every mode: `slow` in the directed ones. -/
def wideIn32 (lo len : BitVec 32) (P : Exp [.u64, .u32, .f32] .f64)
    (S : {Γ : List Ty} → Exp Γ .f32 → Exp Γ (.tup [.f32, .f32])) (slow : Fn1I) (cold name : String) : Fn1I :=
  F32.dualInFn name ⟨name, wideIn32RN lo len P S⟩ ⟨name, slow.cold cold (v# 0)⟩

/-- The program for every mode keeps a promise that the one in round-to-nearest and `slow` keep. -/
theorem wideIn32_spec (Q : (Binary32 → Binary32 × Binary32) → Prop) {lo len : BitVec 32}
    {P : Exp [.u64, .u32, .f32] .f64} {S : {Γ : List Ty} → Exp Γ .f32 → Exp Γ (.tup [.f32, .f32])}
    {slow : Fn1I} (cold name : String) (h : Q (⟨name, wideIn32RN lo len P S⟩ : Fn1I).run)
    (hS : ∀ m, Q (slow.runM m)) (m : Mode) : Q ((wideIn32 lo len P S slow cold name).runM m) :=
  F32.dualInFn_spec Q name (g := ⟨name, slow.cold cold (v# 0)⟩) h (fun m _ => hS m) m

theorem wideIn32RN_run {lo len : BitVec 32} {P : Exp [.u64, .u32, .f32] .f64}
    {K : BitVec 32 → BitVec 64 → Binary64} {S : {Γ : List Ty} → Exp Γ .f32 → Exp Γ (.tup [.f32, .f32])}
    {s : Binary32 → Binary32 × Binary32} (hs : Rest S s) (name : String)
    (hP : ∀ (aw : BitVec 32) (w : BitVec 64) (x : Binary32), (aw - lo).toNat < len.toNat →
      P.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw (.cons x .nil))) = K aw w)
    (x : Binary32) :
    (⟨name, wideIn32RN lo len P S⟩ : Fn1I).run x = rowInF32 lo len K s x := by
  unfold wideIn32RN Fn1I.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  unfold rowInF32
  split_ifs with h
  · rw [F32.nbrF32IR_eval (z := s x) wNbrRow _ _ (fun a b c => hs _ _ _ rfl)]
    dsimp only [Env.get]
    rw [hP _ _ _ h]
    rfl
  · rw [hs _ _ x rfl]

end Mathri.Atanpi
