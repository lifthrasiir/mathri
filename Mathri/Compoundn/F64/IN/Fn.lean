/-
The core of the interval binary64 `compoundn_in` as a MathriIR program (`cniMagWIR`), on `x` and
the word of `n ≠ 0`, its word an enclosure word (`Mathri.F64.InN64`):

    |x| < 2^-126   → [1, 1⁺] for n·x > 0, [1⁻, 1] otherwise
    n = 1          → X + T = 1 + x (`Mathri.Log1p.log1pTIR`): [X, X] for T = 0, [X, X⁺] for T > 0,
                     [X⁻, X] for T < 0
    otherwise      → th, tl as `compoundn_cr`'s (`Mathri.Compoundn.cnThTlIR`), then `pow_in`'s
                     steps from th, tl on (`Mathri.Pow.pcBodyInW`), with the accurate path
                     `compoundn_accurate_in(x, n)`

`compoundn_accurate_in` (cold): `X`, `T`, `q0`, then `compoundn_accurate_in_word`
(`Mathri.Compoundn.cnAccInIR`). Its word is an enclosure, or (top bit set) a binary64 `z` within
`2^-248` of `(1 + x)^n`; then, with `pow_eq`:

    T = 0 and X^n = z     → [z, z] (the word as it is)
    x > 0 and x^n = z     → [z, z⁺] (the word z) for n > 0, [z⁻, z] (the word z - 1) for n < 0
    otherwise             → a failure reporting x and RN(n)
-/
module

public import Mathri.Compoundn.F64.CR.Fn
public import Mathri.Pow.F64.IN.FnN
import Mathri.Pow.F64.CR.FnEval

@[expose] public section

namespace Mathri.Compoundn

variable {nf : Bool}

open Mathri.Pow Mathri.Rootn
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L64Words)
open Mathri.Exp2 (E64Words)

/-! ## The program -/

/-- The interval accurate path's function, on `[n, x]`. -/
def cniAccBodyIR (nf : Bool) (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) : Exp [.u64, .f64] .u64 :=
  cnXTQIR
  -- aw: [q0, T, X, ax, x, n, x]
  (.note (.rem "\naw is the interval word, or, with its top bit set, a binary64 z within 2^-248") <|
   .note (.rem "of (1 + x)^n.") <|
   .let_ "aw" (.call (ps := [.u64, .u64, .u64, .u64, .u64]) (params := ["n", "q0", "T", "X", "x"])
      (if nf then "compoundn_accurate_in_word_nofma" else "compoundn_accurate_in_word") .dontCare acc
    (.tcons (v# 5) (.tcons (.bits64 (v# 0)) (.tcons (.bits64 (v# 1)) (.tcons (.bits64 (v# 2))
      (.tcons (.bits64 (v# 4)) .tnil))))))
  -- z: [aw, q0, T, X, ax, x, n, x]
  (.let_ "z" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [z, aw, q0, T, X, ax, x, n, x]
  (.note (.rem "\nCompare with z exactly: (1 + x)^n = z if T = 0 and X^n = z. If x > 0 and x^n") <|
   .note (.rem "= z, (1 + x)^n is just above z for n > 0, just below for n < 0. Otherwise") <|
   .note (.rem "fail.") <|
   .ite (.ult (.word 0x7fffffffffffffff#64) (v# 1))
    (.ite (.eq (.and (.ite (.eq (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64)) (.word 0#64))
          (.word 1#64) (.word 0#64))
        (powEqCallIR eq (.bits64 (v# 4)) (v# 7) (peMIR (v# 0)) (peEIR (v# 0)))) (.word 1#64))
      (v# 1)
      (.ite (.ult (.bits64 (v# 6)) (.word 0x8000000000000000#64))
        (.ite (.eq (powEqCallIR eq (.bits64 (v# 6)) (v# 7) (peMIR (v# 0)) (peEIR (v# 0)))
            (.word 1#64))
          (.ite (.ult (v# 7) (.word 0x8000000000000000#64)) (v# 0) (.isub (v# 0) (.word 1#64)))
          (.fail (.tcons (v# 6) (.tcons (.cvt64 (v# 7)) .tnil))))
        (.fail (.tcons (v# 6) (.tcons (.cvt64 (v# 7)) .tnil)))))
    (v# 1))))

/-- The call of the interval accurate path on `x`, `n`. -/
def cniAccIR (nf : Bool) (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64) (eq : Exp [.u64, .u64,
    .u64, .u64]
    .u64)
    {Γ : List Ty} (x : Exp Γ .f64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.f64, .u64]) (params := ["x", "n"])
      (if nf then "compoundn_accurate_in_nofma" else "compoundn_accurate_in")
      .cold (cniAccBodyIR nf acc eq)
    (.tcons x (.tcons n .tnil))

/-- The steps from `th`, `tl` on, as `pow_in`'s, on
`[tl, th, c, th0, nl, be, u, nh, ln, hn, ax, x, ax, n, x]`. -/
def cniBodyIR (nf : Bool) (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (E : E64Words) :
    Exp [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .u64, .f64, .u64, .u64, .f64]
      .u64 :=
  .note (.rem "2^(th + tl): the overflow word from th = 1025, 0 up to th = -1076. The fast") <|
  .note (.rem "path serves -1021 < th < 1023; the rest takes the accurate path.") <|
  .ite (.lt64 (v# 1) (.f64 w1025))
    (.ite (.lt64 (.f64 wM1076) (v# 1))
      (.ite (.lt64 (.f64 wM1021) (v# 1))
        (.ite (.lt64 (v# 1) (.f64 w1023))
          (.note (.rem "\n(thp, fl, sb) is the reduced 2^th; flp adds the effect of tl.") <|
           .let_ "" (v# 1)
          (.unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
          (.let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
          (.note (.rem "y + d = thp + flp exactly; e bounds the error. If |d| > e, the side") <|
           .note (.rem "of y is known; else take the accurate path.") <|
           .let_ "y" (.add64 (v# 3) (v# 0))
          (.let_ "d" (.add64 (.sub64 (v# 4) (v# 0)) (v# 1))
          (.let_ "e" (.mul64 (v# 5)
              (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64)))
                  (.f64 wZ63)
                (.f64 wZ62)))
          -- [e, d, y', fl', sb, fl, th', th, tl, th, c, th0, nl, be, u, nh, ln, hn, ax, x, ax, n,
          -- x]
          (.ite (.lt64 (v# 0) (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))))
            (.isub (.iadd (.bits64 (v# 2)) (.shl (.shr (v# 4) 12) 52)) (.shr (.bits64 (v# 1)) 63))
            (cniAccIR nf acc eq (v# 22) (v# 21)))))))))
          (cniAccIR nf acc eq (v# 14) (v# 13)))
        (cniAccIR nf acc eq (v# 14) (v# 13)))
      (.word 0#64))
    (.word 0x7ff0000000000000#64)

/-- The `n = 1` word from `x`, on `[n, x]`: `X`, `X - 1` or `X` with the top bit. -/
def cniOneIR : Exp [.u64, .f64] .u64 :=
  .note (.rem "n = 1: X + T = 1 + x gives the enclosure: exact X (top bit set) for T = 0, X") <|
  .note (.rem "for T > 0, the float below X for T < 0.") <|
  .let_ "" (v# 1)
  (.let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  -- [T, X, ax, x, n, x]
  (.unpack (names := ["X", "T"]) Mathri.Log1p.log1pTIR
    (.ite (.eq (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64))
      (.or (.bits64 (v# 1)) (.word 0x8000000000000000#64))
      (.ite (.ult (.bits64 (v# 0)) (.word 0x8000000000000000#64)) (.bits64 (v# 1))
        (.isub (.bits64 (v# 1)) (.word 1#64))))))

/-- **The core of `compoundn_in`**, context `[n, x]`. -/
def cniMagWIR (nf : Bool) (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) : Exp [.u64, .f64]
        .u64 :=
  .note (.rem "(1 + x)^n. For |x| < 2^-126 it is next to 1: the lower end is 1 if n*x > 0,") <|
  .note (.rem "else the float below 1.") <|
  .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word
      (BitVec.ofNat 64 wTiny126)))
    (.ite (.eq (.shr (.xor (.bits64 (v# 1)) (v# 0)) 63) (.word 0#64))
      (.word 0x3ff0000000000000#64) (.word 0x3fefffffffffffff#64))
    (.ite (.eq (v# 0) (.word 1#64)) cniOneIR (cnThTlIR nf L (cniBodyIR nf acc eq E)))

/-- The call of the core on `(x, n)`, as the C function `name`. -/
def cniCallIR (nf : Bool) (name : String) (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) {Γ : List Ty}
    (x : Exp Γ .f64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.f64, .u64]) (params := ["x", "n"]) name .hot (cniMagWIR nf acc eq L E)
    (.tcons x (.tcons n .tnil))

/-! ## The models -/

section
variable (pool : Nat → Binary32)

/-- `B^n = z` on the words, by the exact check `eq`. -/
def cnEqZ (eq : Exp [.u64, .u64, .u64, .u64] .u64) (bw n z : BitVec 64) : Bool :=
  decide (eq.evalP pool (.cons bw (.cons n (.cons (peMW z) (.cons (peEW z) .nil)))) = 1#64)

/-- As `cnEqZ`, reading the lowest bit only: the program `and`s the check with `T = 0`. -/
def cnEqZ0 (eq : Exp [.u64, .u64, .u64, .u64] .u64) (bw n z : BitVec 64) : Bool :=
  decide (eq.evalP pool (.cons bw (.cons n (.cons (peMW z) (.cons (peEW z) .nil)))) &&& 1#64 = 1#64)

/-- **The interval accurate path's word**, after the exact path (`0` where it fails). -/
noncomputable def cniAcW (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (x : Binary64) (n : BitVec 64) : BitVec 64 :=
  let aw := cncAccF pool acc x n
  let z := aw &&& 0x7fffffffffffffff#64
  let T := (Mathri.Log1p.log1pT x).2
  if decide ((0x7fffffffffffffff#64).toNat < aw.toNat) then
    (if decide ((word64 T &&& 0x7fffffffffffffff#64) = 0#64) ∧
        cnEqZ0 pool eq (word64 (Mathri.Log1p.log1pT x).1) n z then aw
    else if decide ((word64 x).toNat < (0x8000000000000000#64).toNat) ∧ cnEqZ pool eq (word64 x) n z
    then (if decide (n.toNat < (0x8000000000000000#64).toNat) then z else z - 1#64)
    else 0#64)
  else aw

/-- **Where the interval accurate path fails.** -/
noncomputable def cniAcFails (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (x : Binary64) (n : BitVec 64) : Bool :=
  let aw := cncAccF pool acc x n
  let z := aw &&& 0x7fffffffffffffff#64
  let T := (Mathri.Log1p.log1pT x).2
  decide ((0x7fffffffffffffff#64).toNat < aw.toNat) &&
    !(decide ((word64 T &&& 0x7fffffffffffffff#64) = 0#64) &&
        cnEqZ0 pool eq (word64 (Mathri.Log1p.log1pT x).1) n z) &&
    !(decide ((word64 x).toNat < (0x8000000000000000#64).toNat) && cnEqZ pool eq (word64 x) n z)

end

/-- The `n = 1` word. -/
noncomputable def cniOneW (x : Binary64) : BitVec 64 :=
  let X := (Mathri.Log1p.log1pT x).1
  let T := (Mathri.Log1p.log1pT x).2
  if decide ((word64 T &&& 0x7fffffffffffffff#64) = 0#64) then word64 X ||| 0x8000000000000000#64
  else if decide ((word64 T).toNat < (0x8000000000000000#64).toNat) then word64 X
  else word64 X - 1#64

/-- **The core's word**. -/
noncomputable def cniMagW (nf : Bool) (L : L64Words) (E : E64Words)
    (acW : Binary64 → BitVec 64 → BitVec 64) (x : Binary64) (n : BitVec 64) : BitVec 64 :=
  if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126) then
    (if decide ((word64 x ^^^ n) >>> 63 = 0#64) then 0x3ff0000000000000#64 else
        0x3fefffffffffffff#64)
  else if decide (n = 1#64) then cniOneW x
  else pcBodyInW nf E (acW x n) (cnTh nf L x (cvt64F n) (pnNl n)) (cnTl nf L x (cvt64F n) (pnNl n))

/-- **Where the core fails**. -/
noncomputable def cniMagFails (nf : Bool) (L : L64Words) (E : E64Words)
    (acF : Binary64 → BitVec 64 → Bool) (x : Binary64) (n : BitVec 64) : Bool :=
  if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126) then false
  else if decide (n = 1#64) then false
  else pcBodyInFails nf E (acF x n) (cnTh nf L x (cvt64F n) (pnNl n)) (cnTl nf L x (cvt64F n)
      (pnNl n))

/-! ## The program computes the models -/

section
variable (pool : Nat → Binary32)

private theorem peEIR_evalP {Γ : List Ty} (a : Exp Γ .u64) (ρ : Env Γ) :
    (Mathri.Rootn.peEIR a).evalP pool ρ = peEW (a.evalP pool ρ) := by
  unfold Mathri.Rootn.peEIR peEW
  simp only [Exp.evalP]
  rfl

private theorem and_ite_one (c : Prop) [Decidable c] (e : BitVec 64) :
    ((if c then 1#64 else 0#64) &&& e = 1#64) ↔ c ∧ e &&& 1#64 = 1#64 := by
  by_cases h : c
  · simp [h, BitVec.and_comm]
  · simp [h]

set_option maxRecDepth 100000 in
private theorem cniAccIR_evalP (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) {Γ : List Ty} (x : Exp Γ .f64) (n : Exp Γ .u64)
    (ρ : Env Γ) :
    (cniAccIR nf acc eq x n).evalP pool ρ =
      cniAcW pool acc eq (x.evalP pool ρ) (n.evalP pool ρ) := by
  show (cniAccBodyIR nf acc eq).evalP pool
    (.cons (n.evalP pool ρ) (.cons (x.evalP pool ρ) .nil)) = _
  generalize x.evalP pool ρ = x, n.evalP pool ρ = n
  have hL := Mathri.Log1p.log1pTIR_eval (Γ := [.u64, .f64]) pool x (.cons n (.cons x .nil))
  have hL' : (Mathri.Log1p.log1pTIR (Γ := [.u64, .f64])).evalP pool
      (.cons (word64 x &&& 0x7fffffffffffffff#64) (.cons x (.cons n (.cons x .nil)))) =
      ((Mathri.Log1p.log1pT x).1, (Mathri.Log1p.log1pT x).2, ()) := hL
  have hw : ∀ y : Binary64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) = word64 y :=
    fun _ => rfl
  have ho : ∀ w : BitVec 64, (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = ofW64 w :=
    fun _ => rfl
  have h2 : (ExecFloat.Binary.ofNatBits 4611686018427387904 : Binary64) =
      d64 0x4000000000000000 := rfl
  have hq : ∀ X : Binary64, d64 0x4000000000000000 /
      ofW64 (word64 X &&& 4503599627370495#64 ||| 4607182418800017408#64) = cnQ0 X :=
    fun _ => rfl
  have hc : acc.evalP pool (.cons (word64 x) (.cons (word64 (Mathri.Log1p.log1pT x).1)
      (.cons (word64 (Mathri.Log1p.log1pT x).2) (.cons (word64 (cnQ0 (Mathri.Log1p.log1pT x).1))
      (.cons n .nil))))) = cncAccF pool acc x n := rfl
  simp only [cniAccBodyIR, cnXTQIR, Exp.evalP, Env.get, hL', Env.pushT, List.reverseAux,
    powEqCallIR, peMIR_evalP, peEIR_evalP]
  simp only [hw, ho, h2, hq, hc]
  unfold cniAcW cnEqZ cnEqZ0
  generalize cncAccF pool acc x n = aw
  dsimp only [ofW64]
  simp only [decide_eq_true_eq, and_ite_one]
  generalize Exp.evalP pool eq (.cons (word64 (Mathri.Log1p.log1pT x).1) (.cons n
    (.cons (peMW (aw &&& 9223372036854775807#64))
      (.cons (peEW (aw &&& 9223372036854775807#64)) .nil)))) = eT
  generalize Exp.evalP pool eq (.cons (word64 x) (.cons n
    (.cons (peMW (aw &&& 9223372036854775807#64))
      (.cons (peEW (aw &&& 9223372036854775807#64)) .nil)))) = ex
  by_cases h1 : (0x7fffffffffffffff#64).toNat < aw.toNat <;>
  by_cases h2 : word64 (Mathri.Log1p.log1pT x).2 &&& 9223372036854775807#64 = 0#64 <;>
  by_cases h3 : eT &&& 1#64 = 1#64 <;>
  by_cases h4 : (word64 x).toNat < (9223372036854775808#64).toNat <;>
  by_cases h5 : ex = 1#64 <;>
  simp only [h1, h2, h3, h4, h5, ↓reduceIte, and_true, and_false] <;> rfl

set_option maxRecDepth 100000 in
private theorem cniOneIR_evalP (x : Binary64) (n : BitVec 64) :
    cniOneIR.evalP pool (.cons n (.cons x .nil)) = cniOneW x := by
  have hL := Mathri.Log1p.log1pTIR_eval (Γ := [.u64, .f64]) pool x (.cons n (.cons x .nil))
  have hL' : (Mathri.Log1p.log1pTIR (Γ := [.u64, .f64])).evalP pool
      (.cons (word64 x &&& 0x7fffffffffffffff#64) (.cons x (.cons n (.cons x .nil)))) =
      ((Mathri.Log1p.log1pT x).1, (Mathri.Log1p.log1pT x).2, ()) := hL
  simp only [cniOneIR, cniOneW, Exp.evalP, Env.get, hL', Env.pushT, List.reverseAux]

set_option maxRecDepth 100000 in
private theorem cniBodyIR_eval (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (E : E64Words)
    (tl th c th0 nl : Binary64) (be u : BitVec 64) (nh ln hn : Binary64) (ax : BitVec 64)
    (x : Binary64) (ax' n : BitVec 64) (y : Binary64) :
    (cniBodyIR nf acc eq E).evalP pool (.cons tl (.cons th (.cons c (.cons th0 (.cons nl
      (.cons be (.cons u (.cons nh (.cons ln (.cons hn (.cons ax (.cons x (.cons ax'
      (.cons n (.cons y .nil))))))))))))))) =
      pcBodyInW nf E (cniAcW pool acc eq y n) th tl := by
  unfold pcBodyInW pcFastInW pcWid pdFl Mathri.Exp2.absF
  simp only [cniBodyIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pdEKIR_eval,
    ofBits_abs, pdMAIR_eval, cniAccIR_evalP]

set_option maxRecDepth 100000 in
private theorem cniAccIR_failsP {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    {eq : Exp [.u64, .u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (heq : ∀ ρ, eq.failsP pool ρ = false) {Γ : List Ty} (x : Exp Γ .f64) (n : Exp Γ .u64)
    (ρ : Env Γ) :
    (cniAccIR nf acc eq x n).failsP pool ρ =
      (x.failsP pool ρ || n.failsP pool ρ ||
        cniAcFails pool acc eq (x.evalP pool ρ) (n.evalP pool ρ)) := by
  show (x.failsP pool ρ || (n.failsP pool ρ || false) || (cniAccBodyIR nf acc eq).failsP pool
    (.cons (n.evalP pool ρ) (.cons (x.evalP pool ρ) .nil))) = _
  rw [Bool.or_false]
  congr 1
  generalize x.evalP pool ρ = x, n.evalP pool ρ = n
  have hL := Mathri.Log1p.log1pTIR_eval (Γ := [.u64, .f64]) pool x (.cons n (.cons x .nil))
  have hL' : (Mathri.Log1p.log1pTIR (Γ := [.u64, .f64])).evalP pool
      (.cons (word64 x &&& 0x7fffffffffffffff#64) (.cons x (.cons n (.cons x .nil)))) =
      ((Mathri.Log1p.log1pT x).1, (Mathri.Log1p.log1pT x).2, ()) := hL
  have hF : (Mathri.Log1p.log1pTIR (Γ := [.u64, .f64])).failsP pool
      (.cons (word64 x &&& 0x7fffffffffffffff#64) (.cons x (.cons n (.cons x .nil)))) = false :=
    Exp.failsP_of_hasFail pool _ rfl _
  have hw : ∀ y : Binary64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) = word64 y :=
    fun _ => rfl
  have ho : ∀ w : BitVec 64, (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = ofW64 w :=
    fun _ => rfl
  have h2 : (ExecFloat.Binary.ofNatBits 4611686018427387904 : Binary64) =
      d64 0x4000000000000000 := rfl
  have hq : ∀ X : Binary64, d64 0x4000000000000000 /
      ofW64 (word64 X &&& 4503599627370495#64 ||| 4607182418800017408#64) = cnQ0 X :=
    fun _ => rfl
  have hc : acc.evalP pool (.cons (word64 x) (.cons (word64 (Mathri.Log1p.log1pT x).1)
      (.cons (word64 (Mathri.Log1p.log1pT x).2) (.cons (word64 (cnQ0 (Mathri.Log1p.log1pT x).1))
      (.cons n .nil))))) = cncAccF pool acc x n := rfl
  have hPE : ∀ {Γ : List Ty} (a : Exp Γ .u64) (ρ : Env Γ),
      (Mathri.Rootn.peEIR a).failsP pool ρ = a.failsP pool ρ := by
    intro Γ a ρ
    cases h : a.failsP pool ρ <;> simp [Mathri.Rootn.peEIR, Exp.failsP, Exp.evalP, h]
  simp only [cniAccBodyIR, cnXTQIR, Exp.failsP, Exp.evalP, Env.get, hL', hF, hacc, heq,
    Env.pushT, List.reverseAux, powEqCallIR, peMIR_evalP, peEIR_evalP, peMIR_failsP, hPE,
    Bool.false_or, Bool.or_false, ite_self]
  simp only [hw, ho, h2, hq, hc]
  unfold cniAcFails cnEqZ cnEqZ0
  generalize cncAccF pool acc x n = aw
  dsimp only [ofW64]
  simp only [decide_eq_true_eq, and_ite_one]
  generalize Exp.evalP pool eq (.cons (word64 (Mathri.Log1p.log1pT x).1) (.cons n
    (.cons (peMW (aw &&& 9223372036854775807#64))
      (.cons (peEW (aw &&& 9223372036854775807#64)) .nil)))) = eT
  generalize Exp.evalP pool eq (.cons (word64 x) (.cons n
    (.cons (peMW (aw &&& 9223372036854775807#64))
      (.cons (peEW (aw &&& 9223372036854775807#64)) .nil)))) = ex
  by_cases h1 : (0x7fffffffffffffff#64).toNat < aw.toNat <;>
  by_cases h2 : word64 (Mathri.Log1p.log1pT x).2 &&& 9223372036854775807#64 = 0#64 <;>
  by_cases h3 : eT &&& 1#64 = 1#64 <;>
  by_cases h4 : (word64 x).toNat < (9223372036854775808#64).toNat <;>
  by_cases h5 : ex = 1#64 <;>
  simp only [h1, h2, h3, h4, h5, decide_true, decide_false, ↓reduceIte, and_true, and_false,
    Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false]

set_option maxRecDepth 100000 in
private theorem cniBodyIR_fails {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    {eq : Exp [.u64, .u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (heq : ∀ ρ, eq.failsP pool ρ = false) (E : E64Words)
    (tl th c th0 nl : Binary64) (be u : BitVec 64) (nh ln hn : Binary64) (ax : BitVec 64)
    (x : Binary64) (ax' n : BitVec 64) (y : Binary64) :
    (cniBodyIR nf acc eq E).failsP pool (.cons tl (.cons th (.cons c (.cons th0 (.cons nl
      (.cons be (.cons u (.cons nh (.cons ln (.cons hn (.cons ax (.cons x (.cons ax'
      (.cons n (.cons y .nil))))))))))))))) =
      pcBodyInFails nf E (cniAcFails pool acc eq y n) th tl := by
  unfold pcBodyInFails pcWid pdFl Mathri.Exp2.absF
  simp only [cniBodyIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pdEKIR_eval,
    pdEKIR_nf, ofBits_abs, Bool.false_or, Bool.or_false, pdMAIR_eval, pdMAIR_fails,
    cniAccIR_failsP pool hacc heq]

set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
theorem cniMagWIR_eval (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) (x : Binary64)
    (n : BitVec 64) :
    (cniMagWIR nf acc eq L E).evalP pool (.cons n (.cons x .nil)) =
      cniMagW nf L E (cniAcW pool acc eq) x n := by
  have hc := cnHLIR_evalP (nf := nf) pool L (Γ := [.u64, .u64, .f64]) x
    (.cons (absW x) (.cons n (.cons x .nil)))
  have ha : word64 x &&& 0x7fffffffffffffff#64 = absW x := rfl
  unfold cniMagWIR cniMagW
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · have htb : (word64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wTiny126).toNat := ht
    simp only [Exp.evalP, Env.get, decide_eq_true htb, decide_eq_true ht, ite_true]
  · have htb : ¬(word64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wTiny126).toNat := ht
    simp only [Exp.evalP, Env.get, decide_eq_false htb, decide_eq_false ht, Bool.false_eq_true,
      ite_false]
    by_cases h1 : n = 1#64
    · simp only [decide_eq_true h1, ite_true, cniOneIR_evalP]
    · simp only [decide_eq_false h1, Bool.false_eq_true, ite_false, cnThTlIR, Exp.evalP,
        Env.get, Env.pushT, List.reverseAux, ha, hc, pdTPIR_eval]
      rw [cniBodyIR_eval]
      unfold cnTl cnTh
      rw [← cnHLWord_cnHL]
      rfl

theorem cniMagWIR_fails {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    {eq : Exp [.u64, .u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (heq : ∀ ρ, eq.failsP pool ρ = false) (L : L64Words) (E : E64Words) (x : Binary64)
    (n : BitVec 64) :
    (cniMagWIR nf acc eq L E).failsP pool (.cons n (.cons x .nil)) =
      cniMagFails nf L E (cniAcFails pool acc eq) x n := by
  have hF : ∀ (Γ : List Ty) (ρ : Env (.u64 :: .f64 :: Γ)),
      (cnHLIR nf L (Γ := Γ)).failsP pool ρ = false :=
    fun _ ρ => Exp.failsP_of_hasFail pool _ (by cases nf <;> rfl) ρ
  have hO : ∀ ρ, cniOneIR.failsP pool ρ = false := fun ρ => Exp.failsP_of_hasFail pool _ rfl ρ
  have hc := cnHLIR_evalP (nf := nf) pool L (Γ := [.u64, .u64, .f64]) x
    (.cons (absW x) (.cons n (.cons x .nil)))
  have ha : word64 x &&& 0x7fffffffffffffff#64 = absW x := rfl
  unfold cniMagWIR cniMagFails
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · have htb : (word64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wTiny126).toNat := ht
    simp only [Exp.failsP, Exp.evalP, Env.get, decide_eq_true htb, decide_eq_true ht, ite_true,
      Bool.false_or, Bool.or_false, ite_self]
  · have htb : ¬(word64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wTiny126).toNat := ht
    simp only [Exp.failsP, Exp.evalP, Env.get, decide_eq_false htb, decide_eq_false ht,
      Bool.false_eq_true, ite_false, Bool.false_or]
    by_cases h1 : n = 1#64
    · simp only [decide_eq_true h1, ite_true, hO]
    · simp only [decide_eq_false h1, Bool.false_eq_true, ite_false, cnThTlIR, Exp.failsP,
        Exp.evalP, Env.get, Env.pushT, List.reverseAux, ha, hc, hF, pdTPIR_eval, pdTPIR_fails,
        ite_self, Bool.false_or, Bool.or_false]
      rw [cniBodyIR_fails pool hacc heq]
      unfold cnTl cnTh
      rw [← cnHLWord_cnHL]
      rfl

end

end Mathri.Compoundn
