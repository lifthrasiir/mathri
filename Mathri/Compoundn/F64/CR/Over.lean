/-
Whether `(1 + x)^n` reaches `2^1024`, exactly: the program `compoundn_over`, which the directed
modes of `compoundn_cr` call for the overflow flag when the interval version gives
`[MAX, +∞]` (`MathriEmit.dirOverflow`). On the words of `compoundn`'s core:

    compoundn_over(x, n):
        0  for |x| < 2^-126 and for n = 1
        th = the fast path's estimate of n·log2(1 + x);  1 from 1025 on, 0 below 1023
        else o = compoundn_over_word(x, X, T, q0, n)   (`cnOverIR`: the accurate path's estimate)
             o if o ≠ 2; else 1 for (1 + x)^n = 2^1024 (`T = 0`, `X^n = 2^1024`),
             and for x > 0 with x^n = 2^1024: 1 for n > 0, 0 for n < 0; else fail

It is right wherever it does not fail (`cnOver_eq`), and it does not fail where
`compoundn_cr` does not (`cnOver_nf`, on `pow_in_tmd`, and on `compoundn_over_tmd` for an odd
`n` above `2046` with `1 + x` a binary64).
-/
module

public import Mathri.Compoundn.Spec
public import Mathri.Compoundn.F64.CR.Core
public import Mathri.Compoundn.F64.CR.LinOver
import all Mathri.Compoundn.F64.CR.Acc
import all Mathri.Compoundn.F64.CR.Fn
import Mathri.Compoundn.F64.Core
import Mathri.Compoundn.F64.P0.Spec
import Mathri.Compoundn.F64.CR.NFTmd
import Mathri.Compoundn.F64.CR.TMD
import Mathri.Log1p.F64.P0.Red
import Mathri.Pow.F64.CR.Core
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Split
import Mathri.Pow.F64.IN.TMD
import Mathri.Rootn.F64.IN.PowEq
import Mathri.F64.Interval
import Mathri.F64.Sign
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.F64.Ovf
import Mathri.IR.LinNoFail
import Mathri.Compoundn.F64.CR.Spec

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow Mathri.Rootn Mathri.IR Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK)

variable {nf : Bool}

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- `B^n = 2^1024` by the exact check `eq`, on the word `bw` of `B`. -/
def eqG (eq : Exp [.u64, .u64, .u64, .u64] .u64) {Γ : List Ty} (bw n : Exp Γ .u64) :
    Exp Γ .u64 :=
  powEqCallIR eq bw n (.word 1#64) (.word 5120#64)

/-- The exact decision, on `[n, x]`, after the estimate `ov`. -/
def cnOverXBodyIR (ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) : Exp [.u64, .f64] .u64 :=
  cnXTQIR
  -- o: [q0, T, X, ax, x, n, x]
  (.note (.rem "o: 0 or 1 from the estimate of the accurate path, 2 if it cannot tell.") <|
   .let_ "o" (.call (ps := [.u64, .u64, .u64, .u64, .u64]) (params := ["n", "q0", "T", "X", "x"])
      "compoundn_over_word" .dontCare ov
    (.tcons (v# 5) (.tcons (.bits64 (v# 0)) (.tcons (.bits64 (v# 1)) (.tcons (.bits64 (v# 2))
      (.tcons (.bits64 (v# 4)) .tnil))))))
  -- [o, q0, T, X, ax, x, n, x]
  (.note (.rem "Undecided: decide exactly. (1 + x)^n = 2^1024 if T = 0 and X^n = 2^1024; for") <|
   .note (.rem "x > 0 with x^n = 2^1024, (1 + x)^n is above it for n > 0, below for n < 0.") <|
   .ite (.eq (v# 0) (.word 2#64))
    (.ite (.eq (.ite (.eq (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64)) (.word 0#64))
          (eqG eq (.bits64 (v# 3)) (v# 6)) (.word 0#64)) (.word 1#64))
      (.word 1#64)
      (.ite (.ult (.bits64 (v# 5)) (.word 0x8000000000000000#64))
        (.ite (.eq (eqG eq (.bits64 (v# 5)) (v# 6)) (.word 1#64))
          (.ite (.ult (v# 6) (.word 0x8000000000000000#64)) (.word 1#64) (.word 0#64))
          (.fail (.tcons (v# 5) (.tcons (.cvt64 (v# 6)) .tnil))))
        (.fail (.tcons (v# 5) (.tcons (.cvt64 (v# 6)) .tnil)))))
    (v# 0)))

/-- **`compoundn_over`**, on `[n, x]`. -/
def cnOverMagIR (nf : Bool) (L : L64Words) (ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) : Exp [.u64, .f64] .u64 :=
  .note (.rem "Whether (1 + x)^n reaches 2^1024. It does not for |x| < 2^-126, nor for n = 1.") <|
  .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
      (.word (BitVec.ofNat 64 wTiny126)))
    (.word 0#64)
    (.ite (.eq (v# 0) (.word 1#64)) (.word 0#64)
      (cnThTlIR nf L
        (.note (.rem "th is n*log2(1 + x) nearly: yes from 1025 on, no below 1023, else look") <|
         .note (.rem "closer.") <|
         .ite (.lt64 (v# 1) (.f64 w1025))
          (.ite (.lt64 (v# 1) (.f64 w1023)) (.word 0#64)
            (.call (ps := [.f64, .u64]) (params := ["x", "n"]) "compoundn_over_exact" .cold
              (cnOverXBodyIR ov eq)
              (.tcons (v# 14) (.tcons (v# 13) .tnil))))
          (.word 1#64))))

/-- A certified `compoundn_over`, on `[n, x]`: right where it does not fail, and it does not
fail on these inputs. -/
structure CertifiedCompoundnOver where
  prog : Exp [.u64, .f64] .u64
  sound : ∀ x n, CompoundnDom64 x n →
    prog.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) = false →
    prog.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      if (2 : ℝ) ^ (1024 : ℤ) ≤ (1 + val x) ^ n.toInt then 1#64 else 0#64
  noFail : ∀ x n, CompoundnDom64 x n →
    (n.toInt = 1 ∨ CnFarN (val x) n.toInt ∨ |val x| < 1 / 2 ^ 126 ∨
      CnTmdN x n.toInt) →
    prog.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) = false

/-- The program the printer takes for `compoundn_over` and its parts; only the functions it calls
are printed (`MathriEmit.withDir`). -/
def CertifiedCompoundnOver.fn (c : CertifiedCompoundnOver) : Fn2ND :=
  ⟨"mathri_compoundn_over_stub", .ofBits64 (.call (ps := [.f64, .u64]) (params := ["x", "n"]) "compoundn_over" .cold
    c.prog (.tcons (v# 1) (.tcons (v# 0) .tnil)))⟩

/-! ## The models -/

section
variable (pool : Nat → Binary32)

/-- The estimate's word program on `x`, `n`. -/
noncomputable def cnOvF (ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64) (x : Binary64)
    (n : BitVec 64) : BitVec 64 :=
  cncAccF pool ov x n

/-- `B^n = 2^1024` on the words. -/
def eqGW (eq : Exp [.u64, .u64, .u64, .u64] .u64) (bw n : BitVec 64) : Bool :=
  decide (eq.evalP pool (.cons bw (.cons n (.cons 1#64 (.cons 5120#64 .nil)))) = 1#64)

/-- Whether `(1 + x)^n = 2^1024` is seen (`T = 0`). -/
noncomputable def cnOvEx (eq : Exp [.u64, .u64, .u64, .u64] .u64) (x : Binary64)
    (n : BitVec 64) : Bool :=
  decide ((word64 (Mathri.Log1p.log1pT x).2 &&& 0x7fffffffffffffff#64) = 0#64) &&
    eqGW pool eq (word64 (Mathri.Log1p.log1pT x).1) n

/-- Whether `x > 0` and `x^n = 2^1024`. -/
def cnOvSide (eq : Exp [.u64, .u64, .u64, .u64] .u64) (x : Binary64) (n : BitVec 64) : Bool :=
  decide ((word64 x).toNat < (0x8000000000000000#64).toNat) && eqGW pool eq (word64 x) n

/-- The exact decision's word. -/
noncomputable def cnOvXW (ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (x : Binary64) (n : BitVec 64) : BitVec 64 :=
  if decide (cnOvF pool ov x n = 2#64) then
    (if cnOvEx pool eq x n then 1#64
    else if cnOvSide pool eq x n then
      (if decide (n.toNat < (0x8000000000000000#64).toNat) then 1#64 else 0#64)
    else 0#64)
  else cnOvF pool ov x n

/-- Where the exact decision fails. -/
noncomputable def cnOvXFails (ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (x : Binary64) (n : BitVec 64) : Bool :=
  decide (cnOvF pool ov x n = 2#64) && !cnOvEx pool eq x n && !cnOvSide pool eq x n

/-- **`compoundn_over`'s word**. -/
noncomputable def cnOvW (nf : Bool) (L : L64Words) (ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (x : Binary64) (n : BitVec 64) : BitVec 64 :=
  if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126) then 0#64
  else if decide (n = 1#64) then 0#64
  else if decide (cnTh nf L x (cvt64F n) (pnNl n) < d64 w1025) then
    (if decide (cnTh nf L x (cvt64F n) (pnNl n) < d64 w1023) then 0#64
    else cnOvXW pool ov eq x n)
  else 1#64

/-- Where `compoundn_over` fails. -/
noncomputable def cnOvFails (nf : Bool) (L : L64Words)
    (ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64) (eq : Exp [.u64, .u64, .u64, .u64] .u64)
    (x : Binary64) (n : BitVec 64) : Bool :=
  if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126) then false
  else if decide (n = 1#64) then false
  else if decide (cnTh nf L x (cvt64F n) (pnNl n) < d64 w1025) then
    (if decide (cnTh nf L x (cvt64F n) (pnNl n) < d64 w1023) then false
    else cnOvXFails pool ov eq x n)
  else false

/-! ## The programs compute the models -/

set_option maxRecDepth 100000 in
private theorem cnOverX_eval (ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (x : Binary64) (n : BitVec 64) :
    (cnOverXBodyIR ov eq).evalP pool (.cons n (.cons x .nil)) = cnOvXW pool ov eq x n := by
  have hL := Mathri.Log1p.log1pTIR_eval (Γ := [.u64, .f64]) pool x (.cons n (.cons x .nil))
  have hL' : (Mathri.Log1p.log1pTIR (Γ := [.u64, .f64])).evalP pool
      (.cons (word64 x &&& 0x7fffffffffffffff#64)
      (.cons x (.cons n (.cons x .nil)))) =
      ((Mathri.Log1p.log1pT x).1, (Mathri.Log1p.log1pT x).2, ()) := by
    rw [show word64 x &&& 0x7fffffffffffffff#64 = absW x from rfl]; exact hL
  simp only [cnOverXBodyIR, cnXTQIR, eqG, Exp.evalP, Env.get, hL', Env.pushT, List.reverseAux,
    powEqCallIR]
  have hw : ∀ y : Binary64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) = word64 y :=
    fun _ => rfl
  have h2 : (ExecFloat.Binary.ofNatBits 4611686018427387904 : Binary64) =
      d64 0x4000000000000000 := rfl
  have hq : ∀ X : Binary64, d64 0x4000000000000000 /
      (ExecFloat.Binary.ofNatBits (word64 X &&& 4503599627370495#64 |||
        4607182418800017408#64).toNat : Binary64) = cnQ0 X := fun _ => rfl
  simp only [hw, h2, hq]
  have hc : ov.evalP pool (.cons (word64 x) (.cons (word64 (Mathri.Log1p.log1pT x).1)
      (.cons (word64 (Mathri.Log1p.log1pT x).2) (.cons (word64 (cnQ0 (Mathri.Log1p.log1pT x).1))
      (.cons n .nil))))) = cnOvF pool ov x n := rfl
  simp only [hc]
  unfold cnOvXW cnOvEx cnOvSide eqGW
  generalize cnOvF pool ov x n = o
  generalize eq.evalP pool (.cons (word64 (Mathri.Log1p.log1pT x).1) (.cons n
    (.cons 1#64 (.cons 5120#64 .nil)))) = eX
  generalize eq.evalP pool (.cons (word64 x) (.cons n (.cons 1#64 (.cons 5120#64 .nil)))) = ex
  by_cases h1 : o = 2#64 <;>
  by_cases h2 : word64 (Mathri.Log1p.log1pT x).2 &&& 9223372036854775807#64 = 0#64 <;>
  by_cases h3 : eX = 1#64 <;>
  by_cases h4 : (word64 x).toNat < (9223372036854775808#64).toNat <;>
  by_cases h5 : ex = 1#64 <;>
  simp only [h1, h2, h3, h4, h5, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    Bool.and_true, Bool.and_false, Bool.and_self] <;> rfl

set_option maxRecDepth 100000 in
private theorem cnOverX_fails {ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    {eq : Exp [.u64, .u64, .u64, .u64] .u64} (hov : ∀ ρ, ov.failsP pool ρ = false)
    (heq : ∀ ρ, eq.failsP pool ρ = false) (x : Binary64) (n : BitVec 64) :
    (cnOverXBodyIR ov eq).failsP pool (.cons n (.cons x .nil)) = cnOvXFails pool ov eq x n := by
  have hL := Mathri.Log1p.log1pTIR_eval (Γ := [.u64, .f64]) pool x (.cons n (.cons x .nil))
  have hL' : (Mathri.Log1p.log1pTIR (Γ := [.u64, .f64])).evalP pool
      (.cons (word64 x &&& 0x7fffffffffffffff#64)
      (.cons x (.cons n (.cons x .nil)))) =
      ((Mathri.Log1p.log1pT x).1, (Mathri.Log1p.log1pT x).2, ()) := by
    rw [show word64 x &&& 0x7fffffffffffffff#64 = absW x from rfl]; exact hL
  have hF : (Mathri.Log1p.log1pTIR (Γ := [.u64, .f64])).failsP pool
      (.cons (word64 x &&& 0x7fffffffffffffff#64) (.cons x (.cons n (.cons x .nil)))) = false :=
    Exp.failsP_of_hasFail pool _ rfl _
  have hw : ∀ y : Binary64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) = word64 y :=
    fun _ => rfl
  have h2 : (ExecFloat.Binary.ofNatBits 4611686018427387904 : Binary64) =
      d64 0x4000000000000000 := rfl
  have hq : ∀ X : Binary64, d64 0x4000000000000000 /
      (ExecFloat.Binary.ofNatBits (word64 X &&& 4503599627370495#64 |||
        4607182418800017408#64).toNat : Binary64) = cnQ0 X := fun _ => rfl
  have hc : ov.evalP pool (.cons (word64 x) (.cons (word64 (Mathri.Log1p.log1pT x).1)
      (.cons (word64 (Mathri.Log1p.log1pT x).2) (.cons (word64 (cnQ0 (Mathri.Log1p.log1pT x).1))
      (.cons n .nil))))) = cnOvF pool ov x n := rfl
  simp only [cnOverXBodyIR, cnXTQIR, eqG, Exp.failsP, Exp.evalP, Env.get, hL', hF, hov, heq,
    Env.pushT, List.reverseAux, powEqCallIR, Bool.false_or, Bool.or_false, ite_self, hw, h2, hq,
    hc]
  unfold cnOvXFails cnOvEx cnOvSide eqGW
  generalize cnOvF pool ov x n = o
  generalize eq.evalP pool (.cons (word64 (Mathri.Log1p.log1pT x).1) (.cons n
    (.cons 1#64 (.cons 5120#64 .nil)))) = eX
  generalize eq.evalP pool (.cons (word64 x) (.cons n (.cons 1#64 (.cons 5120#64 .nil)))) = ex
  by_cases h1 : o = 2#64 <;>
  by_cases h2 : word64 (Mathri.Log1p.log1pT x).2 &&& 9223372036854775807#64 = 0#64 <;>
  by_cases h3 : eX = 1#64 <;>
  by_cases h4 : (word64 x).toNat < (9223372036854775808#64).toNat <;>
  by_cases h5 : ex = 1#64 <;>
  simp only [h1, h2, h3, h4, h5, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    Bool.and_true, Bool.and_false, Bool.and_self, Bool.not_true, Bool.not_false] <;> rfl

set_option maxRecDepth 100000 in
theorem cnOverMagIR_eval (L : L64Words) (ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (x : Binary64) (n : BitVec 64) :
    (cnOverMagIR nf L ov eq).evalP pool (.cons n (.cons x .nil)) = cnOvW pool nf L ov eq x n := by
  have hc := cnHLIR_evalP (nf := nf) pool L (Γ := [.u64, .u64, .f64]) x
    (.cons (absW x) (.cons n (.cons x .nil)))
  have ha : word64 x &&& 0x7fffffffffffffff#64 = absW x := rfl
  unfold cnOverMagIR cnOvW
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · have htb : (word64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wTiny126).toNat := ht
    simp only [Exp.evalP, Env.get, decide_eq_true htb, decide_eq_true ht, ite_true]
  · have htb : ¬(word64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wTiny126).toNat := ht
    simp only [Exp.evalP, Env.get, decide_eq_false htb, decide_eq_false ht, Bool.false_eq_true,
      ite_false]
    by_cases h1 : n = 1#64
    · simp only [decide_eq_true h1, ite_true]
    · simp only [decide_eq_false h1, Bool.false_eq_true, ite_false, cnThTlIR, Exp.evalP,
        Env.get, Env.pushT, List.reverseAux, ha, hc, pdTPIR_eval]
      rw [cnOverX_eval]
      unfold cnTh
      rw [← cnHLWord_cnHL]
      rfl

set_option maxRecDepth 100000 in
theorem cnOverMagIR_fails {ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    {eq : Exp [.u64, .u64, .u64, .u64] .u64} (hov : ∀ ρ, ov.failsP pool ρ = false)
    (heq : ∀ ρ, eq.failsP pool ρ = false) (L : L64Words) (x : Binary64) (n : BitVec 64) :
    (cnOverMagIR nf L ov eq).failsP pool (.cons n (.cons x .nil)) =
      cnOvFails pool nf L ov eq x n := by
  have hF : ∀ (Γ : List Ty) (ρ : Env (.u64 :: .f64 :: Γ)),
      (cnHLIR nf L (Γ := Γ)).failsP pool ρ = false :=
    fun _ ρ => Exp.failsP_of_hasFail pool _ (by cases nf <;> rfl) ρ
  have hc := cnHLIR_evalP (nf := nf) pool L (Γ := [.u64, .u64, .f64]) x
    (.cons (absW x) (.cons n (.cons x .nil)))
  have ha : word64 x &&& 0x7fffffffffffffff#64 = absW x := rfl
  unfold cnOverMagIR cnOvFails
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · have htb : (word64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wTiny126).toNat := ht
    simp only [Exp.failsP, Exp.evalP, Env.get, decide_eq_true htb, decide_eq_true ht, ite_true,
      Bool.false_or]
  · have htb : ¬(word64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wTiny126).toNat := ht
    simp only [Exp.failsP, Exp.evalP, Env.get, decide_eq_false htb, decide_eq_false ht,
      Bool.false_eq_true, ite_false]
    by_cases h1 : n = 1#64
    · simp only [decide_eq_true h1, ite_true, Bool.false_or]
    · simp only [decide_eq_false h1, Bool.false_eq_true, ite_false, cnThTlIR, Exp.failsP,
        Exp.evalP, Env.get, Env.pushT, List.reverseAux, ha, hc, hF, pdTPIR_eval, pdTPIR_fails,
        ite_self, Bool.false_or, Bool.or_false]
      rw [cnOverX_fails pool hov heq]
      unfold cnTh
      rw [← cnHLWord_cnHL]
      rfl

/-! ## The estimate -/

/-- What the decision needs of the estimate's word program. -/
def CnOvOK (ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64) : Prop :=
  ∀ (x : Binary64) (n : BitVec 64), CnPre x n → 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
    (cnOvF pool ov x n = 1#64 ∧ (2 : ℝ) ^ (1024 : ℤ) ≤ (1 + val x) ^ n.toInt) ∨
    (cnOvF pool ov x n = 0#64 ∧ (1 + val x) ^ n.toInt < (2 : ℝ) ^ (1024 : ℤ)) ∨
    (cnOvF pool ov x n = 2#64 ∧
      |(1 + val x) ^ n.toInt - (2 : ℝ) ^ (1024 : ℤ)| < (1 + val x) ^ n.toInt / 2 ^ 248)

end

/-- The estimate `(2^256 + R)·2^(IE - 2304)` within `64` units, against `2^1024`. -/
private theorem over_dec {r : ℝ} {R IE : ℕ} (hR : R < 2 ^ 256)
    (h : |r - (2 ^ 256 + R : ℕ) * (2 : ℝ) ^ ((IE : ℤ) - 2304)| <
      64 * (2 : ℝ) ^ ((IE : ℤ) - 2304)) :
    (gOverW R IE = 1 ∧ (2 : ℝ) ^ (1024 : ℤ) ≤ r) ∨
    (gOverW R IE = 0 ∧ r < (2 : ℝ) ^ (1024 : ℤ)) ∨
    (gOverW R IE = 2 ∧ |r - (2 : ℝ) ^ (1024 : ℤ)| < r / 2 ^ 248) := by
  set c := (2 : ℝ) ^ ((IE : ℤ) - 2304) with hc
  have hc0 : 0 < c := two_zpow_pos _
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hsum : ((2 ^ 256 + R : ℕ) : ℝ) = 2 ^ 256 + (R : ℝ) := by push_cast; ring
  rw [hsum] at h1 h2
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hR1 : (R : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hR.le
  -- `2^1024` in units of `c`, for `IE = 3072` and `3071`
  have h72 : IE = 3072 → (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 256 * c := by
    intro e
    rw [hc, e, ← zpow_natCast (2 : ℝ) 256, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
  have h71 : IE = 3071 → (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 257 * c := by
    intro e
    rw [hc, e, ← zpow_natCast (2 : ℝ) 257, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
  -- within `2^-248` of `2^1024`
  have near : ∀ G : ℝ, |r - G| < 200 * c → 200 * 2 ^ 248 * c ≤ r → |r - G| < r / 2 ^ 248 := by
    intro G hG hr
    refine lt_of_lt_of_le hG ?_
    rw [le_div_iff₀ (by positivity)]
    have e : (200 : ℝ) * c * 2 ^ 248 = (200 * 2 ^ 248) * c := by ring
    rw [e]
    exact hr
  unfold gOverW
  by_cases h3 : IE < 3072
  · rw [ite_eq_left h3]
    by_cases h4 : 3071 ≤ IE ∧ 2 ^ 256 - 64 ≤ R
    · rw [ite_eq_left h4]
      have e : IE = 3071 := by omega
      have hR2 : (2 : ℝ) ^ 256 - 64 ≤ R := by
        have h5 : 2 ^ 256 ≤ R + 64 := by omega
        have h6 : (2 : ℝ) ^ 256 ≤ R + 64 := by exact_mod_cast h5
        linarith only [h6]
      have hlo : (2 ^ 257 - 128) * c ≤ (2 ^ 256 + R - 64) * c :=
        mul_le_mul_of_nonneg_right (by
          have : (2 : ℝ) ^ 257 = 2 * 2 ^ 256 := by norm_num
          linarith only [hR2, this]) hc0.le
      have hhi : (2 ^ 256 + R + 64) * c ≤ (2 ^ 257 + 64) * c :=
        mul_le_mul_of_nonneg_right (by
          have : (2 : ℝ) ^ 257 = 2 * 2 ^ 256 := by norm_num
          linarith only [hR1, this]) hc0.le
      have hrl : (2 ^ 257 - 128) * c < r := by linarith only [hlo, h1]
      have hru : r < (2 ^ 257 + 64) * c := by linarith only [hhi, h2]
      refine Or.inr (Or.inr ⟨rfl, near _ ?_ ?_⟩)
      · rw [h71 e, abs_lt]; constructor <;> linarith only [hrl, hru, hc0]
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hc0.le) hrl.le
        norm_num
    · rw [ite_eq_right h4]
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rcases Nat.lt_or_ge IE 3071 with e | e
      · have hce : c ≤ (2 : ℝ) ^ (766 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hlt : r < (2 ^ 256 + 2 ^ 256 + 64) * c := by
          have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ 256 + R + 64 ≤
            2 ^ 256 + 2 ^ 256 + 64 by linarith only [hR1]) hc0.le
          linarith only [this, h2]
        refine lt_of_lt_of_le hlt (le_trans (mul_le_mul_of_nonneg_left hce (by positivity)) ?_)
        rw [show (1024 : ℤ) = 258 + 766 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le
      · have e' : IE = 3071 := by omega
        have h5 : R + 64 < 2 ^ 256 := by omega
        have h6 : (R : ℝ) + 64 ≤ 2 ^ 256 := by exact_mod_cast h5.le
        have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ 256 + R + 64 ≤ 2 ^ 257 by
          have : (2 : ℝ) ^ 257 = 2 * 2 ^ 256 := by norm_num
          linarith only [h6, this]) hc0.le
        rw [h71 e']
        linarith only [this, h2]
  · rw [ite_eq_right h3]
    by_cases h4 : IE = 3072 ∧ R < 64
    · rw [ite_eq_left h4]
      have hR2 : (R : ℝ) ≤ 64 := by exact_mod_cast h4.2.le
      have m1 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ 256 - 64 ≤ 2 ^ 256 + R - 64 by
        linarith only [hR0]) hc0.le
      have m2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ 256 + R + 64 ≤ 2 ^ 256 + 128 by
        linarith only [hR2]) hc0.le
      have hrl : (2 ^ 256 - 64) * c < r := by linarith only [m1, h1]
      have hru : r < (2 ^ 256 + 128) * c := by linarith only [m2, h2]
      refine Or.inr (Or.inr ⟨rfl, near _ ?_ ?_⟩)
      · rw [h72 h4.1, abs_lt]; constructor <;> linarith only [hrl, hru, hc0]
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hc0.le) hrl.le
        norm_num
    · rw [ite_eq_right h4]
      refine Or.inl ⟨rfl, ?_⟩
      rcases Nat.lt_or_ge 3072 IE with e | e
      · have hce : (2 : ℝ) ^ (769 : ℤ) ≤ c := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hlt : (2 ^ 256 - 64) * c < r := by
          have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ 256 - 64 ≤ 2 ^ 256 + R - 64 by
            linarith only [hR0]) hc0.le
          linarith only [this, h1]
        refine le_trans (le_trans ?_ (mul_le_mul_of_nonneg_left hce (by norm_num))) hlt.le
        rw [show (1024 : ℤ) = 255 + 769 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le
      · have e' : IE = 3072 := by omega
        have h5 : 64 ≤ R := by omega
        have h6 : (64 : ℝ) ≤ R := by exact_mod_cast h5
        have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ 256 ≤ 2 ^ 256 + R - 64 by
          linarith only [h6]) hc0.le
        rw [h72 e']
        linarith only [this, h1]

/-- **`compoundn_over_word` decides or says it cannot.** -/
theorem cnOverIR_ok (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) : CnOvOK pool (cnOverIR D _) := by
  intro x n hp hx52
  have hx := hp.1
  have h1 := hp.2.1
  have hw := cn_words (x := x) hx h1
  have hP := cn_log_pre hI hDL hRn hx h1 hx52
  have h := cnOverIR_eval (pool := pool) (D := D) (hL := hLin) (hD := hD)
    (hI := hI) (hDL := hDL) (hRn := hRn)
    (Γ := [.u64, .u64, .u64, .u64, .u64])
    (ρ := .cons (word64 x) (.cons (word64 (Mathri.Log1p.log1pT x).1)
      (.cons (word64 (Mathri.Log1p.log1pT x).2)
      (.cons (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)) (.cons n .nil)))))
    (h0 := Lin.word_cons_zero _ _) (h1 := by rw [Lin.word_cons_succ, Lin.word_cons_zero])
    (h2 := by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (h3 := by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (h4 := by
      rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ,
        Lin.word_cons_zero])
    (hp := hp) (hw := hw) (hP := hP)
  have hn := cn_near hI hDL hD hRn hp hw
  have hd := over_dec hn.1 hn.2
  have e : cnOvF pool (cnOverIR D _) x n =
      (cnOverIR D [.u64, .u64, .u64, .u64, .u64]).evalP pool
        (.cons (word64 x) (.cons (word64 (Mathri.Log1p.log1pT x).1)
          (.cons (word64 (Mathri.Log1p.log1pT x).2)
          (.cons (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)) (.cons n .nil))))) := rfl
  rw [e, h]
  rcases hd with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨congrArg ow a, b⟩
  · exact Or.inr (Or.inl ⟨congrArg ow a, b⟩)
  · exact Or.inr (Or.inr ⟨congrArg ow a, b⟩)

/-- The estimate's word program never fails. -/
theorem cnOverIR_nf (pool : ℕ → Binary32) (D : PAccData) (ρ : Env [.u64, .u64, .u64, .u64, .u64]) :
    (cnOverIR D [.u64, .u64, .u64, .u64, .u64]).failsP pool ρ = false := by
  unfold cnOverIR
  exact Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

/-! ## The decision is right -/

/-- The exact check against `2^1024`. -/
theorem eqGW_iff (pool : ℕ → Binary32) {B : Binary64} (hB : Fin64 B) (hpos : 0 < val B)
    {n : BitVec 64} (hn : n ≠ 0) :
    eqGW pool (powEqIR _) (word64 B) n = true ↔ val B ^ n.toInt = (2 : ℝ) ^ (1024 : ℤ) := by
  have hw : (word64 B).toNat = ExecFloat.Binary.toNatBits B := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 B)]
  have hs : ExecFloat.Binary.toNatBits B < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign B hB).2.1 (not_lt.1 hc)
    linarith only [this, hpos]
  have hz : ExecFloat.Binary.toNatBits B ≠ 0 := by
    intro e
    have := (val_word_sign B hB).2.2.2 (by omega)
    linarith only [this, hpos]
  have hn' : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hev := powEqIR_eval (Γ := [.u64, .u64, .u64, .u64]) pool
    (.cons (word64 B) (.cons n (.cons 1#64 (.cons 5120#64 .nil))))
    (Lin.word_cons_zero _ _) (by rw [Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [hw]; exact hs) (by rw [hw]; exact hz) (by decide) (by decide) (by decide) (by decide)
  unfold eqGW
  rw [hev, hw, decide_eq_true_iff]
  have := powEqM_spec (gM := 1) hB hpos hn' (by norm_num) (by norm_num) 1024
  rw [Nat.cast_one, one_mul] at this
  rw [← this, show (1#64).toNat = 1 from rfl,
    show (((5120#64).toNat : ℤ) - 4096) = 1024 from rfl]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- `compoundn_over`'s word for `R = (1 + x)^n`. -/
private noncomputable def ovWord (x : Binary64) (n : BitVec 64) : BitVec 64 :=
  if (2 : ℝ) ^ (1024 : ℤ) ≤ (1 + val x) ^ n.toInt then 1#64 else 0#64

private theorem ovWord_one {x : Binary64} {n : BitVec 64}
    (h : (2 : ℝ) ^ (1024 : ℤ) ≤ (1 + val x) ^ n.toInt) : ovWord x n = 1#64 := by
  unfold ovWord; rw [ite_eq_left h]

private theorem ovWord_zero {x : Binary64} {n : BitVec 64}
    (h : (1 + val x) ^ n.toInt < (2 : ℝ) ^ (1024 : ℤ)) : ovWord x n = 0#64 := by
  unfold ovWord; rw [ite_eq_right (not_le.2 h)]

/-- The exact decision is right where it does not fail. -/
private theorem cnOvX_eq (pool : ℕ → Binary32) {ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    (hov : CnOvOK pool ov) {x : Binary64} {n : BitVec 64} (hp : CnPre x n)
    (hx52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hf : cnOvXFails pool ov (powEqIR _) x n = false) :
    cnOvXW pool ov (powEqIR _) x n = ovWord x n := by
  have hx := hp.1
  have h1 := hp.2.1
  have hn := hp.2.2.2.1
  obtain ⟨fX, fT, hsum, hXlo⟩ := xt_spec hx h1 hx52
  have hXpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by positivity) hXlo
  unfold cnOvXW
  unfold cnOvXFails at hf
  rcases hov x n hp hx52 with ⟨ho, h⟩ | ⟨ho, h⟩ | ⟨ho, -⟩
  · rw [ho, ite_eq_right (by decide), ovWord_one h]
  · rw [ho, ite_eq_right (by decide), ovWord_zero h]
  rw [ho] at hf ⊢
  rw [ite_eq_left (by decide)]
  by_cases hE : cnOvEx pool (powEqIR _) x n = true
  · rw [ite_eq_left hE]
    unfold cnOvEx at hE
    rw [Bool.and_eq_true, decide_eq_true_eq] at hE
    have hG := (eqGW_iff pool fX hXpos hn).1 hE.2
    have hT0 : val (Mathri.Log1p.log1pT x).2 = 0 := by
      have hu : (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2) % 2 ^ 63 = 0 := by
        have h2 := congrArg BitVec.toNat hE.1
        rw [ax_toNatD] at h2
        exact h2
      exact (val_word_sign _ fT).2.2.2 hu
    rw [hT0, add_zero] at hsum
    rw [hsum] at hG
    exact (ovWord_one hG.ge).symm
  rw [ite_eq_right hE]
  rw [Bool.not_eq_true] at hE
  rw [hE, Bool.not_false, Bool.and_true, decide_eq_true (rfl : (2#64 : BitVec 64) = 2#64),
    Bool.true_and, Bool.not_eq_false'] at hf
  rw [ite_eq_left hf]
  unfold cnOvSide at hf
  rw [Bool.and_eq_true, decide_eq_true_eq] at hf
  have hw : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have h8 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have hxpos : 0 < val x := by
    have h2 := hf.1
    rw [hw, h8] at h2
    have h0 : 0 ≤ val x := by
      rw [val_eq_wordVal hx h2]
      exact le_trans (by unfold wordVal; simp) (wordVal_le (Nat.zero_le _))
    refine lt_of_le_of_ne h0 fun e => ?_
    have h3 := hp.2.2.1
    rw [← e, abs_zero] at h3
    exact absurd h3 (not_le.2 (by positivity))
  have hG := (eqGW_iff pool hx hxpos hn).1 hf.2
  have hn0 : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hside := cn_side hxpos hn0
  have hsgn : n.toNat < (0x8000000000000000#64).toNat ↔ 0 < n.toInt := by
    have := n.isLt
    rw [h8]
    rw [BitVec.toInt_eq_toNat_cond] at hn0 ⊢
    split_ifs at hn0 ⊢ <;> omega
  by_cases hs : n.toNat < (0x8000000000000000#64).toNat
  · rw [ite_eq_left (decide_eq_true hs), ovWord_one]
    rw [← hG]; exact (hside.1 (hsgn.1 hs)).le
  · rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hs), ovWord_zero]
    rw [← hG]
    exact hside.2 (lt_of_le_of_ne (not_lt.1 fun h => hs (hsgn.2 h)) hn0)

/-- The fast path's estimate `th` of `n·log2(1 + x)`. -/
private theorem cnTh_crude {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} {n : BitVec 64}
    (hx : Fin64 x) (h1 : -1 < val x)
    (ht : ¬ (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126) :
    Fin64 (cnTh nf L x (cvt64F n) (pnNl n)) ∧
      |(n.toInt : ℝ) * Real.logb 2 (1 + val x) - val (cnTh nf L x (cvt64F n) (pnNl n))| ≤
        1 / 2 ^ 40 * |val (cnTh nf L x (cvt64F n) (pnNl n))| + 1 / 2 ^ 90 := by
  have htiny : ¬ (absW x).toNat < wTiny := by
    have h2 : (absW x).toNat = (word64 x &&& 0x7fffffffffffffff#64).toNat := rfl
    have h3 : wTiny < wTiny126 := by unfold wTiny wTiny126; norm_num
    omega
  have hP := Mathri.Compoundn.cnHL_pair hL nf hx h1 htiny
  obtain ⟨fh, fl, hs, hnl, hrel, hnh⟩ := pn_split n
  obtain ⟨fth, hcr⟩ := gcrude hP fh fl (by rw [abs_le] at hnh ⊢; exact hnh) hnl hrel
  rw [hs, Mathri.Log2p1.log2p1R] at hcr
  exact ⟨fth, hcr⟩

/-- `|n·log2(1 + x)| ≤ 1100` where the estimate is between the thresholds. -/
private theorem cnPre_of_th {X th : ℝ} (hcr : |X - th| ≤ 1 / 2 ^ 40 * |th| + 1 / 2 ^ 90)
    (a : 1023 ≤ th) (b : th ≤ 1025) : |X| ≤ 1100 := by
  have h3 : |th| ≤ 1025 := abs_le.2 ⟨by linarith only [a], b⟩
  obtain ⟨h5, h6⟩ := abs_le.1 hcr
  have h7 : (1 : ℝ) / 2 ^ 90 ≤ 1 := by norm_num
  have h4 : 1 / 2 ^ 40 * |th| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 40)
    have h8 : (1 : ℝ) / 2 ^ 40 * 1025 ≤ 1 := by norm_num
    linarith only [this, h8]
  rw [abs_le]; constructor <;> linarith only [a, b, h4, h5, h6, h7]

/-- **`compoundn_over` is right** where it does not fail. -/
theorem cnOver_eq (pool : ℕ → Binary32) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64} (hov : CnOvOK pool ov) {x : Binary64}
    {n : BitVec 64} (hd : CompoundnDom64 x n)
    (hf : cnOvFails pool nf L ov (powEqIR _) x n = false) :
    cnOvW pool nf L ov (powEqIR _) x n =
      if (2 : ℝ) ^ (1024 : ℤ) ≤ (1 + val x) ^ n.toInt then 1#64 else 0#64 := by
  change _ = ovWord x n
  obtain ⟨hx, h1, hx0, hn⟩ := hd
  have hx1 : 0 < 1 + val x := by linarith only [h1]
  have er : (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (1 + val x)) = (1 + val x) ^ n.toInt := by
    rw [← pd_rpow hx1, Real.rpow_intCast]
  have below : (n.toInt : ℝ) * Real.logb 2 (1 + val x) < 1024 → ovWord x n = 0#64 := by
    intro h
    refine ovWord_zero ?_
    rw [← er, ← Real.rpow_intCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by exact_mod_cast h)
  have above : 1024 ≤ (n.toInt : ℝ) * Real.logb 2 (1 + val x) → ovWord x n = 1#64 := by
    intro h
    refine ovWord_one ?_
    rw [← er, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast h)
  unfold cnOvW
  unfold cnOvFails at hf
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · rw [ite_eq_left (decide_eq_true ht), below]
    have hxs := small_of_word hx ht
    have hNat : |(n.toInt : ℝ)| ≤ 2 ^ 63 := by
      have a := BitVec.toInt_lt (x := n)
      have b := BitVec.le_toInt n
      have : |n.toInt| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> norm_num at * <;> omega
      rw [← Int.cast_abs]; exact_mod_cast this
    have hlg := Mathri.Real.abs_logb2_one_add_le (w := val x) (hxs.le.trans (by norm_num))
    have h2 := mul_le_mul hNat (hlg.trans (mul_le_mul_of_nonneg_left hxs.le (by norm_num)))
      (abs_nonneg _) (by positivity)
    have h3 : (2 : ℝ) ^ 63 * (1449 / 1000 * (1 / 2 ^ 126)) < 1024 := by norm_num
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [abs_mul]
    exact lt_of_le_of_lt h2 h3
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact ht)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact ht)] at hf
  by_cases hn1 : n = 1#64
  · rw [ite_eq_left (decide_eq_true hn1), ovWord_zero]
    have e1 : n.toInt = 1 := by rw [hn1]; rfl
    rw [e1, zpow_one]
    have a := abs_val_le_max hx
    rw [posMax_eq] at a
    have b : (9007199254740991 : ℝ) * 2 ^ (971 : ℤ) + 1 < 2 ^ (1024 : ℤ) := by norm_num
    linarith only [le_abs_self (val x), a, b]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hn1)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hn1)] at hf
  obtain ⟨fth, hcr⟩ := cnTh_crude (nf := nf) (n := n) hL hx h1 ht
  obtain ⟨⟨fa, va⟩, -, -, ⟨fd, vd⟩⟩ := pcConst_spec
  set th := cnTh nf L x (cvt64F n) (pnNl n) with hth
  obtain ⟨h5, h6⟩ := abs_le.1 hcr
  by_cases c1 : val th < 1025
  swap
  · have e1 : ¬ decide (th < d64 w1025) = true := by rw [lt_dec fth fa, va]; exact c1
    rw [ite_eq_right e1, above]
    have c1' := not_lt.1 c1
    rw [abs_of_nonneg (le_trans (by norm_num) c1')] at h5
    linarith only [h5, c1']
  have e1 := (lt_dec fth fa).2 (by rw [va]; exact c1)
  rw [ite_eq_left e1] at hf ⊢
  by_cases c4 : val th < 1023
  · have e4 := (lt_dec fth fd).2 (by rw [vd]; exact c4)
    rw [ite_eq_left e4, below]
    rcases le_total 0 (val th) with s | s
    · rw [abs_of_nonneg s] at h6
      linarith only [h6, c4]
    · rw [abs_of_nonpos s] at h6
      linarith only [h6, s]
  have e4 : ¬ decide (th < d64 w1023) = true := by rw [lt_dec fth fd, vd]; exact c4
  rw [ite_eq_right e4] at hf ⊢
  obtain ⟨hbig, hx52⟩ := big_of_word hx ht
  exact cnOvX_eq pool hov ⟨hx, h1, hbig, hn, cnPre_of_th hcr (not_lt.1 c4) c1.le⟩ hx52 hf

/-! ## Where it does not fail -/

/-- The word of `2^k`, `-1022 ≤ k ≤ 1023`. -/
private theorem two_pow_f64 (k : ℤ) (h1 : -1022 ≤ k) (h2 : k ≤ 1023) :
    ∃ z : Binary64, Fin64 z ∧ val z = 2 ^ k := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = k + 1023 := ⟨(k + 1023).toNat, by omega⟩
  have hw : e * 2 ^ 52 < 0x7ff0000000000000 := by
    have : e * 2 ^ 52 < 2047 * 2 ^ 52 := Nat.mul_lt_mul_of_pos_right (by omega) (by norm_num)
    omega
  obtain ⟨f, v⟩ := val_nat_word hw
  refine ⟨_, f, v.trans ?_⟩
  have h52 : ¬ e * 2 ^ 52 < 2 ^ 52 := by
    have : 1 * 2 ^ 52 ≤ e * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    omega
  unfold wordVal wordAbs
  rw [ite_eq_right h52, Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), Nat.add_zero,
    Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) 52,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

/-- **Liouville**: a binary64 power `B^n` within `2^-200` of `2^1024` is `2^1024`, for
`B ≥ 2^k` with `n·(k - 52)` from `830` to `1024`. -/
private theorem pow_near_exact {B : Binary64} (hB : Fin64 B) (hpos : 0 < val B) (n e : ℕ)
    (k : ℤ) (hlo : val B < 2 ^ k → val B ^ n ≤ 2 ^ 1023)
    (he : (n : ℤ) * (k - 52) + e = 1024) (h830 : 830 ≤ (n : ℤ) * (k - 52))
    (h : |val B ^ n - 2 ^ 1024| < 2 ^ 824) (hr : 2 ^ 1023 < val B ^ n) :
    val B ^ n = 2 ^ 1024 := by
  have hk : (2 : ℝ) ^ k ≤ |val B| := by
    rw [abs_of_pos hpos]
    exact not_lt.1 fun c => absurd hr (not_lt.2 (hlo c))
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val hB) k hk
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = (n : ℤ) * (k - 52) := ⟨((n : ℤ) * (k - 52)).toNat, by omega⟩
  have hBn : val B ^ n = (m : ℝ) ^ n * 2 ^ a := by
    rw [hm, mul_pow, ← zpow_natCast ((2 : ℝ) ^ (k - 52)) n, ← zpow_mul, mul_comm (k - 52), ← ha,
      zpow_natCast]
  have hG : (2 : ℝ) ^ 1024 = 2 ^ e * 2 ^ a := by
    rw [← pow_add]; congr 1; omega
  have hd : val B ^ n - 2 ^ 1024 = ((m ^ n - 2 ^ e : ℤ) : ℝ) * 2 ^ a := by
    rw [hBn, hG]; push_cast; ring
  have h824 : (2 : ℝ) ^ 824 < 2 ^ a := pow_lt_pow_right₀ (by norm_num) (by omega)
  have h0 : (m ^ n - 2 ^ e : ℤ) = 0 := by
    by_contra c
    have h1 : (1 : ℝ) ≤ |((m ^ n - 2 ^ e : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs c
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ a by positivity)
    rw [one_mul] at h2
    rw [hd, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ a by positivity)] at h
    exact absurd (lt_of_le_of_lt h2 h) (not_lt.2 h824.le)
  rw [h0, Int.cast_zero, zero_mul, sub_eq_zero] at hd
  exact hd

/-- `pow_in_tmd` against the power of two `2^k`, by the size of `y^n`. -/
private theorem pow_tmd_two {y : Binary64} (hy : Fin64 y) (hpos : 0 < val y) {n k : ℤ}
    (hn : -180 ≤ n ∧ n ≤ -3 ∨ 4 ≤ n ∧ n ≤ 13113) (hk1 : -1022 ≤ k) (hk2 : k ≤ 1022)
    (h : |val y ^ n - 2 ^ k| < val y ^ n / 2 ^ 248) : val y ^ n = 2 ^ k := by
  obtain ⟨z, fz, vz⟩ := two_pow_f64 k hk1 (by omega)
  have hr : 0 < val y ^ n := zpow_pos hpos _
  have h2 := (abs_lt.1 h).1
  have h3 := (abs_lt.1 h).2
  have h248 : val y ^ n / 2 ^ 248 ≤ val y ^ n / 2 :=
    div_le_div_of_nonneg_left hr.le (by norm_num) (by norm_num)
  have hlo : (2 : ℝ) ^ (-1100 : ℤ) ≤ val y ^ n := by
    have a : (2 : ℝ) ^ (-1100 : ℤ) * 2 ≤ 2 ^ k := by
      rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [a, h2, h248]
  have hhi : val y ^ n ≤ (2 : ℝ) ^ (1100 : ℤ) := by
    have a : (2 : ℝ) ^ k * 2 ≤ 2 ^ (1100 : ℤ) := by
      rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [a, h3, h248]
  have hL : |(n : ℝ) * Real.logb 2 (val y)| ≤ 1100 := by
    have e : ∀ j : ℤ, Real.logb 2 ((2 : ℝ) ^ j) = j := fun j => by
      rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]
    have ez : (n : ℝ) * Real.logb 2 (val y) = Real.logb 2 (val y ^ n) := by
      rw [← Real.rpow_intCast, Real.logb_rpow_eq_mul_logb_of_pos hpos]
    have a := Real.logb_le_logb_of_le (b := 2) (by norm_num) (zpow_pos (by norm_num) _) hlo
    have b := Real.logb_le_logb_of_le (b := 2) (by norm_num) hr hhi
    rw [e, ← ez] at a b
    push_cast at a b
    exact abs_le.2 ⟨a, b⟩
  have := Mathri.TMD.pow_in_tmd y hy hpos n hn hL z fz (by rw [vz]; exact h)
  rwa [vz] at this

/-- Within `2^-248` of `2^1024`, a power is between `2^1023` and `2^1025`. -/
private theorem near_bounds {r : ℝ} (hr : 0 < r) (h : |r - 2 ^ 1024| < r / 2 ^ 248) :
    2 ^ 1023 < r ∧ |r - 2 ^ 1024| < 2 ^ 777 := by
  have h2 := (abs_lt.1 h).1
  have h3 := (abs_lt.1 h).2
  have h248 : r / 2 ^ 248 ≤ r / 4 := div_le_div_of_nonneg_left hr.le (by norm_num) (by norm_num)
  have e1 : (2 : ℝ) ^ 1024 = 2 * 2 ^ 1023 := by rw [← pow_succ']
  have e0 : (0 : ℝ) < 2 ^ 1023 := by positivity
  have hlo : 2 ^ 1023 < r := by linarith only [h2, h248, e1, e0]
  have hhi : r < 4 * 2 ^ 1023 := by linarith only [h3, h248, e1, e0]
  refine ⟨hlo, lt_of_lt_of_le h ?_⟩
  rw [div_le_iff₀ (by positivity), ← pow_add]
  refine le_trans hhi.le ?_
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]

/-- `X^n` within `2^-248` of `2^1024` is `2^1024`, for a binary64 `X > 0` and `CnTmdN`'s `n`:
by `pow_in_tmd`, and by `compoundn_over_tmd` (which leaves no such `X`) for an odd `n` above
`2046`. -/
private theorem tmd_exact {X : Binary64} (hX : Fin64 X) (hpos : 0 < val X) {n : ℤ}
    (h1 : -180 ≤ n) (h2 : n ≤ 13113) (h01 : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ -1 ∧ n ≠ -2)
    (h53 : 1 / 2 ^ 53 ≤ val X)
    (h : |val X ^ n - 2 ^ 1024| < val X ^ n / 2 ^ 248) : val X ^ n = 2 ^ 1024 := by
  have hr : 0 < val X ^ n := zpow_pos hpos _
  obtain ⟨hlo, hd⟩ := near_bounds hr h
  have h824 : |val X ^ n - 2 ^ 1024| < 2 ^ 824 :=
    lt_of_lt_of_le hd (pow_le_pow_right₀ (by norm_num) (by norm_num))
  by_cases c2 : n = 2
  · subst c2
    rw [zpow_ofNat] at hlo h824 ⊢
    refine pow_near_exact hX hpos 2 106 511 (fun c => ?_) (by norm_num) (by norm_num) h824 hlo
    refine le_trans (pow_le_pow_left₀ hpos.le c.le 2) ?_
    rw [zpow_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  by_cases c3 : n = 3
  · subst c3
    rw [zpow_ofNat] at hlo h824 ⊢
    refine pow_near_exact hX hpos 3 157 341 (fun c => ?_) (by norm_num) (by norm_num) h824 hlo
    refine le_trans (pow_le_pow_left₀ hpos.le c.le 3) ?_
    rw [zpow_ofNat, ← pow_mul]
  have e1024 : (2 : ℝ) ^ (1024 : ℕ) = 2 ^ (1024 : ℤ) := by rw [← zpow_natCast]; rfl
  by_cases c4 : n ≤ 2046
  swap
  · rcases Int.even_or_odd n with ⟨m, hm⟩ | hodd
    swap
    · -- an odd `n` stays `2^964` away from `2^1024`
      have a := Mathri.TMD.compoundn_over_tmd X hX hpos n hodd (by omega) h2
      have b : (2 : ℝ) ^ 824 ≤ 2 ^ 1024 / 2 ^ 60 := by
        rw [le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact absurd (lt_trans (lt_of_le_of_lt b a) h824) (lt_irrefl _)
    -- an even `n`: `X^(n/2)` against `2^512`
    have hsq : val X ^ n = val X ^ m * val X ^ m := by rw [hm, zpow_add₀ hpos.ne']
    have ha : 0 < val X ^ m := zpow_pos hpos _
    have hb : (0 : ℝ) < 2 ^ 512 := by positivity
    have hG : (2 : ℝ) ^ 1024 = 2 ^ 512 * 2 ^ 512 := by rw [← pow_add]
    have hnear : |val X ^ m - 2 ^ (512 : ℤ)| < val X ^ m / 2 ^ 248 := by
      rw [zpow_ofNat]
      have f : val X ^ n - 2 ^ 1024 =
          (val X ^ m - 2 ^ 512) * (val X ^ m + 2 ^ 512) := by rw [hsq, hG]; ring
      rw [f, abs_mul, abs_of_pos (add_pos ha hb), hsq] at h
      refine lt_of_mul_lt_mul_right (lt_of_lt_of_le h ?_) (add_pos ha hb).le
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb.le) ha.le) (by positivity)
    have := pow_tmd_two hX hpos (n := m) (k := 512) (Or.inr (by omega)) (by norm_num)
      (by norm_num) hnear
    rw [hsq, this, hG, zpow_ofNat]
  -- `n ≤ 2046`: `(X/2)^n` or `(2X)^n` against `2^(1024 - |n|)`
  have key : ∀ (y : Binary64), Fin64 y → ∀ c : ℝ, 0 < c → val y = val X * c → ∀ k : ℤ,
      c ^ n * 2 ^ (1024 : ℤ) = 2 ^ k → (-180 ≤ n ∧ n ≤ -3 ∨ 4 ≤ n ∧ n ≤ 13113) → -1022 ≤ k →
      k ≤ 1022 → val X ^ n = 2 ^ 1024 := by
    intro y fy c hc vy k ek hn hk1 hk2
    have hcn : 0 < c ^ n := zpow_pos hc _
    have hyn : val y ^ n = val X ^ n * c ^ n := by rw [vy, mul_zpow]
    have hnear : |val y ^ n - 2 ^ k| < val y ^ n / 2 ^ 248 := by
      have f : val y ^ n - 2 ^ k = (val X ^ n - 2 ^ 1024) * c ^ n := by
        rw [hyn, ← ek, e1024]; ring
      rw [f, abs_mul, abs_of_pos hcn, hyn, mul_div_right_comm]
      exact mul_lt_mul_of_pos_right h hcn
    have hpy : 0 < val y := by rw [vy]; exact mul_pos hpos hc
    have := pow_tmd_two fy hpy hn hk1 hk2 hnear
    rw [hyn, ← ek, e1024.symm, mul_comm (c ^ n)] at this
    exact mul_right_cancel₀ hcn.ne' this
  have hmax : ∀ c : ℝ, 0 ≤ c → c ≤ 2 → val X ≤ 2 ^ 1022 →
      |val X * c| ≤ (Model.posMaxFinite fmt).toReal := by
    intro c hc0 hc2 hX2
    rw [abs_of_nonneg (mul_nonneg hpos.le hc0)]
    have a := mul_le_mul hX2 hc2 hc0 (by positivity)
    have b : (2 : ℝ) ^ 1022 * 2 = 2 ^ (1023 : ℤ) := by rw [zpow_ofNat, ← pow_succ]
    exact le_trans a (le_trans b.le big_le_posMax)
  have hX1022 : val X ≤ 2 ^ 1022 := by
    by_contra c
    have c' := (not_le.1 c).le
    have h1025 : val X ^ n < 2 ^ 1025 := by
      have h2' := (abs_lt.1 h).2
      have h3' := (abs_lt.1 h).1
      have h248 : val X ^ n / 2 ^ 248 ≤ val X ^ n / 4 :=
        div_le_div_of_nonneg_left hr.le (by norm_num) (by norm_num)
      have e : (2 : ℝ) ^ 1025 = 2 * 2 ^ 1024 := by rw [← pow_succ']
      have e0 : (0 : ℝ) < 2 ^ 1024 := by positivity
      linarith only [h2', h248, e, e0]
    have h1' : (1 : ℝ) ≤ val X := le_trans (one_le_pow₀ (by norm_num)) c'
    rcases le_or_gt n 0 with s | s
    · have : val X ^ n ≤ 1 := by
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -j := ⟨(-n).toNat, by omega⟩
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ h1')
      have e : (1 : ℝ) ≤ 2 ^ 1023 := one_le_pow₀ (by norm_num)
      linarith only [this, e, hlo]
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j := ⟨n.toNat, by omega⟩
      rw [zpow_natCast] at h1025
      have a := pow_le_pow_left₀ (by positivity) c' j
      have b : (2 : ℝ) ^ 1025 ≤ (2 ^ 1022) ^ j := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact absurd (lt_of_le_of_lt (le_trans b a) h1025) (lt_irrefl _)
  rcases le_or_gt n 0 with s | s
  · have fh := onGrid_two_mul (onGrid_val hX)
    obtain ⟨t, ft, vt⟩ := two_pow_f64 1 (by norm_num) (by norm_num)
    rw [zpow_one] at vt
    have fy : Fin64 (X * t) := mul_fin_max hX ft (by
      rw [vt]; exact hmax 2 (by norm_num) le_rfl hX1022)
    have vy : val (X * t) = val X * 2 := by
      rw [mul_exact fy (by rw [vt, mul_comm]; exact fh), vt]
    refine key _ fy 2 (by norm_num) vy (1024 + n) ?_ (Or.inl (by omega)) (by omega) (by omega)
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
  · have fh := onGrid_half (onGrid_val hX) (by
      rw [abs_of_pos hpos]
      refine le_trans ?_ h53
      rw [one_div, ← zpow_natCast (2 : ℝ) 53, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    obtain ⟨t, ft, vt⟩ := two_pow_f64 (-1) (by norm_num) (by norm_num)
    rw [zpow_neg_one] at vt
    have fy : Fin64 (X * t) := mul_fin_max hX ft (by
      rw [vt]; exact hmax _ (by norm_num) (by norm_num) hX1022)
    have vy : val (X * t) = val X * 2⁻¹ := by
      rw [mul_exact fy (by rw [vt, ← div_eq_mul_inv]; exact fh), vt]
    refine key _ fy 2⁻¹ (by norm_num) vy (1024 - n) ?_ (Or.inr (by omega)) (by omega) (by omega)
    rw [inv_zpow', ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_eq_sub]

/-- **`compoundn_over` does not fail** where `compoundn_cr` does not (`CompoundnNF64`): on
`pow_in_tmd` and `compoundn_over_tmd`. -/
theorem cnOver_nf (pool : ℕ → Binary32) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {ov : Exp [.u64, .u64, .u64, .u64, .u64] .u64} (hov : CnOvOK pool ov) {x : Binary64}
    {n : BitVec 64} (hd : CompoundnDom64 x n)
    (hn : n.toInt = 1 ∨ CnFarN (val x) n.toInt ∨ |val x| < 1 / 2 ^ 126 ∨
      CnTmdN x n.toInt) :
    cnOvFails pool nf L ov (powEqIR _) x n = false := by
  obtain ⟨hx, h1, hx0, hnz⟩ := hd
  unfold cnOvFails
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · rw [ite_eq_left (decide_eq_true ht)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact ht)]
  by_cases hn1 : n = 1#64
  · rw [ite_eq_left (decide_eq_true hn1)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hn1)]
  obtain ⟨fth, hcr⟩ := cnTh_crude (nf := nf) (n := n) hL hx h1 ht
  obtain ⟨⟨fa, va⟩, -, -, ⟨fd, vd⟩⟩ := pcConst_spec
  set th := cnTh nf L x (cvt64F n) (pnNl n) with hth
  by_cases c1 : val th < 1025
  swap
  · have e1 : ¬ decide (th < d64 w1025) = true := by rw [lt_dec fth fa, va]; exact c1
    rw [ite_eq_right e1]
  have e1 := (lt_dec fth fa).2 (by rw [va]; exact c1)
  rw [ite_eq_left e1]
  by_cases c4 : val th < 1023
  · have e4 := (lt_dec fth fd).2 (by rw [vd]; exact c4)
    rw [ite_eq_left e4]
  have e4 : ¬ decide (th < d64 w1023) = true := by rw [lt_dec fth fd, vd]; exact c4
  rw [ite_eq_right e4]
  obtain ⟨hbig, hx52⟩ := big_of_word hx ht
  have hp : CnPre x n := ⟨hx, h1, hbig, hnz, cnPre_of_th hcr (not_lt.1 c4) c1.le⟩
  unfold cnOvXFails
  rcases hov x n hp hx52 with ⟨ho, -⟩ | ⟨ho, -⟩ | ⟨ho, hnear⟩
  · rw [ho, decide_eq_false (by decide : ¬ (1#64 : BitVec 64) = 2#64), Bool.false_and,
      Bool.false_and]
  · rw [ho, decide_eq_false (by decide : ¬ (0#64 : BitVec 64) = 2#64), Bool.false_and,
      Bool.false_and]
  suffices hc : cnOvEx pool (powEqIR _) x n = true ∨ cnOvSide pool (powEqIR _) x n = true by
    rcases hc with hc | hc <;> simp [hc]
  rw [zpow_ofNat] at hnear
  have hx1 : 0 < 1 + val x := by linarith only [h1]
  have h53 : 1 / 2 ^ 53 ≤ 1 + val x := by
    have h4 := (cn_dom_iff x).1 ⟨hx, h1⟩
    have h5 := (Mathri.Log2p1.lp64_dom_of_word (x := x) (by omega) (word_fin hx)).2
    linarith only [h5]
  have hr : 0 < (1 + val x) ^ n.toInt := zpow_pos hx1 _
  obtain ⟨hlo, -⟩ := near_bounds hr hnear
  have hn0 : n.toInt ≠ 0 := fun h => hnz (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hn1' : n.toInt ≠ 1 := fun h => hn1 (BitVec.eq_of_toInt_eq (y := 1#64) (by rw [h]; rfl))
  -- `n = -1` and `n = -2` stay far below
  have hneg : n.toInt ≠ -1 ∧ n.toInt ≠ -2 := by
    have key : ∀ j : ℕ, j ≤ 2 → n.toInt = -j → False := by
      intro j hj e
      rw [e, zpow_neg, zpow_natCast] at hlo
      have a : ((2 : ℝ) ^ 53)⁻¹ ^ j ≤ (1 + val x) ^ j := by
        rw [← one_div]; exact pow_le_pow_left₀ (by positivity) h53 j
      have b := inv_anti₀ (pow_pos (inv_pos.2 (show (0 : ℝ) < 2 ^ 53 by positivity)) j) a
      rw [inv_pow, inv_inv, ← pow_mul] at b
      have c : (2 : ℝ) ^ (53 * j) ≤ 2 ^ 1023 := pow_le_pow_right₀ (by norm_num) (by omega)
      exact absurd (lt_of_lt_of_le hlo (le_trans b c)) (lt_irrefl _)
    exact ⟨fun e => key 1 (by norm_num) e, fun e => key 2 le_rfl e⟩
  rcases hn with hn | hn | hn | ⟨hE, hm1, hm2⟩
  · exact absurd hn hn1'
  · -- Liouville's ranges: only `n = 2` is left
    have h2 : n.toInt = 2 := by
      rcases hn with h | h | ⟨h, -⟩
      · exact absurd h hneg.1
      · exact h
      · exact absurd h hneg.2
    rw [h2, zpow_ofNat] at hlo hnear
    have hbig2 : 2 ^ 511 < 1 + val x := by
      refine lt_of_not_ge fun c => ?_
      have a := pow_le_pow_left₀ hx1.le c 2
      rw [← pow_mul] at a
      exact absurd (lt_of_lt_of_le hlo (le_trans a (pow_le_pow_right₀ (by norm_num)
        (by norm_num)))) (lt_irrefl _)
    have e511 : (2 : ℝ) ^ 511 = 2 * 2 ^ 510 := by rw [← pow_succ']
    have h510 : (1 : ℝ) ≤ 2 ^ 510 := one_le_pow₀ (by norm_num)
    have hx510 : 2 ^ 510 ≤ val x := by linarith only [hbig2, e511, h510]
    have hxpos : 0 < val x := lt_of_lt_of_le (by positivity) hx510
    have hx1' : 1 ≤ val x := le_trans h510 hx510
    have hR4 : (1 + val x) ^ 2 < 2 ^ 1026 := by
      have a := (abs_lt.1 hnear).2
      have b := (abs_lt.1 hnear).1
      have h248 : (1 + val x) ^ 2 / 2 ^ 248 ≤ (1 + val x) ^ 2 / 4 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
      have e : (2 : ℝ) ^ 1026 = 4 * 2 ^ 1024 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
      have e0 : (0 : ℝ) < 2 ^ 1024 := by positivity
      linarith only [a, h248, e, e0]
    have hxx : |val x ^ 2 - 2 ^ 1024| < 2 ^ 824 := by
      have hxu : val x < 2 ^ 513 := by
        refine lt_of_not_ge fun c => ?_
        have a := pow_le_pow_left₀ (by positivity) (le_trans c (by linarith only :
          val x ≤ 1 + val x)) 2
        rw [← pow_mul] at a
        exact absurd (lt_of_le_of_lt (le_trans (pow_le_pow_right₀ (by norm_num)
          (by norm_num : 1026 ≤ 513 * 2)) a) hR4) (lt_irrefl _)
      have a : |(1 + val x) ^ 2 - 2 ^ 1024| < 2 ^ 778 := by
        refine lt_of_lt_of_le hnear ?_
        rw [div_le_iff₀ (by positivity), ← pow_add]
        exact hR4.le
      have b : |(1 + val x) ^ 2 - val x ^ 2| ≤ 2 ^ 515 := by
        have f : (1 + val x) ^ 2 - val x ^ 2 = 2 * val x + 1 := by ring
        rw [f, abs_of_pos (by positivity)]
        have e : (2 : ℝ) ^ 515 = 4 * 2 ^ 513 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
        linarith only [hxu, e, hx1']
      have c := abs_sub_le (val x ^ 2) ((1 + val x) ^ 2) (2 ^ 1024)
      rw [abs_sub_comm (val x ^ 2) ((1 + val x) ^ 2)] at c
      have d : (2 : ℝ) ^ 515 + 2 ^ 778 ≤ 2 ^ 824 := by
        have d1 : (2 : ℝ) ^ 515 ≤ 2 ^ 778 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have d2 : (2 : ℝ) ^ 779 ≤ 2 ^ 824 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have d3 : (2 : ℝ) ^ 779 = 2 ^ 778 + 2 ^ 778 := by rw [← two_mul, ← pow_succ']
        linarith only [d1, d2, d3]
      linarith only [a, b, c, d]
    have hx2 : 2 ^ 1023 < val x ^ 2 := by
      have a := (abs_lt.1 hxx).1
      have b : (2 : ℝ) ^ 824 ≤ 2 ^ 1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have c : (2 : ℝ) ^ 1024 = 2 ^ 1023 + 2 ^ 1023 := by rw [← two_mul, ← pow_succ']
      have d : (2 : ℝ) ^ 824 < 2 ^ 1023 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
      linarith only [a, c, d]
    have hG := pow_near_exact hx hxpos 2 106 511 (fun c => by
      refine le_trans (pow_le_pow_left₀ hxpos.le c.le 2) ?_
      rw [zpow_ofNat, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)) (by norm_num) (by norm_num) hxx hx2
    refine Or.inr ?_
    unfold cnOvSide
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, (eqGW_iff pool hx hxpos hnz).2 (by rw [h2, zpow_ofNat, zpow_ofNat]; exact hG)⟩
    have hw : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
      rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
    have h8 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
    rw [hw, h8]
    by_contra c
    have := (val_word_sign x hx).2.1 (not_lt.1 c)
    linarith only [this, hxpos]
  · exact absurd hn (not_lt.2 hbig)
  -- `1 + x` a binary64
  obtain ⟨hTw, hXv⟩ := cn_T0 hx h1 hE
  obtain ⟨fX, -, -, hXlo⟩ := xt_spec hx h1 hx52
  have hXpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by positivity) hXlo
  have hG := tmd_exact fX hXpos hm1 hm2 ⟨hn0, hn1', hneg.1, hneg.2⟩ (hXv ▸ h53)
    (by rw [hXv]; exact hnear)
  refine Or.inl ?_
  unfold cnOvEx
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hTw, (eqGW_iff pool fX hXpos hnz).2 (by rw [zpow_ofNat]; exact hG)⟩

/-! ## The certified program -/

/-- `compoundn_over` without FMA, one for every build. -/
def certifiedOver {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) : CertifiedCompoundnOver where
  prog := cnOverMagIR true L (cnOverIR D _) (powEqIR _)
  sound x n hd hf := by
    have hov := cnOverIR_ok (fun w => ExecFloat.Binary.ofNatBits w) hL hDL hD hRn hLin
    rw [cnOverMagIR_fails _ (cnOverIR_nf _ D) powEqIR_nf] at hf
    rw [cnOverMagIR_eval]
    exact cnOver_eq _ hL hov hd hf
  noFail x n hd hn := by
    have hov := cnOverIR_ok (fun w => ExecFloat.Binary.ofNatBits w) hL hDL hD hRn hLin
    rw [cnOverMagIR_fails _ (cnOverIR_nf _ D) powEqIR_nf]
    exact cnOver_nf _ hL hov hd hn

end Mathri.Compoundn
