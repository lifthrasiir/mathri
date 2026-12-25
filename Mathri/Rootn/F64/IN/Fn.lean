/-
The core of the interval binary64 `rootn_in` as a MathriIR program (`rtiMagWIR`), on the magnitude
word `ax` of a finite nonzero `x` and the word of `n ≠ 0`; the shell is `pown_in`'s kind
(`Mathri.Rootn.rootnIRI`, phase 2: `rootn_p0`'s shell with `Mathri.Pow.magIR64` ends):

    n = 1      → ax with the top bit (the exact `[|x|, |x|]`)
    otherwise  → th, tl as `rootn_cr`'s (`Mathri.Rootn.rtThTlIR`), then `pow_in`'s steps from th,
                 tl on (`Mathri.Pow.pcBodyInW`), with the accurate path `rootn_accurate_in(W, n,
                     ax)`

`rootn_accurate_in` (cold) calls `rootn_accurate_in_word` (`Mathri.Rootn.rtAccInIR`): its word
when it is an enclosure (below `2^63`); when it names a binary64 `z` near `|x|^(1/n)` (top bit
set), the exact check `z^n = |x|` (`pow_eq`, `Mathri.Rootn.powEqIR`): the word (`[z, z]`)
when it holds, a failure otherwise.

The models are `rtiMagW`, `rtiMagFails`.
-/
module

public import Mathri.Rootn.F64.CR.Fn
public import Mathri.Rootn.F64.IN.PowEq
public import Mathri.Pow.F64.IN.FnN

@[expose] public section

namespace Mathri.Rootn

variable {nf : Bool}

open Mathri.Pow
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (l64KerN L64Words wMinN)
open Mathri.Exp2 (E64Words absF)

/-! ## The program -/

/-- `B^n = G` by `pow_eq`, on the words `bw`, `n`, `gM`, `gE + 4096`. -/
def powEqCallIR (eq : Exp [.u64, .u64, .u64, .u64] .u64) {Γ : List Ty} (bw n gM gE : Exp Γ .u64) :
    Exp Γ .u64 :=
  .call (ps := [.u64, .u64, .u64, .u64]) (params := ["gE", "gM", "n", "bw"]) "pow_eq" .dontCare eq
    (.tcons gE (.tcons gM (.tcons n (.tcons bw .tnil))))

/-- `gM`, the integer significand of the word `ax`. -/
def peMIR {Γ : List Ty} (ax : Exp Γ .u64) : Exp Γ .u64 :=
  .or (.and ax (.word 0xfffffffffffff#64))
    (.ite (.ult (.shr ax 52) (.word 1#64)) (.word 0#64) (.word 0x10000000000000#64))

/-- `gE + 4096 = max(e, 1) + 3021`, for the word `ax`. -/
def peEIR {Γ : List Ty} (ax : Exp Γ .u64) : Exp Γ .u64 :=
  .iadd (.ite (.ult (.shr ax 52) (.word 1#64)) (.word 1#64) (.shr ax 52)) (.word 3021#64)

/-- The interval accurate path's function, on `[ax, n, W]`. -/
def rtiAccBodyIR (nf : Bool) (acc eq : Exp [.u64, .u64, .u64, .u64] .u64) : Exp [.u64, .u64, .u64]
    .u64 :=
  rtQ0IR
  -- aw: [q0, dN, N, ax, n, W]
  (.let_ "aw" (.call (ps := [.u64, .u64, .u64, .u64]) (params := ["qw", "dw", "n", "W"])
      (if nf then "rootn_accurate_in_word_nofma" else
      "rootn_accurate_in_word") .dontCare acc
    (.tcons (.bits64 (v# 0)) (.tcons (.bits64 (v# 1)) (.tcons (v# 4) (.tcons (v# 5) .tnil)))))
  -- [aw, q0, dN, N, ax, n, W]
  (.note (.rem "Top bit of aw: it names a binary64 z near the root; [z, z] only if z^n = |x|")
  (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 0))
    (.ite (.eq (powEqCallIR eq (.and (v# 0) (.word 0x7fffffffffffffff#64)) (v# 5) (peMIR (v# 4))
        (peEIR (v# 4))) (.word 1#64))
      (v# 0)
      (.fail (.tcons (.ofBits64 (v# 4)) (.tcons (.cvt64 (v# 5)) .tnil))))
    (v# 0))))

/-- The call of the interval accurate path on `W`, `n`, `ax`. -/
def rtiAccIR (nf : Bool) (acc eq : Exp [.u64, .u64, .u64, .u64] .u64) {Γ : List Ty} (W n ax : Exp Γ
    .u64) :
    Exp Γ .u64 :=
  .call (ps := [.u64, .u64, .u64]) (params := ["W", "n", "ax"]) (if nf then
    "rootn_accurate_in_nofma" else "rootn_accurate_in")
      .cold (rtiAccBodyIR nf acc eq)
    (.tcons W (.tcons n (.tcons ax .tnil)))

/-- The steps from `th`, `tl` on, as `pow_in`'s, on
`[tl, th, tl, p, th, nl, be, u, nh, ln, hn, l, h, x', a, n, ax]`. -/
def rtiBodyIR (nf : Bool) (acc eq : Exp [.u64, .u64, .u64, .u64] .u64) (E : E64Words) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64, .f64, .f64, .f64,
      .u64, .u64] .u64 :=
  .note (.rem "Lower end of [L, L+] around 2^(th + tl), with overflow and underflow, as pow_in") <|
  .ite (.lt64 (v# 1) (.f64 w1025))
    (.ite (.lt64 (.f64 wM1076) (v# 1))
      (.ite (.lt64 (.f64 wM1021) (v# 1))
        (.ite (.lt64 (v# 1) (.f64 w1023))
          (.note (.rem "\nFast path: y' + d is the kernel result; if the error bound e < |d|") <|
          .note (.rem "the") <|
          .note (.rem "lower end is decided, else the accurate path")
          (.let_ "" (v# 1)
          (.unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
          (.let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
          (.let_ "yp" (.add64 (v# 3) (v# 0))
          (.let_ "d" (.add64 (.sub64 (v# 4) (v# 0)) (v# 1))
          (.let_ "e" (.mul64 (v# 5)
              (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64)))
                  (.f64 wZ63)
                (.f64 wZ62)))
          -- [e, d, y', fl', sb, fl, th', th, tl, th, tl, p, th, nl, be, u, nh, ln, hn, l, h, x', a,
          -- n, ax]
          (.ite (.lt64 (v# 0) (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))))
            (.isub (.iadd (.bits64 (v# 2)) (.shl (.shr (v# 4) 12) 52)) (.shr (.bits64 (v# 1)) 63))
            (rtiAccIR nf acc eq (pcWIR (v# 21) (v# 24)) (v# 23) (v# 24))))))))))
          (rtiAccIR nf acc eq (pcWIR (v# 13) (v# 16)) (v# 15) (v# 16)))
        (rtiAccIR nf acc eq (pcWIR (v# 13) (v# 16)) (v# 15) (v# 16)))
      (.word 0#64))
    (.word 0x7ff0000000000000#64)

/-- **The core of `rootn_in`**, context `[n, ax]`. -/
def rtiMagWIR (nf : Bool) (acc eq : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words)
    (E : E64Words) : Exp [.u64, .u64] .u64 :=
  .note (.rem "Core of rootn_in: [|x|^(1/n)] ends; n = 1 gives the exact [|x|, |x|] (top bit)") <|
  .ite (.eq (v# 0) (.word 1#64)) (.or (v# 1) (.word 0x8000000000000000#64))
    (rtThTlIR nf L (rtiBodyIR nf acc eq E))

/-- The call of the core on `(ax, n)`, as the C function `name`. -/
def rtiCallIR (nf : Bool) (name : String) (acc eq : Exp [.u64, .u64, .u64, .u64] .u64)
    (L : L64Words) (E : E64Words) {Γ : List Ty} (ax n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64]) (params := ["ax", "n"]) name .hot (rtiMagWIR nf acc eq L E) (.tcons ax
    (.tcons n .tnil))

/-! ## The models -/

/-- `gM` of the word `ax`. -/
def peMW (ax : BitVec 64) : BitVec 64 :=
  (ax &&& 0xfffffffffffff#64) ||| (if decide
      ((ax >>> 52).toNat < 1) then 0#64 else 0x10000000000000#64)

/-- `gE + 4096` of the word `ax`. -/
def peEW (ax : BitVec 64) : BitVec 64 :=
  (if decide ((ax >>> 52).toNat < 1) then 1#64 else ax >>> 52) + 3021#64

section
variable (pool : Nat → Binary32)

/-- The interval accurate word program on `W`, `n`. -/
def rtiAccF (acc : Exp [.u64, .u64, .u64, .u64] .u64) (W n : BitVec 64) : BitVec 64 :=
  acc.evalP pool (.cons W (.cons n (.cons (word64 (rtDN n)) (.cons (word64 (rtQ0 n)) .nil))))

/-- The exact check's word on `z`, `n`, `ax`. -/
def rtiEqF (eq : Exp [.u64, .u64, .u64, .u64] .u64) (z n ax : BitVec 64) : BitVec 64 :=
  eq.evalP pool (.cons z (.cons n (.cons (peMW ax) (.cons (peEW ax) .nil))))

/-- Where the interval accurate path fails: a binary64 named, and the exact check fails. -/
def rtiAcFails (acc eq : Exp [.u64, .u64, .u64, .u64] .u64) (ax W n : BitVec 64) : Bool :=
  decide ((0x7fffffffffffffff#64).toNat < (rtiAccF pool acc W n).toNat) &&
    !decide (rtiEqF pool eq (rtiAccF pool acc W n &&& 0x7fffffffffffffff#64) n ax = 1#64)

end

/-- **The core's word**. -/
def rtiMagW (nf : Bool) (L : L64Words) (E : E64Words) (acW : BitVec 64 → BitVec 64 → BitVec 64)
    (ax n : BitVec 64) : BitVec 64 :=
  if decide (n = 1#64) then ax ||| 0x8000000000000000#64
  else pcBodyInW nf E (acW (pcWW ax) n) (rtTh nf L ax (cvt64F n)) (rtTl nf L ax (cvt64F n) (pnNl n))

/-- **Where the core fails**. -/
def rtiMagFails (nf : Bool) (L : L64Words) (E : E64Words) (acF : BitVec 64 → BitVec 64 → Bool)
    (ax n : BitVec 64) : Bool :=
  if decide (n = 1#64) then false
  else pcBodyInFails nf E (acF (pcWW ax) n) (rtTh nf L ax (cvt64F n)) (rtTl nf L ax (cvt64F n)
      (pnNl n))

/-! ## The program computes the models -/

section
variable (pool : Nat → Binary32)

/-- The accurate path's word as the program sees it: `0` where it fails. -/
def rtiAcW0 (acc eq : Exp [.u64, .u64, .u64, .u64] .u64) (ax W n : BitVec 64) : BitVec 64 :=
  if rtiAcFails pool acc eq ax W n then 0#64 else rtiAccF pool acc W n

set_option maxRecDepth 100000 in
private theorem rtiBodyIR_eval (acc eq : Exp [.u64, .u64, .u64, .u64] .u64) (E : E64Words)
    (tl th p th0 nl : Binary64) (be u : BitVec 64) (nh ln hn l h x' a : Binary64)
    (n ax : BitVec 64) :
    (rtiBodyIR nf acc eq E).evalP pool (.cons tl (.cons th (.cons tl (.cons p (.cons th0 (.cons nl
      (.cons be (.cons u (.cons nh (.cons ln (.cons hn (.cons l (.cons h (.cons x' (.cons a
      (.cons n (.cons ax .nil))))))))))))))))) =
      pcBodyInW nf E (rtiAcW0 pool acc eq ax
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64)) n)
        th tl := by
  unfold pcBodyInW pcFastInW pcWid pdFl rtiAcW0 rtiAcFails rtiAccF rtiEqF rtQ0 rtDN peMW peEW
    absF
  simp only [rtiBodyIR, rtiAccIR, rtiAccBodyIR, rtQ0IR, powEqCallIR, peMIR, peEIR, pcWIR,
    Exp.evalP, Env.get, Env.pushT, List.reverseAux, pdEKIR_eval, ofBits_abs, pdMAIR_eval,
    Ty.dflt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    ite_and, ite_not]
  rfl

theorem rtiMagWIR_eval_zero (acc eq : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words)
    (E : E64Words) (ax n : BitVec 64) :
    (rtiMagWIR nf acc eq L E).evalP pool (.cons n (.cons ax .nil)) =
      rtiMagW nf L E (fun W n => rtiAcW0 pool acc eq ax W n) ax n := by
  simp only [rtiMagWIR, Exp.evalP, Env.get, rtThTlIR_eval]
  unfold rtThTlEnv
  rw [rtiBodyIR_eval]
  unfold rtiMagW pcWW
  simp only [decide_eq_true_eq]

/-- `rtiMagWIR` computes the model where it does not fail. -/
theorem rtiMagWIR_eval_of (acc eq : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words)
    (E : E64Words) (ax n : BitVec 64)
    (hf : rtiMagFails nf L E (rtiAcFails pool acc eq ax) ax n = false) :
    (rtiMagWIR nf acc eq L E).evalP pool (.cons n (.cons ax .nil)) =
      rtiMagW nf L E (fun W n => rtiAccF pool acc W n) ax n := by
  rw [rtiMagWIR_eval_zero]
  unfold rtiMagW
  unfold rtiMagFails at hf
  by_cases hn : n = 1#64
  · simp [hn]
  simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] at hf ⊢
  unfold pcBodyInFails at hf
  unfold pcBodyInW pcFastInW rtiAcW0
  revert hf
  simp only
  split_ifs <;> simp_all

set_option maxRecDepth 100000 in
private theorem rtiBodyIR_fails {acc eq : Exp [.u64, .u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP pool ρ = false) (heq : ∀ ρ, eq.failsP pool ρ = false)
    (E : E64Words) (tl th p th0 nl : Binary64) (be u : BitVec 64) (nh ln hn l h x' a : Binary64)
    (n ax : BitVec 64) :
    (rtiBodyIR nf acc eq E).failsP pool (.cons tl (.cons th (.cons tl (.cons p (.cons th0 (.cons nl
      (.cons be (.cons u (.cons nh (.cons ln (.cons hn (.cons l (.cons h (.cons x' (.cons a
      (.cons n (.cons ax .nil))))))))))))))))) =
      pcBodyInFails nf E (rtiAcFails pool acc eq ax
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64)) n)
        th tl := by
  unfold pcBodyInFails pcWid pdFl rtiAcFails rtiAccF rtiEqF rtQ0 rtDN peMW peEW absF
  simp only [rtiBodyIR, rtiAccIR, rtiAccBodyIR, rtQ0IR, powEqCallIR, peMIR, peEIR, pcWIR,
    Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pdEKIR_eval, pdEKIR_nf, hacc, heq,
    ite_self, ofBits_abs, Bool.false_or, Bool.or_false, pdMAIR_eval, pdMAIR_fails]
  have h : ∀ (a b : Prop) [Decidable a] [Decidable b],
      (if decide a = true then (if decide b = true then false else true) else false) =
        (decide a && !decide b) := by
    intro a b _ _
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  simp only [h]
  rfl

theorem rtiMagWIR_fails {acc eq : Exp [.u64, .u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP pool ρ = false) (heq : ∀ ρ, eq.failsP pool ρ = false) (L : L64Words)
    (E : E64Words) (ax n : BitVec 64) :
    (rtiMagWIR nf acc eq L E).failsP pool (.cons n (.cons ax .nil)) =
      rtiMagFails nf L E (rtiAcFails pool acc eq ax) ax n := by
  simp only [rtiMagWIR, Exp.failsP, Exp.evalP, Env.get, rtThTlIR_fails, Bool.false_or,
    Bool.or_false]
  unfold rtThTlEnv
  rw [rtiBodyIR_fails pool hacc heq]
  unfold rtiMagFails pcWW
  simp only [decide_eq_true_eq]

end

end Mathri.Rootn
