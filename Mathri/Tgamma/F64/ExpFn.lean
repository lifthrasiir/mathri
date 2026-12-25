/-
The power of two of the binary64 `tgamma` (`tgExpW`, `tgExpIR`): `2^(th + tl)` as a magnitude word
by `pown`'s scaling (`Mathri.Pow.pdScale`), `+∞` from `th ≥ 1024 + 2^-40` (overflow), `+0` from
`th ≤ -1075` (underflow), with the flags; and its error (`tgExp_spec`).
-/
module

public import Mathri.Pow.F64.FnN
public import Mathri.Pow.F64.CoreN
public import Mathri.Pow.Spec
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Big
import Mathri.Pow.F64.P0.Spec
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Tgamma

open Mathri.Pow
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words E64Inst wM64)

/-- `2^(th + tl)`: `pdScale`, `+∞`, or `+0`. -/
def tgExp (nf : Bool) (E : E64Words) (th tl : Binary64) : Binary64 :=
  if decide (th < d64 w1024q) then
    (if decide (d64 wM1075 < th) then pdScale nf E th tl else ofW64 0#64)
  else ofW64 0x7ff0000000000000#64

/-- `tgExp` on words, step by step as its program (`tgExpIR`). -/
def tgExpW (nf : Bool) (E : E64Words) (th tl : Binary64) : BitVec 64 :=
  if decide (th < d64 w1024q) then
    (if decide (d64 wM1075 < th) then
      let k := pdEK nf E th
      let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
      let W := word64 (k.1 + fl') + ((k.2.2 >>> 12) <<< 52)
      if decide (th < d64 wM1020) then word64 (ofW64 (W + 0x0400000000000000#64) * d64 wM64)
      else if decide (th < d64 w1022) then W
      else word64 (ofW64 (W + 0xfff0000000000000#64) * d64 wTwo64)
    else 0#64)
  else 0x7ff0000000000000#64

/-- The program, context `[tl, th]`: `rootn`'s (`Mathri.Rootn.rtMagIR`) last steps. -/
def tgExpIR (nf : Bool) (E : E64Words) : Exp [.f64, .f64] .u64 :=
  .note (.rem "2^(th + tl) as a magnitude word: +inf from th >= 1024 + 2^-40, +0 from th <=") <|
  .note (.rem "-1075.") <|
  .ite (.lt64 (v# 1) (.f64 w1024q))
    (.ite (.lt64 (.f64 wM1075) (v# 1))
      -- [th, tl, th], then the kernel: [sb, fl, th', th, tl, th]
      (.let_ "th" (v# 1)
      (.unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, th]
      (.let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- W: [fl', sb, fl, th', th, tl, th]
      (.let_ "W" (.iadd (.bits64 (.add64 (v# 3) (v# 0))) (.shl (.shr (v# 1) 12) 52))
      -- [W, fl', sb, fl, th', th, tl, th]
      (.ite (.lt64 (v# 5) (.f64 wM1020))
        (.note (.rem "Subnormal result: scale the exponent up, then multiply down.") <|
         .let_ "y" (.mul64 (.ofBits64 (.iadd (v# 0) (.word 0x0400000000000000#64))) (.f64 wM64))
          -- a result below `2^-1022` raises underflow (its operations may be exact)
          (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
              (.word Mathri.Log2.wMinN))
            (.flag .underflow (.f64 1) (.bits64 (v# 0))) (.bits64 (v# 0))))
        (.ite (.lt64 (v# 5) (.f64 w1022)) (v# 0)
          (.bits64 (.mul64 (.ofBits64 (.iadd (v# 0) (.word 0xfff0000000000000#64)))
            (.f64 wTwo64)))))))))
      (.flag .underflow (.f64 1) (.word 0#64)))
    (.flag .overflow (.f64 0x7fe0000000000000) (.word 0x7ff0000000000000#64))

/-- The call of `tgExpIR` on `(th, tl)`, as the C function `name`. -/
def tgExpCall (nf : Bool) (name : String) (E : E64Words) {Γ : List Ty} (th tl : Exp Γ .f64) :
    Exp Γ .u64 :=
  .call (ps := [.f64, .f64]) (params := ["th", "tl"]) name .hot (tgExpIR nf E)
    (.tcons th (.tcons tl .tnil))

set_option maxRecDepth 100000 in
theorem tgExpIR_eval (nf : Bool) (E : E64Words) (th tl : Binary64) :
    (tgExpIR nf E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons tl (.cons th .nil)) =
      tgExpW nf E th tl := by
  simp only [tgExpIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pdEKIR_eval, ite_self,
    pdMAIR_eval]
  rfl

theorem tgExpCall_eval (nf : Bool) (name : String) (E : E64Words) {Γ : List Ty} (th tl : Exp Γ .f64)
    (ρ : Env Γ) :
    (tgExpCall nf name E th tl).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      tgExpW nf E (th.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (tl.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold tgExpCall
  rw [← tgExpIR_eval]
  rfl

set_option maxRecDepth 100000 in
/-- The word is the value. -/
theorem tgExpW_eq (nf : Bool) (E : E64Words) (th tl : Binary64) :
    ofW64 (tgExpW nf E th tl) = tgExp nf E th tl := by
  unfold tgExpW tgExp pdScale pdW pdY pdFl
  split_ifs <;> simp only [ofW64_word64, F64.d64]

/-- **The power of two**: within one ulp of `2^X`, or `+∞` past the largest finite value, for
`th + tl` within `39800·2^-69` of `X` and `|tl| ≤ 2^-40` (`|tl| ≤ 6500·2^-53` from `th = 1024`). -/
theorem tgExp_spec (nf : Bool) {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {th tl : Binary64} (fth : Fin64 th) (ftl : Fin64 tl) (htl : |val tl| ≤ 1 / 2 ^ 40)
    (hov : val th < 1024 ∨ |val tl| ≤ 6500 / 2 ^ 53) {X : ℝ}
    (hX : |val th + val tl - X| ≤ 39800 / 2 ^ 69) :
    Close64 (tgExp nf E th tl) ((2 : ℝ) ^ X) 0 := by
  have hthX : |val th - X| ≤ 1 / 2 ^ 39 := by
    have := abs_sub (val th + val tl - X) (val tl)
    rw [show val th + val tl - X - val tl = val th - X by ring] at this
    linarith only [this, hX, htl]
  obtain ⟨d1, d2⟩ := abs_le.1 hthX
  obtain ⟨fc, vc⟩ := w1024q_spec
  obtain ⟨fd, vd⟩ := wM1075_spec
  have hr0 := Mathri.Real.two_rpow_pos X
  unfold tgExp
  by_cases c1 : val th < 1024 + 1 / 2 ^ 40
  · rw [ite_eq_left ((lt_dec fth fc).2 (by rw [vc]; exact c1))]
    by_cases c2 : -1075 < val th
    · rw [ite_eq_left ((lt_dec fd fth).2 (by rw [vd]; exact c2))]
      exact pd_main hE fth ftl c2 c1 htl (hX.trans (by norm_num))
    · rw [ite_eq_right (fun h => c2 (by have := (lt_dec fd fth).1 h; rwa [vd] at this))]
      push Not at c2
      refine close64_zero hr0 ?_
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [c2, d1])
  · rw [ite_eq_right (fun h => c1 (by have := (lt_dec fth fc).1 h; rwa [vc] at this))]
    push Not at c1
    have htl' : |val tl| ≤ 6500 / 2 ^ 53 := hov.resolve_left (by linarith only [c1])
    have a := abs_le.1 hX
    have b := abs_le.1 htl'
    exact close64_inf (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [c1, a.2, b.1]))

end Mathri.Tgamma
