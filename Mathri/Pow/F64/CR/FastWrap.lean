/-
Positive-normal fast-path wrappers for `pow_cr`, `powr_cr` and `pown_cr` (see
`Mathri.Pow.F64.FastWrap`).
-/
module

public import Mathri.Pow.F64.FastWrap
public import Mathri.Pow.F64.CR.SpecN
public import Mathri.Pow.F64.CR.SpecR
import Mathri.F64.Class
import Mathri.F64.Scale
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.Shell

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval wMinN w1024)
open Mathri.Exp2 (E64Words)

set_option exponentiation.threshold 2000
set_option maxRecDepth 16000

/-! ## Fast-path wrapper programs -/

/-- Fast wrapper for `pow_cr` / `powr_cr`: straight-line on positive normal `x ≠ 1`,
`2^-70 ≤ |y| < 2^64`, `|th| < 1021`, Ziv `lb == ub`, calling `slowName` otherwise. -/
def powCRFastIR (nf : Bool) (L : L64Words) (E : E64Words)
    (slowName : String) (slowBody : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .note (.rem "Fast path (x positive normal and not 1, moderate y): x^y = 2^(y*log2 x),") <|
  .note (.rem "accepted when Ziv's test passes; otherwise the slow function.") <|
  .ite (pq64FastIR (.bits64 (v# 1)) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    (.let_ "a" (.f64 w1024)
    (.let_ "" (v# 2)
    (.note (.rem "(h, l) is log2 x, from the kernel of the binary64 log2.") <|
    .unpack (names := ["h", "l"]) (l64KerNIR nf L)
    -- hn: [l, h, x, a, y, x]
    (.let_ "hn" (.add64 (v# 1) (v# 0))
    -- ln: [hn, l, h, x, a, y, x]
    (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- th: [ln, hn, l, h, x, a, y, x]
    (.note (.rem "th + tl = y*(hn + ln): the exponent of the result.") <|
    .let_ "th" (.mul64 (v# 6) (v# 1))
    -- tl: [th, ln, hn, l, h, x, a, y, x]
    (.let_ "tl" (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1)))
    -- [tl, th, ln, hn, l, h, x, a, y, x]
    (.note (.rem "Fast only for |th| < 1021 (normal results, no overflow).") <|
    .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x408fe80000000000#64))
      (.let_ "" (v# 1)
      (.note (.rem "2^th = 2^(n)*(thp + fl): the exponential kernel; then add tl's term.") <|
      .unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, ...]
      (.let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- e: [fl', sb, fl, th', th, ...]
      (.note (.rem "e = the error bound; lb and ub are the two ends of the rounding test.") <|
      .let_ "e" (.mul64 (v# 3)
          (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 4)) (.word 0x7fffffffffffffff#64))) (.f64 wZ63)
            (.f64 wZ62)))
      -- lb: [e, fl', sb, fl, th', ...]
      (.let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
      -- ub: [lb, e, fl', sb, fl, th', th, tl, th, ln, hn, l, h, x, a, y, x]
      (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
      (.note (.rem "Both ends round alike: scale by 2^n. Else the slow function.") <|
      .ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0)))
        (.ofBits64 (.and (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 4) 12) 52)) (.word
          0x7fffffffffffffff#64)))
        (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody (.tcons (v# 17)
          (.tcons (v# 16) .tnil))))))))))
      (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody (.tcons (v# 9)
        (.tcons (v# 8) .tnil)))))))))))
    (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- Fast wrapper for `pown_cr`: positive normal `x ≠ 1`, `0 < |n| ≤ 2^53`, `|th| < 1021`,
Ziv pass. -/
def pownCRFastIR (nf : Bool) (L : L64Words) (E : E64Words)
    (slowName : String) (slowBody : Exp [.u64, .f64] .f64) : Exp [.u64, .f64] .f64 :=
  .note (.rem "Fast path (x positive normal and not 1, 0 < |n| <= 2^53): x^n = 2^(n*log2 x),") <|
  .note (.rem "accepted when Ziv's test passes; otherwise the slow function.") <|
  .ite (pq64FastNCRIR (.bits64 (v# 1)) (v# 0))
    -- y = cvt64(n): [y, n, x]
    (.let_ "y" (.cvt64 (v# 0))
    -- a: [a, y, n, x]; x': [x, a, y, n, x]
    (.let_ "a" (.f64 w1024)
    (.let_ "" (v# 3)
    (.note (.rem "(h, l) is log2 x, from the kernel of the binary64 log2.") <|
    .unpack (names := ["h", "l"]) (l64KerNIR nf L)
    -- hn: [l, h, x, a, y, n, x]
    (.let_ "hn" (.add64 (v# 1) (v# 0))
    -- ln: [hn, l, h, x, a, y, n, x]
    (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- th: [ln, hn, l, h, x, a, y, n, x]
    (.note (.rem "th + tl = y*(hn + ln): the exponent of the result.") <|
    .let_ "th" (.mul64 (v# 6) (v# 1))
    -- tl: [th, ln, hn, l, h, x, a, y, n, x]
    (.let_ "tl" (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1)))
    -- [tl, th, ln, hn, l, h, x, a, y, n, x]
    (.note (.rem "Fast only for |th| < 1021 (normal results, no overflow).") <|
    .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x408fe80000000000#64))
      (.let_ "" (v# 1)
      (.note (.rem "2^th = 2^(n)*(thp + fl): the exponential kernel; then add tl's term.") <|
      .unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, ...]
      (.let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- e: [fl', sb, fl, th', th, ...]
      (.note (.rem "e = the error bound; lb and ub are the two ends of the rounding test.") <|
      .let_ "e" (.mul64 (v# 3)
          (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 4)) (.word 0x7fffffffffffffff#64))) (.f64 wZ63)
            (.f64 wZ62)))
      -- lb: [e, fl', sb, fl, th', ...]
      (.let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
      -- ub: [lb, e, fl', sb, fl, th', th, tl, th, ln, hn, l, h, x, a, y, n, x]
      (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
      (.note (.rem "Both ends round alike: scale by 2^n. Else the slow function.") <|
      .ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0)))
        (.ofBits64 (.and (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 4) 12) 52)) (.word
          0x7fffffffffffffff#64)))
        (.call (ps := [.f64, .u64]) (params := ["x", "n"]) slowName .cold slowBody (.tcons (v# 18)
          (.tcons (v# 17) .tnil))))))))))
      (.call (ps := [.f64, .u64]) (params := ["x", "n"]) slowName .cold slowBody (.tcons (v# 10)
        (.tcons (v# 9) .tnil))))))))))))
    (.call (ps := [.f64, .u64]) (params := ["x", "n"]) slowName .cold slowBody
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-! ## Core equivalence -/

private theorem pcMagW_on_fast (nf : Bool) (L : L64Words) (E : E64Words)
    (acW : BitVec 64 → Binary64 → BitVec 64) {x y : Binary64}
    (hx_norm : 0x0010000000000000 ≤ (word64 x).toNat)
    (hy_big : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat)
    (hy_nt : pcTiny y = false)
    (hth : (word64 (y * ((l64KerN nf L x (d64 w1024)).1 + (l64KerN nf L x (d64 w1024)).2)) &&&
      0x7fffffffffffffff#64).toNat < (0x408fe80000000000#64).toNat) :
    let r := l64KerN nf L x (d64 w1024)
    let hn := r.1 + r.2
    let ln := (r.1 - hn) + r.2
    let th := y * hn
    let tl := pdTP nf y hn th + y * ln
    let k := pdEK nf E th
    let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
    let e := k.1 * pdMA nf (ExecFloat.Binary.abs th) (d64 wZ63) (d64 wZ62)
    let lb := k.1 + (fl' - e)
    let ub := k.1 + (fl' + e)
    word64 lb = word64 ub →
      pcMagW nf L E acW (word64 x) y =
        (word64 lb + ((k.2.2 >>> 12) <<< 52)) &&& 0x7fffffffffffffff#64 := by
  intro r hn ln th tl k fl' e lb ub hziv
  obtain ⟨h1, h2, h3, h4⟩ := th_lt_1021_spec hth
  have hnsub : ¬ (word64 x).toNat < wMinN.toNat := by
    simp only [show wMinN.toNat = 0x0010000000000000 from rfl]; omega
  have hlog : pdLog nf L (word64 x) = r := by
    rw [pdLog_eq]; unfold pcX pcA
    simp only [hnsub, ofW64_word64, decide_false, Bool.false_eq_true, ite_false]; rfl
  have hhn : pdHn nf L (word64 x) = hn := by unfold pdHn; rw [hlog]
  have hln : pdLn nf L (word64 x) = ln := by unfold pdLn; rw [hlog, hhn]
  have hth_eq : pdTh nf L (word64 x) y = th := by unfold pdTh; rw [hhn]
  have htl_eq : pdTl nf L (word64 x) y = tl := by unfold pdTl; rw [hhn, hln, hth_eq]
  unfold pcMagW pcCoreW pcBodyW
  simp only [hy_big, hy_nt, hth_eq, htl_eq, decide_true, Bool.false_eq_true, ite_true, ite_false]
  rw [h1, h2, h3, h4]
  simp only [ite_true]
  change ((if decide (word64 lb = word64 ub) then word64 lb + ((k.2.2 >>> 12) <<< 52)
    else acW (word64 x) y) &&& 0x7fffffffffffffff#64) = _
  simp only [hziv, decide_true, ↓reduceIte]

private theorem pcMagFails_on_fast (nf : Bool) (L : L64Words) (E : E64Words)
    (acF : BitVec 64 → Binary64 → Bool) {x y : Binary64}
    (hx_norm : 0x0010000000000000 ≤ (word64 x).toNat)
    (hy_big : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat)
    (hy_nt : pcTiny y = false)
    (hth : (word64 (y * ((l64KerN nf L x (d64 w1024)).1 + (l64KerN nf L x (d64 w1024)).2)) &&&
      0x7fffffffffffffff#64).toNat < (0x408fe80000000000#64).toNat) :
    let r := l64KerN nf L x (d64 w1024)
    let hn := r.1 + r.2
    let ln := (r.1 - hn) + r.2
    let th := y * hn
    let tl := pdTP nf y hn th + y * ln
    let k := pdEK nf E th
    let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
    let e := k.1 * pdMA nf (ExecFloat.Binary.abs th) (d64 wZ63) (d64 wZ62)
    let lb := k.1 + (fl' - e)
    let ub := k.1 + (fl' + e)
    word64 lb = word64 ub → pcMagFails nf L E acF (word64 x) y = false := by
  intro r hn ln th tl k fl' e lb ub hziv
  obtain ⟨h1, h2, h3, h4⟩ := th_lt_1021_spec hth
  have hnsub : ¬ (word64 x).toNat < wMinN.toNat := by
    simp only [show wMinN.toNat = 0x0010000000000000 from rfl]; omega
  have hlog : pdLog nf L (word64 x) = r := by
    rw [pdLog_eq]; unfold pcX pcA
    simp only [hnsub, ofW64_word64, decide_false, Bool.false_eq_true, ite_false]; rfl
  have hhn : pdHn nf L (word64 x) = hn := by unfold pdHn; rw [hlog]
  have hln : pdLn nf L (word64 x) = ln := by unfold pdLn; rw [hlog, hhn]
  have hth_eq : pdTh nf L (word64 x) y = th := by unfold pdTh; rw [hhn]
  have htl_eq : pdTl nf L (word64 x) y = tl := by unfold pdTl; rw [hhn, hln, hth_eq]
  unfold pcMagFails pcCoreFails pcBodyFails
  simp only [hy_big, hy_nt, hth_eq, htl_eq, decide_true, Bool.false_eq_true, ite_true, ite_false]
  rw [h1, h2, h3, h4]
  simp only [ite_true]
  change (if decide (word64 lb = word64 ub) then false else acF (word64 x) y) = false
  simp only [hziv, decide_true, ↓reduceIte]

/-! ## Public equivalence theorems -/

private theorem powCRFastIR_eq (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    {slowBody : Exp [.f64, .f64] .f64} {acW : BitVec 64 → Binary64 → BitVec 64}
    (hslow : ∀ x y, pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true →
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
        ofW64 (pcMagW nf L E acW (word64 x) y))
    (x y : Binary64) :
    (powCRFastIR nf L E slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  unfold powCRFastIR
  simp only [pq64FastIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs]
  change (if pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) then _ else
    slowBody.evalP _ (.cons y (.cons x .nil))) = _
  by_cases hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hziv
    · obtain ⟨hx1, _, _, hy1, hy2⟩ := pq64FastW_spec hf
      rw [hslow x y hf, pcMagW_on_fast nf L E acW hx1 hy2 (pcTiny_false_of_ay hy1)
        (of_decide_eq_true hth) (of_decide_eq_true hziv)]
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

private theorem powCRFastIR_fails_eq (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    {slowBody : Exp [.f64, .f64] .f64} {acF : BitVec 64 → Binary64 → Bool}
    (hslow : ∀ x y, pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true →
      slowBody.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
        pcMagFails nf L E acF (word64 x) y)
    (x y : Binary64) :
    (powCRFastIR nf L E slowName slowBody).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      slowBody.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  unfold powCRFastIR
  simp only [pq64FastIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    l64KerNIR_eval, pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs,
    l64KerNIR_nf, pdTPIR_fails, pdEKIR_nf, fw_pdMAIR_fails, ite_self, Bool.false_or, Bool.or_false]
  change (if pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) then _ else
    slowBody.failsP _ (.cons y (.cons x .nil))) = _
  by_cases hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hziv
    · obtain ⟨hx1, _, _, hy1, hy2⟩ := pq64FastW_spec hf
      rw [hslow x y hf, pcMagFails_on_fast nf L E acF hx1 hy2 (pcTiny_false_of_ay hy1)
        (of_decide_eq_true hth) (of_decide_eq_true hziv)]
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem powCRFast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (coreName : String) (x y :
      Binary64) :
    (powCRFastIR nf L E slowName (powIR (pcCallIR nf coreName acc ex L E))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powIR (pcCallIR nf coreName acc ex L E)).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) :=
  powCRFastIR_eq nf L E slowName (acW := pcAcW (fun w => ExecFloat.Binary.ofNatBits w) acc ex)
    (fun x y hf => by rw [powIR_eval (pcCallIR_ok coreName acc ex L E), powG_on_fast hf]) x y

theorem powCRFast_fails (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (hacc : ∀ ρ,
      acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (ex : Exp [.f64, .u64] .u64) (coreName : String) (x y : Binary64) :
    (powCRFastIR nf L E slowName (powIR (pcCallIR nf coreName acc ex L E))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powIR (pcCallIR nf coreName acc ex L E)).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  refine powCRFastIR_fails_eq nf L E slowName
    (acF := pcAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc ex) (fun x y hf => ?_) x y
  rw [powIR_fails (pcCallIR_fok coreName hacc ex L E)]
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hxneg : ¬ (0x7fffffffffffffff#64).toNat < (word64 x).toNat := by
    simp only [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]; omega
  unfold powGF
  simp only [hax, hxne1, hxneg,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
      omega,
    show (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

theorem powrCRFast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (coreName : String) (x y :
      Binary64) :
    (powCRFastIR nf L E slowName (powrIR (pcCallIR nf coreName acc ex L E))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powrIR (pcCallIR nf coreName acc ex L E)).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) :=
  powCRFastIR_eq nf L E slowName (acW := pcAcW (fun w => ExecFloat.Binary.ofNatBits w) acc ex)
    (fun x y hf => by rw [powrIR_eval (pcCallIR_ok coreName acc ex L E), powrG_on_fast hf]) x y

theorem powrCRFast_fails (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (hacc : ∀ ρ,
      acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (ex : Exp [.f64, .u64] .u64) (coreName : String) (x y : Binary64) :
    (powCRFastIR nf L E slowName (powrIR (pcCallIR nf coreName acc ex L E))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powrIR (pcCallIR nf coreName acc ex L E)).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  refine powCRFastIR_fails_eq nf L E slowName
    (acF := pcAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc ex) (fun x y hf => ?_) x y
  have h1 : (powrIR (pcCallIR nf coreName acc ex L E)).failsP
      (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons x .nil)) =
      powrGF (pcMagFails nf L E (pcAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc ex)) x y :=
        by
    simp only [powrIR, Exp.failsP, Exp.evalP, Env.get, pcCallIR_fok coreName hacc ex L E,
      Bool.false_or, Bool.or_false, ite_self]
    simp only [powrGF, word64]
  rw [h1]
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  unfold powrGF
  simp only [hax, hxne1,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x8000000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
      omega,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

theorem pownCRFast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (accP : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (acc : Exp [.u64, .u64, .u64]
      .u64)
    (coreNameN coreName : String) (x : Binary64) (n : BitVec 64) :
    (pownCRFastIR nf L E slowName (pownIR (pncCallIR nf coreNameN coreName accP ex acc L E))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      (pownIR (pncCallIR nf coreNameN coreName accP ex acc L E)).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := by
  unfold pownCRFastIR
  simp only [pq64FastNCRIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs]
  change (if pq64FastNCRW (word64 x) n then _ else
    (pownIR _).evalP _ (.cons n (.cons x .nil))) = _
  by_cases hf : pq64FastNCRW (word64 x) n = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hziv
    · obtain ⟨hx1, hx2, _, hsm, hne0⟩ := pq64FastNCRW_spec hf
      obtain ⟨hy_big, hy_nt, _⟩ := cvt64_small_words hsm hne0
      rw [pownIR_eval (pncCallIR_ok coreNameN coreName accP ex acc L E),
        pownG_on_fast (by omega) hx2 hne0]
      unfold pncMagW
      simp only [hsm, ↓reduceIte]
      rw [pcMagW_on_fast nf L E _ hx1 hy_big hy_nt (of_decide_eq_true hth) (of_decide_eq_true hziv)]
      rfl
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem pownCRFast_fails (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (accP : Exp [.u64, .u64, .u64] .u64) (haccP : ∀ ρ, accP.failsP (fun w =>
      ExecFloat.Binary.ofNatBits w) ρ = false)
    (ex : Exp [.f64, .u64] .u64)
    (acc : Exp [.u64, .u64, .u64] .u64) (hacc : ∀ ρ,
      acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (coreNameN coreName : String) (x : Binary64) (n : BitVec 64) :
    (pownCRFastIR nf L E slowName (pownIR (pncCallIR nf coreNameN coreName accP ex acc L E))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      (pownIR (pncCallIR nf coreNameN coreName accP ex acc L E)).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := by
  unfold pownCRFastIR
  simp only [pq64FastNCRIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    l64KerNIR_eval, pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs,
    l64KerNIR_nf, pdTPIR_fails, pdEKIR_nf, fw_pdMAIR_fails, ite_self, Bool.false_or, Bool.or_false]
  change (if pq64FastNCRW (word64 x) n then _ else
    (pownIR _).failsP _ (.cons n (.cons x .nil))) = _
  by_cases hf : pq64FastNCRW (word64 x) n = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hziv
    · obtain ⟨hx1, hx2, _, hsm, hne0⟩ := pq64FastNCRW_spec hf
      obtain ⟨hy_big, hy_nt, _⟩ := cvt64_small_words hsm hne0
      have hfok : PnMagFOK (fun ax n => pncCallIR nf coreNameN coreName accP ex acc L E ax n)
          (pncMagFails nf L E (pcMagFails nf L E (pcAcFails (fun w => ExecFloat.Binary.ofNatBits w)
            accP ex))
            (pncAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc)) := fun ax n ρ => by
        unfold pncCallIR
        rw [pnCall_fails]
        simp only [pncMagWIR, Exp.failsP, Exp.evalP, Env.get, pcCallIR_fok coreName haccP ex L E,
          pncBigIR_fails _ hacc, Bool.false_or, Bool.or_false]
        rfl
      rw [pownIR_fails hfok]
      have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
      unfold pownGF pncMagFails
      simp only [hax, hne0, hsm,
        show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
          simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
        show ¬ (word64 x).toNat < (1#64).toNat by
          simp only [show (1#64).toNat = 1 from rfl]; omega,
        show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
          have := congrArg BitVec.toNat e
          simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
          omega,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [pcMagFails_on_fast nf L E _ hx1 hy_big hy_nt (of_decide_eq_true hth) (of_decide_eq_true
        hziv)]
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

end Mathri.Pow
