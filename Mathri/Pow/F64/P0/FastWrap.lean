/-
Positive-normal fast-path wrappers for `pow_p0`, `powr_p0` and `pown_p0` (see
`Mathri.Pow.F64.FastWrap`).
-/
module

public import Mathri.Pow.F64.FastWrap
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

/-- Fast wrapper for `pow_p0` / `powr_p0`: straight-line on positive normal `x ≠ 1`,
`2^-70 ≤ |y| < 2^64`, `|th| < 1020`, calling `slowName` otherwise. -/
def powP0FastIR (nf : Bool) (L : L64Words) (E : E64Words)
    (slowName : String) (slowBody : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .note (.rem "Fast path of pow_p0 and powr_p0: normal x > 0, x != 1, 2^-70 <= |y| < 2^64;") <|
  .note (.rem "the slow function elsewhere") <|
  .ite (pq64FastIR (.bits64 (v# 1)) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    -- [a, y, x]; [x, a, y, x]
    (.let_ "a" (.f64 w1024)
    (.let_ "" (v# 2)
    (.note (.rem "(h, l) ~ log2(x) as a double-double") <|
     .unpack (names := ["h", "l"]) (l64KerNIR nf L)
    -- hn: [l, h, x, a, y, x]
    (.note (.rem "Renormalize: hn + ln = h + l") <| .let_ "hn" (.add64 (v# 1) (v# 0))
    -- ln: [hn, l, h, x, a, y, x]
    (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- th: [ln, hn, l, h, x, a, y, x]
    (.note (.rem "Product: th + tl ~ y log2(x)") <| .let_ "th" (.mul64 (v# 6) (v# 1))
    -- tl: [th, ln, hn, l, h, x, a, y, x]
    (.let_ "tl" (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1)))
    -- [tl, th, ln, hn, l, h, x, a, y, x]
    (.note (.rem "Only |th| < 1020 is handled here: the result is normal") <|
     .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x408fe00000000000#64))
      (.let_ "" (v# 1)
      (.note (.rem "exp2 kernel on th: 2^th = 2^ie (thp + fl), ie held in sb above bit 12") <|
       .unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, ...]
      (.note (.rem "Apply tl, then add ie to the exponent field of thp + flp") <|
       .let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      (.ofBits64 (.and (.iadd (.bits64 (.add64 (v# 3) (v# 0))) (.shl (.shr (v# 1) 12) 52))
        (.word 0x7fffffffffffffff#64))))))
      (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody (.tcons (v# 9)
        (.tcons (v# 8) .tnil)))))))))))
    (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- Fast wrapper for `pown_p0`: positive finite `x` and `n ≠ 0` call `mag` directly without shell
branches; everything else calls `slowName`. -/
def pownP0FastIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64)
    (slowName : String) : Exp [.u64, .f64] .f64 :=
  .note (.rem "Positive finite x and n != 0: |x|^n from the core, with no special cases") <|
  .ite (pq64FastNP0IR (.bits64 (v# 1)) (v# 0))
    (.ofBits64 (mag (.bits64 (v# 1)) (v# 0)))
    (.call (ps := [.f64, .u64]) (params := ["x", "n"]) slowName .cold (pownIR mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-! ## Core equivalence -/

private theorem pdMagW_on_fast (nf : Bool) (L : L64Words) (E : E64Words) {x y : Binary64}
    (hx_norm : 0x0010000000000000 ≤ (word64 x).toNat)
    (hy_big : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat)
    (hth : (word64 (y * ((l64KerN nf L x (d64 w1024)).1 + (l64KerN nf L x (d64 w1024)).2)) &&&
      0x7fffffffffffffff#64).toNat < (0x408fe00000000000#64).toNat) :
    let r := l64KerN nf L x (d64 w1024)
    let hn := r.1 + r.2
    let ln := (r.1 - hn) + r.2
    let th := y * hn
    let tl := pdTP nf y hn th + y * ln
    let k := pdEK nf E th
    let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
    pdMagW nf L E (word64 x) y =
      (word64 (k.1 + fl') + ((k.2.2 >>> 12) <<< 52)) &&& 0x7fffffffffffffff#64 := by
  obtain ⟨h1, h2, h3, h4⟩ := th_lt_1020_spec hth
  have hnsub : ¬ (word64 x).toNat < wMinN.toNat := by
    simp only [show wMinN.toNat = 0x0010000000000000 from rfl]; omega
  unfold pdMagW pdMagWord
  simp only [hy_big, hnsub, ofW64_word64, decide_true, decide_false, Bool.false_eq_true,
    ite_true, ite_false]
  rw [h1, h2, h3, h4]
  simp only [↓reduceIte, Bool.false_eq_true]

/-! ## Public equivalence theorems -/

private theorem powP0FastIR_eq (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    {slowBody : Exp [.f64, .f64] .f64}
    (hslow : ∀ x y, pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true →
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
        ofW64 (pdMagW nf L E (word64 x) y))
    (x y : Binary64) :
    (powP0FastIR nf L E slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  have hc : ∀ (x' y' : Binary64),
      (Exp.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody (.tcons (v# 1)
        (.tcons (v# 0) .tnil))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y' (.cons x' .nil)) =
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y' (.cons x' .nil)) := fun _ _
        => rfl
  unfold powP0FastIR
  simp only [pq64FastIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdTPIR_eval, pdEKIR_eval, pdMAIR_eval]
  change (if pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) then _ else
    slowBody.evalP _ (.cons y (.cons x .nil))) = _
  by_cases hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth
    · obtain ⟨hx1, _, _, _, hy2⟩ := pq64FastW_spec hf
      rw [hslow x y hf, pdMagW_on_fast nf L E hx1 hy2 (of_decide_eq_true hth)]
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem powP0Fast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64)
    (hm : PdMagOK mag (pdMagW nf L E)) (x y : Binary64) :
    (powP0FastIR nf L E slowName (powIR mag)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) = powG (pdMagW nf L E) x y := by
  rw [powP0FastIR_eq nf L E slowName (fun x y hf => by rw [powIR_eval hm, powG_on_fast hf]),
    powIR_eval hm]

theorem powrP0Fast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64)
    (hm : PdMagOK mag (pdMagW nf L E)) (x y : Binary64) :
    (powP0FastIR nf L E slowName (powrIR mag)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) = powrG (pdMagW nf L E) x y := by
  rw [powP0FastIR_eq nf L E slowName (fun x y hf => by rw [powrIR_eval hm, powrG_on_fast hf]),
    powrIR_eval hm]

theorem pownP0Fast_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64}
    {magF : BitVec 64 → BitVec 64 → BitVec 64} (hm : PnMagOK mag magF) (slowName : String)
    (x : Binary64) (n : BitVec 64) :
    (pownP0FastIR mag slowName).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n
      (.cons x .nil)) =
      pownG magF x n := by
  have hslow := pownIR_eval hm x n
  unfold pownP0FastIR
  simp only [pq64FastNP0IR, Exp.evalP, Env.get, hm]
  change (if pq64FastNP0W (word64 x) n then ofW64 (magF (word64 x) n)
    else (pownIR mag).evalP _ (.cons n (.cons x .nil))) = _
  rw [hslow]
  by_cases hf : pq64FastNP0W (word64 x) n = true
  · obtain ⟨hx1, hx2, hne0⟩ := pq64FastNP0W_spec hf
    simp only [hf, ↓reduceIte, pownG_on_fast hx1 hx2 hne0]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

end Mathri.Pow
