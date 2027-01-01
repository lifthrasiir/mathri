/-
The short kernel of `pow_p12` and `pow_p25` in any rounding mode `m`: the logarithm of `Mathri.Pow.F64.Lite.p12` in
one binary64, and an exponential of degree 4,

    l = fma(r², Q(r), fma(r, C1, s)) ≈ log2 x,  t = y·l
    v = t + 1.5·2^44, q = t - (v - 1.5·2^44)                |q| ≤ 1/256 in every mode
    2^t ≈ T + T·(q·P(q)),  P(q) = (c1 + c2·q) + q²·(c3 + c4·q)

Adding `1.5·2^44` rounds `t` to a multiple of `1/256` next to it on the side of the mode, so `q` is up to a whole
step long and `P` has one degree more than in round-to-nearest. Where `|t| < 448` the result is within `2^12` ulp; where
`|t| ≥ 1080` it is `0` or `∞`; between, the faithful program runs, in a cold call.
-/
module

public import Mathri.Pow.F64.AnyMode.Fn
public import Mathri.Pow.F64.LiteTier
public import Mathri.Pow.F64.LiteRed

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.Lite

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (wAdd)
open Mathri.Exp2 (wSH44)
open Mathri.Pow.F64.Fs (wC1h P0)
open Mathri.Pow.F64.Dd (wK)
open Mathri.Pow.F64.Lite (p12)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `448`, and from `448` to `1080`. -/
def wA : BitVec 64 := 0x407c000000000000#64
def wF : BitVec 64 := 0x4090e00000000000#64

/-- `ln(2)^k/k!`. -/
def wP1 : Nat := 0x3fe62e42fefa39ef
def wP2 : Nat := 0x3fcebfbdff82c58f
def wP3 : Nat := 0x3fac6b08d704a0c0
def wP4 : Nat := 0x3f83b2ab6fba4e77

/-- On `[t, …]`: `2^t`. -/
def expIR (E : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "2^t = T*(1 + q*P(q)): T from the table, q the rest of t") <|
  .let_ "v" (.add64 (v# 0) (.f64 wSH44))
  (.let_ "q" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH44)))
  (.let_ "n" (.bits64 (v# 1))
  (.let_ "T" (.ofBits64 (.iadd (.shl (v# 0) 44) (.table "" E (.trunc (.shl (.and (v# 0) (.word 255#64)) 1)))))
  (.let_ "P" (.fma64 (.mul64 (v# 2) (v# 2)) (.fma64 (v# 2) (.f64 wP4) (.f64 wP3))
      (.fma64 (v# 2) (.f64 wP2) (.f64 wP1)))
  (.fma64 (v# 1) (.mul64 (v# 3) (v# 0)) (v# 1))))))

/-- On `[s, r, i, u, ix, x, y, x]`, from the reduction. -/
def workIR (E : List (BitVec 64)) (name : String) (slow : Exp [.f64, .f64] .f64) :
    Exp [.f64, .f64, .u64, .u64, .u64, .f64, .f64, .f64] .f64 :=
  .note (.rem "t = y*(s + log2(1 + r)) = y*log2 x") <|
  .let_ "r2" (.mul64 (v# 1) (v# 1))
  (.let_ "l" (.fma64 (v# 0) (p12.QIR (v# 2) (v# 0)) (.fma64 (v# 2) (.f64 wC1h) (v# 1)))
  (.let_ "t" (.mul64 (v# 8) (v# 0))
  (.let_ "at" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (v# 0) (.word wA)) true) (.let_ "" (v# 1) (expIR E))
    (.ite (.ult (v# 0) (.word wF))
      (.call (ps := [.f64, .f64]) (params := ["x", "y"]) name .cold slow (.tcons (v# 11) (.tcons (v# 10) .tnil)))
      (.ofBits64 (.ite (.lt64 (v# 1) (.f64 0)) (.word 0#64) (.word 0x7ff0000000000000#64))))))))

/-- On `[y, x]`. -/
def powIR (T E : List (BitVec 64)) (name : String) (slow : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .ite Mathri.Pow.F64.Fs.powG'
    (.let_ "" (v# 1) (Mathri.Pow.F64.Lite.ltInIR false T (workIR E name slow)))
    (.ofBits64 (.word 0x7ff8000000000000#64))

/-! ## The values -/

def qV (m : Mode) (r r2 : Binary64) : Binary64 :=
  fma64M m r2 (fma64M m r2 (d64 0xbfcec722e9e810e8) (fma64M m r (d64 0x3fd27776a586fa04) (d64 0xbfd71547652796d9)))
    (fma64M m r (d64 0x3fdec709dc3837ba) (d64 0xbfe71547652b82fe))

/-- `log2 x` from `r` and `s`. -/
def lV (m : Mode) (r s : Binary64) : Binary64 :=
  fma64M m (mul64M m r r) (qV m r (mul64M m r r)) (fma64M m r (d64 wC1h) s)

def pV (m : Mode) (q : Binary64) : Binary64 :=
  fma64M m (mul64M m q q) (fma64M m q (d64 wP4) (d64 wP3)) (fma64M m q (d64 wP2) (d64 wP1))

/-- `2^t`. -/
def expV (m : Mode) (E : List (BitVec 64)) (t : Binary64) : Binary64 :=
  let v := add64M m t (d64 wSH44)
  let T := Mathri.Pow.F64.Fs.fsT E v
  let q := sub64M m t (sub64M m v (d64 wSH44))
  fma64M m T (mul64M m q (pV m q)) T

/-- `s` of the reduction. -/
noncomputable def sM (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let u := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd
  ExecFloat.Binary.add
    (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits (0x4338000000000000#64 + (u >>> 52)).toNat) (d64 wK) m)
    (Mathri.Pow.F64.Dd.tabAt T ((((u >>> 44) &&& 255#64) <<< 2) + 3#64)) m

/-- The word of `|t|`. -/
def atW (t : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64

noncomputable def tV (m : Mode) (T : List (BitVec 64)) (x y : Binary64) : Binary64 :=
  mul64M m y (lV m (rM m true T x) (sM m T x))

theorem expIR_evalM (m : Mode) (E : List (BitVec 64)) {Γ : List Ty} (t : Binary64) (ρ : Env Γ) :
    (expIR E).evalM m P0 (.cons t ρ) = expV m E t := by
  unfold expIR expV pV Mathri.Pow.F64.Fs.fsT
  simp only [Exp.evalM, Env.get]

/-- What the program computes. -/
theorem powIR_evalM (m : Mode) (T E : List (BitVec 64)) (name : String) (slow : Exp [.f64, .f64] .f64)
    (x y : Binary64) : (powIR T E name slow).evalM m P0 (.cons y (.cons x .nil)) =
      if powDom x y = true then
        if (atW (tV m T x y)).toNat < wA.toNat then expV m E (tV m T x y)
        else if (atW (tV m T x y)).toNat < wF.toNat then slow.evalM m P0 (.cons y (.cons x .nil))
        else ExecFloat.Binary.ofNatBits (if tV m T x y < d64 0 then 0#64 else 0x7ff0000000000000#64).toNat
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
  unfold powIR workIR Mathri.Pow.F64.Lite.ltInIR p12
  simp only [Exp.evalM, Env.get, Env.pushT, expIR_evalM, decide_eq_true_eq]
  rfl

end Mathri.Pow.F64.AnyMode.Lite
