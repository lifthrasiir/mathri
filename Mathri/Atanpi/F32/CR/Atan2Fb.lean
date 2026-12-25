/-
The fallback of the binary32 `atan2pi` programs: on `0 < a ≤ b` (the binary64 values of `|y|`,
`|x|`, swapped when `inv`) and `xpos`, a binary64 in the cell of the 25-bit grid that holds
`v = G/π`, `G` the magnitude of `atan2(y, x)` (or `v` itself when it is a binary32):

    a = b                        → 1/4 (x > 0) or 3/4: exact
    q0 = a/b < 2^-40, unless x > 0 and |y| ≤ |x|
                                 → 1/2 - 2^-42, 1/2 + 2^-42 or 1 - 2^-42: `v` lies within `2^-41` of
                                   `1/2` or `1`, on the side of the constant
    otherwise                    → the accurate path on `a' = a·2^k`, `k = 976 - E(q0)` for x > 0,
                                   |y| ≤ |x| and `E(q0) < 976` (`a'/b ∈ [2^-47, 2^-46)`), else
                                   `k = 0`: the truncated word `t` and the rounded word `r` of
                                   `v' ≈ atan2(a', b)/π`, and the binary64 word
                                   `(t + r)·2^28 + 896·2^52 + 2^27 - k·2^52`

(`Mathri.Atanpi.rep_cell`). The scaling by `2^k` keeps `atan(a'/b)/π` within `2^-89` (relative)
of `2^k·v`.
-/
module

public import Mathri.Atanpi.F32.CR.Atan2Acc

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (ArcAccData)
open Mathri.Atan2 (a2fAccIRG outRN outT)

/-- `1/4`, `3/4`. -/
def wQ1d : Nat := 0x3fd0000000000000
def wQ3d : Nat := 0x3fe8000000000000

/-- `1/2 - 2^-42`, `1/2 + 2^-42`, `1 - 2^-42`. -/
def wNB1 : Nat := 0x3fdffffffffff000
def wNB2 : Nat := 0x3fe0000000000800
def wNB3 : Nat := 0x3feffffffffff800

/-- `2^-40`. -/
def w2m40 : Nat := 0x3d70000000000000

/-- `896·2^52 + 2^27`: a binary32 word `t` as `t·2^29 + 896·2^52` is the same value in binary64. -/
def wRepC : BitVec 64 := 0x3800000008000000#64

/-- The words of the accurate path's arguments. -/
def accEnvW (wa wb : BitVec 64) (xpos inv : Bool) : Env [.u64, .u64, .u64, .u64] :=
  .cons wa (.cons wb (.cons (if xpos then 0#64 else 1#64) (.cons (if inv then 1#64 else 0#64) .nil)))

/-- The shift `k·2^52` of the exponent of `a`. -/
def a2pKs (q0 : Binary64) (xpos inv : Bool) : BitVec 64 :=
  let E := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q0) >>> 52
  if xpos then
    (if inv then 0#64 else if decide (E.toNat < (976#64).toNat) then (976#64 - E) <<< 52 else 0#64)
  else 0#64

/-- The threshold of the constants near `1/2` and `1`: none for `x > 0`, `|y| ≤ |x|`. -/
def a2pThr (xpos inv : Bool) : Binary64 :=
  if xpos then (if inv then f64w w2m40 else f64w 0) else f64w w2m40

/-- The constants near `1/2` and `1`. -/
def a2pNear (xpos inv : Bool) : Binary64 :=
  if xpos then f64w wNB1 else if inv then f64w wNB2 else f64w wNB3

/-- **The fallback** (the model), with the bodies `BT`, `BR` of the accurate path (truncated, to
nearest). -/
def a2pFbFB (pool : Nat → Binary32) (BT BR : Exp [.u64, .u64, .u64, .u64] .u32) (a b : Binary64)
    (xpos inv : Bool) : Binary64 :=
  if decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)) then
    (if xpos then f64w wQ1d else f64w wQ3d)
  else if decide (a / b < a2pThr xpos inv) then a2pNear xpos inv
  else
    let ks := a2pKs (a / b) xpos inv
    let wa := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) + ks
    let wb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)
    let T := BT.evalP pool (accEnvW wa wb xpos inv)
    let R := BR.evalP pool (accEnvW wa wb xpos inv)
    ExecFloat.Binary.ofNatBits ((((T.setWidth 64 + R.setWidth 64) <<< 28) + wRepC - ks).toNat)

/-- **The fallback**, in a context `[a, b, xpos, inv, …]`, with the bodies `BT`, `BR` of the
accurate path as the cold functions `atan2pif_accurate_t`, `atan2pif_accurate`. -/
def a2pFbIRB (BT BR : Exp [.u64, .u64, .u64, .u64] .u32) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .bool :: .bool :: Γ) .f64 :=
  .note
      (.rem "Fallback: a double in the right cell of atan2(y, x)/pi. a = b: exactly 1/4 or 3/4.") <|
  .ite (.eq (.bits64 (v# 0)) (.bits64 (v# 1)))
    (.ite (v# 2) (.f64 wQ1d) (.f64 wQ3d))
    -- [q0, a, b, xpos, inv, …]
    (.let_ "q0" (.div64 (v# 0) (v# 1))
      (.note (.rem "a/b < 2^-40 (not for x > 0, |y| <= |x|): the value is just off 1/2 or 1.") <|
      .ite (.lt64 (v# 0) (.ite (v# 3) (.ite (v# 4) (.f64 w2m40) (.f64 0)) (.f64 w2m40)))
        (.ite (v# 3) (.f64 wNB1) (.ite (v# 4) (.f64 wNB2) (.f64 wNB3)))
        -- [E, q0, a, b, xpos, inv, …]
        (.note
            (.rem "\nOtherwise run the accurate path on a * 2^k and b, then scale back by 2^-k;") <|
        .note
          (.rem "k = 976 - exponent(q0) for a small quotient, x > 0 and |y| <= |x|, else 0.") <|
        .let_ "E" (.shr (.bits64 (v# 0)) 52)
        -- [ks, E, q0, a, b, xpos, inv, …]
        (.let_ "ks" (.ite (v# 4) (.ite (v# 5) (.word 0#64)
            (.ite (.ult (v# 0) (.word 976#64)) (.shl (.isub (.word 976#64) (v# 0)) 52) (.word 0#64)))
            (.word 0#64))
        -- [wa, ks, E, q0, a, b, xpos, inv, …]
        (.let_ "wa" (.iadd (.bits64 (v# 3)) (v# 0))
        -- [t, wa, ks, E, q0, a, b, xpos, inv, …]
        (.let_ "t" (.note
            (.rem "Truncated and nearest binary32 words t, r of the accurate value.") <|
          .call (ps := [.u64, .u64, .u64, .u64]) (params := ["inv", "xneg", "wb", "wa"])
            "atan2pif_accurate_t" .cold BT
            (.tcons (.ite (v# 7) (.word 1#64) (.word 0#64)) (.tcons (.ite (v# 6) (.word 0#64) (.word 1#64))
              (.tcons (.bits64 (v# 5)) (.tcons (v# 0) .tnil)))))
        -- [r, t, wa, ks, E, q0, a, b, xpos, inv, …]
        (.let_ "r" (.call (ps := [.u64, .u64, .u64, .u64]) (params := ["inv", "xneg", "wb", "wa"])
            "atan2pif_accurate" .cold BR
            (.tcons (.ite (v# 8) (.word 1#64) (.word 0#64)) (.tcons (.ite (v# 7) (.word 0#64) (.word 1#64))
              (.tcons (.bits64 (v# 6)) (.tcons (v# 1) .tnil)))))
        (.note
          (.rem "Binary64 (t + r)*2^28 + 896*2^52 + 2^27 - k*2^52: the mean, in binary64 form.") <|
          .ofBits64 (.isub (.iadd (.shl (.iadd (.zext (v# 1)) (.zext (v# 0))) 28) (.word wRepC))
          (v# 3))))))))))

theorem a2pFbIRB_eval (pool : Nat → Binary32) (BT BR : Exp [.u64, .u64, .u64, .u64] .u32)
    {Γ : List Ty} (a b : Binary64) (xpos inv : Bool) (ρ : Env Γ) :
    (a2pFbIRB BT BR).evalP pool (.cons a (.cons b (.cons xpos (.cons inv ρ)))) =
      a2pFbFB pool BT BR a b xpos inv := by
  unfold a2pFbIRB a2pFbFB a2pKs a2pThr a2pNear accEnvW
  cases xpos <;> cases inv <;> rfl

/-- The bodies of the accurate path. -/
abbrev a2pBT (D : ArcAccData) : Exp [.u64, .u64, .u64, .u64] .u32 :=
  a2fAccIRG (outPiG D outT) D [.u64, .u64, .u64, .u64]
abbrev a2pBR (D : ArcAccData) : Exp [.u64, .u64, .u64, .u64] .u32 :=
  a2fAccIRG (outPiG D outRN) D [.u64, .u64, .u64, .u64]

end Mathri.Atanpi
