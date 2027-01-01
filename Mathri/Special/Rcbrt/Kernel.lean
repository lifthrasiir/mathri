/-
The kernel of `rcbrtf` and `rcbrt` in round-to-nearest, on a normal binary64 `x`, with FMA or
without. With `a` the word of `|x|` and `E = a >> 52`, `x = ±2^(E - 1023)·M`:

    j = (a >> 45) & 127, k = ⌊E/3⌋, i = E - 3k, n = 128i + j
    t = M·R[j] - 1, |t| ≤ 299/65536          (the reciprocals of `Mathri.Cbrt.Data`)
    h = ±T[2n]·2^(341 - k), lam = T[2n + 1]     h·(1 + lam) ≈ ±∛(R[j]/2^i)·2^(341 - k)
    1/∛x ≈ h·(1 + lam)·(1 + t)^(-1/3) ≈ h + h·P

with `P = t·(c2·t + c1)` (`d2`) or, by Estrin's scheme,

    P = t⁴·(c6·t² + (c5·t + c4)) + (t²·(c3·t + c2) + (c1·t + lam))     (`d6`).
-/
module

public import Mathri.Cbrt.F64.CR.FastD6
public import Mathri.Special.Rcbrt.Data
public import Mathri.F64.MulAdd

@[expose] public section

namespace Mathri.Special.Rcbrt

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Cbrt (cbSig cbR)
open Mathri.Cbrt.F64 (dK dN wNeg1 dSigIR dRIR)

/-- `h`. -/
def rH (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((Data.T.getD (((dN w).setWidth 32).toNat % Data.T.length) 0 + ((341#64 - dK w) <<< 52)) |||
      (w &&& 0x8000000000000000#64)).toNat

/-- `lam`. -/
def rL (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (Data.T.getD (((dN w + 1#64).setWidth 32).toNat % Data.T.length) 0).toNat

/-- `t`. -/
def rT (b : Bool) (w : BitVec 64) : Binary64 := ma b (cbSig w) (cbR w) (d64 wNeg1)

/-- The `P` of degree 2. -/
def p2 (b : Bool) (t : Binary64) : Binary64 := t * ma b (d64 Data.w2_2) t (d64 Data.w2_1)

/-- The `P` of degree 6. -/
def p6 (b : Bool) (t lam : Binary64) : Binary64 :=
  ma b (t * t * (t * t)) (ma b (d64 Data.w6_6) (t * t) (ma b (d64 Data.w6_5) t (d64 Data.w6_4)))
    (ma b (t * t) (ma b (d64 Data.w6_3) t (d64 Data.w6_2)) (ma b (d64 Data.w6_1) t lam))

/-- The degree of the polynomial. -/
inductive Deg | d2 | d6

/-- The kernel on the word `w` of a normal `x`. -/
def rV (b : Bool) (w : BitVec 64) : Deg → Binary64
  | .d2 => ma b (rH w) (p2 b (rT b w)) (rH w)
  | .d6 => ma b (rH w) (p6 b (rT b w) (rL w)) (rH w)

/-- The result in the context `[t, h, 2n, …]`. -/
def rVIR {Γ : List Ty} (b : Bool) : Deg → Exp (.f64 :: .f64 :: .u64 :: Γ) .f64
  | .d2 => maIR b (v# 1) (.mul64 (v# 0) (maIR b (.f64 Data.w2_2) (v# 0) (.f64 Data.w2_1))) (v# 1)
  | .d6 =>
    -- t2: [t2, t, h, 2n, …]
    .let_ "t2" (.mul64 (v# 0) (v# 0))
      (maIR b (v# 2) (maIR b (.mul64 (v# 0) (v# 0))
        (maIR b (.f64 Data.w6_6) (v# 0) (maIR b (.f64 Data.w6_5) (v# 1) (.f64 Data.w6_4)))
        (maIR b (v# 0) (maIR b (.f64 Data.w6_3) (v# 1) (.f64 Data.w6_2))
          (maIR b (.f64 Data.w6_1) (v# 1)
            (.ofBits64 (.table "" Data.T (.trunc (.iadd (v# 3) (.word 1#64)))))))) (v# 2))

/-- The lets of the reduction in the context `[a, w, …]`, `w` the word of a normal `x` and `a` that of `|x|`,
down to `h`; `tail` in the context `[h, 2n, j, k, E, a, w, …]`. -/
def hLetsIR {Γ : List Ty} {τ : Ty}
    (tail : Exp (.f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: Γ) τ) :
    Exp (.u64 :: .u64 :: Γ) τ :=
  -- E: [E, a, w, …]
  .let_ "E"
    (.note (.rem "|x| = M * 2^(E - 1023), E = 3*k + i, j = top 7 fraction bits, M in [1, 2).")
      (.shr (v# 0) 52))
  -- k: [k, E, a, w, …]
  (.let_ "k" (.shr (.imul (v# 0) (.word 0x5556#64)) 16)
  -- j: [j, k, E, a, w, …]
  (.let_ "j" (.and (.shr (v# 3) 45) (.word 127#64))
  -- n2: [2n, j, k, E, a, w, …]
  (.let_ "n2" (.shl (.iadd (.shl (.isub (v# 2) (.imul (v# 1) (.word 3#64))) 7) (v# 0)) 1)
  -- h: [h, 2n, j, k, E, a, w, …]
  (.let_ "h" (.note (.rem "h = +-cbrt(R[j]/2^i) * 2^(341 - k), from the table pair of i, j.") <|
      .ofBits64 (.or
      (.iadd (.table "" Data.T (.trunc (v# 0))) (.shl (.isub (.word 341#64) (v# 2)) 52))
      (.and (v# 5) (.word 0x8000000000000000#64))))
    tail))))

/-- The kernel in the context `[a, w, …]`, `w` the word of a normal `x` and `a` that of `|x|`. -/
def kerIR {Γ : List Ty} (b : Bool) (d : Deg) : Exp (.u64 :: .u64 :: Γ) .f64 :=
  hLetsIR
  -- t: [t, h, 2n, j, k, E, a, w, …]
  (.let_ "t" (.note
      (.rem "t = M*R[j] - 1, |t| <= 299/65536; the result is h*(1 + t)^(-1/3), by a polynomial.")
      (maIR b dSigIR dRIR (.f64 wNeg1)))
    (rVIR b d))

/-- **The kernel is its model.** -/
theorem kerIR_eval {Γ : List Ty} (b : Bool) (d : Deg) (w : BitVec 64) (ρ : Env Γ) :
    (kerIR b d).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (w &&& 0x7fffffffffffffff#64) (.cons w ρ)) = rV b w d := by
  unfold kerIR hLetsIR
  simp only [Exp.evalP, Env.get]
  cases b <;> cases d <;> rfl

end Mathri.Special.Rcbrt
