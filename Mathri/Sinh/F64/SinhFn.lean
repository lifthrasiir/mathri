/-
The binary64 `sinh` as a MathriIR program, and its Lean model, on the kernel of the binary64 `exp`
(`Mathri.Exp.efKer64F`), next to `cosh` (`Mathri.Sinh.F64.Fn`):

    ux = bits(x), ax = ux & 0x7fffffffffffffff, a = ofBits(ax) = |x|
    ax < 0x3e50000000000000 (a < 2^-26) → x            (`sinh x` within `2^-54·x` of `x`; ±0)
    otherwise r on a, then r for ux < 2^63 and -r otherwise:
      ax < 0x3fc0000000000000 (a < 1/8)  → a + a·a²·(S3 + a²·(S5 + a²·(S7 + a²·S9)))
      ax < 0x403a000000000000 (a < 26)   → the middle path below
      ax < 0x408633ce8fb9f87e            → `cosh`'s big path (`chBigF`)
      ax ≤ 0x7ff0000000000000            → +∞ (from that word up, sinh a ≥ 2^1024; ±∞)
      otherwise                          → NaN

`S3 … S9` are the binary64 values nearest to `1/3!, 1/5!, 1/7!, 1/9!`. The middle path runs the
kernel on `a` and `-a`, as `cosh`'s, and subtracts:

    P = th⁺·q⁺;  N = th⁻·q⁻             exact, q± = 2^(ie± - 1)
    s = P - N;  e = (P - s) - N          Fast2Sum, P > N
    y = s + (e + (fl⁺·q⁺ - fl⁻·q⁻))      ≈ (e^a - e^-a)/2

On the big path `e^-a/2` is below `2^-74·sinh a`, so `cosh`'s path serves. The program needs FMA.
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- `2^-26`: below it, `x` itself. -/
def wTinySh64 : BitVec 64 := 0x3e50000000000000#64
/-- `1/8`: below it, the polynomial. -/
def wPolySh64 : BitVec 64 := 0x3fc0000000000000#64
/-- The coefficients: the binary64 values nearest to `1/6`, `1/120`, `1/5040` and `1/362880`. -/
def wS3d : Nat := 0x3fc5555555555555
def wS5d : Nat := 0x3f81111111111111
def wS7d : Nat := 0x3f2a01a01a01a01a
def wS9d : Nat := 0x3ec71de3a556c734

/-! ## The Lean model -/

/-- The odd polynomial, `1/8 > a ≥ 2^-26`. -/
def shPoly64F (a : Binary64) : Binary64 :=
  let a2 := a * a
  a + a * a2 * (d64 wS3d + a2 * (d64 wS5d + a2 * (d64 wS7d + a2 * d64 wS9d)))

/-- The middle path, `1/8 ≤ a < 26`. -/
def shMidF (E : E64eWords) (a : Binary64) : Binary64 :=
  let rp := efKer64F E a
  let rn := efKer64F E (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  let s := P - N
  s + ((P - s) - N + (rp.2.1 * qp - rn.2.1 * qn))

/-- The middle path around any kernel: `shMidF` is `shMidK (efKer64F E)`. -/
def shMidK (ker : Ker64) (a : Binary64) : Binary64 :=
  let rp := ker a
  let rn := ker (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  let s := P - N
  s + ((P - s) - N + (rp.2.1 * qp - rn.2.1 * qn))

theorem shMidF_eq (E : E64eWords) : shMidF E = shMidK (efKer64F E) := rfl

/-- The whole function around the paths on `a = |x|`. -/
def sinhG (poly mid big : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < wTinySh64.toNat then x
  else
    let r :=
      if ax.toNat < wPolySh64.toNat then poly (ExecFloat.Binary.ofNatBits ax.toNat)
      else if ax.toNat < wMidCh64.toNat then mid (ExecFloat.Binary.ofNatBits ax.toNat)
      else if ax.toNat < wHiCh64.toNat then big (ExecFloat.Binary.ofNatBits ax.toNat)
      else if ax.toNat < wInf1.toNat then ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
    if ux.toNat < (0x8000000000000000#64).toNat then r else -r

/-- `p0`. -/
abbrev sinhF64 (E : E64eWords) : Binary64 → Binary64 := sinhG shPoly64F (shMidF E) (chBigF E)

/-! ## The program -/

/-- The polynomial on `a` on top of the context. -/
def shPoly64IR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [a2, a, …]
  .note (.rem "|x| = a < 1/8: sinh a = a + a^3*(S3 + a^2*(S5 + a^2*(S7 + a^2*S9))), the Taylor") <|
  .note (.rem "series.") <|
  .let_ "a2" (.mul64 (.var .zero) (.var .zero))
  (.add64 (.var (.succ .zero))
    (.mul64 (.mul64 (.var (.succ .zero)) (.var .zero))
      (.add64 (.f64 wS3d) (.mul64 (.var .zero) (.add64 (.f64 wS5d) (.mul64 (.var .zero)
        (.add64 (.f64 wS7d) (.mul64 (.var .zero) (.f64 wS9d)))))))))

/-- The middle path on `a` on top of the context. -/
def shMidIR (E : E64eWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [sbp, flp, thp, a, …]
  .note (.rem "1/8 <= a < 26: sinh a = (e^a - e^-a)/2. The exp kernel returns (thp, flp, sbp)") <|
  .note (.rem "for a, with thp + flp the mantissa of e^a and sbp holding its exponent.") <|
  .unpack (names := ["thp", "flp", "sbp"]) (efKer64FIR E)
  -- [na, sbp, flp, thp, a, …]
  (.note (.rem "\nThe same kernel at -a.") <|
   .let_ "na" (.neg64 (.var (.succ (.succ (.succ .zero)))))
  -- [sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.unpack (names := ["thn", "fln", "sbn"]) (efKer64FIR E)
  -- [qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "qp, qn: half of the two powers of two, so P = thp*qp and N = thn*qn are exact.") <|
   .let_ "qp" (scaleIR (.f64 wHalf64) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- [qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "qn" (scaleIR (.f64 wHalf64) (.var (.succ .zero)))
  -- [P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "P" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ .zero)))
  -- [N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "N" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)))
  -- [s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "s = P - N and e its error (Fast2Sum, P > N); then add the low parts flp*qp -") <|
   .note (.rem "fln*qn.") <|
   .let_ "s" (.sub64 (.var (.succ .zero)) (.var .zero))
  -- [e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "e" (.sub64 (.sub64 (.var (.succ (.succ .zero))) (.var .zero)) (.var (.succ .zero)))
  (.add64 (.var (.succ .zero)) (.add64 (.var .zero) (.sub64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ .zero)))))))))))))))))

/-- The whole program around the paths (on `a` on top of `[ax, ux, x]`), as `sinhG`. -/
def sinhIRG (poly mid big : Exp [.f64, .u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "sinh is odd: compute on a = |x|, then give the result the sign of x.") <|
  .let_ "ux" (.bits64 (.var .zero))
  (.let_ "ax" (.and (.var .zero) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.note (.rem "a < 2^-26: sinh x rounds to x.") <|
   .ite (.ult (.var .zero) (.word wTinySh64))
    (.flag .underflow (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero))))
    -- [r, ax, ux, x]
    (.note (.rem "\nr = sinh(a) by range: a < 1/8 polynomial, a < 26 difference of") <|
     .note (.rem "exponentials, then the large path (e^-a is negligible), +Inf from overflow") <|
     .note (.rem "on, NaN for NaN.") <|
     .let_ "r"
      (.ite (.ult (.var .zero) (.word wPolySh64)) (.let_ "a" (.ofBits64 (.var .zero)) poly)
        (.ite (.ult (.var .zero) (.word wMidCh64)) (.let_ "a" (.ofBits64 (.var .zero)) mid)
          (.ite (.ult (.var .zero) (.word wHiCh64)) (.let_ "a" (.ofBits64 (.var .zero)) big)
            (.ite (.ult (.var .zero) (.word wInf1))
              -- overflow unless x is infinite: x·2^1000, or its square,
              -- overflows for a finite |x| > 709
              (.flag .overflow (.mul64 (.var (.succ (.succ .zero))) (.f64 0x7e70000000000000))
                (.ofBits64 (.word 0x7ff0000000000000#64)))
              (.ofBits64 (.word 0x7ff8000000000000#64))))))
      (.note (.rem "Restore the sign of x.") <|
       .ite (.ult (.var (.succ (.succ .zero))) (.word 0x8000000000000000#64)) (.var .zero)
        (.neg64 (.var .zero))))))

theorem shPoly64IR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (shPoly64IR (Γ := Γ)).evalP pool (.cons a ρ) = shPoly64F a := by
  simp only [shPoly64IR, Exp.evalP, Env.get]
  rfl

private theorem shMidIR_eval (E : E64eWords) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (shMidIR E).evalP pool (.cons a ρ) = shMidF E a := by
  have hk := efKer64FIR_Eval E
  unfold Ker64IR.Eval at hk
  simp only [shMidIR, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get]
  rfl

theorem sinhIRG_eval {poly mid big : Exp [.f64, .u64, .u64, .f64] .f64}
    {polyF midF bigF : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      poly.evalP pool (.cons a ρ) = polyF a)
    (hm : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      mid.evalP pool (.cons a ρ) = midF a)
    (hb : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      big.evalP pool (.cons a ρ) = bigF a) (x : Binary64) :
    (sinhIRG poly mid big).eval (.cons x .nil) = sinhG polyF midF bigF x := by
  unfold sinhIRG sinhG Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hp, hm, hb]

/-- `p0` as a function. -/
def sinhFn64 (E : E64eWords) (name : String) : Fn1D :=
  ⟨name, sinhIRG shPoly64IR (shMidIR E) (chBigIR E)⟩

theorem sinhFn64_run (E : E64eWords) (name : String) (x : Binary64) :
    (sinhFn64 E name).run x = sinhF64 E x :=
  sinhIRG_eval (fun pool a ρ => shPoly64IR_eval pool a ρ) (fun pool a ρ => shMidIR_eval E pool a ρ)
    (fun pool a ρ => chBigIR_eval E pool a ρ) x

end Mathri.Sinh
