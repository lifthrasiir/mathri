/-
The correctly rounded binary64 `sinh` as a MathriIR program, and its Lean model, around its two
accurate paths (any `acc` words → binary64, `Mathri.Exp2.AccIR`). The shell is `p0`'s
(`Mathri.Sinh.sinhG`) with the polynomial up to `1/16` instead of `1/8`:

    ax < 0x3e50000000000000 (|x| < 2^-26)   → x
    otherwise r on a = |x|, then r for ux < 2^63 and -r otherwise:
      ax < 0x3fb0000000000000 (a < 1/16)    → the polynomial path
      ax < 0x403a000000000000 (a < 26)      → the middle path
      ax < 0x408633ce8fb9f87e               → `cosh`'s big path (`Mathri.Sinh.chBigCRF`)
      ax ≤ 0x7ff0000000000000               → +∞
      otherwise                             → NaN

The fast paths are `p0`'s kept as a pair `(h, l)` before their last addition, then Ziv's test
(`Mathri.Sinh.zivEF`) with a width that follows the error: the polynomial's `(a, n)`,
`n = (a·a²)·q`, with `n·2^-50`; the middle path's `(s, e + (fl⁺·q⁺ - fl⁻·q⁻))` with `s = P - N`,
`e = (P - s) - N`, with `P·2^-61`; the big path is `cosh`'s, whose pair approximates `sinh a` as well
as `cosh a` there. On failure the polynomial path calls the
accurate path `accS` on the word of `a`, the others `accB`.
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.CR.FastFn
public import Mathri.Sinh.F64.SinhFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- `1/16`: below it, the polynomial. -/
def wPolyShCR : BitVec 64 := 0x3fb0000000000000#64

/-- The whole function around the paths on `a = |x|`. -/
def sinhCRG (poly mid big : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < wTinySh64.toNat then x
  else
    let r :=
      if ax.toNat < wPolyShCR.toNat then poly (ExecFloat.Binary.ofNatBits ax.toNat)
      else if ax.toNat < wMidCh64.toNat then mid (ExecFloat.Binary.ofNatBits ax.toNat)
      else if ax.toNat < wHiCh64.toNat then big (ExecFloat.Binary.ofNatBits ax.toNat)
      else if ax.toNat < wInf1.toNat then ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
    if ux.toNat < (0x8000000000000000#64).toNat then r else -r

/-- The whole program around the paths (on `a` on top of `[ax, ux, x]`), as `sinhCRG`. -/
def sinhCRIRG (poly mid big : Exp [.f64, .u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "Correctly rounded sinh. ux = bits of x, ax = bits of |x|.") <|
  .let_ "ux" (.bits64 (.var .zero))
  (.let_ "ax" (.and (.var .zero) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.note (.rem "|x| < 2^-26: sinh x rounds to x. Else r = sinh |x|, then restore the sign") <|
  .ite (.ult (.var .zero) (.word wTinySh64))
    (.flag .underflow (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero))))
    -- [r, ax, ux, x]
    (.let_ "r"
      (.note (.rem "a < 1/16: polynomial; a < 26: two exps; else one exp, infinity or NaN") <|
      .ite (.ult (.var .zero) (.word wPolyShCR)) (.let_ "a" (.ofBits64 (.var .zero)) poly)
        (.ite (.ult (.var .zero) (.word wMidCh64)) (.let_ "a" (.ofBits64 (.var .zero)) mid)
          (.ite (.ult (.var .zero) (.word wHiCh64)) (.let_ "a" (.ofBits64 (.var .zero)) big)
            (.ite (.ult (.var .zero) (.word wInf1))
              -- overflow unless x is infinite: x·2^1000, or its square,
              -- overflows for a finite |x| > 709
              (.flag .overflow (.mul64 (.var (.succ (.succ .zero))) (.f64 0x7e70000000000000))
                (.ofBits64 (.word 0x7ff0000000000000#64)))
              (.ofBits64 (.word 0x7ff8000000000000#64))))))
      (.ite (.ult (.var (.succ (.succ .zero))) (.word 0x8000000000000000#64)) (.var .zero)
        (.neg64 (.var .zero))))))

theorem sinhCRIRG_eval {poly mid big : Exp [.f64, .u64, .u64, .f64] .f64}
    {polyF midF bigF : Binary64 → Binary64}
    (hp : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      poly.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = polyF a)
    (hm : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      mid.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = midF a)
    (hb : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      big.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = bigF a) (x : Binary64) :
    (sinhCRIRG poly mid big).eval (.cons x .nil) = sinhCRG polyF midF bigF x := by
  unfold sinhCRIRG sinhCRG Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hp, hm, hb]

/-! ## The fast paths -/

/-- The polynomial path, `2^-26 ≤ a < 1/16`. -/
def shPolyCRF (acc : BitVec 64 → Binary64) (a : Binary64) : Binary64 :=
  let a2 := a * a
  let n := a * a2 * (d64 wS3d + a2 * (d64 wS5d + a2 * (d64 wS7d + a2 * d64 wS9d)))
  zivEF id acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) a n (n * d64 wE50)

/-- The middle path, `1/16 ≤ a < 26`. -/
def shMidCRF (E : E64eWords) (acc : BitVec 64 → Binary64) (a : Binary64) : Binary64 :=
  let rp := efKer64F E a
  let rn := efKer64F E (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  let s := P - N
  zivEF id acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) s
    (P - s - N + (rp.2.1 * qp - rn.2.1 * qn)) (P * d64 wE61)

/-- The middle path around any kernel: `shMidCRF E` is `shMidCRK (efKer64F E)`. -/
def shMidCRK (ker : Ker64) (acc : BitVec 64 → Binary64) (a : Binary64) : Binary64 :=
  let rp := ker a
  let rn := ker (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  let s := P - N
  zivEF id acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) s
    (P - s - N + (rp.2.1 * qp - rn.2.1 * qn)) (P * d64 wE61)

theorem shMidCRF_eq (E : E64eWords) : shMidCRF E = shMidCRK (efKer64F E) := rfl

/-- The polynomial path on `a` on top of the context. -/
def shPolyCRIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [a2, a, …]
  .note (.rem "Small path: sinh a ~ a + n, n = a a^2 q(a^2) (odd Taylor terms up to a^9)") <|
  .let_ "a2" (.mul64 (.var .zero) (.var .zero))
  -- [n, a2, a, …]
  (.let_ "n" (.mul64 (.mul64 (.var (.succ .zero)) (.var .zero))
      (.add64 (.f64 wS3d) (.mul64 (.var .zero) (.add64 (.f64 wS5d) (.mul64 (.var .zero)
        (.add64 (.f64 wS7d) (.mul64 (.var .zero) (.f64 wS9d))))))))
  -- [e, n, a2, a, …]
  (.note (.rem "Ziv test on a + n, error bound e = n 2^-50") <|
  .let_ "e" (.mul64 (.var .zero) (.f64 wE50))
  -- [lb, e, n, a2, a, …]
  (.let_ "lb" (.add64 (.var (.succ (.succ (.succ .zero)))) (.sub64 (.var (.succ .zero)) (.var .zero)))
  -- [ub, lb, e, n, a2, a, …]
  (.let_ "ub" (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (.var (.succ .zero))) (.bits64 (.var .zero))))
    (.let_ "w" (.bits64 (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (acc _))
    (.var (.succ .zero)))))))

/-- The middle path on `a` on top of the context. -/
def shMidCRIR (E : E64eWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [sbp, flp, thp, a, …]
  .note (.rem "Middle sinh path: sinh a = (e^a - e^-a) / 2 from two exp kernels.") <|
  .unpack (names := ["thp", "flp", "sbp"]) (efKer64FIR E)
  -- [na, sbp, flp, thp, a, …]
  (.let_ "na" (.neg64 (.var (.succ (.succ (.succ .zero)))))
  -- [sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.unpack (names := ["thn", "fln", "sbn"]) (efKer64FIR E)
  -- [qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "q = 2^(ie-1), by the exponent; P = thp qp and N = thn qn are exact") <|
  .let_ "qp" (scaleIR (.f64 wHalf64) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- [qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "qn" (scaleIR (.f64 wHalf64) (.var (.succ .zero)))
  -- [P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "P" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ .zero)))
  -- [N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "N" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)))
  -- [s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "s + l ~ sinh a: s + e = P - N (Fast2Sum), l adds the low parts") <|
  .let_ "s" (.sub64 (.var (.succ .zero)) (.var .zero))
  -- [e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "e" (.sub64 (.sub64 (.var (.succ (.succ .zero))) (.var .zero)) (.var (.succ .zero)))
  -- [l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "l" (.add64 (.var .zero) (.sub64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ .zero))))))))
  -- [ee, l, e, s, N, P, …]
  (.note (.rem "Ziv test, error bound ee = P 2^-61: done if both ends round alike") <|
  .let_ "ee" (.mul64 (.var (.succ (.succ (.succ (.succ .zero))))) (.f64 wE61))
  -- [lb, ee, l, e, s, …]
  (.let_ "lb" (.add64 (.var (.succ (.succ (.succ .zero)))) (.sub64 (.var (.succ .zero)) (.var .zero)))
  -- [ub, lb, ee, l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "ub" (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (.var (.succ .zero))) (.bits64 (.var .zero))))
    (.let_ "w" (.bits64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
      (acc _))
    (.var (.succ .zero)))))))))))))))

theorem shPolyCRIR_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (shPolyCRIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = shPolyCRF accF a := by
  unfold AccIR at hacc
  simp only [shPolyCRIR, shPolyCRF, zivEF, Exp.evalP, hacc, Env.get, decide_eq_true_eq]
  rfl

private theorem shMidCRIR_eval (E : E64eWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (shMidCRIR E acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = shMidCRF E accF a := by
  have hk := efKer64FIR_Eval E
  unfold Ker64IR.Eval at hk
  unfold AccIR at hacc
  simp only [shMidCRIR, shMidCRF, zivEF, scaleIR, Exp.evalP, hk, hacc, Env.pushT, List.reverseAux,
    Env.get, decide_eq_true_eq]
  rfl

/-- `cr`, around the two accurate paths. -/
def sinhCRFnG (E : E64eWords) (accS accB : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1D :=
  ⟨name, sinhCRIRG (shPolyCRIR accS) (shMidCRIR E accB) (chBigCRIR E accB)⟩

theorem sinhCRFnG_run (E : E64eWords) {accS accB : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accSF accBF : BitVec 64 → Binary64} (hS : AccIR accS accSF) (hB : AccIR accB accBF)
    (name : String) (x : Binary64) :
    (sinhCRFnG E accS accB name).run x =
      sinhCRG (shPolyCRF accSF) (shMidCRF E accBF) (chBigCRF E accBF) x :=
  sinhCRIRG_eval (fun a ρ => shPolyCRIR_eval hS a ρ) (fun a ρ => shMidCRIR_eval E hB a ρ)
    (fun a ρ => chBigCRIR_eval E hB a ρ) x

end Mathri.Sinh
