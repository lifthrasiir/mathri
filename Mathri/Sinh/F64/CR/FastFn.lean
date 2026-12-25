/-
The fast paths of the correctly rounded binary64 `cosh`: those of `p0` (`Mathri.Sinh.chMidF`,
`chBigF`) kept as a pair `(h, l)`, then Ziv's test (`Mathri.Sinh.ch_zivG`) with `e = h·2^-62` on the
middle path and `e = h·2^-61` on the big path (`chZivWF`):

    lb = h + (l - e);  ub = h + (l + e)
    lb = ub  → lb (middle path), or lb·2^(2·ie - 1) by the word (big path)
    else     → the accurate path on the word of a

The middle path's pair is `(s, e + (fl⁺·q⁺ + fl⁻·q⁻))`, the big path's `(hi, lo + m)`.
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.CR.Fn
public import Mathri.Sinh.F64.CR.Ziv

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- Ziv's test on `(h, l)`: `lb` when `lb = ub`, else the accurate path on `w`. -/
def chZivF (fin : Binary64 → Binary64) (acc : BitVec 64 → Binary64) (w : BitVec 64)
    (h l : Binary64) : Binary64 :=
  let e := h * d64 wE56
  let lb := h + (l - e)
  let ub := h + (l + e)
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then acc w else fin lb

/-- Ziv's test on `(h, l)` with `e = h·d64 wE`: `lb` when `lb = ub`, else the accurate path on `w`.
`chZivF` is the test with `wE56`, of `tanh`. -/
def chZivWF (wE : Nat) (fin : Binary64 → Binary64) (acc : BitVec 64 → Binary64) (w : BitVec 64)
    (h l : Binary64) : Binary64 :=
  let e := h * d64 wE
  let lb := h + (l - e)
  let ub := h + (l + e)
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then acc w else fin lb

/-- Ziv's test on `(h, l)` with the width `e` given: `lb` when `lb = ub`, else the accurate path on
`w` (`sinh`'s polynomial and middle paths, whose widths follow `n` and `P`). -/
def zivEF (fin : Binary64 → Binary64) (acc : BitVec 64 → Binary64) (w : BitVec 64)
    (h l e : Binary64) : Binary64 :=
  let lb := h + (l - e)
  let ub := h + (l + e)
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then acc w else fin lb

/-- The middle path, `a < 26`. -/
def chMidCRF (E : E64eWords) (acc : BitVec 64 → Binary64) (a : Binary64) : Binary64 :=
  let rp := efKer64F E a
  let rn := efKer64F E (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  let s := P + N
  chZivWF wE62 id acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) s
    (chErr P N s + (rp.2.1 * qp + rn.2.1 * qn))

/-- The scaling of the big path by the word `K = ie·2^52`. -/
def chScaleK (K : BitVec 64) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + K + K + 0xfff0000000000000#64).toNat

/-- The big path, `26 ≤ a`. -/
def chBigCRF (E : E64eWords) (acc : BitVec 64 → Binary64) (a : Binary64) : Binary64 :=
  let r := efKer64F E (a * d64 wHalf64)
  let hi := r.1 * r.1
  let lo := ExecFloat.Binary.fma r.1 r.1 (-hi)
  let m := r.2.1 * (r.1 + r.1 + r.2.1)
  chZivWF wE61 (chScaleK ((r.2.2 >>> 12) <<< 52)) acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a))
    hi (lo + m)

/-- The middle path around any kernel: `chMidCRF E` is `chMidCRK (efKer64F E)`. -/
def chMidCRK (ker : Ker64) (acc : BitVec 64 → Binary64) (a : Binary64) : Binary64 :=
  let rp := ker a
  let rn := ker (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  let s := P + N
  chZivWF wE62 id acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) s
    (chErr P N s + (rp.2.1 * qp + rn.2.1 * qn))

/-- The big path around any kernel and any `sq t = t² - RN(t²)`: `chBigCRF E` is
`chBigCRK (efKer64F E) fmaSq`. -/
def chBigCRK (ker : Ker64) (sq : Binary64 → Binary64) (acc : BitVec 64 → Binary64)
    (a : Binary64) : Binary64 :=
  let r := ker (a * d64 wHalf64)
  let hi := r.1 * r.1
  let lo := sq r.1
  let m := r.2.1 * (r.1 + r.1 + r.2.1)
  chZivWF wE61 (chScaleK ((r.2.2 >>> 12) <<< 52)) acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a))
    hi (lo + m)

theorem chMidCRF_eq (E : E64eWords) : chMidCRF E = chMidCRK (efKer64F E) := rfl

theorem chBigCRF_eq (E : E64eWords) : chBigCRF E = chBigCRK (efKer64F E) fmaSq := rfl

/-! ## The programs -/

/-- The middle path on `a` on top of the context. -/
def chMidCRIR (E : E64eWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [sbp, flp, thp, a, …]
  .note (.rem "Middle path (|x| < 26): cosh a = (e^a + e^-a) / 2 from two exp kernels.") <|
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
  (.note (.rem "s + l ~ cosh a: s + e = P + N (Fast2Sum), l adds the low parts") <|
  .let_ "s" (.add64 (.var (.succ .zero)) (.var .zero))
  -- [e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "e" (.ite (.lt64 (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.sub64 (.var (.succ (.succ .zero))) (.sub64 (.var .zero) (.var (.succ .zero))))
      (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.var (.succ (.succ .zero))))))
  -- [l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "l" (.add64 (.var .zero) (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ .zero))))))))
  -- [ee, l, e, s, …]
  (.note (.rem "Ziv test, error bound ee = s 2^-62: done if both ends round alike") <|
  .let_ "ee" (.mul64 (.var (.succ (.succ .zero))) (.f64 wE62))
  -- [lb, ee, l, e, s, …]
  (.let_ "lb" (.add64 (.var (.succ (.succ (.succ .zero)))) (.sub64 (.var (.succ .zero)) (.var .zero)))
  -- [ub, lb, ee, l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "ub" (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (.var (.succ .zero))) (.bits64 (.var .zero))))
    (.let_ "w" (.bits64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
      (acc _))
    (.var (.succ .zero)))))))))))))))

/-- The big path on `a` on top of the context. -/
def chBigCRIR (E : E64eWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [h, a, …]
  .note (.rem "Big path (a >= 26): e^-a is negligible; cosh a ~ (e^(a/2))^2 / 2.") <|
  .let_ "h" (.mul64 (.var .zero) (.f64 wHalf64))
  -- [sb, fl, th, h, a, …]
  (.unpack (names := ["th", "fl", "sb"]) (efKer64FIR E)
  -- [hi, sb, fl, th, …]
  (.note (.rem "(th + fl)^2 = hi + lo + m: hi + lo = th^2 exactly (FMA)") <|
  .let_ "hi" (.mul64 (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero))))
  -- [lo, hi, sb, fl, th, …]
  (.let_ "lo" (.fma64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ .zero)))) (.neg64 (.var .zero)))
  -- [m, lo, hi, sb, fl, th, …]
  (.let_ "m" (.mul64 (.var (.succ (.succ (.succ .zero)))) (.add64 (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ .zero))))))
  -- [K, m, lo, hi, sb, fl, th, h, a, …]
  (.let_ "K" (.shl (.shr (.var (.succ (.succ (.succ .zero)))) 12) 52)
  -- [t, K, m, lo, hi, sb, fl, th, h, a, …]
  (.let_ "t" (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero)))
  -- [ee, t, K, m, lo, hi, …]
  (.note (.rem "Ziv test, error bound ee = hi 2^-61; then scale by 2^(2 ie - 1)") <|
  .let_ "ee" (.mul64 (.var (.succ (.succ (.succ (.succ .zero))))) (.f64 wE61))
  -- [lb, ee, t, K, m, lo, hi, …]
  (.let_ "lb" (.add64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.sub64 (.var (.succ .zero)) (.var .zero)))
  -- [ub, lb, ee, t, K, m, lo, hi, sb, fl, th, h, a, …]
  (.let_ "ub" (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (.var (.succ .zero))) (.bits64 (.var .zero))))
    (.let_ "w" (.bits64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))) (acc _))
    (.ofBits64 (.iadd (.iadd (.iadd (.bits64 (.var (.succ .zero))) (.var (.succ (.succ (.succ (.succ .zero))))))
      (.var (.succ (.succ (.succ (.succ .zero)))))) (.word 0xfff0000000000000#64)))))))))))))

private theorem chMidCRIR_eval (E : E64eWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (chMidCRIR E acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = chMidCRF E accF a := by
  have hk := efKer64FIR_Eval E
  unfold Ker64IR.Eval at hk
  unfold AccIR at hacc
  simp only [chMidCRIR, chMidCRF, chZivWF, scaleIR, Exp.evalP, hk, hacc, Env.pushT, List.reverseAux,
    Env.get, decide_eq_true_eq]
  rfl

theorem chBigCRIR_eval (E : E64eWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (chBigCRIR E acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = chBigCRF E accF a := by
  have hk := efKer64FIR_Eval E
  unfold Ker64IR.Eval at hk
  unfold AccIR at hacc
  simp only [chBigCRIR, chBigCRF, chZivWF, chScaleK, Exp.evalP, hk, hacc, Env.pushT, List.reverseAux,
    Env.get, decide_eq_true_eq]
  rfl

/-- `cr`. -/
def coshCRFn64 (E : E64eWords) (I : ℕ) (D : A64Data) (name : String) : Fn1D :=
  ⟨name, coshCRIRG (chMidCRIR E (chAccCall I D)) (chBigCRIR E (chAccCall I D))⟩

theorem coshCRFn64_run (E : E64eWords) (I : ℕ) (D : A64Data) (name : String) (x : Binary64) :
    (coshCRFn64 E I D name).run x = coshCRG (chMidCRF E (chAccF I D)) (chBigCRF E (chAccF I D)) x :=
  coshCRIRG_eval (fun a ρ => chMidCRIR_eval E (chAccCall_ir I D) a ρ)
    (fun a ρ => chBigCRIR_eval E (chAccCall_ir I D) a ρ) x

end Mathri.Sinh
