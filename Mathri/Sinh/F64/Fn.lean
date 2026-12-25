/-
The binary64 `cosh` as a MathriIR program, and its Lean model, on the kernel of the binary64 `exp`
(`Mathri.Exp.efKer64F`): `(th, fl, sb)` with `th + fl ≈ 2^(x/log 2 - ie)` and `ie` in the word `sb`.

    ux = bits(x), ax = ux & 0x7fffffffffffffff, a = ofBits(ax) = |x|
    ax < 0x403a000000000000 (a < 26)    → the middle path below
    ax < 0x408633ce8fb9f87e             → the big path below
    ax ≤ 0x7ff0000000000000             → +∞ (from that word up, cosh x ≥ 2^1024; ±∞)
    otherwise                           → NaN

The middle path runs the kernel on `a` and on `-a`, `(th⁺, fl⁺, sb⁺)` and `(th⁻, fl⁻, sb⁻)`:

    q± = 2^(ie± - 1)                    the word of 0.5 plus ie±·2^52
    P = th⁺·q⁺;  N = th⁻·q⁻             exact: |ie±| ≤ 38
    s = P + N;  e = P + N - s           Fast2Sum, the larger of P and N first
    y = s + (e + (fl⁺·q⁺ + fl⁻·q⁻))     ≈ (e^a + e^-a)/2

The big path drops `e^-a` (at most `2^-74·e^a`) and squares `e^(a/2)`, since `e^a` itself may lie
past the kernel's range (`a < 1024·log 2`): with `(th, fl, sb)` the kernel on `h = a·0.5` (exact),

    hi = th·th;  lo = fma(th, th, -hi)  exact
    z  = hi + (lo + fl·((th + th) + fl))    ≈ (th + fl)² ≈ 2^(a/log 2 - 2·ie)
    y  = z·2^(2·ie - 1)                     adding (2·ie - 1)·2^52 to the word of z

The program needs FMA (in the kernel and in `lo`).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Exp.F64.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- `0.5`. -/
def wHalf64 : Nat := 0x3fe0000000000000
/-- `26`: below it, the middle path. -/
def wMidCh64 : BitVec 64 := 0x403a000000000000#64
/-- The least binary64 `a` with `cosh a ≥ 2^1024`. -/
def wHiCh64 : BitVec 64 := 0x408633ce8fb9f87e#64
/-- The word after that of `+∞`. -/
def wInf1 : BitVec 64 := 0x7ff0000000000001#64

/-! ## The Lean model -/

/-- The Fast2Sum error `P + N - s` of `s = RN(P + N)`, the larger first. -/
def chErr (P N s : Binary64) : Binary64 :=
  if P < N then P - (s - N) else N - (s - P)

/-- The middle path, `a < 26`. -/
def chMidF (E : E64eWords) (a : Binary64) : Binary64 :=
  let rp := efKer64F E a
  let rn := efKer64F E (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  let s := P + N
  s + (chErr P N s + (rp.2.1 * qp + rn.2.1 * qn))

/-- The big path, `26 ≤ a`. -/
def chBigF (E : E64eWords) (a : Binary64) : Binary64 :=
  let r := efKer64F E (a * d64 wHalf64)
  let hi := r.1 * r.1
  let lo := ExecFloat.Binary.fma r.1 r.1 (-hi)
  let m := r.2.1 * (r.1 + r.1 + r.2.1)
  let K := (r.2.2 >>> 12) <<< 52
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hi + (lo + m))) + K + K +
      0xfff0000000000000#64).toNat

/-- `t² - RN(t²)` by FMA (`lo` of the big path). -/
def fmaSq (t : Binary64) : Binary64 := ExecFloat.Binary.fma t t (-(t * t))

/-- The middle path around any kernel: `chMidF` is `chMidK (efKer64F E)`. -/
def chMidK (ker : Ker64) (a : Binary64) : Binary64 :=
  let rp := ker a
  let rn := ker (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  let s := P + N
  s + (chErr P N s + (rp.2.1 * qp + rn.2.1 * qn))

/-- The big path around any kernel and any `sq t = t² - RN(t²)`: `chBigF` is
`chBigK (efKer64F E) fmaSq`. -/
def chBigK (ker : Ker64) (sq : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  let r := ker (a * d64 wHalf64)
  let hi := r.1 * r.1
  let lo := sq r.1
  let m := r.2.1 * (r.1 + r.1 + r.2.1)
  let K := (r.2.2 >>> 12) <<< 52
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hi + (lo + m))) + K + K +
      0xfff0000000000000#64).toNat

theorem chMidF_eq (E : E64eWords) : chMidF E = chMidK (efKer64F E) := rfl

theorem chBigF_eq (E : E64eWords) : chBigF E = chBigK (efKer64F E) fmaSq := rfl

/-- The whole function around the paths on `a = |x|`. -/
def coshG (mid big : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  if ax.toNat < wMidCh64.toNat then mid (ExecFloat.Binary.ofNatBits ax.toNat)
  else if ax.toNat < wHiCh64.toNat then big (ExecFloat.Binary.ofNatBits ax.toNat)
  else if ax.toNat < wInf1.toNat then ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- `p0`. -/
abbrev coshF64 (E : E64eWords) : Binary64 → Binary64 := coshG (chMidF E) (chBigF E)

/-! ## The program -/

/-- The middle path on `a` on top of the context. -/
def chMidIR (E : E64eWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [sbp, flp, thp, a, …]
  .note (.rem "Middle path (a < 26): cosh a = (e^a + e^-a) / 2 from two exp kernels.") <|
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
  (.note (.rem "s + e = P + N (Fast2Sum, the larger one first)") <|
  .let_ "s" (.add64 (.var (.succ .zero)) (.var .zero))
  -- [e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "e" (.ite (.lt64 (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.sub64 (.var (.succ (.succ .zero))) (.sub64 (.var .zero) (.var (.succ .zero))))
      (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.var (.succ (.succ .zero))))))
  (.note (.rem "result: s plus the error e and the low parts of the kernels") <|
  .add64 (.var (.succ .zero)) (.add64 (.var .zero) (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ .zero)))))))))))))))))

/-- The big path on `a` on top of the context. -/
def chBigIR (E : E64eWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [h, a, …]
  .note (.rem "Big path (a >= 26): e^-a is negligible; cosh a ~ (e^(a/2))^2 / 2.") <|
  .let_ "h" (.mul64 (.var .zero) (.f64 wHalf64))
  -- [sb, fl, th, h, a, …]
  (.unpack (names := ["th", "fl", "sb"]) (efKer64FIR E)
  -- [hi, sb, fl, th, …]
  (.note (.rem "square th + fl: hi + lo = th^2 exactly (FMA), m the cross and low terms") <|
  .let_ "hi" (.mul64 (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero))))
  -- [lo, hi, sb, fl, th, …]
  (.let_ "lo" (.fma64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ .zero)))) (.neg64 (.var .zero)))
  -- [m, lo, hi, sb, fl, th, …]
  (.let_ "m" (.mul64 (.var (.succ (.succ (.succ .zero)))) (.add64 (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ .zero))))))
  -- [K, m, lo, hi, sb, fl, th, …]
  (.note (.rem "multiply by 2^(2 ie - 1) in the exponent field") <|
  .let_ "K" (.shl (.shr (.var (.succ (.succ (.succ .zero)))) 12) 52)
  (.ofBits64 (.iadd (.iadd (.iadd (.bits64 (.add64 (.var (.succ (.succ (.succ .zero)))) (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))) (.var .zero)) (.var .zero))
    (.word 0xfff0000000000000#64))))))))

/-- The whole program around the paths (on `a` on top of `[ax, ux, x]`), as `coshG`. -/
def coshIRG (mid big : Exp [.f64, .u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "cosh x = cosh |x|. ux = bits of x, ax = bits of |x|.") <|
  .let_ "ux" (.bits64 (.var .zero))
  (.let_ "ax" (.and (.var .zero) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.note (.rem "|x| < 26: middle path; up to overflow: big path; else infinity or NaN") <|
  .ite (.ult (.var .zero) (.word wMidCh64)) (.let_ "a" (.ofBits64 (.var .zero)) mid)
    (.ite (.ult (.var .zero) (.word wHiCh64)) (.let_ "a" (.ofBits64 (.var .zero)) big)
      (.ite (.ult (.var .zero) (.word wInf1))
        -- overflow unless x is infinite: x·2^1000, or its square,
        -- overflows for a finite |x| > 709
        (.flag .overflow (.mul64 (.var (.succ (.succ .zero))) (.f64 0x7e70000000000000))
          (.ofBits64 (.word 0x7ff0000000000000#64)))
        (.ofBits64 (.word 0x7ff8000000000000#64))))))

private theorem chMidIR_eval (E : E64eWords) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (chMidIR E).evalP pool (.cons a ρ) = chMidF E a := by
  have hk := efKer64FIR_Eval E
  unfold Ker64IR.Eval at hk
  simp only [chMidIR, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq]
  rfl

theorem chBigIR_eval (E : E64eWords) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (chBigIR E).evalP pool (.cons a ρ) = chBigF E a := by
  have hk := efKer64FIR_Eval E
  unfold Ker64IR.Eval at hk
  simp only [chBigIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get]
  rfl

theorem coshIRG_eval {mid big : Exp [.f64, .u64, .u64, .f64] .f64}
    {midF bigF : Binary64 → Binary64}
    (hm : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      mid.evalP pool (.cons a ρ) = midF a)
    (hb : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      big.evalP pool (.cons a ρ) = bigF a) (x : Binary64) :
    (coshIRG mid big).eval (.cons x .nil) = coshG midF bigF x := by
  unfold coshIRG coshG Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hm, hb]

/-- `p0` as a function. -/
def coshFn64 (E : E64eWords) (name : String) : Fn1D :=
  ⟨name, coshIRG (chMidIR E) (chBigIR E)⟩

theorem coshFn64_run (E : E64eWords) (name : String) (x : Binary64) :
    (coshFn64 E name).run x = coshF64 E x :=
  coshIRG_eval (fun pool a ρ => chMidIR_eval E pool a ρ) (fun pool a ρ => chBigIR_eval E pool a ρ) x

end Mathri.Sinh
