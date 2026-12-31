/-
The fast path of `mathri_cbrt_cr` and `mathri_cbrt_in` without FMA, in round-to-nearest, on a normal `x`:
the reduction and the polynomial of the one with FMA (`Mathri.Cbrt.F64.CR.FastD6`), with

    mh = M without its low 27 bits
    t  = (mh·R[j] - 1) + (M - mh)·R[j]             exact but for the last sum: R[j] has 9 bits
    P  = t²·((c6·t² + (c5·t + c4))·t² + (c3·t + c2)) + (c1·t + lam)      within 13.8·2^-64 of ∛x/g - 1
    lo = g + g·(P - ε),  hi = g + g·(P + ε)        ε = 21·2^-64, a product and a sum each

If `lo = hi`, both are `∛x` rounded (`n6_rn` in `CR/FastNoFmaErr.lean`); otherwise and on the other inputs, the integer program,
called cold. The directed modes use the same path with a wider margin. `cbN6F` is the model.
-/
module

public import Mathri.Cbrt.F64.CR.FastD6
public import Mathri.F64.MulAdd

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The word of `ε = 21·2^-64`. -/
def wEpsN : Nat := 0x3c35000000000000

/-- `t`. -/
def nT (w : BitVec 64) : Binary64 :=
  (nMh w * cbR w + d64 wNeg1) + (cbSig w - nMh w) * cbR w

/-- `P` of `t` and `lam`. -/
def n6P (t lam : Binary64) : Binary64 :=
  t * t * ma false (ma false (d64 D6Data.wC6) (t * t) (ma false (d64 D6Data.wC5) t (d64 D6Data.wC4)))
    (t * t) (ma false (d64 D6Data.wC3) t (d64 D6Data.wC2)) + (d64 D6Data.wC1 * t + lam)

/-- `P` of the word `w`. -/
def nP (w : BitVec 64) : Binary64 := n6P (nT w) (dL w)

/-- `lo`, the result. -/
def nLo (w : BitVec 64) : Binary64 := dG w + dG w * (nP w - d64 wEpsN)
/-- `hi`, to compare with. -/
def nHi (w : BitVec 64) : Binary64 := dG w + dG w * (nP w + d64 wEpsN)

/-- The model in the mode `m`. -/
noncomputable def cbN6F (m : Mode) (x : Binary64) : Binary64 :=
  if dNormal (bits64 x) then
    if m = .nearest then
      if bits64 (nLo (bits64 x)) = bits64 (nHi (bits64 x)) then nLo (bits64 x) else cbF m x
    else Directed.trial m false x
  else cbF m x

/-- The lets of the kernel on the word `w` of a normal `x` and `a` of `|x|`, down to `P` and `g`. -/
def n6LetsIR {Γ : List Ty} {τ : Ty}
    (tail : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 ::
      .u64 :: Γ) τ)
    (desc : String := "\nP ~= cbrt(x)/g - 1, within 13.8*2^-64.") : Exp (.u64 :: .u64 :: Γ) τ :=
  dGLetsIR
  -- mh: [mh, g, 2n, j, k, E, a, w, x]
  (.let_ "mh" (.note (.rem "t = M*R[j] - 1 = (mh*R[j] - 1) + (M - mh)*R[j], mh = M without its low 27 bits.") <|
      .ofBits64 (.or (.and (.shl (.shr (v# 6) 27) 27) (.word 0xfffffffffffff#64))
      (.word 0x3ff0000000000000#64)))
  -- r: [r, mh, g, 2n, j, k, E, a, w, x]
  (.let_ "r" (.ofBits64 (.table "" Data.R (.trunc (v# 3))))
  -- t: [t, r, mh, g, 2n, j, k, E, a, w, x]
  (.let_ "t" (.add64 (.add64 (.mul64 (v# 1) (v# 0)) (.f64 wNeg1))
      (.mul64 (.sub64 (.ofBits64 (.or (.and (v# 8) (.word 0xfffffffffffff#64))
        (.word 0x3ff0000000000000#64))) (v# 1)) (v# 0)))
  -- t2: [t2, t, r, mh, g, 2n, j, k, E, a, w, x]
  (.let_ "t2" (.mul64 (v# 0) (v# 0))
  -- P: [P, t2, t, r, mh, g, 2n, j, k, E, a, w, x]
  (.let_ "P" (.note (.rem desc) <| .add64
      (.mul64 (v# 0)
        (.add64 (.mul64
          (.add64 (.mul64 (.f64 D6Data.wC6) (v# 0))
            (.add64 (.mul64 (.f64 D6Data.wC5) (v# 1)) (.f64 D6Data.wC4))) (v# 0))
          (.add64 (.mul64 (.f64 D6Data.wC3) (v# 1)) (.f64 D6Data.wC2))))
      (.add64 (.mul64 (.f64 D6Data.wC1) (v# 1))
        (.ofBits64 (.table "" D6Data.T (.trunc (.iadd (v# 5) (.word 1#64)))))))
    tail)))))

/-- The program. -/
def cbN6IR : Exp [.f64] .f64 :=
  -- w: [w, x]
  .let_ "w" (.note (.rem "cbrt(x): fast path for normal x in every mode.") (.bits64 (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x10000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    (n6LetsIR (desc := "\nP ~= cbrt(x)/g - 1, within 13.8*2^-64 in RN or 25*2^-64 in directed modes.")
      (.let_ "eps" (.ite .isRn (.f64 wEpsN) (.f64 (Directed.eps false)))
        -- lo: [lo, eps, P, t2, t, r, mh, g, 2n, j, k, E, a, w, x]
        (.let_ "lo"
            (.note
              (.rem "\nlo, hi = g + g*(P -+ eps), eps = (RN ? 21 : 40)*2^-64. Return on agreement.")
            (.add64 (v# 6) (.mul64 (v# 6) (.sub64 (v# 1)
              (v# 0)))))
          (.ite (.expect (.eq (.bits64 (v# 0))
              (.bits64 (.add64 (v# 7) (.mul64 (v# 7) (.add64 (v# 2)
                (v# 1)))))) true)
            (v# 0)
            (cbSlowIR (v# 14))))))
    (.note (.rem "\nSubnormals, zero, infinities and NaN: the integer program.") (cbSlowIR (v# 2)))))

/-- The program. -/
def n6Fn : Fn1D := ⟨"mathri_cbrt_cr", cbN6IR⟩

private theorem slow_evalM (m : Mode) (x : Binary64) :
    cbIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = cbF m x := fn_runM m x

/-- **The program in the mode `m` is its model.** -/
theorem n6Fn_runM (m : Mode) (x : Binary64) : n6Fn.runM m x = cbN6F m x := by
  unfold n6Fn Fn1D.runM cbN6IR n6LetsIR dGLetsIR cbSlowIR cbN6F
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  by_cases hm : m = .nearest
  · subst hm
    simp only [ite_true]
    exact if_congr Iff.rfl (if_congr Iff.rfl rfl (slow_evalM _ x)) (slow_evalM _ x)
  · simp only [hm, ite_false]
    exact if_congr Iff.rfl (if_congr Iff.rfl rfl (slow_evalM m x)) (slow_evalM m x)

end Mathri.Cbrt.F64
