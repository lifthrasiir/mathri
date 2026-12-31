/-
The fast path of `mathri_cbrt_cr` with FMA, in round-to-nearest, on a normal `x`. With `a` the word
of `|x|`, `E = a >> 52`, `x = ±2^(E - 1023)·M`:

    j = (a >> 45) & 127, k = ⌊E/3⌋, i = E - 3k, n = 128i + j
    t  = fma(M, R[j], -1), |t| ≤ 299/65536
    P  = c1·t + lam + t²·((c2 + c3·t) + t²·((c4 + c5·t) + c6·t²))     ≈ ∛x/g - 1, within 2^-60.5
    g  = ±G[n]·2^(k - 341)
    lo = fma(g, P - ε, g), hi = fma(g, P + ε, g), ε = 15·2^-64

`G[n]` is `∛(2^i/R[j])` rounded, `lam` its rest, relative (`T`, in pairs). If `lo = hi`, both are
`∛x` rounded; otherwise and on the other inputs, the integer program `Mathri.Cbrt.F64.fn`, called cold.
The directed modes use the same path with a wider margin. `cbD6F` is the model.
-/
module

public import Mathri.Cbrt.F64.CR.Fn
public import Mathri.Cbrt.F64.CR.D6Data
public import Mathri.F64.MulAddM

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The word of `-1`. -/
def wNeg1 : Nat := 0xbff0000000000000
/-- The word of `ε = 15·2^-64`. -/
def wEps : Nat := 0x3c2e000000000000

/-- `P` of `t` and `lam`. -/
noncomputable def d6P (t lam : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (t * t)
    (ExecFloat.Binary.fma
      (ExecFloat.Binary.fma (d64 D6Data.wC6) (t * t)
        (ExecFloat.Binary.fma (d64 D6Data.wC5) t (d64 D6Data.wC4)))
      (t * t) (ExecFloat.Binary.fma (d64 D6Data.wC3) t (d64 D6Data.wC2)))
    (ExecFloat.Binary.fma (d64 D6Data.wC1) t lam)

/-- `k = ⌊E/3⌋` of the word `w`. -/
def dK (w : BitVec 64) : BitVec 64 := (((w &&& 0x7fffffffffffffff#64) >>> 52) * 0x5556#64) >>> 16
/-- `2n`. -/
def dN (w : BitVec 64) : BitVec 64 :=
  (((((w &&& 0x7fffffffffffffff#64) >>> 52) - dK w * 3#64) <<< 7) + ((w >>> 45) &&& 127#64)) <<< 1

/-- `g`. -/
def dG (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((D6Data.T.getD (((dN w).setWidth 32).toNat % D6Data.T.length) 0 + ((dK w - 341#64) <<< 52)) |||
      (w &&& 0x8000000000000000#64)).toNat

/-- `lam`. -/
def dL (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (D6Data.T.getD (((dN w + 1#64).setWidth 32).toNat % D6Data.T.length) 0).toNat

/-- `P` of the word `w`. -/
noncomputable def dP (w : BitVec 64) : Binary64 :=
  d6P (ExecFloat.Binary.fma (cbSig w) (cbR w) (d64 wNeg1)) (dL w)

/-- `lo`, the result. -/
noncomputable def dLo (w : BitVec 64) : Binary64 := ExecFloat.Binary.fma (dG w) (dP w - d64 wEps) (dG w)
/-- `hi`, to compare with. -/
noncomputable def dHi (w : BitVec 64) : Binary64 := ExecFloat.Binary.fma (dG w) (dP w + d64 wEps) (dG w)

/-- The word test of the normal numbers. -/
def dNormal (w : BitVec 64) : Prop :=
  ((w &&& 0x7fffffffffffffff#64) - 0x10000000000000#64).toNat < (0x7fe0000000000000#64).toNat

instance (w : BitVec 64) : Decidable (dNormal w) := inferInstanceAs (Decidable (_ < _))

/-- `mh`. -/
def nMh (w : BitVec 64) : Binary64 := cbSig ((w >>> 27) <<< 27)

/-- **`t = M·R[j] - 1`**, rounded once. -/
def nTM (m : Mathri.IR.Mode) (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.add
    (ExecFloat.Binary.add (ExecFloat.Binary.mul (nMh w) (cbR w) m) (d64 wNeg1) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.sub (cbSig w) (nMh w) m) (cbR w) m) m

namespace Directed

def arg (m : Mode) (fma : Bool) (w : BitVec 64) : Binary64 :=
  if fma then ExecFloat.Binary.fma (cbSig w) (cbR w) (d64 wNeg1) m else nTM m w

def poly (m : Mode) (fma : Bool) (t lam : Binary64) : Binary64 :=
  let t2 := ExecFloat.Binary.mul t t m
  let ma := maM m fma
  ma t2
    (ma (ma (d64 D6Data.wC6) t2 (ma (d64 D6Data.wC5) t (d64 D6Data.wC4)))
      t2 (ma (d64 D6Data.wC3) t (d64 D6Data.wC2)))
    (ma (d64 D6Data.wC1) t lam)

def corr (m : Mode) (fma : Bool) (w : BitVec 64) : Binary64 :=
  poly m fma (arg m fma w) (dL w)

/-- The margin in directed modes, in units of 2^-64. -/
def eps (fma : Bool) : Nat := if fma then 0x3c40000000000000 else 0x3c44000000000000

def finish (m : Mode) (fma : Bool) (g q : Binary64) : Binary64 :=
  if fma then ExecFloat.Binary.fma g q g m
  else ExecFloat.Binary.add g (ExecFloat.Binary.mul g q m) m

def lo (m : Mode) (fma : Bool) (w : BitVec 64) : Binary64 :=
  finish m fma (dG w) (ExecFloat.Binary.sub (corr m fma w) (d64 (eps fma)) m)
def hi (m : Mode) (fma : Bool) (w : BitVec 64) : Binary64 :=
  finish m fma (dG w) (ExecFloat.Binary.add (corr m fma w) (d64 (eps fma)) m)

/-- In a directed mode, try the wider enclosure before the integer program. -/
noncomputable def trial (m : Mode) (fma : Bool) (x : Binary64) : Binary64 :=
  if bits64 (lo m fma (bits64 x)) = bits64 (hi m fma (bits64 x)) then lo m fma (bits64 x)
  else cbF m x

end Directed

/-- The model in the mode `m`. -/
noncomputable def cbD6F (m : Mode) (x : Binary64) : Binary64 :=
  if dNormal (bits64 x) then
    if m = .nearest then
      if bits64 (dLo (bits64 x)) = bits64 (dHi (bits64 x)) then dLo (bits64 x) else cbF m x
    else Directed.trial m true x
  else cbF m x

/-- The call of the integer program on the variable `x`. -/
def cbSlowIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) "cbrt_cr_slow" .cold cbIR (.tcons x .tnil)

/-- The lets of the table reduction on the word `w` of a normal `x` and `a` of `|x|`, down to `g`. -/
def dGLetsIR {Γ : List Ty} {τ : Ty}
    (tail : Exp (.f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: Γ) τ) :
    Exp (.u64 :: .u64 :: Γ) τ :=
  -- E: [E, a, w, x]
  .let_ "E"
    (.note (.rem "|x| = M * 2^(E - 1023), E = 3*k + i, j = top 7 fraction bits, M in [1, 2).")
      (.shr (v# 0) 52))
  -- k: [k, E, a, w, x]
  (.let_ "k" (.shr (.imul (v# 0) (.word 0x5556#64)) 16)
  -- j: [j, k, E, a, w, x]
  (.let_ "j" (.and (.shr (v# 3) 45) (.word 127#64))
  -- n2: [2n, j, k, E, a, w, x]
  (.let_ "n2" (.shl (.iadd (.shl (.isub (v# 2) (.imul (v# 1) (.word 3#64))) 7) (v# 0)) 1)
  -- g: [g, 2n, j, k, E, a, w, x]
  (.let_ "g" (.note (.rem "g = +-cbrt(2^i/R[j]) * 2^(k - 341), from the table pair of i, j.") <|
      .ofBits64 (.or
      (.iadd (.table "" D6Data.T (.trunc (v# 0))) (.shl (.isub (v# 2) (.word 341#64)) 52))
      (.and (v# 5) (.word 0x8000000000000000#64))))
    tail))))

/-- The significand in the context of `dGLetsIR`. -/
def dSigIR {Γ : List Ty} :
    Exp (.f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: Γ) .f64 :=
  .ofBits64 (.or (.and (v# 6) (.word 0xfffffffffffff#64)) (.word 0x3ff0000000000000#64))
/-- `R[j]` in the context of `dGLetsIR`. -/
def dRIR {Γ : List Ty} : Exp (.f64 :: .u64 :: .u64 :: Γ) .f64 :=
  .ofBits64 (.table "" Data.R (.trunc (v# 2)))

/-- The lets of the kernel on the word `w` of a normal `x` and `a` of `|x|`, down to `P` and `g`. -/
def d6LetsIR {Γ : List Ty} {τ : Ty}
    (tail : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: Γ) τ)
    (desc : String := "\nP ~= cbrt(x)/g - 1, within 2^-60.5.") :
    Exp (.u64 :: .u64 :: Γ) τ :=
  dGLetsIR
  -- t: [t, g, 2n, j, k, E, a, w, x]
  (.let_ "t" (.note (.rem "t = M*R[j] - 1, |t| <= 299/65536.") (.fma64 dSigIR dRIR (.f64 wNeg1)))
  -- t2: [t2, t, g, 2n, j, k, E, a, w, x]
  (.let_ "t2" (.mul64 (v# 0) (v# 0))
  -- P: [P, t2, t, g, 2n, j, k, E, a, w, x]
  (.let_ "P" (.note (.rem desc) <| .fma64 (v# 0)
      (.fma64
        (.fma64 (.f64 D6Data.wC6) (v# 0) (.fma64 (.f64 D6Data.wC5) (v# 1) (.f64 D6Data.wC4)))
        (v# 0) (.fma64 (.f64 D6Data.wC3) (v# 1) (.f64 D6Data.wC2)))
      (.fma64 (.f64 D6Data.wC1) (v# 1)
        (.ofBits64 (.table "" D6Data.T (.trunc (.iadd (v# 3) (.word 1#64)))))))
    tail)))

/-- The program. -/
def cbD6IR : Exp [.f64] .f64 :=
  -- w: [w, x]
  .let_ "w" (.note (.rem "cbrt(x): fast path for normal x in every mode.") (.bits64 (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x10000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    (d6LetsIR (desc := "\nP ~= cbrt(x)/g - 1, within 2^-60.5 in RN or 25*2^-64 in directed modes.")
      (.let_ "eps" (.ite .isRn (.f64 wEps) (.f64 (Directed.eps true)))
        -- lo: [lo, eps, P, t2, t, g, 2n, j, k, E, a, w, x]
        (.let_ "lo"
            (.note
              (.rem "\nlo, hi = g*(1 + P -+ eps), eps = (RN ? 15 : 32)*2^-64: return on agreement.")
            (.fma64 (v# 4) (.sub64 (v# 1)
              (v# 0)) (v# 4)))
          (.ite (.expect (.eq (.bits64 (v# 0))
              (.bits64 (.fma64 (v# 5) (.add64 (v# 2)
                (v# 1)) (v# 5)))) true)
            (v# 0)
            (cbSlowIR (v# 12))))))
    (.note (.rem "\nSubnormals, zero, infinities and NaN: the integer program.") (cbSlowIR (v# 2)))))

/-- The program. -/
def d6Fn : Fn1D := ⟨"mathri_cbrt_cr", cbD6IR⟩

private theorem slow_evalM (m : Mode) (x : Binary64) :
    cbIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = cbF m x := fn_runM m x

/-- **The program in the mode `m` is its model.** -/
theorem d6Fn_runM (m : Mode) (x : Binary64) : d6Fn.runM m x = cbD6F m x := by
  unfold d6Fn Fn1D.runM cbD6IR d6LetsIR dGLetsIR dSigIR dRIR cbSlowIR cbD6F
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  by_cases hm : m = .nearest
  · subst hm
    simp only [ite_true]
    exact if_congr Iff.rfl (if_congr Iff.rfl rfl (slow_evalM _ x)) (slow_evalM _ x)
  · simp only [hm, ite_false]
    exact if_congr Iff.rfl (if_congr Iff.rfl rfl (slow_evalM m x)) (slow_evalM m x)

end Mathri.Cbrt.F64
