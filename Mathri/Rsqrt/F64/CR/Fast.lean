/-
The kernel of `mathri_rsqrt_cr` and `mathri_rsqrt_in` with FMA: the errors of the reciprocal and of the root,
taken separately and beside the product,

    t  = 1/x                     s  = √x                  p  = s·t
    ta = t·x - 1                 sg = s² - x              pe = s·t - p         one FMA each
    q  = sg·(t/2) + ta           tl = pe - p·q            1/√x ≈ p + tl

Its IR is `fastLetsIR`; `fP` and `fTl` are its model in round-to-nearest, on `2^-900 ≤ x < 2^1000` (`fRange`), that in any
mode is in `CR/FastMode.lean`. `fCold` is the test on the word of `tl` in round-to-nearest (`mantOk`, `CR/Mant.lean`), and
`slowIR` the cold call of the integer program `Mathri.Rsqrt.F64.fn` where a test fails.
-/
module

public import Mathri.Rsqrt.F64.CR.Fn
public import Mathri.Rsqrt.F64.CR.Mant

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The word of `1/2`. -/
def wHalf : Nat := 0x3fe0000000000000
/-- The word of `-1`. -/
def wNegOne : Nat := 0xbff0000000000000

/-- `t = 1/x`. -/
def fT (x : Binary64) : Binary64 := d64 wOne64 / x
/-- `s = √x`. -/
def fS (x : Binary64) : Binary64 := ExecFloat.Binary.sqrt x
/-- `p = s·t`. -/
def fP (x : Binary64) : Binary64 := fS x * fT x
/-- `sg = s² - x`. -/
def fSg (x : Binary64) : Binary64 := ExecFloat.Binary.fma (fS x) (fS x) (-x)
/-- `ta = t·x - 1`. -/
def fTa (x : Binary64) : Binary64 := ExecFloat.Binary.fma (fT x) x (d64 wNegOne)
/-- `pe = s·t - p`. -/
def fPe (x : Binary64) : Binary64 := ExecFloat.Binary.fma (fS x) (fT x) (-fP x)
/-- `q = sg·(t/2) + ta`. -/
def fQ (x : Binary64) : Binary64 := ExecFloat.Binary.fma (fSg x) (d64 wHalf * fT x) (fTa x)
/-- `tl = pe - p·q`. -/
def fTl (x : Binary64) : Binary64 := ExecFloat.Binary.fma (-fP x) (fQ x) (fPe x)

/-- The word test of the range `[2^-900, 2^1000)`. -/
def fRange (x : Binary64) : Prop :=
  (bits64 x - 0x07b0000000000000#64).toNat < (0x76c0000000000000#64).toNat

/-- The word test of `tl` that sends to the cold call: not `mantOk`. -/
def fCold (tl : Binary64) : Prop :=
  ((bits64 tl + 1024#64) &&& 0x1ffffffffffff#64).toNat < (2048#64).toNat

instance (x : Binary64) : Decidable (fRange x) := inferInstanceAs (Decidable (_ < _))
instance (x : Binary64) : Decidable (fCold x) := inferInstanceAs (Decidable (_ < _))

/-- The call of the integer program on the variable `x`. -/
def slowIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) "rsqrt_cr_slow" .cold rsIR (.tcons x .tnil)

/-- The same in the directed modes, where every lane of an SPMD version takes it: not a cold call,
which would run the lanes one by one. -/
def dirIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) "rsqrt_cr_dir" .dontCare rsIR (.tcons x .tnil)

/-- The lets of the kernel on `x` below its word `w`, down to `tl` and `p`. -/
def fastLetsIR {Γ : List Ty} {τ : Ty}
    (tail : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) τ) :
    Exp (.u64 :: .f64 :: Γ) τ :=
  -- t: [t, w, x]
  .let_ "t" (.div64 (.f64 wOne64) (v# 1))
  -- s: [s, t, w, x]
  (.let_ "s" (.sqrt64 (v# 2))
  -- p: [p, s, t, w, x]
  (.let_ "p" (.mul64 (v# 0) (v# 1))
  -- q: [q, p, s, t, w, x]
  (.note (.rem "Correction tl = pe - p*q, with q = (s^2 - x)*t/2 + (t*x - 1), pe = s*t - p") <|
   .let_ "q" (.fma64 (.fma64 (v# 1) (v# 1) (.neg64 (v# 4))) (.mul64 (.f64 wHalf) (v# 2))
    (.fma64 (v# 2) (v# 4) (.f64 wNegOne)))
  -- tl: [tl, q, p, s, t, w, x]
  (.let_ "tl" (.fma64 (.neg64 (v# 1)) (v# 0) (.fma64 (v# 2) (v# 3) (.neg64 (v# 1)))) tail))))

end Mathri.Rsqrt.F64
