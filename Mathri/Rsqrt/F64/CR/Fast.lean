/-
The fast path of `mathri_rsqrt_cr` with FMA, in round-to-nearest, on `2^-900 ≤ x < 2^1000`: the
errors of the reciprocal and of the root, taken separately and beside the product,

    t  = 1/x                     s  = √x                  p  = s·t
    ta = t·x - 1                 sg = s² - x              pe = s·t - p         exact, one FMA each
    q  = sg·(t/2) + ta           tl = pe - p·q            result p + tl

unless the word of `tl` is within 1024 of a multiple of `2^49` (`mantOk`, `CR/Mant.lean`): then, in
the directed modes and on every other input, the integer program `Mathri.Rsqrt.F64.fn`, called cold.
Exact results (`x = 4^k`, `tl = 0`) take the cold call too. `rsFastF` is the model.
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

/-- The model in the mode `m`. -/
noncomputable def rsFastF (m : Mode) (x : Binary64) : Binary64 :=
  if fRange x then
    if m = .nearest then
      if fCold (fTl x) then rsF m x else fP x + fTl x
    else rsF m x
  else rsF m x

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

/-- The program. -/
def rsFastIR : Exp [.f64] .f64 :=
  -- w: [w, x]
  .note (.rem "Fast path for 2^-900 <= x < 2^1000 in round-to-nearest; else the integer program") <|
  .let_ "w" (.bits64 (v# 0))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x07b0000000000000#64)) (.word 0x76c0000000000000#64)) true)
    (.ite (.expect .isRn true)
      (.note (.rem "rsqrt(x) = sqrt(x)*(1/x): t = 1/x, s = sqrt(x), p = s*t") <|
       fastLetsIR
      (.note (.rem "tl near a multiple of 2^49 (rounding boundary): cold call, else p + tl") <|
       .ite (.expect (.ult (.and (.iadd (.bits64 (v# 0)) (.word 1024#64)) (.word 0x1ffffffffffff#64))
          (.word 2048#64)) false)
        (slowIR (v# 6))
        (.add64 (v# 2) (v# 0))))
      (dirIR (v# 1)))
    (slowIR (v# 1)))

/-- The program. -/
def fastFn : Fn1D := ⟨"mathri_rsqrt_cr", rsFastIR⟩

private theorem slow_evalM (m : Mode) (x : Binary64) :
    rsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = rsF m x := fn_runM m x

/-- **The program in the mode `m` is its model.** -/
theorem fastFn_runM (m : Mode) (x : Binary64) : fastFn.runM m x = rsFastF m x := by
  unfold fastFn Fn1D.runM rsFastIR fastLetsIR slowIR dirIR rsFastF
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  by_cases hm : m = .nearest
  · subst hm
    exact if_congr Iff.rfl (if_congr Iff.rfl (if_congr Iff.rfl (slow_evalM _ x) rfl)
      (slow_evalM _ x)) (slow_evalM _ x)
  · simp only [hm, ite_false]
    exact if_congr Iff.rfl (slow_evalM m x) (slow_evalM m x)

end Mathri.Rsqrt.F64
