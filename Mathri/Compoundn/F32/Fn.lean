/-
`compoundnf` as a MathriIR program, and its Lean model.

The core, on a finite `x > -1`, `x ≠ 0`, and `n ≠ 0`:

    L = log2(1 + x)       the arms of `log2p1f_cr` (`Mathri.Log2p1.lpSmallM`, `lpMainM` around the
                          kernel of `log2f_cr`), within `2^-48` of `log2(1 + x)` relatively
    t = RN((double)n · L)
    t < -151              → +0, raising underflow
    t ≥ 128               → +∞, raising overflow
    otherwise             → RN32(E), E ≈ 2^t by the core of `exp2f` (`ec`: the FMA core of
                          `powf_p0`, or the FMA-free one of `powf`)

The arms are called as one C function (`lname`), the kernel as another (`kname`).

The shell (`cmfG`), F.10.4.2:

    -1 < x < +∞:  x = ±0 or n = 0 → 1, otherwise the core
    n = 0         → NaN for x < -1 (-∞ too), raising invalid; 1 otherwise (a NaN too)
    x = -1        → +∞ for n < 0, raising divide-by-zero; +0 for n > 0
    x = +∞        → +0 for n < 0, +∞ for n > 0
    otherwise     → NaN (x < -1, -∞, a NaN), raising invalid but for a NaN
-/
module

public import Mathri.Rootn.F32.P0.Mag
public import Mathri.Log2p1.F32.Fn
public import Mathri.Log2.F32.CR.CellPoly.Fn
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Pow Mathri.Log2p1
open Mathri.Log2 (L2Words CPWords)
open Mathri.Exp2 (wSH)
open Mathri.F32 (wordOf)

/-! ## The model -/

/-- `log2 (1 + x)` by the arms of `log2p1f_cr`, in round-to-nearest, on the word `ux` of `x`. -/
def cmLU (W : L2Words) (C : CPWords) (ux : BitVec 32) (x : Binary32) : Binary64 :=
  if lpSmall ux then lpSmallM .nearest lpW x
  else lpMainM .nearest (Mathri.Log2.lcpKerM .nearest W C) lpW ux x

/-- `E ≈ 2^t`, by an exponential core `ecF` on the word of `s = t + SH` and `r = t - (s - SH)`. -/
def cmE (ecF : BitVec 64 → Binary64 → Binary64) (t : Binary64) : Binary64 :=
  let s := t + f64w wSH
  ecF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) (t - (s - f64w wSH))

/-- The core: the word of `(1 + x)^n`. -/
def cmMag (W : L2Words) (C : CPWords) (ecF : BitVec 64 → Binary64 → Binary64) (x : Binary32)
    (n : BitVec 64) : BitVec 32 :=
  Mathri.Rootn.magWord (cvt64F n * cmLU W C (wordOf x) x) (cmE ecF)

/-- `compoundnf(x, n)` around the core `mag x n`. -/
def cmfG (mag : Binary32 → BitVec 64 → BitVec 32) (x : Binary32) (n : BitVec 64) : Binary32 :=
  let ux := wordOf x
  let nneg := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
  if lpDom ux then
    (if decide (ux &&& 0x7fffffff#32 = 0#32) then ofW32 0x3f800000#32
    else if decide (n = 0#64) then ofW32 0x3f800000#32
    else ofW32 (mag x n))
  else if decide (n = 0#64) then
    (if decide ((ux - 0xbf800001#32).toNat < (0x40000000#32).toNat) then ofW32 0x7fc00000#32
    else ofW32 0x3f800000#32)
  else if decide (ux = 0xbf800000#32) then (if nneg then ofW32 0x7f800000#32 else ofW32 0#32)
  else if decide (ux = 0x7f800000#32) then (if nneg then ofW32 0#32 else ofW32 0x7f800000#32)
  else ofW32 0x7fc00000#32

/-! ## The programs -/

/-- The arms, in the context `[ux, x]`. -/
def cmLIR (kname : String) (W : L2Words) (C : CPWords) : Exp [.u32, .f32] .f64 :=
  .note (.rem "log2(1 + x): a short arm for |x| < 2^-13, otherwise the main arm on the log2f") <|
  .note (.rem "kernel.") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39000000#32)) (lpSmallIR lpW)
    (lpMainIR kname (Mathri.Log2.lcpKerIR W C) lpW)

/-- The core around the exponential core `ec` (on `[sb, r, …]`), in the context `[n, x]`. -/
def cmMagIR (lname kname : String) (W : L2Words) (C : CPWords)
    (ec : ∀ {Γ : List Ty}, Exp (.u64 :: .f64 :: Γ) .f64) : Exp [.u64, .f32] .u32 :=
  -- L: [n, x]
  .note (.rem "(1 + x)^n = 2^t with t = n*log2(1 + x). L = log2(1 + x) in binary64, within") <|
  .note (.rem "2^-48 relatively.") <|
  .let_ "L" (.call (ps := [.f32, .u32]) (params := ["x", "ux"]) lname .hot (cmLIR kname W C)
    (.tcons (v# 1) (.tcons (.bits (v# 1)) .tnil)))
  -- t: [L, n, x]
  (.let_ "t" (.mul64 (.cvt64 (v# 1)) (v# 0))
  -- [t, L, n, x]
  (.note (.rem "t < -151: +0 with underflow. t >= 128: +inf with overflow.") <|
   .ite (.lt64 (v# 0) (.f64 wM151)) (.flag .underflow (.f32 1) (.word 0#32))
    (.ite (.lt64 (v# 0) (.f64 w128))
      -- s: [t, …]; r: [s, t, …]; sb: [r, s, t, …]
      (.note (.rem "\n2^t by the core of exp2f: adding the shifter gives s, whose word sb holds") <|
       .note (.rem "the integer part and table index of t; r = t - (s - shifter) is the rest.") <|
       .let_ "s" (.add64 (v# 0) (.f64 wSH))
      (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
      (.let_ "sb" (.bits64 (v# 1))
      (.bits (.rnd ec)))))
      (.flag .overflow (.f32 0x7f000000) (.word 0x7f800000#32)))))

/-- The call of the core on `(x, n)`. -/
def cmCallIR (name lname kname : String) (W : L2Words) (C : CPWords)
    (ec : ∀ {Γ : List Ty}, Exp (.u64 :: .f64 :: Γ) .f64) {Γ : List Ty} (x : Exp Γ .f32)
    (n : Exp Γ .u64) : Exp Γ .u32 :=
  .call (ps := [.f32, .u64]) (params := ["x", "n"]) name .hot (cmMagIR lname kname W C ec)
    (.tcons x (.tcons n .tnil))

/-- `compoundnf`, in the context `[n, x]`, around the core `mag`. -/
def cmfIR (mag : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .u64 → Exp Γ .u32) : Exp [.u64, .f32] .f32 :=
  -- ux: [n, x]
  .note (.rem "compoundn: (1 + x)^n, with the special cases of C23 (Annex F).") <|
  .let_ "ux" (.bits (v# 1))
  -- [ux, n, x]
  (.note (.rem "-1 < x < +inf. x = +-0 or n = 0 gives 1.") <|
   .ite (.ult (v# 0) (.iadd (.word 0x7f800000#32) (.shl (.shr (v# 0) 31) 30)))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.ofBits (.word 0x3f800000#32))
      (.ite (.eq (v# 1) (.word 0#64)) (.ofBits (.word 0x3f800000#32)) (.ofBits (mag (v# 2) (v# 1)))))
    (.note (.rem "\nn = 0: 1, but NaN (invalid) for x < -1.") <|
     .ite (.eq (v# 1) (.word 0#64))
      (.ite (.ult (.isub (v# 0) (.word 0xbf800001#32)) (.word 0x40000000#32))
        (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))) (.ofBits (.word 0x3f800000#32)))
      (.note (.rem "x = -1: +inf with divide-by-zero for n < 0, +0 for n > 0.") <|
       .ite (.eq (v# 0) (.word 0xbf800000#32))
        (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1))
          (.flag .divByZero (.f32 0) (.ofBits (.word 0x7f800000#32))) (.ofBits (.word 0#32)))
        (.note (.rem "x = +inf: +0 for n < 0, +inf for n > 0. Otherwise x < -1 or NaN: NaN") <|
         .note (.rem "(invalid unless x is NaN).") <|
         .ite (.eq (v# 0) (.word 0x7f800000#32))
          (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1)) (.ofBits (.word 0#32))
            (.ofBits (.word 0x7f800000#32)))
          (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))))

/-! ## The programs are the models -/

-- The linter misses that `rfl` closes the goals `simp_all` leaves.
set_option linter.unusedTactic false in
/-- In round-to-nearest, `evalM` is `evalP` (`Mathri.IR.Mode`'s, which is private). -/
private theorem evalM_nearest (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (ρ : Env Γ) : e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

theorem cmLIR_eval (kname : String) (W : L2Words) (C : CPWords) (ux : BitVec 32) (x : Binary32) :
    (cmLIR kname W C).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      cmLU W C ux x := by
  rw [← evalM_nearest]
  unfold cmLIR cmLU
  simp only [Exp.evalM, Env.get, lpSmallIR_evalM,
    lpMainIR_evalM .nearest kname (Mathri.Log2.lcpKerIR_evalM .nearest W C)]
  rfl

/-- The core's model, for the shell. -/
abbrev CmMagOK (mag : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .u64 → Exp Γ .u32)
    (magF : Binary32 → BitVec 64 → BitVec 32) : Prop :=
  ∀ {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) (ρ : Env Γ),
    (mag x n).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      magF (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)

theorem cmCallIR_ok (name lname kname : String) (W : L2Words) (C : CPWords)
    {ec : ∀ {Γ : List Ty}, Exp (.u64 :: .f64 :: Γ) .f64} {ecF : BitVec 64 → Binary64 → Binary64}
    (hec : ∀ {Γ : List Ty} (sb : BitVec 64) (r : Binary64) (ρ : Env Γ),
      (ec (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons sb (.cons r ρ)) = ecF sb r) :
    CmMagOK (fun x n => cmCallIR name lname kname W C ec x n) (cmMag W C ecF) := by
  intro Γ x n ρ
  have hL := cmLIR_eval kname W C
  simp only [cmCallIR, cmMagIR, Exp.evalP, Env.pushT]
  erw [hL, hec]
  rfl

theorem cmfIR_eval {mag : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .u64 → Exp Γ .u32}
    {magF : Binary32 → BitVec 64 → BitVec 32} (hm : CmMagOK mag magF) (x : Binary32)
    (n : BitVec 64) :
    (cmfIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      cmfG magF x n := by
  simp only [cmfIR, Exp.evalP, Env.get, hm]
  rfl

end Mathri.Compoundn
