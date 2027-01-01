/-
The binary32 `sin` and `cos` at once out of `2^-12 ≤ |x| < 2^20`: one Payne–Hanek reduction of `mathri_sinf_p0_any`,
and its kernel at the index `i` for the sine and `i + 64` for the cosine. Out of that range the results are those of
`mathri_sinf_p0_any` and `mathri_cosf_p0_any` in every mode (`farFn_runM`), and so is the proof.
-/
module

public import Mathri.Sin.F32.P0.AnyFn
public import Mathri.Cos.F32.P0.AnyFn
public import Mathri.Sin.F32.AnyMode.RowDir
public import Mathri.IR.ModeIn
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.Cos Mathri.Sin.Row FloatLib.Floats

/-- The last rounding: on the words in the directed modes (`dir`), the conversion in round-to-nearest. -/
def farRnd {Γ : List Ty} (dir : Bool) (a : Exp Γ .f64) : Exp Γ .f32 := if dir then F32.rndWIR a else .rnd a

/-- The reduction and the two kernels, in the context `[ax, ux, x]`. -/
def farPHIR (dir : Bool) (k : KerImpl) (W : CRWords) : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "\nPayne-Hanek reduction (|x| >= 2^20): mantissa m and biased exponent b of |x|.") <|
  .let_ "m" (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "b" (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.note (.rem "Multiply m by 128 bits of the table of 2^(b-23)/pi, from 32-bit limbs.") <|
  .let_ "P3" (.imul (v# 1) (.table "" W.T3 (v# 0)))
  (.let_ "P2" (.iadd (.imul (v# 2) (.table "" W.T2 (v# 1))) (.shr (v# 0) 32))
  (.let_ "P1" (.iadd (.imul (v# 3) (.table "" W.T1 (v# 2))) (.shr (v# 0) 32))
  (.let_ "P0" (.iadd (.imul (v# 4) (.table "" W.T0 (v# 3))) (.shr (v# 0) 32))
  (.note (.rem "fhi, flo: the high and low 64 bits of the product.") <|
  .let_ "fhi" (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ "flo" (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32) (.and (v# 4) (.word 0xffffffff#64)))
  (.note (.rem "\nSplit: the top byte of r is the index i, rounded; rem is the signed rest.") <|
  .let_ "r" (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ "rem" (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ "lb" (.and (v# 3) (.word 0xff#64))
  (.note (.rem "The rest t of the fraction as a double, in two parts to keep its precision.") <|
  .let_ "t" (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19))) (.f64 w2m101)))
  (.let_ "i" (.trunc (.shr (v# 3) 56))
  (.let_ "y" (farRnd dir (k.IR W _))
  (.note (.rem "cos x = sin(x + pi/2): the index 64 further on.") <|
   .let_ "tc" (v# 2)
  (.let_ "ic" (.iadd (v# 2) (.word 64#32))
  (.let_ "cosx" (farRnd dir (k.IR W _))
  (.note (.rem "The reduction used |x|; sine is odd.") <|
   .let_ "sinx" (.ite (.lt (v# 19) (.f32 0)) (.neg (v# 3)) (v# 3))
    (.tcons (v# 0) (.tcons (v# 1) .tnil)))))))))))))))))))

/-- The program. -/
def farFn (dir : Bool) (k : KerImpl) (W : CRWords) (name : String) : Fn1I :=
  ⟨name, .let_ "ux" (.bits (v# 0))
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
      (.ite (.ult (v# 0) (.word 0x7f800000#32))
        (.note (.rem "|x| < 2^-12 gives x and 1.") <|
        .ite (.lt (.abs (v# 2)) (.f32 0x39800000))
          (.tcons (.flag .underflow (v# 2) (v# 2)) (.tcons (.f32 0x3f800000) .tnil)) (farPHIR dir k W))
        (.tcons (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))) (.tcons (.ofBits (.word 0x7fc00000#32)) .tnil))))⟩

private theorem farRnd_evalM {Γ : List Ty} (m : Mode) {dir : Bool} (h : dir = true ↔ m ≠ .nearest) (a : Exp Γ .f64)
    (ρ : Env Γ) : (farRnd dir a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      F32.rndBF m (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  by_cases hm : m = .nearest
  · subst hm
    have : dir = false := by cases dir <;> simp_all
    subst this; rfl
  · have : dir = true := h.2 hm
    subst this
    simp only [farRnd, ite_true, F32.rndWIR_evalM, F32.rndBF, hm, ite_false]

private theorem farPHIR_evalM (m : Mode) {dir : Bool} (h : dir = true ↔ m ≠ .nearest) (k : KerImpl) (W : CRWords)
    (ax ux : BitVec 32) (x : Binary32) :
    (farPHIR dir k W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      ((if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -F32.rndBF m (kerAt (k.F m) W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2)
      else F32.rndBF m (kerAt (k.F m) W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2)),
      F32.rndBF m (kerAt (k.F m) W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1
        ((crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2 + 64#32)), ()) := by
  simp only [farPHIR, Exp.evalM, Env.get, farRnd_evalM m h, k.evalM, decide_eq_true_eq]
  rfl

/-- **Out of the range of the short path the program is the two programs of every mode.** -/
theorem farFn_runM (m : Mode) {dir : Bool} (hd : dir = true ↔ m ≠ .nearest) (k : KerImpl) (W : CRWords) (name : String)
    {x : Binary32} (h : ¬ dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) :
    (farFn dir k W name).runM m x = (anySinFG m (k.F m) W x, anyCosFG m (k.F m) W x) := by
  unfold farFn Fn1I.runM anySinFG anyCosFG
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, farPHIR_evalM m hd]
  by_cases h1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat
  · simp only [h1, ite_true]
    by_cases h2 : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32)
    · simp only [h2, ite_true]
    · have h3 : ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) := by
        intro h3
        apply h
        rw [F32.ax_toNat] at h1
        have hx : F32.Fin32 x := F32.fin_of_magword h1
        obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
        obtain ⟨f2, v2⟩ := F32.of_decodes (w := 0x49800000) (q := 1048576) (by decide +kernel)
        rw [F32.lt_iff (F32.abs_fin hx) f1, F32.val_abs hx, v1] at h2
        rw [F32.lt_iff (F32.abs_fin hx) f2, F32.val_abs hx, v2] at h3
        push_cast at h2 h3
        have a := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
        have b := F32.word_cmp32 hx (c := 0x49800000) (by norm_num)
        have e1 : F32.wordAbs32 0x39800000 = 1 / 4096 := by norm_num [F32.wordAbs32]
        have e2 : F32.wordAbs32 0x49800000 = 1048576 := by norm_num [F32.wordAbs32]
        rw [e1] at a; rw [e2] at b
        have w1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 := fun q => h2 (a.1 q)
        have w2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x49800000 := by
          by_contra q
          rcases (not_lt.1 q).lt_or_eq with q | q
          · exact absurd (b.2.2 q) (not_lt.2 h3.le)
          · exact absurd (b.2.1 q.symm) h3.ne
        unfold dirIn
        rw [BitVec.toNat_sub, F32.ax_toNat]
        change (2 ^ 32 - 0x39800000 + ExecFloat.Binary.toNatBits x % 2 ^ 31) % 2 ^ 32 < 0x10000000
        omega
      simp only [h2, h3, ite_false]
  · simp only [h1, ite_false]

end Mathri.Special.Sincos
