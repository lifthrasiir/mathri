/-
The last rounding on the words in the vector programs of asinhf, acoshf and atanhf.
Even the smallest nonzero kernel result is far above the subnormal range of binary32.
-/
module

public import Mathri.Asinh.F32.P0.Inst
public import Mathri.F32.RndNormal
import Mathri.Asinh.F32.Pn.LogArm
import Mathri.F32.Class
import Mathri.F32.InShellSpec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.FastRound

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Asinh
open Mathri.F32 (wordOf ax_toNat)

private theorem round_eq {K : Binary64} {F : ℝ}
    (hk : Fin64 K ∧ 0 ≤ F ∧ |val K - F| ≤ F / 2 ^ 28 ∧ val K ≤ 2 ^ 7)
    (hf : 1 / 2 ^ 25 ≤ F) : F32.rndNormalF K = F32.rndBF .down K := by
  apply F32.rndNormalF_eq hk.1
  linarith only [hf, (abs_le.1 hk.2.2.1).1]

private theorem frac_lb {A : ℝ} (h : 1 / 2 ^ 12 ≤ A) : 1 / 2 ^ 25 ≤ A / (1 + A) := by
  rw [le_div_iff₀ (by linarith only [h])]
  linarith only [h]

private theorem ax_fin {x : Binary32}
    (h : (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat) : F32.Fin32 x := by
  apply F32.fin_of_magword
  rw [ax_toNat] at h
  exact h

private theorem ax_lt_one {x : Binary32}
    (h : (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat) :
    F32.Fin32 x ∧ |F32.val x| < 1 := by
  have hx := ax_fin (x := x) (lt_trans h (by decide))
  refine ⟨hx, ?_⟩
  rw [ax_toNat] at h
  have q := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 h
  rw [show F32.wordAbs32 0x3f800000 = 1 by unfold F32.wordAbs32; norm_num] at q
  exact q

def asIR (fma : Bool) (T : List (BitVec 64)) : Exp [.f32] .f32 :=
  .note (.rem "asinhf, faithful in every rounding mode: a short binary64 logarithm, one") <|
  .note (.rem "rounding to float (absolute value taken), then the sign of x") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x7f800000#32))
    (.note (.rem "\nfinite x: |x| < 2^-12 returns x") <|
    .ite (.ult (v# 0) (.word 0x39800000#32))
      (.flag .underflow (v# 2) (v# 2))
      (.ofBits (.xor (.bits (.abs (Mathri.F32.rndNormalIR (fastAsinhKerIR fma T))))
        (.and (v# 1) (.word 0x80000000#32)))))
    (.note (.rem "\n+-inf returns inf with the sign of x, NaN returns the quiet NaN") <|
    .ite (.ult (v# 0) (.word 0x7f800001#32))
      (.ofBits (.xor (.word 0x7f800000#32) (.and (v# 1) (.word 0x80000000#32))))
      (.ofBits (.word 0x7fc00000#32)))))

/-- Handle tiny magnitudes first. The active logarithm lanes have a
normal-sized result, so their last rounding is just on the words. -/
def atIR (fma : Bool) (T : List (BitVec 64)) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x39800000#32))
    (.flag .underflow (v# 2) (v# 2))
    (.ite (.ult (v# 0) (.word 0x3f800000#32))
      (.ofBits (.xor (.bits (.abs (Mathri.F32.rndNormalIR (fastAtanhKerIR fma T))))
        (.and (v# 1) (.word 0x80000000#32))))
      (.ite (.eq (v# 0) (.word 0x3f800000#32))
        (.flag .divByZero (.f32 0)
          (.ofBits (.xor (.word 0x7f800000#32) (.and (v# 1) (.word 0x80000000#32)))))
        (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))))

def asFn (fma : Bool) (T : List (BitVec 64)) (name : String) : Fn1 := ⟨name, asIR fma T⟩
def atFn (fma : Bool) (T : List (BitVec 64)) (name : String) : Fn1 := ⟨name, atIR fma T⟩

variable {T : List (BitVec 64)}

theorem as_run (fma : Bool) (m : Mode) (hT : fastTabOK T = true) (name : String) (x : Binary32) :
    (asFn fma T name).runM m x = asinhfGB .down (fastAsinhKerM fma m T) x := by
  unfold asFn Fn1.runM asIR
  simp only [Exp.evalM, Env.get, F32.rndNormalIR_evalM, fastAsinhKerIR_evalM, decide_eq_true_eq]
  unfold asinhfGB
  change (if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then _ else _) = _
  split
  · rename_i h
    split
    · rfl
    rename_i hn
    have hx := ax_fin h
    have hA : 1 / 2 ^ 12 ≤ |F32.val x| := not_lt.1 fun e => hn ((F32.tiny_test hx).2 (by norm_num at e; exact e))
    have hr := round_eq (fastAsinhKerM_ok fma m hT x hx hA)
      ((frac_lb hA).trans (LogArm.arsinh_ge (abs_nonneg _)))
    unfold F32.wordOf at hr
    rw [hr]
    rfl
  · rfl

theorem at_run (fma : Bool) (m : Mode) (hT : fastTabOK T = true) (name : String) (x : Binary32) :
    (atFn fma T name).runM m x = atanhfGB .down (fastAtanhKerM fma m T) x := by
  unfold atFn Fn1.runM atIR
  simp only [Exp.evalM, Env.get, F32.rndNormalIR_evalM, fastAtanhKerIR_evalM, decide_eq_true_eq]
  unfold atanhfGB F32.wordOf
  set a := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 with ha
  split
  · rename_i ht
    have hh := lt_trans ht (show (0x39800000#32).toNat < (0x3f800000#32).toNat by decide)
    simp only [hh, ↓reduceIte]
  rename_i hn
  split
  · rename_i h
    obtain ⟨hx, hx1⟩ := ax_lt_one (x := x) h
    have hA : 1 / 2 ^ 12 ≤ |F32.val x| := not_lt.1 fun e => hn ((F32.tiny_test hx).2 (by norm_num at e; exact e))
    have hr := round_eq (fastAtanhKerM_ok fma m hT x hx ⟨hA, hx1⟩)
      ((frac_lb hA).trans (LogArm.artanh_ge (abs_nonneg _) hx1))
    change F32.rndNormalF (fastAtanhKerM fma m T a) = _ at hr
    rw [hr]
    rfl
  · rename_i h
    have eq : a = 0x3f800000#32 ↔ a.toNat < (0x3f800001#32).toNat := by
      rw [← BitVec.toNat_inj]
      rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at h ⊢
      rw [show (0x3f800001#32).toNat = 0x3f800001 from rfl]
      omega
    simp only [eq]
    rfl

/-- Only strict interior inputs need the kernel. In particular `acosh(1)`
returns positive zero in every mode, before any last rounding. -/
def acIR (fma : Bool) (T : List (BitVec 64)) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 0x3f800001#32)) (.word 0x3fffffff#32))
    (.abs (F32.rndNormalIR (fastAcoshKerIR fma T)))
    (.ite (.eq (v# 0) (.word 0x3f800000#32)) (.f32 0)
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

def acFn (fma : Bool) (T : List (BitVec 64)) (name : String) : Fn1 := ⟨name, acIR fma T⟩

def atOne (K : BitVec 32 → Binary64) (w : BitVec 32) : Binary64 :=
  if w = 0x3f800000#32 then ExecFloat.Binary.ofNatBits 0 else K w

private theorem atOne_ok (fma : Bool) (m : Mode) (hT : fastTabOK T = true) :
    KerMOK (atOne (fastAcoshKerM fma m T)) wordOf (fun x => Real.arcosh (F32.val x))
      (fun x => 1 ≤ F32.val x) := by
  intro x hx hx1
  unfold atOne
  split
  · rename_i he
    have hb := F32.wordOf_toNat x
    rw [he, show (0x3f800000#32).toNat = 0x3f800000 from rfl] at hb
    have h1 : F32.val x = 1 := by
      rw [F32.val_eq_wordVal hx (by omega), ← hb]
      unfold F32.wordVal F32.wordAbs32
      norm_num
    dsimp only
    rw [h1, show Real.arcosh 1 = 0 by rw [Real.arcosh]; norm_num]
    have hv : val (ExecFloat.Binary.ofNatBits 0) = 0 := sp64_zero64.2
    exact ⟨sp64_zero64.1, le_rfl, by rw [hv]; norm_num, by rw [hv]; norm_num⟩
  · exact fastAcoshKerM_ok fma m hT x hx hx1

private theorem ac_range (w : BitVec 32) :
    (w - 0x3f800001#32).toNat < (0x3fffffff#32).toNat ↔
      (w - 0x3f800000#32).toNat < (0x40000000#32).toNat ∧ w ≠ 0x3f800000#32 := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub, Ne, ← BitVec.toNat_inj,
    show (0x3f800001#32).toNat = 0x3f800001 from rfl, show (0x3fffffff#32).toNat = 0x3fffffff from rfl,
    show (0x3f800000#32).toNat = 0x3f800000 from rfl, show (0x40000000#32).toNat = 0x40000000 from rfl]
  omega

private theorem ac_gt {x : Binary32} (hx : F32.Fin32 x) (hx1 : 1 ≤ F32.val x)
    (hne : wordOf x ≠ 0x3f800000#32) : 1 / 2 ^ 25 ≤ Real.arcosh (F32.val x) := by
  have hb := acosh_dom.2 ⟨hx, hx1⟩
  rw [BitVec.toNat_sub, show (0x3f800000#32).toNat = 0x3f800000 from rfl,
    show (0x40000000#32).toNat = 0x40000000 from rfl, F32.wordOf_toNat] at hb
  rw [Ne, ← BitVec.toNat_inj, F32.wordOf_toNat, show (0x3f800000#32).toNat = 0x3f800000 from rfl] at hne
  have h23 : 1 + 1 / 2 ^ 23 ≤ F32.val x := by
    have he := F32.bits32_lt x
    obtain ⟨-, h, g⟩ := F32.word_cmp32 hx (c := 0x3f800001) (by norm_num)
    have h' : F32.wordAbs32 0x3f800001 ≤ |F32.val x| := by
      rcases eq_or_lt_of_le (show 0x3f800001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega) with he | hl
      · exact (h he.symm).symm.le
      · exact (g hl).le
    rw [abs_of_nonneg (by linarith only [hx1]), show F32.wordAbs32 0x3f800001 = 1 + 1 / 2 ^ 23 by
      unfold F32.wordAbs32; norm_num] at h'
    exact h'
  exact le_trans (by norm_num)
    (LogArm.arcosh_ge (s0 := 0) (by norm_num) (by norm_num) (by norm_num) h23)

private theorem ac_out {w : BitVec 32} (h : ¬(w - 0x3f800000#32).toNat < (0x40000000#32).toNat) :
    (w - 0x3f800000#32).toNat < (0x40000001#32).toNat ↔ w = 0x7f800000#32 := by
  rw [BitVec.toNat_sub, show (0x3f800000#32).toNat = 0x3f800000 from rfl] at h ⊢
  rw [show (0x40000000#32).toNat = 0x40000000 from rfl] at h
  rw [show (0x40000001#32).toNat = 0x40000001 from rfl, ← BitVec.toNat_inj,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl]
  omega

theorem ac_run (fma : Bool) (m : Mode) (hT : fastTabOK T = true) (name : String) (x : Binary32) :
    (acFn fma T name).runM m x = acoshfAbsGB .down (atOne (fastAcoshKerM fma m T)) x := by
  unfold acFn Fn1.runM acIR
  simp only [Exp.evalM, Env.get, F32.rndNormalIR_evalM, fastAcoshKerIR_evalM, decide_eq_true_eq]
  unfold acoshfAbsGB atOne F32.wordOf
  set w := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) with hw
  simp only [ac_range]
  by_cases ho : w = 0x3f800000#32
  · rw [ho]
    simp +decide only [ite_true, ite_false]
  simp only [Ne, ho, not_false_eq_true, and_true, ↓reduceIte]
  split
  · rename_i h
    obtain ⟨hx, hx1⟩ := (acosh_dom (x := x)).1 h
    have hr := round_eq (fastAcoshKerM_ok fma m hT x hx hx1) (ac_gt hx hx1 ho)
    change F32.rndNormalF (fastAcoshKerM fma m T w) = _ at hr
    rw [hr]
  · rename_i h
    simp only [ac_out h]
    rfl

theorem as_spec (fma : Bool) (hT : fastTabOK T = true) (name : String) (m : Mode) :
    AsinhSpec32 ((asFn fma T name).runM m) 0 := by
  rw [funext (as_run fma m hT name)]
  exact asinhfGB_faithful .down (fastAsinhKerM_ok fma m hT)

theorem ac_spec (fma : Bool) (hT : fastTabOK T = true) (name : String) (m : Mode) :
    AcoshSpec32 ((acFn fma T name).runM m) 0 := by
  rw [funext (ac_run fma m hT name)]
  exact acoshfAbsGB_faithful .down (atOne_ok fma m hT)

theorem at_spec (fma : Bool) (hT : fastTabOK T = true) (name : String) (m : Mode) :
    AtanhSpec32 ((atFn fma T name).runM m) 0 := by
  rw [funext (at_run fma m hT name)]
  exact atanhfGB_faithful .down (fastAtanhKerM_ok fma m hT)

end Mathri.Asinh.FastRound

namespace Mathri.Asinh.F32.P0.Vector

open Mathri.Asinh Mathri.Asinh.F32.P0.FastData Mathri.Asinh.FastRound

def asinhf_p0 : CertifiedAsinhf where
  fn := asFn true T "mathri_asinhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Vector.asinhf_p0"
  sound := fn1_rn (S := fun f => AsinhSpec32 f 0) (as_spec true tabOK "mathri_asinhf_p0" .nearest)

/-- `asinhf_p0` is faithful in every rounding mode. -/
theorem asinhf_p0_any (m : Mathri.IR.Mode) : AsinhSpec32 (asinhf_p0.fn.runM m) 0 :=
  as_spec true tabOK "mathri_asinhf_p0" m

def asinhf_p0NoFma : CertifiedAsinhf where
  fn := asFn false T "mathri_asinhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Vector.asinhf_p0NoFma"
  sound := fn1_rn (S := fun f => AsinhSpec32 f 0) (as_spec false tabOK "mathri_asinhf_p0" .nearest)

/-- `asinhf_p0NoFma` is faithful in every rounding mode. -/
theorem asinhf_p0NoFma_any (m : Mathri.IR.Mode) : AsinhSpec32 (asinhf_p0NoFma.fn.runM m) 0 :=
  as_spec false tabOK "mathri_asinhf_p0" m

def acoshf_p0 : CertifiedAcoshf where
  fn := acFn true T "mathri_acoshf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Vector.acoshf_p0"
  sound := fn1_rn (S := fun f => AcoshSpec32 f 0) (ac_spec true tabOK "mathri_acoshf_p0" .nearest)

/-- `acoshf_p0` is faithful in every rounding mode. -/
theorem acoshf_p0_any (m : Mathri.IR.Mode) : AcoshSpec32 (acoshf_p0.fn.runM m) 0 :=
  ac_spec true tabOK "mathri_acoshf_p0" m

def acoshf_p0NoFma : CertifiedAcoshf where
  fn := acFn false T "mathri_acoshf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Vector.acoshf_p0NoFma"
  sound := fn1_rn (S := fun f => AcoshSpec32 f 0) (ac_spec false tabOK "mathri_acoshf_p0" .nearest)

/-- `acoshf_p0NoFma` is faithful in every rounding mode. -/
theorem acoshf_p0NoFma_any (m : Mathri.IR.Mode) : AcoshSpec32 (acoshf_p0NoFma.fn.runM m) 0 :=
  ac_spec false tabOK "mathri_acoshf_p0" m

def atanhf_p0 : CertifiedAtanhf where
  fn := atFn true T "mathri_atanhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Vector.atanhf_p0"
  sound := fn1_rn (S := fun f => AtanhSpec32 f 0) (at_spec true tabOK "mathri_atanhf_p0" .nearest)

/-- `atanhf_p0` is faithful in every rounding mode. -/
theorem atanhf_p0_any (m : Mathri.IR.Mode) : AtanhSpec32 (atanhf_p0.fn.runM m) 0 :=
  at_spec true tabOK "mathri_atanhf_p0" m

def atanhf_p0NoFma : CertifiedAtanhf where
  fn := atFn false T "mathri_atanhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Vector.atanhf_p0NoFma"
  sound := fn1_rn (S := fun f => AtanhSpec32 f 0) (at_spec false tabOK "mathri_atanhf_p0" .nearest)

/-- `atanhf_p0NoFma` is faithful in every rounding mode. -/
theorem atanhf_p0NoFma_any (m : Mathri.IR.Mode) : AtanhSpec32 (atanhf_p0NoFma.fn.runM m) 0 :=
  at_spec false tabOK "mathri_atanhf_p0" m

end Mathri.Asinh.F32.P0.Vector
