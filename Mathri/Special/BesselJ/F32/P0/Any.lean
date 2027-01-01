/-
`mathri_j0f_p0_any`, `mathri_j1f_p0_any`, `mathri_y0f_p0_any` and `mathri_y1f_p0_any` (`jAnyFn`, `yAnyFn`): `J_n(x)` and `Y_n(x)`
within an ulp in every rounding mode, with no axiom, which the `p0` programs run outside round-to-nearest: their scheme in binary64
in the caller's mode, with the number of the row by `nrM` and around the `log` of that mode (`Mathri.Special.F32.logAt_any`), then
rounded to nearest on its words, for `Y_1` with an infinity where the binary64 reaches the largest finite binary32.
-/
module

public import Mathri.Special.BesselJ.Promise
public import Mathri.Special.BesselJ.F32.P0.Inst
public import Mathri.Special.BesselJ.F32.AnyOut
public import Mathri.Special.F32.LogAt
public import Mathri.Special.IR.Call1
public import Mathri.Log.F64.AnyMode.NoFma.Inst
public import Mathri.Registry.Base
import Mathri.F64.Cvt
import Mathri.F64.Ops
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Grid

@[expose] public section

set_option exponentiation.threshold 2000
set_option maxRecDepth 2000

namespace Mathri.Special.BesselJ.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.BesselJ Mathri.Special.BesselJ.F32

/-! ## `J` -/

/-- The result's word at `±0`, `±∞` and NaN. -/
def coldJ (n : ℕ) (ux : BitVec 32) : BitVec 32 :=
  if (0x7f800000#32).toNat < (ux &&& 0x7fffffff#32).toNat then 0x7fc00000#32
  else if n = 0 then (if ux &&& 0x7fffffff#32 = 0#32 then 0x3f800000#32 else 0#32) else ux &&& 0x80000000#32

/-- `J_n` in the mode `m`. -/
def jAny (m : Mode) (fma : Bool) (n : ℕ) (D : Dt) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat then
    let a := extM m (ExecFloat.Binary.abs x)
    let v := valJM m fma D (ixJM m a) ux a
    F32.rndWF (if n = 0 then v else sgV ux v)
  else ExecFloat.Binary.ofNatBits (coldJ n ux).toNat

/-- The program. -/
def jAnyFn (fma : Bool) (n : ℕ) (D : Dt) (name : String) : Fn1 := ⟨name,
  .note (.rem "The scheme in binary64 in the current mode, rounded to nearest on its words.") <|
  -- [ux, x]
  .let_ "ux" (.bits (v# 0)) <|
  .ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.let_ "a" (.ext (.abs (v# 1))) <|
     .let_ "v" (valJMIR fma D ixJMIR) <|
     F32.rndWIR (if n = 0 then v# 0 else .ofBits64 (.xor (.bits64 (v# 0)) (.and (.shl (.zext (v# 2)) 32) (.word 0x8000000000000000#64)))))
    (.note (.rem "+-0, +-inf and NaN") <|
     .ofBits (.ite (.ult (.word 0x7f800000#32) (.and (v# 0) (.word 0x7fffffff#32))) (.word 0x7fc00000#32)
      (if n = 0 then .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.word 0x3f800000#32) (.word 0#32)
       else .and (v# 0) (.word 0x80000000#32))))⟩

theorem jAnyFn_runM (m : Mode) (fma : Bool) (n : ℕ) (D : Dt) (name : String) : (jAnyFn fma n D name).runM m = jAny m fma n D := by
  funext x
  have h := fun (a : Binary64) (ux : BitVec 32) (ρ : Env [.f32]) =>
    valJMIR_eval m fma D a ux ρ (ixJMIR_eval m (Γ := [.f64, .u32, .f32]) a (.cons a (.cons ux ρ)))
  unfold jAnyFn Fn1.runM jAny sgV coldJ
  by_cases hn : n = 0
  · simp only [Exp.evalM, Env.get, h, F32.rndWIR_evalM, decide_eq_true_eq, hn, ite_true]
    split_ifs <;> rfl
  · simp only [Exp.evalM, Env.get, h, F32.rndWIR_evalM, decide_eq_true_eq, hn, ite_false]
    split_ifs <;> rfl

theorem jAny_near (m : Mode) (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt} (hD : GoodJ n D) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) : F32.Fin32 (jAny m fma n D x) ∧ |F32.val (jAny m fma n D x) - jR n (F32.val x)| ≤ F32.ulp (jR n (F32.val x)) := by
  have hw := F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun e => h0 ((F32.val_word_sign x hx).2.2.2 e)
  have hf := F32.fin_ax hx
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hf
  obtain ⟨fa, va⟩ := extM_spec m (F32.abs_fin hx)
  rw [F32.val_abs hx] at va
  have h := valJM_near m fma hn hD hx rfl fa va (ixJM_spec m hx fa va)
  obtain ⟨k1, k2⟩ := j_sign hn hx h
  have g : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat := by
    rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw, show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
    omega
  unfold jAny
  dsimp only
  rw [ite_eq_left g]
  exact k1.out k2

theorem jAny_ends (m : Mode) (fma : Bool) {n : ℕ} (hn : n ≤ 1) (D : Dt) : JEnds32 n (jAny m fma n D) := by
  have hn' : n = 0 ∨ n = 1 := by omega
  have go : ∀ x : Binary32, ¬ ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat →
      jAny m fma n D x = ExecFloat.Binary.ofNatBits (coldJ n (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).toNat := by
    intro x h; unfold jAny; dsimp only; rw [ite_eq_right h]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx hz => ?_⟩
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl, F32.ax_toNat] at h
    have e := F32.word_abs_toNat _ (F32.bits32_lt x)
    rw [go x (by rw [BitVec.toNat_sub, e, show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]; omega),
      coldJ, ite_eq_left (by rw [e, show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega)]
    decide
  · rw [go _ (by decide +kernel)]; rcases hn' with rfl | rfl <;> decide +kernel
  · rw [go _ (by decide +kernel)]; rcases hn' with rfl | rfl <;> decide +kernel
  · have h := F32.word_zero hx hz
    have hw := F32.bits32_lt x
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) with e | e
    · rw [word_eq e, go _ (by decide +kernel)]; rcases hn' with rfl | rfl <;> decide +kernel
    · rw [word_eq e, go _ (by decide +kernel)]; rcases hn' with rfl | rfl <;> decide +kernel

theorem jAny_spec (m : Mode) (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt} (hD : GoodJ n D) (name : String) :
    JSpec32 n ((jAnyFn fma n D name).runM m) 0 := by
  rw [jAnyFn_runM]
  refine ⟨fun x hx => ?_, jAny_ends m fma hn D⟩
  rw [zpow_zero, one_mul]
  by_cases h0 : F32.val x = 0
  · rw [(jAny_ends m fma hn D).2.2.2 x hx h0]
    by_cases n0 : n = 0
    · subst n0
      obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      rw [ite_eq_left rfl, h0, jR_at_zero]
      change F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000) ∧ |F32.val (ExecFloat.Binary.ofNatBits 0x3f800000) - 1| ≤ _
      rw [v1, Rat.cast_one, sub_self, abs_zero]
      exact ⟨f1, le_trans (by positivity) (F32.ulp_ge 1)⟩
    · have n1 : n = 1 := by omega
      subst n1
      rw [ite_eq_right one_ne_zero, h0, jR_one_zero, sub_zero, abs_zero]
      exact ⟨hx, le_trans (by positivity) (F32.ulp_ge 0)⟩
  · exact jAny_near m fma hn hD hx h0

/-! ## `Y` -/

/-- The name of the calls of the logarithm. -/
def logName : String := "bessel_yf_log_any"

/-- The `log` of the caller's mode. -/
def logAny : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any logName

/-- `Y_n` in the mode `m`, around the `log` `l`. -/
noncomputable def yAny (m : Mode) (l : Binary64 → Binary64) (fma : Bool) (n : ℕ) (D : Dt) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 1#32).toNat < (0x7f7fffff#32).toNat then
    let a := extM m x
    let v := valYM m fma n D (l a) (ixYM m ux a) ux a
    if n = 0 then F32.rndWF v else outF v
  else ExecFloat.Binary.ofNatBits (coldY ux).toNat

/-- The program around the `log` `L`. -/
def yAnyIR (L : Fn1D) (fma : Bool) (n : ℕ) (D : Dt) : Exp [.f32] .f32 :=
  .note (.rem "The scheme in binary64 in the current mode, rounded to nearest on its words.") <|
  -- [ux, x]
  .let_ "ux" (.bits (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.let_ "v" (.let_ "a" (.ext (v# 1)) (valYMIR fma n D (call1 logName L (v# 1)) ixYMIR)) <|
      if n = 0 then F32.rndWIR (v# 0) else outIR)
    (.note (.rem "+-0, x < 0, +-inf and NaN") <|
     .ofBits (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.word 0xff800000#32)
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.word 0#32) (.word 0x7fc00000#32))))

def yAnyFn (fma : Bool) (n : ℕ) (D : Dt) (name : String) : Fn1 := ⟨name, yAnyIR logAny fma n D⟩

theorem yAnyIR_runM (m : Mode) (name : String) (L : Fn1D) (fma : Bool) (n : ℕ) (D : Dt) :
    (Fn1.mk name (yAnyIR L fma n D)).runM m = yAny m (L.runM m) fma n D := by
  funext x
  have hl := fun (a : Binary64) (ux : BitVec 32) (ρ : Env [.f32]) =>
    show (call1 logName L (v# 1) : Exp (.f64 :: .f64 :: .u32 :: [.f32]) .f64).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (mul64M m a a) (.cons a (.cons ux ρ))) = L.runM m a by
    simp only [call1, Exp.evalM, Env.get, Env.pushT, Fn1D.runM, List.reverseAux]
  have h := fun (a : Binary64) (ux : BitVec 32) (ρ : Env [.f32]) =>
    valYMIR_eval m fma n D a ux ρ (hl a ux ρ) (ixYMIR_eval m (Γ := [.f64, .f64, .u32, .f32]) ux a (.cons a (.cons a (.cons ux ρ))))
  unfold yAnyIR Fn1.runM yAny coldY
  by_cases hn : n = 0
  · subst hn
    simp only [Exp.evalM, Env.get, h, F32.rndWIR_evalM, decide_eq_true_eq, ite_true]
    split_ifs <;> rfl
  · simp only [Exp.evalM, Env.get, h, outIR_evalM, decide_eq_true_eq, hn, ite_false]
    split_ifs <;> rfl

theorem yAny_near (m : Mode) {l : Binary64 → Binary64} (hL : Mathri.Special.F32.LogAt l) (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt}
    (hD : GoodY n D) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) :
    Pow.Close32 (yAny m l fma n D x) (yR n (F32.val x)) 0 := by
  obtain ⟨p1, p2, p3⟩ := posword hx hp
  have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨fa, va⟩ := extM_spec m hx
  have h := valYM_near m fma hn hD hx hp fa va (L := l (extM m x)) (fun h0 h1 => log_rel hL fa h0 h1)
    (fun h0 h1 => ixYM_spec m hx h0 h1 fa va p1)
  unfold yAny
  dsimp only
  rw [ite_eq_left (by
    rw [BitVec.toNat_sub, hU, show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]; omega)]
  split_ifs with h0
  · subst h0
    have := h.out (y0_bnd (least hx hp))
    exact .inl ⟨this.1, by rw [zpow_zero, one_mul]; exact this.2⟩
  · obtain rfl : n = 1 := by omega
    exact h.outF (y1_top hp)

theorem yAny_ends (m : Mode) (l : Binary64 → Binary64) (fma : Bool) (n : ℕ) (D : Dt) : YEnds32 (yAny m l fma n D) :=
  cold_yEnds fun x h => by unfold yAny; dsimp only; rw [ite_eq_right h]

theorem yAny_spec (m : Mode) (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt} (hD : GoodY n D) (name : String) :
    YSpec32 n ((yAnyFn fma n D name).runM m) 0 := by
  rw [show (yAnyFn fma n D name).runM m = yAny m (logAny.runM m) fma n D from yAnyIR_runM m name logAny fma n D]
  exact ⟨fun x hx hp => yAny_near m (Mathri.Special.F32.logAt_any _ m) fma hn hD hx hp, yAny_ends m _ fma n D⟩

/-! ## The registrations -/

open Mathri.Registry Mathri.Special.BesselJ.F32.P0.Inst

/-- `mathri_j0f_p0_any`. -/
def j0fFn (fm : Bool) : Fn1 := jAnyFn fm 0 Data.J0 "mathri_j0f_p0_any"

theorem j0f_specM (fm : Bool) (m : Mode) : JSpec32 0 ((j0fFn fm).runM m) 0 :=
  jAny_spec m fm (by norm_num) good_j0 _

def j0fCert (fm : Bool) : CertifiedJf 0 where
  fn := j0fFn fm
  p := 0
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.j0fCert"
  sound := (funext (j0fFn fm).runM_nearest : (j0fFn fm).runM .nearest = (j0fFn fm).run) ▸ j0f_specM fm .nearest

def j0fAlt (fm : Bool) : AnyMode32 where
  F := BesselJ.j0f
  onRun f a := match a with
    | .cr => False
    | .p k => JSpec32 0 f k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofJ0f (j0fCert fm)
  anyMode := j0f_specM fm
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.j0f_specM"

theorem j0f_alt_any (p : CertifiedJf 0) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    JSpec32 0 (p.fn.runAlt (j0fFn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact j0f_specM fm m

def j0fAltFma : AltMode32 where
  F := BesselJ.j0f
  onRun := (j0fAlt true).onRun
  promise_iff := (j0fAlt true).promise_iff
  impl := ofJ0f j0f_p0
  alt := j0fAlt true
  anyMode := j0f_alt_any j0f_p0 true rfl
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.j0f_alt_any"

def j0fAltNoFma : AltMode32 where
  F := BesselJ.j0f
  onRun := (j0fAlt false).onRun
  promise_iff := (j0fAlt false).promise_iff
  impl := ofJ0f j0f_p0NoFma
  alt := j0fAlt false
  anyMode := j0f_alt_any j0f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.j0f_alt_any"

/-- `mathri_j1f_p0_any`. -/
def j1fFn (fm : Bool) : Fn1 := jAnyFn fm 1 Data.J1 "mathri_j1f_p0_any"

theorem j1f_specM (fm : Bool) (m : Mode) : JSpec32 1 ((j1fFn fm).runM m) 0 :=
  jAny_spec m fm (by norm_num) good_j1 _

def j1fCert (fm : Bool) : CertifiedJf 1 where
  fn := j1fFn fm
  p := 0
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.j1fCert"
  sound := (funext (j1fFn fm).runM_nearest : (j1fFn fm).runM .nearest = (j1fFn fm).run) ▸ j1f_specM fm .nearest

def j1fAlt (fm : Bool) : AnyMode32 where
  F := BesselJ.j1f
  onRun f a := match a with
    | .cr => False
    | .p k => JSpec32 1 f k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofJ1f (j1fCert fm)
  anyMode := j1f_specM fm
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.j1f_specM"

theorem j1f_alt_any (p : CertifiedJf 1) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    JSpec32 1 (p.fn.runAlt (j1fFn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact j1f_specM fm m

def j1fAltFma : AltMode32 where
  F := BesselJ.j1f
  onRun := (j1fAlt true).onRun
  promise_iff := (j1fAlt true).promise_iff
  impl := ofJ1f j1f_p0
  alt := j1fAlt true
  anyMode := j1f_alt_any j1f_p0 true rfl
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.j1f_alt_any"

def j1fAltNoFma : AltMode32 where
  F := BesselJ.j1f
  onRun := (j1fAlt false).onRun
  promise_iff := (j1fAlt false).promise_iff
  impl := ofJ1f j1f_p0NoFma
  alt := j1fAlt false
  anyMode := j1f_alt_any j1f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.j1f_alt_any"

/-- `mathri_y0f_p0_any`. -/
def y0fFn (fm : Bool) : Fn1 := yAnyFn fm 0 Data.Y0 "mathri_y0f_p0_any"

theorem y0f_specM (fm : Bool) (m : Mode) : YSpec32 0 ((y0fFn fm).runM m) 0 :=
  yAny_spec m fm (by norm_num) good_y0 _

def y0fCert (fm : Bool) : CertifiedYf 0 where
  fn := y0fFn fm
  p := 0
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.y0fCert"
  sound := (funext (y0fFn fm).runM_nearest : (y0fFn fm).runM .nearest = (y0fFn fm).run) ▸ y0f_specM fm .nearest

def y0fAlt (fm : Bool) : AnyMode32 where
  F := BesselJ.y0f
  onRun f a := match a with
    | .cr => False
    | .p k => YSpec32 0 f k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofY0f (y0fCert fm)
  anyMode := y0f_specM fm
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.y0f_specM"

theorem y0f_alt_any (p : CertifiedYf 0) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    YSpec32 0 (p.fn.runAlt (y0fFn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact y0f_specM fm m

def y0fAltFma : AltMode32 where
  F := BesselJ.y0f
  onRun := (y0fAlt true).onRun
  promise_iff := (y0fAlt true).promise_iff
  impl := ofY0f y0f_p0
  alt := y0fAlt true
  anyMode := y0f_alt_any y0f_p0 true rfl
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.y0f_alt_any"

def y0fAltNoFma : AltMode32 where
  F := BesselJ.y0f
  onRun := (y0fAlt false).onRun
  promise_iff := (y0fAlt false).promise_iff
  impl := ofY0f y0f_p0NoFma
  alt := y0fAlt false
  anyMode := y0f_alt_any y0f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.y0f_alt_any"

/-- `mathri_y1f_p0_any`. -/
def y1fFn (fm : Bool) : Fn1 := yAnyFn fm 1 Data.Y1 "mathri_y1f_p0_any"

theorem y1f_specM (fm : Bool) (m : Mode) : YSpec32 1 ((y1fFn fm).runM m) 0 :=
  yAny_spec m fm (by norm_num) good_y1 _

def y1fCert (fm : Bool) : CertifiedYf 1 where
  fn := y1fFn fm
  p := 0
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.y1fCert"
  sound := (funext (y1fFn fm).runM_nearest : (y1fFn fm).runM .nearest = (y1fFn fm).run) ▸ y1f_specM fm .nearest

def y1fAlt (fm : Bool) : AnyMode32 where
  F := BesselJ.y1f
  onRun f a := match a with
    | .cr => False
    | .p k => YSpec32 1 f k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofY1f (y1fCert fm)
  anyMode := y1f_specM fm
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.y1f_specM"

theorem y1f_alt_any (p : CertifiedYf 1) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    YSpec32 1 (p.fn.runAlt (y1fFn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact y1f_specM fm m

def y1fAltFma : AltMode32 where
  F := BesselJ.y1f
  onRun := (y1fAlt true).onRun
  promise_iff := (y1fAlt true).promise_iff
  impl := ofY1f y1f_p0
  alt := y1fAlt true
  anyMode := y1f_alt_any y1f_p0 true rfl
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.y1f_alt_any"

def y1fAltNoFma : AltMode32 where
  F := BesselJ.y1f
  onRun := (y1fAlt false).onRun
  promise_iff := (y1fAlt false).promise_iff
  impl := ofY1f y1f_p0NoFma
  alt := y1fAlt false
  anyMode := y1f_alt_any y1f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Any.y1f_alt_any"

end Mathri.Special.BesselJ.F32.P0.Any
