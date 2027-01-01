/-
What `mathri_pow_pN` runs outside round-to-nearest, in the caller's mode: for `p0` the faithful program of
`Mathri.Pow.F64.AnyMode.Fn`, for `p12` and `p25` the short one of `Mathri.Pow.F64.AnyMode.LiteKer`, behind the test of `y` of `Mathri.Pow.F64.Early`, so that a tiny or a huge `y` needs no
change of mode either; `mathri_pown_p12` and `mathri_pown_p25` the one for `pown` behind the multiplications of
`Mathri.Pow.F64.Small`.
-/
module

public import Mathri.Pow.F64.AnyMode.Inst
public import Mathri.Pow.F64.EarlyInst
public import Mathri.Pow.F64.AnyMode.LiteKer
import Mathri.Pow.F64.AnyMode.LiteLog
import Mathri.Pow.F64.AnyMode.LiteEnd

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.Early

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Pow.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (P0)
open Mathri.Pow.F64.Sel

/-- What a result in the caller's mode that is not NaN satisfies. -/
def PowOK (p : ℤ) (x y z : Binary64) : Prop :=
  Fin64 x ∧ val x ≠ 0 ∧ Fin64 y ∧ (val x < 0 → IsInt (val y)) ∧
    (val y = 0 ∨ ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 →
      z = ExecFloat.Binary.ofNatBits 0x3ff0000000000000) ∧ Close64 z (powR (val x) (val y)) p

theorem ok_of_alt {p : ℤ} {x y z : Binary64} (h : Inst.PowAlt p x y z) : PowOK p x y z :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun g => g.elim (absurd · h.2.2.2.2.1) (absurd · h.2.2.2.2.2.1), h.2.2.2.2.2.2⟩

/-- **What `mathri_pow_pN` keeps** when it tries a program `prog` outside round-to-nearest. -/
theorem try_ok (c : CertifiedPow) (prog : Fn2D) (m : Mode) (hm : m.InC)
    (H : ∀ x y, (m = .down ∨ m = .up ∨ m = .towardZero) →
      ExecFloat.Binary.isNaN (prog.runM m x y) = false → PowOK c.p x y (prog.runM m x y)) :
    PowSpec64F (fun x y => Kind.runTry .f64x2 c.fn prog m (x, y)) c.fn.fails c.p := by
  have cases : ∀ x y, Kind.runTry .f64x2 c.fn prog m (x, y) = c.fn.run x y ∨
      PowOK c.p x y (Kind.runTry .f64x2 c.fn prog m (x, y)) := by
    intro x y
    unfold Kind.runTry
    split_ifs with h
    · right
      have hm' : m = .down ∨ m = .up ∨ m = .towardZero := by
        rcases hm with h0 | h0
        · exact absurd h0 h.1
        · exact h0
      exact H x y hm' h.2
    · exact .inl rfl
  refine ⟨fun x y hd _ => ?_, ?_, fun x y _ => c.noFail x y⟩
  · beta_reduce
    rcases cases x y with e | a
    · rw [e]; exact c.sound.1 x y hd
    · exact a.2.2.2.2.2
  · exact PowEnds.patchExact c.sound.2 Mathri.Pow.F64.Fs.nan_fin64 Mathri.Pow.F64.Fs.one_bits64
      fun x y => (cases x y).imp_right fun a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩

/-- `f` behind the test of `y`. -/
def earlyFn (f : Fn2D) : Fn2D := ⟨f.name, earlyE f.body (.ofBits64 (.word 0x7ff8000000000000#64))⟩

theorem earlyFn_ok {f : Fn2D} {m : Mode} {p : ℤ} (hp : 0 ≤ p) {x y : Binary64}
    (hf : ExecFloat.Binary.isNaN (f.runM m x y) = false → PowOK p x y (f.runM m x y))
    (h : ExecFloat.Binary.isNaN ((earlyFn f).runM m x y) = false) : PowOK p x y ((earlyFn f).runM m x y) := by
  have e : (earlyFn f).runM m x y = f.runM m x y ∨
      (earlyFn f).runM m x y = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      (Sel.powG.evalP P0 (.cons y (.cons x .nil)) = true ∧ ¬ (Sel.absW y - wLo).toNat < wWid.toNat ∧
        (earlyFn f).runM m x y = earlyV x y) :=
    earlyE_eval m f.body (.ofBits64 (.word 0x7ff8000000000000#64)) x y
  rcases e with e | e | ⟨g, b, e⟩
  · rw [e] at h ⊢; exact hf h
  · rw [e, Inst.nan_isNaN'] at h; exact absurd h (by simp)
  · rw [e]
    obtain ⟨nx, fy, ev⟩ := Sel.powG_spec g
    obtain ⟨c, o⟩ := early_spec g b hp
    exact ⟨nx.fin, nx.ne, fy, fun q => by obtain ⟨m, hm⟩ := ev q; exact ⟨_, hm⟩, o, c⟩

/-- `powFix` behind the test of `y`. -/
def powFixE : Fn2D := earlyFn Inst.powFix

theorem powFix_ok {p : ℤ} (hp : 0 ≤ p) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64)
    (h : ExecFloat.Binary.isNaN (Inst.powFix.runM m x y) = false) : PowOK p x y (Inst.powFix.runM m x y) := by
  obtain ⟨hd, g, e⟩ := Inst.fix_of true _ hm h
  exact ok_of_alt (Inst.alt_of_dom hp hd g e)

/-- `c` after `powFixE` outside round-to-nearest. -/
def tryPowE (c : CertifiedPow) (hp : 0 ≤ c.p) (thm : String) : TryMode where
  F := pow
  onRun f g a := match a with
    | .cr => PowSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => PowSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPow c
  alt := powFixE
  anyMode m hm := try_ok c powFixE m hm fun x y hm' h => earlyFn_ok hp (powFix_ok hp hm' x y) h
  theorem_ := thm

def pow_p0 : TryMode := tryPowE EarlyInst.pow_p0 (by decide) "Mathri.Pow.F64.AnyMode.Early.pow_p0"

/-! ## The short program -/

/-- The short program of the caller's mode, `powFix` between `448` and `1080`. -/
def powLite (name : String) : Fn2D := ⟨name, Lite.powIR T0 E256 "pow_any_full" Inst.powFix.body⟩

theorem powLite_alt (name : String) {p : ℤ} (hp : 12 ≤ p) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64)
    (h : ExecFloat.Binary.isNaN ((powLite name).runM m x y) = false) :
    Inst.PowAlt p x y ((powLite name).runM m x y) := by
  have e : (powLite name).runM m x y = _ := Lite.powIR_evalM m T0 E256 "pow_any_full" Inst.powFix.body x y
  rw [e] at h ⊢
  by_cases d : powDom x y = true
  swap
  · rw [ite_eq_right d, Inst.nan_isNaN'] at h; exact absurd h (by simp)
  rw [ite_eq_left d] at h ⊢
  obtain ⟨fx, x0, b, fy, y0⟩ := Mathri.Pow.F64.Fs.powG'_dom (show Mathri.Pow.F64.Fs.powG'.evalP
    Mathri.Pow.F64.Fs.P0 (.cons y (.cons x .nil)) = true from d)
  obtain ⟨ft, -, et⟩ := Lite.tV_spec m d
  have mk : ∀ z, Close64 z (powR (val x) (val y)) p → Inst.PowAlt p x y z := fun z c =>
    ⟨fx, x0.ne', fy, fun c => absurd c (not_lt.2 x0.le), y0, b, c⟩
  by_cases c1 : (Lite.atW (Lite.tV m T0 x y)).toNat < Lite.wA.toNat
  · rw [ite_eq_left c1]
    have := Lite.near_spec m ft et c1
    rw [rpow_eq x0] at this
    exact mk _ (this.mono hp)
  rw [ite_eq_right c1] at h ⊢
  by_cases c2 : (Lite.atW (Lite.tV m T0 x y)).toNat < Lite.wF.toNat
  · rw [ite_eq_left c2] at h ⊢
    obtain ⟨hd, g, e⟩ := Inst.fix_of true "mathri_pow_any" hm h
    exact Inst.alt_of_dom ((by decide : (0 : ℤ) ≤ 12).trans hp) hd g e
  · rw [ite_eq_right c2]
    have := Lite.far_spec ft et c2 ((by decide : (0 : ℤ) ≤ 12).trans hp)
    rw [rpow_eq x0] at this
    exact mk _ this

/-- `c` after the short program, behind the test of `y`, outside round-to-nearest. -/
def tryPowL (c : CertifiedPow) (hp : 12 ≤ c.p) (thm : String) : TryMode where
  F := pow
  onRun f g a := match a with
    | .cr => PowSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => PowSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPow c
  alt := earlyFn (powLite "mathri_pow_any")
  anyMode m hm := try_ok c _ m hm fun x y hm' h =>
    earlyFn_ok ((by decide : (0 : ℤ) ≤ 12).trans hp) (fun h => ok_of_alt (powLite_alt _ hp hm' x y h)) h
  theorem_ := thm

def pow_p12 : TryMode := tryPowL EarlyInst.pow_p12 (by decide) "Mathri.Pow.F64.AnyMode.Early.pow_p12"
def pow_p25 : TryMode := tryPowL EarlyInst.pow_p25 (by decide) "Mathri.Pow.F64.AnyMode.Early.pow_p25"

/-- `c` after the short program outside round-to-nearest. -/
def tryPowrL (c : CertifiedPowr) (hp : 12 ≤ c.p) (thm : String) : TryMode where
  F := powr
  onRun f g a := match a with
    | .cr => PowrSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => PowrSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPowr c
  alt := powLite "mathri_powr_any"
  anyMode m hm := Inst.powr_try_spec c _ m hm fun x y hm' h => by
    refine ⟨powLite_alt _ hp hm' x y h, ?_⟩
    have e : (powLite "mathri_powr_any").runM m x y = _ :=
      Lite.powIR_evalM m T0 E256 "pow_any_full" Inst.powFix.body x y
    rw [e] at h
    by_cases d : powDom x y = true
    · exact (Mathri.Pow.F64.Fs.powG'_dom (show Mathri.Pow.F64.Fs.powG'.evalP
        Mathri.Pow.F64.Fs.P0 (.cons y (.cons x .nil)) = true from d)).2.1
    · rw [ite_eq_right d, Inst.nan_isNaN'] at h; exact absurd h (by simp)
  theorem_ := thm

def powr_p12 : TryMode := tryPowrL Mathri.Pow.F64.SelInst.powr_p12 (by decide) "Mathri.Pow.F64.AnyMode.Early.powr_p12"
def powr_p25 : TryMode := tryPowrL Mathri.Pow.F64.SelInst.powr_p25 (by decide) "Mathri.Pow.F64.AnyMode.Early.powr_p25"

/-! ## `pown` -/

/-- `pownFix` behind the multiplications for `|n| ≤ 4`. -/
def pownFixE : Fn2ND :=
  ⟨Inst.pownFix.name, smallE Inst.pownFix.body (.ofBits64 (.word 0x7ff8000000000000#64))⟩

/-- **What `mathri_pown_pN`, `N ≥ 6`, keeps** when it tries `pownFixE` outside round-to-nearest. -/
theorem pown_ok (c : CertifiedPown) (hp : 6 ≤ c.p) (m : Mode) (hm : m.InC) :
    PownSpec64F (fun x n => Kind.runTry .f64n c.fn pownFixE m (x, n)) c.fn.fails c.p := by
  have F := Inst.pown_fix_spec c ((by decide : (0 : ℤ) ≤ 6).trans hp) m hm
  have f : PownSpec64 (fun x n => Kind.runTry .f64n c.fn Inst.pownFix m (x, n)) c.p :=
    ⟨fun x n fx x0 => F.1 x n fx x0 (c.noFail x n), F.2.1⟩
  have r := pown_mix (r := fun x n => Kind.runTry .f64n c.fn pownFixE m (x, n)) f c.sound fun x n => by
    have e : pownFixE.runM m x n = Inst.pownFix.runM m x n ∨
        pownFixE.runM m x n = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
        MulOK c.p x n (pownFixE.runM m x n) :=
      smallE_eval m Inst.pownFix.body (.ofBits64 (.word 0x7ff8000000000000#64)) x n hp
    have t : ∀ a : Fn2ND, Kind.runTry .f64n c.fn a m (x, n) =
        if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (a.runM m x n) = false then a.runM m x n else c.fn.run x n :=
      fun a => by unfold Kind.runTry Kind.isNaN Kind.runMD Kind.runD; rfl
    rw [t, t]
    rcases e with e | e | e
    · left; rw [e]
    · right; left
      rw [e, Inst.nan_isNaN', ite_eq_right (by simp)]
    · by_cases h : m ≠ .nearest ∧ ExecFloat.Binary.isNaN (pownFixE.runM m x n) = false
      · rw [ite_eq_left h]; exact .inr (.inr e)
      · rw [ite_eq_right h]; exact .inr (.inl rfl)
  exact ⟨fun x n fx x0 _ => r.1 x n fx x0, r.2, F.2.2⟩

/-- `c` after `pownFixE` outside round-to-nearest. -/
def tryPownE (c : CertifiedPown) (hp : 6 ≤ c.p) (thm : String) : TryMode where
  F := pown
  onRun f g a := match a with
    | .cr => PownSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => PownSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPown c
  alt := pownFixE
  anyMode m hm := pown_ok c hp m hm
  theorem_ := thm

def pown_p12 : TryMode := tryPownE EarlyInst.pown_p12 (by decide) "Mathri.Pow.F64.AnyMode.Early.pown_p12"
def pown_p25 : TryMode := tryPownE EarlyInst.pown_p25 (by decide) "Mathri.Pow.F64.AnyMode.Early.pown_p25"

/-- What they try, for `tools/emit1.py`. -/
def powAny : Fn2D := { powFixE with name := "mathri_pow_any" }
def powAnyL : Fn2D := earlyFn (powLite "mathri_pow_any")
def pownAny : Fn2ND := { pownFixE with name := "mathri_pown_any" }

end Mathri.Pow.F64.AnyMode.Early
