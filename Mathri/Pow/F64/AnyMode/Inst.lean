/-
The binary64 `pow` outside round-to-nearest, in the caller's mode where its guard and range test
pass:
`fix_spec`, `powr_fix_spec` and `pown_fix_spec`, what every `_pN` keeps when it tries the faithful
program first, and `powDir`, `powrDir`, `pownDir`, what the `_cr` try first. `powr` runs the
programs
of `pow`; `pown` converts `n`, exactly for `|n| ≤ 2^53`. The lemmas take the programs, with FMA (`f`) or
without, so that `Mathri.Pow.F64.AnyMode.NoFma.Inst` states the same.
-/
module

public import Mathri.Pow.Promise
public import Mathri.Pow.F64.AnyMode.Spec
public import Mathri.Pow.F64.AnyMode.OnN
public import Mathri.Pow.F64.CR.FastFns
public import Mathri.Pow.F64.SelP0Inst
public import Mathri.Pow.F64.SelInst
public import Mathri.Pow.F32.ClampFns
public import Mathri.Promise.Try

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.Inst

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Pow.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The faithful program of the caller's mode. -/
def powFix : Fn2D := powFixFn true T0 E256 "mathri_pow_any"

/-- The correctly rounded one. -/
def powCr : Fn2D := powCrFn true T0 E256 "mathri_pow_cr_any"

theorem nan_isNaN : ExecFloat.Binary.isNaN nanD = true := by decide +kernel

theorem nan_isNaN' :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) =
        true := by
  decide +kernel

/-- A result of the faithful program that is not NaN is faithful, and the guard holds. -/
theorem fix_of (f : Bool) (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x y : Binary64} (h : ExecFloat.Binary.isNaN ((powFixFn f T0 E256 name).runM m x y) = false) :
    powDom x y = true ∧ Fin64 ((powFixFn f T0 E256 name).runM m x y) ∧
      |val ((powFixFn f T0 E256 name).runM m x y) - powR (val x) (val y)| ≤
        ulp (powR (val x) (val y)) := by
  rw [powFixFn_runM] at h ⊢
  by_cases hd : powDom x y = true
  swap
  · rw [ite_eq_right hd, nan_isNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hd] at h ⊢
  unfold kRun at h ⊢
  by_cases hr : kRange (kTh m y (rM m f T0 x) (s0M m T0 x))
    (kTl m f y (rM m f T0 x) (s0M m T0 x) (llM T0 x))
  swap
  · rw [ite_eq_right hr, nan_isNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hr]
  exact ⟨hd, powFix_near f hm hd hr⟩

/-- Within an ulp is within `2^p` ulp for `p ≥ 0`. -/
theorem close_of_ulp {z : Binary64} {v : ℝ} {p : ℤ} (hp : 0 ≤ p) (f : Fin64 z)
    (e : |val z - v| ≤ ulp v) : Close64 z v p := by
  have hu : 0 ≤ ulp v := by
    obtain ⟨k, -, hk, -⟩ := ulp_spec v
    exact hk ▸ (zpow_pos (by norm_num) k).le
  exact .inl ⟨f, e.trans (le_mul_of_one_le_left hu (one_le_zpow₀ (by norm_num) hp))⟩

/-- What the rounded program returns: NaN, or `x^y` rounded in the mode. -/
theorem cr_of (f : Bool) (m : Mode) (x y : Binary64) (name : String) :
    ExecFloat.Binary.isNaN ((powCrFn f T0 E256 name).runM m x y) = true ∨
      (Fin64 x ∧ Fin64 y ∧ 0 < val x ∧
        IsRound m (powR (val x) (val y)) ((powCrFn f T0 E256 name).runM m x y)) := by
  rw [powCrFn_runM]
  by_cases hd : powDom x y = true
  swap
  · rw [ite_eq_right hd]; exact .inl nan_isNaN
  rw [ite_eq_left hd]
  unfold kRun
  by_cases hr : kRange (kTh m y (rM m f T0 x) (s0M m T0 x)) (kTl m f y (rM m f T0 x) (s0M m T0 x) (llM T0
      x))
  swap
  · rw [ite_eq_right hr]; exact .inl nan_isNaN
  rw [ite_eq_left hr]
  obtain ⟨-, fx, x0, fy, -⟩ := pow_red f m hd
  rcases powCr_near f m hd hr with e | e
  · left; rw [e]; exact nan_isNaN'
  · exact .inr ⟨fx, fy, x0, e⟩

/-- What a result of a faithful program that is not NaN satisfies. -/
def PowAlt (p : ℤ) (x y z : Binary64) : Prop :=
  Fin64 x ∧ val x ≠ 0 ∧ Fin64 y ∧ (val x < 0 → IsInt (val y)) ∧ val y ≠ 0 ∧
    ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 ∧ Close64 z (powR (val x) (val y)) p

/-- A faithful result under the guard. -/
theorem alt_of_dom {x y z : Binary64} {p : ℤ} (hp : 0 ≤ p) (h : powDom x y = true) (f : Fin64 z)
    (e : |val z - powR (val x) (val y)| ≤ ulp (powR (val x) (val y))) : PowAlt p x y z := by
  obtain ⟨fx, x0, b, fy, y0⟩ := Mathri.Pow.F64.Fs.powG'_dom (show Mathri.Pow.F64.Fs.powG'.evalP
    Mathri.Pow.F64.Fs.P0 (.cons y (.cons x .nil)) = true from h)
  exact ⟨fx, x0.ne', fy, fun c => absurd c (not_lt.2 x0.le), y0, b, close_of_ulp hp f e⟩

private theorem fix_alt (f : Bool) (name : String) {p : ℤ} (hp : 0 ≤ p) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64)
    (h : ExecFloat.Binary.isNaN ((powFixFn f T0 E256 name).runM m x y) = false) :
    PowAlt p x y ((powFixFn f T0 E256 name).runM m x y) := by
  obtain ⟨hd, g, e⟩ := fix_of f name hm h
  exact alt_of_dom hp hd g e

/-- **What `mathri_pow_pN` keeps** when it tries a program `prog` outside round-to-nearest. -/
theorem try_spec (c : CertifiedPow) (prog : Fn2D) (m : Mode) (hm : m.InC)
    (H : ∀ x y, (m = .down ∨ m = .up ∨ m = .towardZero) →
      ExecFloat.Binary.isNaN (prog.runM m x y) = false → PowAlt c.p x y (prog.runM m x y)) :
    PowSpec64F (fun x y => Kind.runTry .f64x2 c.fn prog m (x, y)) c.fn.fails c.p := by
  have cases : ∀ x y, Kind.runTry .f64x2 c.fn prog m (x, y) = c.fn.run x y ∨
      PowAlt c.p x y (Kind.runTry .f64x2 c.fn prog m (x, y)) := by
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
    · exact a.2.2.2.2.2.2
  · refine PowEnds.patchExact c.sound.2 Mathri.Pow.F64.Fs.nan_fin64 Mathri.Pow.F64.Fs.one_bits64
      fun x y => (cases x y).imp_right fun a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, ?_⟩
    rintro (h | h)
    · exact absurd h a.2.2.2.2.1
    · exact absurd h a.2.2.2.2.2.1

/-- **What `mathri_pow_pN` keeps** when it tries `powFix` outside round-to-nearest. -/
theorem fix_spec (c : CertifiedPow) (hp : 0 ≤ c.p) (m : Mode) (hm : m.InC) :
    PowSpec64F (fun x y => Kind.runTry .f64x2 c.fn powFix m (x, y)) c.fn.fails c.p :=
  try_spec c powFix m hm fun x y hm' h => fix_alt true _ hp hm' x y h

/-- `_cr` in the directed modes: the rounded program. -/
def powDirOf (f : Bool) (name thm : String) : TryDir where
  k := .f64x2
  func := "pow"
  F := .mk fun d => powR d.1 d.2
  dom := fun d => d.1 ≠ 0 ∧ (0 < d.1 ∨ IsInt d.2)
  alt := powCrFn f T0 E256 name
  anyMode := fun m _ d => by
    obtain ⟨x, y⟩ := d
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN ((powCrFn f T0 E256 name).runM m x y) = true ∨ ((Fin64 x ∧ Fin64 y) ∧
      (val x ≠ 0 ∧ (0 < val x ∨ IsInt (val y))) ∧
        IsRound m (powR (val x) (val y)) ((powCrFn f T0 E256 name).runM m x y))
    rcases cr_of f m x y name with h | ⟨fx, fy, x0, h⟩
    · exact .inl h
    · exact .inr ⟨⟨fx, fy⟩, ⟨x0.ne', .inl x0⟩, h⟩
  theorem_ := thm

/-- `mathri_pow_cr` in the directed modes. -/
def powDir : TryDir := powDirOf true "mathri_pow_cr_any" "Mathri.Pow.F64.AnyMode.Inst.powDir"

/-! ## `powr`: the programs of `pow` -/

def powrFix : Fn2D := powFixFn true T0 E256 "mathri_powr_any"
def powrCr : Fn2D := powCrFn true T0 E256 "mathri_powr_cr_any"

/-- **What `mathri_powr_pN` keeps** when it tries a program `prog` outside round-to-nearest. -/
theorem powr_try_spec (c : CertifiedPowr) (prog : Fn2D) (m : Mode) (hm : m.InC)
    (H : ∀ x y, (m = .down ∨ m = .up ∨ m = .towardZero) →
      ExecFloat.Binary.isNaN (prog.runM m x y) = false →
        PowAlt c.p x y (prog.runM m x y) ∧ 0 < val x) :
    PowrSpec64F (fun x y => Kind.runTry .f64x2 c.fn prog m (x, y)) c.fn.fails c.p := by
  have cases : ∀ x y, Kind.runTry .f64x2 c.fn prog m (x, y) = c.fn.run x y ∨
      (PowAlt c.p x y (Kind.runTry .f64x2 c.fn prog m (x, y)) ∧ 0 < val x) := by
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
    · exact a.1.2.2.2.2.2.2
  · refine PowrEnds.patchExact c.sound.2 Mathri.Pow.F64.Fs.nan_fin64 Mathri.Pow.F64.Fs.one_bits64
      fun x y => (cases x y).imp_right fun a => ⟨a.1.1, a.2, a.1.2.2.1, ?_⟩
    rintro (h | h)
    · exact absurd h a.1.2.2.2.2.1
    · exact absurd h a.1.2.2.2.2.2.1

/-- **What `mathri_powr_pN` keeps** when it tries `powrFix` outside round-to-nearest. -/
theorem powr_fix_spec (c : CertifiedPowr) (hp : 0 ≤ c.p) (m : Mode) (hm : m.InC) :
    PowrSpec64F (fun x y => Kind.runTry .f64x2 c.fn powrFix m (x, y)) c.fn.fails c.p :=
  powr_try_spec c powrFix m hm fun x y hm' h =>
    ⟨fix_alt true _ hp hm' x y h, by
      obtain ⟨hd, -⟩ := fix_of true _ hm' h
      exact (Mathri.Pow.F64.Fs.powG'_dom (show Mathri.Pow.F64.Fs.powG'.evalP Mathri.Pow.F64.Fs.P0
        (.cons y (.cons x .nil)) = true from hd)).2.1⟩

/-- `_cr` of `powr` in the directed modes. -/
def powrDirOf (f : Bool) (name thm : String) : TryDir where
  k := .f64x2
  func := "powr"
  F := .mk fun d => powR d.1 d.2
  dom := fun d => 0 < d.1
  alt := powCrFn f T0 E256 name
  anyMode := fun m _ d => by
    obtain ⟨x, y⟩ := d
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN ((powCrFn f T0 E256 name).runM m x y) = true ∨ ((Fin64 x ∧ Fin64 y) ∧
      0 < val x ∧ IsRound m (powR (val x) (val y)) ((powCrFn f T0 E256 name).runM m x y))
    rcases cr_of f m x y name with h | ⟨fx, fy, x0, h⟩
    · exact .inl h
    · exact .inr ⟨⟨fx, fy⟩, x0, h⟩
  theorem_ := thm

/-- `mathri_powr_cr` in the directed modes. -/
def powrDir : TryDir := powrDirOf true "mathri_powr_cr_any" "Mathri.Pow.F64.AnyMode.Inst.powrDir"

/-! ## `pown` -/

def pownFix0 : Fn2ND := pownFixFn true T0 E256 "mathri_pown_any"
def pownCr0 : Fn2ND := pownCrFn true T0 E256 "mathri_pown_cr_any"

/-- `pownFix0`, and `x^0 = 1`. -/
def pownFix : Fn2ND := onN 0#64 xPos oneE pownFix0

/-- A rounded program, and `x^0 = 1`, `x^1 = x`, which are exact. -/
def pownCrOf (g : Fn2ND) : Fn2ND := onN 1#64 xPos (v# 2) (onN 0#64 xPos oneE g)

def pownCr : Fn2ND := pownCrOf pownCr0

private theorem pown_fix_of (f : Bool) (name : String) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} {n : BitVec 64}
    (h : ExecFloat.Binary.isNaN ((pownFixFn f T0 E256 name).runM m x n) = false) :
    pownDom x n = true ∧ Fin64 ((pownFixFn f T0 E256 name).runM m x n) ∧
      |val ((pownFixFn f T0 E256 name).runM m x n) - val x ^ n.toInt| ≤ ulp (val x ^ n.toInt) := by
  rw [pownFixFn_runM] at h ⊢
  by_cases hd : pownDom x n = true
  swap
  · rw [ite_eq_right hd, nan_isNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hd] at h ⊢
  unfold kRun at h ⊢
  by_cases hr : kRange (kTh m (cvt64M m n) (rM m f T0 x) (s0M m T0 x))
    (kTl m f (cvt64M m n) (rM m f T0 x) (s0M m T0 x) (llM T0 x))
  swap
  · rw [ite_eq_right hr, nan_isNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hr]
  exact ⟨hd, pownFix_near f hm hd hr⟩

/-- **What `mathri_pown_pN` keeps** when it tries `x^0 = 1`, else the faithful program, outside
round-to-nearest. -/
theorem pown_try_spec (f : Bool) (name : String) (c : CertifiedPown) (hp : 0 ≤ c.p) (m : Mode)
    (hm : m.InC) :
    PownSpec64F (fun x n => Kind.runTry .f64n c.fn (onN 0#64 xPos oneE (pownFixFn f T0 E256 name)) m (x, n))
      c.fn.fails c.p := by
  set prog := pownFixFn f T0 E256 name with hprog
  have cases0 : ∀ x n, Kind.runTry .f64n c.fn prog m (x, n) = c.fn.run x n ∨
      (pownDom x n = true ∧ Fin64 (Kind.runTry .f64n c.fn prog m (x, n)) ∧
        |val (Kind.runTry .f64n c.fn prog m (x, n)) - val x ^ n.toInt| ≤
          ulp (val x ^ n.toInt)) := by
    intro x n
    unfold Kind.runTry
    split_ifs with h
    · right
      have hm' : m = .down ∨ m = .up ∨ m = .towardZero := by
        rcases hm with h0 | h0
        · exact absurd h0 h.1
        · exact h0
      exact pown_fix_of f name hm' h.2
    · exact .inl rfl
  have cases : ∀ x n, Kind.runTry .f64n c.fn (onN 0#64 xPos oneE prog) m (x, n) = c.fn.run x n ∨
      (pownDom x n = true ∧ Fin64 (Kind.runTry .f64n c.fn (onN 0#64 xPos oneE prog) m (x, n)) ∧
        |val (Kind.runTry .f64n c.fn (onN 0#64 xPos oneE prog) m (x, n)) - val x ^ n.toInt| ≤
          ulp (val x ^ n.toInt)) := by
    intro x n
    have hs := onN_try (k := 0#64) (g := xPos) (e := oneE) (f := prog) (m := m) (x := x) (n := n)
      (c := c.fn) fun h r _ => by rw [h]; exact (c.sound.2.1 x).symm
    rcases hs with h | h
    · exact .inl h
    · rw [h]; exact cases0 x n
  refine ⟨fun x n fx x0 _ => ?_, ?_, fun x n _ => c.noFail x n⟩
  · beta_reduce
    rcases cases x n with e | ⟨-, f, e⟩
    · rw [e]; exact c.sound.1 x n fx x0
    · exact close_of_ulp hp f e
  · exact Mathri.Pow.F64.Fs.pownEnds_patch c.sound.2 fun x n => (cases x n).imp_right fun h => h.1

theorem pown_fix_spec (c : CertifiedPown) (hp : 0 ≤ c.p) (m : Mode) (hm : m.InC) :
    PownSpec64F (fun x n => Kind.runTry .f64n c.fn pownFix m (x, n)) c.fn.fails c.p :=
  pown_try_spec true _ c hp m hm

/-- What the rounded program returns: NaN, or `x^n` rounded in the mode. -/
private theorem pown_cr0_of (f : Bool) (name : String) (m : Mode) (x : Binary64) (n : BitVec 64) :
    ExecFloat.Binary.isNaN ((pownCrFn f T0 E256 name).runM m x n) = true ∨ (Fin64 x ∧
      val x ≠ 0 ∧ IsRound m (val x ^ n.toInt) ((pownCrFn f T0 E256 name).runM m x n)) := by
  rw [pownCrFn_runM]
  by_cases hd : pownDom x n = true
  swap
  · rw [ite_eq_right hd]; exact .inl nan_isNaN
  rw [ite_eq_left hd]
  unfold kRun
  by_cases hr : kRange (kTh m (cvt64M m n) (rM m f T0 x) (s0M m T0 x))
    (kTl m f (cvt64M m n) (rM m f T0 x) (s0M m T0 x) (llM T0 x))
  swap
  · rw [ite_eq_right hr]; exact .inl nan_isNaN
  rw [ite_eq_left hr]
  obtain ⟨fx, x0, -⟩ := Mathri.Pow.F64.Fs.pownG'_dom (x := x) (n := n) hd
  rcases pownCr_near f m hd hr with e | e
  · left; rw [e]; exact nan_isNaN'
  · exact .inr ⟨fx, x0.ne', e⟩

/-- `_cr` of `pown` in the directed modes. -/
def pownDirOf (f : Bool) (name thm : String) : TryDir where
  k := .f64n
  func := "pown"
  F := .mk fun d => d.1 ^ d.2
  dom := fun d => d.1 ≠ 0
  alt := pownCrOf (pownCrFn f T0 E256 name)
  anyMode := fun m _ d => by
    obtain ⟨x, n⟩ := d
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN ((pownCrOf (pownCrFn f T0 E256 name)).runM m x n) = true ∨ (Fin64 x ∧
      val x ≠ 0 ∧ IsRound m (val x ^ n.toInt) ((pownCrOf (pownCrFn f T0 E256 name)).runM m x n))
    refine onN_dir (P := fun r => Fin64 x ∧ val x ≠ 0 ∧ IsRound m (val x ^ n.toInt) r)
      (onN_dir (P := fun r => Fin64 x ∧ val x ≠ 0 ∧ IsRound m (val x ^ n.toInt) r)
        (pown_cr0_of f name m x n) fun h r g => ?_) fun h r g => ?_
    · obtain ⟨fx, x0⟩ := xPos_spec g
      refine ⟨fx, x0.ne', ?_⟩
      rw [h, show (0#64).toInt = 0 from rfl, zpow_zero]
      exact isRound_one m
    · obtain ⟨fx, x0⟩ := xPos_spec g
      refine ⟨fx, x0.ne', ?_⟩
      rw [h, show (1#64).toInt = 1 from rfl, zpow_one]
      exact isRound_self m fx x0.ne'
  theorem_ := thm

/-- `mathri_pown_cr` in the directed modes. -/
def pownDir : TryDir := pownDirOf true "mathri_pown_cr_any" "Mathri.Pow.F64.AnyMode.Inst.pownDir"

/-! ## The `_pN` -/

/-- `c` after `powrFix` outside round-to-nearest. -/
def tryPowr (c : CertifiedPowr) (hp : 0 ≤ c.p) (thm : String) : TryMode where
  F := powr
  onRun f g a := match a with
    | .cr => PowrSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => PowrSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPowr c
  alt := powrFix
  anyMode m hm := powr_fix_spec c hp m hm
  theorem_ := thm

def powr_p0 : TryMode := tryPowr Mathri.Pow.F64.SelP0Inst.powr_p0 (by decide)
  "Mathri.Pow.F64.AnyMode.Inst.powr_p0"

/-- `c` after `pownFix` outside round-to-nearest. -/
def tryPown (c : CertifiedPown) (hp : 0 ≤ c.p) (thm : String) : TryMode where
  F := pown
  onRun f g a := match a with
    | .cr => PownSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => PownSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPown c
  alt := pownFix
  anyMode m hm := pown_fix_spec c hp m hm
  theorem_ := thm

def pown_p0 : TryMode := tryPown Mathri.Pow.F64.SelP0Inst.pown_p0 (by decide)
  "Mathri.Pow.F64.AnyMode.Inst.pown_p0"

end Mathri.Pow.F64.AnyMode.Inst
