/-
The binary32 `atanpif_in`, `asinpif_in` and `acospif_in` with a fast path: a binary64 kernel `y`
(for `asinpi` and `acospi` that of the function's `cr` in round-to-nearest, `Mathri.Atan.ArcRow.ker` on the
table over `π`; for `atanpi` `Mathri.Atanpi.coreK`), and the neighbour test (`Mathri.F32.Nbr`):

    if the rounding mode is not to nearest: slow(x)
    if lo ≤ word(|x|) < lo + len
      y = the kernel                             within 2^-48·|f(x)| of f(x)
      w = a little less than half a binary32 unit of y
      [(float)(y - w), (float)(y + w)] if they are adjacent in one binade, else slow(x)
    else slow(x)

`slow` is the whole program before, which holds in every mode, called cold. The fast path rejects
about one input in `2^21` and needs no axiom.
-/
module

public import Mathri.Atan.F32.CR.Row.Spec
public import Mathri.Atan.F32.CR.ArcRow.Spec
public import Mathri.Atanpi.Spec
public import Mathri.F32.NbrIR
public import Mathri.F32.DualIn
public import Mathri.IR.Cold
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf nbrF32 nbrSel32 nbrF32IR nbrF32IR_eval nbrSel32_enclX nbr_enclX32)
open Mathri.Atan.Row (abs32 mag64)

/-! ## The shell -/

/-- `24·2^52 + δ·2^53` for `δ = 3·2^-23`. -/
def wNbrRow : BitVec 64 := 0x01800000c0000000#64

/-- The model in round-to-nearest, around a kernel on the word of `|x|` and that of the binary64 of `x`. -/
def rowInF32 (lo len : BitVec 32) (K : BitVec 32 → BitVec 64 → Binary64)
    (slow : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if ((wordOf x &&& 0x7fffffff#32) - lo).toNat < len.toNat then
    nbrSel32 (nbrF32 wNbrRow (K (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x)))) (slow x)
  else slow x

/-- The program in round-to-nearest; `P` is the kernel on `[w, aw, x]`. -/
def rowIn32RN (lo len : BitVec 32) (P : Exp [.u64, .u32, .f32] .f64) (slow : Fn1I) (cold : String) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ (.and (.bits (v# 0)) (.word 0x7fffffff#32))
    (.ite (.expect (.ult (.isub (v# 0) (.word lo)) (.word len)) true)
      (.let_ (.bits64 (.ext (v# 1))) (.let_ P (nbrF32IR wNbrRow .zero (slow.cold cold (v# 6)))))
      (slow.cold cold (v# 1)))

/-- The program for every mode. -/
def rowIn32 (lo len : BitVec 32) (P : Exp [.u64, .u32, .f32] .f64) (slow : Fn1I) (cold name : String) :
    Fn1I :=
  F32.dualInFn name ⟨name, rowIn32RN lo len P slow cold⟩ ⟨name, slow.cold cold (v# 0)⟩

/-- The program for every mode keeps a promise that the one in round-to-nearest and `slow` keep. -/
theorem rowIn32_spec (Q : (Binary32 → Binary32 × Binary32) → Prop) {lo len : BitVec 32}
    {P : Exp [.u64, .u32, .f32] .f64} {slow : Fn1I} (cold name : String)
    (h : Q (⟨name, rowIn32RN lo len P slow cold⟩ : Fn1I).run) (hS : ∀ m, Q (slow.runM m)) (m : Mode) :
    Q ((rowIn32 lo len P slow cold name).runM m) :=
  F32.dualInFn_spec Q name (g := ⟨name, slow.cold cold (v# 0)⟩) h (fun m _ => hS m) m

theorem rowIn32RN_run {lo len : BitVec 32} {P : Exp [.u64, .u32, .f32] .f64}
    {K : BitVec 32 → BitVec 64 → Binary64} (slow : Fn1I) (cold name : String)
    (hP : ∀ (aw : BitVec 32) (w : BitVec 64) (x : Binary32), (aw - lo).toNat < len.toNat →
      P.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw (.cons x .nil))) = K aw w)
    (x : Binary32) :
    (⟨name, rowIn32RN lo len P slow cold⟩ : Fn1I).run x = rowInF32 lo len K slow.run x := by
  unfold rowIn32RN Fn1I.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  unfold rowInF32
  split_ifs with h
  · rw [nbrF32IR_eval (z := slow.run x) wNbrRow _ _ (fun a b c => rfl)]
    dsimp only [Env.get]
    rw [hP _ _ _ h]
    rfl
  · rfl

/-- The word of `|x|` in the range. -/
theorem row32_range (x : Binary32) {lo len : BitVec 32} (h : lo.toNat + len.toNat ≤ 2 ^ 31) :
    ((wordOf x &&& 0x7fffffff#32) - lo).toNat < len.toNat ↔
      lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < lo.toNat + len.toNat := by
  have h' := F32.ax_toNat x
  have hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  rw [BitVec.toNat_sub, h']
  omega

/-- The ends of a kernel within `2^-48` of a value of an ordinary size. -/
private theorem ends_encl {y : Binary64} {F : ℝ} (fy : Fin64 y) (h1 : 1 / 2 ^ 30 ≤ |F|) (h2 : |F| ≤ 4)
    (hy : |val y - F| ≤ 1 / 2 ^ 48 * |F|) (hn : F32.nbrOK32 (nbrF32 wNbrRow y).1 (nbrF32 wNbrRow y).2) :
    F32.EnclX (nbrF32 wNbrRow y).1 (nbrF32 wNbrRow y).2 F := by
  have t1 := abs_sub_abs_le_abs_sub (val y) F
  have t2 := abs_sub_abs_le_abs_sub F (val y)
  rw [abs_sub_comm F] at t2
  refine nbr_enclX32 (D := 3 * 2 ^ 30) (ε := 1 / 2 ^ 48 * (1 + 1 / 2 ^ 20)) (by decide) (by norm_num)
    (by norm_num) fy ?_ ?_ ?_ (by norm_num) hn
  · have : (2 : ℝ) ^ (-125 : ℤ) ≤ 1 / 2 ^ 31 := by
      rw [show (1 : ℝ) / 2 ^ 31 = 2 ^ (-31 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine this.trans ?_
    linarith only [t2, hy, h1]
  · have : (5 : ℝ) ≤ 3 * 2 ^ (126 : ℤ) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 126)
      linarith only [this]
    linarith only [this, t1, hy, h2]
  · linarith only [hy, t2, h1]

/-- **An input**: the kernel near `f` on the range, a slow path that encloses `f`. -/
theorem rowInF32_encl {lo len : BitVec 32} (hl : lo.toNat + len.toNat ≤ 2 ^ 31)
    {K : BitVec 32 → BitVec 64 → Binary64} {slow : Binary32 → Binary32 × Binary32} {x : Binary32} {f : ℝ}
    (hK : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < lo.toNat + len.toNat → ∃ y,
        K (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x)) = y ∧ Fin64 y ∧ 1 / 2 ^ 30 ≤ |f| ∧
          |f| ≤ 4 ∧ |val y - f| ≤ 1 / 2 ^ 48 * |f|)
    (hs : F32.EnclX (slow x).1 (slow x).2 f) :
    F32.EnclX (rowInF32 lo len K slow x).1 (rowInF32 lo len K slow x).2 f := by
  unfold rowInF32
  split_ifs with h
  · rw [row32_range x hl] at h
    obtain ⟨y, e, fy, h1, h2, hy⟩ := hK h.1 h.2
    rw [e]
    exact nbrSel32_enclX (ends_encl fy h1 h2 hy) hs
  · exact hs

/-- Off the range the result is the slow path's. -/
theorem rowInF32_slow {lo len : BitVec 32} (hl : lo.toNat + len.toNat ≤ 2 ^ 31)
    (K : BitVec 32 → BitVec 64 → Binary64) (slow : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < lo.toNat + len.toNat)) : rowInF32 lo len K slow x = slow x := by
  unfold rowInF32
  rw [ite_eq_right fun hc => h ((row32_range x hl).1 hc)]

/-! ## The sign of an odd function -/

/-- The sign: a value near `g |x|`, `g` odd, with the sign of `x`, is as near `g x`. -/
theorem withSign_near {g : ℝ → ℝ} (hg : ∀ t, g (-t) = -g t) {ε : ℝ} (hε : ε ≤ 1 / 2) {x : Binary32}
    (hx : F32.Fin32 x) (hw : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) (h0 : 1 / 2 ^ 30 ≤ g |F32.val x|)
    {y : Binary64} (fy : Fin64 y) (hy : |val y - g (|F32.val x|)| ≤ ε * g |F32.val x|) :
    Fin64 (Atan.Row.withSign (Atan.Row.word64 (extF x)) y) ∧ |g (F32.val x)| = g |F32.val x| ∧
      |val (Atan.Row.withSign (Atan.Row.word64 (extF x)) y) - g (F32.val x)| ≤ ε * |g (F32.val x)| := by
  obtain ⟨-, -, hs⟩ := Atan.Row.word_ext hx rfl (by omega)
  have hW : (Atan.Row.word64 (extF x)).toNat = ExecFloat.Binary.toNatBits (extF x) := by
    rw [Atan.Row.word64, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 _)
  have hsx := F32.val_word_sign x hx
  have hvA : g (F32.val x) = if ExecFloat.Binary.toNatBits (extF x) < 2 ^ 63 then
      g |F32.val x| else -(g |F32.val x|) := by
    split_ifs with h
    · rw [abs_of_nonneg (hsx.1 (hs.1 h))]
    · rw [abs_of_nonpos (hsx.2.1 (by have := mt hs.2 h; omega)), hg, neg_neg]
  clear hsx hs
  generalize g |F32.val x| = A at *
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) h0
  have hy' := mul_le_mul_of_nonneg_right hε hA.le
  have hy0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y := by
    refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -31)) ?_
    have := (abs_le.1 hy).1
    norm_num at this h0 ⊢
    linarith only [this, h0, hy']
  obtain ⟨fz, vz⟩ := Atan.Row.withSign_val fy hy0 (Atan.Row.word64 (extF x))
  rw [hW] at vz
  have eA : |g (F32.val x)| = A := by
    rw [hvA]; split_ifs <;> simp only [abs_neg, abs_of_pos hA]
  refine ⟨fz, eA, ?_⟩
  rw [eA, vz, hvA]
  split_ifs
  · exact hy
  · rw [show -val y - -A = -(val y - A) by ring, abs_neg]; exact hy

/-- `κ·arctan|x|` on the range of the rows. -/
theorem atanRow_size {κ : ℝ} (h0 : 1 / 4 ≤ κ) (h1 : κ ≤ 1) {x : Binary32}
    (hw0 : 0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000) :
    F32.Fin32 x ∧ |F32.val x| = abs32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) ∧
      1 / 2 ^ 8 ≤ κ * arctan |F32.val x| ∧ κ * arctan |F32.val x| ≤ 2 := by
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  obtain ⟨hv, -, -⟩ := Atan.Row.word_ext hx rfl (by omega)
  have ha := Atan.Row.abs32_ge hw0
  rw [← hv] at ha
  refine ⟨hx, hv, ?_⟩
  generalize |F32.val x| = a at ha
  have g1 := (Mathri.Real.div_one_add_sq_le_arctan (x := 1 / 2 ^ 5) (by norm_num)).trans
    (arctan_mono ha)
  have g2 : (1 / 64 : ℝ) ≤ arctan a := le_trans (by norm_num) g1
  have g3 : arctan a ≤ 2 := by
    have a := arctan_lt_pi_div_two a
    have b := Real.pi_le_four
    linarith only [a, b]
  have g4 := mul_le_mul h0 g2 (by norm_num) (by linarith only [h0])
  have g5 := mul_le_mul h1 g3 (by linarith only [g2]) (by norm_num)
  exact ⟨by linarith only [g4], by linarith only [g5]⟩

/-! ## The arcsine and the arccosine -/

/-- The kernel of the arcsine (`none`) and the arccosine. -/
def arcRowKIR (T : List (BitVec 64)) (H : Option Nat) : Exp [.u64, .u32, .f32] .f64 :=
  Atan.ArcRow.kerIR T H

theorem arcRowKIR_eval {T : List (BitVec 64)} (hT : T.length = 1024) (H : Option Nat) (aw : BitVec 32)
    (w : BitVec 64) (x : Binary32) (h : (aw - 0x3c800000#32).toNat < (0x03000000#32).toNat) :
    (arcRowKIR T H).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw (.cons x .nil))) =
      Atan.ArcRow.ker T H aw w :=
  Atan.ArcRow.kerIR_eval hT H w aw _ (by bv_omega)

section

variable {φ : Atan.ArcRow.Fam} {κ : ℝ} (hφ : φ.OK κ) (hM : φ.M = 48) (h0 : 1 / 4 ≤ κ)
  {T : List (BitVec 64)} {Xs : List Atan.ArcRow.Cert}
  (h : ∀ i < 96, Atan.ArcRow.rowOK φ T Xs i = true) {x : Binary32}
  (hw0 : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
  (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000)
include hφ hM h0 h hw0 hw1

omit h0 in
private theorem arcRowK_acc :
    (Fin64 (Atan.ArcRow.ker T none (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x))) ∧
      |val (Atan.ArcRow.ker T none (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x))) -
        κ * arcsin (F32.val x)| ≤ 1 / 2 ^ 48 * |κ * arcsin (F32.val x)|) ∧
    (Fin64 (Atan.ArcRow.ker T (some φ.H) (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x))) ∧
      |val (Atan.ArcRow.ker T (some φ.H) (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x))) -
        κ * arccos (F32.val x)| ≤ 1 / 2 ^ 48 * |κ * arccos (F32.val x)|) := by
  have hx := (Atan.ArcRow.fast_range ⟨hw0, hw1⟩).1
  obtain ⟨-, hm, -⟩ := Atan.Row.word_ext hx rfl (by omega)
  have hs := Atan.ArcRow.fast_spec hx hw0 hw1 T none fun x => x
  have ew : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat x
  have hW : (Atan.ArcRow.word64 (extF x)).toNat = ExecFloat.Binary.toNatBits (extF x) := by
    rw [Atan.ArcRow.word64, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 _)
  have k := Atan.ArcRow.ker_acc hφ h (aw := wordOf x &&& 0x7fffffff#32) (by rw [ew]; exact hw0)
    (by rw [ew]; exact hw1) (W := Atan.ArcRow.word64 (extF x)) (by rw [ew, hW]; exact hm) (X := F32.val x)
    (by rw [ew, Atan.ArcRow.fast_word hx hw0 hw1]; exact hs.2.2)
  rw [hM] at k
  exact k

/-- The kernel near `κ·arcsin x`. -/
theorem asinRowK_near : ∃ y,
    Atan.ArcRow.ker T none (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x)) = y ∧ Fin64 y ∧
      1 / 2 ^ 30 ≤ |κ * arcsin (F32.val x)| ∧ |κ * arcsin (F32.val x)| ≤ 4 ∧
        |val y - κ * arcsin (F32.val x)| ≤ 1 / 2 ^ 48 * |κ * arcsin (F32.val x)| := by
  obtain ⟨⟨fy, hy⟩, -⟩ := arcRowK_acc hφ hM h hw0 hw1
  obtain ⟨-, -, x1, x2⟩ := Atan.ArcRow.fast_range ⟨hw0, hw1⟩
  refine ⟨_, rfl, fy, ?_, ?_, hy⟩
  · rw [abs_mul, abs_of_nonneg hφ.nonneg, Atan.abs_arcsin]
    have a := Real.sin_le (Real.arcsin_nonneg.2 (abs_nonneg (F32.val x)))
    rw [Real.sin_arcsin (by linarith only [x1]) x2.le] at a
    exact le_trans (by norm_num) (mul_le_mul h0 (x1.trans a) (by norm_num) hφ.nonneg)
  · have h1 := Real.arcsin_le_pi_div_two (F32.val x)
    have h2 := Real.neg_pi_div_two_le_arcsin (F32.val x)
    have a : |arcsin (F32.val x)| ≤ 2 :=
      abs_le.2 ⟨by linarith only [h2, Real.pi_le_four], by linarith only [h1, Real.pi_le_four]⟩
    rw [abs_mul, abs_of_nonneg hφ.nonneg]
    exact (mul_le_mul hφ.le_one a (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- The kernel near `κ·arccos x`. -/
theorem acosRowK_near : ∃ y,
    Atan.ArcRow.ker T (some φ.H) (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x)) = y ∧ Fin64 y ∧
      1 / 2 ^ 30 ≤ |κ * arccos (F32.val x)| ∧ |κ * arccos (F32.val x)| ≤ 4 ∧
        |val y - κ * arccos (F32.val x)| ≤ 1 / 2 ^ 48 * |κ * arccos (F32.val x)| := by
  obtain ⟨-, fy, hy⟩ := arcRowK_acc hφ hM h hw0 hw1
  obtain ⟨hx, -, x1, x2⟩ := Atan.ArcRow.fast_range ⟨hw0, hw1⟩
  obtain ⟨hv, -, -⟩ := Atan.Row.word_ext hx rfl (by omega)
  obtain ⟨-, -, -, -, -, -, hu⟩ := Atan.ArcRow.arg_spec hw0 hw1
  rw [← hv] at hu
  have hc := Real.arccos_nonneg (F32.val x)
  refine ⟨_, rfl, fy, ?_, ?_, hy⟩
  · rw [abs_of_nonneg (mul_nonneg hφ.nonneg hc)]
    have c := Real.one_sub_sq_div_two_le_cos (x := arccos (F32.val x))
    rw [Real.cos_arccos (by linarith only [(abs_lt.1 x2).1]) (abs_lt.1 x2).2.le] at c
    have c2 : 1 / 2 ^ 12 ≤ arccos (F32.val x) := by
      refine le_of_sq_le_sq ?_ hc
      have := le_abs_self (F32.val x)
      norm_num at hu ⊢
      linarith only [c, hu, this]
    exact le_trans (by norm_num) (mul_le_mul h0 c2 (by norm_num) hφ.nonneg)
  · rw [abs_of_nonneg (mul_nonneg hφ.nonneg hc)]
    exact (mul_le_mul hφ.le_one ((Real.arccos_le_pi _).trans Real.pi_le_four) hc (by norm_num)).trans
      (by norm_num)

end

/-! ## The promises -/

/-- **`asinpif_in` with the fast path**. -/
theorem asinRowIn_spec {φ : Atan.ArcRow.Fam} (hφ : φ.OK (1 / π)) (hM : φ.M = 48)
    {T : List (BitVec 64)} {Xs : List Atan.ArcRow.Cert}
    (h : ∀ i < 96, Atan.ArcRow.rowOK φ T Xs i = true) (hT : T.length = 1024) {slow : Fn1I}
    (hS : ∀ m, AsinpiSpec32In (slow.runM m)) (cold name : String) (m : Mode) : AsinpiSpec32In
      ((rowIn32 0x3c800000#32 0x03000000#32 (arcRowKIR T none) slow cold name).runM m) := by
  refine rowIn32_spec _ cold name ?_ hS m
  obtain ⟨s1, s2, s3⟩ := slow.runM_nearest ▸ hS .nearest
  rw [show (⟨name, rowIn32RN 0x3c800000#32 0x03000000#32 (arcRowKIR T none) slow cold⟩ : Fn1I).run = _ from
    funext (rowIn32RN_run slow cold name (arcRowKIR_eval hT none))]
  have out : ∀ {x : Binary32}, ¬ (0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) →
      rowInF32 0x3c800000#32 0x03000000#32 (Atan.ArcRow.ker T none) slow.run x = slow.run x :=
    fun h => rowInF32_slow (by decide) _ _ h
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · refine rowInF32_encl (by decide) (fun w0 w1 => ?_) (s1 x hx h1)
    have k := asinRowK_near hφ hM (one_div_le_one_div_of_le Real.pi_pos Real.pi_le_four) h w0 w1
    rwa [one_div_mul_eq_div] at k
  · rw [out fun hr => hx (by
      obtain ⟨a, -, -, b⟩ := Atan.ArcRow.fast_range hr; exact ⟨a, b.le⟩)]
    exact s2 x hx
  · rw [out fun hr => (Atan.ArcRow.fast_range hr).2.1 h0]; exact s3 x hx h0

/-- **`acospif_in` with the fast path**. -/
theorem acosRowIn_spec {φ : Atan.ArcRow.Fam} (hφ : φ.OK (1 / π)) (hM : φ.M = 48)
    {T : List (BitVec 64)} {Xs : List Atan.ArcRow.Cert}
    (h : ∀ i < 96, Atan.ArcRow.rowOK φ T Xs i = true) (hT : T.length = 1024) {slow : Fn1I}
    (hS : ∀ m, AcospiSpec32In (slow.runM m)) (cold name : String) (m : Mode) : AcospiSpec32In
      ((rowIn32 0x3c800000#32 0x03000000#32 (arcRowKIR T (some φ.H)) slow cold name).runM m) := by
  refine rowIn32_spec _ cold name ?_ hS m
  obtain ⟨s1, s2⟩ := slow.runM_nearest ▸ hS .nearest
  rw [show (⟨name, rowIn32RN 0x3c800000#32 0x03000000#32 (arcRowKIR T (some φ.H)) slow cold⟩ : Fn1I).run
    = _ from funext (rowIn32RN_run slow cold name (arcRowKIR_eval hT (some φ.H)))]
  have out : ∀ {x : Binary32}, ¬ (0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) →
      rowInF32 0x3c800000#32 0x03000000#32 (Atan.ArcRow.ker T (some φ.H)) slow.run x = slow.run x :=
    fun h => rowInF32_slow (by decide) _ _ h
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_⟩
  · refine rowInF32_encl (by decide) (fun w0 w1 => ?_) (s1 x hx h1)
    have k := acosRowK_near hφ hM (one_div_le_one_div_of_le Real.pi_pos Real.pi_le_four) h w0 w1
    rwa [one_div_mul_eq_div] at k
  · rw [out fun hr => hx (by
      obtain ⟨a, -, -, b⟩ := Atan.ArcRow.fast_range hr; exact ⟨a, b.le⟩)]
    exact s2 x hx

end Mathri.Atanpi
