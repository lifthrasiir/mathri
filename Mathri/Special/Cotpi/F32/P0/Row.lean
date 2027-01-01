/-
`mathri_cotpif_p0` with FMA: `cotpif` within an ulp in every rounding mode, with no axiom, on the rows of
`mathri_tanpif_p0` (`Mathri.Pi.F32.AnyRow.Fn`), as `cot(πx) = -tan(π(x + 1/2))`:

    2^-24 <= |x| < 2^15:  x = K/128 + r, exactly;  minus the quotient of two linear forms from row K + 64 mod 128
    |x| < 2^-24:          (1/π)/x
    0, |x| >= 2^24:       (1/π)/±0, the infinity with the sign of x

In round-to-nearest the sum `x + C` finds `K` and the conversion rounds; in the other modes the reduction rounds to
nearest whatever the mode, and the value is rounded to 24 bits before the conversion. `r = 0`, a subnormal `x`,
`2^15 <= |x| < 2^24`, the infinities and NaN go to the program `mathri_cotpif_p0_any`. The SPMD versions run the
program without tables (`Mathri.Special.Cotpi.F32.Fn`) in round-to-nearest (`laneFn`).
-/
module

public import Mathri.Special.Cotpi.F32.Any
public import Mathri.Special.Cotpi.F32.Fn
public import Mathri.Pi.F32.AnyRow.Shell
import Mathri.Pi.F32.AnyRow.P0Spec
import Mathri.Pi.F32.CR.CellPoly.Common
import Mathri.Pi.F32.CR.CellPoly.TanSpec
import Mathri.Pi.F32.Wide
import Mathri.Sin.F32.CR.Faithful
import Mathri.Special.Real.RelErr
import Mathri.F64.ModeDiv
import Mathri.F64.Cvt
import Mathri.F64.Sign
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.Real.PiBounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Cotpi.F32.P0.Row

open Mathri.IR Mathri.Pi Mathri.Pi.AnyRow Mathri.F64 FloatLib.Floats
open Mathri.F32 (near24 near24P)
open Mathri.Special.Cotpi

/-! ## The program -/

/-- The word of `1/π`. -/
def wI : Nat := 0x3fd45f306dc9c883

def cold {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .f32 := Any.anyFn.cold "cotpif_p0_slow" x

/-- The fast path over a reduction; `e`, the value before the conversion from the one computed. -/
def armIR (d : Rd) (e : {Γ : List Ty} → Exp Γ .f64 → Exp Γ .f64) : Exp [.u32, .f32] .f32 :=
  .let_ "kf" d.kf
  (.let_ "rf" d.rf
    (.ite (.expect (.lt (.f32 0) (.abs (v# 0))) true)
      (.let_ "r" (.ext (v# 0))
      (.note (.rem "cot(pi*x) = -tan(pi*(x + 1/2)): 64 rows on.") <|
       .let_ "i" (.and (.iadd d.ix (.word 256#32)) (.word 508#32))
        (.rnd (e (.neg64 k0TIR)))))
      (cold (v# 3))))

def e24 {Γ : List Ty} (q : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "Rounded to 24 bits to nearest on its word: the conversion is then exact.") <|
    .prim near24P (.tcons q .tnil)

def outIR : Exp [.u32, .f32] .f32 :=
  .ite (.expect (.ult (v# 0) (.word 0x7f800000#32)) true)
    (.ite (.expect (.ult (.isub (v# 0) (.word 0x47000000#32)) (.word (0x4b800000#32 - 0x47000000#32))) false)
      (cold (v# 1))
      (.ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7fffff#32)) false)
        (cold (v# 1))
        (.note (.rem "A tiny x: 1/(pi*x). 0, and |x| >= 2^24, an even integer: infinity with the sign of x, from") <|
         .note (.rem "the zero with that sign.") <|
         .let_ "zero" (.ofBits (.and (.bits (v# 1)) (.word 0x80000000#32)))
         (.let_ "z" (.ite (.ult (.isub (v# 1) (.word 1#32)) (.word (0x33800000#32 - 1#32))) (v# 2) (v# 0))
          (.rnd (.prim near24P (.tcons (.div64 (.f64 wI) (.ext (v# 0))) .tnil)))))))
    (cold (v# 1))

/-- The program over a fast path. -/
def wholeIR (arm : Exp [.u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ "ax" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x33800000#32)) (.word (0x47000000#32 - 0x33800000#32))) true)
    arm outIR)

/-- The test of the mode is the first: on lanes its mask would stay in the way of all that follows. -/
def rowIR : Exp [.f32] .f32 :=
  .ite (.expect .isRn true) (wholeIR (armIR (.rn 0x47c00000 2) (fun q => q))) (wholeIR (armIR (.any 7 2) e24))

def rowFn : Fn1 := ⟨"mathri_cotpif_p0", rowIR⟩

/-- On lanes: the program without tables in round-to-nearest, the rows elsewhere. -/
def laneFn : Fn1 := ⟨"mathri_cotpif_p0", .ite (.expect .isRn true) (cFn true "mathri_cotpif_p0").body (wholeIR (armIR (.any 7 2) e24))⟩

/-! ## The model -/

/-- The value on a reduction. -/
def kerV (d : Rd) (m : Mode) (x : Binary32) : Binary64 :=
  -(k0TM m ((d.i m x + 256#32) &&& 508#32) (extM m (d.r m x)))

def dOf (m : Mode) : Rd := if m = .nearest then .rn 0x47c00000 2 else .any 7 2

/-- The fast path in a mode. -/
def mainF (m : Mode) (x : Binary32) : Binary32 :=
  if m = .nearest then rndM m (kerV (.rn 0x47c00000 2) m x) else rndM m (near24 (kerV (.any 7 2) m x))

/-- The reciprocal. -/
def recF (m : Mode) (z : Binary32) : Binary32 :=
  rndM m (near24 (ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits wI) (extM m z) m))

private theorem armIR_evalM (m : Mode) (d : Rd) (e : {Γ : List Ty} → Exp Γ .f64 → Exp Γ .f64)
    (f : Binary64 → Binary64) (he : ∀ {Γ : List Ty} (q : Exp Γ .f64) (ρ : Env Γ),
      (e q).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        f (q.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)) (x : Binary32) :
    (armIR d e).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (axW x) (.cons x .nil)) =
      if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs (d.r m x) then
        rndM m (f (kerV d m x)) else Any.anyFn.runM m x := by
  unfold armIR cold kerV
  simp only [Exp.evalM, Env.get, Fn1.cold, Env.pushT, he, d.okk, d.okr, d.oki, decide_eq_true_eq, k0TIR_evalM]
  rfl

/-- Every input is one of `anyFn`, on the fast path, tiny, or an even integer. -/
private theorem rowFn_cases (m : Mode) (x : Binary32) :
    rowFn.runM m x = Any.anyFn.runM m x ∨
      (0x33800000 ≤ AnyRow.aw x ∧ AnyRow.aw x < 0x47000000 ∧ RNe (dOf m) m x ∧ rowFn.runM m x = mainF m x) ∨
      (0x800000 ≤ AnyRow.aw x ∧ AnyRow.aw x < 0x33800000 ∧ rowFn.runM m x = recF m x) ∨
      (AnyRow.aw x < 0x7f800000 ∧ (AnyRow.aw x = 0 ∨ 0x4b800000 ≤ AnyRow.aw x) ∧
        rowFn.runM m x = recF m (ExecFloat.Binary.ofNatBits (wordF x &&& 0x80000000#32).toNat)) := by
  have h1 := armIR_evalM m (.rn 0x47c00000 2) (fun q => q) id (fun _ _ => rfl) x
  have h2 := armIR_evalM m (.any 7 2) e24 near24 (fun _ _ => rfl) x
  have hax : (axW x).toNat = AnyRow.aw x := F32.ax_toNat x
  have hw : AnyRow.aw x < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have e : rowFn.runM m x =
      if (axW x - 0x33800000#32).toNat < (0x47000000#32 - 0x33800000#32).toNat then
        if m = .nearest then
          if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs ((Rd.rn 0x47c00000 2).r m x) then
            rndM m (id (kerV (.rn 0x47c00000 2) m x)) else Any.anyFn.runM m x
        else if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs ((Rd.any 7 2).r m x) then
          rndM m (near24 (kerV (.any 7 2) m x)) else Any.anyFn.runM m x
      else if (axW x).toNat < (0x7f800000#32).toNat then
        if (axW x - 0x47000000#32).toNat < (0x4b800000#32 - 0x47000000#32).toNat then Any.anyFn.runM m x
        else if (axW x - 1#32).toNat < (0x7fffff#32).toNat then Any.anyFn.runM m x
        else recF m (if (axW x - 1#32).toNat < (0x33800000#32 - 1#32).toNat then x
          else ExecFloat.Binary.ofNatBits (wordF x &&& 0x80000000#32).toNat)
      else Any.anyFn.runM m x := by
    rw [← h1, ← h2]
    unfold Fn1.runM rowFn rowIR wholeIR outIR cold recF
    by_cases hm : m = .nearest
    · simp only [Exp.evalM, Env.get, Fn1.cold, Env.pushT, decide_eq_true_eq, hm, ite_true]
      rfl
    · simp only [Exp.evalM, Env.get, Fn1.cold, Env.pushT, decide_eq_true_eq, hm, ite_false]
      rfl
  rw [e]
  have sb : ∀ l h : BitVec 32, l.toNat ≤ h.toNat → h.toNat < 2 ^ 31 →
      ((axW x - l).toNat < (h - l).toNat ↔ l.toNat ≤ AnyRow.aw x ∧ AnyRow.aw x < h.toNat) := fun l h a b => by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, hax]; omega
  have n1 := sb 0x33800000#32 0x47000000#32 (by decide) (by decide)
  have n2 := sb 0x47000000#32 0x4b800000#32 (by decide) (by decide)
  have n3 := sb 1#32 0x800000#32 (by decide) (by decide)
  have n4 := sb 1#32 0x33800000#32 (by decide) (by decide)
  rw [show (0x800000#32 - 1#32 : BitVec 32) = 0x7fffff#32 from rfl] at n3
  simp only [n1, n2, n3, n4, hax, show (0x7f800000#32).toNat = 0x7f800000 from rfl,
    show (0x33800000#32).toNat = 0x33800000 from rfl, show (0x47000000#32).toNat = 0x47000000 from rfl,
    show (0x4b800000#32).toNat = 0x4b800000 from rfl, show (0x800000#32).toNat = 0x800000 from rfl,
    show (1#32).toNat = 1 from rfl]
  by_cases c1 : 0x33800000 ≤ AnyRow.aw x ∧ AnyRow.aw x < 0x47000000
  · rw [ite_eq_left c1]
    unfold mainF dOf RNe
    by_cases hm : m = .nearest
    · simp only [hm, ite_true]
      split_ifs with c2
      · exact .inr (.inl ⟨c1.1, c1.2, c2, rfl⟩)
      · exact .inl rfl
    · simp only [hm, ite_false]
      split_ifs with c2
      · exact .inr (.inl ⟨c1.1, c1.2, c2, rfl⟩)
      · exact .inl rfl
  · rw [ite_eq_right c1]
    split_ifs with c3 c4 c5 c6
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (.inr (.inl ⟨by omega, c6.2, rfl⟩))
    · exact .inr (.inr (.inr ⟨c3, by omega, rfl⟩))
    · exact .inl rfl

/-! ## The fast path -/

private theorem dOf_red (m : Mode) : TRed ((dOf m).r m) ((dOf m).i m) := by
  unfold dOf
  split_ifs with h
  · rw [h]; exact rn_tRed
  · exact any_tRed m

private theorem rot_row : ∀ j < 128, (4 * j + (256#32).toNat) % 2 ^ 32 &&& (508#32).toNat = 4 * ((j + 64) % 128) := by
  decide +kernel

private theorem cot_eq (x : ℝ) : cotpiR x = (Real.tan (Real.pi * x))⁻¹ := by
  rw [cotpiR, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]

/-- Off the integers the sine is not below `2^-23`, from `|x| = 2^-24` on. -/
private theorem sin_lower {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 24 ≤ |F32.val x|)
    (hn : ∀ n : ℤ, F32.val x ≠ n) : 1 / 2 ^ 23 ≤ |Real.sin (Real.pi * F32.val x)| := by
  have hpi := Real.pi_pos
  have h := Mathri.Sin.abs_sin_ge_of_dist (x := Real.pi * F32.val x) (δ := Real.pi * (1 / 2 ^ 24))
    (by rw [abs_mul, abs_of_pos hpi]; exact mul_le_mul_of_nonneg_left hlo hpi.le) (by
      intro k hk
      rw [show Real.pi * F32.val x - k * Real.pi = Real.pi * (F32.val x - k) by ring, abs_mul, abs_of_pos hpi]
      refine mul_le_mul_of_nonneg_left ?_ hpi.le
      rcases lt_or_ge |F32.val x| (1 / 2) with h | h
      · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        have := abs_sub_abs_le_abs_sub (k : ℝ) (F32.val x)
        rw [abs_sub_comm] at this
        have e : (1 : ℝ) / 2 ^ 24 ≤ 1 / 2 := by norm_num
        linarith only [this, h, h1, e]
      · obtain ⟨n, hn'⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-1) (by
          rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; exact h)
        have e : F32.val x - k = ((n - k * 2 ^ 24 : ℤ) : ℝ) * (1 / 2 ^ 24) := by
          rw [hn']; push_cast; norm_num; ring
        have hne : (n - k * 2 ^ 24 : ℤ) ≠ 0 := by
          intro h
          rw [h, Int.cast_zero, zero_mul, sub_eq_zero] at e
          exact hn k e
        rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 24)]
        have h1 : (1 : ℝ) ≤ |((n - k * 2 ^ 24 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        exact le_mul_of_one_le_left (by positivity) h1)
  rwa [show 2 / Real.pi * (Real.pi * (1 / 2 ^ 24)) = 1 / 2 ^ 23 by field_simp] at h

/-- The value on the fast path. -/
private theorem ker_spec (m : Mode) {x : Binary32} (h1 : 0x33800000 ≤ AnyRow.aw x) (h2 : AnyRow.aw x < 0x47000000)
    (h3 : RNe (dOf m) m x) :
    F32.Fin32 x ∧ (∀ n : ℤ, 2 * F32.val x ≠ n) ∧ Fin64 (kerV (dOf m) m x) ∧
      1 / 2 ^ 25 ≤ |cotpiR (F32.val x)| ∧ |cotpiR (F32.val x)| ≤ 2 ^ 23 ∧
      |val (kerV (dOf m) m x) - cotpiR (F32.val x)| ≤ 1 / 2 ^ 26 * |cotpiR (F32.val x)| := by
  have hr := dOf_red m
  obtain ⟨hx, hb, j, hi, hj, ef, eb, eT, eS, eC, hmin⟩ := tMain hr (le_trans (by decide) h1) h2 h3
  have h4 : ∀ n : ℤ, 2 * F32.val x ≠ n := fun n h =>
    tRed_ne4 hr hx hb h3 (2 * n) (by push_cast; linarith only [h])
  refine ⟨hx, h4, ?_⟩
  have hlo : 1 / 2 ^ 24 ≤ |F32.val x| := by
    have := pc_ge_word hx (by norm_num) h1
    norm_num [F32.wordAbs32] at this ⊢; exact this
  have hsl := sin_lower hx hlo fun n h => h4 (2 * n) (by push_cast; rw [h])
  obtain ⟨-, w2, w3⟩ := wide_bounds (F32.onGrid_val hx)
  have hc0 := w2 fun n h => h4 (2 * n + 1) (by rw [h]; push_cast; ring)
  obtain ⟨hT0, hT1⟩ := w3 h4
  have hTp : 0 < |Real.tan (Real.pi * F32.val x)| := lt_of_lt_of_le (by norm_num) hT0
  have hsp : 0 < |Real.sin (Real.pi * F32.val x)| := lt_of_lt_of_le (by norm_num) hsl
  have hv0 : 1 / 2 ^ 25 ≤ |cotpiR (F32.val x)| := by
    rw [cot_eq, abs_inv, ← one_div]; exact one_div_le_one_div_of_le hTp hT1
  have hv1 : |cotpiR (F32.val x)| ≤ 2 ^ 23 := by
    rw [cotpiR, Real.cot_eq_cos_div_sin, abs_div, div_le_iff₀ hsp]
    have := mul_le_mul_of_nonneg_left hsl (by positivity : (0 : ℝ) ≤ 2 ^ 23)
    have e : (2 : ℝ) ^ 23 * (1 / 2 ^ 23) = 1 := by norm_num
    linarith only [this, e, Real.abs_cos_le_one (Real.pi * F32.val x)]
  set r := val (extM m ((dOf m).r m x))
  have hi' : (((dOf m).i m x + 256#32) &&& 508#32).toNat = 4 * ((j + 64) % 128) := by
    rw [BitVec.toNat_and, BitVec.toNat_add, hi]; exact rot_row j hj
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (((j + 64) % 128 : ℕ) : ℤ) = j + 64 - 128 * t := ⟨(j + 64) / 128, by omega⟩
  have hjr : (((j + 64) % 128 : ℕ) : ℝ) = j + 64 - 128 * t := by
    rw [← Int.cast_natCast, ht]; push_cast; ring
  have eA : Real.pi * (((j + 64) % 128 : ℕ) / 128 + r) = Real.pi * (j / 128 + r) + Real.pi / 2 - t * Real.pi := by
    rw [hjr]; ring
  have es : |Real.sin (Real.pi * (((j + 64) % 128 : ℕ) / 128 + r))| = |Real.cos (Real.pi * F32.val x)| := by
    rw [eA, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      Real.sin_add_pi_div_two, eC]
  have ec : |Real.cos (Real.pi * (((j + 64) % 128 : ℕ) / 128 + r))| = |Real.sin (Real.pi * F32.val x)| := by
    rw [eA, Real.cos_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      Real.cos_add_pi_div_two, abs_neg, eS]
  have et : -cotpiR (F32.val x) = Real.tan (Real.pi * (((j + 64) % 128 : ℕ) / 128 + r)) := by
    rw [cot_eq, ← eT, eA, Real.tan_sub_int_mul_pi, Real.tan_eq_sin_div_cos (_ + Real.pi / 2),
      Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.tan_eq_sin_div_cos, inv_div, div_neg]
  obtain ⟨fy, he⟩ := k0TM_acc m hi' (Nat.mod_lt _ (by norm_num)) ef eb rfl et (by rw [es]; exact hc0)
    (by rw [ec]; exact le_trans (by norm_num) hmin) (by rw [abs_neg]; exact hv1.trans (by norm_num))
    (by rw [abs_neg]; exact le_trans (by norm_num) hv0)
  refine ⟨neg_fin fy, hv0, hv1, ?_⟩
  unfold kerV
  rw [val_neg fy]
  rw [abs_neg] at he
  refine le_of_eq_of_le ?_ he
  rw [← abs_neg]; congr 1; ring

/-- **The fast path is faithful.** -/
private theorem main_spec (m : Mode) {x : Binary32} (h1 : 0x33800000 ≤ AnyRow.aw x) (h2 : AnyRow.aw x < 0x47000000)
    (h3 : RNe (dOf m) m x) :
    F32.Fin32 x ∧ (∀ n : ℤ, 2 * F32.val x ≠ n) ∧ Q0 (mainF m x) (cotpiR (F32.val x)) := by
  obtain ⟨hx, h4, fy, v0, v1, he⟩ := ker_spec m h1 h2 h3
  refine ⟨hx, h4, ?_⟩
  have hh := half_ulp (v := cotpiR (F32.val x))
  have a1 := abs_sub_abs_le_abs_sub (val (kerV (dOf m) m x)) (cotpiR (F32.val x))
  have a2 := abs_sub_abs_le_abs_sub (cotpiR (F32.val x)) (val (kerV (dOf m) m x))
  rw [abs_sub_comm (cotpiR _)] at a2
  have h0 := abs_nonneg (cotpiR (F32.val x))
  have he' : |val (kerV (dOf m) m x) - cotpiR (F32.val x)| ≤ F32.ulp (cotpiR (F32.val x)) / 2 := by
    linarith only [he, hh, h0]
  unfold mainF
  by_cases hm : m = .nearest
  · rw [ite_eq_left hm]
    have hd : dOf m = .rn 0x47c00000 2 := ite_eq_left hm
    rw [hd] at fy he' a1 he
    subst hm
    obtain ⟨f, w⟩ := rnd_spec fy (by
      have : (2 : ℝ) ^ 24 ≤ 2 ^ (127 : ℤ) := by norm_num
      have e : (2 : ℝ) ^ 24 = 2 * 2 ^ 23 := by norm_num
      linarith only [a1, he, v1, h0, this, e])
    refine ⟨f, ?_⟩
    change |F32.val (rndF _) - _| ≤ (2 : ℝ) ^ (0 : ℤ) * _
    rw [w, zpow_zero, one_mul]
    exact F32.faithful he'
  · rw [ite_eq_right hm]
    have hd : dOf m = .any 7 2 := ite_eq_right hm
    rw [hd] at fy he' a1 a2 he
    have e126 : (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 ^ 26 := by norm_num
    have e : (2 : ℝ) ^ 26 = 8 * 2 ^ 23 := by norm_num
    have e25 : (1 : ℝ) / 2 ^ 25 = 2 * (1 / 2 ^ 26) := by norm_num
    exact q0_of (m := m) fy (by linarith only [a2, he, v0, e126, h0, e25]) (by linarith only [a1, he, v1, h0, e]) he'

/-! ## The reciprocal -/

private theorem wI_dec : Fin64 (ExecFloat.Binary.ofNatBits wI : Binary64) ∧
    |val (ExecFloat.Binary.ofNatBits wI : Binary64) * Real.pi - 1| ≤ 1 / 2 ^ 48 ∧
    |val (ExecFloat.Binary.ofNatBits wI : Binary64)| ≤ 1 / 2 := by
  obtain ⟨f, e⟩ := of_decodes (w := wI) (q := 5734161139222659 / 18014398509481984) (by decide +kernel)
  push_cast at e
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  refine ⟨f, ?_, by rw [e]; norm_num [abs_le]⟩
  rw [e, abs_le]; constructor <;> norm_num at p1 p2 ⊢ <;> linarith only [p1, p2]

private theorem tiny_spec (m : Mode) {x : Binary32} (h1 : 0x800000 ≤ AnyRow.aw x) (h2 : AnyRow.aw x < 0x33800000) :
    F32.Fin32 x ∧ (∀ n : ℤ, 2 * F32.val x ≠ n) ∧ Q0 (recF m x) (cotpiR (F32.val x)) := by
  have hx : F32.Fin32 x := (pc_fin_word x).2 (h2.trans (by norm_num))
  have hlo : 1 / 2 ^ 126 ≤ |F32.val x| := by
    have := pc_ge_word hx (by norm_num) h1
    norm_num [F32.wordAbs32] at this ⊢; exact this
  have hhi : |F32.val x| < 1 / 2 ^ 24 := by
    have := pc_lt_word hx (by norm_num) h2
    norm_num [F32.wordAbs32] at this ⊢; exact this
  have hx0 : F32.val x ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  have hn : ∀ n : ℤ, 2 * F32.val x ≠ n := fun n h => by
    have b := abs_lt.1 hhi
    have n1 : n < 1 := by
      exact_mod_cast (show (n : ℝ) < 1 by linarith only [b.2, h, show (1 : ℝ) / 2 ^ 24 < 1 / 2 by norm_num])
    have n2 : -1 < n := by
      exact_mod_cast (show (-1 : ℝ) < n by linarith only [b.1, h, show (1 : ℝ) / 2 ^ 24 < 1 / 2 by norm_num])
    have : n = 0 := by omega
    rw [this] at h; push_cast at h
    exact hx0 (by linarith only [h])
  refine ⟨hx, hn, ?_⟩
  obtain ⟨fI, eI, bI⟩ := wI_dec
  obtain ⟨fX, eX⟩ := extM_spec m hx
  set X := F32.val x
  set c := val (ExecFloat.Binary.ofNatBits wI : Binary64)
  set t := Real.pi * X with ht
  have hpi := Real.pi_pos
  have t1 : |t| ≤ 1 / 2 ^ 22 := by
    rw [ht, abs_mul, abs_of_pos hpi]
    exact (mul_le_mul Real.pi_le_four hhi.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have t0 : 0 < |t| := abs_pos.2 (mul_ne_zero hpi.ne' hx0)
  have tq : t ^ 2 ≤ 1 / 2 ^ 44 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ t0.le t1 2).trans (by norm_num)
  have hc := Real.one_sub_sq_div_two_le_cos (x := t)
  have hc1 := Real.cos_le_one t
  have hs : |t - Real.sin t| ≤ 1 / 2 ^ 43 * |t| := by
    have b := Real.sin_bound (x := t) (t1.trans (by norm_num))
    have e : |t| ^ 3 ≤ 1 / 2 ^ 44 * |t| := by
      rw [show |t| ^ 3 = |t| ^ 2 * |t| by ring, sq_abs]; exact mul_le_mul_of_nonneg_right tq t0.le
    have e5 : |t| ^ 5 ≤ 1 / 2 ^ 44 * |t| := by
      rw [show |t| ^ 5 = |t| ^ 3 * |t| ^ 2 by ring]
      refine (mul_le_mul_of_nonneg_left (b := |t| ^ 2) (c := 1) ?_ (by positivity)).trans (by rw [mul_one]; exact e)
      rw [sq_abs]; exact tq.trans (by norm_num)
    have a := abs_sub_le t (t - t ^ 3 / 6) (Real.sin t)
    rw [show t - (t - t ^ 3 / 6) = t ^ 3 / 6 by ring, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at a
    rw [abs_sub_comm] at b
    linarith only [a, b, e, e5, t0]
  have hsl : 1 / 2 * |t| ≤ |Real.sin t| := by
    have := abs_sub_abs_le_abs_sub t (Real.sin t)
    linarith only [this, hs, t0]
  -- `cπ/(πX)` against `cos/sin`
  obtain ⟨-, hq⟩ := Mathri.Real.quot_err (N := c * Real.pi) (D := t) (n := Real.cos t) (d := Real.sin t)
    (α := 1 / 2 ^ 41) (β := 0) (δ := 1 / 2 * |t|) (by positivity) (by norm_num) le_rfl (by positivity) hsl
    (by
      have e : |Real.cos t| ≥ 1 / 2 := by
        rw [abs_of_nonneg (by linarith only [hc, tq])]; linarith only [hc, tq]
      have a := abs_sub_le (c * Real.pi) 1 (Real.cos t)
      rw [abs_of_nonneg (by linarith only [hc1] : 0 ≤ 1 - Real.cos t)] at a
      linarith only [a, e, eI, hc, tq])
    (by linarith only [hs, hsl, t0])
  have hcot : Real.cos t / Real.sin t = cotpiR X := by rw [cotpiR, Real.cot_eq_cos_div_sin]
  have hcx : c * Real.pi / t = c / X := by rw [ht, mul_comm c, mul_div_mul_left _ _ hpi.ne']
  rw [hcot, hcx, mul_zero, zero_div, add_zero] at hq
  have hq1 : |c / X| ≤ 2 ^ 125 := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 hx0)]
    have := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 ^ 125)
    have e : (2 : ℝ) ^ 125 * (1 / 2 ^ 126) = 1 / 2 := by norm_num
    linarith only [this, e, bI]
  have hv1 : 1 ≤ |cotpiR X| := by
    rw [← hcot, abs_div, le_div_iff₀ (lt_of_lt_of_le (by positivity) hsl), one_mul]
    have := Real.abs_sin_le_abs (x := t)
    have e : |Real.cos t| ≥ 1 / 2 := by
      rw [abs_of_nonneg (by linarith only [hc, tq])]; linarith only [hc, tq]
    linarith only [this, t1, e, show (1 : ℝ) / 2 ^ 22 ≤ 1 / 2 by norm_num]
  obtain ⟨fq, hfq⟩ := divM_err m fI fX (by rw [eX]; exact hx0) (by
    rw [eX]
    exact hq1.trans ((by norm_num : (2 : ℝ) ^ 125 ≤ 2 ^ (125 : ℤ)).trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  rw [eX] at hfq
  have hη : 2 * η ≤ 1 / 2 ^ 60 := by
    unfold η
    have := (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -61) : (2 : ℝ) ^ (-1075 : ℤ) ≤ _)
    have e : (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 := by norm_num
    rw [e] at this
    linarith only [this, show (1 : ℝ) / 2 ^ 60 = 2 * (1 / 2 ^ 61) by norm_num]
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  rw [hu] at hfq
  set Q := ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits wI : Binary64) (extM m x) m
  have a0 := abs_sub_abs_le_abs_sub (c / X) (cotpiR X)
  have a1 := abs_sub_le (val Q) (c / X) (cotpiR X)
  have he : |val Q - cotpiR X| ≤ 1 / 2 ^ 30 * |cotpiR X| := by
    linarith only [a0, a1, hq, hfq, hη, hv1]
  have hh := half_ulp (v := cotpiR X)
  have b1 := abs_sub_abs_le_abs_sub (val Q) (c / X)
  have b2 := abs_sub_abs_le_abs_sub (cotpiR X) (val Q)
  rw [abs_sub_comm (cotpiR X)] at b2
  obtain ⟨f, e⟩ := F32.near24_faithful (F := cotpiR X) m fq (by
      rw [show (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 by norm_num]
      linarith only [b2, he, hv1, show (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 by norm_num]) (by
      rw [F32.posMax_eq]
      have : |val Q| ≤ 2 ^ 126 := by
        linarith only [b1, hfq, hη, hq1, show (2 : ℝ) ^ 126 = 2 * 2 ^ 125 by norm_num, show (1 : ℝ) ≤ 2 ^ 125 by norm_num]
      exact this.trans (by norm_num)) (by linarith only [he, hh, hv1])
  refine ⟨f, ?_⟩
  change |F32.val (recF m x) - _| ≤ (2 : ℝ) ^ (0 : ℤ) * _
  rw [zpow_zero, one_mul]; exact e

set_option maxRecDepth 100000 in
/-- At the zeros. -/
private theorem rec_zero (m : Mode) : ExecFloat.Binary.toNatBits (recF m (ExecFloat.Binary.ofNatBits 0)) = 0x7f800000 ∧
    ExecFloat.Binary.toNatBits (recF m (ExecFloat.Binary.ofNatBits 0x80000000)) = 0xff800000 := by
  cases m <;> decide +kernel

private theorem even_spec (m : Mode) {x : Binary32} (h1 : AnyRow.aw x < 0x7f800000) (h2 : AnyRow.aw x = 0 ∨ 0x4b800000 ≤ AnyRow.aw x) :
    F32.Fin32 x ∧ (∃ k : ℤ, F32.val x = 2 * k) ∧
      ExecFloat.Binary.toNatBits (recF m (ExecFloat.Binary.ofNatBits (wordF x &&& 0x80000000#32).toNat)) =
        0x7f800000 + ExecFloat.Binary.toNatBits x / 2 ^ 31 * 2 ^ 31 := by
  have hx : F32.Fin32 x := (pc_fin_word x).2 h1
  refine ⟨hx, ?_, ?_⟩
  · rcases h2 with h | h
    · exact ⟨0, by rw [(pc_zero_word hx).2 h]; simp⟩
    · exact pt_big_even hx (by rw [← wordAbs_24]; exact pc_ge_word hx (by norm_num) h)
  · have hw := F32.bits32_lt x
    have e : (wordF x &&& 0x80000000#32).toNat = ExecFloat.Binary.toNatBits x / 2 ^ 31 * 2 ^ 31 := by
      have := pc_zero_of x
      rwa [F32.toNatBits_ofNatBits32 _ (BitVec.isLt _)] at this
    rw [e]
    obtain ⟨z0, z1⟩ := rec_zero m
    rcases (by omega : ExecFloat.Binary.toNatBits x / 2 ^ 31 = 0 ∨ ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1) with s | s <;>
      rw [s]
    · exact z0
    · exact z1

/-! ## The promise -/

/-- **`mathri_cotpif_p0` is within an ulp in every rounding mode.** -/
theorem rowFn_spec (m : Mode) : Spec32 (rowFn.runM m) 0 := by
  have g := Any.anyFn_spec m
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩ <;>
    rcases rowFn_cases m x with e | ⟨a, b, c, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ <;> rw [e]
  · exact g.1 x hx hn
  · exact .inl (main_spec m a b c).2.2
  · exact .inl (tiny_spec m a b).2.2
  · obtain ⟨-, ⟨k, hk⟩, -⟩ := even_spec m a b
    exact absurd (by rw [hk]; push_cast; ring) (hn (4 * k))
  · exact g.2.1 x hx n hn
  · exact absurd (by rw [hn]; push_cast; ring) ((main_spec m a b c).2.1 (2 * n))
  · exact absurd (by rw [hn]; push_cast; ring) ((tiny_spec m a b).2.1 (2 * n))
  · obtain ⟨-, ⟨k, hk⟩, w⟩ := even_spec m a b
    have hk2 : n = 2 * k := by exact_mod_cast (show (n : ℝ) = ((2 * k : ℤ) : ℝ) by rw [← hn, hk]; push_cast; ring)
    have hw := F32.bits32_lt x
    rw [w]; omega
  · exact g.2.2.1 x hx n hn
  · exact absurd (by rw [hn]; push_cast; ring) ((main_spec m a b c).2.1 (2 * n + 1))
  · exact absurd (by rw [hn]; push_cast; ring) ((tiny_spec m a b).2.1 (2 * n + 1))
  · obtain ⟨-, ⟨k, hk⟩, -⟩ := even_spec m a b
    have : ((4 * k : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by push_cast; linarith only [hk, hn]
    have : 4 * k = 2 * n + 1 := by exact_mod_cast this
    omega
  · exact g.2.2.2 x hx
  · exact absurd (main_spec m a b c).1 hx
  · exact absurd (tiny_spec m a b).1 hx
  · exact absurd (even_spec m a b).1 hx

/-! ## The registrations -/

def certified : Certified32 where
  fn := rowFn
  p := 0
  theorem_ := "Mathri.Special.Cotpi.F32.P0.Row.certified"
  sound := (funext rowFn.runM_nearest : rowFn.runM .nearest = rowFn.run) ▸ rowFn_spec .nearest

def any : AnyMode32 where
  F := cotpif
  onRun := Any.alt.onRun
  promise_iff := Any.alt.promise_iff
  impl := ofCotpif certified
  anyMode := rowFn_spec
  theorem_ := "Mathri.Special.Cotpi.F32.P0.Row.rowFn_spec"

private theorem laneFn_runM (m : Mode) :
    laneFn.runM m = if m = .nearest then (cFn true "mathri_cotpif_p0").run else rowFn.runM m := by
  funext x
  by_cases h : m = .nearest
  · rw [ite_eq_left h, ← Fn1.runM_nearest]
    subst h; rfl
  · rw [ite_eq_right h]
    unfold laneFn rowFn rowIR Fn1.runM
    simp only [Exp.evalM, h, decide_false, Bool.false_eq_true, ite_false]

theorem laneFn_spec (m : Mode) : Spec32 (laneFn.runM m) 0 := by
  rw [laneFn_runM]
  split_ifs
  · exact cFn_spec true _
  · exact rowFn_spec m

def lanes : Certified32 where
  fn := laneFn
  p := 0
  theorem_ := "Mathri.Special.Cotpi.F32.P0.Row.lanes"
  sound := (funext laneFn.runM_nearest : laneFn.runM .nearest = laneFn.run) ▸ laneFn_spec .nearest

def anyLanes : AnyMode32 where
  F := cotpif
  onRun := Any.alt.onRun
  promise_iff := Any.alt.promise_iff
  impl := ofCotpif lanes
  anyMode := laneFn_spec
  theorem_ := "Mathri.Special.Cotpi.F32.P0.Row.laneFn_spec"

end Mathri.Special.Cotpi.F32.P0.Row
