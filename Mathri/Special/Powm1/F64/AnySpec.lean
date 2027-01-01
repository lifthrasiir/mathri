/-
**The binary64 `powm1` of the directed rounding modes** (`anyFn_spec`): NaN, or within an ulp of `x^y - 1`, by the size of
the exponent `y·log2 |x|` (`Mathri.Special.Powm1.F64.Any`).
-/
module

public import Mathri.Special.Powm1.Spec
public import Mathri.Special.Powm1.F64.AnyFn
import Mathri.Special.Powm1.F64.AnyPaths
import Mathri.Special.Powm1.F64.AnyTiny
import Mathri.Pow.F32.Shell
import Mathri.Pow.F64.Shell
import Mathri.Pow.F64.SelKer
import Mathri.Log2.F64.Spec
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.F64.Class
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.Ovf
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Powm1.F64.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow
open Mathri.Pow.F64.AnyMode
open Mathri.Pow.F64.Fs (wC1h wC2 ddInIR fsLoIR fsqIR)
open Mathri.Expm1 (wMOne)

set_option exponentiation.threshold 2000

/-! ## The program as a function -/

/-- The word of `|z|`. -/
def aw (z : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) &&& 0x7fffffffffffffff#64

/-- The test of the middle. -/
def midR (th tl : Binary64) : Prop :=
  ((if (aw th - wMidT).toNat < (wThA - wMidT).toNat then 0#64 else 1#64) |||
    (if (aw tl).toNat < wTlA.toNat then 0#64 else 1#64) : BitVec 64) = 0#64

instance (th tl : Binary64) : Decidable (midR th tl) := by unfold midR; infer_instance

/-- The ends. -/
noncomputable def endsM (m : Mode) (y sh lo th : Binary64) : Binary64 :=
  if (aw th).toNat < wTinyT.toNat then tinyM m (if (aw th).toNat < wTinyT.toNat then y else d64 0) sh lo
  else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) ^^^ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits sh)).toNat <
    (0x8000000000000000#64).toNat then ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat else d64 wMOne

/-- The paths. -/
noncomputable def coreM (E : List (BitVec 64)) (m : Mode) (y r s0 ll : Binary64) : Binary64 :=
  let th := kTh m y r s0
  let tl := kTl m true y r s0 ll
  if midR th tl then midM m (kH E m true y r s0 ll) (kL E m true y r s0 ll)
  else if (aw th - wTinyT).toNat < (wHugeT - wTinyT).toNat then
    (if (aw th).toNat < wMidT.toNat then nearM m th tl else nanD)
  else if (aw th).toNat < wLowT.toNat then nanD
  else endsM m y (lSh m r s0) (lLo m true r s0 ll) th

theorem endsIR_evalM (m : Mode) (pool : ℕ → Binary32) {Γ : List Ty} (tl th lo r2 sh ph ll s0 r y : Binary64) (ρ : Env Γ) :
    endsIR.evalM m pool (.cons tl (.cons th (.cons lo (.cons r2 (.cons sh (.cons ph (.cons ll (.cons s0
      (.cons r (.cons y ρ)))))))))) = endsM m y sh lo th := by
  simp only [endsIR, Exp.evalM, Env.get, fixDDIR_evalM, decide_eq_true_eq]
  rfl

theorem coreIR_evalM (E : List (BitVec 64)) (m : Mode) (pool : ℕ → Binary32) {Γ : List Ty} (y r s0 ll : Binary64)
    (ρ : Env Γ) :
    (coreIR E).evalM m pool (.cons ll (.cons s0 (.cons r (.cons y ρ)))) = coreM E m y r s0 ll := by
  unfold coreM midR aw
  simp only [coreIR, expIR, fsLoIR, fsqIR, lowIR, Mathri.Pow.F64.maIR, Mathri.Pow.pdTPIR, Mathri.F64.maIR,
    peIR, maM, peM, ite_true, Exp.evalM, Env.get, midIR_evalM, nearIR_evalM, endsIR_evalM,
    kH, kL, kD, kQ, kE2, kRe, kTt, kT, kJ, kW, kRr, kKd, kB, kV, kM, kTl, kTh,
    lLo, lQ, lW, lSh, lPh, lR2, Mathri.Pow.F64.Dd.tabAt, near36B, d64, decide_eq_true_eq]
  rfl

/-- The guard. -/
def anyDom (x y : Binary64) : Bool :=
  anyGIR.evalM .down (fun _ => 0) (.cons (aw y) (.cons (aw x) (.cons y (.cons x .nil))))

theorem anyFn_runM (T E : List (BitVec 64)) (name : String) (m : Mode) (x y : Binary64) :
    (anyFn T E name).runM m x y = if anyDom x y = true then
      coreM E m y (rM m true T (ExecFloat.Binary.ofNatBits (aw x).toNat)) (s0M m T (ExecFloat.Binary.ofNatBits (aw x).toNat))
        (llM T (ExecFloat.Binary.ofNatBits (aw x).toNat)) else nanD := by
  change (anyIR T E).evalM m _ (.cons y (.cons x .nil)) = _
  simp only [anyIR, ddInIR, Exp.evalM, Env.get, Env.pushT, List.reverseAux, coreIR_evalM]
  rfl

/-! ## The guard -/

private theorem or0 {a b : BitVec 64} (h : a ||| b = 0#64) : a = 0#64 ∧ b = 0#64 := BitVec.or_eq_zero_iff.1 h

theorem aw_nat (z : Binary64) : (aw z).toNat = ExecFloat.Binary.toNatBits z % 2 ^ 63 := ax_toNatD z

private theorem aw_abs (z : Binary64) : (ExecFloat.Binary.ofNatBits (aw z).toNat : Binary64) = ExecFloat.Binary.abs z :=
  ofW64_ax z

/-- Two-sided word tests, as one. -/
private theorem rng {w lo : BitVec 64} {d : ℕ} (h : (w - lo).toNat < d) (hd : lo.toNat + d ≤ 2 ^ 64) :
    lo.toNat ≤ w.toNat ∧ w.toNat < lo.toNat + d := by
  rw [BitVec.toNat_sub] at h
  have := w.isLt
  have := lo.isLt
  omega

private theorem norm_of {z : Binary64} (h : 2 ^ 52 ≤ (aw z).toNat) (h' : (aw z).toNat < 0x7ff0000000000000) :
    Fin64 z ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z| := by
  rw [aw_nat] at h h'
  have f : Fin64 z := fin_of_magword h'
  have := word_ge f (c := 2 ^ 52) le_rfl (not_lt.2 h)
  rw [show wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) by unfold wordAbs; norm_num] at this
  exact ⟨f, this⟩

/-- What the guard gives. -/
theorem anyDom_spec {x y : Binary64} (h : anyDom x y = true) :
    Fin64 x ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x| ∧ |val x| ≠ 1 ∧ Fin64 y ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y| ∧
      |val y| ≤ 2 ^ (1012 : ℤ) ∧ (0 < val x ∨ ∃ n : ℤ, val y = (2 * n : ℤ)) := by
  have h' := of_decide_eq_true (show decide (((((if decide ((aw x - 0x0010000000000000#64).toNat <
      (0x7fe0000000000000#64).toNat) = true then 0#64 else 1#64) |||
      (if decide ((aw y - 0x0010000000000000#64).toNat < (0x7f20000000000000#64).toNat) = true then 0#64 else 1#64)) |||
      ((if decide (aw x = 0x3ff0000000000000#64) = true then 1#64 else 0#64) |||
        ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) >>> 63) &&&
          (if decide ((aw y).toNat < (0x4340000000000000#64).toNat) = true then 1#64 else 0#64)))) : BitVec 64) = 0#64) = true from h)
  obtain ⟨h1, h2⟩ := or0 h'
  obtain ⟨a, b⟩ := or0 h1
  obtain ⟨c, d⟩ := or0 h2
  have a' : (aw x - 0x0010000000000000#64).toNat < 0x7fe0000000000000 := by
    by_contra k; rw [ite_eq_right (by simpa using k)] at a; exact absurd a (by decide)
  have b' : (aw y - 0x0010000000000000#64).toNat < 0x7f20000000000000 := by
    by_contra k; rw [ite_eq_right (by simpa using k)] at b; exact absurd b (by decide)
  have c' : aw x ≠ 0x3ff0000000000000#64 := by
    intro k; rw [ite_eq_left (by simpa using k)] at c; exact absurd c (by decide)
  obtain ⟨a1, a2⟩ := rng a' (by decide)
  obtain ⟨b1, b2⟩ := rng b' (by decide)
  rw [show (0x0010000000000000#64).toNat = 2 ^ 52 from rfl] at a1 a2 b1 b2
  obtain ⟨fx, x0⟩ := norm_of a1 (by omega)
  obtain ⟨fy, y0⟩ := norm_of b1 (by omega)
  have xp : val x ≠ 0 := fun k => by rw [k, abs_zero] at x0; exact absurd x0 (not_le.2 (two_zpow_pos _))
  refine ⟨fx, x0, fun k => c' ?_, fy, y0, ?_, ?_⟩
  · have W := word_cmp fx (c := 0x3ff0000000000000) (by norm_num)
    rw [show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num, ← aw_nat, k] at W
    apply BitVec.eq_of_toNat_eq
    rcases lt_trichotomy (aw x).toNat 0x3ff0000000000000 with e | e | e
    · exact absurd (W.1 e) (lt_irrefl _)
    · exact e
    · exact absurd (W.2.2 e) (lt_irrefl _)
  · have := (word_cmp fy (c := 0x7f30000000000000) (by norm_num)).1 (by rw [← aw_nat]; omega)
    rw [show wordAbs 0x7f30000000000000 = 2 ^ (1012 : ℤ) by unfold wordAbs; norm_num] at this
    exact this.le
  · by_cases hx : 0 < val x
    · exact .inl hx
    right
    have xn : val x < 0 := lt_of_le_of_ne (not_lt.1 hx) xp
    have s := neg_wordD fx xn
    have sb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) >>> 63) = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := ux_toNatD x
      have l := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).isLt
      rw [BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow, show (1#64).toNat = 1 from rfl]
      rw [e] at l
      omega
    refine Mathri.Pow.F64.Sel.even_of_big fy ?_
    have k : ¬ (aw y).toNat < 0x4340000000000000 := by
      intro k; rw [sb, ite_eq_left (by simpa using k)] at d; exact absurd d (by decide)
    rw [aw_nat] at k
    have := word_ge fy (c := 0x4340000000000000) (by norm_num) k
    rwa [show wordAbs 0x4340000000000000 = 2 ^ 53 by unfold wordAbs; norm_num] at this

/-! ## The paths by the word of `th` -/

theorem th_words {t : Binary64} (ft : Fin64 t) :
    ((aw t).toNat < wMidT.toNat → |val t| ≤ 1 / 16) ∧ (wMidT.toNat ≤ (aw t).toNat → 1 / 16 ≤ |val t|) ∧
    ((aw t).toNat < wTinyT.toNat → |val t| ≤ 1 / 2 ^ 57) ∧ (wTinyT.toNat ≤ (aw t).toNat → 1 / 2 ^ 57 ≤ |val t|) ∧
    (wHugeT.toNat ≤ (aw t).toNat → 1100 ≤ |val t|) ∧ (wLowT.toNat ≤ (aw t).toNat → (2 : ℝ) ^ (-1020 : ℤ) ≤ |val t|) ∧
    ((aw t).toNat < wThA.toNat → |val t| ≤ 896) := by
  have e1 : wordAbs wMidT.toNat = 1 / 16 := by
    rw [show wMidT.toNat = 0x3fb0000000000000 from rfl]; unfold wordAbs; norm_num
  have e2 : wordAbs wTinyT.toNat = 1 / 2 ^ 57 := by
    rw [show wTinyT.toNat = 0x3c60000000000000 from rfl]; unfold wordAbs; norm_num
  have e3 : wordAbs wHugeT.toNat = 1100 := by
    rw [show wHugeT.toNat = 0x4091300000000000 from rfl]; unfold wordAbs; norm_num
  have e4 : wordAbs wLowT.toNat = 2 ^ (-1020 : ℤ) := by
    rw [show wLowT.toNat = 0x0030000000000000 from rfl]; unfold wordAbs; norm_num
  have e5 : wordAbs wThA.toNat = 896 := by
    rw [show wThA.toNat = 0x408c000000000000 from rfl]; unfold wordAbs; norm_num
  rw [aw_nat, ← e1, ← e2, ← e3, ← e4, ← e5]
  exact ⟨fun h => ((word_cmp ft (by decide)).1 h).le, fun h => word_ge ft (by decide) (not_lt.2 h),
    fun h => ((word_cmp ft (by decide)).1 h).le, fun h => word_ge ft (by decide) (not_lt.2 h),
    fun h => word_ge ft (by decide) (not_lt.2 h), fun h => word_ge ft (by decide) (not_lt.2 h),
    fun h => ((word_cmp ft (by decide)).1 h).le⟩

/-- `log2 a` is not tiny for `a ≠ 1`. -/
private theorem log_big {a : ℝ} (ga : OnGrid a) (a0 : 0 < a) (a1 : a ≠ 1) : 1 / 2 ^ 54 ≤ |Real.logb 2 a| := by
  by_contra k
  push Not at k
  have l2 := Real.log_two_lt_d9
  have l0 := Mathri.Real.log2_pos
  have e : Real.log a = Real.logb 2 a * Real.log 2 := by rw [Real.logb, div_mul_cancel₀ _ l0.ne']
  have b : |Real.log a| ≤ 1 / 2 ^ 54 * (7 / 10) := by
    rw [e, abs_mul, abs_of_pos l0]; exact mul_le_mul k.le (by linarith only [l2]) l0.le (by positivity)
  have c := Real.abs_exp_sub_one_le (x := Real.log a) (b.trans (by norm_num))
  rw [Real.exp_log a0] at c
  have d := (abs_le.1 (c.trans (mul_le_mul_of_nonneg_left b (by norm_num)))).1
  have := Mathri.Log2.near1_grid ga (by linarith only [d]) a1
  linarith only [this, c, b]

theorem nanD_isNaN : ExecFloat.Binary.isNaN nanD = true := by decide +kernel

private theorem close0 {z : Binary64} {v : ℝ} (h : Fin64 z ∧ |val z - v| ≤ ulp v) : Close64 z v 0 :=
  .inl ⟨h.1, by rw [zpow_zero, one_mul]; exact h.2⟩

/-- The huge end. -/
theorem huge_close {y sh : Binary64} {X : ℝ} (fy : Fin64 y) (fs : Fin64 sh)
    (hp : 1090 ≤ |val y * val sh|) (hX : |val y * val sh - X| ≤ |val y * val sh| / 100) :
    Close64 (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) ^^^ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits sh)).toNat <
      (0x8000000000000000#64).toNat then ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat else d64 wMOne)
      ((2 : ℝ) ^ X - 1) 0 := by
  have E := abs_le.1 hX
  have xo : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) ^^^ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits sh)).toNat <
      (0x8000000000000000#64).toNat ↔ (ExecFloat.Binary.toNatBits y < 2 ^ 63 ↔ ExecFloat.Binary.toNatBits sh < 2 ^ 63) := by
    have e1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat = ExecFloat.Binary.toNatBits y := ux_toNatD y
    have e2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits sh)).toNat = ExecFloat.Binary.toNatBits sh := ux_toNatD sh
    rw [show ExecFloat.Binary.toNatBits y < 2 ^ 63 ↔ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat < 2 ^ 63 by rw [e1],
      show ExecFloat.Binary.toNatBits sh < 2 ^ 63 ↔ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits sh)).toNat < 2 ^ 63 by rw [e2]]
    clear e1 e2
    generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) = a
    generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits sh) = b
    have k : ∀ c : BitVec 64, c.toNat < 2 ^ 63 ↔ c.msb = false := fun c => by
      rw [BitVec.msb_eq_decide]; simp
    rw [show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, k, k, k, BitVec.msb_xor]
    generalize a.msb = p
    generalize b.msb = q
    cases p <;> cases q <;> decide
  obtain ⟨y1, y2, -, -⟩ := val_word_sign y fy
  obtain ⟨s1, s2, -, -⟩ := val_word_sign sh fs
  by_cases h : ExecFloat.Binary.toNatBits y < 2 ^ 63 ↔ ExecFloat.Binary.toNatBits sh < 2 ^ 63
  · rw [ite_eq_left (xo.2 h)]
    have P : 0 ≤ val y * val sh := by
      by_cases c : ExecFloat.Binary.toNatBits y < 2 ^ 63
      · exact mul_nonneg (y1 c) (s1 (h.1 c))
      · exact mul_nonneg_of_nonpos_of_nonpos (y2 (not_lt.1 c)) (s2 (not_lt.1 fun k => c (h.2 k)))
    rw [abs_of_nonneg P] at E hp
    have X1 : (1024 : ℝ) ≤ X := by linarith only [E.2, hp]
    have hP : (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ X := by
      rw [← Mathri.Real.two_rpow_int]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast X1)
    have one : (2 : ℝ) ≤ 2 ^ (971 : ℤ) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 971)
      rwa [zpow_one] at this
    have hm : max64 = 2 ^ (1024 : ℤ) - 2 ^ (971 : ℤ) := by rw [max64_def]; norm_num
    have b9 : (2 : ℝ) ^ (971 : ℤ) ≤ 2 ^ (1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have v0 : 0 < (2 : ℝ) ^ X - 1 := by linarith only [hP, one, b9]
    refine .inr ⟨?_, ?_⟩
    · unfold infOf64; rw [ite_eq_right (not_lt.2 v0.le)]; rfl
    · have hu : 0 ≤ ulp ((2 : ℝ) ^ X - 1) := le_trans (two_zpow_pos _).le (ulp64_ge_min _)
      rw [abs_of_pos v0, zpow_zero, one_mul, hm]
      linarith only [hP, hu, one]
  · rw [ite_eq_right (fun k => h (xo.1 k))]
    have P : val y * val sh ≤ 0 := by
      by_cases c : ExecFloat.Binary.toNatBits y < 2 ^ 63
      · exact mul_nonpos_of_nonneg_of_nonpos (y1 c) (s2 (not_lt.1 fun k => h ⟨fun _ => k, fun _ => c⟩))
      · refine mul_nonpos_of_nonpos_of_nonneg (y2 (not_lt.1 c)) (s1 ?_)
        by_contra k
        exact h ⟨fun a => absurd a c, fun a => absurd a k⟩
    rw [abs_of_nonpos P] at E hp
    have X1 : X ≤ -1024 := by linarith only [E.1, hp]
    have l1 := Real.log_two_gt_d9
    have t : X * Real.log 2 ≤ -40 := by
      have := mul_le_mul_of_nonneg_right X1 (by linarith only [l1] : 0 ≤ Real.log 2)
      linarith only [this, l1]
    obtain ⟨f, -, e⟩ := Mathri.Expm1.farNf_spec .down t
    rw [show Mathri.Expm1.emNfFar .down = d64 wMOne by decide +kernel] at f e
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
    exact close0 ⟨f, e⟩

set_option maxHeartbeats 400000 in
/-- **The paths**: NaN, or `2^(y·L) - 1` within an ulp, `L` the logarithm that `(r, s0, ll)` stands for. -/
private theorem coreM_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {y r s0 ll : Binary64} {L : ℝ}
    (I : Mathri.Pow.F64.Fs.InL L r s0 ll) (hL : 1 / 2 ^ 54 ≤ |L|) (fy : Fin64 y) (hy : |val y| ≤ 2 ^ (1012 : ℤ)) :
    ExecFloat.Binary.isNaN (coreM E256 m y r s0 ll) = true ∨
      Close64 (coreM E256 m y r s0 ll) ((2 : ℝ) ^ (val y * L) - 1) 0 := by
  have H := log_spec m true I.toM
  obtain ⟨q1, q2⟩ := log_rel H
  have s1 := H.s1
  have s2 := H.s2
  have fs := H.fsh
  have S0 : 0 < |val (lSh m r s0)| := lt_of_lt_of_le (by positivity) s1
  have Lsh : |val (lSh m r s0) - L| ≤ |val (lSh m r s0)| / 120 := by
    have := abs_sub (val (lSh m r s0) + val (lLo m true r s0 ll) - L) (val (lLo m true r s0 ll))
    rw [show val (lSh m r s0) + val (lLo m true r s0 ll) - L - val (lLo m true r s0 ll) = val (lSh m r s0) - L by ring]
      at this
    linarith only [this, q1, q2, S0]
  have shL : 1 / 2 ^ 54 * (100 / 101) ≤ |val (lSh m r s0)| := by
    have := abs_sub_abs_le_abs_sub L (val (lSh m r s0))
    rw [abs_sub_comm L] at this
    linarith only [this, Lsh, hL]
  -- the product
  have Pbig : |val y * val (lSh m r s0)| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    refine (mul_le_mul hy s2 (abs_nonneg _) (two_zpow_pos _).le).trans ?_
    rw [show (1023 : ℤ) = 1012 + 11 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  obtain ⟨fth, eth⟩ := mulM_err m fy fs Pbig
  change Fin64 (kTh m y r s0) at fth
  change |val (kTh m y r s0) - _| ≤ _ at eth
  have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have h0 : 2 * η ≤ 1 / 2 ^ 1073 := by unfold η; norm_num
  rw [u0] at eth
  replace eth := eth.trans (add_le_add_right h0 _)
  have hS : |val y * val (lSh m r s0)| = |val y| * |val (lSh m r s0)| := abs_mul _ _
  have YL : |val y * val (lSh m r s0) - val y * L| ≤ |val y * val (lSh m r s0)| / 100 := by
    rw [← mul_sub, abs_mul, hS]
    have := mul_le_mul_of_nonneg_left Lsh (abs_nonneg (val y))
    linarith only [this, mul_nonneg (abs_nonneg (val y)) S0.le]
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := th_words fth
  set S := |val y * val (lSh m r s0)| with hSd
  have Sn : 0 ≤ S := abs_nonneg _
  have T := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val (kTh m y r s0)) (val y * val (lSh m r s0)))
  rw [← hSd] at T
  have e1073 : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 100 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- `y` where `th` is neither tiny nor huge
  have ys : 1 / 2 ^ 57 ≤ |val (kTh m y r s0)| → |val (kTh m y r s0)| ≤ 896 →
      1 / 2 ^ 70 ≤ |val y| ∧ |val y| ≤ 2 ^ 64 := by
    intro a b
    have S1 : 1 / 2 ^ 58 ≤ S := by linarith only [T.2, eth, a, e1073, Sn]
    have S2 : S ≤ 900 := by linarith only [T.1, eth, b, e1073, Sn]
    rw [hS] at S1 S2
    constructor
    · have := S1.trans (mul_le_mul_of_nonneg_left s2 (abs_nonneg (val y)))
      linarith only [this]
    · have := (mul_le_mul_of_nonneg_left shL (abs_nonneg (val y))).trans S2
      linarith only [this]
  have big : ∀ {k : ℕ}, |val y| ≤ 2 ^ 64 → 64 ≤ k → |val y| ≤ 2 ^ k := fun h k =>
    h.trans (pow_le_pow_right₀ (by norm_num) k)
  have small : 1 / 2 ^ 70 ≤ |val y| → 1 / 2 ^ 400 ≤ |val y| := fun h =>
    le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h
  have hmid : wMidT.toNat = 0x3fb0000000000000 := rfl
  have htin : wTinyT.toNat = 0x3c60000000000000 := rfl
  have hhug : wHugeT.toNat = 0x4091300000000000 := rfl
  have hthA : wThA.toNat = 0x408c000000000000 := rfl
  unfold coreM
  dsimp only
  by_cases c1 : midR (kTh m y r s0) (kTl m true y r s0 ll)
  · right
    rw [ite_eq_left c1]
    obtain ⟨g1, g2⟩ := or0 c1
    have g1' : (aw (kTh m y r s0) - wMidT).toNat < (wThA - wMidT).toNat := by
      by_contra k; rw [ite_eq_right k] at g1; exact absurd g1 (by decide)
    obtain ⟨g3, g4⟩ := rng g1' (by decide)
    have g5 : (aw (kTh m y r s0)).toNat < wThA.toNat := by
      rw [show wMidT.toNat + (wThA - wMidT).toNat = wThA.toNat by decide] at g4; exact g4
    have R : kRange (kTh m y r s0) (kTl m true y r s0 ll) := by
      have : ((if (aw (kTh m y r s0)).toNat < wThA.toNat then 0#64 else 1#64) |||
        (if (aw (kTl m true y r s0 ll)).toNat < wTlA.toNat then 0#64 else 1#64) : BitVec 64) = 0#64 := by
        rw [ite_eq_left g5, g2]; rfl
      exact this
    have a := w2 g3
    have b := w7 g5
    obtain ⟨y0, y1⟩ := ys (le_trans (by norm_num) a) b
    obtain ⟨-, -, p1, p2, -⟩ := prod_spec m H fy (small y0) (big y1 (by norm_num))
    have K := ker_spec m true I.toM fy y0 y1 (X := val y * L) (by rw [sub_self, abs_zero]; positivity) R
    have X1 := (abs_le.1 (abs_abs_sub_abs_le_abs_sub (val (kTh m y r s0)) (val y * L))).2
    exact close0 (midM_close hm K (by linarith only [X1, p1, a]) (by linarith only [X1, p1, p2, a]))
  rw [ite_eq_right c1]
  by_cases c2 : (aw (kTh m y r s0) - wTinyT).toNat < (wHugeT - wTinyT).toNat
  · rw [ite_eq_left c2]
    by_cases c3 : (aw (kTh m y r s0)).toNat < wMidT.toNat
    · right
      rw [ite_eq_left c3]
      obtain ⟨g3, -⟩ := rng c2 (by decide)
      have a := w4 g3
      have b := w1 c3
      obtain ⟨y0, y1⟩ := ys a (b.trans (by norm_num))
      obtain ⟨-, ft, p1, p2, p3⟩ := prod_spec m H fy (small y0) (big y1 (by norm_num))
      exact close0 (nearM_close hm fth ft a b p2 p1 p3)
    · rw [ite_eq_right c3]; exact .inl nanD_isNaN
  rw [ite_eq_right c2]
  by_cases c4 : (aw (kTh m y r s0)).toNat < wLowT.toNat
  · rw [ite_eq_left c4]; exact .inl nanD_isNaN
  rw [ite_eq_right c4]
  right
  unfold endsM
  by_cases c5 : (aw (kTh m y r s0)).toNat < wTinyT.toNat
  · rw [ite_eq_left c5, ite_eq_left c5]
    have a := w6 (not_lt.1 c4)
    have b := w3 c5
    refine close0 (tinyM_close hm H fy ?_ ?_)
    · have e : (1 : ℝ) / 2 ^ 1073 ≤ 2 ^ (-1021 : ℤ) / 4 := by
        rw [show (2 : ℝ) ^ (-1021 : ℤ) / 4 = 2 ^ (-1023 : ℤ) by
          rw [show (-1021 : ℤ) = -1023 + 2 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num,
          show (1 : ℝ) / 2 ^ 1073 = 2 ^ (-1073 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have d : (2 : ℝ) ^ (-1020 : ℤ) = 2 * 2 ^ (-1021 : ℤ) := by
        rw [show (-1020 : ℤ) = -1021 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
      rw [d] at a
      have p := two_zpow_pos (-1021)
      generalize (2 : ℝ) ^ (-1021 : ℤ) = Q at a e p ⊢
      linarith only [T.2, eth, a, e, p, Sn]
    · linarith only [T.1, eth, b, e1073, Sn]
  · rw [ite_eq_right c5]
    have g : wHugeT.toNat ≤ (aw (kTh m y r s0)).toNat := by
      by_contra k
      refine c2 ?_
      rw [BitVec.toNat_sub, show (wHugeT - wTinyT).toNat = 0x4091300000000000 - 0x3c60000000000000 by decide, htin]
      have := (aw (kTh m y r s0)).isLt
      omega
    have a := w5 g
    exact huge_close fy fs (by linarith only [T.2, eth, a, e1073, Sn]) YL

/-- **The binary64 `powm1` of the directed modes**: NaN, or `x^y - 1` within an ulp. -/
theorem anyFn_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64) :
    ExecFloat.Binary.isNaN ((anyFn T0 E256 name).runM m x y) = true ∨
      (PowDom64 x y ∧ Close64 ((anyFn T0 E256 name).runM m x y) (powm1R (val x) (val y)) 0) := by
  rw [anyFn_runM]
  by_cases h : anyDom x y = true
  swap
  · rw [ite_eq_right h]; exact .inl nanD_isNaN
  rw [ite_eq_left h, aw_abs]
  obtain ⟨fx, x0, x1, fy, -, y1, hd⟩ := anyDom_spec h
  have fa : Fin64 (ExecFloat.Binary.abs x) := abs_fin fx
  have va : val (ExecFloat.Binary.abs x) = |val x| := val_abs fx
  have p : 0 < |val x| := lt_of_lt_of_le (two_zpow_pos _) x0
  have hl := log_big (onGrid_val fa) (by rw [va]; exact p) (by rw [va]; exact x1)
  have ne : Real.logb 2 (val (ExecFloat.Binary.abs x)) ≠ 0 := fun k => by
    rw [k, abs_zero] at hl; exact absurd hl (by norm_num)
  have D : PowDom64 x y := ⟨fx, fy, abs_pos.1 p, hd.imp_right fun ⟨n, hn⟩ => ⟨2 * n, hn⟩⟩
  refine (coreM_spec hm (inL_m true m fa (by rw [va]; exact x0) ne) hl fy y1).imp_right fun c => ⟨D, ?_⟩
  have e : powm1R (val x) (val y) = (2 : ℝ) ^ (val y * Real.logb 2 (val (ExecFloat.Binary.abs x))) - 1 := by
    have odd : ¬ (val x < 0 ∧ IsOddInt (val y)) := by
      rintro ⟨n, k, hk⟩
      obtain ⟨j, hj⟩ := hd.resolve_left (not_lt.2 n.le)
      rw [hj] at hk
      have : (2 * j : ℤ) = 2 * k + 1 := by exact_mod_cast hk
      omega
    rw [powm1R, powR_sign D.2.2.1 D.2.2.2, ite_eq_right odd, one_mul, va, rpow_eq p]
    rfl
  rw [e]
  exact c

end Mathri.Special.Powm1.F64.Any
