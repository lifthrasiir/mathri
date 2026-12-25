/-
The binary32 interval exponentials with a fast path in round-to-nearest: a kernel in binary64 of relative
error below `2^-48`, as `_cr` has in front (`Mathri.FastM.fastFn`), and the binary32 neighbour test
(`Mathri.F32.nbrF32CIR`), on every input whose result is a finite binary32 above the least one:

    if the mode is to nearest and |x - c| < R          one test for a range that is not symmetric
      if |x| < T: [1, 1], [1, 1 + 2^-23] or [1 - 2^-24, 1]      by the sign of x (`e2TinyIR`)
      y = K(x);  w₁, w₂ = a little less than half a binary32 unit of y, 2^-150 for a subnormal result
      [(float)(y - w₁), (float)(y + w₂)] if they are neighbours, else slow(x)
    else slow(x)

The neighbour test decides down to `|x|` about `2^-46`; `T` is `2^-30`, or `2^-26`, so that few arguments of
ordinary size take the first arm, which is unpredictable where they mix.

`slow` is an interval program for every rounding mode (`fastInFn_spec`). Where the test fails, about one
input in `2^23` besides the exact values, it is a cold call, scalar in the SPMD versions; on the other
inputs of that mode a call of its own vector code; and in place in the other modes.
-/
module

public import Mathri.Exp2.F32.CR.FastM
public import Mathri.Exp2.F32.IN.Fn
public import Mathri.F32.NbrP
public import Mathri.F32.Decode
public import Mathri.IR.Cold
public import Mathri.IR.ModeIn
import Mathri.Exp2.F32.IN.Spec
import FloatLib.Floats.Formats.BinaryInterchange.Configured.MixedError.Rounding
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.EFT
import Mathri.F32.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.FastM

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (nbrEnds nbrEndsIR nbrSelC nbrEndsIR_eval nbrSelC_enclX nbrEnds_enclX)
open Mathri.Exp2 (e2TinyF e2TinyIR)

set_option exponentiation.threshold 2000

/-- The constants of the range: the words of `c`, `R` and `T`. -/
structure InRange where
  c : ℕ
  R : ℕ
  T : ℕ

/-- The test `|x - c| < R`. -/
def InRange.mag (r : InRange) (x : Binary32) : Prop :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (x - (ExecFloat.Binary.ofNatBits r.c : Binary32))) &&&
    0x7fffffff#32).toNat < (BitVec.ofNat 32 r.R).toNat

instance (r : InRange) (x : Binary32) : Decidable (r.mag x) := by unfold InRange.mag; infer_instance

/-- The test `|x| < T`. -/
def InRange.tiny (r : InRange) (x : Binary32) : Prop :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 r.T).toNat

instance (r : InRange) (x : Binary32) : Decidable (r.tiny x) := by unfold InRange.tiny; infer_instance

/-- The model in round-to-nearest, with the ends by FMA or without. -/
def fastInF (fma : Bool) (r : InRange) (K : Binary32 → Binary64) (slow : Binary32 → Binary32 × Binary32)
    (x : Binary32) : Binary32 × Binary32 :=
  if r.mag x then
    if r.tiny x then ((e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1,
      (e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1)
    else nbrSelC (nbrEnds fma (K x)) (slow x)
  else slow x

/-- The program; the kernel `ker` in the context `[ux, x]`. -/
def fastInFn (fma : Bool) (r : InRange) (ker : Exp [.u32, .f32] .f64) (slow : Fn1I) (slowName restName name : String) :
    Fn1I :=
  ⟨name, .ite .isRn
    (.note (.rem "Round to nearest: the ends around the kernel's y, for x in") <|
      .note (.rem "the range of the first test (x = 0 and tiny x apart).") <|
      .let_ "ux" (.bits (v# 0))
      (.ite (.expect (.ult (.and (.bits (.sub (v# 1) (.f32 r.c))) (.word 0x7fffffff#32))
          (.word (BitVec.ofNat 32 r.R))) true)
        (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 r.T))) e2TinyIR
          -- y: [y, ux, x]
          (.let_ "y" ker (nbrEndsIR fma .zero (slow.cold slowName (v# 4)))))
        (.call (ps := [.f32]) (params := ["x"]) restName .dontCare slow.body (.tcons (v# 1) .tnil))))
    slow.body⟩

-- The linter misses that `rfl` closes the goals `simp_all` leaves.
set_option linter.unusedTactic false in
private theorem evalM_nearest' (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (ρ : Env Γ) : e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

private theorem e2TinyIR_evalP (ux : BitVec 32) (x : Binary32) :
    e2TinyIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = e2TinyF ux := by
  simp only [e2TinyIR, e2TinyF, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem fastInFn_run (fma : Bool) (r : InRange) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = K x) (slow : Fn1I) (slowName restName name : String) (x : Binary32) :
    (fastInFn fma r ker slow slowName restName name).run x = fastInF fma r K slow.run x := by
  have hK' := fun ux x => (evalM_nearest' _ ker (.cons ux (.cons x .nil))).symm.trans (hK ux x)
  unfold fastInFn fastInF InRange.mag InRange.tiny Fn1I.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, ite_true]
  split_ifs
  · rw [e2TinyIR_evalP]
  · rw [nbrEndsIR_eval (z := slow.run x) _ _ _ (fun a b => rfl)]
    simp only [Env.get, hK']
    rfl
  · rfl

/-- In the other modes the program is `slow`. -/
theorem fastInFn_runM (fma : Bool) (r : InRange) (ker : Exp [.u32, .f32] .f64) (slow : Fn1I)
    (slowName restName name : String) {m : Mode} (hm : m ≠ .nearest) :
    (fastInFn fma r ker slow slowName restName name).runM m = slow.runM m := by
  funext x
  simp only [Fn1I.runM, fastInFn, Exp.evalM, hm, decide_false]; rfl

/-! ## The range -/

/-- `101/100·2^n ≤ 2^t` from `n + 1/50` up. -/
theorem two_rpow_low {t : ℝ} {n : ℤ} (h : n + 1 / 50 ≤ t) : 101 / 100 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ t := by
  have h1 : (2 : ℝ) ^ ((n : ℝ) + 1 / 50) ≤ 2 ^ t := Mathri.Real.two_rpow_le h
  rw [Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int] at h1
  have h2 : 101 / 100 ≤ (2 : ℝ) ^ (1 / 50 : ℝ) := by
    by_contra hc
    have h3 := pow_lt_pow_left₀ (not_le.1 hc) (Mathri.Real.two_rpow_pos _).le (by norm_num : 50 ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h3
    norm_num at h3
  have := mul_le_mul_of_nonneg_left h2 (two_zpow_pos n).le
  linarith only [this, h1]

/-- `2^t ≤ 97/100·2^n` up to `n - 1/20`. -/
theorem two_rpow_high {t : ℝ} {n : ℤ} (h : t ≤ n - 1 / 20) : (2 : ℝ) ^ t ≤ 97 / 100 * (2 : ℝ) ^ n := by
  have h1 : (2 : ℝ) ^ t ≤ 2 ^ ((n : ℝ) + -(1 / 20)) := Mathri.Real.two_rpow_le (by linarith only [h])
  rw [Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int] at h1
  have h2 : (2 : ℝ) ^ (-(1 / 20) : ℝ) ≤ 97 / 100 := by
    by_contra hc
    have h3 := pow_lt_pow_left₀ (not_le.1 hc) (by norm_num) (by norm_num : 20 ≠ 0)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at h3
    norm_num at h3
  have := mul_le_mul_of_nonneg_left h2 (two_zpow_pos n).le
  linarith only [this, h1]

/-- What `fastInFn_spec` asks of a kernel value, for a result `Y = 2^t` in the range. -/
theorem fastIn_ker {y : Binary64} {Y t : ℝ} (fy : Fin64 y) (h : |val y - Y| ≤ 12 / 2 ^ 52 * Y)
    (hY : Y = (2 : ℝ) ^ t) (h1 : -149 + 1 / 50 ≤ t) (h2 : t ≤ 128 - 1 / 20) :
    Fin64 y ∧ (2 : ℝ) ^ (-149 : ℤ) ≤ val y ∧ val y ≤ (1 - 1 / 2 ^ 20) * 2 ^ (128 : ℤ) ∧
      |val y - Y| ≤ 15 / 2 ^ 52 * val y := by
  have l1 := two_rpow_low (n := -149) (t := t) (by push_cast; exact h1)
  have l2 := two_rpow_high (n := 128) (t := t) (by push_cast; exact h2)
  rw [← hY] at l1 l2
  have p1 := two_zpow_pos (-149)
  have p2 := two_zpow_pos 128
  obtain ⟨a, b⟩ := abs_le.1 h
  have hY0 : 0 < Y := by linarith only [p1, l1]
  refine ⟨fy, ?_, ?_, h.trans (by linarith only [a, hY0])⟩
  · generalize (2 : ℝ) ^ (-149 : ℤ) = p at p1 l1 ⊢
    linarith only [a, l1, hY0]
  · generalize (2 : ℝ) ^ (128 : ℤ) = p at p2 l2 ⊢
    linarith only [b, l2, hY0, p2]

/-- The ends for a tiny `x` enclose `e^(x·L)`, `L > 0`. -/
theorem fastIn_tiny {x : Binary32} (hx : F32.Fin32 x) {L : ℝ} (hL : 0 < L)
    (h : |F32.val x * L| < 1 / 2 ^ 24) :
    F32.EnclX (e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Real.exp (F32.val x * L)) := by
  obtain ⟨t0, tp, tn⟩ := Mathri.Exp2.exp_tiny_lt (h.trans_eq (by norm_num))
  exact Mathri.Exp2.tiny_enclX hx (fun h => t0 (by rw [h, zero_mul])) (fun h => tp (mul_pos h hL))
    (fun h => tn (mul_neg_of_neg_of_pos h hL))

/-- The constants are finite, with the values `c`, `R` and `T`. -/
structure InRange.OK (r : InRange) (c R T : ℚ) : Prop where
  c : F32.decodes r.c c = true
  R : F32.decodes r.R R = true
  T : F32.wordAbs32 r.T = T
  hR : 2 ^ 23 ≤ r.R ∧ r.R < 0x7f800000
  hT : 2 ^ 23 ≤ r.T ∧ r.T < 0x7f800000

/-- The test `|x - c| < R` as computed says what it says of the values, for any `x`. -/
theorem InRange.mag_spec {r : InRange} {c R T : ℚ} (h : r.OK c R T) {x : Binary32} (hx : r.mag x) :
    F32.Fin32 x ∧ |F32.val x - c| < R := by
  obtain ⟨fc, vc⟩ := F32.of_decodes h.c
  obtain ⟨fR, vR⟩ := F32.of_decodes h.R
  obtain ⟨r1, r2⟩ := h.hR
  unfold InRange.mag at hx
  rw [F32.word_abs_toNat _ (F32.bits32_lt _), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show r.R < 2 ^ 32 by omega)] at hx
  have fd : F32.Fin32 (x - (ExecFloat.Binary.ofNatBits r.c : Binary32)) := F32.fin_of_magword (by omega)
  have fx : F32.Fin32 x := (ExecFloat.Binary.isFinite_of_isFinite_sub fd).1
  have hd := (F32.word_cmp32 fd r1).1 hx
  have eR : F32.wordAbs32 r.R = R := by
    have h1 := F32.abs_val_word fR (by
      rw [F32.toNatBits_ofNatBits32 _ (by omega)]; omega)
    rw [F32.toNatBits_ofNatBits32 _ (by omega), Nat.mod_eq_of_lt (by omega), vR] at h1
    rw [← h1, abs_of_nonneg]
    rw [← vR]
    exact (F32.val_word_sign _ fR).1 (by rw [F32.toNatBits_ofNatBits32 _ (by omega)]; omega)
  rw [eR, F32.sub_val fd, vc] at hd
  refine ⟨fx, ?_⟩
  -- a difference of `R` or more rounds to `R` or more
  have g : Model.roundAt F32.fmt (R : ℝ) = R := by
    rw [← vR]; exact F32.roundAt_of_onGrid (F32.onGrid_val fR)
  have g' : Model.roundAt F32.fmt (-(R : ℝ)) = -R := by
    rw [← vR]; exact F32.roundAt_of_onGrid (F32.onGrid_neg (F32.onGrid_val fR))
  obtain ⟨d1, d2⟩ := abs_lt.1 hd
  rw [abs_lt]
  constructor
  · by_contra hc
    have := Model.roundAt_mono F32.fmt (not_lt.1 hc)
    rw [g'] at this
    linarith only [this, d1]
  · by_contra hc
    have := Model.roundAt_mono F32.fmt (not_lt.1 hc)
    rw [g] at this
    linarith only [this, d2]

/-- **The program in every mode**: `slow`'s ends off the fast path and in the other modes, and in
round-to-nearest on the fast path a strict enclosure of `Y x`, for a kernel within `15·2^-52·y` of it
there. -/
theorem fastInFn_spec (fma : Bool) {r : InRange} {c R T : ℚ} (hr : r.OK c R T) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64} (hK : ∀ ux x, ker.evalM .nearest
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    {slow : Fn1I} {Y : Binary32 → ℝ}
    (hin : ∀ m x, F32.Fin32 x → F32.EnclX (slow.runM m x).1 (slow.runM m x).2 (Y x))
    (htiny : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < T →
      F32.EnclX (e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Y x))
    (hfast : ∀ x : Binary32, F32.Fin32 x → T ≤ |F32.val x| → |F32.val x - c| < R →
      Fin64 (K x) ∧ (2 : ℝ) ^ (-149 : ℤ) ≤ val (K x) ∧
        val (K x) ≤ (1 - 1 / 2 ^ 20) * 2 ^ (128 : ℤ) ∧ |val (K x) - Y x| ≤ 15 / 2 ^ 52 * val (K x))
    (slowName restName name : String) (m : Mode) :
    (∀ x, F32.Fin32 x → F32.EnclX ((fastInFn fma r ker slow slowName restName name).runM m x).1
      ((fastInFn fma r ker slow slowName restName name).runM m x).2 (Y x)) ∧
    (∀ x, ¬ F32.Fin32 x → (fastInFn fma r ker slow slowName restName name).runM m x = slow.runM m x) := by
  by_cases hm : m = .nearest
  · subst hm
    rw [Fn1I.runM_nearest]
    have hin' := hin .nearest
    rw [Fn1I.runM_nearest] at hin' ⊢
    obtain ⟨t1, t2⟩ := hr.hT
    have hw : ∀ x : Binary32, F32.Fin32 x → (r.tiny x ↔ |F32.val x| < T) := fun x hx => by
      unfold InRange.tiny
      rw [F32.word_abs_toNat _ (F32.bits32_lt _), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show r.T < 2 ^ 32 by omega), ← hr.T]
      obtain ⟨a, b, d⟩ := F32.word_cmp32 hx t1
      refine ⟨a, fun hl => ?_⟩
      by_contra hc
      rcases (not_lt.1 hc).eq_or_lt with h | h
      · exact absurd hl (not_lt.2 (b h.symm).ge)
      · exact absurd hl (not_lt.2 (d h).le)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [fastInFn_run fma r hK]
      unfold fastInF
      split_ifs with h h'
      · exact htiny x hx ((hw x hx).1 h')
      · obtain ⟨fy, y1, y2, hV⟩ := hfast x hx (not_lt.1 fun hc => h' ((hw x hx).2 hc)) (r.mag_spec hr h).2
        exact nbrSelC_enclX (nbrEnds_enclX fma fy y1 y2 hV le_rfl) (hin' x hx)
      · exact hin' x hx
    · rw [fastInFn_run fma r hK]
      unfold fastInF
      rw [ite_eq_right (fun h => hx (r.mag_spec hr h).1)]
  · rw [fastInFn_runM fma r ker slow slowName restName name hm]
    exact ⟨fun x hx => hin m x hx, fun x _ => rfl⟩

end Mathri.FastM
