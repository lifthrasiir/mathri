/-
The binary32 interval exponentials with a fast path in round-to-nearest: a kernel in binary64 of relative
error below `2^-48`, as `_cr` has in front (`Mathri.FastM.fastFn`), and the binary32 neighbour test
(`Mathri.F32.nbrF32CIR`), on every input whose result is a finite binary32 above the least one:

    if the mode is to nearest, |x| ≥ T and -N < x < P          one test, of the word of |x|
      y = K(x);  w₁, w₂ = a little less than half a binary32 unit of y, 2^-150 for a subnormal result
      [(float)(y - w₁), (float)(y + w₂)] if they are neighbours, else slow(x)
    else rest(x)

The neighbour test decides down to `|x|` about `2^-46`; `T` is `2^-30`.

`slow` and `rest` are interval programs, `rest` for the other inputs of that mode: `Mathri.F32.outerFn` in front of
`slow`, which gives the ends of the tiny and the huge `x` without a branch between them. Where the test fails,
about one input in `2^23` besides the exact values, `slow` is a cold call, scalar in the SPMD versions. The other
modes run an interval program `dir` (`fastInFn_spec`).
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

/-- The constants of the range `T ≤ |x|`, `-N < x < P`: the words of `T`, `P` and `N`. -/
structure InRange where
  T : ℕ
  P : ℕ
  N : ℕ

/-- The test of the range: one of the word of `|x|`, against a length by the sign of `x`. -/
def InRange.mag (r : InRange) (x : Binary32) : Prop :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - BitVec.ofNat 32 r.T).toNat <
    BitVec.toNat (if (0x7fffffff#32).toNat < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat then
      BitVec.ofNat 32 (r.N - r.T) else BitVec.ofNat 32 (r.P - r.T))

instance (r : InRange) (x : Binary32) : Decidable (r.mag x) := by unfold InRange.mag; infer_instance

/-- The model in round-to-nearest, with the ends by FMA or without. -/
def fastInF (fma : Bool) (r : InRange) (K : Binary32 → Binary64) (slow rest : Binary32 → Binary32 × Binary32)
    (x : Binary32) : Binary32 × Binary32 :=
  if r.mag x then nbrSelC (nbrEnds fma (K x)) (slow x) else rest x

/-- The program; the kernel `ker` in the context `[ux, x]`. -/
def fastInFn (fma : Bool) (r : InRange) (ker : Exp [.u32, .f32] .f64) (slow rest dir : Fn1I) (slowName restName name : String) :
    Fn1I :=
  ⟨name, .ite .isRn
    (.note (.rem "Round to nearest: the ends around the kernel's y, for x in") <|
      .note (.rem "the range of the first test, |x| not tiny.") <|
      .let_ "ux" (.bits (v# 0))
      (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 r.T)))
          (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (.word (BitVec.ofNat 32 (r.N - r.T)))
            (.word (BitVec.ofNat 32 (r.P - r.T))))) true)
        -- y: [y, ux, x]
        (.let_ "y" ker (nbrEndsIR fma .zero (slow.cold slowName (v# 4))))
        (.call (ps := [.f32]) (params := ["x"]) restName .hot rest.body (.tcons (v# 1) .tnil))))
    dir.body⟩

-- The linter misses that `rfl` closes the goals `simp_all` leaves.
set_option linter.unusedTactic false in
private theorem evalM_nearest' (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (ρ : Env Γ) : e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

theorem fastInFn_run (fma : Bool) (r : InRange) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = K x) (slow rest dir : Fn1I) (slowName restName name : String) (x : Binary32) :
    (fastInFn fma r ker slow rest dir slowName restName name).run x = fastInF fma r K slow.run rest.run x := by
  have hK' := fun ux x => (evalM_nearest' _ ker (.cons ux (.cons x .nil))).symm.trans (hK ux x)
  unfold fastInFn fastInF InRange.mag Fn1I.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, ite_true]
  by_cases h : r.mag x <;> unfold InRange.mag at h
  · rw [ite_eq_left h, ite_eq_left h, nbrEndsIR_eval (z := slow.run x) _ _ _ (fun a b => rfl)]
    simp only [Env.get, hK']
    rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- In the other modes the program is `dir`. -/
theorem fastInFn_runM (fma : Bool) (r : InRange) (ker : Exp [.u32, .f32] .f64) (slow rest dir : Fn1I)
    (slowName restName name : String) {m : Mode} (hm : m ≠ .nearest) :
    (fastInFn fma r ker slow rest dir slowName restName name).runM m = dir.runM m := by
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

/-- The words of the constants are normal numbers, with the values `T`, `P` and `N`. -/
structure InRange.OK (r : InRange) (T P N : ℚ) : Prop where
  T : F32.wordAbs32 r.T = T
  P : F32.wordAbs32 r.P = P
  N : F32.wordAbs32 r.N = N
  hT : 2 ^ 23 ≤ r.T
  hP : r.T < r.P ∧ r.P < 0x7f800000
  hN : r.T < r.N ∧ r.N < 0x7f800000

/-- What the test says of the value, for any `x`. -/
theorem InRange.mag_spec {r : InRange} {T P N : ℚ} (h : r.OK T P N) {x : Binary32} (hx : r.mag x) :
    F32.Fin32 x ∧ T ≤ |F32.val x| ∧ -N < F32.val x ∧ F32.val x < P := by
  obtain ⟨p1, p2⟩ := h.hP
  obtain ⟨n1, n2⟩ := h.hN
  have t1 := h.hT
  have hw := F32.bits32_lt x
  have hu : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  have h7 : (0x7fffffff#32).toNat = 2 ^ 31 - 1 := rfl
  have key : r.T ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < r.N) ∧
      (ExecFloat.Binary.toNatBits x < 2 ^ 31 → ExecFloat.Binary.toNatBits x % 2 ^ 31 < r.P) := by
    unfold InRange.mag at hx
    rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw, hu, h7, BitVec.toNat_ofNat] at hx
    split_ifs at hx with hs <;> rw [BitVec.toNat_ofNat] at hx <;> refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega
  obtain ⟨k1, k2, k3⟩ := key
  have fx : F32.Fin32 x := F32.fin_of_magword (by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hs | hs
    · exact (k3 hs).trans p2
    · exact (k2 hs).trans n2)
  obtain ⟨-, b, d⟩ := F32.word_cmp32 fx t1
  have hTl : (T : ℝ) ≤ |F32.val x| := by
    rw [← h.T]
    rcases k1.eq_or_lt with h | h
    · exact (b h.symm).ge
    · exact (d h).le
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x fx
  have hT0 : 0 < (T : ℝ) := by rw [← h.T]; unfold F32.wordAbs32; positivity
  have pos {W : ℕ} (hW : r.T < W) : 0 < F32.wordAbs32 W := by unfold F32.wordAbs32; positivity
  refine ⟨fx, hTl, ?_⟩
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hs | hs
  · have h1 := (F32.word_cmp32 fx (t1.trans p1.le)).1 (k3 hs)
    have h2 := s1 hs
    have h3 := pos n1
    rw [h.N] at h3
    rw [h.P, abs_of_nonneg h2] at h1
    exact ⟨by linarith only [h2, h3], h1⟩
  · have h1 := (F32.word_cmp32 fx (t1.trans n1.le)).1 (k2 hs)
    have h2 := s2 hs
    have h3 := pos p1
    rw [h.P] at h3
    rw [h.N, abs_of_nonpos h2] at h1
    exact ⟨by linarith only [h1], by linarith only [h2, h3]⟩

/-- **The program in every mode**: strict enclosures of `Y x` if `rest` gives them to nearest and `dir` in the
other modes, for a kernel within `15·2^-52·y` of `Y x` in the range. -/
theorem fastInFn_spec (fma : Bool) {r : InRange} {T P N : ℚ} (hr : r.OK T P N) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64} (hK : ∀ ux x, ker.evalM .nearest
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    {slow rest dir : Fn1I} {Y : Binary32 → ℝ}
    (hin : ∀ x, F32.Fin32 x → F32.EnclX (slow.run x).1 (slow.run x).2 (Y x))
    (hrest : ∀ x, F32.Fin32 x → F32.EnclX (rest.run x).1 (rest.run x).2 (Y x))
    (hdir : ∀ m x, F32.Fin32 x → F32.EnclX (dir.runM m x).1 (dir.runM m x).2 (Y x))
    (hfast : ∀ x : Binary32, F32.Fin32 x → T ≤ |F32.val x| → -N < F32.val x ∧ F32.val x < P →
      Fin64 (K x) ∧ (2 : ℝ) ^ (-149 : ℤ) ≤ val (K x) ∧
        val (K x) ≤ (1 - 1 / 2 ^ 20) * 2 ^ (128 : ℤ) ∧ |val (K x) - Y x| ≤ 15 / 2 ^ 52 * val (K x))
    (slowName restName name : String) (m : Mode) :
    (∀ x, F32.Fin32 x → F32.EnclX ((fastInFn fma r ker slow rest dir slowName restName name).runM m x).1
      ((fastInFn fma r ker slow rest dir slowName restName name).runM m x).2 (Y x)) ∧
    (∀ x, ¬ F32.Fin32 x → (fastInFn fma r ker slow rest dir slowName restName name).runM m x =
      if m = .nearest then rest.run x else dir.runM m x) := by
  by_cases hm : m = .nearest
  · subst hm
    rw [Fn1I.runM_nearest]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [fastInFn_run fma r hK]
      unfold fastInF
      split_ifs with h
      · obtain ⟨-, hT, hR⟩ := r.mag_spec hr h
        obtain ⟨fy, y1, y2, hV⟩ := hfast x hx hT hR
        exact nbrSelC_enclX (nbrEnds_enclX fma fy y1 y2 hV le_rfl) (hin x hx)
      · exact hrest x hx
    · rw [fastInFn_run fma r hK, ite_eq_left rfl]
      unfold fastInF
      rw [ite_eq_right (fun h => hx (r.mag_spec hr h).1)]
  · rw [fastInFn_runM fma r ker slow rest dir slowName restName name hm]
    exact ⟨fun x hx => hdir m x hx, fun x _ => by rw [ite_eq_right hm]⟩

end Mathri.FastM
