/-
The shell of the binary32 `gd`, `invgd` and `logcosh`: a binary64 kernel on `|x|`, rounded once.

    ux = bits(x),  ax = ux & 0x7fffffff
    ax < lim     rnd(K), with the sign of `x` for an odd function
    ax < lim2    the word `inf`, with the sign of `x` for an odd function
    otherwise    NaN

A kernel within `2^-25·F(|x|)` of `F(|x|)` gives a faithful result (`shF_fin`).
-/
module

public import Mathri.F32.LastRnd
public import Mathri.F32.Word
public import Mathri.F32.Directed
public import Mathri.F64.Mode
public import Mathri.IR
import Mathri.Sin.F32.P0.CW
import Mathri.F32.Sign
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.Gd

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf sgnOr)

/-- The parameters: the words `lim`, `lim2` and `inf`, and whether the function is odd. -/
structure Sh where
  lim : BitVec 32
  lim2 : BitVec 32
  inf : BitVec 32
  odd : Bool

/-- The bits of `x` that go to the result. -/
def Sh.mask (P : Sh) : BitVec 32 := if P.odd then 0x80000000#32 else 0#32

/-- `r` with the bits of `ux` in the mask. -/
def sgM (P : Sh) (r ux : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (r ^^^ (ux &&& P.mask)).toNat

/-- The model, around the kernel `k` on `x`. -/
noncomputable def shF (P : Sh) (k : Binary32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < P.lim.toNat then
    sgM P (wordOf (rndM .nearest (k x))) (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < P.lim2.toNat then sgM P P.inf (wordOf x)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The program, around the kernel `K` in the context `[ax, ux, x]`. -/
def shIR (P : Sh) (K : Exp [.u32, .u32, .f32] .f64) : Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0))
  (.let_ "" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word P.lim))
    (.ofBits (.xor (.bits (.rnd K)) (.and (v# 1) (.word P.mask))))
    (.ite (.ult (v# 0) (.word P.lim2))
      (.ofBits (.xor (.word P.inf) (.and (v# 1) (.word P.mask))))
      (.ofBits (.word 0x7fc00000#32)))))

/-- **The program is the model**, for a kernel program that computes `k`. -/
theorem shIR_run (P : Sh) {K : Exp [.u32, .u32, .f32] .f64} {k : Binary32 → Binary64}
    (hK : ∀ x : Binary32, K.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons (wordOf x) (.cons x .nil))) = k x)
    (name : String) (x : Binary32) : (⟨name, shIR P K⟩ : Fn1).run x = shF P k x := by
  rw [← Fn1.runM_nearest]
  unfold Fn1.runM shIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = wordOf x from rfl, hK x]
  rfl

private theorem sgM_eq (P : Sh) (x r : Binary32) :
    sgM P (wordOf r) (wordOf x) =
      if P.odd = true ∧ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 then -r else r := by
  unfold sgM Sh.mask
  cases h : P.odd
  · simp only [Bool.false_eq_true, ite_false, false_and, BitVec.and_zero, BitVec.xor_zero]
    rw [show (wordOf r).toNat = ExecFloat.Binary.toNatBits r from by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt r)],
      ExecFloat.Binary.ofNatBits_toNatBits]
  · have := F32.sgnOr_eq x r
    unfold sgnOr at this
    simp only [ite_true, true_and]
    rw [this]
    split_ifs <;> rfl

/-- **Below `lim`**: faithful, when the kernel is within `2^-25·F(|x|)` of `F(|x|) ≥ 0`. -/
theorem shF_fin (P : Sh) {F : ℝ → ℝ} (hF : ∀ t, F (-t) = if P.odd then -F t else F t)
    {k : Binary32 → Binary64} {x : Binary32} (hx : F32.Fin32 x)
    (hl : (wordOf x &&& 0x7fffffff#32).toNat < P.lim.toNat) (kf : Fin64 (k x))
    (hF0 : 0 ≤ F |F32.val x|) (hr : |val (k x)| ≤ F32.maxR)
    (hb : |val (k x) - F (|F32.val x|)| ≤ 1 / 2 ^ 25 * F |F32.val x|) :
    F32.Fin32 (shF P k x) ∧
      |F32.val (shF P k x) - F (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (F (F32.val x)) := by
  rw [F32.maxR, F32.posMax_eq] at hr
  have hnear : F32.NearLast (rndM .nearest) := F32.rndF_near
  obtain ⟨f, e⟩ := hnear.faithful kf hr (F := F |F32.val x|) (by
    rw [abs_of_nonneg hF0, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]; exact hb)
  obtain ⟨s0, s1, -, -⟩ := F32.val_word_sign x hx
  unfold shF
  rw [ite_eq_left hl, sgM_eq, zpow_zero, one_mul]
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · rw [ite_eq_right (fun c => c.2 h)]
    rw [abs_of_nonneg (s0 h)] at e
    exact ⟨f, e⟩
  · have hv : F32.val x = -|F32.val x| := by rw [abs_of_nonpos (s1 (by omega)), neg_neg]
    rw [hv, hF]
    cases ho : P.odd
    · simp only [Bool.false_eq_true, false_and, ite_false]
      exact ⟨f, e⟩
    · rw [ite_eq_left ⟨rfl, h⟩]
      simp only [ite_true]
      refine ⟨F32.neg_fin f, ?_⟩
      rw [F32.val_neg f, Mathri.Sin.ulp_neg, show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring,
        abs_neg]
      exact e

/-- A kernel near a value below `2^100` is in the range. -/
theorem small_max {y F : ℝ} (hF0 : 0 ≤ F) (hF : F ≤ 2 ^ 100) (h : |y - F| ≤ 1 / 2 ^ 25 * F) :
    |y| ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  norm_num at h1 h2 hF ⊢
  exact abs_le.2 ⟨by linarith only [h1, hF0, hF], by linarith only [h2, hF0, hF]⟩

/-- A NaN input. -/
theorem shF_nan (P : Sh) (h1 : P.lim.toNat ≤ 0x7f800001) (h2 : P.lim2.toNat ≤ 0x7f800001)
    (k : Binary32 → Binary64) {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (shF P k x) = true := by
  have := F32.nan_ax hx
  rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at this
  unfold shF
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  decide

/-- The two zeros. -/
theorem zero_cases {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
  obtain ⟨-, -, hnz, -⟩ := F32.val_word_sign x hx
  have h : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by by_contra h; exact hnz h h0
  have hw := F32.bits32_lt x
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x]
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000)
    with e | e <;> rw [e]
  · exact .inl rfl
  · exact .inr rfl

end Mathri.Special.Gd
