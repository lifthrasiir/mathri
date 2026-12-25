/-
`mathri_rsqrtf_p2` on `2^-125 ≤ x < 2^125`: `√x·(1/x)` in binary32, the root and the division side by side,
where `1/√x` waits for the root before it divides. Three roundings leave it within `3.5·2^-24/√x`
(`Mathri.Rsqrt.side_err`), below 4 ulp. Elsewhere `slow`, a whole program within 4 ulp, called cold.
-/
module

public import Mathri.Rsqrt.Spec
public import Mathri.Rsqrt.F32.Ops
public import Mathri.IR.Cold
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F32.EFT
import Mathri.F32.Tight
import Mathri.Rsqrt.Chain

@[expose] public section

namespace Mathri.Rsqrt.F32.P2

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word test of the range `[2^-125, 2^125)`. -/
def sideRange (x : Binary32) : Prop :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 0x01000000#32).toNat < (0x7d000000#32).toNat

instance (x : Binary32) : Decidable (sideRange x) := inferInstanceAs (Decidable (_ < _))

/-- `1/x`. -/
def sideT (x : Binary32) : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000 / x

/-- The model. -/
def sideF (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if sideRange x then ExecFloat.Binary.sqrt x * sideT x else slow x

/-- The program. -/
def sideFn (slow : Fn1) (slowName name : String) : Fn1 := ⟨name,
  .ite (.expect (.ult (.isub (.bits (v# 0)) (.word 0x01000000#32)) (.word 0x7d000000#32)) true)
    (.mul (.sqrt (v# 0)) (.div (.f32 0x3f800000) (v# 0)))
    (slow.cold slowName (v# 0))⟩

theorem sideFn_run (slow : Fn1) (slowName name : String) (x : Binary32) :
    (sideFn slow slowName name).run x = sideF slow.run x := by
  unfold sideFn sideF Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

private theorem sideRange_spec {x : Binary32} (h : sideRange x) :
    Fin32 x ∧ (2 : ℝ) ^ (-125 : ℤ) ≤ val x ∧ val x ≤ 2 ^ (125 : ℤ) := by
  have hw := bits32_lt x
  unfold sideRange at h
  rw [BitVec.toNat_sub, show (0x01000000#32).toNat = 2 * 2 ^ 23 from rfl,
    show (0x7d000000#32).toNat = 250 * 2 ^ 23 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at h
  set n := ExecFloat.Binary.toNatBits x with hn
  have n1 : 2 * 2 ^ 23 ≤ n ∧ n < 252 * 2 ^ 23 := by omega
  have fx : Fin32 x := (fin_iff_word _).2 (by omega)
  have h0 := (val_word_sign _ fx).1 (by omega)
  have hc := word_cmp32 fx (c := 2 * 2 ^ 23) (by norm_num)
  have hc2 := word_cmp32 fx (c := 252 * 2 ^ 23) (by norm_num)
  rw [abs_of_nonneg h0, ← hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 31)] at hc hc2
  have w1 : wordAbs32 (2 * 2 ^ 23) = 2 ^ (-125 : ℤ) := by unfold wordAbs32; norm_num
  have w2 : wordAbs32 (252 * 2 ^ 23) = 2 ^ (125 : ℤ) := by unfold wordAbs32; norm_num
  refine ⟨fx, ?_, by rw [← w2]; exact (hc2.1 n1.2).le⟩
  rw [← w1]
  rcases n1.1.eq_or_lt with e | e
  · exact (hc.2.1 e.symm).ge
  · exact (hc.2.2 e).le

/-- **The kernel** is within 4 ulp on the range. -/
private theorem side_ker {x : Binary32} (h : sideRange x) :
    Fin32 (ExecFloat.Binary.sqrt x * sideT x) ∧
      |val (ExecFloat.Binary.sqrt x * sideT x) - rsqrtR (val x)| ≤
        2 ^ (2 : ℤ) * ulp (rsqrtR (val x)) := by
  obtain ⟨fx, x1, x2⟩ := sideRange_spec h
  have hx0 : 0 < val x := (two_zpow_pos _).trans_le x1
  have ha0 : 0 < Real.sqrt (val x) := Real.sqrt_pos.2 hx0
  have haa : Real.sqrt (val x) * Real.sqrt (val x) = val x := Real.mul_self_sqrt hx0.le
  have a1 : (2 : ℝ) ^ (-63 : ℤ) ≤ Real.sqrt (val x) := Real.le_sqrt_of_sq_le
    (le_trans (le_of_eq (by norm_num : ((2 : ℝ) ^ (-63 : ℤ)) ^ 2 = 2 ^ (-126 : ℤ)))
      ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans x1))
  have a2 : Real.sqrt (val x) ≤ 2 ^ (63 : ℤ) := by
    rw [Real.sqrt_le_left (two_zpow_pos _).le]
    exact (x2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))).trans
      (le_of_eq (by norm_num : (2 : ℝ) ^ (126 : ℤ) = (2 ^ (63 : ℤ)) ^ 2))
  -- the bounds of `1/a²` and `1/a`
  have i1 : (2 : ℝ) ^ (-125 : ℤ) ≤ 1 / val x := by
    rw [le_div_iff₀ hx0]
    have := mul_le_mul_of_nonneg_left x2 (two_zpow_pos (-125)).le
    exact this.trans (le_of_eq (by norm_num))
  have i2 : 1 / val x ≤ 2 ^ (125 : ℤ) := by
    rw [div_le_iff₀ hx0]
    have := mul_le_mul_of_nonneg_left x1 (two_zpow_pos 125).le
    exact le_trans (le_of_eq (by norm_num)) this
  have i3 : (2 : ℝ) ^ (-63 : ℤ) ≤ 1 / Real.sqrt (val x) := by
    rw [le_div_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left a2 (two_zpow_pos (-63)).le
    exact this.trans (le_of_eq (by norm_num))
  have i4 : 1 / Real.sqrt (val x) ≤ 2 ^ (63 : ℤ) := by
    rw [div_le_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left a1 (two_zpow_pos 63).le
    exact le_trans (le_of_eq (by norm_num)) this
  -- a relative error in the normal range
  have rel : ∀ {z : ℝ}, (2 : ℝ) ^ (-125 : ℤ) ≤ |z| →
      |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 24 * |z| + 0 := fun {z} hz => by
    rw [add_zero]
    exact (rn_tight hz).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have fs := sqrt_fin fx hx0.le
  have es := rel (z := Real.sqrt (val x)) (by
    rw [abs_of_pos ha0]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans a1)
  rw [← sqrt_val fx hx0.le, abs_of_pos ha0] at es
  obtain ⟨f1, v1⟩ := of_decodes (show decodes 0x3f800000 1 = true by decide +kernel)
  have v1' : val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 := v1.trans (by norm_num)
  have hi0 : 0 < 1 / val x := one_div_pos.2 hx0
  obtain ⟨ft, vt⟩ := div_val f1 fx hx0.ne' (by
    rw [v1', abs_of_pos hi0]
    exact i2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have et := rel (z := 1 / val x) (by rwa [abs_of_pos hi0])
  rw [v1'] at vt
  rw [← vt, abs_of_pos hi0] at et
  change Fin32 (sideT x) at ft
  change |val (sideT x) - _| ≤ _ at et
  rw [← haa] at et
  set a := Real.sqrt (val x)
  -- the product
  have hb0 : 0 < 1 / (a * a) := one_div_pos.2 (mul_pos ha0 ha0)
  have hc0 : 0 < 1 / a := one_div_pos.2 ha0
  have e : a * (1 / (a * a)) = 1 / a := by field_simp
  have es' := abs_le.1 es
  have et' := abs_le.1 et
  have s0 : a * (999 / 1000) ≤ val (ExecFloat.Binary.sqrt x) := by linarith only [es'.1, ha0]
  have s1 : val (ExecFloat.Binary.sqrt x) ≤ a * (1001 / 1000) := by linarith only [es'.2, ha0]
  have t0 : 1 / (a * a) * (999 / 1000) ≤ val (sideT x) := by
    generalize 1 / (a * a) = b at *
    linarith only [et'.1, hb0]
  have t1 : val (sideT x) ≤ 1 / (a * a) * (1001 / 1000) := by
    generalize 1 / (a * a) = b at *
    linarith only [et'.2, hb0]
  have hs0 : 0 < val (ExecFloat.Binary.sqrt x) := lt_of_lt_of_le (by linarith only [ha0]) s0
  have ht0 : 0 < val (sideT x) := lt_of_lt_of_le (mul_pos hb0 (by norm_num)) t0
  have p0 := mul_le_mul s0 t0 (mul_pos hb0 (by norm_num)).le hs0.le
  have p1 := mul_le_mul s1 t1 ht0.le (by linarith only [ha0])
  rw [show a * (999 / 1000) * (1 / (a * a) * (999 / 1000)) =
    998001 / 1000000 * (a * (1 / (a * a))) by ring, e] at p0
  rw [show a * (1001 / 1000) * (1 / (a * a) * (1001 / 1000)) =
    1002001 / 1000000 * (a * (1 / (a * a))) by ring, e] at p1
  have hst := mul_pos hs0 ht0
  have fp : Fin32 (ExecFloat.Binary.sqrt x * sideT x) := mul_fin fs ft (by
    rw [abs_of_pos hst]
    have k : (2 : ℝ) ^ (63 : ℤ) * 2 ≤ 2 ^ (127 : ℤ) := by norm_num
    generalize 1 / a = c at *
    linarith only [p1, i4, k, hc0])
  have ep := rel (z := val (ExecFloat.Binary.sqrt x) * val (sideT x)) (by
    rw [abs_of_pos hst]
    have k : (2 : ℝ) ^ (-125 : ℤ) * 2 ≤ 2 ^ (-63 : ℤ) := by norm_num
    generalize 1 / a = c at *
    linarith only [p0, i3, k, hc0])
  rw [← mul_val fp] at ep
  have key := Mathri.Rsqrt.side_err (u := 1 / 2 ^ 24) (η := 0) (by norm_num) (by norm_num) ha0
    (by positivity) (by positivity) (by positivity) es et ep
  refine ⟨fp, ?_⟩
  have hr : rsqrtR (val x) = 1 / a := by rw [rsqrtR, one_div]
  have hu := ulp_ge (rsqrtR (val x))
  rw [hr] at hu ⊢
  rw [abs_of_pos hc0, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  generalize 1 / a = c at *
  linarith only [key, hu, hc0]

/-- **The program is within 4 ulp**, given a slow path that is. -/
theorem sideFn_spec {slow : Fn1} (hS : RsqrtSpec32 slow.run 2) (slowName name : String) :
    RsqrtSpec32 (sideFn slow slowName name).run 2 := by
  rw [show (sideFn slow slowName name).run = sideF slow.run from
    funext (sideFn_run slow slowName name)]
  obtain ⟨hin, e1, e2, e3, e4, e5, e6⟩ := hS
  have hp : ∀ {x : Binary32}, sideRange x → Fin32 x ∧ 0 < val x := fun h =>
    ⟨(sideRange_spec h).1, (two_zpow_pos _).trans_le (sideRange_spec h).2.1⟩
  have hslow : ∀ {x : Binary32}, ¬ sideRange x → sideF slow.run x = slow.run x := fun h => by
    unfold sideF; rw [ite_eq_right h]
  refine ⟨fun x hx hpos => ?_, ?_, ?_, ?_, fun x hx hneg => ?_, ?_, fun x hx => ?_⟩
  · unfold sideF
    split_ifs with h
    · exact side_ker h
    · exact hin x hx hpos
  · rw [hslow (by decide)]; exact e1
  · rw [hslow (by decide)]; exact e2
  · rw [hslow (by decide)]; exact e3
  · rw [hslow (fun h => absurd (hp h).2 (not_lt.2 hneg.le))]; exact e4 x hx hneg
  · rw [hslow (by decide)]; exact e5
  · rw [hslow (fun h => ?_)]
    · exact e6 x hx
    · have h1 := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (h1.symm.trans (hp h).1)

end Mathri.Rsqrt.F32.P2
