/-
The scalar tiers of `atanpif` on the rows of `atanpif_cr` cut short (`Mathri.Atanpi.Trunc`):

    if 2^-5 ≤ |x| < 4:  rnd(kerN with the sign of x)
    else rest(x)

`trSpec`: within `2^p` ulp, for `rest` within `2^p` ulp and a kernel within `N/2^M` relatively.
-/
module

public import Mathri.Atanpi.F32.Trunc
public import Mathri.Atanpi.Spec
public import Mathri.Atan.F32.CR.Row.Spec
public import Mathri.IR.Cold
import Mathri.Atanpi.F32.CR.Spec
import Mathri.Atanpi.F32.IN.Row
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.Promise
import Mathri.F32.EFT
import Mathri.F32.LastRnd
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atanpi.Trunc

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.Atan.Row (withSign word64 rowOK)

/-- The model around a kernel. -/
def trF (K : BitVec 32 → BitVec 64 → Binary64) (rest : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let aw := wordOf x &&& 0x7fffffff#32
  if (aw - 0x3d000000#32).toNat < (0x03800000#32).toNat then
    rndF (withSign (word64 (extF x)) (K aw (word64 (extF x))))
  else rest x

/-- The program around a kernel on `[w, aw, x]`. -/
def trIR (P : Exp [.u64, .u32, .f32] .f64) (rest : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .let_ (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3d000000#32)) (.word 0x03800000#32)) true)
    (.let_ (.bits64 (.ext (v# 1)))
    (.let_ P
    (.rnd (.ofBits64 (.or (.bits64 (v# 0)) (.and (v# 1) (.word 0x8000000000000000#64)))))))
    (rest.cold cold (v# 1)))

theorem trIR_run {P : Exp [.u64, .u32, .f32] .f64} {K : BitVec 32 → BitVec 64 → Binary64} (rest : Fn1)
    (cold name : String) (hP : ∀ (aw : BitVec 32) (w : BitVec 64) (x : Binary32),
      ((aw >>> 19) - 1952#32).toNat < 112 →
      P.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw (.cons x .nil))) = K aw w)
    (x : Binary32) : (⟨name, trIR P rest cold⟩ : Fn1).run x = trF K rest.run x := by
  unfold trIR Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  unfold trF
  dsimp only
  change (if ((wordOf x &&& 0x7fffffff#32) - 0x3d000000#32).toNat < (0x03800000#32).toNat then _
    else _) = _
  split_ifs with h
  · rw [hP]
    · rfl
    · generalize wordOf x &&& 0x7fffffff#32 = a at h ⊢
      bv_omega
  · rfl

/-- The last rounding: a binary64 within `ε` of `f`, relatively. -/
private theorem rnd_close {y : Binary64} {f ε : ℝ} {p : ℤ} (fy : Fin64 y) (h0 : 1 / 2 ^ 30 ≤ |f|)
    (h1 : |f| ≤ 4) (hy : |val y - f| ≤ ε * |f|)
    (hp : (p = 0 ∧ ε ≤ 1 / 2 ^ 25) ∨ (ε ≤ 1 ∧ ε + (1 + ε) / 2 ^ 24 + 1 / 2 ^ 100 ≤ 2 ^ p * (1 / 2 ^ 24))) :
    F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - f| ≤ 2 ^ p * F32.ulp f := by
  have t := abs_sub_abs_le_abs_sub (val y) f
  have hε1 : ε ≤ 1 := hp.elim (fun h => h.2.trans (by norm_num)) fun h => h.1
  have hf4 := mul_le_mul_of_nonneg_right hε1 (abs_nonneg f)
  have hy8 : |val y| ≤ 16777215 * 2 ^ (104 : ℤ) := by
    have : (8 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith only [this, t, hy, hf4, h1]
  rcases hp with ⟨rfl, hp⟩ | ⟨-, hp⟩
  · rw [zpow_zero, one_mul]
    refine F32.rndF_near.faithful fy hy8 (hy.trans ?_)
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg f)
  · obtain ⟨g, hr⟩ := F32.rndF_near fy (by rw [F32.posMax_eq]; exact hy8)
    refine ⟨g, ?_⟩
    have h2 := hr.trans (F32.round_err (val y))
    have hu : F32.u = 1 / 2 ^ 24 := by norm_num [F32.u]
    have hη : F32.η ≤ 1 / 2 ^ 100 * (1 / 2 ^ 30) := by norm_num [F32.η]
    rw [hu] at h2
    have h3 := abs_sub_le (F32.val (rndF y)) (val y) f
    have h4 := F32.ulp_ge f
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 ^ p)
    have h6 := mul_le_mul_of_nonneg_right hp (abs_nonneg f)
    rw [mul_assoc] at h6
    refine le_trans ?_ (h6.trans h5)
    linarith only [h2, h3, t, hy, h0, hη]

/-- **The tier.** -/
theorem trSpec {K : BitVec 32 → BitVec 64 → Binary64} {rest : Binary32 → Binary32} {p : ℤ} {ε : ℝ}
    (hp : (p = 0 ∧ ε ≤ 1 / 2 ^ 25) ∨
      (ε ≤ 1 / 2 ∧ ε + (1 + ε) / 2 ^ 24 + 1 / 2 ^ 100 ≤ 2 ^ p * (1 / 2 ^ 24)))
    (hK : ∀ {aw : BitVec 32}, 0x3d000000 ≤ aw.toNat → aw.toNat < 0x40800000 → ∀ {W : BitVec 64},
      W.toNat % 2 ^ 63 = Atan.Row.mag64 aw.toNat → Fin64 (K aw W) ∧
        |val (K aw W) - 1 / Real.pi * Real.arctan (Atan.Row.abs32 aw.toNat)| ≤
          ε * (1 / Real.pi * Real.arctan (Atan.Row.abs32 aw.toNat)))
    (hr : AtanpiSpec32 rest p) : AtanpiSpec32 (trF K rest) p := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hr
  have out : ∀ {x : Binary32}, ¬ (0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000) → trF K rest x = rest x := by
    intro x h
    unfold trF
    dsimp only
    rw [ite_eq_right fun hc => h (by have := (Atan.Row.range_iff _).1 hc; rwa [F32.ax_toNat] at this)]
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases h : 0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000
    · obtain ⟨-, hv, z0, z1⟩ := atanRow_size (κ := 1 / Real.pi)
        (one_div_le_one_div_of_le Real.pi_pos Real.pi_le_four)
        ((div_le_one Real.pi_pos).2 (by linarith only [Real.pi_gt_three])) h.1 h.2
      obtain ⟨-, hm, -⟩ := Atan.Row.word_ext hx rfl (by omega)
      have hW : (word64 (extF x)).toNat = ExecFloat.Binary.toNatBits (extF x) := by
        rw [word64, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 _)
      have ew : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat x
      obtain ⟨fy, hy⟩ := hK (aw := wordOf x &&& 0x7fffffff#32) (by rw [ew]; exact h.1) (by rw [ew]; exact h.2)
        (W := word64 (extF x)) (by rw [ew, hW]; exact hm)
      rw [ew, ← hv, one_div_mul_eq_div] at hy
      rw [one_div_mul_eq_div] at z0 z1
      have hε2 : ε ≤ 1 / 2 := hp.elim (fun h => h.2.trans (by norm_num)) fun h => h.1
      obtain ⟨fz, ez, hz⟩ := withSign_near (g := atanpiR) atanpiR_neg hε2 hx (by omega)
        (le_trans (by norm_num) z0) fy hy
      have e : trF K rest x = rndF (withSign (word64 (extF x)) (K (wordOf x &&& 0x7fffffff#32) (word64 (extF x)))) := by
        unfold trF
        dsimp only
        rw [ite_eq_left ((Atan.Row.range_iff _).2 (by rw [ew]; exact h))]
      rw [e]
      refine rnd_close fz ?_ ?_ hz (hp.imp id fun h => ⟨h.1.trans (by norm_num), h.2⟩)
      · rw [ez]; exact le_trans (by norm_num) z0
      · rw [ez]; exact z1.trans (by norm_num)
    · rw [out h]; exact s1 x hx
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [out (by omega)]; exact s2 x hx
  · rw [out (by decide)]; exact s3
  · rw [out (by decide)]; exact s4
  · rw [out (by have := F32.word_zero hx h0; omega)]; exact s5 x hx h0

/-- The program, for any kernel and `rest`: `rfl` would unfold given ones. -/
theorem trFn_spec {P : Exp [.u64, .u32, .f32] .f64} {K : BitVec 32 → BitVec 64 → Binary64} {rest : Fn1}
    (cold name : String) {p : ℤ} {ε : ℝ}
    (hP : ∀ (aw : BitVec 32) (w : BitVec 64) (x : Binary32), ((aw >>> 19) - 1952#32).toNat < 112 →
      P.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw (.cons x .nil))) = K aw w)
    (hp : (p = 0 ∧ ε ≤ 1 / 2 ^ 25) ∨
      (ε ≤ 1 / 2 ∧ ε + (1 + ε) / 2 ^ 24 + 1 / 2 ^ 100 ≤ 2 ^ p * (1 / 2 ^ 24)))
    (hK : ∀ {aw : BitVec 32}, 0x3d000000 ≤ aw.toNat → aw.toNat < 0x40800000 → ∀ {W : BitVec 64},
      W.toNat % 2 ^ 63 = Atan.Row.mag64 aw.toNat → Fin64 (K aw W) ∧
        |val (K aw W) - 1 / Real.pi * Real.arctan (Atan.Row.abs32 aw.toNat)| ≤
          ε * (1 / Real.pi * Real.arctan (Atan.Row.abs32 aw.toNat)))
    (h0 : 0 ≤ p) (hr : AtanpiSpec32 rest.run 0) : AtanpiSpec32 (⟨name, trIR P rest cold⟩ : Fn1).run p := by
  rw [show (⟨name, trIR P rest cold⟩ : Fn1).run = trF K rest.run from funext (trIR_run rest cold name hP)]
  exact trSpec hp hK ⟨fun x hx => F32.close_mono (hr.1 x hx) h0, hr.2⟩

end Mathri.Atanpi.Trunc
