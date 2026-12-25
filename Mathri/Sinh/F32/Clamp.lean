/-
`tanhf` from an odd kernel on a clamped argument, in binary32:

    ax = bits(x) & 0x7fffffff
    if ax < 0x7f800000                     -- x finite
      a  = |x|
      a' = a < Xc ? a : Xc
      y  = ker(a')                          -- ≈ tanh a'
      bits(x) < 2^31 ? y : -y
    else
      slow(x)                               -- ±∞, NaN

From `|ker(a) - tanh a| ≤ K·tanh a + 2^-148` on `0 ≤ a ≤ Xc` and `|ker(Xc) - tanh t| ≤
K·tanh t + 2^-148` on `t ≥ Xc`, the program is within `2^p` ulp of `tanh x` when
`K·2^24 + 2 ≤ 2^p` (`tcFull_tanh`).
-/
module

public import Mathri.Sinh.F32.P2.Fn
public import Mathri.Sinh.Spec
import Mathri.Sinh.F32.P2.KerSpec
public import Mathri.Atan.F32.Spec
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.Real.Tanh
import Mathri.Sinh.F32.P2.PolySpec

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F32 FloatLib.Floats

/-! ## The model and the program -/

/-- The fast path, on a finite `x`. -/
def tcFastF (ker : Binary32 → Binary32) (xc : Binary32) (x : Binary32) : Binary32 :=
  let a := ExecFloat.Binary.abs x
  let y := ker (if a < xc then a else xc)
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x80000000#32).toNat then y else -y

/-- The whole program: the fast path on finite `x`, `slow` on `±∞` and NaN. -/
def tcFullF (ker : Binary32 → Binary32) (xc : Binary32) (slow : Binary32 → Binary32)
    (x : Binary32) : Binary32 :=
  if (axW x).toNat < (0x7f800000#32).toNat then tcFastF ker xc x else slow x

/-- The program, the kernel `ker` on `a'` (variable 0, above `a` and `x`); `slow` is the cold C
function `sname`. -/
def tcIR (wXc : Nat) (ker : Exp [.f32, .f32, .f32] .f32) (slow : Exp [.f32] .f32)
    (sname : String) : Exp [.f32] .f32 :=
  .note (.rem "tanh: an odd kernel on |x| for finite x, else the slow path.") <|
  .ite (.ult axIR (.word 0x7f800000#32))
    -- a: [x]
    (.note (.rem "The result no longer changes beyond Xc: clamp the argument there.") <|
      .let_ "a" (.abs (v# 0))
    -- a': [a, x]
    (.let_ "ap" (.ite (.lt (v# 0) (.f32 wXc)) (v# 0) (.f32 wXc))
    -- y: [a', a, x]
    (.let_ "y" ker
    -- -y: [y, a', a, x]; both arms bound, for a select
    (.note (.rem "\nGive the result the sign of x.") <| .let_ "ny" (.neg (v# 0))
    -- [-y, y, a', a, x]
    (.ite (.ult (.bits (v# 4)) (.word 0x80000000#32)) (v# 1) (v# 0))))))
    (.note (.rem "\nInfinity or NaN.")
      (.call (ps := [.f32]) (params := ["x"]) sname .cold slow (.tcons (v# 0) .tnil)))

/-- The function an instance names. -/
def tcFn (wXc : Nat) (ker : Exp [.f32, .f32, .f32] .f32) (slow : Exp [.f32] .f32)
    (name sname : String) : Fn1 := ⟨name, tcIR wXc ker slow sname⟩

theorem tcFn_run {wXc : Nat} {ker : Exp [.f32, .f32, .f32] .f32} {kerF : Binary32 → Binary32}
    (hk : ∀ a b x : Binary32, ker.eval (.cons a (.cons b (.cons x .nil))) = kerF a)
    {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name sname : String) (x : Binary32) :
    (tcFn wXc ker slow name sname).run x =
      tcFullF kerF (ExecFloat.Binary.ofNatBits wXc) slowF x := by
  have h0 := hs x
  unfold Exp.eval at h0
  unfold tcFn Fn1.run Exp.eval tcIR tcFullF tcFastF axW
  simp only [axIR, Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases hc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hk' := hk (if ExecFloat.Binary.abs x < ExecFloat.Binary.ofNatBits wXc then
      ExecFloat.Binary.abs x else ExecFloat.Binary.ofNatBits wXc) (ExecFloat.Binary.abs x) x
    unfold Exp.eval at hk'
    simp only [hk']
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact h0

/-! ## Real facts -/

/-- `tanh` is monotone. -/
theorem tanh_mono {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [tanh_exp, tanh_exp]
  have ha := Real.exp_pos (-2 * a)
  have hb := Real.exp_pos (-2 * b)
  have hab : Real.exp (-2 * b) ≤ Real.exp (-2 * a) := Real.exp_le_exp.2 (by linarith only [h])
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hab, ha, hb]

theorem tanh_nonneg_clamp {a : ℝ} (h : 0 ≤ a) : 0 ≤ Real.tanh a := by
  have := tanh_mono h; rwa [Real.tanh_zero] at this

theorem tanh_pos' {a : ℝ} (h : 0 < a) : 0 < Real.tanh a := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 h) (Real.cosh_pos _)

/-! ## The promise -/

private theorem ulp_neg'' (v : ℝ) : ulp (-v) = ulp v := by
  unfold ulp FloatLib.Floats.Formats.BinaryInterchange.Model.ulpAt
  rw [← FloatLib.Floats.Formats.Flocq.ulp_abs, abs_neg, FloatLib.Floats.Formats.Flocq.ulp_abs]

/-- `K·|v| + 2^-148` is within `2^p` ulp of `v ≠ 0` when `K·2^24 + 2 ≤ 2^p`. -/
theorem to_ulpK {K e v : ℝ} {p : ℤ} (hK : 0 ≤ K) (hp : K * 2 ^ 24 + 2 ≤ 2 ^ p) (hv : v ≠ 0)
    (h : e ≤ K * |v| + 1 / 2 ^ 148) : e ≤ 2 ^ p * ulp v := by
  have h1 := ulp_ge v
  have h2 := ulp_ge_min' hv
  have e1 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  have e2 : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
  rw [e1] at h1; rw [e2] at h2
  have hu : 0 ≤ ulp v := le_trans (by positivity) h2
  have k1 : K * |v| ≤ K * 2 ^ 24 * ulp v := by
    have := mul_le_mul_of_nonneg_left h1 hK
    have e : K * (1 / 2 ^ 24 * |v|) = K * |v| / 2 ^ 24 := by ring
    rw [e, div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have k2 : (1 : ℝ) / 2 ^ 148 ≤ 2 * ulp v := by linarith only [h2]
  have k3 : (K * 2 ^ 24 + 2) * ulp v ≤ 2 ^ p * ulp v := mul_le_mul_of_nonneg_right hp hu
  linarith only [h, k1, k2, k3]

/-- **`tanh` from a clamped kernel.** -/
theorem tcFull_tanh {ker : Binary32 → Binary32} {xc : Binary32} {slow : Binary32 → Binary32}
    {K : ℝ} {p : ℤ} (hs : TanhSpec32 slow 0) (hxc : Fin32 xc) (hK : 0 ≤ K)
    (hp : K * 2 ^ 24 + 2 ≤ 2 ^ p)
    (hk : ∀ a : Binary32, Fin32 a → 0 ≤ val a → val a < val xc →
      Fin32 (ker a) ∧ |val (ker a) - Real.tanh (val a)| ≤ K * Real.tanh (val a) + 1 / 2 ^ 148)
    (ht : Fin32 (ker xc) ∧ ∀ t : ℝ, val xc ≤ t →
      |val (ker xc) - Real.tanh t| ≤ K * Real.tanh t + 1 / 2 ^ 148)
    (hz : Mathri.Atan.ZeroOK (tcFastF ker xc) = true) :
    TanhSpec32 (tcFullF ker xc slow) p := by
  obtain ⟨-, hi, hni, hnan, -⟩ := hs
  have hfinw : ∀ x : Binary32, (axW x).toNat < (0x7f800000#32).toNat → Fin32 x := by
    intro x h
    have hw := bits32_lt x
    have e : (axW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := word_abs_toNat _ hw
    have hW : (0x7f800000#32).toNat = 0x7f800000 := rfl
    exact (fin_iff_word x).2 (by rw [e, hW] at h; omega)
  have hfinw' : ∀ x : Binary32, Fin32 x → (axW x).toNat < (0x7f800000#32).toNat := by
    intro x hx
    have hw := bits32_lt x
    have e : (axW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := word_abs_toNat _ hw
    have hW : (0x7f800000#32).toNat = 0x7f800000 := rfl
    have := (fin_iff_word x).1 hx
    rw [e, hW]; omega
  have hzero := Mathri.Atan.zeros_of_ok hz
  refine ⟨fun x hx => ?_, ?_, ?_, fun x h => ?_, fun x hx h0 => ?_⟩
  · unfold tcFullF
    rw [ite_eq_left (hfinw' x hx)]
    by_cases hx0 : val x = 0
    · rw [hzero x hx hx0, hx0, Real.tanh_zero, sub_self, abs_zero]
      exact ⟨hx, mul_nonneg (by positivity) (le_trans (by positivity) (ulp_ge _))⟩
    unfold tcFastF
    dsimp only
    -- `tanh |x|`
    have hax : Fin32 (ExecFloat.Binary.abs x) := abs_fin hx
    have hav : val (ExecFloat.Binary.abs x) = |val x| := val_abs hx
    set A := |val x| with hAd
    have hA0 : 0 < A := abs_pos.2 hx0
    have hT0 : 0 < Real.tanh A := tanh_pos' hA0
    obtain ⟨fY, eY⟩ : Fin32 (ker (if ExecFloat.Binary.abs x < xc then ExecFloat.Binary.abs x
        else xc)) ∧ |val (ker (if ExecFloat.Binary.abs x < xc then ExecFloat.Binary.abs x
        else xc)) - Real.tanh A| ≤ K * Real.tanh A + 1 / 2 ^ 148 := by
      by_cases hlt : ExecFloat.Binary.abs x < xc
      · rw [ite_eq_left hlt]
        have hlt' := (lt_iff hax hxc).1 hlt
        rw [hav] at hlt'
        have := hk _ hax (by rw [hav]; exact hA0.le) (by rw [hav]; exact hlt')
        rwa [hav] at this
      · rw [ite_eq_right hlt]
        have hge : val xc ≤ A := by
          have := (lt_iff hax hxc).not.1 hlt
          rw [hav] at this; exact not_lt.1 this
        exact ⟨ht.1, ht.2 A hge⟩
    generalize ker (if ExecFloat.Binary.abs x < xc then ExecFloat.Binary.abs x else xc) = y
      at fY eY
    have hv := val_sign hx
    split_ifs with hsg
    · have hb : ¬ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
        rw [BitVec.toNat_ofNat] at hsg
        have := bits32_lt x
        rw [Nat.mod_eq_of_lt this] at hsg
        exact not_le.2 hsg
      rw [ite_eq_right hb, one_mul] at hv
      have et : Real.tanh (val x) = Real.tanh A := congrArg _ hv
      rw [et]
      refine ⟨fY, to_ulpK hK hp hT0.ne' ?_⟩
      rw [abs_of_pos hT0]; exact eY
    · have hb : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
        rw [BitVec.toNat_ofNat] at hsg
        have := bits32_lt x
        rw [Nat.mod_eq_of_lt this] at hsg
        exact not_lt.1 hsg
      rw [ite_eq_left hb, neg_one_mul] at hv
      have et : Real.tanh (val x) = -Real.tanh A :=
        (congrArg Real.tanh hv).trans (Real.tanh_neg _)
      refine ⟨neg_fin fY, ?_⟩
      rw [val_neg fY, et, ulp_neg'',
        show -val y - -Real.tanh A = -(val y - Real.tanh A) by ring, abs_neg]
      refine to_ulpK hK hp hT0.ne' ?_
      rw [abs_of_pos hT0]; exact eY
  · unfold tcFullF; rw [ite_eq_right (by decide)]; exact hi
  · unfold tcFullF; rw [ite_eq_right (by decide)]; exact hni
  · have hc : ¬ (axW x).toNat < (0x7f800000#32).toNat := fun hc => nan_not_fin h (hfinw x hc)
    unfold tcFullF; rw [ite_eq_right hc]; exact hnan x h
  · unfold tcFullF; rw [ite_eq_left (hfinw' x hx)]; exact hzero x hx h0

end Mathri.Sinh
