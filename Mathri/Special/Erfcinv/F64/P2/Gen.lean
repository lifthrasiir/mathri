/-
`mathri_erfcinv_p2`: the binary64 `erfc⁻¹` within 4 ulp, with no axiom and no FMA (the same program
in both ladders), on the kernels of `erfinv` (`Mathri.Special.Erfinv.F64.Tail`): the tail of `x` below
`1/2`, the center of `1 - x` up to `3/2`, minus the tail of `2 - x` above; both differences are
exact.
-/
module

public import Mathri.Special.Erfinv.F64.Tail
public import Mathri.Special.Erfinv.F64.Shell
public import Mathri.Special.Erfcinv.Promise
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Erfcinv.F64.P2.Gen

open Mathri.IR Mathri.Special.Erfinv Mathri.F64 FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- The word of `2`. -/
def wTwo : ℕ := 0x4000000000000000

theorem cuts : Cuts 0x3fe0000000000000 0x3ff8000000000000 0x4000000000000000 (1 / 2) (3 / 2) 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by unfold wordAbs; norm_num,
    by unfold wordAbs; norm_num, by unfold wordAbs; norm_num⟩

def mid (x : Binary64) : Binary64 := cen (f64w wOne64 - x)
def up (x : Binary64) : Binary64 := -tail (f64w wTwo - x)

/-- The model. -/
def F : Binary64 → Binary64 := invF 0x3fe0000000000000 0x3ff8000000000000 0x4000000000000000
  0x7ff0000000000000 0xfff0000000000000 tail mid up

/-- `k - x` is exact for a binary64 `x ≥ 1/2` within `1/2` of the integer `k`. -/
theorem sub_ok {w k : ℕ} (hw : decodes w k = true) {x : Binary64}
    (fx : Fin64 x) (h0 : 1 / 2 ≤ val x) (hkx : |(k : ℝ) - val x| ≤ 1 / 2) :
    Fin64 (f64w w - x) ∧ val (f64w w - x) = k - val x := by
  obtain ⟨fk, vk⟩ := of_decodes hw
  have hf : Fin64 (f64w w - x) := sub_fin fk fx (by
    rw [vk]; push_cast
    have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    linarith only [hkx, this])
  have hg : OnGrid ((k : ℝ) - val x) := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) (-1) (by
      rw [abs_of_pos (by linarith only [h0])]; norm_num; exact h0)
    refine ⟨k * 2 ^ 53 - n, -53, ?_, ?_, by norm_num⟩
    · rw [hn]; push_cast; norm_num; ring
    · have h2 : |((k * 2 ^ 53 - n : ℤ) : ℝ)| < ((2 ^ 53 : ℤ) : ℝ) := by
        have e : ((k * 2 ^ 53 - n : ℤ) : ℝ) = (k - val x) * 2 ^ 53 := by rw [hn]; push_cast; norm_num; ring
        rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 53)]
        push_cast
        nlinarith only [hkx]
      rw [← Int.cast_abs] at h2
      exact Int.cast_lt.1 h2
  exact ⟨hf, by rw [sub_exact hf (by rw [vk]; push_cast; exact hg), vk]; push_cast; ring⟩

theorem F_close {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h2 : val x < 2) :
    Fin64 (F x) ∧ |val (F x) - erfcInv (val x)| ≤ 2 ^ (2 : ℤ) * ulp (erfcInv (val x)) := by
  refine invF_dom cuts fx h0 h2 (fun r => Fin64 r ∧ |val r - erfcInv (val x)| ≤
    2 ^ (2 : ℤ) * ulp (erfcInv (val x))) (fun h => ?_) (fun h h' => ?_) (fun h => ?_)
  · obtain ⟨f1, hy, -, e1⟩ := tail_err fx h0 h.le
    exact ⟨f1, close_tail (by rwa [abs_of_pos (by linarith only [hy] : 0 < erfcInv (val x))])⟩
  · obtain ⟨f1, v1⟩ := sub_ok (w := wOne64) (k := 1) (by decide +kernel) fx h
      (by push_cast; rw [abs_le]; constructor <;> linarith only [h, h'])
    push_cast at v1
    obtain ⟨f2, e2⟩ := cen_err f1 (by rw [v1, abs_le]; constructor <;> linarith only [h, h'])
    rw [v1] at e2
    exact ⟨f2, close_cen e2⟩
  · obtain ⟨f1, v1⟩ := sub_ok (w := wTwo) (k := 2) (by decide +kernel) fx
      (by linarith only [h]) (by push_cast; rw [abs_le]; constructor <;> linarith only [h, h2])
    push_cast at v1
    obtain ⟨f2, hy, -, e2⟩ := tail_err f1 (by rw [v1]; linarith only [h2]) (by rw [v1]; linarith only [h])
    have e : erfcInv (val (f64w wTwo - x)) = -erfcInv (val x) := by rw [v1, erfcInv_two_sub h0 h2]
    rw [e] at hy e2
    refine ⟨neg_fin f2, close_tail ?_⟩
    unfold up
    rw [val_neg f2, abs_of_neg (by linarith only [hy] : erfcInv (val x) < 0),
      show -val (tail (f64w wTwo - x)) - erfcInv (val x) =
        -(val (tail (f64w wTwo - x)) - -erfcInv (val x)) by ring, abs_neg]
    exact e2

theorem F_ends : ErfcinvEnds64 F := by
  obtain ⟨a, b, c, d, e, f⟩ := invF_ends (z := 0x7ff0000000000000) (o := 0xfff0000000000000)
    (tl := tail) (mid := mid) (tr := up) cuts
  refine ⟨fun x fx h => ?_, a, b, c, d, e, f⟩
  refine invF_dom cuts fx (by rw [h]; norm_num) (by rw [h]; norm_num)
    (fun r => r = ExecFloat.Binary.ofNatBits 0) (fun h' => ?_) (fun _ _ => ?_) (fun h' => ?_)
  · rw [h] at h'; norm_num at h'
  · -- `x` is the word of `1`
    have hx : x = f64w wOne64 := eq_one fx h
    rw [hx]; unfold mid
    have h0 : f64w wOne64 - f64w wOne64 = d64 0 := by
      apply Formats.BinaryInterchange.Configured.Family.toModel_injective; decide +kernel
    rw [h0]
    exact cen_zero (by decide +kernel) ((of_decodes (w := 0) (q := 0) (by decide +kernel)).2.trans (by norm_num))
  · rw [h] at h'; norm_num at h'

/-- The program's term. -/
def body : Exp [.f64] .f64 := invIR 0x3fe0000000000000 0x3ff8000000000000 0x4000000000000000
  0x7ff0000000000000 0xfff0000000000000 (tailIR Erfinv.F64.Data.T logIR (v# 1))
  (cenIR Erfinv.F64.Data.Z (.sub64 (.f64 wOne64) (v# 1)))
  (.neg64 (tailIR Erfinv.F64.Data.T logIR (.sub64 (.f64 wTwo) (v# 1))))

theorem run_eq (x : Binary64) : (⟨"mathri_erfcinv_p2", body⟩ : Fn1D).run x = F x :=
  invIR_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ => rfl)
    (fun _ _ => cenBody_eval Erfinv.F64.Data.Z _ _) (fun _ _ => rfl) x

/-- `mathri_erfcinv_p2`. -/
def p2 : CertifiedErfcinv where
  fn := ⟨"mathri_erfcinv_p2", body⟩
  p := 2
  theorem_ := "Mathri.Special.Erfcinv.F64.P2.Gen.p2"
  sound := by
    rw [show (⟨"mathri_erfcinv_p2", body⟩ : Fn1D).run = F from funext run_eq]
    exact ⟨fun _ fx h0 h2 => F_close fx h0 h2, F_ends⟩

end Mathri.Special.Erfcinv.F64.P2.Gen
