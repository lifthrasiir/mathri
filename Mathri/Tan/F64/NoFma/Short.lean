/-
The binary64 `tan` on the shell of the `pN` programs without FMA (`Mathri.Sin.F64.NoFma.Short`): one
quotient of two rows, as in `Mathri.Tan.F64.Short`.
-/
module

public import Mathri.Sin.F64.NoFma.ShortLow
public import Mathri.Tan.F64.Short
public import Mathri.Tan.Spec
import Mathri.Tan.F64.Div
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.P9.Kernel
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **A `tan` kernel's promise**: within `2^p` ulps of `tan(Kπ/128 + ρ)`. -/
def ShnTanOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ}, ShInN i kf rh K k ρ →
    1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + ρ)| → 1 / 2 ^ 61 ≤ |Real.cos (K * Real.pi / 128 + ρ)| →
    Fin64 (ker i kf rh) ∧ |val (ker i kf rh) - Real.tan (K * Real.pi / 128 + ρ)| ≤
      2 ^ p * ulp (Real.tan (K * Real.pi / 128 + ρ))

/-- **`tan`**: over a slow path within `2^p` ulps, within `2^p` ulps. -/
theorem shnTan_spec {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hk : ShnTanOK ker p)
    {slow : Binary64 → Binary64} (hs : TanSpec64 slow p) :
    TanSpec64 (shnF 0x3e50000000000000#64 0#32 ker slow) p := by
  have key := shnF_or (lo := 0x3e50000000000000#64) (T0 := 997) rfl (by norm_num) (by norm_num) 0#32 (.inl rfl) ker slow
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with h | ⟨-, hlo, i, kf, rh, k, hin, h⟩
    · rw [h]; exact hs.1 x hx
    · rw [show (2 : ℝ) ^ (((997 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 26 by norm_num] at hlo
      have e : ((k + (0#32).toNat : ℤ) : ℝ) * Real.pi / 128 + (val x - k * Real.pi / 128) = val x := by
        simp
      have := hk hin (by rw [e]; exact d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx))
        (by rw [e]; exact Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx))
      rw [e] at this
      rw [h]; exact this
  · rcases key x with h | ⟨h, -⟩
    · rw [h]; exact hs.2.1 x hx
    · exact absurd h hx
  · rcases key x with h | ⟨-, h, -⟩
    · rw [h]; exact hs.2.2 x hx h0
    · rw [h0, abs_zero] at h; exact absurd h (not_le.2 (two_zpow_pos _))

/-- **The low `tan` kernels**: the quotient of two rows on the same polynomials. -/
theorem shnLowTan_rel {P : Binary64 → Binary64 → Binary64 × Binary64} {Ec Es Et E F : ℝ}
    (hP : ShnPolyOK P Ec Es Et) (hEc0 : 0 ≤ Ec) (hEs0 : 0 ≤ Es) (hEc : Ec ≤ 1 / 1000)
    (hEs : Es ≤ 1 / 1000) (hEt0 : 1 / 10 ^ 40 ≤ Et) (hEt : Et ≤ 1 / 10 ^ 20)
    (hE : 2011 / 1000 * (Ec + 5 / 10 ^ 15) + 102 / 100 * (Es + 1 / 10 ^ 15) + 2 ^ 62 * Et ≤ E)
    (hE1 : E ≤ 1 / 4)
    (hF : 2 * E * (1 + 2 * E) + 1 / 2 ^ 53 * (1 + 2 * E * (1 + 2 * E)) + 1 / 2 ^ 139 ≤ F)
    {T : D1Tab} (hT : ShTab T) {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ}
    (h : ShInN i kf rh K k ρ) (hS : 1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + ρ)|)
    (hC : 1 / 2 ^ 61 ≤ |Real.cos (K * Real.pi / 128 + ρ)|) :
    Fin64 (shnLowTan P T.ws i kf rh) ∧
      |val (shnLowTan P T.ws i kf rh) - Real.tan (K * Real.pi / 128 + ρ)| ≤
        F * |Real.tan (K * Real.pi / 128 + ρ)| := by
  have hEt' : 0 ≤ Et := (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 40).trans hEt0
  obtain ⟨fs, es⟩ := shnLowKer_rel hP hEc0 hEs0 hEc hEs hEt0 hEt hE hT h hS
  have R := (sh_row hT h.idx).swap
  have R0 := sh_row hT h.idx
  obtain ⟨l1, -⟩ := R.lead
  have l2 : |val (-shWord T.ws i 0#32) - -Real.sin (K * Real.pi / 128)| ≤ 23 / 10 ^ 17 := R.lead.2
  obtain ⟨g1, g2⟩ := sh_rel_cos K h.hρ
  obtain ⟨fc, ec⟩ := shnLowRow_spec R.f0 R.f2 R.bC h.bρ R.bs R.bc
    (l1.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) l2 hEc hEs hEt0 hEt (hP h)
  rw [neg_mul, ← sub_eq_add_neg, ← Real.cos_add] at ec
  have ec' := sh_low_rel g2 g1 hC hEc0 hEs0 hEt' ec hE
  have hE0 : 0 ≤ E := le_trans (by positivity) hE
  exact sh_quot fs fc es ec' hE0 hE1 hS hC hF

/-- **`p10`**: within `2^10` ulps. -/
theorem shn9Tan_ok {T : D1Tab} (hT : ShTab T) : ShnTanOK (shnLowTan shn9P T.ws) 10 := fun h hS hC => by
  obtain ⟨f, e⟩ := shnLowTan_rel (E := 5 / 10 ^ 14) (F := 1 / 2 ^ 43) (Et := 1 / 10 ^ 35)
    (fun h => shn9P_ok h) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT h hS hC
  exact ⟨f, ulp_of_rel64 e (by norm_num)⟩

/-- **`p27`**: within `2^27` ulps. -/
theorem shn26Tan_ok {T : D1Tab} (hT : ShTab T) : ShnTanOK (shnLowTan shn26P T.ws) 27 := fun h hS hC => by
  obtain ⟨f, e⟩ := shnLowTan_rel (E := 7 / 10 ^ 9) (F := 1 / 2 ^ 26) (Et := 1 / 10 ^ 35)
    (fun h => shn26P_ok h) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT h hS hC
  exact ⟨f, ulp_of_rel64 e (by norm_num)⟩

end Mathri.Tan
