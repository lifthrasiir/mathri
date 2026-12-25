/-
The binary64 `tan` on the shell of the fast `pN` programs (`Mathri.Sin.F64.Short`): one quotient of the `sin`
kernel's row and the row of `cos`, `(c, -s)`, on the same polynomials.
-/
module

public import Mathri.Sin.F64.ShortLow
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
def ShTanOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ}, ShIn i kf rh K k ρ →
    1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + ρ)| → 1 / 2 ^ 61 ≤ |Real.cos (K * Real.pi / 128 + ρ)| →
    Fin64 (ker i kf rh) ∧ |val (ker i kf rh) - Real.tan (K * Real.pi / 128 + ρ)| ≤
      2 ^ p * ulp (Real.tan (K * Real.pi / 128 + ρ))

/-- **`tan`**: over a slow path within `2^p` ulps, within `2^p` ulps. -/
theorem shTan_spec {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hk : ShTanOK ker p)
    {slow : Binary64 → Binary64} (hs : TanSpec64 slow p) :
    TanSpec64 (shF 0x3e50000000000000#64 0#32 ker slow) p := by
  have key := shF_or (lo := 0x3e50000000000000#64) (T0 := 997) rfl (by norm_num) (by norm_num) 0#32 (.inl rfl) ker slow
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

/-- A `tan` within `2^q` ulps, `q ≤ p`, is one within `2^p`. -/
theorem TanSpec64.mono {f : Binary64 → Binary64} {q p : ℤ} (h : TanSpec64 f q) (hq : q ≤ p) :
    TanSpec64 f p :=
  ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.trans (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) hq)
    ((mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ)) (abs_nonneg _)).trans (ulp_ge _)))⟩, h.2⟩

/-- The row `K + 64` of `cos`, by `sh_rel`. -/
theorem sh_rel_cos (K : ℤ) {ρ : ℝ} (hρ : |ρ| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) :
    99 / 100 * |ρ| ≤ |Real.cos (K * Real.pi / 128 + ρ)| ∧
      |Real.cos (K * Real.pi / 128)| ≤ 2011 / 1000 * |Real.cos (K * Real.pi / 128 + ρ)| := by
  have h := sh_rel (K + 64) hρ
  rw [show ((K + 64 : ℤ) : ℝ) * Real.pi / 128 = K * Real.pi / 128 + Real.pi / 2 by push_cast; ring,
    show K * Real.pi / 128 + Real.pi / 2 + ρ = K * Real.pi / 128 + ρ + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, Real.sin_add_pi_div_two] at h
  exact h

/-- **A quotient, rounded**: of values within `E` of `sin X` and `cos X`, relatively. -/
theorem sh_quot {n d : Binary64} {X E F : ℝ} (fn : Fin64 n) (fd : Fin64 d)
    (hn : |val n - Real.sin X| ≤ E * |Real.sin X|) (hd : |val d - Real.cos X| ≤ E * |Real.cos X|)
    (hE0 : 0 ≤ E) (hE : E ≤ 1 / 4) (hS : 1 / 2 ^ 61 ≤ |Real.sin X|) (hC : 1 / 2 ^ 61 ≤ |Real.cos X|)
    (hF : 2 * E * (1 + 2 * E) + 1 / 2 ^ 53 * (1 + 2 * E * (1 + 2 * E)) + 1 / 2 ^ 139 ≤ F) :
    Fin64 (n / d) ∧ |val (n / d) - Real.tan X| ≤ F * |Real.tan X| := by
  have hCp : 0 < |Real.cos X| := lt_of_lt_of_le (by norm_num) hC
  obtain ⟨hc0, hq⟩ := quot_rel hn hd hE0 hE (abs_pos.1 hCp)
  rw [← Real.tan_eq_sin_div_cos] at hq
  have hT : |Real.tan X| ≤ 2 ^ 61 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ hCp]
    have := Real.abs_sin_le_one X
    linarith only [this, hC]
  have hTl : 1 / 2 ^ 61 ≤ |Real.tan X| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ hCp]
    have := Real.abs_cos_le_one X
    linarith only [this, hS]
  have ha : 2 * E * (1 + 2 * E) ≤ 1 := by nlinarith only [hE, hE0]
  have fq : Fin64 (n / d) := by
    refine div_fin fn fd hc0 (fin_le ?_)
    have h1 := abs_le_of_sub hq
    have h2 : 2 * E * (1 + 2 * E) * |Real.tan X| ≤ |Real.tan X| :=
      mul_le_of_le_one_left (abs_nonneg _) ha
    linarith only [h1, h2, hT]
  refine ⟨fq, ?_⟩
  rw [div_val fd fq]
  exact (rel_round64 hq hTl).trans (mul_le_mul_of_nonneg_right hF (abs_nonneg _))

/-- **The low `tan` kernels**: the quotient of two rows on the same polynomials. -/
theorem shLowTan_rel {P : Binary64 → Binary64 → Binary64 × Binary64} {Ec Es Et E F : ℝ}
    (hP : ShPolyOK P Ec Es Et) (hEc0 : 0 ≤ Ec) (hEs0 : 0 ≤ Es) (hEc : Ec ≤ 1 / 1000)
    (hEs : Es ≤ 1 / 1000) (hEt0 : 1 / 10 ^ 40 ≤ Et) (hEt : Et ≤ 1 / 10 ^ 20)
    (hE : 2011 / 1000 * (Ec + 5 / 10 ^ 15) + 102 / 100 * (Es + 1 / 10 ^ 15) + 2 ^ 62 * Et ≤ E)
    (hE1 : E ≤ 1 / 4)
    (hF : 2 * E * (1 + 2 * E) + 1 / 2 ^ 53 * (1 + 2 * E * (1 + 2 * E)) + 1 / 2 ^ 139 ≤ F)
    {T : D1Tab} (hT : ShTab T) {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ}
    (h : ShIn i kf rh K k ρ) (hS : 1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + ρ)|)
    (hC : 1 / 2 ^ 61 ≤ |Real.cos (K * Real.pi / 128 + ρ)|) :
    Fin64 (shLowTan P T.ws i kf rh) ∧
      |val (shLowTan P T.ws i kf rh) - Real.tan (K * Real.pi / 128 + ρ)| ≤
        F * |Real.tan (K * Real.pi / 128 + ρ)| := by
  have hEt' : 0 ≤ Et := (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 40).trans hEt0
  obtain ⟨fs, es⟩ := shLowKer_rel hP hEc0 hEs0 hEc hEs hEt0 hEt hE hT h hS
  have R := (sh_row hT h.idx).swap
  have R0 := sh_row hT h.idx
  obtain ⟨l1, -⟩ := R.lead
  have l2 : |val (-shWord T.ws i 0#32) - -Real.sin (K * Real.pi / 128)| ≤ 23 / 10 ^ 17 := R.lead.2
  obtain ⟨g1, g2⟩ := sh_rel_cos K h.hρ
  obtain ⟨fc, ec⟩ := shLowRow_spec R.f0 R.f2 R.bC h.bρ R.bs R.bc
    (l1.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) l2 hEc hEs hEt0 hEt (hP h)
  rw [neg_mul, ← sub_eq_add_neg, ← Real.cos_add] at ec
  have ec' := sh_low_rel g2 g1 hC hEc0 hEs0 hEt' ec hE
  have hE0 : 0 ≤ E := le_trans (by positivity) hE
  exact sh_quot fs fc es ec' hE0 hE1 hS hC hF

/-- **`p10`**: within `2^10` ulps. -/
theorem sh9Tan_ok {T : D1Tab} (hT : ShTab T) : ShTanOK (shLowTan sh9P T.ws) 10 := fun h hS hC => by
  obtain ⟨f, e⟩ := shLowTan_rel (E := 5 / 10 ^ 14) (F := 1 / 2 ^ 43) (Et := 1 / 10 ^ 36)
    (fun h => sh9P_ok h) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT h hS hC
  exact ⟨f, ulp_of_rel64 e (by norm_num)⟩

/-- **`p27`**: within `2^27` ulps. -/
theorem sh26Tan_ok {T : D1Tab} (hT : ShTab T) : ShTanOK (shLowTan sh26P T.ws) 27 := fun h hS hC => by
  obtain ⟨f, e⟩ := shLowTan_rel (E := 7 / 10 ^ 9) (F := 1 / 2 ^ 26) (Et := 102 / 10 ^ 29)
    (fun h => sh26P_ok h) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT h hS hC
  exact ⟨f, ulp_of_rel64 e (by norm_num)⟩

end Mathri.Tan
