/-
**`betaf` within an ulp** (`Mathri.Special.Beta.F32.btfFn_spec`): the program of `Mathri.Special.Beta.F32.Fn` on each of its
paths, and its ends.
-/
module

public import Mathri.Special.Beta.F32.Fn
public import Mathri.Tgamma.Spec
public import Mathri.Exp.Spec
public import Mathri.Log.Spec
public import Mathri.Log1p.Spec
import Mathri.Special.Beta.F32.Stir
import Mathri.Special.F32.RndClose
import Mathri.Special.Real.RelErr
import Mathri.Real.GammaBounds
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F64.Bits
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Beta.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem mono2 {a b : ℝ} (ha : 2 ≤ a) (h : a ≤ b) : Real.Gamma a ≤ Real.Gamma b :=
  Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans h)) h

/-- `Γ(v) ≥ 1/(2v)` and `≥ 1/2`, `v > 0`. -/
private theorem g_lo {v : ℝ} (h : 0 < v) : 1 / 2 ≤ v * Real.Gamma v ∧ 1 / 2 ≤ Real.Gamma v := by
  have h1 := Mathri.Real.gamma_ge_half (y := v + 1) (by linarith only [h])
  rw [Real.Gamma_add_one h.ne'] at h1
  refine ⟨h1, ?_⟩
  rcases le_total 1 v with h2 | h2
  · exact Mathri.Real.gamma_ge_half h2
  · have : v * Real.Gamma v ≤ 1 * Real.Gamma v :=
      mul_le_mul_of_nonneg_right h2 (Real.Gamma_pos_of_pos h).le
    linarith only [h1, this]

/-- `Γ(v) ≤ 2^960` from `2^-150` to `162`. -/
private theorem g_hi {v : ℝ} (h : 1 / 2 ^ 150 ≤ v) (h2 : v ≤ 162) : Real.Gamma v ≤ 2 ^ 960 := by
  have h0 : 0 < v := lt_of_lt_of_le (by positivity) h
  have one : (1 : ℝ) ≤ 2 ^ 960 := one_le_pow₀ (by norm_num)
  rcases le_total v 1 with h1 | h1
  · refine (Mathri.Real.gamma_le_inv h0 h1).trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) (by norm_num : 150 ≤ 960))
    rw [div_le_iff₀ h0]
    rw [div_le_iff₀ (by positivity)] at h
    linarith only [h]
  rcases le_total v 2 with h3 | h3
  · exact (Mathri.Real.gamma_le_one h1 h3).trans one
  · refine (mono2 h3 h2).trans ?_
    rw [show (162 : ℝ) = ((161 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    have : Nat.factorial 161 ≤ 2 ^ 960 := by decide +kernel
    exact_mod_cast this

/-- `Γ(v) ≤ 2^400` up to 80. -/
private theorem g_hi80 {v : ℝ} (h : 1 / 2 ^ 150 ≤ v) (h2 : v ≤ 80) : Real.Gamma v ≤ 2 ^ 400 := by
  have h0 : 0 < v := lt_of_lt_of_le (by positivity) h
  have one : (1 : ℝ) ≤ 2 ^ 400 := one_le_pow₀ (by norm_num)
  rcases le_total v 1 with h1 | h1
  · refine (Mathri.Real.gamma_le_inv h0 h1).trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) (by norm_num : 150 ≤ 400))
    rw [div_le_iff₀ h0]
    rw [div_le_iff₀ (by positivity)] at h
    linarith only [h]
  rcases le_total v 2 with h3 | h3
  · exact (Mathri.Real.gamma_le_one h1 h3).trans one
  · refine (mono2 h3 h2).trans ?_
    rw [show (80 : ℝ) = ((79 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    have : Nat.factorial 79 ≤ 2 ^ 400 := by decide +kernel
    exact_mod_cast this

/-- `Γ(h) ≤ 4·Γ(h + l)`, `0 < l ≤ h`. -/
private theorem ratio4 {h l : ℝ} (hl : 0 < l) (hlh : l ≤ h) : Real.Gamma h ≤ 4 * Real.Gamma (h + l) := by
  have h0 : 0 < h := hl.trans_le hlh
  have hs : 0 < h + l := by linarith only [h0, hl]
  obtain ⟨s1, s2⟩ := g_lo hs
  rcases le_total h 1 with h1 | h1
  · refine (Mathri.Real.gamma_le_inv h0 h1).trans ?_
    rw [div_le_iff₀ h0]
    have : (h + l) * Real.Gamma (h + l) ≤ (2 * h) * Real.Gamma (h + l) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlh]) (by linarith only [s2])
    linarith only [s1, this]
  rcases le_total h 2 with h2 | h2
  · linarith only [Mathri.Real.gamma_le_one h1 h2, s2]
  · linarith only [mono2 h2 (by linarith only [hl] : h ≤ h + l), s2]

/-- `tgamma`, relatively. -/
private theorem tg_rel {tg : Binary64 → Binary64} (ht : Tgamma.TgammaSpec64 tg 0) {x : Binary64}
    (fx : Fin64 x) (h : 1 / 2 ^ 150 ≤ val x) (h2 : val x ≤ 162) :
    Fin64 (tg x) ∧ |val (tg x) - Real.Gamma (val x)| ≤ 1 / 2 ^ 51 * Real.Gamma (val x) := by
  have h0 : 0 < val x := lt_of_lt_of_le (by positivity) h
  have hc := ht.1 x fx (fun n hn => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [hn, this, h0])
  have hl := (g_lo h0).2
  have hu := g_hi h h2
  have hG : |Real.Gamma (val x)| = Real.Gamma (val x) := abs_of_pos (by linarith only [hl])
  have b1 := beta0.2
  rcases hc with ⟨f, e⟩ | ⟨-, e⟩
  · refine ⟨f, ?_⟩
    have := ulp_rel e
    rw [hG] at this
    generalize (1 : ℝ) / 2 ^ 1000 = β at *
    norm_num at this b1 ⊢
    linarith only [this, b1, hl]
  · exfalso
    have h1 := ulp64_le (Real.Gamma (val x))
    rw [max64, zpow_zero, one_mul, hG] at e
    rw [hG] at h1
    have b1 : (1 : ℝ) / 2 ^ 1074 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have e1 : (2 : ℝ) ^ 1024 = 2 ^ 64 * 2 ^ 960 := by rw [← pow_add]
    have e2 : (2 : ℝ) ^ 971 = 2 ^ 11 * 2 ^ 960 := by rw [← pow_add]
    have e3 : (1 : ℝ) ≤ 2 ^ 960 := one_le_pow₀ (by norm_num)
    rw [e1, e2] at e
    generalize (2 : ℝ) ^ 960 = P at *
    generalize (1 : ℝ) / 2 ^ 1074 = R at *
    norm_num at h1 e
    linarith only [e, h1, b1, e3, hu]

/-- Relative errors in a product of positive numbers. -/
private theorem mul_rel {A B a b α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : |A - a| ≤ α * a)
    (hB : |B - b| ≤ β * b) : |A * B - a * b| ≤ (α + β + α * β) * (a * b) := by
  have e : A * B - a * b = (A - a) * b + a * (B - b) + (A - a) * (B - b) := by ring
  have α0 : 0 ≤ α * a := (abs_nonneg _).trans hA
  have k1 : |(A - a) * b| ≤ α * a * b := by rw [abs_mul, abs_of_nonneg hb]; gcongr
  have k2 : |a * (B - b)| ≤ a * (β * b) := by rw [abs_mul, abs_of_nonneg ha]; gcongr
  have k3 : |(A - a) * (B - b)| ≤ α * a * (β * b) := by rw [abs_mul]; gcongr
  rw [e]
  have k4 := abs_add_le ((A - a) * b + a * (B - b)) ((A - a) * (B - b))
  have k5 := abs_add_le ((A - a) * b) (a * (B - b))
  linarith only [k1, k2, k3, k4, k5]

/-- `|e^x - 1| ≤ 2|x|` for `|x| ≤ 1`. -/
private theorem exp_near {x : ℝ} (h : |x| ≤ 1) : |Real.exp x - 1| ≤ 2 * |x| :=
  Real.abs_exp_sub_one_le h

/-- `e^(log Γ(a) - log Γ(b))`. -/
private theorem exp_lG {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (lG a - lG b) = Real.Gamma a / Real.Gamma b := by
  unfold lG
  rw [Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos ha), Real.exp_log (Real.Gamma_pos_of_pos hb)]

/-- **The kernel** on `h ≥ l`, `S = RN(h + l)`. -/
theorem kerF_spec {tg ex lg lp : Binary64 → Binary64} (ht : Tgamma.TgammaSpec64 tg 0)
    (he : Exp.ExpSpec64 ex 0) (hlg : Log.LogSpec64 lg 0) (hlp : Log1p.Log1pSpec64 lp 0) {h l : Binary64}
    (fh : Fin64 h) (fl : Fin64 l) (h2 : val h < 2 ^ 128) (l0 : 1 / 2 ^ 149 ≤ val l) (hlh : val l ≤ val h) :
    Pow.Close32 (kerF tg ex lg lp h l) (betaR (val h) (val l)) 0 := by
  obtain ⟨f80, v80⟩ : Fin64 (d64 0x4054000000000000) ∧ val (d64 0x4054000000000000) = ((80 : ℚ) : ℝ) :=
    of_decodes (by decide +kernel)
  rw [Rat.cast_ofNat] at v80
  obtain ⟨b0, b1⟩ := beta0
  have p149 : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
  have l00 : 0 < val l := lt_of_lt_of_le p149 l0
  have h00 : 0 < val h := l00.trans_le hlh
  have s00 : 0 < val h + val l := add_pos h00 l00
  have p150 : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 149 := by norm_num
  have fS : Fin64 (h + l) := add_fin fh fl (by
    rw [abs_of_pos s00]
    refine le_trans ?_ (big_le (m := 129) (by norm_num))
    norm_num at h2 ⊢; linarith only [h2, hlh])
  have eS : |val (h + l) - (val h + val l)| ≤ 1 / 2 ^ 53 * (val h + val l) := by
    rw [add_val fS]; exact rn_rel (by linarith only [l0, h00])
  have eS' := abs_le.1 eS
  have Gl := (g_lo l00).2
  have Gh := (g_lo h00).2
  have Gs := (g_lo s00).2
  have B0 := betaR_pos h00 l00
  have eB : betaR (val h) (val l) =
      Real.Gamma (val h) / Real.Gamma (val h + val l) * Real.Gamma (val l) := by unfold betaR; ring
  unfold kerF
  have i1 : h < d64 0x4054000000000000 ↔ val h < 80 := by rw [lt_iff fh f80, v80]
  have i2 : l < d64 0x4054000000000000 ↔ val l < 80 := by rw [lt_iff fl f80, v80]
  split_ifs with c1 c2 <;> simp only [i1] at c1
  all_goals try simp only [i2] at c2
  · -- `Γ` three times
    obtain ⟨f1, e1⟩ := tg_rel ht fh (by linarith only [p150, l0, hlh]) (by linarith only [c1])
    obtain ⟨f3, e3⟩ := tg_rel ht fl (by linarith only [p150, l0]) (by linarith only [c1, hlh])
    have hSlo : 1 / 2 ^ 150 ≤ val (h + l) := by
      norm_num at eS' l0 ⊢; linarith only [eS'.1, l0, h00, hlh]
    obtain ⟨f2, e2⟩ := tg_rel ht fS hSlo (by norm_num at eS'; linarith only [eS'.2, c1, hlh])
    have S0 : 0 < val (h + l) := lt_of_lt_of_le (by positivity) hSlo
    have hn := lG_near s00 (by linarith only [c1, hlh]) eS
    have hx := exp_near (hn.trans (by norm_num))
    rw [exp_lG S0 s00] at hx
    set G1 := Real.Gamma (val h)
    set G3 := Real.Gamma (val l)
    set Gs' := Real.Gamma (val h + val l)
    set G2 := Real.Gamma (val (h + l))
    have gs0 : 0 < Gs' := by linarith only [Gs]
    have e2' : |val (tg (h + l)) - Gs'| ≤ 1 / 2 ^ 36 * |Gs'| := by
      have k1 : |G2 - Gs'| ≤ 1 / 2 ^ 37 * Gs' := by
        have : G2 - Gs' = (G2 / Gs' - 1) * Gs' := by field_simp
        rw [this, abs_mul, abs_of_pos gs0]
        refine mul_le_mul_of_nonneg_right ?_ gs0.le
        refine hx.trans ?_
        norm_num at hn ⊢; linarith only [hn]
      have k2 := abs_sub_le (val (tg (h + l))) G2 Gs'
      have k3 := (abs_le.1 k1).2
      rw [abs_of_pos gs0]
      norm_num at e2 k1 k3 ⊢
      linarith only [e2, k1, k2, k3, gs0]
    have G10 : 0 < G1 := by linarith only [Gh]
    have G30 : 0 < G3 := by linarith only [Gl]
    obtain ⟨y0, eq⟩ := Mathri.Real.quot_err (N := val (tg h)) (n := G1) (D := val (tg (h + l))) (d := Gs')
      (α := 1 / 2 ^ 36) (β := 0) (δ := 1 / 2) (by positivity) (by norm_num) le_rfl (by norm_num)
      (by rw [abs_of_pos gs0]; exact Gs)
      (by rw [abs_of_pos G10, add_zero]; norm_num at e1 ⊢; linarith only [e1, G10]) e2'
    set r := G1 / Gs'
    have r0 : 0 < r := div_pos G10 gs0
    have r4 : r ≤ 4 := by rw [div_le_iff₀ gs0]; exact ratio4 l00 hlh
    have rl : 1 / 2 ^ 961 ≤ r := by
      have hu := g_hi (v := val h + val l) (by linarith only [p150, l0, h00]) (by linarith only [c1, hlh])
      rw [le_div_iff₀ gs0, pow_succ]
      have : (0 : ℝ) < 2 ^ 960 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc 1 * Gs' ≤ 2 ^ 960 := by rw [one_mul]; exact hu
        _ = 1 / 2 * (2 ^ 960 * 2) := by ring
        _ ≤ G1 * (2 ^ 960 * 2) := by gcongr
    rw [abs_of_pos r0, mul_zero, zero_div, add_zero] at eq
    have hz : |val (tg h) / val (tg (h + l))| ≤ 5 := by
      have := abs_sub_abs_le_abs_sub (val (tg h) / val (tg (h + l))) r
      rw [abs_of_pos r0] at this
      norm_num at eq; linarith only [this, eq, r4]
    have fq : Fin64 (tg h / tg (h + l)) := div_fin f1 f2 y0
      (hz.trans (le_trans (by norm_num) (big_le (m := 3) (by norm_num))))
    have eq2 : |val (tg h / tg (h + l)) - r| ≤ 1 / 2 ^ 34 * r := by
      rw [div_val f2 fq]
      have k1 := rn64 (val (tg h) / val (tg (h + l)))
      have k2 := abs_sub_abs_le_abs_sub (val (tg h) / val (tg (h + l))) r
      have k3 := abs_sub_le (Model.roundAt fmt (val (tg h) / val (tg (h + l)))) (val (tg h) / val (tg (h + l))) r
      have k4 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 39 * r := by
        have : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 39 * (1 / 2 ^ 961) := by rw [one_div_mul_one_div, ← pow_add]
        rw [this]; gcongr
      rw [abs_of_pos r0] at k2
      generalize (1 : ℝ) / 2 ^ 1000 = β at *
      norm_num at eq k1 k4 ⊢
      linarith only [eq, k1, k2, k3, k4, r0]
    have em := mul_rel r0.le G30.le eq2 e3
    rw [← eB] at em
    set B := betaR (val h) (val l)
    have hB : B ≤ 2 ^ 970 := by
      rw [eB]
      calc r * G3 ≤ 2 ^ 2 * 2 ^ 960 := by
            gcongr
            · linarith only [r4]
            · exact g_hi (by linarith only [p150, l0]) (by linarith only [c1, hlh])
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have em2 : |val (tg h / tg (h + l)) * val (tg l) - B| ≤ 1 / 2 ^ 33 * B := by
      refine em.trans (mul_le_mul_of_nonneg_right (by norm_num) B0.le)
    have aB : |B| = B := abs_of_pos B0
    have fm : Fin64 (tg h / tg (h + l) * tg l) := mul_fin fq f3 (by
      refine le_trans ?_ (big_le (m := 971) (by norm_num))
      have := abs_sub_abs_le_abs_sub (val (tg h / tg (h + l)) * val (tg l)) B
      rw [aB] at this
      rw [pow_succ]
      generalize (2 : ℝ) ^ 970 = P at *
      norm_num at em2
      linarith only [this, em2, hB, B0])
    refine rnd_close fm ?_
    rw [mul_val fm, aB]
    have k1 := rn64 (val (tg h / tg (h + l)) * val (tg l))
    have k2 := abs_sub_abs_le_abs_sub (val (tg h / tg (h + l)) * val (tg l)) B
    have k3 := abs_sub_le (Model.roundAt fmt (val (tg h / tg (h + l)) * val (tg l)))
      (val (tg h / tg (h + l)) * val (tg l)) B
    rw [aB] at k2
    generalize (1 : ℝ) / 2 ^ 1000 = β at *
    generalize val (tg h / tg (h + l)) * val (tg l) = Z at *
    norm_num at em2 k1 b1 ⊢
    linarith only [em2, k1, k2, k3, b1, B0]
  · -- Stirling's series
    rw [not_lt] at c1
    obtain ⟨f3, e3⟩ := tg_rel ht fl (by linarith only [p150, l0]) (by linarith only [c2])
    have hS1 : 80 ≤ val (h + l) := by
      rw [add_val fS]
      have := Model.roundAt_mono fmt (show (80 : ℝ) ≤ val h + val l by linarith only [c1, l00])
      rwa [show Model.roundAt fmt (80 : ℝ) = 80 from roundAt_of_onGrid (by
        have := onGrid_int 80 (by norm_num); push_cast at this; exact this)] at this
    obtain ⟨fL, eL⟩ := bigF_spec hlg hlp fh fl fS c1 h2 l00 c2 hS1 eS
    set L := bigF lg lp h l (h + l)
    set r := Real.Gamma (val h) / Real.Gamma (val h + val l) with hr
    set G3 := Real.Gamma (val l)
    have G30 : 0 < G3 := by linarith only [Gl]
    have r0 : 0 < r := div_pos (by linarith only [Gh]) (by linarith only [Gs])
    have r1 : r ≤ 1 := by
      rw [hr, div_le_one (by linarith only [Gs])]
      exact mono2 (by linarith only [c1]) (by linarith only [l00])
    have er : r = Real.exp (-(lG (val h + val l) - lG (val h))) := by
      rw [neg_sub, exp_lG h00 s00]
    set Λ := lG (val h + val l) - lG (val h)
    have hΛ : 0 ≤ Λ := by
      by_contra hc
      rw [not_le] at hc
      have := Real.one_lt_exp_iff.2 (neg_pos.2 hc)
      linarith only [this, er, r1]
    have vN : val (-L) = -val L := val_neg fL
    have eL' := abs_le.1 eL
    have hln := Real.log_two_gt_d9
    obtain ⟨fe, ee⟩ := he.1 (-L) (neg_fin fL) (by
      rw [vN]; norm_num at eL' hln; linarith only [eL'.1, hΛ, hln])
    have e1 : |Real.exp (val (-L)) - r| ≤ 1 / 2 ^ 32 * r := by
      have k1 : Real.exp (val (-L)) = r * Real.exp (Λ - val L) := by
        rw [er, ← Real.exp_add, vN]; congr 1; ring
      have k2 := exp_near (x := Λ - val L) (by rw [abs_sub_comm]; exact eL.trans (by norm_num))
      rw [abs_sub_comm Λ] at k2
      rw [k1, show r * Real.exp (Λ - val L) - r = (Real.exp (Λ - val L) - 1) * r by ring, abs_mul, abs_of_pos r0]
      refine mul_le_mul_of_nonneg_right (k2.trans ?_) r0.le
      norm_num at eL ⊢; linarith only [eL]
    have e2 : |val (ex (-L)) - r| ≤ 17 / 2 ^ 36 * r + 1 / 2 ^ 1000 := by
      have k1 := ulp_rel ee
      have k2 := abs_sub_abs_le_abs_sub (Real.exp (val (-L))) r
      have k3 := abs_sub_le (val (ex (-L))) (Real.exp (val (-L))) r
      rw [abs_of_pos r0, abs_of_pos (Real.exp_pos _)] at k2
      generalize (1 : ℝ) / 2 ^ 1000 = β at *
      norm_num at k1 e1 ⊢
      linarith only [k1, k2, k3, e1, r0]
    have hu := g_hi80 (v := val l) (by linarith only [p150, l0]) (by linarith only [c2])
    set B := betaR (val h) (val l)
    have aB : |B| = B := abs_of_pos B0
    have bG : 1 / 2 ^ 1000 * G3 ≤ 1 / 2 ^ 600 := by
      calc 1 / 2 ^ 1000 * G3 ≤ 1 / 2 ^ 1000 * 2 ^ 400 := by gcongr
        _ = _ := by rw [show (2 : ℝ) ^ 1000 = 2 ^ 600 * 2 ^ 400 by rw [← pow_add]]; field_simp
    have b600 : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 240 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have em : |val (tg l) * val (ex (-L)) - B| ≤ 9 / 2 ^ 35 * B + 2 * (1 / 2 ^ 600) := by
      have k0 : val (tg l) * val (ex (-L)) - B =
          (val (tg l) - G3) * r + G3 * (val (ex (-L)) - r) + (val (tg l) - G3) * (val (ex (-L)) - r) := by
        rw [eB]; ring
      have k1 : |(val (tg l) - G3) * r| ≤ 1 / 2 ^ 51 * G3 * r := by
        rw [abs_mul, abs_of_pos r0]; gcongr
      have k2 : |G3 * (val (ex (-L)) - r)| ≤ G3 * (17 / 2 ^ 36 * r + 1 / 2 ^ 1000) := by
        rw [abs_mul, abs_of_pos G30]; gcongr
      have k3 : |(val (tg l) - G3) * (val (ex (-L)) - r)| ≤
          1 / 2 ^ 51 * G3 * (17 / 2 ^ 36 * r + 1 / 2 ^ 1000) := by rw [abs_mul]; gcongr
      have k4 := abs_add_le ((val (tg l) - G3) * r + G3 * (val (ex (-L)) - r))
        ((val (tg l) - G3) * (val (ex (-L)) - r))
      have k5 := abs_add_le ((val (tg l) - G3) * r) (G3 * (val (ex (-L)) - r))
      have q1 : 1 / 2 ^ 51 * G3 * r = 1 / 2 ^ 51 * B := by rw [eB]; ring
      have q2 : G3 * (17 / 2 ^ 36 * r + 1 / 2 ^ 1000) = 17 / 2 ^ 36 * B + 1 / 2 ^ 1000 * G3 := by rw [eB]; ring
      have q3 : 1 / 2 ^ 51 * G3 * (17 / 2 ^ 36 * r + 1 / 2 ^ 1000) =
          1 / 2 ^ 51 * (17 / 2 ^ 36 * B + 1 / 2 ^ 1000 * G3) := by rw [eB]; ring
      have q4 : 0 < 1 / 2 ^ 1000 * G3 := mul_pos b0 G30
      rw [q1] at k1; rw [q2] at k2; rw [q3] at k3
      rw [k0]
      generalize 1 / 2 ^ 1000 * G3 = w at *
      generalize (1 : ℝ) / 2 ^ 600 = β at *
      simp only [abs_mul] at k1 k2 k3 k4 k5
      norm_num at k1 k2 k3 ⊢
      linarith only [k1, k2, k3, k4, k5, q4, bG, B0]
    have hB : B ≤ 2 ^ 400 := by
      rw [eB]
      calc r * G3 ≤ 1 * 2 ^ 400 := by gcongr
        _ = _ := one_mul _
    have fm : Fin64 (tg l * ex (-L)) := mul_fin f3 fe (by
      refine le_trans ?_ (big_le (m := 402) (by norm_num))
      have := abs_sub_abs_le_abs_sub (val (tg l) * val (ex (-L))) B
      rw [aB] at this
      have one : (1 : ℝ) ≤ 2 ^ 400 := one_le_pow₀ (by norm_num)
      rw [show (2 : ℝ) ^ 402 = 4 * 2 ^ 400 by rw [show 402 = 2 + 400 by norm_num, pow_add]; norm_num]
      generalize (2 : ℝ) ^ 400 = P at *
      generalize (1 : ℝ) / 2 ^ 600 = β at *
      norm_num at em b600
      linarith only [this, em, hB, B0, b600, one])
    refine rnd_close fm ?_
    rw [mul_val fm, aB]
    have k1 := rn64 (val (tg l) * val (ex (-L)))
    have k2 := abs_sub_abs_le_abs_sub (val (tg l) * val (ex (-L))) B
    have k3 := abs_sub_le (Model.roundAt fmt (val (tg l) * val (ex (-L)))) (val (tg l) * val (ex (-L))) B
    rw [aB] at k2
    generalize (1 : ℝ) / 2 ^ 1000 = β at *
    generalize (1 : ℝ) / 2 ^ 600 = γ at *
    generalize val (tg l) * val (ex (-L)) = Z at *
    norm_num at em k1 b1 b600 ⊢
    linarith only [em, k1, k2, k3, b1, b600, B0]
  · -- the underflow
    have hB := beta_small (not_lt.1 c1) (not_lt.1 c2)
    obtain ⟨f0, e0⟩ := F32.zero_of_magword (x := F32.zero32) (by decide)
    refine Or.inl ⟨f0, ?_⟩
    rw [e0, zero_sub, abs_neg, abs_of_pos B0, zpow_zero, one_mul]
    have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp (betaR (val h) (val l)) := by
      obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec (betaR (val h) (val l))
      rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
    refine le_trans hB (le_trans (by norm_num) h2)

/-! ## The arguments on their words -/

private theorem wn (x : Binary32) : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x := F32.wordOf_toNat x

private theorem pos_w {x : Binary32} (h : Pos32 x) :
    0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  obtain ⟨f, h0⟩ := h
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x f
  have h1 := F32.word_fin f
  have h2 := F32.word_nonzero f h0.ne'
  have h3 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := hs2 (by omega)
    linarith only [this, h0]
  omega

private theorem zero_w {x : Binary32} (h : Zero32 x) :
    ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by
  have h1 := F32.word_zero h.1 h.2
  have h2 := F32.bits32_lt x
  omega

private theorem inf_w : ExecFloat.Binary.toNatBits F32.inf32 = 0x7f800000 := by decide

private theorem bad_w {x : Binary32} (h : ExecFloat.Binary.isNaN x = true ∨ Neg32 x) :
    badW (F32.wordOf x) = true := by
  have h2 := F32.bits32_lt x
  have key : 0x7f800000 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x ≠ 0x80000000 := by
    rcases h with h | rfl | ⟨f, h⟩
    · have h1 := F32.nan_ax h
      rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h1
      omega
    · decide
    · obtain ⟨hs1, -, -, -⟩ := F32.val_word_sign x f
      have h1 := F32.word_nonzero f h.ne
      have h3 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
        by_contra hc
        have := hs1 (by omega)
        linarith only [this, h]
      omega
  unfold badW
  rw [ite_eq_right (fun h' => key.2 (by rw [← wn, h']; rfl)), decide_eq_true_eq, wn]
  exact key.1

private theorem good_w {x : Binary32} (h : ExecFloat.Binary.toNatBits x ≤ 0x7f800000 ∨
    ExecFloat.Binary.toNatBits x = 0x80000000) : ¬ badW (F32.wordOf x) = true := by
  unfold badW
  split_ifs with c
  · decide
  · rw [decide_eq_true_eq, wn, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
    rcases h with h | h
    · omega
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [wn, h]; rfl)) c

private theorem and_w (x : Binary32) :
    F32.wordOf x &&& 0x7fffffff#32 = 0#32 ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
  rw [← F32.ax_toNat]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

private theorem infw (x : Binary32) :
    F32.wordOf x = 0x7f800000#32 ↔ ExecFloat.Binary.toNatBits x = 0x7f800000 := by
  rw [← wn]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

private theorem nan32 : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7fc00000 : Binary32) = true := by
  decide

/-- **`betaf` within an ulp**, and its ends. -/
theorem btfFn_spec {tg ex lg lp : Fn1D} (ht : Tgamma.TgammaSpec64 tg.run 0) (he : Exp.ExpSpec64 ex.run 0)
    (hlg : Log.LogSpec64 lg.run 0) (hlp : Log1p.Log1pSpec64 lp.run 0) (name : String) (n : Names) :
    BetaSpec32 (btfFn name n tg ex lg lp).run 0 := by
  refine ⟨fun a b ha hb => ?_, fun a b h => ?_, fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩ <;>
    rw [btfFn_run] <;> unfold shF
  · have wa := pos_w ha
    have wb := pos_w hb
    rw [ite_eq_right (good_w (Or.inl wa.2.le)), ite_eq_right (good_w (Or.inl wb.2.le)),
      ite_eq_right (by rw [and_w]; omega), ite_eq_right (by rw [and_w]; omega),
      ite_eq_right (by rw [infw]; omega), ite_eq_right (by rw [infw]; omega)]
    obtain ⟨fA, eA⟩ := ext_spec ha.1
    obtain ⟨fB, eB⟩ := ext_spec hb.1
    have low : ∀ {x : Binary32}, Pos32 x → 1 / 2 ^ 149 ≤ F32.val x := fun {x} hx => by
      obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val hx.1
      have p := hx.2
      rw [hv] at p ⊢
      have pe := F32.two_zpow_pos e
      have hm : (0 : ℝ) < m := (mul_pos_iff_of_pos_right pe).1 p
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by exact_mod_cast hm : (0 : ℤ) < m)
      calc (1 : ℝ) / 2 ^ 149 = 1 * 2 ^ (-149 : ℤ) := by norm_num
        _ ≤ m * 2 ^ e := mul_le_mul hm1 (zpow_le_zpow_right₀ (by norm_num) he) (by positivity) hm.le
    have hi : ∀ {x : Binary32}, Pos32 x → F32.val x < 2 ^ 128 := fun {x} hx => by
      have := F32.abs_val_lt x hx.1
      rw [abs_of_pos hx.2] at this
      exact_mod_cast this
    unfold ordF
    have io : extF a < extF b ↔ F32.val a < F32.val b := by rw [lt_iff fA fB, eA, eB]
    split_ifs with c <;> rw [io] at c
    · rw [← eA, ← eB, betaR_comm]
      exact kerF_spec ht he hlg hlp fB fA (by rw [eB]; exact hi hb) (by rw [eA]; exact low ha)
        (by rw [eA, eB]; exact c.le)
    · rw [← eA, ← eB]
      exact kerF_spec ht he hlg hlp fA fB (by rw [eA]; exact hi ha) (by rw [eB]; exact low hb)
        (by rw [eA, eB]; exact not_lt.1 c)
  · have h' : (badW (F32.wordOf a) = true) ∨ (badW (F32.wordOf b) = true) := by
      rcases h with h | h | h | h
      exacts [Or.inl (bad_w (Or.inl h)), Or.inr (bad_w (Or.inl h)), Or.inl (bad_w (Or.inr h)),
        Or.inr (bad_w (Or.inr h))]
    by_cases c : badW (F32.wordOf a) = true
    · rw [ite_eq_left c]; exact nan32
    · rw [ite_eq_right c, ite_eq_left (h'.resolve_left c)]; exact nan32
  · rcases h with ⟨h, rfl⟩ | ⟨rfl, h⟩ <;> have w := zero_w h
    · rw [ite_eq_right (good_w (by omega)), ite_eq_right (good_w (Or.inl inf_w.le)),
        ite_eq_left (by rw [and_w]; omega), ite_eq_left (by rw [infw]; exact inf_w)]
      exact nan32
    · rw [ite_eq_right (good_w (Or.inl inf_w.le)), ite_eq_right (good_w (by omega)),
        ite_eq_right (by rw [and_w, inf_w]; norm_num), ite_eq_left (by rw [and_w]; omega),
        ite_eq_left (by rw [infw]; exact inf_w)]
      exact nan32
  · rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · have w := zero_w h
      have w' : ExecFloat.Binary.toNatBits b < 0x7f800000 ∨ ExecFloat.Binary.toNatBits b = 0x80000000 := by
        rcases h' with h' | h'
        · have := zero_w h'; omega
        · exact Or.inl (pos_w h').2
      rw [ite_eq_right (good_w (by omega)), ite_eq_right (good_w (by omega)),
        ite_eq_left (by rw [and_w]; omega), ite_eq_right (by rw [infw]; omega)]
    · have w := pos_w h
      have w' := zero_w h'
      rw [ite_eq_right (good_w (by omega)), ite_eq_right (good_w (by omega)),
        ite_eq_right (by rw [and_w]; omega), ite_eq_left (by rw [and_w]; omega),
        ite_eq_right (by rw [infw]; omega)]
  · rcases h with ⟨rfl, h'⟩ | ⟨h, rfl⟩
    · have w' : 0 < ExecFloat.Binary.toNatBits b ∧ ExecFloat.Binary.toNatBits b ≤ 0x7f800000 := by
        rcases h' with rfl | h'
        · rw [inf_w]; norm_num
        · have := pos_w h'; omega
      rw [ite_eq_right (good_w (Or.inl inf_w.le)), ite_eq_right (good_w (by omega)),
        ite_eq_right (by rw [and_w, inf_w]; norm_num), ite_eq_right (by rw [and_w]; omega),
        ite_eq_left (by rw [infw]; exact inf_w)]
    · have w := pos_w h
      rw [ite_eq_right (good_w (by omega)), ite_eq_right (good_w (Or.inl inf_w.le)),
        ite_eq_right (by rw [and_w]; omega), ite_eq_right (by rw [and_w, inf_w]; norm_num),
        ite_eq_right (by rw [infw]; omega), ite_eq_left (by rw [infw]; exact inf_w)]

end Mathri.Special.Beta.F32
