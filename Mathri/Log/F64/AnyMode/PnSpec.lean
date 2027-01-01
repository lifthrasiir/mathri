/-
The binary64 `log`, `log2` and `log10` of `pN` in the directed modes (`Mathri.Log.lcpFn`): faithful with the
step against the mode (`nudge`), within 4 ulps without (`lcpFn_spec`), given a faithful slow path of those
modes for the subnormal inputs. No axiom.
-/
module

public import Mathri.Log.F64.AnyMode.PnFn
public import Mathri.Log.F64.AnyMode.CrSpec
public import Mathri.Log2.Spec
import Mathri.Log.F64.CR.FastSpec
import Mathri.Log2.F64.Spec
import Mathri.Log2.F64.P1.Spec
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- At `x = 1` the main path gives a zero in the directed modes. -/
noncomputable def lcpOneOK (nudge two e : Bool) (P : LFWords) : Bool :=
  [(.down : Mode), .up, .towardZero].all fun m =>
    let w := ExecFloat.Binary.toNatBits (lcpMain m nudge two e P (d64 wOne64))
    w == 0 || w == 0x8000000000000000

/-- The bound, in ulps. -/
noncomputable def lcpU (nudge : Bool) : ℝ := if nudge then 1 else 4

theorem lcpU_ge (nudge : Bool) : 1 ≤ lcpU nudge := by cases nudge <;> norm_num [lcpU]

private theorem ulp_nn (Y : ℝ) : 0 ≤ ulp Y :=
  (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge Y)

/-- **The main path** on a normal `x`. -/
theorem lcpMain_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {nudge two e : Bool}
    {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (h2 : two = true → LFBase2 P)
    {B φ cE p0 p1 p2 p3 p4 p5 : ℚ} (hQ : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5)
    (hBL : B * L ≤ 51 / 100) (hφL : (83 / 10 * B + φ) * L ≤ 553 / 100)
    (h1 : lcpOneOK nudge two e P = true) {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) :
    Fin64 (lcpMain m nudge two e P x) ∧
      |val (lcpMain m nudge two e P x) - Real.log (val x) / L| ≤
        lcpU nudge * ulp (Real.log (val x) / L) := by
  by_cases hx1 : val x = 1
  · have h2 : ExecFloat.Binary.toNatBits (lcpMain m nudge two e P (d64 wOne64)) = 0 ∨
        ExecFloat.Binary.toNatBits (lcpMain m nudge two e P (d64 wOne64)) = 0x8000000000000000 := by
      unfold lcpOneOK at h1
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq] at h1
      rcases hm with rfl | rfl | rfl
      exacts [h1.1, h1.2.1, h1.2.2]
    rw [← lf_eq_one hx hx1] at h2
    generalize lcpMain m nudge two e P x = y at h2
    have h3 : Fin64 y ∧ val y = 0 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits y]
      rcases h2 with h | h <;> rw [h]
      · obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
        exact ⟨f, by rw [v]; norm_num⟩
      · obtain ⟨f, v⟩ := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
        exact ⟨f, by rw [v]; norm_num⟩
    refine ⟨h3.1, ?_⟩
    rw [h3.2, hx1, Real.log_one, zero_div, sub_zero, abs_zero]
    exact mul_nonneg (zero_le_one.trans (lcpU_ge _)) (ulp_nn 0)
  obtain ⟨F, hW⟩ := lcrFrontQ m hP he h2 hx hn hx1
  have hM0 := F.hM0
  have hW0 := mul_self_nonneg (val (lcrV m P x))
  have hb := hQ.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, -⟩, hφ⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have hB0' : (0 : ℝ) ≤ B := by
    have : ((0 : ℚ) : ℝ) ≤ B := by exact_mod_cast le_trans (by norm_num) hB0
    simpa using this
  have hφ' : (0 : ℝ) ≤ φ := by exact_mod_cast hφ
  obtain ⟨fh, fl, hH, eh, c1, c2⟩ := lcrTail_spec m hP he h2 hQ hx hn hx1 rfl rfl rfl rfl
  unfold lcpMain
  dsimp only
  have eh' := (abs_sub_abs_le_abs_sub (val (lcrSQ m two P x) + val (lcrT m e P (lcrV m P x))) (val (lcrH m
    (lcrSQ m two P x) (lcrT m e P (lcrV m P x))))).trans ((abs_sub_comm _ _).trans_le eh)
  generalize lcrLQ m P _ _ = l at *
  generalize lcrH m _ _ = h at *
  generalize |val (lcrSQ m two P x) + val (lcrT m e P (lcrV m P x))| = M at *
  have b1 := mul_le_mul_of_nonneg_left hW hB0'
  have b2 := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 83 / 10 * B + φ)
  have hMn : 0 ≤ M := le_trans (by norm_num) hM0
  have b3 := mul_le_mul_of_nonneg_right hBL hMn
  have b4 := mul_le_mul_of_nonneg_right hφL hMn
  have t1 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 61 := by
    rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have t2 : (2 : ℝ) ^ 11 ≤ 2 ^ (900 : ℤ) := by
    rw [show (2 : ℝ) ^ 11 = 2 ^ (11 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have k0 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val h| := t1.trans (by linarith only [eh', hM0])
  have k1 : |val h| ≤ 2 ^ (900 : ℤ) := hH.trans (le_trans (by norm_num) t2)
  have k2 : |val l| ≤ |val h| / 40 := by linarith only [c2, b1, b3, eh', hMn, hM0]
  have k3 : |val h + val l - Real.log (val x) / L| ≤ 15 / 100 / 2 ^ 53 * |val h| := by
    linarith only [c1, b2, b4, eh', hMn, hM0]
  cases nudge
  · simpa [lcpEnd, lcpU] using addM_four (m := m) fh fl k0 k1 k2 k3
  · simpa [lcpEnd, lcpU] using nudgeDD_faithful hm fh fl k0 k1 k2 k3

/-- **The whole function** in a directed mode, given a faithful slow path. -/
theorem lcpFn_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {nudge two e : Bool}
    {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (h2 : two = true → LFBase2 P)
    {B φ cE p0 p1 p2 p3 p4 p5 : ℚ} (hQ : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5)
    (hBL : B * L ≤ 51 / 100) (hφL : (83 / 10 * B + φ) * L ≤ 553 / 100)
    (h1 : lcpOneOK nudge two e P = true) {g : Fn1D}
    (hg : ∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (g.runM m x) ∧
      |val (g.runM m x) - Real.log (val x) / L| ≤ ulp (Real.log (val x) / L)) (cold name : String) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 ((lcpFn nudge two e P g cold name).runM m x) ∧
      |val ((lcpFn nudge two e P g cold name).runM m x) - Real.log (val x) / L| ≤
        lcpU nudge * ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds64 ((lcpFn nudge two e P g cold name).runM m) := by
  rw [show (lcpFn nudge two e P g cold name).runM m = lq64G (lcpMain m nudge two e P) (l64Shell (g.runM m)) from
    funext (lcpFn_runM nudge two e P g cold name m)]
  refine ⟨fun x hx hpos => ?_, lq64G_ends _ (l64Shell_ends _)⟩
  unfold lq64G
  split_ifs with hc
  · exact lcpMain_spec hm hP he h2 hQ hBL hφL h1 hx (lq64_cond hc).2
  · rw [l64Shell_pos _ hx hpos]
    obtain ⟨f, v⟩ := hg x hx hpos
    exact ⟨f, v.trans (le_mul_of_one_le_left (ulp_nn _) (lcpU_ge _))⟩

end Mathri.Log
