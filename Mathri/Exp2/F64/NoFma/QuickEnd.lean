/-
The ends of the first stages of the binary64 `exp`, `exp10` and `exp2` without FMA, on `t` and `q` with
`t + t·q ≈ Y` (`Mathri.Exp2.PnKer`). `t·q` is below `2^-9·t`, so its rounding costs only `2^-62·t`:

* `quickEndN_spec`, the rounding test of `_cr`: `p = t·q`, `y = t + p`, `d = (t - y) + p` exactly
  `t + p - y` (Fast2Sum), and `y` is `RN(Y)` if `y + d·C` rounds to it, `C = 1 + c`
  (`Mathri.Exp2.resTest`);
* `nbrN_spec`, the neighbour test of `_in` (`Mathri.F64.nbr_ab`) on `t + p`.
-/
module

public import Mathri.Exp2.F64.PnEnd
public import Mathri.F64.NbrIR
public import Mathri.IR.Cold
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickTest
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The models and the programs -/

/-- `y = RN(t + RN(t·q))` when it passes the rounding test with the factor `C`, else `z`. -/
def quickEndNF (C : Nat) (t q z : Binary64) : Binary64 :=
  let p := t * q
  let y := t + p
  let d := (t - y) + p
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y + d * d64 C)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) then y else z

/-- The ends of `t + RN(t·q)`. -/
def nbrNF (K : BitVec 64) (t q : Binary64) : Binary64 × Binary64 := nbrAB K t t (t * q)

/-- `quickEndNF`, `slow` on `[d, y, p, …]`. -/
def quickEndNIR (C : Nat) {Γ : List Ty} (t q : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64) : Exp Γ .f64 :=
  -- p: [p, …]
  .let_ (.mul64 (.var t) (.var q))
  -- y: [y, p, …]
  (.let_ (.add64 (.var t.succ) (v# 0))
  -- d: [d, y, p, …]
  (.let_ (.add64 (.sub64 (.var t.succ.succ) (v# 0)) (v# 1))
    (.ite (.eq (.bits64 (.add64 (v# 1) (.mul64 (v# 0) (.f64 C)))) (.bits64 (v# 1))) (v# 1) slow)))

/-- `nbrNF` with the test, `slow` on `[hi, lo, w, p, …]`. -/
def nbrNIR (K : BitVec 64) {Γ : List Ty} (t q : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp Γ (.tup [.f64, .f64]) :=
  .let_ (.mul64 (.var t) (.var q)) (nbrABIR K t.succ t.succ .zero slow)

theorem quickEndNIR_eval (C : Nat) {Γ : List Ty} (t q : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64} (ρ : Env Γ) {z : Binary64}
    (hz : ∀ a b c, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c ρ))) = z) :
    (quickEndNIR C t q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      quickEndNF C (ρ.get t) (ρ.get q) z := by
  simp only [quickEndNIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  rfl

theorem nbrNIR_eval (K : BitVec 64) {Γ : List Ty} (t q : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a b c d, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons d ρ)))) = (z.1, z.2, ())) :
    (nbrNIR K t q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSelS (nbrNF K (ρ.get t) (ρ.get q)) z).1,
        (nbrSelS (nbrNF K (ρ.get t) (ρ.get q)) z).2, ()) := by
  unfold nbrNIR
  simp only [Exp.evalP]
  rw [nbrABIR_eval K _ _ _ _ (fun a b c => hz a b c _)]
  rfl

/-! ## The value -/

/-- `t + RN(t·q)` against `Y`. -/
private theorem pnKer_mul {t q : Binary64} {Y δ : ℝ} (h : PnKer t q Y δ 1) (hδ : δ ≤ 1000)
    (hY : (2 : ℝ) ^ (-959 : ℤ) ≤ Y) :
    Fin64 t ∧ Fin64 (t * q) ∧ (2 : ℝ) ^ (-960 : ℤ) ≤ val t ∧ val t ≤ 2 ^ (1001 : ℤ) ∧
      |val (t * q)| ≤ 11 / 10000 * val t ∧
      |val t + val (t * q) - Y| ≤ (δ + 2) / 2 ^ 63 * val t := by
  obtain ⟨V, T, ρ, k, fq, ft, fm, vT, hk1, hk2, t1, t2, hYl, hm, hV⟩ :
      ∃ (V T ρ : ℝ) (k : ℤ), Fin64 q ∧ Fin64 t ∧ Fin64 (t * q) ∧ T = val t ∧ -1000 ≤ k ∧ k ≤ 1000 ∧
        2 ^ k ≤ T ∧ T ≤ 2 * 2 ^ k ∧ Y ≤ 101 / 100 * T ∧ |val (t * q)| ≤ 11 / 10000 * T ∧
        |T + val (t * q) - Y| ≤ (δ + 2) / 2 ^ 63 * T := by
    obtain ⟨ρ, k, ft, fq, hk1, hk2, t1, t2, hY1, hq, fm, hm, hV, hρ⟩ := pnKer_prod h (.inr rfl) (hδ.trans (by norm_num))
    have hρ0 : ρ = 0 := hρ.resolve_right fun h => absurd h.1 one_ne_zero
    rw [hρ0, add_zero] at hV
    have hk := two_zpow_pos k
    have hT : 0 < val t := hk.trans_le t1
    refine ⟨0, val t, 0, k, fq, ft, fm, rfl, hk1, hk2, t1, t2, ?_, hm, hV⟩
    have h1 : (δ + 2) / 2 ^ 63 * val t ≤ 1 / 1000 * val t :=
      mul_le_mul_of_nonneg_right (by linarith only [hδ]) hT.le
    linarith only [(abs_le.1 hV).1, (abs_le.1 hm).2, h1, hT]
  subst vT
  refine ⟨ft, fm, ?_, ?_, hm, hV⟩
  · have e : (2 : ℝ) ^ (-959 : ℤ) = 2 ^ (-960 : ℤ) * 2 := by
      rw [show (-959 : ℤ) = -960 + 1 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    rw [e] at hY
    linarith only [hY, hYl, two_zpow_pos (-960)]
  · refine t2.trans ?_
    have h1 : (2 : ℝ) ^ k ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    have e : (2 : ℝ) ^ (1001 : ℤ) = 2 * 2 ^ (1000 : ℤ) := by
      rw [show (1001 : ℤ) = 1 + 1000 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    rw [e]; linarith only [h1]

/-! ## The rounding test -/

private theorem big1001 : (2 : ℝ) ^ (1001 : ℤ) * 3 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1001 : ℤ) * 2 ^ (22 : ℤ) by
    rw [← zpow_add₀ (by norm_num)]; norm_num]
  exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le

/-- **The rounding test without FMA**: `RN(Y)`, if `z`, the result when the test fails, is. -/
theorem quickEndN_spec {C : ℕ} {c δ : ℚ} (hC : decodes C (1 + c) = true) (hc1 : 1 / 2 ^ 8 ≤ c)
    (hc2 : c ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1000)
    (hδ : (δ + 2) / 2 ^ 63 * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54))
    {t q z : Binary64} {Y : ℝ} (h : PnKer t q Y δ 1) (hY : (2 : ℝ) ^ (-959 : ℤ) ≤ Y)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (quickEndNF C t q z) ∧ val (quickEndNF C t q z) = Model.roundAt fmt Y := by
  have hbig := big1001
  have h1001 := two_zpow_pos 1001
  obtain ⟨ft, fp, ht1, ht2, hp, hV⟩ := pnKer_mul h (by exact_mod_cast hδ1) hY
  have ht0 : 0 < val t := (two_zpow_pos _).trans_le ht1
  obtain ⟨fC, vC⟩ := of_decodes hC
  push_cast at vC
  have hc1' : (1 : ℝ) / 2 ^ 8 ≤ c := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have hc2' : (c : ℝ) ≤ 1 := by exact_mod_cast hc2
  have hδ0' : (0 : ℝ) ≤ δ := by exact_mod_cast hδ0
  have hδ' : ((δ : ℝ) + 2) / 2 ^ 63 * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54) := by
    have := (Rat.cast_le (K := ℝ)).2 hδ; push_cast at this; exact this
  unfold quickEndNF
  dsimp only
  set p := t * q
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have hη : η ≤ val t / 2 ^ 75 := by
    have h1 : η = 2 ^ (-1000 : ℤ) / 2 ^ 75 := by unfold η; norm_num
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-960 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [h1]; exact div_le_div_of_nonneg_right (h2.trans ht1) (by norm_num)
  -- y
  have fy : Fin64 (t + p) := add_fin ft fp (by
    rw [abs_le]; constructor <;> linarith only [p1, p2, ht0, ht2, hbig, h1001])
  have vy := add_val fy
  have ey := roundAt_err (val t + val p)
  have hpos : |val t + val p| = val t + val p := abs_of_pos (by linarith only [p1, ht0])
  rw [← vy, u_val, hpos] at ey
  set y := t + p
  obtain ⟨y1, y2⟩ := abs_le.1 ey
  have hy1 : val t * (1 - 12 / 10000) ≤ val y := by linarith only [y1, p1, p2, hη, ht0]
  have hy2 : val y ≤ val t * (1 + 12 / 10000) := by linarith only [y2, p1, p2, hη, ht0]
  have hy0 : 0 < val y := by linarith only [hy1, ht0]
  -- t - y, exactly
  have fs : Fin64 (t - y) := sub_fin ft fy (by
    rw [abs_le]; constructor <;> linarith only [hy1, hy2, ht0, ht2, hbig, h1001])
  have vs : val (t - y) = val t - val y := by
    rw [sub_val fs]
    exact sterbenz (onGrid_val ft) (onGrid_val fy) (by linarith only [hy1, ht0])
      (by linarith only [hy2, ht0])
  -- d = t + p - y, exactly
  have gd : OnGrid (val t + val p - val y) := by
    rw [vy]; exact add_err_onGrid (onGrid_val ft) (onGrid_val fp)
  have ed : val (t - y) + val p = val t + val p - val y := by rw [vs]; ring
  have hda : |val t + val p - val y| ≤ val t / 100 := by
    rw [abs_le]; constructor <;> linarith only [p1, p2, hy1, hy2, ht0]
  have fd : Fin64 (t - y + p) := add_fin fs fp (by
    rw [ed]; exact hda.trans (by linarith only [ht2, ht0, hbig, h1001]))
  have vd : val (t - y + p) = val t + val p - val y := by
    rw [add_exact fd (by rw [ed]; exact gd), ed]
  set d := t - y + p
  set V := val t + val p with hVd
  -- d·C
  have hC1 : (1 : ℝ) ≤ 1 + c := by linarith only [hc1', (by positivity : (0 : ℝ) < 1 / 2 ^ 8)]
  have hC2 : (1 : ℝ) + c ≤ 2 := by linarith only [hc2']
  have hdC : |val d * val (d64 C)| ≤ val t / 50 := by
    rw [vC, abs_mul, abs_of_nonneg (by linarith only [hC1] : (0 : ℝ) ≤ 1 + c), vd]
    have := mul_le_mul hda hC2 (by linarith only [hC1]) (by linarith only [ht0])
    linarith only [this]
  have fm : Fin64 (d * d64 C) := mul_fin fd fC (hdC.trans (by linarith only [ht2, ht0, hbig, h1001]))
  have em := roundAt_err (val d * val (d64 C))
  rw [← mul_val fm, vC] at em
  split_ifs with hb
  · refine ⟨fy, ?_⟩
    obtain ⟨fw, vw⟩ := val_of_word_eq fy hb
    rw [add_val fw] at vw
    have hy900 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val y := by
      have h2 : (2 : ℝ) ^ (-1000 : ℤ) * 2 ≤ 2 ^ (-960 : ℤ) := by
        rw [show (2 : ℝ) ^ (-960 : ℤ) = 2 ^ (-1000 : ℤ) * 2 ^ (40 : ℤ) by
          rw [← zpow_add₀ (by norm_num)]; norm_num]
        exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
      linarith only [h2, ht1, hy1, ht0]
    have hCp : (0 : ℝ) < 1 + c := by linarith only [hC1]
    refine (resTest (V := V) (d := val (d * d64 C) / (1 + c)) (c := c)
      (ε := (δ + 2) / 2 ^ 63 * (1002 / 1000)) (onGrid_val fy) hy900 hc1' hc2' (by positivity) hδ'
      (hV.trans ?_) ?_ ?_).symm
    · have : val t ≤ 1002 / 1000 * val y := by linarith only [hy1, ht0]
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ((δ : ℝ) + 2) / 2 ^ 63)
      linarith only [this]
    · rw [vd] at em
      rw [show val (d * d64 C) / (1 + c) - (V - val y) =
        (val (d * d64 C) - (V - val y) * (1 + c)) / (1 + c) by field_simp, abs_div,
        abs_of_pos hCp, div_le_iff₀ hCp]
      refine em.trans ?_
      rw [abs_mul, abs_of_pos hCp]
      have : η ≤ η * (1 + c) := le_mul_of_one_le_right (by positivity) hC1
      linarith only [this]
    · rw [mul_div_cancel₀ _ hCp.ne']; exact vw
  · exact hz

/-! ## The neighbour test -/

/-- **The neighbour test without FMA.** -/
theorem nbrN_spec {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {t q : Binary64} {Y δ : ℝ} (h : PnKer t q Y δ 1) (hδ1 : δ ≤ 1000)
    (hY : (2 : ℝ) ^ (-959 : ℤ) ≤ Y) (hδ : (δ + 2) / 2 ^ 63 + 115 / 100 / 2 ^ 63 ≤ (D : ℝ) / 2 ^ 107)
    (ho : nbrOKS (nbrNF K t q).1 (nbrNF K t q).2) :
    EnclX (nbrNF K t q).1 (nbrNF K t q).2 Y := by
  obtain ⟨ft, fp, ht1, ht2, hp, hV⟩ := pnKer_mul h hδ1 hY
  have ht0 : 0 < val t := (two_zpow_pos _).trans_le ht1
  have ha : |val t| = val t := abs_of_pos ht0
  unfold nbrNF at ho ⊢
  refine nbr_abW (ε := (δ + 2) / 2 ^ 63) (κ := 11 / 10000) hK hD0 hD ft ft fp (by rwa [ha])
    (by rw [ha]; linarith only [ht0]) (by rwa [ha]) (by norm_num) (by rwa [ha]) (by rwa [ha]) ?_ ho
  rw [ha]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hδ) ht0.le
  norm_num

end Mathri.Exp2
