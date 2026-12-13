/-
**The accurate path of `atan2f` rounds right**: on the binary64 values `0 < a ≤ b` of binary32
`|y|`, `|x|` with `Q = a/b ≥ 2^-61` (`≥ 2^-27` for `θ` alone), `Y/X = Q` exactly (`a2_ratio`), `θ` is
within `2^-139·atan(Q)·F + 8` of `atan(Q)·F` (`Mathri.Atan.arc_theta_gen`), `V` within
`2^-130·G·F` of `G·F` for the magnitude `G` of the branch (`Mathri.Atan.arc_comb_id`, `arc_comb_sub`,
`arc_comb_add`), and `arcOut32 V false` is the word of `RN(G)` when `G` passes the
table-maker's-dilemma bound `2^-k`, `k ≤ 130` (`Mathri.Atan2.arcOut32_round`).
-/
module

public import Mathri.Atan2.F32.CR.Lin
public import Mathri.Atan2.F32.Kernel
import Mathri.Atan.F64.CR.AccSpecSin
import Mathri.Atan.F64.CR.AccSpecErr
public import Mathri.Atan.F64.CR.AccInst
import Mathri.Atan.F64.CR.LinPre
import Mathri.Atan2.F32.Tiny

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.Atan (ArcAccData ArcAccInst aF arcM arcE arcTheta arc_theta_gen arc_comb_id
  arc_comb_sub arc_comb_add)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The words of `a` and `b` -/

/-- A positive normal binary64 from its word: `a = M·2^(E - 1075)`, `E ≥ 1`. -/
private theorem a2_word {a : Binary64} (hf : Fin64 a) (ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a) :
    1 ≤ arcE (ExecFloat.Binary.toNatBits a) ∧ arcE (ExecFloat.Binary.toNatBits a) ≤ 2046 ∧
      val a = (arcM (ExecFloat.Binary.toNatBits a) : ℝ) *
        2 ^ ((arcE (ExecFloat.Binary.toNatBits a) : ℤ) - 1075) := by
  obtain ⟨hs, hE, hv⟩ := word_pos hf ha
  set w := ExecFloat.Binary.toNatBits a
  have hE' : arcE w = w / 2 ^ 52 := by unfold arcE; rw [Nat.mod_eq_of_lt hs]
  have hfin := (fin_iff_word64 a).1 hf
  refine ⟨by rw [hE']; exact hE, by rw [hE']; omega, ?_⟩
  rw [hv, hE']
  unfold wordAbs arcM
  rfl

/-- `2^m·M` with `2^52 ≤ M < 2^53` lies in `[2^(m+52), 2^(m+53))`. -/
private theorem a2_bin {M : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 53) (m : ℤ) :
    (2 : ℝ) ^ (m + 52) ≤ (M : ℝ) * 2 ^ m ∧ (M : ℝ) * 2 ^ m < 2 ^ (m + 53) := by
  have hp := zpow_pos (by norm_num : (0 : ℝ) < 2) m
  have e1 : (2 : ℝ) ^ (m + 52) = 2 ^ 52 * 2 ^ m := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have e2 : (2 : ℝ) ^ (m + 53) = 2 ^ 53 * 2 ^ m := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have h1' : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast h1
  have h2' : (M : ℝ) < 2 ^ 53 := by exact_mod_cast h2
  rw [e1, e2]
  exact ⟨mul_le_mul_of_nonneg_right h1' hp.le, mul_lt_mul_of_pos_right h2' hp⟩

/-- **`Y/X = a/b` exactly**, for `0 < a ≤ b` normal with `a/b ≥ 2^-61`: `E_a ≤ E_b ≤ E_a + 61`. -/
private theorem a2_ratio {a b : Binary64} (haf : Fin64 a) (hbf : Fin64 b) (ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a)
    (hab : val a ≤ val b) (hQ : 1 / 2 ^ 61 ≤ val a / val b) :
    arcE (ExecFloat.Binary.toNatBits a) ≤ arcE (ExecFloat.Binary.toNatBits b) ∧
      a2Y (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) ≤
        a2X (ExecFloat.Binary.toNatBits b) ∧
      a2Y (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) < 2 ^ 192 ∧
      0 < a2Y (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) ∧
      (a2Y (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) : ℝ) /
        a2X (ExecFloat.Binary.toNatBits b) = val a / val b := by
  have hb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b := ha.trans hab
  obtain ⟨-, -, hva⟩ := a2_word haf ha
  obtain ⟨-, -, hvb⟩ := a2_word hbf hb
  set wa := ExecFloat.Binary.toNatBits a
  set wb := ExecFloat.Binary.toNatBits b
  set Ea := arcE wa
  set Eb := arcE wb
  have hMa := Mathri.Atan.arcM_lt wa
  have hMb := Mathri.Atan.arcM_lt wb
  have hMa1 : 2 ^ 52 ≤ arcM wa := by unfold arcM; omega
  have hMb1 : 2 ^ 52 ≤ arcM wb := by unfold arcM; omega
  obtain ⟨a1, a2⟩ := a2_bin hMa1 hMa ((Ea : ℤ) - 1075)
  obtain ⟨b1, b2⟩ := a2_bin hMb1 hMb ((Eb : ℤ) - 1075)
  rw [← hva] at a1 a2
  rw [← hvb] at b1 b2
  have hb0 : 0 < val b := lt_of_lt_of_le (zpow_pos (by norm_num) _) hb
  -- `E_a ≤ E_b`
  have hle : Ea ≤ Eb := by
    by_contra h
    have : (2 : ℝ) ^ ((Eb : ℤ) - 1075 + 53) ≤ 2 ^ ((Ea : ℤ) - 1075 + 52) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [this, a1, b2, hab]
  -- `E_b ≤ E_a + 61`
  have hle2 : Eb ≤ Ea + 61 := by
    by_contra h
    have e : (2 : ℝ) ^ ((Ea : ℤ) - 1075 + 53) ≤ 1 / 2 ^ 61 * 2 ^ ((Eb : ℤ) - 1075 + 52) := by
      rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hQ' : 1 / 2 ^ 61 * val b ≤ val a := by rwa [le_div_iff₀ hb0] at hQ
    have := mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 61)
    linarith only [this, hQ', a2, e]
  -- the exponent of `Y`
  have hs : arcE wa + 1023 - arcE wb - 885 = Ea + 138 - Eb := by omega
  have hY : (a2Y wa wb : ℝ) = arcM wa * 2 ^ ((Ea : ℤ) + 138 - Eb) := by
    unfold a2Y; rw [hs]; push_cast
    rw [← zpow_natCast]; congr 2; push_cast [Nat.cast_sub (by omega : Eb ≤ Ea + 138)]; ring
  have hX : (a2X wb : ℝ) = arcM wb * 2 ^ (138 : ℤ) := by unfold a2X; push_cast; norm_num
  have hXp : (0 : ℝ) < a2X wb := by rw [hX]; positivity
  have hratio : (a2Y wa wb : ℝ) / a2X wb = val a / val b := by
    rw [hY, hX, hva, hvb, div_eq_div_iff (by positivity) (by positivity)]
    have : (2 : ℝ) ^ ((Ea : ℤ) + 138 - Eb) * 2 ^ ((Eb : ℤ) - 1075) =
        2 ^ (138 : ℤ) * 2 ^ ((Ea : ℤ) - 1075) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; ring
    linear_combination (arcM wa : ℝ) * arcM wb * this
  have hQ1 : val a / val b ≤ 1 := (div_le_one hb0).2 hab
  have hYX : (a2Y wa wb : ℝ) ≤ a2X wb := by
    have := hratio ▸ hQ1
    rwa [div_le_one hXp] at this
  have hYX' : a2Y wa wb ≤ a2X wb := by exact_mod_cast hYX
  have hX2 := (Mathri.Atan2.a2X_bnd wb).2
  have hY0 : 0 < a2Y wa wb := by unfold a2Y; positivity
  exact ⟨hle, hYX', by norm_num [aF] at hX2; omega, hY0, hratio⟩

/-! ## The accurate path -/

/-- `atan Q ≥ Q/2` on `[0, 1]`. -/
theorem atan_half {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) : Q / 2 ≤ arctan Q := by
  have h := Mathri.Real.div_one_add_sq_le_arctan h0
  have : Q / 2 ≤ Q / (1 + Q ^ 2) :=
    div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith only [h0, h1])
  linarith only [this, h]

/-- **The value of the accurate path of `atan2f`**, on the words of `0 < a ≤ b` with
`Q = a/b ≥ 2^-61` (and `Q ≥ 2^-27` for `x > 0`, `|y| ≤ |x|`): `A2Pre` holds, and `V` is within
`2^-130·G·2^190` of `G·2^190`, `2^-50 ≤ G ≤ 3.9`. -/
theorem a2fV_spec {D : ArcAccData} (hD : ArcAccInst D) {a b : Binary64} (haf : Fin64 a)
    (hbf : Fin64 b) (ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a) (hab : val a ≤ val b)
    (hQ : 1 / 2 ^ 61 ≤ val a / val b) (xpos inv : Bool)
    (hQ27 : xpos = true → inv = false → 1 / 2 ^ 27 ≤ val a / val b) :
    A2Pre D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) (!xpos) inv ∧
      1 / 2 ^ 50 ≤ a2fG xpos inv (val a / val b) ∧ a2fG xpos inv (val a / val b) ≤ 39 / 10 ∧
      |(a2fV D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) (!xpos) inv : ℝ) -
        a2fG xpos inv (val a / val b) * 2 ^ 190| ≤ a2fG xpos inv (val a / val b) * 2 ^ 190 / 2 ^ 130 := by
  obtain ⟨hle, hYX, hY192, hY0, hratio⟩ := a2_ratio haf hbf ha hab hQ
  set wa := ExecFloat.Binary.toNatBits a
  set wb := ExecFloat.Binary.toNatBits b
  set Q := val a / val b with hQd
  have hb0 : 0 < val b := lt_of_lt_of_le (zpow_pos (by norm_num) _) (ha.trans hab)
  have hQ0 : 0 < Q := lt_of_lt_of_le (by norm_num) hQ
  have hQ1 : Q ≤ 1 := (div_le_one hb0).2 hab
  obtain ⟨hX1, hX2⟩ := Mathri.Atan2.a2X_bnd wb
  have hθ := arc_theta_gen hD hX1 hX2 hY0 hYX hratio hQ0 hQ1 (by rw [sub_self, abs_zero]; positivity)
  set θ := arcTheta D (a2X wb) (a2Y wa wb) with hθd
  set φ := arctan Q with hφd
  have hθ' : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8 := by
    have : φ * 2 ^ 190 / 2 ^ 140 * 2 = φ * 2 ^ 190 / 2 ^ 139 := by ring
    rw [← this]; exact hθ
  have hφ0 : 0 ≤ φ := Real.arctan_nonneg.2 hQ0.le
  have hφ1 : φ ≤ π / 4 := Mathri.Real.arctan_le_pi_div_four hQ1
  have hφh := atan_half hQ0.le hQ1
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  obtain ⟨hP1, hP2⟩ := Mathri.Atan.arc_pi' hD
  -- the value and its bound, by branch
  obtain ⟨f, hfG, hf0, hf1, hV⟩ : ∃ f : ℝ, a2fG xpos inv Q = f ∧ 1 / 2 ^ 50 ≤ f ∧ f ≤ 39 / 10 ∧
      |(a2fV D wa wb (!xpos) inv : ℝ) - f * 2 ^ 190| ≤ f * 2 ^ 190 / 2 ^ 130 := by
    cases xpos <;> cases inv
    · -- `x < 0`, `|y| ≤ |x|`: `2·PI2 - θ`
      obtain ⟨hl, hb'⟩ := arc_comb_sub hφ1 (by linarith only [hpi]) hθ' hP2
      have hl' : θ ≤ 2 * D.PI2 := Nat.cast_le.1 hl
      refine ⟨π - φ, rfl, by linarith only [hφ1, hpi], by linarith only [hφ0, hpi4], ?_⟩
      have e : a2fV D wa wb (!false) false = 2 * D.PI2 - θ := by
        simp only [a2fV, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, hθd]
      rw [e, Nat.cast_sub hl']; exact hb'
    · -- `x < 0`, `|y| > |x|`: `PI2 + θ`
      have hb' := arc_comb_add hφ0 le_rfl hθ' hP1
      refine ⟨π / 2 + φ, rfl, by linarith only [hφ0, hpi], by linarith only [hφ1, hpi4], ?_⟩
      have e : a2fV D wa wb (!false) true = D.PI2 + θ := rfl
      rw [e]; push_cast; exact hb'
    · -- `x > 0`, `|y| ≤ |x|`: `θ`
      have hQ27' := hQ27 rfl rfl
      have hφ28 : 1 / 2 ^ 28 ≤ φ := by linarith only [hφh, hQ27']
      refine ⟨φ, rfl, le_trans (by norm_num) hφ28, by linarith only [hφ1, hpi4], ?_⟩
      have e : a2fV D wa wb (!true) false = θ := rfl
      rw [e]; exact arc_comb_id hφ28 hθ'
    · -- `x > 0`, `|y| > |x|`: `PI2 - θ`
      obtain ⟨hl, hb'⟩ := arc_comb_sub hφ1 le_rfl hθ' hP1
      have hl' : θ ≤ D.PI2 := Nat.cast_le.1 hl
      refine ⟨π / 2 - φ, rfl, by linarith only [hφ1, hpi], by linarith only [hφ0, hpi4], ?_⟩
      have e : a2fV D wa wb (!true) true = D.PI2 - θ := by
        simp only [a2fV, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, hθd]
      rw [e, Nat.cast_sub hl']; exact hb'
  have hV' := abs_le.1 hV
  have hlo : 2 ^ 130 ≤ a2fV D wa wb (!xpos) inv := by
    have : (2 : ℝ) ^ 130 ≤ a2fV D wa wb (!xpos) inv := by linarith only [hV'.1, hf0]
    exact_mod_cast this
  have hhi : a2fV D wa wb (!xpos) inv < 2 ^ 192 := by
    have : (a2fV D wa wb (!xpos) inv : ℝ) < 2 ^ 192 := by linarith only [hV'.2, hf1]
    exact_mod_cast this
  rw [hfG]
  exact ⟨⟨hle, hYX, hY192, hlo, hhi⟩, hf0, hf1, hV⟩

/-- **The accurate path of `atan2f`**, on the words of `0 < a ≤ b` with `Q = a/b ≥ 2^-61` (and
`Q ≥ 2^-27` for `x > 0`, `|y| ≤ |x|`): `A2Pre` holds, and the word is that of `RN(G)` under the
bound `2^-k` of the table-maker's dilemma. -/
theorem a2fAcc_spec {D : ArcAccData} (hD : ArcAccInst D) {a b : Binary64} (haf : Fin64 a)
    (hbf : Fin64 b) (ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a) (hab : val a ≤ val b)
    (hQ : 1 / 2 ^ 61 ≤ val a / val b) (xpos inv : Bool)
    (hQ27 : xpos = true → inv = false → 1 / 2 ^ 27 ≤ val a / val b) {k : ℕ} (hk : k ≤ 130)
    (hT : Model.roundAt F32.fmt (a2fG xpos inv (val a / val b) - |a2fG xpos inv (val a / val b)| / 2 ^ k) =
      Model.roundAt F32.fmt (a2fG xpos inv (val a / val b) + |a2fG xpos inv (val a / val b)| / 2 ^ k)) :
    A2Pre D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) (!xpos) inv ∧
      F32.Fin32 (ExecFloat.Binary.ofNatBits
        (a2fAcc D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) (!xpos) inv) : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits
        (a2fAcc D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) (!xpos) inv) : Binary32) =
        Model.roundAt F32.fmt (a2fG xpos inv (val a / val b)) := by
  obtain ⟨hP, hf0, hf1, hV⟩ := a2fV_spec hD haf hbf ha hab hQ xpos inv hQ27
  exact ⟨hP, arcOut32_round hk hf0 hf1 hV (by simp) hT⟩

end Mathri.Atan2
