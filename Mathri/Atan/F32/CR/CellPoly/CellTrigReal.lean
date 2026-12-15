/-
What the direct checks of `Mathri.Atan.F32.CR.CellPoly.CellTrig` say about real numbers.

* `g25N48_eq`: `g25N48 n / 2^48 = g25 n`.
* `scellOK_sound`, `ccellOK_sound`: `arcsin x` (`arccos x`) lies strictly inside the cell `n`,
  with the margin `2^-49` of itself when the check has it.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.CellTrig
public import Mathri.F32.Cell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathri.F32.TrigEncReal
import Mathri.F32.Decode
public import Mathri.Log.F32.CR.TMDCell
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open Mathri.Log.F32.CR (wordQ wordOK val_wordOK)

namespace Mathri.Atan.F32.CR.CellPoly

open _root_.Real Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **`g25N48 n`** is `g25 n` in units of `2^-48`. -/
theorem g25N48_eq {n : ℕ} (h : 103 * 2 ^ 24 ≤ n) : ((g25N48 n : ℕ) : ℝ) / 2 ^ 48 = g25 n := by
  unfold g25N48 g25
  rw [ite_eq_right_iff.2 (fun h' => absurd h' (by omega))]
  have e : (((n / 2 ^ 24 : ℕ) : ℤ) - 151) = ((n / 2 ^ 24 - 103 : ℕ) : ℤ) - 48 := by omega
  rw [e, zpow_sub₀ (by norm_num), zpow_natCast]
  push_cast; ring_nf

/-! ### Tangent bounds -/

private theorem sin_add_le {θ δ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (hδ : 0 ≤ δ) :
    sin (θ + δ) ≤ sin θ + δ * cos θ := by
  rw [sin_add]
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [h1, pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [h0, pi_pos]) h1
  have a := mul_le_mul_of_nonneg_left (cos_le_one δ) hs
  have b := mul_le_mul_of_nonneg_left (sin_le hδ) hc
  linarith only [a, b]

private theorem sin_sub_ge {θ δ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (hδ : 0 ≤ δ) :
    sin θ - δ * cos θ - δ ^ 2 / 2 ≤ sin (θ - δ) := by
  rw [sin_sub]
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [h1, pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [h0, pi_pos]) h1
  have a := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := δ)) hs
  have b := mul_le_mul_of_nonneg_left (sin_le hδ) hc
  have c := mul_le_mul_of_nonneg_right (sin_le_one θ) (by positivity : (0 : ℝ) ≤ δ ^ 2 / 2)
  nlinarith only [a, b, c]

private theorem cos_add_ge {θ δ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) (hδ : 0 ≤ δ) :
    cos θ - δ * sin θ - δ ^ 2 / 2 ≤ cos (θ + δ) := by
  rw [cos_add]
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 h1
  have b := mul_le_mul_of_nonneg_left (sin_le hδ) hs
  have c1 := one_sub_sq_div_two_le_cos (x := δ)
  have c2 := cos_le_one δ
  have c3 := cos_le_one θ
  have c := mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 c3)
  nlinarith only [b, c, c1]

private theorem cos_sub_le {θ δ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) (hδ : 0 ≤ δ) :
    cos (θ - δ) ≤ cos θ + δ * sin θ + δ ^ 2 / 2 := by
  rw [cos_sub]
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 h1
  have b := mul_le_mul_of_nonneg_left (sin_le hδ) hs
  have c1 := one_sub_sq_div_two_le_cos (x := δ)
  have c2 := cos_le_one δ
  have c3 := neg_one_le_cos θ
  have c := mul_nonneg (sub_nonneg.2 c2) (by linarith only [c3] : (0 : ℝ) ≤ 1 + cos θ)
  nlinarith only [b, c, c1]

/-! ### The steps -/

private theorem DL_pos : (0 : ℝ) < (DL : ℝ) := by unfold DL; norm_num
private theorem DU_pos : (0 : ℝ) < (DU : ℝ) := by unfold DU; norm_num

/-- The two ends `T = θ + δ` and `U = θ' - δ'` of the checks. -/
private noncomputable def endT (mg : Bool) (n : ℕ) : ℝ :=
  (g25N48 n : ℝ) / 2 ^ 48 + (mgN mg n : ℝ) / DL

private noncomputable def endU (mg : Bool) (n : ℕ) : ℝ :=
  (g25N48 (n + 1) : ℝ) / 2 ^ 48 - (mgN mg (n + 1) : ℝ) / DU

private theorem g25N48_mono {n : ℕ} (h : 103 * 2 ^ 24 ≤ n) : g25N48 n < g25N48 (n + 1) := by
  unfold g25N48
  rcases Nat.lt_or_ge (n % 2 ^ 24 + 1) (2 ^ 24) with hl | hl
  · rw [show (n + 1) / 2 ^ 24 = n / 2 ^ 24 by omega, show (n + 1) % 2 ^ 24 = n % 2 ^ 24 + 1 by omega]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · rw [show (n + 1) / 2 ^ 24 = n / 2 ^ 24 + 1 by omega, show (n + 1) % 2 ^ 24 = 0 by omega,
      show n / 2 ^ 24 + 1 - 103 = (n / 2 ^ 24 - 103) + 1 by omega]
    generalize n / 2 ^ 24 - 103 = k
    have hm : n % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by norm_num)
    rw [show 2 ^ (k + 1) = 2 ^ k * 2 from Nat.pow_succ .., show ∀ x y : ℕ, x * (y * 2) = (x * 2) * y from fun x y => by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

/-- `T < F < U` puts `F` inside the cell `n`, with the margin when `mg`. -/
private theorem cell_of_ends {mg : Bool} {n : ℕ} (hn : 103 * 2 ^ 24 ≤ n) {F : ℝ}
    (h1 : endT mg n < F) (h2 : F < endU mg n) :
    g25 n < F ∧ F < g25 (n + 1) ∧
      (mg = true → g25 n < F - 1 / 2 ^ 49 * F ∧ F + 1 / 2 ^ 49 * F < g25 (n + 1)) := by
  rw [← g25N48_eq hn, ← g25N48_eq (by omega : 103 * 2 ^ 24 ≤ n + 1)]
  have dl0 : (0 : ℝ) ≤ (mgN mg n : ℝ) / DL := div_nonneg (Nat.cast_nonneg _) DL_pos.le
  have du0 : (0 : ℝ) ≤ (mgN mg (n + 1) : ℝ) / DU := div_nonneg (Nat.cast_nonneg _) DU_pos.le
  unfold endT at h1; unfold endU at h2
  refine ⟨by linarith only [h1, dl0], by linarith only [h2, du0], fun hm => ?_⟩
  subst hm
  simp only [mgN, ↓reduceIte, DL, DU] at h1 h2
  push_cast at h1 h2
  constructor
  · nlinarith only [h1]
  · nlinarith only [h2]

/-! ### `arcsin` -/

/-- **A passing `scellOKx`**: `arcsin (xn/xd)` lies strictly between `T` and `U`. -/
private theorem scellOKx_sound {c : SCell} {xn xd : ℕ} (h : scellOKx c xn xd = true) :
    103 * 2 ^ 24 ≤ c.n ∧ endT c.mg c.n < arcsin ((xn : ℝ) / xd) ∧
      arcsin ((xn : ℝ) / xd) < endU c.mg c.n := by
  unfold scellOKx at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hn, hT⟩, hU⟩, hxd⟩, ht1⟩, ht2⟩, c1⟩, c2⟩ := h
  refine ⟨hn, ?_⟩
  unfold endT endU
  obtain ⟨-, e1, -, e2⟩ := trigOK_sound ht1
  obtain ⟨-, e3, e4, -⟩ := trigOK_sound ht2
  simp only [pow_zero, mul_one, div_one] at e1 e2 e3 e4
  have hmono := g25N48_mono hn
  have hdl' : mgN c.mg c.n ≤ g25N48 c.n := by unfold mgN; split_ifs <;> omega
  have hdu' : mgN c.mg (c.n + 1) ≤ g25N48 (c.n + 1) := by unfold mgN; split_ifs <;> omega
  generalize g25N48 c.n = a at hT hmono e1 e2 c1 hdl' ⊢
  generalize g25N48 (c.n + 1) = b at hU hmono e3 e4 c2 hdu' ⊢
  generalize mgN c.mg c.n = dl at c1 hdl' ⊢
  generalize mgN c.mg (c.n + 1) = du at c2 hdu' ⊢
  have hxd' : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hpi := pi_gt_d2
  set θ : ℝ := (a : ℝ) / 2 ^ 48
  set θ' : ℝ := (b : ℝ) / 2 ^ 48
  set δ : ℝ := (dl : ℝ) / DL
  set δ' : ℝ := (du : ℝ) / DU
  have hθ0 : 0 ≤ θ := by positivity
  have hδ0 : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) DL_pos.le
  have hδ'0 : 0 ≤ δ' := div_nonneg (Nat.cast_nonneg _) DU_pos.le
  -- `θ + δ ≤ 3/2`, `θ' ≤ 3/2`, `δ' ≤ θ'`
  have hT' : θ + δ ≤ 3 / 2 := by
    have e : ((2 ^ 49 * a : ℕ) : ℝ) ≤ (((2 ^ 49 - 1) * (3 * 2 ^ 47) : ℕ) : ℝ) := by exact_mod_cast hT
    have ed : (dl : ℝ) ≤ a := by exact_mod_cast hdl'
    simp only [θ, δ, DL]
    push_cast [Nat.cast_sub (show 1 ≤ 2 ^ 49 by norm_num)] at e ⊢
    rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_iff₀ (by norm_num)]
    nlinarith only [e, ed]
  have hU' : θ' ≤ 3 / 2 := by
    have e : (b : ℝ) ≤ 3 * 2 ^ 47 := by exact_mod_cast hU
    simp only [θ']; rw [div_le_iff₀ (by norm_num)]; linarith only [e]
  have hδ'θ : δ' ≤ θ' := by
    have ed : (du : ℝ) ≤ b := by exact_mod_cast hdu'
    simp only [δ', θ', DU]; push_cast
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [ed, (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  -- the sines
  have hsT : sin (θ + δ) < (xn : ℝ) / xd := by
    have e := sin_add_le hθ0 (by linarith only [hT', hδ0, hpi]) hδ0
    have c1' : (((c.lo.sHi * DL + dl * c.lo.cHi) * xd : ℕ) : ℝ) < ((2 ^ 96 * DL * xn : ℕ) : ℝ) := by
      exact_mod_cast c1
    push_cast at c1'
    have hDL := DL_pos
    have k : sin θ + δ * cos θ ≤ ((c.lo.sHi : ℝ) * DL + dl * c.lo.cHi) / (2 ^ 96 * DL) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) hDL)]
      have ex : (sin θ + δ * cos θ) * (2 ^ 96 * DL) = (2 ^ 96 * sin θ) * DL + dl * (2 ^ 96 * cos θ) := by
        simp only [δ]; field_simp
      rw [ex]
      linarith only [mul_le_mul_of_nonneg_right e2 hDL.le,
        mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg (α := ℝ) dl)]
    have k2 : ((c.lo.sHi : ℝ) * DL + dl * c.lo.cHi) / (2 ^ 96 * DL) < (xn : ℝ) / xd := by
      rw [div_lt_div_iff₀ (mul_pos (by norm_num) hDL) hxd']; linarith only [c1']
    linarith only [e, k, k2]
  have hsU : (xn : ℝ) / xd < sin (θ' - δ') := by
    have hb0 : 0 ≤ θ' := by positivity
    have e := sin_sub_ge hb0 (by linarith only [hU', hpi]) hδ'0
    have c2' : ((2 ^ 97 * DU ^ 2 * xn + (2 * du * c.hi.cHi * DU + 2 ^ 96 * du ^ 2) * xd : ℕ) : ℝ) <
        ((2 * c.hi.sLo * DU ^ 2 * xd : ℕ) : ℝ) := by exact_mod_cast c2
    push_cast at c2'
    have k : (xn : ℝ) / xd < sin θ' - δ' * cos θ' - δ' ^ 2 / 2 := by
      have hc : δ' * cos θ' ≤ δ' * (c.hi.cHi / 2 ^ 96) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).2 (by linarith only [e3])) hδ'0
      have hs : (c.hi.sLo : ℝ) / 2 ^ 96 ≤ sin θ' := (div_le_iff₀ (by positivity)).2 (by linarith only [e4])
      have k3 : (xn : ℝ) / xd < c.hi.sLo / 2 ^ 96 - δ' * (c.hi.cHi / 2 ^ 96) - δ' ^ 2 / 2 := by
        simp only [δ']
        rw [div_lt_iff₀ hxd']
        have hD := DU_pos
        field_simp
        nlinarith only [c2', hD]
      linarith only [k3, hc, hs]
    linarith only [k, e]
  have h1 : (0 : ℝ) ≤ sin (θ + δ) := sin_nonneg_of_nonneg_of_le_pi (by linarith only [hθ0, hδ0])
    (by linarith only [hT', hpi])
  have hs1 := sin_le_one (θ' - δ')
  constructor
  · have := arcsin_lt_arcsin (by linarith only [h1]) hsT (by linarith only [hsU, hs1])
    rwa [arcsin_sin (by linarith only [hθ0, hδ0, hpi]) (by linarith only [hT', hpi])] at this
  · have := arcsin_lt_arcsin (by linarith only [hsT, h1]) hsU hs1
    rwa [arcsin_sin (by linarith only [hδ'θ, hpi]) (by linarith only [hU', hδ'0, hpi])] at this

/-- **A passing `scellOK`**: `arcsin x` lies strictly inside the cell `n`, with the margin when
`mg`. -/
theorem scellOK_sound {c : SCell} (h : scellOK c = true) :
    let F := arcsin (val (ExecFloat.Binary.ofNatBits c.w : Binary32))
    g25 c.n < F ∧ F < g25 (c.n + 1) ∧
      (c.mg = true → g25 c.n < F - 1 / 2 ^ 49 * F ∧ F + 1 / 2 ^ 49 * F < g25 (c.n + 1)) := by
  intro F
  simp only [scellOK, Bool.and_eq_true] at h
  obtain ⟨hw, hc⟩ := h
  obtain ⟨hn, h1, h2⟩ := scellOKx_sound hc
  have e : F = arcsin (((wordQ c.w).1 : ℝ) / (wordQ c.w).2) := by
    simp only [F]; rw [(val_wordOK hw).2]
  rw [e]
  exact cell_of_ends hn h1 h2

/-! ### `arccos` -/

/-- A passing `trigS`: `cosLo ≤ 2^96·cos θ ≤ cosHi`, `0 ≤ sin θ ≤ sHi/2^96`. -/
private theorem trigS_sound {neg : Bool} {n : ℕ} {q : Mathri.LaneGeo.RQ} (h : trigS neg n q = true) :
    ((cosLo neg q : ℤ) : ℝ) ≤ 2 ^ 96 * cos ((n : ℝ) / 2 ^ 48) ∧
      2 ^ 96 * cos ((n : ℝ) / 2 ^ 48) ≤ ((cosHi neg q : ℤ) : ℝ) ∧
      2 ^ 96 * sin ((n : ℝ) / 2 ^ 48) ≤ q.sHi := by
  unfold trigS at h
  cases neg
  · obtain ⟨e1, e2, -, e4⟩ := trigOK_sound h
    simp only [pow_zero, mul_one, div_one] at e1 e2 e4
    simp only [cosLo, cosHi, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
    exact ⟨e1, e2, e4⟩
  · obtain ⟨e1, e2, -, e4⟩ := trigNOK_sound h
    simp only [pow_zero, mul_one, div_one] at e1 e2 e4
    simp only [cosLo, cosHi, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
    exact ⟨by linarith only [e2], by linarith only [e1], e4⟩

/-- **A passing `ccellOKx`**: `arccos (X/xd)` lies strictly between `T` and `U`. -/
private theorem ccellOK2_sound {c : CCell} {X1 : ℤ} {xd1 : ℕ} {X2 : ℤ} {xd2 : ℕ}
    (h : ccellOK2 c X1 xd1 X2 xd2 = true) {x : ℝ} (hx1 : x ≤ (X1 : ℝ) / xd1)
    (hx2 : (X2 : ℝ) / xd2 ≤ x) :
    103 * 2 ^ 24 ≤ c.n ∧ endT c.mg c.n < arccos x ∧ arccos x < endU c.mg c.n := by
  unfold ccellOK2 at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hT⟩, hU⟩, hxd⟩, hxd2⟩, ht1⟩, ht2⟩, c1⟩, c2⟩ := h
  refine ⟨hn, ?_⟩
  unfold endT endU
  obtain ⟨l1, -, l3⟩ := trigS_sound ht1
  obtain ⟨-, u2, u3⟩ := trigS_sound ht2
  have hmono := g25N48_mono hn
  have hdl' : mgN c.mg c.n ≤ g25N48 c.n := by unfold mgN; split_ifs <;> omega
  have hdu' : mgN c.mg (c.n + 1) ≤ g25N48 (c.n + 1) := by unfold mgN; split_ifs <;> omega
  generalize cosLo c.nlo c.lo = cl at c1 l1
  generalize cosHi c.nhi c.hi = ch at c2 u2
  generalize g25N48 c.n = a at hT hmono l1 l3 c1 hdl' ⊢
  generalize g25N48 (c.n + 1) = b at hU hmono u2 u3 c2 hdu' ⊢
  generalize mgN c.mg c.n = dl at c1 hdl' ⊢
  generalize mgN c.mg (c.n + 1) = du at c2 hdu' ⊢
  have hxd' : (0 : ℝ) < xd1 := by exact_mod_cast hxd
  have hxd2' : (0 : ℝ) < xd2 := by exact_mod_cast hxd2
  have hpi := pi_gt_three
  set θ : ℝ := (a : ℝ) / 2 ^ 48
  set θ' : ℝ := (b : ℝ) / 2 ^ 48
  set δ : ℝ := (dl : ℝ) / DL
  set δ' : ℝ := (du : ℝ) / DU
  have hθ0 : 0 ≤ θ := by positivity
  have hδ0 : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) DL_pos.le
  have hδ'0 : 0 ≤ δ' := div_nonneg (Nat.cast_nonneg _) DU_pos.le
  have hT' : θ + δ ≤ 3 := by
    have e : ((2 ^ 49 * a : ℕ) : ℝ) ≤ (((2 ^ 49 - 1) * (3 * 2 ^ 48) : ℕ) : ℝ) := by exact_mod_cast hT
    have ed : (dl : ℝ) ≤ a := by exact_mod_cast hdl'
    simp only [θ, δ, DL]
    push_cast [Nat.cast_sub (show 1 ≤ 2 ^ 49 by norm_num)] at e ⊢
    rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_iff₀ (by norm_num)]
    nlinarith only [e, ed]
  have hU' : θ' ≤ 3 := by
    have e : (b : ℝ) ≤ 3 * 2 ^ 48 := by exact_mod_cast hU
    simp only [θ']; rw [div_le_iff₀ (by norm_num)]; linarith only [e]
  have hδ'θ : δ' ≤ θ' := by
    have ed : (du : ℝ) ≤ b := by exact_mod_cast hdu'
    simp only [δ', θ', DU]; push_cast
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [ed, (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  -- the cosines
  have hcT : (X1 : ℝ) / xd1 < cos (θ + δ) := by
    have e := cos_add_ge hθ0 (by linarith only [hT', hδ0, hpi]) hδ0
    have c1' := (Int.cast_lt (R := ℝ)).2 c1
    push_cast at c1'
    have hsn : δ * sin θ ≤ δ * (c.lo.sHi / 2 ^ 96) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hS).2 (by linarith only [l3])) hδ0
    have hcl : (cl : ℝ) / 2 ^ 96 ≤ cos θ := (div_le_iff₀ hS).2 (by linarith only [l1])
    have k3 : (X1 : ℝ) / xd1 < cl / 2 ^ 96 - δ * (c.lo.sHi / 2 ^ 96) - δ ^ 2 / 2 := by
      simp only [δ]
      rw [div_lt_iff₀ hxd']
      have hD := DL_pos
      field_simp
      nlinarith only [c1', hD]
    linarith only [k3, hsn, hcl, e]
  have hcU : cos (θ' - δ') < (X2 : ℝ) / xd2 := by
    have hb0 : 0 ≤ θ' := by positivity
    have e := cos_sub_le hb0 (by linarith only [hU', hpi]) hδ'0
    have c2' := (Int.cast_lt (R := ℝ)).2 c2
    push_cast at c2'
    have hsn : δ' * sin θ' ≤ δ' * (c.hi.sHi / 2 ^ 96) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hS).2 (by linarith only [u3])) hδ'0
    have hch : cos θ' ≤ (ch : ℝ) / 2 ^ 96 := (le_div_iff₀ hS).2 (by linarith only [u2])
    have k3 : (ch : ℝ) / 2 ^ 96 + δ' * (c.hi.sHi / 2 ^ 96) + δ' ^ 2 / 2 < (X2 : ℝ) / xd2 := by
      simp only [δ']
      rw [lt_div_iff₀ hxd2']
      have hD := DU_pos
      field_simp
      nlinarith only [c2', hD]
    linarith only [k3, hsn, hch, e]
  have c1 := neg_one_le_cos (θ' - δ')
  have c2 := cos_le_one (θ + δ)
  replace hcT : x < cos (θ + δ) := lt_of_le_of_lt hx1 hcT
  replace hcU : cos (θ' - δ') < x := lt_of_lt_of_le hcU hx2
  constructor
  · have := arccos_lt_arccos (by linarith only [c1, hcU]) hcT c2
    rwa [arccos_cos (by linarith only [hθ0, hδ0]) (by linarith only [hT', hpi])] at this
  · have := arccos_lt_arccos c1 hcU (by linarith only [hcT, c2])
    rwa [arccos_cos (by linarith only [hδ'θ]) (by linarith only [hU', hδ'0, hpi])] at this

/-- **A passing `ccellOK`**: `arccos x` lies strictly inside the cell `n`, with the margin when
`mg`. -/
theorem ccellOK_sound {c : CCell} (h : ccellOK c = true) :
    let F := arccos (val (ExecFloat.Binary.ofNatBits c.w : Binary32))
    g25 c.n < F ∧ F < g25 (c.n + 1) ∧
      (c.mg = true → g25 c.n < F - 1 / 2 ^ 49 * F ∧ F + 1 / 2 ^ 49 * F < g25 (c.n + 1)) := by
  intro F
  simp only [ccellOK, ccellOKx, Bool.and_eq_true] at h
  obtain ⟨hw, hc⟩ := h
  obtain ⟨hn, h1, h2⟩ := ccellOK2_sound hc le_rfl le_rfl
  have e : F = arccos ((((if Nat.ble (2 ^ 31) c.w then -1 else 1) *
      ((wordQ (c.w % 2 ^ 31)).1 : ℤ) : ℤ) : ℝ) / (wordQ (c.w % 2 ^ 31)).2) := by
    simp only [F]; rw [(Mathri.F32.of_decodes hw).2]
    congr 1
    split_ifs <;> push_cast <;> ring
  rw [e]
  exact cell_of_ends hn h1 h2


/-- **A passing `csegOK`**: every `x` of the sign `neg` with `|x|` between the words `alo` and `ahi`
has `arccos x` in the cell `n` with the margin. -/
theorem csegOK_sound {s : CSeg} (h : csegOK s = true) {y : ℝ}
    (h1 : val (ExecFloat.Binary.ofNatBits s.alo : Binary32) ≤ y)
    (h2 : y ≤ val (ExecFloat.Binary.ofNatBits s.ahi : Binary32)) :
    let F := arccos ((if s.neg then -1 else 1) * y)
    g25 s.c.n < F - 1 / 2 ^ 49 * F ∧ F + 1 / 2 ^ 49 * F < g25 (s.c.n + 1) := by
  intro F
  simp only [csegOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨hlo, hhi⟩, -⟩, -⟩, hmg⟩, hc⟩ := h
  rw [(val_wordOK hlo).2] at h1
  rw [(val_wordOK hhi).2] at h2
  have hc' : ∃ X1 xd1 X2 xd2, ccellOK2 s.c X1 xd1 X2 xd2 = true ∧
      (if s.neg then -1 else 1) * y ≤ (X1 : ℝ) / xd1 ∧ (X2 : ℝ) / xd2 ≤ (if s.neg then -1 else 1) * y := by
    cases hn : s.neg <;> rw [hn] at hc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    · exact ⟨_, _, _, _, hc, by push_cast; linarith only [h2], by push_cast; linarith only [h1]⟩
    · refine ⟨_, _, _, _, hc, ?_, ?_⟩ <;> push_cast <;> rw [neg_div] <;> linarith only [h1, h2]
  obtain ⟨X1, xd1, X2, xd2, hc, hx1, hx2⟩ := hc'
  obtain ⟨hn, e1, e2⟩ := ccellOK2_sound hc hx1 hx2
  exact (cell_of_ends hn e1 e2).2.2 hmg


/-- **A passing `segCover`**: each word from `a0` up to `H` lies in a segment or is listed. -/
theorem segCover_sound {listed : ℕ → Bool} :
    ∀ {a0 : ℕ} {segs : List CSeg} {H : ℕ}, segCover listed a0 segs H = true →
      ∀ a, a0 ≤ a → a ≤ H → (∃ s ∈ segs, s.alo ≤ a ∧ a ≤ s.ahi) ∨ listed a = true
  | a0, [], H, h, a, h1, h2 => by
    simp only [segCover, List.all_eq_true, List.mem_range'_1] at h
    exact Or.inr (h a ⟨h1, by omega⟩)
  | a0, s :: ss, H, h, a, h1, h2 => by
    simp only [segCover, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1, Nat.ble_eq] at h
    obtain ⟨⟨hl, hs⟩, hr⟩ := h
    rcases Nat.lt_or_ge a s.alo with h3 | h3
    · exact Or.inr (hl a ⟨h1, by omega⟩)
    rcases Nat.lt_or_ge s.ahi a with h4 | h4
    · rcases segCover_sound hr a (by omega) h2 with ⟨t, ht, ht'⟩ | hl'
      · exact Or.inl ⟨t, List.mem_cons_of_mem _ ht, ht'⟩
      · exact Or.inr hl'
    · exact Or.inl ⟨s, List.mem_cons_self .., h3, h4⟩

end Mathri.Atan.F32.CR.CellPoly
