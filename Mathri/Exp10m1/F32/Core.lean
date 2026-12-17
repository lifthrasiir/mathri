/-
The table path of the binary32 `exp10m1` kernel in any rounding mode (`x1CoreM`): from the word of
`s` holding `k` and `r ≈ ρ`, `y = (te - 1) + te·(q + TL)` is within `2^-49·|F|` of
`F = 2^(k/64 + ρ) - 1` when `|F| ≥ 1/32`.

    te = TH[j]·2^⌊k/64⌋ = A            exactly
    q  = r·Q(r) ≈ 2^ρ - 1 = G           (`q_err`)
    TL ≈ τ = 2^(j/64)/TH[j] - 1         (`x1TLOK`, from `T0h + T0l ≈ 2^(j/64)`)
    y  ≈ A(1 + τ)(1 + G) - 1            (`core_total`)
-/
module

public import Mathri.Exp10m1.F32.Fn
public import Mathri.Exp10m1.F32.Poly
public import Mathri.Exp2.F64.Table
import Mathri.Exp10m1.F32.CoreErr
import Mathri.Exp2.F32.Red
import Mathri.Exp2.F32.Kernel
import Mathri.F64.Mode
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `TL[j]` within `2^-105` of `T0l[j]/T0h[j]`, and at most `2^-52`. -/
def x1TLOK (H L T : List (BitVec 64)) : Bool :=
  T.length == 64 && (List.range 64).all fun j =>
    match ExecFloat.Binary.toRat? (tabW T j), ExecFloat.Binary.toRat? (tabW H j),
      ExecFloat.Binary.toRat? (tabW L j) with
    | some t, some h, some l => decide (|t - l / h| ≤ 1 / 2 ^ 105) && decide (|t| ≤ 1 / 2 ^ 52)
    | _, _, _ => false

theorem x1TL_spec {H L T : List (BitVec 64)} (h : x1TLOK H L T = true) {j : ℕ} (hj : j < 64) :
    T.length = 64 ∧ Fin64 (tabW T j) ∧
      |val (tabW T j) - val (tabW L j) / val (tabW H j)| ≤ 1 / 2 ^ 105 ∧
      |val (tabW T j)| ≤ 1 / 2 ^ 52 := by
  unfold x1TLOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hT, h⟩ := h
  have hj' := h j hj
  generalize ht : ExecFloat.Binary.toRat? (tabW T j) = o at hj'
  generalize hh : ExecFloat.Binary.toRat? (tabW H j) = o1 at hj'
  generalize hl : ExecFloat.Binary.toRat? (tabW L j) = o2 at hj'
  cases o with
  | none => exact absurd hj' (by simp)
  | some qt =>
  cases o1 with
  | none => exact absurd hj' (by simp)
  | some qh =>
  cases o2 with
  | none => exact absurd hj' (by simp)
  | some ql =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
    have ft : Fin64 (tabW T j) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (tabW T j)) ht
    have vt : val (tabW T j) = qt := ExecFloat.Binary.toReal_of_toRat?_eq_some ht
    have vh : val (tabW H j) = qh := ExecFloat.Binary.toReal_of_toRat?_eq_some hh
    have vl : val (tabW L j) = ql := ExecFloat.Binary.toReal_of_toRat?_eq_some hl
    refine ⟨hT, ft, ?_, ?_⟩
    · rw [vt, vh, vl]
      have := (Rat.cast_le (K := ℝ)).2 hj'.1; push_cast at this; exact this
    · rw [vt]
      have := (Rat.cast_le (K := ℝ)).2 hj'.2; push_cast at this; exact this

/-- The data of the table path. -/
structure X1TabInst (W : X1Words) (L : List (BitVec 64)) (cQ : List ℚ) : Prop where
  dec : List.Forall₂ (fun w c => decodes w c = true) W.Q cQ
  bnd : ∀ c ∈ cQ, |c| ≤ 8
  ne : cQ ≠ []
  hB : hornerB (1 / 63) cQ ≤ 7 / 10
  hE : hornerE (1 / 63) cQ ≤ 1 / 2 ^ 52
  poly : QPolyOK cQ (1 / 2 ^ 54)
  tab : e64TabOK W.TH L 64 (19785 / 10000) = true
  tl : x1TLOK W.TH L W.TL = true

set_option maxHeartbeats 4000000 in
/-- **The table path in any mode.** -/
theorem x1Core_spec (m : Mode) {W : X1Words} {L : List (BitVec 64)} {cQ : List ℚ}
    (hI : X1TabInst W L cQ) {w : ℕ} (hw : w < 2 ^ 64) {k : ℤ} (hk1 : -10240 ≤ k) (hk2 : k ≤ 8320)
    (hbits : (w : ℤ) % 4503599627370496 = 2251799813685248 + k)
    {r : Binary64} (hrf : Fin64 r) (hra : |val r| ≤ 1 / 63) {ρ : ℝ} (hρ : |ρ| ≤ 1 / 63)
    (hrρ : |val r - ρ| ≤ |ρ| / 2 ^ 52 + 1 / 2 ^ 70)
    (hF : 1 / 32 ≤ |(2 : ℝ) ^ ((k : ℝ) / 64 + ρ) - 1|) :
    Fin64 (x1CoreM m W (BitVec.ofNat 64 w) r) ∧
      |val (x1CoreM m W (BitVec.ofNat 64 w) r) - ((2 : ℝ) ^ ((k : ℝ) / 64 + ρ) - 1)| ≤
        1 / 2 ^ 49 * |(2 : ℝ) ^ ((k : ℝ) / 64 + ρ) - 1| := by
  obtain ⟨e, hke, he1, he2, hsc, hj⟩ := e2_bits w hw k hk1 hk2 hbits
  set j := w % 64 with hjd
  have hj64 : j < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hTl, -, hT⟩ := e64Tab_spec (by norm_num) hI.tab
  obtain ⟨fh, fl, hh1, hh2, hlh, hhl⟩ := hT j hj64
  obtain ⟨hTLl, ftl, htl1, htl2⟩ := x1TL_spec hI.tl hj64
  set h := val (tabW W.TH j) with hhd
  set l := val (tabW W.TL j) with htld
  set l0 := val (tabW L j) with hl0d
  have hTab : x1Tab W.TH (BitVec.ofNat 64 w) = tabW W.TH j := by
    unfold x1Tab; rw [hTl, hj]
  have hTabL : x1Tab W.TL (BitVec.ofNat 64 w) = tabW W.TL j := by
    unfold x1Tab; rw [hTLl, hj]
  obtain ⟨hscf, hscv⟩ := e2Scale_spec e he1 he2
  have hScale : e2ScaleF (BitVec.ofNat 64 w) =
      (ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) : Binary64) := by
    unfold e2ScaleF; rw [hsc]
  set sc : Binary64 := ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) with hscd
  -- te = h·2^e, exactly
  have h2e : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have h2e1 : (2 : ℝ) ^ e ≤ 2 ^ (130 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he2
  have hh2' : h ≤ 2 := by have : ((19785 / 10000 : ℚ) : ℝ) ≤ 2 := by norm_num
                          linarith only [hh2, this]
  have hgr : OnGrid (h * val sc) := by
    rw [hscv]
    exact onGrid_mul_pow (onGrid_val fh) (by rw [abs_of_pos (by linarith only [hh1])]; exact hh1) he1
  obtain ⟨htef, htev0⟩ := mulM_exact m fh hscf (by
    rw [hscv, abs_mul, abs_of_pos h2e, abs_of_pos (by linarith only [hh1])]
    calc h * 2 ^ e ≤ 2 * 2 ^ (130 : ℤ) := mul_le_mul hh2' h2e1 h2e.le (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num) hgr
  set te := ExecFloat.Binary.mul (tabW W.TH j) sc m with hted
  set A := h * 2 ^ e with hAd
  have htev : val te = A := by rw [htev0, hscv]
  have hA0 : 0 < A := mul_pos (by linarith only [hh1]) h2e
  have hA1 : A ≤ 2 ^ (131 : ℤ) := by
    calc h * 2 ^ e ≤ 2 * 2 ^ (130 : ℤ) := mul_le_mul hh2' h2e1 h2e.le (by norm_num)
      _ = 2 ^ (131 : ℤ) := by norm_num
  -- the polynomial
  have hR : |val r| ≤ ((1 / 63 : ℚ) : ℝ) := by push_cast; exact hra
  obtain ⟨hPf, hPe⟩ := hornerM_err m (R := 1 / 63) (by norm_num) (by norm_num) hrf hR hI.dec
    hI.bnd hI.ne
  have hE : ((hornerE (1 / 63) cQ : ℚ) : ℝ) ≤ 1 / 2 ^ 52 := by
    have := (Rat.cast_le (K := ℝ)).2 hI.hE; push_cast at this ⊢; exact this
  have hHb : |hornerR (val r) cQ| ≤ 7 / 10 := by
    have h1 := hornerR_le (R := 1 / 63) (by norm_num) (by push_cast; exact hra) cQ
    have := (Rat.cast_le (K := ℝ)).2 hI.hB; push_cast at this h1 ⊢; linarith only [this, h1]
  set P := hornerM m r W.Q with hPd
  have hPH : |val P - hornerR (val r) cQ| ≤ 1 / 2 ^ 52 := hPe.trans hE
  have hPa : |val P| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val P) (hornerR (val r) cQ)
    have : (1 : ℝ) / 2 ^ 52 ≤ 1 / 4 := by norm_num
    linarith
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  obtain ⟨hqf, hqe, hqa⟩ := rm_mul m hrf hPf (A := 1 / 63) (B := 1) hra hPa (by norm_num)
  rw [hu] at hqe
  set q := mul64M m r P with hqd
  have hqp := qPoly_real hI.poly hra
  push_cast at hqp
  have hqG := q_err hρ hrρ hqp hPH hHb hqe
  -- w = q + TL
  obtain ⟨hwf, hwe, hwa⟩ := rm_add m hqf ftl (A := 2) (B := 1)
    (hqa.trans (by norm_num)) (htl2.trans (by norm_num)) (by norm_num)
  rw [hu] at hwe
  set w' := add64M m q (tabW W.TL j) with hw'd
  -- b = te·w
  have hAw : |val te * val w'| ≤ 2 ^ (1023 : ℤ) := by
    rw [htev, abs_mul, abs_of_pos hA0]
    calc A * |val w'| ≤ 2 ^ (131 : ℤ) * (2 * (2 + 1) + 1) :=
          mul_le_mul hA1 hwa (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨hbf, hbe⟩ := mulM_err m htef hwf hAw
  rw [htev, hu] at hbe
  set b := ExecFloat.Binary.mul te w' m with hbd
  -- d = te - 1
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at v1
  have hA1' : |val te - val (f64w wOne64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [htev, v1]
    have : |A - 1| ≤ A + 1 := by rw [abs_le]; constructor <;> linarith only [hA0]
    have : A + 1 ≤ 2 ^ (1023 : ℤ) := by
      have : (2 : ℝ) ^ (131 : ℤ) + 1 ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [hA1, this]
    linarith
  obtain ⟨hdf, hde⟩ := subM_err m htef f1 hA1'
  rw [htev, v1, hu] at hde
  set d := sub64M m te (f64w wOne64) with hdd
  -- y = d + b
  have hba : |val b| ≤ 2 ^ (140 : ℤ) := by
    have := abs_le_of_sub hbe
    have h1 : |A * val w'| ≤ 2 ^ (131 : ℤ) * 7 := by
      rw [abs_mul, abs_of_pos hA0]
      exact mul_le_mul hA1 (hwa.trans (by norm_num)) (abs_nonneg _) (by positivity)
    have h2 : 1 / 2 ^ 52 * |A * val w'| ≤ 2 ^ (131 : ℤ) * 7 :=
      (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans h1
    have h3 : 2 * η ≤ 1 := by unfold η; norm_num
    have : (2 : ℝ) ^ (131 : ℤ) * 7 + 2 ^ (131 : ℤ) * 7 + 1 ≤ 2 ^ (140 : ℤ) := by norm_num
    linarith
  have hda : |val d| ≤ 2 ^ (133 : ℤ) := by
    have := abs_le_of_sub hde
    have h1 : |A - 1| ≤ 2 ^ (131 : ℤ) + 1 := by
      rw [abs_le]; constructor <;> linarith only [hA0, hA1]
    have h2 : 1 / 2 ^ 52 * |A - 1| ≤ 2 ^ (131 : ℤ) + 1 :=
      (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans h1
    have h3 : 2 * η ≤ 1 := by unfold η; norm_num
    have : (2 : ℝ) ^ (131 : ℤ) + 1 + (2 ^ (131 : ℤ) + 1) + 1 ≤ 2 ^ (133 : ℤ) := by norm_num
    linarith
  obtain ⟨hyf, hye⟩ := addM_err m hdf hbf (by
    refine (abs_add_le _ _).trans ?_
    have : (2 : ℝ) ^ (133 : ℤ) + 2 ^ (140 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hba, hda])
  rw [hu] at hye
  have hK : x1CoreM m W (BitVec.ofNat 64 w) r = ExecFloat.Binary.add d b m := by
    unfold x1CoreM; dsimp only; rw [hTab, hScale, hTabL]
  rw [hK]
  refine ⟨hyf, ?_⟩
  -- F = A(1 + τ)(1 + G) - 1
  set S := (2 : ℝ) ^ ((j : ℝ) / 64) with hSd
  have hh0 : 0 < h := by linarith only [hh1]
  set τ := S / h - 1 with hτd
  have hkj : (k : ℝ) / 64 + ρ = (e : ℝ) + ((j : ℝ) / 64 + ρ) := by
    have : (k : ℝ) = 64 * e + j := by exact_mod_cast hke
    rw [this]; ring
  have hFe : (2 : ℝ) ^ ((k : ℝ) / 64 + ρ) - 1 = A * (1 + τ) * (1 + ((2 : ℝ) ^ ρ - 1)) - 1 := by
    rw [hkj, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int, hτd,
      hAd]
    field_simp
    ring
  -- τ and TL
  have hSl : |h + l0 - S| ≤ (h + l0) / 2 ^ 100 := hhl
  have hl0 : |l0| ≤ h / 2 ^ 53 := hlh
  have hτ : |τ| ≤ 1 / 2 ^ 52 := by
    have e1 : τ = (S - h) / h := by rw [hτd]; field_simp
    rw [e1, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    have : |S - h| ≤ |l0| + (h + l0) / 2 ^ 100 := by
      have e2 : S - h = l0 - (h + l0 - S) := by ring
      rw [e2]; exact (abs_sub _ _).trans (by linarith only [hSl])
    have hl1 := (abs_le.1 hl0)
    have : (h + l0) / 2 ^ 100 ≤ 2 * h / 2 ^ 100 := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith only [hl1.2, hh0]
    have : h / 2 ^ 53 + 2 * h / 2 ^ 100 ≤ 1 / 2 ^ 52 * h := by nlinarith only [hh0]
    linarith
  have hτl : |l - τ| ≤ 1 / 2 ^ 99 := by
    have e1 : l - τ = (l - l0 / h) + (h + l0 - S) / h := by rw [hτd]; field_simp; ring
    rw [e1]
    have := abs_add_le (l - l0 / h) ((h + l0 - S) / h)
    have h2 : |(h + l0 - S) / h| ≤ (h + l0) / 2 ^ 100 / h := by
      rw [abs_div, abs_of_pos hh0]; exact div_le_div_of_nonneg_right hSl hh0.le
    have hl1 := (abs_le.1 hl0)
    have h3 : (h + l0) / 2 ^ 100 / h ≤ (1 + 1 / 2 ^ 53) / 2 ^ 100 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hl1.2, hh0]
    have : (1 : ℝ) / 2 ^ 105 + (1 + 1 / 2 ^ 53) / 2 ^ 100 ≤ 1 / 2 ^ 99 := by norm_num
    linarith
  have hG := (two_rpow_G hρ).1
  rw [hFe] at hF ⊢
  exact core_total hA0 rfl hF hG hτ hτl hqG hwe hbe hde hye

end Mathri.Exp10m1
