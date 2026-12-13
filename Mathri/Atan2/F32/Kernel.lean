/-
The general case of `atan2f` (`Mathri.Atan2.a2fGen`) on finite `x ≠ 0`, `y ≠ 0`: with
`F = atan(|y|/|x|)` for `x > 0` and `π - atan(|y|/|x|)` for `x < 0` (the magnitude of `atan2(y, x)`),
it is either the word of `RN(F)` (the tiny branch) or the tail on `r` within `atB F` of `F`.
-/
module

public import Mathri.Atan2.F32.Fn
import Mathri.Atan2.F32.Tiny
public import Mathri.Atan.F32.AsinKer
public import Mathri.Atan.F32.AtanKer
import Mathri.Real.Atan2
import Mathri.F32.EFT
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atan2

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ofW wordOf)
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.Atan (AtWords AtInst atKF wOne wPI2 wPI atB QOk out_K out_sub out_add atK_zero ofW_spec
  abs_spec wPI2_spec wPI_spec wOne_spec sign_nonneg sign_nonpos pos_ge η_tiny roundAt_zero big1023
  atK_zero)

set_option maxRecDepth 20000

/-! ## Binary32 words in order -/

/-- A zero exponent field: `|x| = frac·2^-149`. -/
private theorem abs_of_word0 {x : Binary32} (h0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0) :
    |F32.val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (-149 : ℤ) := by
  obtain ⟨m, hm⟩ : ∃ m : Model F32.fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  obtain ⟨-, hE, hF⟩ := F32.fields_of_word m
  have he : m.expField = 0 := hE.trans (hb ▸ h0)
  have hv : F32.val x = m.toReal := by rw [← hm]; rfl
  rw [hv, hb, ← hF]
  have h255 : F32.fmt.expAllOnesNat = 255 := by decide
  have hms : FloatFormat.ieeeMinSubnormalExponent F32.fmt = -149 := by decide
  rw [Model.toReal_eq, Model.toDyadic?, ite_eq_left F32.fmt_ieee, Model.ieeeToDyadic?]
  have hc : (Model.IEEE.isNaN m || Model.IEEE.isInfinite m) = false := by
    simp only [Model.IEEE.isNaN, Model.IEEE.isInfinite, h255, he]; simp
  rw [hc]
  simp only [Bool.false_eq_true, ite_false, he, hms, beq_self_eq_true, ite_true]
  have hsig : |(if m.signBit = true then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  cases hz : (m.fracField == 0)
  · simp only [Bool.false_eq_true, ite_false]
    rw [Model.Dyadic.toReal_mk]
    simp only [bpow, binaryRadix, Radix.toReal]
    rw [abs_mul, abs_mul, hsig, one_mul, Nat.abs_cast,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ)) _)]
    norm_num
  · have : m.fracField = 0 := by simpa using hz
    simp [this]

/-- **Word order is magnitude order** on finite binary32 values. -/
theorem abs_mono32 {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31) :
    |F32.val x| ≤ |F32.val y| := by
  set wx := ExecFloat.Binary.toNatBits x
  set wy := ExecFloat.Binary.toNatBits y
  have p149 := F32.two_zpow_pos (-149)
  by_cases hy0 : wy / 2 ^ 23 % 256 = 0
  · have hx0 : wx / 2 ^ 23 % 256 = 0 := by omega
    rw [abs_of_word0 hx0, abs_of_word0 hy0]
    have : wx % 2 ^ 23 ≤ wy % 2 ^ 23 := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) p149.le
  have hyv := Mathri.Atan.abs_of_word hy hy0
  set ey := wy / 2 ^ 23 % 256
  have hlo : (2 : ℝ) ^ ((ey : ℤ) - 127) ≤ |F32.val y| := by
    rw [hyv]
    have e : (2 : ℝ) ^ ((ey : ℤ) - 127) = 2 ^ 23 * 2 ^ ((ey : ℤ) - 150) := by
      rw [show (ey : ℤ) - 127 = 23 + ((ey : ℤ) - 150) by ring, zpow_add₀ (by norm_num)]; norm_num
    rw [e]
    have : ((2 ^ 23 : ℕ) : ℝ) ≤ ((2 ^ 23 + wy % 2 ^ 23 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    rw [Nat.cast_pow, Nat.cast_ofNat] at this
    exact mul_le_mul_of_nonneg_right this (F32.two_zpow_pos _).le
  by_cases hx0 : wx / 2 ^ 23 % 256 = 0
  · refine (Mathri.Atan.abs_lt_of_exp0 hx0).le.trans (le_trans ?_ hlo)
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hxv := Mathri.Atan.abs_of_word hx hx0
  set ex := wx / 2 ^ 23 % 256
  by_cases he : ex = ey
  · rw [hxv, hyv, he]
    have : 2 ^ 23 + wx % 2 ^ 23 ≤ 2 ^ 23 + wy % 2 ^ 23 := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (F32.two_zpow_pos _).le
  · have hlt : ex < ey := by omega
    refine le_trans ?_ hlo
    rw [hxv]
    have e : (2 : ℝ) ^ ((ex : ℤ) - 126) = 2 ^ 24 * 2 ^ ((ex : ℤ) - 150) := by
      rw [show (ex : ℤ) - 126 = 24 + ((ex : ℤ) - 150) by ring, zpow_add₀ (by norm_num)]; norm_num
    have h1 : ((2 ^ 23 + wx % 2 ^ 23 : ℕ) : ℝ) ≤ 2 ^ 24 := by
      have : 2 ^ 23 + wx % 2 ^ 23 ≤ 2 ^ 24 := by omega
      exact_mod_cast this
    calc ((2 ^ 23 + wx % 2 ^ 23 : ℕ) : ℝ) * 2 ^ ((ex : ℤ) - 150)
        ≤ 2 ^ 24 * 2 ^ ((ex : ℤ) - 150) := mul_le_mul_of_nonneg_right h1 (F32.two_zpow_pos _).le
      _ = 2 ^ ((ex : ℤ) - 126) := e.symm
      _ ≤ 2 ^ ((ey : ℤ) - 127) := zpow_le_zpow_right₀ (by norm_num) (by omega)

/-! ## The quotient -/

/-- `RN64` keeps `Q ≥ 2^-k` for a power of two. -/
private theorem rn_ge_pow {Q : ℝ} (k : ℕ) (hk : k ≤ 1000) (h : 1 / 2 ^ k ≤ Q) :
    1 / (2 : ℝ) ^ k ≤ Model.roundAt fmt Q := by
  have hg : OnGrid (1 / (2 : ℝ) ^ k) := by
    refine ⟨1, -(k : ℤ), by rw [zpow_neg, zpow_natCast]; ring, by norm_num, by omega⟩
  calc 1 / (2 : ℝ) ^ k = Model.roundAt fmt (1 / 2 ^ k) := (roundAt_of_onGrid hg).symm
    _ ≤ Model.roundAt fmt Q := Model.roundAt_mono fmt h

/-- `RN64` keeps `Q ≤ 2^-k` for a power of two. -/
private theorem rn_le_pow {Q : ℝ} (k : ℕ) (hk : k ≤ 1000) (h : Q ≤ 1 / 2 ^ k) :
    Model.roundAt fmt Q ≤ 1 / (2 : ℝ) ^ k := by
  have hg : OnGrid (1 / (2 : ℝ) ^ k) := by
    refine ⟨1, -(k : ℤ), by rw [zpow_neg, zpow_natCast]; ring, by norm_num, by omega⟩
  calc Model.roundAt fmt Q ≤ Model.roundAt fmt (1 / 2 ^ k) := Model.roundAt_mono fmt h
    _ = 1 / (2 : ℝ) ^ k := roundAt_of_onGrid hg

/-- The quotient of positive binary32 values `a ≤ b`: `q0 = RN64(a/b)` is finite, within `u` of
`Q = a/b` (and `η` of it), at most `1`, and `Q ≥ 2^-277`. -/
theorem quot_spec {a b : Binary64} (haf : Fin64 a) (hbf : Fin64 b) (hag : F32.OnGrid (val a))
    (ha0 : 0 < val a) (hb0 : 0 < val b) (hb1 : val b < 2 ^ (128 : ℤ)) (hab : val a ≤ val b) :
    Fin64 (a / b) ∧ val (a / b) = Model.roundAt fmt (val a / val b) ∧
      |val (a / b) - val a / val b| ≤ u * (val a / val b) + η ∧ val (a / b) ≤ 1 ∧
      1 / 2 ^ 277 ≤ val a / val b ∧ val a / val b ≤ 1 := by
  have hQ1 : val a / val b ≤ 1 := (div_le_one hb0).2 hab
  have hQ0 : 0 < val a / val b := div_pos ha0 hb0
  have hqf : Fin64 (a / b) := div_fin haf hbf hb0.ne' (by
    rw [big1023, abs_of_pos hQ0]; linarith only [hQ1, show (1 : ℝ) ≤ 2 ^ 1023 by norm_num])
  have hqv := div_val hbf hqf
  refine ⟨hqf, hqv, ?_, ?_, ?_, hQ1⟩
  · rw [hqv]; have := roundAt_err (val a / val b); rwa [abs_of_pos hQ0] at this
  · rw [hqv]
    have g1 : OnGrid (1 : ℝ) := ⟨1, 0, by simp, by norm_num, by norm_num⟩
    calc Model.roundAt fmt (val a / val b) ≤ Model.roundAt fmt 1 := Model.roundAt_mono fmt hQ1
      _ = 1 := roundAt_of_onGrid g1
  · have ha := pos_ge hag ha0
    rw [le_div_iff₀ hb0]
    have : (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 := by norm_num
    rw [this] at hb1
    calc 1 / 2 ^ 277 * val b ≤ 1 / 2 ^ 277 * 2 ^ 128 := by
          exact mul_le_mul_of_nonneg_left hb1.le (by norm_num)
      _ = 1 / 2 ^ 149 := by norm_num
      _ ≤ val a := ha

/-- Away from the clamp (`q0 ≥ 2^-60`), `q0` is fit for the core. -/
private theorem quot_ok {q : Binary64} {Q : ℝ} (hf : Fin64 q) (hq1 : val q ≤ 1) (hQ1 : Q ≤ 1)
    (he : |val q - Q| ≤ u * Q + η) (h60 : 1 / 2 ^ 60 ≤ val q) : QOk q Q ∧ 1 / 2 ^ 61 ≤ Q := by
  have hu : u = 1 / 9007199254740992 := by norm_num
  have hη := η_tiny
  have hlo := (abs_le.1 he).1
  have hhi := (abs_le.1 he).2
  have hQ0 : 1 / 2 ^ 61 ≤ Q := by
    generalize η = E at hη hlo hhi
    generalize u = U at hu hlo hhi
    subst hu
    by_contra hc; push Not at hc
    nlinarith only [hc, hhi, h60, hη]
  refine ⟨⟨hf, by linarith only [h60], hq1, Or.inr ?_, ?_, by linarith only [hQ0], hQ1⟩, hQ0⟩
  · linarith only [h60, hη]
  · generalize η = E at hη hlo hhi he ⊢
    generalize u = U at hu hlo hhi he ⊢
    subst hu
    have : E ≤ 19 / 10 * (1 / 9007199254740992) * Q := by nlinarith only [hQ0, hη]
    rw [abs_le]; constructor <;> linarith only [this, hlo, hhi]

/-! ## Constants -/

private theorem w2m26_spec : Fin64 (f64w w2m26) ∧ val (f64w w2m26) = 1 / 2 ^ 26 := by
  obtain ⟨f, v⟩ := of_decodes (w := w2m26) (q := 1 / 67108864) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem w2m60_spec : Fin64 (f64w w2m60) ∧ val (f64w w2m60) = 1 / 2 ^ 60 := by
  obtain ⟨f, v⟩ := of_decodes (w := w2m60) (q := 1 / 1152921504606846976) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem zero_spec : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-! ## The clamp: `q = 0`, `r = C` -/

/-- `C ∓ K` with `K = 0` and `Q < 2^-60`, against `c₀ ∓ atan Q`. -/
private theorem clamp_C {C k : Binary64} {c0 Q : ℝ} (hCf : Fin64 C) (hC : |val C - c0| ≤ c0 / 2 ^ 54)
    (hc0 : Real.pi / 2 ≤ c0) (hc1 : c0 ≤ Real.pi) (hkf : Fin64 k) (hk : val k = 0) (hQ0 : 0 ≤ Q)
    (hQ : Q < 1 / 2 ^ 60) :
    (Fin64 (C - k) ∧ |val (C - k) - (c0 - Real.arctan Q)| ≤ atB (c0 - Real.arctan Q)) ∧
      (Fin64 (C + k) ∧ |val (C + k) - (c0 + Real.arctan Q)| ≤ atB (c0 + Real.arctan Q)) := by
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  have hA0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 hQ0
  have hA1 : Real.arctan Q ≤ Q := Real.arctan_le_self hQ0
  have hCa := abs_le.1 hC
  have hCb : |val C| ≤ 8 := by rw [abs_le]; constructor <;> linarith only [hCa, hc0, hc1, hp3, hp4]
  have hg := onGrid_val hCf
  have h8 : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hsf : Fin64 (C - k) := sub_fin hCf hkf (by rw [hk, sub_zero]; linarith only [hCb, h8])
  have haf : Fin64 (C + k) := add_fin hCf hkf (by rw [hk, add_zero]; linarith only [hCb, h8])
  have hsv : val (C - k) = val C := by rw [sub_exact hsf (by rw [hk, sub_zero]; exact hg), hk, sub_zero]
  have hav : val (C + k) = val C := by rw [add_exact haf (by rw [hk, add_zero]; exact hg), hk, add_zero]
  unfold atB
  refine ⟨⟨hsf, ?_⟩, ⟨haf, ?_⟩⟩
  · rw [hsv, abs_le]; constructor <;> linarith only [hCa, hc0, hp3, hA0, hA1, hQ]
  · rw [hav, abs_le]; constructor <;> linarith only [hCa, hc0, hp3, hA0, hA1, hQ]

/-! ## The general case on `a ≤ b` -/

/-- The magnitude of `atan2` by `xpos`, `inv` on `Q = a/b`. -/
noncomputable def a2fG (xpos inv : Bool) (Q : ℝ) : ℝ :=
  if xpos then (if inv then Real.pi / 2 - Real.arctan Q else Real.arctan Q)
  else (if inv then Real.pi / 2 + Real.arctan Q else Real.pi - Real.arctan Q)

/-- The general case after the choice of `a`, `b`. -/
def a2fBodyA {α : Type} (W : AtWords) (tiny : Binary64 → α)
    (tl : Binary64 → Binary64 → Binary64 → Bool → Bool → α) (a b : Binary64) (xpos inv : Bool) : α :=
  let q0 := a / b
  if decide ((if xpos then (if inv then f64w wOne else q0) else f64w wOne) < f64w w2m26) then
    tiny q0
  else
    let q := if decide (q0 < f64w w2m60) then f64w 0 else q0
    tl (a2fR W xpos inv q) a b xpos inv

private theorem a2fGen_body {α : Type} (W : AtWords) (tiny : Binary64 → α)
    (tl : Binary64 → Binary64 → Binary64 → Bool → Bool → α) (ux ax ay : BitVec 32) :
    a2fGenA W tiny tl ux ax ay = a2fBodyA W tiny tl
      (ofW (if decide (ax.toNat < ay.toNat) then ax else ay))
      (ofW (if decide (ax.toNat < ay.toNat) then ay else ax))
      (decide (ux.toNat < (0x80000000#32).toNat)) (decide (ax.toNat < ay.toNat)) := rfl

/-- The word of the binary64 below `q`, as the program computes it. -/
theorem pred_word {q : Binary64} (h : 1 ≤ ExecFloat.Binary.toNatBits q) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) - 1#64).toNat =
      ExecFloat.Binary.toNatBits q - 1 := by
  have := toNatBits_lt64 q
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt this]
  omega

/-- **The general case on `0 < a ≤ b`**: the tiny branch (`x > 0`, `|y| ≤ |x|`, `q0 = RN64(a/b)`
below `2^-26`) calls `tiny q0`, every other branch calls the tail on `r` within `atB G` of `G`. -/
theorem a2fBodyA_cases {α : Type} {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (tiny : Binary64 → α) (tl : Binary64 → Binary64 → Binary64 → Bool → Bool → α) {a b : Binary64}
    (haf : Fin64 a) (hbf : Fin64 b) (hag : F32.OnGrid (val a))
    (ha0 : 0 < val a) (hb1 : val b < 2 ^ (128 : ℤ)) (hab : val a ≤ val b) (xpos inv : Bool) :
    (xpos = true ∧ inv = false ∧ val a / val b < 1 / 2 ^ 26 ∧ (2 : ℝ) ^ (-300 : ℤ) ≤ val a / val b ∧
      Fin64 (a / b) ∧ val (a / b) = Model.roundAt fmt (val a / val b) ∧
      1 ≤ ExecFloat.Binary.toNatBits (a / b) ∧ a2fBodyA W tiny tl a b xpos inv = tiny (a / b)) ∨
    ∃ r : Binary64, Fin64 r ∧
      |val r - a2fG xpos inv (val a / val b)| ≤ atB (a2fG xpos inv (val a / val b)) ∧
      (1 / 2 ^ 61 ≤ val a / val b ∨ r = a2fR W xpos inv (f64w 0)) ∧
      (xpos = true → inv = false → 1 / 2 ^ 27 ≤ val a / val b) ∧
      a2fBodyA W tiny tl a b xpos inv = tl r a b xpos inv := by
  have hb0 : 0 < val b := lt_of_lt_of_le ha0 hab
  obtain ⟨hqf, hqv, hqe, hq1, hQlo, hQ1⟩ := quot_spec haf hbf hag ha0 hb0 hb1 hab
  set Q := val a / val b with hQd
  have hQ0 : 0 < Q := div_pos ha0 hb0
  obtain ⟨f26, v26⟩ := w2m26_spec
  obtain ⟨f60, v60⟩ := w2m60_spec
  obtain ⟨fOne, vOne⟩ := wOne_spec
  have hone : decide (f64w wOne < f64w w2m26) = false := by
    rw [decide_eq_false_iff_not, lt_iff fOne f26, vOne, v26]; norm_num
  unfold a2fBodyA
  -- the tiny branch
  by_cases ht : xpos = true ∧ inv = false ∧ val (a / b) < 1 / 2 ^ 26
  · obtain ⟨hx, hi, hlt⟩ := ht
    subst hx hi
    left
    have hdec : decide ((a / b) < f64w w2m26) = true := by
      rw [decide_eq_true_iff, lt_iff hqf f26, v26]; exact hlt
    have hQ26 : Q < 1 / 2 ^ 26 := by
      by_contra hc; push Not at hc
      have := rn_ge_pow 26 (by norm_num) hc
      rw [← hqv] at this; linarith only [this, hlt]
    have hw : 1 ≤ ExecFloat.Binary.toNatBits (a / b) := by
      have := (word_pos hqf (le_trans (by norm_num) (le_trans (rn_ge_pow 277 (by norm_num) hQlo)
        (le_of_eq hqv.symm)))).2.1
      omega
    exact ⟨rfl, rfl, hQ26, le_trans (by norm_num) hQlo, hqf, hqv, hw,
      by simp only [Bool.false_eq_true, hdec, ↓reduceIte]⟩
  · -- not tiny
    have hdec : decide ((if xpos then (if inv then f64w wOne else a / b) else f64w wOne) <
        f64w w2m26) = false := by
      cases xpos <;> cases inv <;> simp only [ite_true, Bool.false_eq_true, ite_false, hone]
      rw [decide_eq_false_iff_not, lt_iff hqf f26, v26]
      exact fun h => ht ⟨rfl, rfl, h⟩
    right
    simp only [hdec, Bool.false_eq_true, ite_false]
    have h27 : xpos = true → inv = false → 1 / 2 ^ 27 ≤ Q := by
      intro hx hi
      by_contra h; push Not at h
      have := rn_le_pow 27 (by norm_num) h.le
      rw [← hqv] at this
      exact ht ⟨hx, hi, lt_of_le_of_lt this (by norm_num)⟩
    by_cases hc : val (a / b) < 1 / 2 ^ 60
    · -- the clamp
      have hcd : decide ((a / b) < f64w w2m60) = true := by
        rw [decide_eq_true_iff, lt_iff hqf f60, v60]; exact hc
      simp only [hcd, ite_true]
      have hQ60 : Q < 1 / 2 ^ 60 := by
        by_contra h; push Not at h
        have := rn_ge_pow 60 (by norm_num) h
        rw [← hqv] at this; linarith only [this, hc]
      obtain ⟨zf, zv⟩ := zero_spec
      obtain ⟨kf, kv⟩ := atK_zero hI zf zv
      obtain ⟨fP2, vP2⟩ := wPI2_spec
      obtain ⟨fP, vP⟩ := wPI_spec
      have hp3 := Real.pi_gt_three
      have c2 := clamp_C fP2 vP2 (le_refl _) (by linarith only [hp3]) kf kv hQ0.le hQ60
      have c1 := clamp_C fP vP (by linarith only [hp3]) (le_refl _) kf kv hQ0.le hQ60
      refine ⟨a2fR W xpos inv (f64w 0), ?_, ?_, Or.inr rfl, h27, rfl⟩ <;>
      · cases xpos <;> cases inv
        · simp only [a2fR, a2fG, Bool.false_eq_true, ite_false]; first | exact c1.1.1 | exact c1.1.2
        · simp only [a2fR, a2fG, Bool.false_eq_true, ite_false, ite_true]
          first | exact c2.2.1 | exact c2.2.2
        · exfalso; exact ht ⟨rfl, rfl, lt_trans hc (by norm_num)⟩
        · simp only [a2fR, a2fG, ite_true]; first | exact c2.1.1 | exact c2.1.2
    · have hcd : decide ((a / b) < f64w w2m60) = false := by
        rw [decide_eq_false_iff_not, lt_iff hqf f60, v60]; exact hc
      simp only [hcd, Bool.false_eq_true, ite_false]
      push Not at hc
      obtain ⟨hok, hQ61⟩ := quot_ok hqf hq1 hQ1 hqe hc
      obtain ⟨fP2, vP2⟩ := wPI2_spec
      obtain ⟨fP, vP⟩ := wPI_spec
      have hp3 := Real.pi_gt_three
      refine ⟨a2fR W xpos inv (a / b), ?_, ?_, Or.inl hQ61, h27, rfl⟩ <;>
      · cases xpos <;> cases inv
        · simp only [a2fR, a2fG, Bool.false_eq_true, ite_false]
          first
            | exact (out_sub hI hok fP vP (by linarith only [hp3]) (le_refl _)).1
            | exact (out_sub hI hok fP vP (by linarith only [hp3]) (le_refl _)).2
        · simp only [a2fR, a2fG, Bool.false_eq_true, ite_false, ite_true]
          first
            | exact (out_add hI hok fP2 vP2 (le_refl _) (by linarith only [hp3])).1
            | exact (out_add hI hok fP2 vP2 (le_refl _) (by linarith only [hp3])).2
        · simp only [a2fR, a2fG, Bool.false_eq_true, ite_false, ite_true]
          first | exact (out_K hI hok).1 | exact (out_K hI hok).2
        · simp only [a2fR, a2fG, ite_true]
          first
            | exact (out_sub hI hok fP2 vP2 (le_refl _) (by linarith only [hp3])).1
            | exact (out_sub hI hok fP2 vP2 (le_refl _) (by linarith only [hp3])).2

/-- **The general case of `atan2f` on `0 < a ≤ b`**: the tiny branch (`x > 0`, `|y| ≤ |x|`)
rounds `G`, every other branch calls the tail on `r` within `atB G` of `G`. -/
private theorem a2fBody_cases {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (tl : Binary64 → Binary64 → Binary64 → Bool → Bool → BitVec 32) {a b : Binary64}
    (haf : Fin64 a) (hbf : Fin64 b) (hag : F32.OnGrid (val a)) (hbg : F32.OnGrid (val b))
    (ha0 : 0 < val a) (hb1 : val b < 2 ^ (128 : ℤ)) (hab : val a ≤ val b) (xpos inv : Bool) :
    (xpos = true ∧ inv = false ∧ ∃ z : Binary32, F32.Fin32 z ∧
      F32.val z = Model.roundAt F32.fmt (a2fG xpos inv (val a / val b)) ∧
      a2fBodyA W a2fTiny tl a b xpos inv = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) ∨
    ∃ r : Binary64, Fin64 r ∧
      |val r - a2fG xpos inv (val a / val b)| ≤ atB (a2fG xpos inv (val a / val b)) ∧
      (1 / 2 ^ 61 ≤ val a / val b ∨ r = a2fR W xpos inv (f64w 0)) ∧
      (xpos = true → inv = false → 1 / 2 ^ 27 ≤ val a / val b) ∧
      a2fBodyA W a2fTiny tl a b xpos inv = tl r a b xpos inv := by
  rcases a2fBodyA_cases hI a2fTiny tl haf hbf hag ha0 hb1 hab xpos inv with
    ⟨hx, hi, hQ26, hQlo, hqf, hqv, hw, he⟩ | h
  · subst hx hi
    left
    refine ⟨rfl, rfl, ?_⟩
    have hb0 : 0 < val b := lt_of_lt_of_le ha0 hab
    obtain ⟨hpf, hp0, hpq, hpr⟩ := tiny_round hag hbg ha0 hb0 hQ26 hQlo hqf hqv
    have hq1 := (quot_spec haf hbf hag ha0 hb0 hb1 hab).2.2.2.1
    obtain ⟨zf, zv⟩ := rnd_spec hpf (by
      rw [abs_of_nonneg hp0]; linarith only [hpq, hq1, show (1 : ℝ) ≤ 2 ^ (127 : ℤ) by norm_num])
    refine ⟨_, zf, ?_, ?_⟩
    · rw [zv, hpr]; simp only [a2fG, ite_true, Bool.false_eq_true, ite_false]
    · rw [he]; unfold a2fTiny; rw [pred_word hw]
  · exact .inr h

/-! ## On the words of `x`, `y` -/

/-- The magnitude of `atan2(y, x)`: `atan(|y|/|x|)` for `x > 0`, `π - atan(|y|/|x|)` otherwise. -/
noncomputable def a2fF (vy vx : ℝ) : ℝ :=
  if 0 < vx then Real.arctan (|vy| / |vx|) else Real.pi - Real.arctan (|vy| / |vx|)

theorem a2fG_eq {vy vx : ℝ} (hx0 : vx ≠ 0) (hy0 : vy ≠ 0) (xpos inv : Bool)
    (hxpos : xpos = true ↔ 0 < vx) :
    a2fG xpos inv ((if inv then |vx| else |vy|) / (if inv then |vy| else |vx|)) = a2fF vy vx := by
  have hX := abs_pos.2 hx0
  have hY := abs_pos.2 hy0
  have hinv : Real.arctan (|vy| / |vx|) = Real.pi / 2 - Real.arctan (|vx| / |vy|) := by
    rw [Mathri.Real.arctan_eq_pi_div_two_sub_inv (div_pos hY hX), one_div_div]
  unfold a2fG a2fF
  cases xpos <;> cases inv
  · have : ¬ 0 < vx := fun h => absurd (hxpos.2 h) (by simp)
    simp only [this, Bool.false_eq_true, ite_false]
  · have : ¬ 0 < vx := fun h => absurd (hxpos.2 h) (by simp)
    simp only [this, Bool.false_eq_true, ite_false, ite_true, hinv]; ring
  · simp only [hxpos.1 rfl, Bool.false_eq_true, ite_false, ite_true]
  · simp only [hxpos.1 rfl, ite_true, hinv]

/-- **The general case of `atan2f`** on finite `x ≠ 0`, `y ≠ 0`, after the choice of `a`, `b`:
`a` the smaller of `|x|`, `|y|`, `b` the larger, `xpos` whether `x > 0`, `inv` whether `|y| > |x|`. -/
theorem a2fGen_setup {α : Type} (W : AtWords) (tiny : Binary64 → α)
    (tl : Binary64 → Binary64 → Binary64 → Bool → Bool → α) {x y : Binary32}
    (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hx0 : F32.val x ≠ 0) (hy0 : F32.val y ≠ 0) :
    ∃ (a b : Binary64) (xpos inv : Bool), (xpos = true ↔ 0 < F32.val x) ∧
      val a = (if inv then |F32.val x| else |F32.val y|) ∧
      val b = (if inv then |F32.val y| else |F32.val x|) ∧
      Fin64 a ∧ Fin64 b ∧ F32.OnGrid (val a) ∧ F32.OnGrid (val b) ∧ 0 < val a ∧ val a ≤ val b ∧
      val b < 2 ^ (128 : ℤ) ∧ a2fG xpos inv (val a / val b) = a2fF (F32.val y) (F32.val x) ∧
      a2fGenA W tiny tl (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
        a2fBodyA W tiny tl a b xpos inv := by
  rw [a2fGen_body]
  set ax := wordOf x &&& 0x7fffffff#32 with hax
  set ay := wordOf y &&& 0x7fffffff#32 with hay
  set inv := decide (ax.toNat < ay.toNat) with hinv
  set xpos := decide ((wordOf x).toNat < (0x80000000#32).toNat) with hxp
  obtain ⟨fX, vX, gX⟩ := abs_spec hx
  obtain ⟨fY, vY, gY⟩ := abs_spec hy
  have hX := abs_pos.2 hx0
  have hY := abs_pos.2 hy0
  have hX1 := F32.abs_val_lt x hx
  have hY1 := F32.abs_val_lt y hy
  have hxpos : xpos = true ↔ 0 < F32.val x := by
    rw [hxp, decide_eq_true_iff]; constructor
    · intro h; exact lt_of_le_of_ne (sign_nonneg h) (Ne.symm hx0)
    · intro h; by_contra hc; have := sign_nonpos hc; linarith only [this, h]
  have hwx : ax.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    Mathri.F32.word_abs_toNat _ (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hwy : ay.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31 :=
    Mathri.F32.word_abs_toNat _ (ExecFloat.Binary.toModel y).toNatBits_lt_two_pow
  set A := ofW (if inv then ax else ay) with hA
  set B := ofW (if inv then ay else ax) with hB
  have hfacts : Fin64 A ∧ Fin64 B ∧ F32.OnGrid (val A) ∧ F32.OnGrid (val B) ∧
      val A = (if inv then |F32.val x| else |F32.val y|) ∧
      val B = (if inv then |F32.val y| else |F32.val x|) ∧ val A ≤ val B := by
    cases hi : inv
    · have hle : ExecFloat.Binary.toNatBits y % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
        have : ¬ ax.toNat < ay.toNat := by simpa [hinv] using hi
        omega
      simp only [hA, hB, hi, Bool.false_eq_true, ite_false]
      exact ⟨fY, fX, gY, gX, vY, vX, by rw [vY, vX]; exact abs_mono32 hy hx hle⟩
    · have hle : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 := by
        have : ax.toNat < ay.toNat := by simpa [hinv] using hi
        omega
      simp only [hA, hB, hi, ite_true]
      exact ⟨fX, fY, gX, gY, vX, vY, by rw [vX, vY]; exact abs_mono32 hx hy hle⟩
  obtain ⟨fA, fB, gA, gB, vA, vB, hAB⟩ := hfacts
  have hA0 : 0 < val A := by rw [vA]; split_ifs <;> assumption
  have hB1 : val B < 2 ^ (128 : ℤ) := by rw [vB]; split_ifs <;> assumption
  have hG := a2fG_eq hx0 hy0 xpos inv hxpos
  rw [← vA, ← vB] at hG
  exact ⟨A, B, xpos, inv, hxpos, vA, vB, fA, fB, gA, gB, hA0, hAB, hB1, hG, rfl⟩

/-- **The general case of `atan2f`** on finite `x ≠ 0`, `y ≠ 0`. -/
theorem a2fGen_cases {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (tl : Binary64 → Binary64 → Binary64 → Bool → Bool → BitVec 32) {x y : Binary32}
    (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hx0 : F32.val x ≠ 0) (hy0 : F32.val y ≠ 0) :
    (∃ z : Binary32, F32.Fin32 z ∧
      F32.val z = Model.roundAt F32.fmt (a2fF (F32.val y) (F32.val x)) ∧
      a2fGen W tl (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) ∨
    ∃ (r a b : Binary64) (xpos inv : Bool), Fin64 r ∧
      |val r - a2fF (F32.val y) (F32.val x)| ≤ atB (a2fF (F32.val y) (F32.val x)) ∧
      (xpos = true ↔ 0 < F32.val x) ∧
      val a = (if inv then |F32.val x| else |F32.val y|) ∧
      val b = (if inv then |F32.val y| else |F32.val x|) ∧
      Fin64 a ∧ Fin64 b ∧ F32.OnGrid (val a) ∧ F32.OnGrid (val b) ∧ 0 < val a ∧ val a ≤ val b ∧
      (1 / 2 ^ 61 ≤ val a / val b ∨ r = a2fR W xpos inv (f64w 0)) ∧
      (xpos = true → inv = false → 1 / 2 ^ 27 ≤ val a / val b) ∧
      a2fGen W tl (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
        tl r a b xpos inv := by
  obtain ⟨A, B, xpos, inv, hxpos, vA, vB, fA, fB, gA, gB, hA0, hAB, hB1, hG, he⟩ :=
    a2fGen_setup W a2fTiny tl hx hy hx0 hy0
  rw [a2fGen, he]
  rcases a2fBody_cases hI tl fA fB gA gB hA0 hB1 hAB xpos inv with
    ⟨-, -, z, zf, zv, ze⟩ | ⟨r, rf, re, rq, r27, rt⟩
  · left; exact ⟨z, zf, by rw [zv, hG], ze⟩
  · right
    rw [hG] at re
    exact ⟨r, A, B, xpos, inv, rf, re, hxpos, vA, vB, fA, fB, gA, gB, hA0, hAB, rq, r27, rt⟩

end Mathri.Atan2
