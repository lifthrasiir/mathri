/-
The FMA-free binary32 `asinhf_p2`, `acoshf_p2` and `atanhf_p2` (`Mathri.Asinh.F32.P2.NoFma.Fn`)
against their promises: within `2^2` ulp, with no axiom.

On the inputs of the fast paths (read off the word: `2^-12 ≤ |x| < 2^30`, `1 < x < 2^30`,
`2^-12 ≤ |x| < 1`) the arguments of `<f>_p0` put `log(1 + u)` within `6·2^-53` of the function
(`Mathri.Asinh.asinhArg_spec` and the like), `L(u)` is within `2^-26` of `log(1 + u)`
(`Mathri.Asinh.a2nL_spec`), and the last rounding adds half an ulp: within `4·2^-24` of the
function, relatively, hence `2^2` ulp. Every other input goes to the fallback, which keeps the ends
and is within `1` ulp.
-/
module

public import Mathri.Asinh.F32.P2.NoFma.Fn
public import Mathri.Asinh.Spec
import Mathri.F32.EFT
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F64.Cvt
import Mathri.F64.Ops
import Mathri.Real.Log2
import Mathri.Asinh.F32.Red
import Mathri.Asinh.F32.Core
import Mathri.Asinh.F32.P2.Arg
import Mathri.Asinh.F32.P2.NoFma.Ker

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Words -/

private theorem wa_tiny : Mathri.F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by
  unfold Mathri.F32.wordAbs32; norm_num
private theorem wa_big : Mathri.F32.wordAbs32 0x4e800000 = 2 ^ 30 := by
  unfold Mathri.F32.wordAbs32; norm_num
private theorem wa_one1 : Mathri.F32.wordAbs32 0x3f800001 = 1 + 1 / 2 ^ 23 := by
  unfold Mathri.F32.wordAbs32; norm_num
private theorem wa_lt1 : Mathri.F32.wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by
  unfold Mathri.F32.wordAbs32; norm_num

private theorem word_ge {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : Mathri.F32.wordAbs32 c ≤ |val x| := by
  obtain ⟨-, h2, h3⟩ := word_cmp32 hx hc
  rcases h.lt_or_eq with h | h
  · exact (h3 h).le
  · exact (h2 h.symm).ge

private theorem word_le {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ c) : |val x| ≤ Mathri.F32.wordAbs32 c := by
  obtain ⟨h1, h2, -⟩ := word_cmp32 hx hc
  rcases h.lt_or_eq with h | h
  · exact (h1 h).le
  · exact (h2 h).le

private theorem fin_of_word {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    Fin32 x := (fin_iff_word x).2 (by have := bits32_lt x; omega)

private theorem abs_word (x : Binary32) :
    (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffff#32).toNat) : Binary32) = ExecFloat.Binary.abs x := by
  rw [show (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) from (toNatBits_abs x).symm,
    ExecFloat.Binary.ofNatBits_toNatBits]

private theorem ax_eq (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := word_abs_toNat _ (bits32_lt x)

private theorem val_ne_zero {x : Binary32} (hx : Fin32 x)
    (h : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : val x ≠ 0 :=
  (F32.val_word_sign x hx).2.2.1 (by omega)

private theorem slow_le {f F : ℝ} (h : |f - F| ≤ 2 ^ (0 : ℤ) * ulp F) :
    |f - F| ≤ 2 ^ (2 : ℤ) * ulp F := by
  have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge F)
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) hu)

/-- `|x|` in binary64, from the word. -/
private theorem ofW_abs (x : Binary32) :
    ofW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) =
      F64.extF (ExecFloat.Binary.abs x) := by
  unfold ofW; rw [abs_word]

/-! ## The error -/

/-- The argument and `L` together: within `2^-25` of the function. -/
private theorem comb1 {y Lw F : ℝ} (hy : |y - Lw| ≤ 1 / 2 ^ 26 * Lw)
    (hL : |Lw - F| ≤ 6 / 2 ^ 53 * F) : |y - F| ≤ 1 / 2 ^ 25 * F := by
  obtain ⟨l1, l2⟩ := abs_le.1 hL
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  rw [abs_le]; constructor <;> nlinarith only [l1, l2, y1, y2]

/-- `log(1 + w)` within `6·2^-53` of `F ∈ [2^-12·(1 - 2^-12), 45/2]`: `w ≤ 2^33` and
`log(1 + w) ≥ 2^-13`. -/
private theorem w_bounds {w F : ℝ} (hw0 : 0 ≤ w) (he : |Real.log (1 + w) - F| ≤ 6 / 2 ^ 53 * F)
    (hF1 : 1 / 2 ^ 12 * (1 - 1 / 2 ^ 12) ≤ F) (hF2 : F ≤ 45 / 2) :
    w ≤ 2 ^ 33 ∧ 1 / 2 ^ 13 ≤ Real.log (1 + w) := by
  obtain ⟨e1, e2⟩ := abs_le.1 he
  refine ⟨?_, by linarith only [e1, hF1, hF2]⟩
  have h1 : Real.log (1 + w) ≤ Real.log (2 ^ 33) := by
    rw [Real.log_pow]
    have := Mathri.Real.log2_gt
    push_cast; linarith only [e2, hF2, this]
  have := (Real.log_le_log_iff (by linarith only [hw0]) (by norm_num)).1 h1
  linarith only [this]

/-- `log(1 + A) ≥ 2^-12·(1 - 2^-12)` for `A ≥ 2^-12`. -/
private theorem log1p_lo {A : ℝ} (hA : 1 / 2 ^ 12 ≤ A) :
    1 / 2 ^ 12 * (1 - 1 / 2 ^ 12) ≤ Real.log (1 + A) := by
  have hp : (0 : ℝ) < 1 + A := by linarith only [hA]
  have h := Real.one_sub_inv_le_log_of_pos hp
  have e : 1 - (1 + A)⁻¹ = A / (1 + A) := by field_simp; ring
  rw [e] at h
  refine le_trans ?_ h
  rw [le_div_iff₀ hp]; nlinarith only [hA]

/-- The last rounding: `z` within `2^-25·G` of `G ∈ [2^-14, 2^10]`. -/
private theorem rnd_close {z : Binary64} (fz : F64.Fin64 z) {G : ℝ} (hG : 1 / 2 ^ 14 ≤ G)
    (hG2 : G ≤ 2 ^ 10) (h : |F64.val z - G| ≤ 1 / 2 ^ 25 * G) :
    Fin32 (F64.rndF z) ∧ |val (F64.rndF z) - G| ≤ 4 * (1 / 2 ^ 24) * G := by
  obtain ⟨z1, z2⟩ := abs_le.1 h
  have hz : |F64.val z| ≤ 2 ^ (127 : ℤ) := by
    rw [abs_le, show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 by norm_num]
    constructor <;> linarith only [z1, z2, hG, hG2]
  obtain ⟨fr, vr⟩ := F64.rnd_spec fz hz
  refine ⟨fr, ?_⟩
  have e := Mathri.F32.round_err (F64.val z)
  rw [Mathri.F32.u_eq, Mathri.F32.η_eq, ← vr] at e
  have hz0 : 0 ≤ F64.val z := by linarith only [z1, hG]
  rw [abs_of_nonneg hz0] at e
  obtain ⟨r1, r2⟩ := abs_le.1 e
  rw [abs_le]; constructor <;> linarith only [r1, r2, z1, z2, hG]

/-- **The fast path, before the sign**: `rndF (L(w))` within `4u·F` of `F`. -/
private theorem fast_core {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {w : Binary64} (fw : F64.Fin64 w)
    (hw0 : 0 ≤ F64.val w) {F : ℝ} (he : |Real.log (1 + F64.val w) - F| ≤ 6 / 2 ^ 53 * F)
    (hF1 : 1 / 2 ^ 12 * (1 - 1 / 2 ^ 12) ≤ F) (hF2 : F ≤ 45 / 2) :
    F64.Fin64 (a2nL W q1 q2 q3 w) ∧ |F64.val (a2nL W q1 q2 q3 w) - F| ≤ 1 / 2 ^ 25 * F := by
  obtain ⟨hw1, hL⟩ := w_bounds hw0 he hF1 hF2
  obtain ⟨fy, ey⟩ := a2nL_spec htab hI fw hw0 hw1 hL
  exact ⟨fy, comb1 ey he⟩

/-- A relative bound by `c ≤ 6`, as one by `6`. -/
private theorem rel6 {a F c : ℝ} (hF : 0 ≤ F) (hc : c ≤ 6) (h : |a - F| ≤ c / 2 ^ 53 * F) :
    |a - F| ≤ 6 / 2 ^ 53 * F :=
  h.trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) hF)

/-! ## `asinhf` -/

private theorem asinh_cond {x : Binary32} (h : a2nAsinhCond x) :
    0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4e800000 := by
  unfold a2nAsinhCond at h
  rw [BitVec.toNat_sub, ax_eq] at h
  have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 31 by norm_num)
  simp only [BitVec.toNat_ofNat] at h
  omega

/-- `arsinh A ∈ [2^-12·(1 - 2^-12), 45/2]` for `A ∈ [2^-12, 2^30]`. -/
private theorem arsinh_range {A : ℝ} (h1 : 1 / 2 ^ 12 ≤ A) (h2 : A ≤ 2 ^ 30) :
    1 / 2 ^ 12 * (1 - 1 / 2 ^ 12) ≤ Real.arsinh A ∧ Real.arsinh A ≤ 45 / 2 := by
  have hs1 : 1 ≤ √(1 + A ^ 2) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + A ^ 2 by nlinarith only [h1])
    rwa [Real.sqrt_one] at this
  have hs2 : √(1 + A ^ 2) ≤ 1 + A := by
    rw [Real.sqrt_le_left (by linarith only [h1])]; nlinarith only [h1]
  unfold Real.arsinh
  constructor
  · exact (log1p_lo h1).trans (Real.log_le_log (by linarith only [h1]) (by linarith only [hs1]))
  · have h3 : Real.log (A + √(1 + A ^ 2)) ≤ Real.log (2 ^ 32) :=
      Real.log_le_log (by linarith only [h1, hs1]) (by linarith only [hs2, h2])
    rw [Real.log_pow] at h3
    have := Mathri.Real.log2_lt
    push_cast at h3; linarith only [h3, this]

set_option maxHeartbeats 1000000 in
private theorem asinh_fast {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {x : Binary32} (hc : a2nAsinhCond x) :
    Fin32 (a2nAsinhFast W q1 q2 q3 x) ∧
      |val (a2nAsinhFast W q1 q2 q3 x) - Real.arsinh (val x)| ≤
        2 ^ (2 : ℤ) * ulp (Real.arsinh (val x)) := by
  obtain ⟨hw1, hw2⟩ := asinh_cond hc
  have hx := fin_of_word (x := x) (by omega)
  have fa := abs_fin hx
  have va := val_abs hx
  have hA1 : 1 / 2 ^ 12 ≤ |val x| := wa_tiny ▸ word_ge hx (by norm_num) hw1
  have hA2 : |val x| < 2 ^ 30 := wa_big ▸ (word_cmp32 hx (c := 0x4e800000) (by norm_num)).1 hw2
  obtain ⟨hF1, hF2⟩ := arsinh_range hA1 hA2.le
  have hF0 : 0 ≤ Real.arsinh |val x| := Real.arsinh_nonneg_iff.2 (abs_nonneg _)
  unfold a2nAsinhFast
  simp only []
  rw [ofW_abs]
  obtain ⟨fe, ve⟩ := F64.ext_spec fa
  rw [va] at ve
  have harg := asinhArg_spec fe (by rw [ve]; linarith only [hA1]) (by rw [ve]; linarith only [hA2])
  dsimp only at harg
  obtain ⟨fw, w0, -, ew⟩ := harg
  rw [ve] at ew
  obtain ⟨fy, ey⟩ := fast_core htab hI fw (le_trans (by positivity) w0)
    (rel6 hF0 (by norm_num) ew) hF1 hF2
  obtain ⟨fr, er⟩ := rnd_close fy (by linarith only [hF1]) (by linarith only [hF2]) ey
  exact a2_odd Real.arsinh_neg hx fr hF0 er

/-- **`asinhf_p2` without FMA**: within `2^2` ulp, from a fallback within `1` ulp that keeps the
ends. -/
theorem a2nAsinhF_spec {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {slow : Binary32 → Binary32}
    (hs : AsinhSpec32 slow 0) : AsinhSpec32 (a2nAsinhF W q1 q2 q3 slow) 2 := by
  obtain ⟨hs1, hinf, hninf, hnan, hz⟩ := hs
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ val x ≠ 0) → a2nAsinhF W q1 q2 q3 slow x = slow x := by
    intro x hx
    unfold a2nAsinhF
    refine ite_eq_right_iff.2 (fun h => absurd ?_ hx)
    obtain ⟨hw1, hw2⟩ := asinh_cond h
    exact ⟨fin_of_word (by omega), val_ne_zero (fin_of_word (by omega)) hw1⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · by_cases hc : a2nAsinhCond x
    · have hq : a2nAsinhF W q1 q2 q3 slow x = a2nAsinhFast W q1 q2 q3 x := by
        unfold a2nAsinhF; exact ite_eq_left_iff.2 (fun h => absurd hc h)
      rw [hq]; exact asinh_fast htab hI hc
    · have hq : a2nAsinhF W q1 q2 q3 slow x = slow x := by
        unfold a2nAsinhF; exact ite_eq_right_iff.2 (fun h => absurd h hc)
      rw [hq]
      obtain ⟨hf, hb⟩ := hs1 x hx
      exact ⟨hf, slow_le hb⟩
  · rw [hslow inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf32 (fun hc => absurd hc.1 (by decide))]; exact hninf
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow x (fun hc => hc.2 h)]
    exact hz x hx h

/-! ## `acoshf` -/

private theorem acosh_cond {x : Binary32} (h : a2nAcoshCond x) :
    0x3f800001 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4e800000 := by
  unfold a2nAcoshCond at h
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat (ExecFloat.Binary.toNatBits x),
    Nat.mod_eq_of_lt (bits32_lt x)] at h
  have := bits32_lt x
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem acosh_val {x : Binary32} (h : a2nAcoshCond x) :
    Fin32 x ∧ 1 + 1 / 2 ^ 23 ≤ val x ∧ val x < 2 ^ 30 := by
  obtain ⟨hw1, hw2⟩ := acosh_cond h
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (by omega)
  have hx := fin_of_word (x := x) (by rw [hm]; omega)
  have h0 := (F32.val_word_sign x hx).1 (by omega)
  have h1 := wa_one1 ▸ word_ge hx (c := 0x3f800001) (by norm_num) (by rw [hm]; exact hw1)
  have h2 := wa_big ▸ (word_cmp32 hx (c := 0x4e800000) (by norm_num)).1 (by rw [hm]; exact hw2)
  rw [abs_of_nonneg h0] at h1 h2
  exact ⟨hx, h1, h2⟩

/-- `arcosh X ∈ [2^-12·(1 - 2^-12), 45/2]` for `X ∈ [1 + 2^-23, 2^30]`. -/
private theorem arcosh_range {X : ℝ} (h1 : 1 + 1 / 2 ^ 23 ≤ X) (h2 : X ≤ 2 ^ 30) :
    1 / 2 ^ 12 * (1 - 1 / 2 ^ 12) ≤ Real.arcosh X ∧ Real.arcosh X ≤ 45 / 2 := by
  have hs1 : 1 / 2 ^ 11 ≤ √(X ^ 2 - 1) := by
    rw [Real.le_sqrt' (by norm_num)]; nlinarith only [h1]
  have hs2 : √(X ^ 2 - 1) ≤ X := by
    rw [Real.sqrt_le_left (by linarith only [h1])]; linarith only
  unfold Real.arcosh
  constructor
  · have := log1p_lo (A := X - 1 + √(X ^ 2 - 1)) (by linarith only [h1, hs1])
    rw [show 1 + (X - 1 + √(X ^ 2 - 1)) = X + √(X ^ 2 - 1) by ring] at this
    exact this
  · have h3 : Real.log (X + √(X ^ 2 - 1)) ≤ Real.log (2 ^ 31) :=
      Real.log_le_log (by linarith only [h1, hs1]) (by linarith only [hs2, h2])
    rw [Real.log_pow] at h3
    have := Mathri.Real.log2_lt
    push_cast at h3; linarith only [h3, this]

set_option maxHeartbeats 1000000 in
private theorem acosh_fast {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {x : Binary32} (hc : a2nAcoshCond x) :
    Fin32 (a2nAcoshFast W q1 q2 q3 x) ∧
      |val (a2nAcoshFast W q1 q2 q3 x) - Real.arcosh (val x)| ≤
        2 ^ (2 : ℤ) * ulp (Real.arcosh (val x)) := by
  obtain ⟨hx, hX1, hX2⟩ := acosh_val hc
  obtain ⟨hF1, hF2⟩ := arcosh_range hX1 hX2.le
  have hF0 : 0 ≤ Real.arcosh (val x) := by linarith only [hF1]
  unfold a2nAcoshFast
  simp only []
  obtain ⟨fe, ve⟩ := F64.ext_spec hx
  have harg := acoshArg_spec fe (by rw [ve]; linarith only [hX1]) (by rw [ve]; linarith only [hX2])
  dsimp only at harg
  obtain ⟨fw, w0, -, ew⟩ := harg
  rw [ve] at ew
  obtain ⟨fy, ey⟩ := fast_core htab hI fw (le_trans (by positivity) w0)
    (rel6 hF0 (by norm_num) ew) hF1 hF2
  obtain ⟨fr, er⟩ := rnd_close fy (by linarith only [hF1]) (by linarith only [hF2]) ey
  exact ⟨fr, a2_ulp (by rwa [abs_of_nonneg hF0])⟩

/-- **`acoshf_p2` without FMA**: within `2^2` ulp, from a fallback within `1` ulp that keeps the
ends. -/
theorem a2nAcoshF_spec {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {slow : Binary32 → Binary32}
    (hs : AcoshSpec32 slow 0) : AcoshSpec32 (a2nAcoshF W q1 q2 q3 slow) 2 := by
  obtain ⟨hs1, hinf, hdom⟩ := hs
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ 1 ≤ val x) → a2nAcoshF W q1 q2 q3 slow x = slow x := by
    intro x hx
    unfold a2nAcoshF
    refine ite_eq_right_iff.2 (fun h => absurd ?_ hx)
    obtain ⟨f, h1, -⟩ := acosh_val h
    exact ⟨f, by linarith only [h1]⟩
  refine ⟨fun x hx h1 => ?_, ?_, fun x hx hi => ?_⟩
  · by_cases hc : a2nAcoshCond x
    · have hq : a2nAcoshF W q1 q2 q3 slow x = a2nAcoshFast W q1 q2 q3 x := by
        unfold a2nAcoshF; exact ite_eq_left_iff.2 (fun h => absurd hc h)
      rw [hq]; exact acosh_fast htab hI hc
    · have hq : a2nAcoshF W q1 q2 q3 slow x = slow x := by
        unfold a2nAcoshF; exact ite_eq_right_iff.2 (fun h => absurd h hc)
      rw [hq]
      obtain ⟨hf, hb⟩ := hs1 x hx h1
      exact ⟨hf, slow_le hb⟩
  · rw [hslow inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow x hx]; exact hdom x hx hi

/-! ## `atanhf` -/

private theorem atanh_cond {x : Binary32} (h : a2nAtanhCond x) :
    0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f7fffff := by
  unfold a2nAtanhCond at h
  rw [BitVec.toNat_sub, ax_eq] at h
  have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 31 by norm_num)
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem atanh_val {x : Binary32} (h : a2nAtanhCond x) :
    Fin32 x ∧ 1 / 2 ^ 12 ≤ |val x| ∧ |val x| ≤ 1 - 1 / 2 ^ 24 := by
  obtain ⟨hw1, hw2⟩ := atanh_cond h
  have hx := fin_of_word (x := x) (by omega)
  exact ⟨hx, wa_tiny ▸ word_ge hx (by norm_num) hw1, wa_lt1 ▸ word_le hx (by norm_num) hw2⟩

/-- `2·artanh A ∈ [2^-12·(1 - 2^-12), 45/2]` for `A ∈ [2^-12, 1 - 2^-24]`. -/
private theorem artanh_range {A : ℝ} (h1 : 1 / 2 ^ 12 ≤ A) (h2 : A ≤ 1 - 1 / 2 ^ 24) :
    1 / 2 ^ 12 * (1 - 1 / 2 ^ 12) ≤ 2 * Real.artanh A ∧ 2 * Real.artanh A ≤ 45 / 2 := by
  have hm : 0 < 1 - A := by linarith only [h2]
  have hq0 : 0 < (1 + A) / (1 - A) := div_pos (by linarith only [h1]) hm
  have e : 2 * Real.artanh A = Real.log ((1 + A) / (1 - A)) := by
    unfold Real.artanh; rw [Real.log_sqrt hq0.le]; ring
  rw [e]
  constructor
  · refine (log1p_lo h1).trans (Real.log_le_log (by linarith only [h1]) ?_)
    rw [le_div_iff₀ hm]; nlinarith only [h1, h2]
  · have h3 : Real.log ((1 + A) / (1 - A)) ≤ Real.log (2 ^ 25) := by
      refine Real.log_le_log hq0 ?_
      rw [div_le_iff₀ hm]; nlinarith only [h1, h2]
    rw [Real.log_pow] at h3
    have := Mathri.Real.log2_lt
    push_cast at h3; linarith only [h3, this]

/-- `s·0.5` is exact for `2^-1000 ≤ |s| ≤ 2^200`. -/
private theorem half64 {s : Binary64} (hs : F64.Fin64 s) (h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |F64.val s|)
    (h2 : |F64.val s| ≤ 2 ^ 200) :
    F64.Fin64 (s * F64.f64w Mathri.Sinh.wHalf) ∧ F64.val (s * F64.f64w Mathri.Sinh.wHalf) = F64.val s / 2 := by
  obtain ⟨hf, hv⟩ := Mathri.Sinh.half_spec
  have hm : F64.Fin64 (s * F64.f64w Mathri.Sinh.wHalf) := F64.mul_fin hs hf (by
    rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (2 : ℝ) ^ (200 : ℕ) ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h2, this])
  refine ⟨hm, ?_⟩
  rw [F64.mul_exact hm (by rw [hv]; exact onGrid_half' (F64.onGrid_val hs) h1), hv]; ring

set_option maxHeartbeats 1000000 in
private theorem atanh_fast {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {x : Binary32} (hc : a2nAtanhCond x) :
    Fin32 (a2nAtanhFast W q1 q2 q3 x) ∧
      |val (a2nAtanhFast W q1 q2 q3 x) - Real.artanh (val x)| ≤
        2 ^ (2 : ℤ) * ulp (Real.artanh (val x)) := by
  obtain ⟨hx, hA1, hA2⟩ := atanh_val hc
  have fa := abs_fin hx
  have va := val_abs hx
  obtain ⟨hF1, hF2⟩ := artanh_range hA1 hA2
  have hF0 : 0 ≤ Real.artanh |val x| := Real.artanh_nonneg (abs_nonneg _)
  unfold a2nAtanhFast
  simp only []
  rw [ofW_abs]
  obtain ⟨fe, ve⟩ := F64.ext_spec fa
  rw [va] at ve
  have harg := atanhArg_spec fe (by rw [ve]; linarith only [hA1]) (by rw [ve]; linarith only [hA2])
  dsimp only at harg
  obtain ⟨fw, w0, -, ew⟩ := harg
  rw [ve] at ew
  obtain ⟨fy, ey⟩ := fast_core htab hI fw (le_trans (by positivity) w0)
    (rel6 (by linarith only [hF0]) (by norm_num) ew) hF1 hF2
  set y := a2nL W q1 q2 q3 ((F64.extF (ExecFloat.Binary.abs x) + F64.extF (ExecFloat.Binary.abs x)) /
    (F64.f64w wOne - F64.extF (ExecFloat.Binary.abs x)))
  obtain ⟨y1, y2⟩ := abs_le.1 ey
  have hlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ |F64.val y| := by
    rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by norm_num]
    refine le_trans ?_ (le_abs_self _)
    linarith only [y1, hF1]
  have hhi : |F64.val y| ≤ 2 ^ 200 := by
    rw [abs_le]; constructor <;> linarith only [y1, y2, hF1, hF2]
  obtain ⟨fh, vh⟩ := half64 fy hlo hhi
  obtain ⟨fr, er⟩ := rnd_close fh (G := Real.artanh |val x|) (by linarith only [hF1])
    (by linarith only [hF2]) (by
      rw [vh, show F64.val y / 2 - Real.artanh |val x| = (F64.val y - 2 * Real.artanh |val x|) / 2
        by ring, abs_div, abs_two]
      linarith only [ey])
  exact a2_odd artanh_odd hx fr hF0 er

/-- **`atanhf_p2` without FMA**: within `2^2` ulp, from a fallback within `1` ulp that keeps the
ends. -/
theorem a2nAtanhF_spec {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {slow : Binary32 → Binary32}
    (hs : AtanhSpec32 slow 0) : AtanhSpec32 (a2nAtanhF W q1 q2 q3 slow) 2 := by
  obtain ⟨hs1, hp1, hm1, hdom, hnan, hz⟩ := hs
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| < 1 ∧ val x ≠ 0) →
      a2nAtanhF W q1 q2 q3 slow x = slow x := by
    intro x hx
    unfold a2nAtanhF
    refine ite_eq_right_iff.2 (fun h => absurd ?_ hx)
    obtain ⟨f, h1, h2⟩ := atanh_val h
    refine ⟨f, by linarith only [h2], fun h0 => ?_⟩
    rw [h0, abs_zero] at h1; linarith only [h1]
  obtain ⟨fp, vp⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  obtain ⟨fn, vn⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · by_cases hc : a2nAtanhCond x
    · have hq : a2nAtanhF W q1 q2 q3 slow x = a2nAtanhFast W q1 q2 q3 x := by
        unfold a2nAtanhF; exact ite_eq_left_iff.2 (fun h => absurd hc h)
      rw [hq]; exact atanh_fast htab hI hc
    · have hq : a2nAtanhF W q1 q2 q3 slow x = slow x := by
        unfold a2nAtanhF; exact ite_eq_right_iff.2 (fun h => absurd h hc)
      rw [hq]
      obtain ⟨hf, hb⟩ := hs1 x hx h1
      exact ⟨hf, slow_le hb⟩
  · rw [hslow _ (fun hc => by rw [vp] at hc; norm_num at hc)]; exact hp1
  · rw [hslow _ (fun hc => by rw [vn] at hc; norm_num at hc)]; exact hm1
  · rw [hslow x (fun hc => hx ⟨hc.1, hc.2.1.le⟩)]; exact hdom x hx
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow x (fun hc => hc.2.2 h)]
    exact hz x hx h

/-! ## The programs -/

theorem a2nAsinhFn_spec {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {f0 : Mathri.IR.Fn1}
    (hs : AsinhSpec32 f0.run 0) (name : String) :
    AsinhSpec32 (a2nAsinhFn W q1 q2 q3 f0.body name).run 2 := by
  rw [show (a2nAsinhFn W q1 q2 q3 f0.body name).run = a2nAsinhF W q1 q2 q3 f0.run from
    funext (a2nAsinhFn_run W q1 q2 q3 (fun _ => rfl) name)]
  exact a2nAsinhF_spec htab hI hs

theorem a2nAcoshFn_spec {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {f0 : Mathri.IR.Fn1}
    (hs : AcoshSpec32 f0.run 0) (name : String) :
    AcoshSpec32 (a2nAcoshFn W q1 q2 q3 f0.body name).run 2 := by
  rw [show (a2nAcoshFn W q1 q2 q3 f0.body name).run = a2nAcoshF W q1 q2 q3 f0.run from
    funext (a2nAcoshFn_run W q1 q2 q3 (fun _ => rfl) name)]
  exact a2nAcoshF_spec htab hI hs

theorem a2nAtanhFn_spec {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {f0 : Mathri.IR.Fn1}
    (hs : AtanhSpec32 f0.run 0) (name : String) :
    AtanhSpec32 (a2nAtanhFn W q1 q2 q3 f0.body name).run 2 := by
  rw [show (a2nAtanhFn W q1 q2 q3 f0.body name).run = a2nAtanhF W q1 q2 q3 f0.run from
    funext (a2nAtanhFn_run W q1 q2 q3 (fun _ => rfl) name)]
  exact a2nAtanhF_spec htab hI hs

end Mathri.Asinh
