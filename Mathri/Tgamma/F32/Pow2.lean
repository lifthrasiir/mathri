/-
The path of `x = ±2^-e`, `41 ≤ e ≤ 127`, of the binary32 `tgamma`: `(1/x)·(1 ∓ 2^-30)`.

For `x = 2^-e`, `2^e - 2 ≤ Γ(x) < 2^e` (`Mathri.Real.gamma_small_pos`): `Γ(x)` and the result lie
in the cell `(2^e - 2^(e-25), 2^e)` below `2^e`. For `x = -2^-e`, `2^e < |Γ(x)| ≤ 2^e + 2`: both lie
in the cell `(2^e, 2^e + 2^(e-24))` above it. Such an `x` is a binary32 value of `Γ` on the grid's
cell boundary nowhere, so the kernel's axiom leaves these inputs out.
-/
module

public import Mathri.Tgamma.F32.Fn
public import Mathri.Tgamma.F32.Cell
public import Mathri.F32.Directed
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathri.Real.GammaBounds
import Mathri.Tgamma.F32.Chain
import Mathri.F32.Cell
import Mathri.F32.CellNeg
import Mathri.F32.Sign
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem p1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) := by norm_cast

private theorem hu53 : u = 1 / 2 ^ 53 := by unfold u; norm_num
private theorem hη : 0 ≤ η ∧ η ≤ 1 / 2 ^ 1075 := by unfold η; constructor <;> norm_num

private theorem wDn_spec : Fin64 (f64w wDn) ∧ val (f64w wDn) = 1 - 1 / 2 ^ 30 := by
  have := of_decodes (w := wDn) (q := 1 - 1 / 2 ^ 30) (by decide +kernel); simpa using this

private theorem wUp_spec : Fin64 (f64w wUp) ∧ val (f64w wUp) = 1 + 1 / 2 ^ 30 := by
  have := of_decodes (w := wUp) (q := 1 + 1 / 2 ^ 30) (by decide +kernel); simpa using this

/-- The cells around `2^e`. -/
theorem g25_pow2 (e : ℕ) (he1 : 41 ≤ e) (he2 : e ≤ 127) :
    F32.g25 ((e + 127) * 2 ^ 24 - 1) = 2 ^ e - 2 ^ e / 2 ^ 25 ∧
      F32.g25 ((e + 127) * 2 ^ 24) = 2 ^ e ∧
      F32.g25 ((e + 127) * 2 ^ 24 + 1) = 2 ^ e + 2 ^ e / 2 ^ 24 := by
  have z : ∀ k : ℕ, 151 ≤ k → (2 : ℝ) ^ ((k : ℤ) - 151) = 2 ^ (k - 151) := fun k hk => by
    rw [← zpow_natCast]; congr 1; omega
  refine ⟨?_, ?_, ?_⟩ <;> unfold F32.g25 <;> rw [ite_eq_right (by omega)]
  · rw [show ((e + 127) * 2 ^ 24 - 1) % 2 ^ 24 = 2 ^ 24 - 1 by omega,
      show ((e + 127) * 2 ^ 24 - 1) / 2 ^ 24 = e + 126 by omega, z _ (by omega),
      show e + 126 - 151 = e - 25 by omega]
    have : (2 : ℝ) ^ e = 2 ^ (e - 25) * 2 ^ 25 := by rw [← pow_add]; congr 1; omega
    rw [this]; push_cast; field_simp; ring
  · rw [show (e + 127) * 2 ^ 24 % 2 ^ 24 = 0 by omega,
      show (e + 127) * 2 ^ 24 / 2 ^ 24 = e + 127 by omega, z _ (by omega),
      show e + 127 - 151 = e - 24 by omega]
    have : (2 : ℝ) ^ e = 2 ^ (e - 24) * 2 ^ 24 := by rw [← pow_add]; congr 1; omega
    rw [this]; push_cast; ring
  · rw [show ((e + 127) * 2 ^ 24 + 1) % 2 ^ 24 = 1 by omega,
      show ((e + 127) * 2 ^ 24 + 1) / 2 ^ 24 = e + 127 by omega, z _ (by omega),
      show e + 127 - 151 = e - 24 by omega]
    have : (2 : ℝ) ^ e = 2 ^ (e - 24) * 2 ^ 24 := by rw [← pow_add]; congr 1; omega
    rw [this]; push_cast; field_simp; ring

private theorem pos_bounds {T q p : ℝ} (hT : 2 ^ 41 ≤ T) (hq : |q - T| ≤ 2 * (1 / 2 ^ 53) * T)
    (hp : |p - q * (1 - 1 / 2 ^ 30)| ≤ 2 * (1 / 2 ^ 53) * (q * (1 - 1 / 2 ^ 30)) + 2 * (1 / 2 ^ 1075))
    : T - T / 2 ^ 25 < p ∧ p < T := by
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  constructor <;> nlinarith

private theorem neg_bounds {T q p : ℝ} (hT : 2 ^ 41 ≤ T) (hq : |q - -T| ≤ 2 * (1 / 2 ^ 53) * T)
    (hp : |p - q * (1 + 1 / 2 ^ 30)| ≤ 2 * (1 / 2 ^ 53) * (-(q * (1 + 1 / 2 ^ 30))) + 2 * (1 / 2 ^ 1075))
    : -(T + T / 2 ^ 24) < p ∧ p < -T := by
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  constructor <;> nlinarith

/-- **The path of `±2^-e`**: the binary64 and `Γ(x)` lie in one cell of the grid. -/
theorem pow2_cell (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (e : ℕ) (he1 : 41 ≤ e)
    (he2 : e ≤ 127) (hv : |F32.val x| = 1 / 2 ^ e) :
    ∃ n, CellOK n (pow2M m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extM m x))
      (Real.Gamma (F32.val x)) := by
  set X := F32.val x with hXd
  set T : ℝ := 2 ^ e with hTd
  have hT41 : (2 : ℝ) ^ 41 ≤ T := pow_le_pow_right₀ (by norm_num) he1
  have hT127 : T ≤ 2 ^ 127 := pow_le_pow_right₀ (by norm_num) he2
  have hX0 : X ≠ 0 := fun h => by rw [h, abs_zero] at hv; exact absurd hv (by positivity)
  obtain ⟨hzf, hzv⟩ := extM_spec m hx
  rw [← hXd] at hzv
  obtain ⟨h1f, h1v⟩ := wOne_spec
  have hinv : |1 / X| = T := by rw [abs_div, abs_one, hv, one_div_one_div]
  obtain ⟨hqf, hqe⟩ := divM_relErr m h1f hzf (by rw [hzv]; exact hX0)
    (by rw [h1v, hzv, hinv]; have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ 41 := by norm_num
        linarith only [this, hT41])
    (by rw [h1v, hzv, hinv, p1023]; have : (2 : ℝ) ^ 127 ≤ 2 ^ 1023 := by norm_num
        linarith only [this, hT127])
  rw [h1v, hzv, hinv, hu53] at hqe
  set q := ExecFloat.Binary.div (f64w wOne) (extM m x) m with hqd
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x hx
  have hw := F32.bits32_lt x
  have hη' := hη
  have hgx := g25_pow2 e he1 he2
  have hmaxT : T + T / 2 ^ 24 ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; linarith only [hT127]
  unfold pow2M
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  rcases lt_or_gt_of_ne hX0 with hn | hp
  · -- `x = -2^-e`
    have hw1 : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := fun h => by
      have := hs1 h; linarith only [this, hn]
    rw [ite_eq_right hw1]
    have h1x : 1 / X = -T := by
      rw [abs_of_neg hn] at hv
      rw [show X = -(1 / 2 ^ e) by linarith only [hv]]; rw [hTd]; field_simp
    rw [h1x] at hqe
    obtain ⟨wf, wv⟩ := wUp_spec
    have hq0 : val q < 0 := by obtain ⟨a, b⟩ := abs_le.1 hqe; linarith only [a, b, hT41]
    obtain ⟨hpf, hpe⟩ := mulM_err m hqf wf (by
      rw [wv, p1023, abs_mul, abs_of_neg hq0, abs_of_pos (by norm_num)]
      obtain ⟨a, b⟩ := abs_le.1 hqe
      have : (2 : ℝ) ^ 128 ≤ 2 ^ 1023 := by norm_num
      linarith only [a, b, hT127, this])
    rw [wv, abs_of_neg (mul_neg_of_neg_of_pos hq0 (by norm_num)), hu53] at hpe
    set p := ExecFloat.Binary.mul q (f64w wUp) m
    obtain ⟨b1, b2⟩ := neg_bounds (p := val p) hT41 hqe (by linarith only [hpe, hη'.2])
    have hXlo : (-1 / 4 : ℝ) ≤ X := by
      rw [abs_of_neg hn] at hv
      have : (1 : ℝ) / 2 ^ e ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (2 : ℝ) ^ 2 ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith only [this]
      linarith only [hv, this]
    obtain ⟨g1, g2⟩ := Mathri.Real.gamma_small_neg hn hXlo
    have hmx : 1 / -X = T := by rw [abs_of_neg hn] at hv; rw [hv, one_div_one_div]
    rw [hmx] at g1 g2
    have hG0 : Real.Gamma X < 0 := by linarith only [g2, hT41]
    have hp0 : val p < 0 := by linarith only [b2, hT41]
    refine ⟨(e + 127) * 2 ^ 24, hpf, hp0.ne, ⟨fun _ => hG0, fun _ => hp0⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_neg hp0]; linarith only [b1, hmaxT]
    · rw [hgx.2.1, abs_of_neg hp0]; linarith only [b2]
    · rw [hgx.2.2, abs_of_neg hp0]; linarith only [b1]
    · rw [hgx.2.1, abs_of_neg hG0]; linarith only [g2]
    · rw [hgx.2.2, abs_of_neg hG0]
      have : (2 : ℝ) < T / 2 ^ 24 := by
        rw [lt_div_iff₀ (by norm_num)]; linarith only [hT41]
      linarith only [g1, this]
  · -- `x = 2^-e`
    have hw1 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      by_contra h; push Not at h; have := hs2 h; linarith only [this, hp]
    rw [ite_eq_left hw1]
    have h1x : 1 / X = T := by rw [← hinv, abs_of_pos (one_div_pos.2 hp)]
    rw [h1x] at hqe
    obtain ⟨wf, wv⟩ := wDn_spec
    have hq0 : 0 < val q := by obtain ⟨a, b⟩ := abs_le.1 hqe; linarith only [a, b, hT41]
    obtain ⟨hpf, hpe⟩ := mulM_err m hqf wf (by
      rw [wv, p1023, abs_mul, abs_of_pos hq0, abs_of_pos (by norm_num)]
      obtain ⟨a, b⟩ := abs_le.1 hqe
      have : (2 : ℝ) ^ 128 ≤ 2 ^ 1023 := by norm_num
      linarith only [a, b, hT127, this])
    rw [wv, abs_of_pos (mul_pos hq0 (by norm_num)), hu53] at hpe
    set p := ExecFloat.Binary.mul q (f64w wDn) m
    obtain ⟨b1, b2⟩ := pos_bounds (p := val p) hT41 hqe (by linarith only [hpe, hη'.2])
    have hXhi : X ≤ 1 / 4 := by
      rw [abs_of_pos hp] at hv
      rw [hv, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ^ 2 ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [this]
    obtain ⟨g1, g2⟩ := Mathri.Real.gamma_small_pos hp hXhi
    rw [h1x] at g1 g2
    have hG0 : 0 < Real.Gamma X := by linarith only [g1, hT41]
    have hp0 : 0 < val p := by linarith only [b1, hT41]
    have e1 : (e + 127) * 2 ^ 24 - 1 + 1 = (e + 127) * 2 ^ 24 := by omega
    refine ⟨(e + 127) * 2 ^ 24 - 1, hpf, hp0.ne', ⟨fun h => absurd h (not_lt.2 hp0.le),
      fun h => absurd h (not_lt.2 hG0.le)⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_pos hp0]; have : 0 ≤ T / 2 ^ 24 := by positivity
      linarith only [b2, hmaxT, this]
    · rw [hgx.1, abs_of_pos hp0]; exact b1
    · rw [e1, hgx.2.1, abs_of_pos hp0]; exact b2
    · rw [hgx.1, abs_of_pos hG0]
      have : (2 : ℝ) < T / 2 ^ 25 := by
        rw [lt_div_iff₀ (by norm_num)]; linarith only [hT41]
      linarith only [g1, this]
    · rw [e1, hgx.2.1, abs_of_pos hG0]; exact g2

/-- **The path of `±2^-e`** rounds like `Γ(x)` in every mode. -/
theorem pow2_isRound (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (e : ℕ) (he1 : 41 ≤ e)
    (he2 : e ≤ 127) (hv : |F32.val x| = 1 / 2 ^ e) :
    F32.IsRound m (Real.Gamma (F32.val x))
      (rndM m (pow2M m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extM m x))) := by
  obtain ⟨n, h⟩ := pow2_cell m hx e he1 he2 hv
  exact isRound_of_cellOK m h

end Mathri.Tgamma
