/-
The signed reduction of `Mathri.NoFma.nfRed` in any rounding mode `m`, on all of
`2^-27 ≤ |x| < 2^1024`: Cody–Waite (`nfCWM`) below 64, Payne–Hanek above, on `|x|`, whose index and
remainder are negated for a negative `x`. `nfRedMIR` is the program: its Payne–Hanek part is
`Mathri.NoFma.nfPHRIR` itself, run in the mode `m` (`nfPHRM`).
-/
module

public import Mathri.IR.Mode
public import Mathri.Sin.F64.NoFma.Red
public import Mathri.Sin.F64.AnyMode.NoFma.PHF
public import Mathri.Sin.F64.AnyMode.NoFma.CW
import Mathri.F64.Word
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.NoFma (nfPHRIR nf_word wCW1 wCW2 wCW3 wQ1 wQ2)

/-- The Payne–Hanek reduction from the word of `x`, in the mode `m`, with the floating-point steps `F` on the
converted chunks: `(k, rh, rl)`. -/
noncomputable def phRG (m : Mode) (F : Binary64 → Binary64 → Binary64 → Binary64 × Binary64) (x : Binary64) :
    BitVec 32 × Binary64 × Binary64 :=
  let I := d1PHI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
  let P := F (cvt64M m I.2.1) (cvt64M m I.2.2.1) (cvt64M m I.2.2.2)
  (I.1, P.1, P.2)

/-- `phRG` without FMA. -/
noncomputable def nfPHRM (m : Mode) (x : Binary64) : BitVec 32 × Binary64 × Binary64 :=
  phRG m (nfPHFM m) x

/-- What the steps `F` must give (`nfPHFM_spec`). -/
def PHFOk (F : Binary64 → Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ {f2 f1 f0 : Binary64} {n2 n1 n0 : ℕ}, Fin64 f2 → Fin64 f1 → Fin64 f0 → val f2 = n2 → val f1 = n1 →
    val f0 = n0 → n2 < 2 ^ 53 → n1 < 2 ^ 52 → n0 < 2 ^ 52 →
    Fin64 (F f2 f1 f0).1 ∧ Fin64 (F f2 f1 f0).2 ∧ |val (F f2 f1 f0).1| ≤ 1 / 80 ∧
      |val (F f2 f1 f0).2| ≤ 3 / 2 ^ 52 * |val (F f2 f1 f0).1| + 1 / 2 ^ 100 ∧
      (val (F f2 f1 f0).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (F f2 f1 f0).1|) ∧
      |val (F f2 f1 f0).1 + val (F f2 f1 f0).2 -
        ((n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157) * (Real.pi / 128)| ≤
        1 / 2 ^ 74 * |(n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157| + 1 / 2 ^ 129

/-- The final bounds, on real numbers: `X·128/π - K = V + ε`. -/
private theorem nfPHM_fin {X K V ε y : ℝ} (hred : X * (128 / Real.pi) - K = V + ε) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2 ^ 130) (hV : |V + ε| ≤ 1 / 2 + 1 / 2 ^ 130)
    (hy : |y - V * (Real.pi / 128)| ≤ 1 / 2 ^ 74 * |V| + 1 / 2 ^ 129) :
    |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |y - (X - K * Real.pi / 128)| ≤ 1 / 2 ^ 68 * |X - K * Real.pi / 128| + 1 / 2 ^ 128 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hr : X - K * Real.pi / 128 = (V + ε) * (Real.pi / 128) := by
    rw [← hred]; field_simp
  have hq : 0 < Real.pi / 128 := by positivity
  have hra : |X - K * Real.pi / 128| = |V + ε| * (Real.pi / 128) := by
    rw [hr, abs_mul, abs_of_pos hq]
  rw [hra, hr]
  have hVe := abs_nonneg (V + ε)
  constructor
  · refine (mul_le_mul_of_nonneg_right hV hq.le).trans ?_
    have e : Real.pi / 256 * (1 + 1 / 2 ^ 10) = (1 / 2 + 1 / 2 ^ 11) * (Real.pi / 128) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) hq.le
  · have e : y - (V + ε) * (Real.pi / 128) =
        (y - V * (Real.pi / 128)) - ε * (Real.pi / 128) := by ring
    rw [e]
    have h1 := abs_sub (y - V * (Real.pi / 128)) (ε * (Real.pi / 128))
    have h2 : |ε * (Real.pi / 128)| ≤ 1 / 2 ^ 130 * (1 / 32) := by
      rw [abs_mul, abs_of_nonneg hε0, abs_of_pos hq]
      exact mul_le_mul hε1 (by linarith only [hpi4]) hq.le (by norm_num)
    have h3 : |V| ≤ |V + ε| + 1 / 2 ^ 130 := by
      have := abs_sub (V + ε) ε; rw [add_sub_cancel_right, abs_of_nonneg hε0] at this
      linarith only [this, hε1]
    have h4 : |V + ε| * (3 / 128) ≤ |V + ε| * (Real.pi / 128) :=
      mul_le_mul_of_nonneg_left (by linarith only [hpi3]) hVe
    linarith only [h1, h2, h3, h4, hy, hVe]

set_option maxRecDepth 20000 in
/-- **The Payne–Hanek reduction in any mode** for `|x| ≥ 2^-26`, of `X = |x|`. -/
theorem phRG_spec (m : Mode) {F : Binary64 → Binary64 → Binary64 → Binary64 × Binary64} (hF : PHFOk F)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    ∃ K : ℤ, ((phRG m F x).1.toNat : ℤ) % 256 = K % 256 ∧
      Fin64 (phRG m F x).2.1 ∧ Fin64 (phRG m F x).2.2 ∧
      |(|val x|) - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (phRG m F x).2.1| ≤ 1 / 80 ∧
      |val (phRG m F x).2.2| ≤ 1 / 2 ^ 50 * |(|val x|) - K * Real.pi / 128| + 3 / 5 / 2 ^ 76 ∧
      (val (phRG m F x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (phRG m F x).2.1|) ∧
      |val (phRG m F x).2.1 + val (phRG m F x).2.2 - (|val x| - K * Real.pi / 128)| ≤
        1 / 2 ^ 68 * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 128 := by
  obtain ⟨hE1, hE2, habs⟩ := nf_word hx hlo
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 64 % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨k1, k2, k3, k4⟩ := d1PH_int (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    0x7fffffffffffffff#64) (by rw [hax]; omega) (by rw [hax]; omega)
  unfold phRG
  dsimp only
  generalize d1PHI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) = I
    at k1 k2 k3 k4 ⊢
  rw [hax, show ExecFloat.Binary.toNatBits x % 2 ^ 64 % 2 ^ 63 % 2 ^ 52 =
      ExecFloat.Binary.toNatBits x % 2 ^ 52 by omega,
    show ExecFloat.Binary.toNatBits x % 2 ^ 64 % 2 ^ 63 / 2 ^ 52 =
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 by omega] at k1 k2 k3 k4
  have hf52 := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 2 ^ 52 > 0 by norm_num)
  generalize ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = E at hE1 hE2 habs k1 k2 k3 k4
  generalize ExecFloat.Binary.toNatBits x % 2 ^ 52 = f at hf52 habs k1 k2 k3 k4
  -- the integer identity
  obtain ⟨K, hK, hid⟩ := d1_ident (f + 2 ^ 52) d1Bn (2046 - E)
  have hG := Nat.mod_lt ((f + 2 ^ 52) * (d1Bn / 2 ^ (2046 - E) % 2 ^ 192) + 2 ^ 183)
    (show 2 ^ 192 > 0 by positivity)
  generalize ((f + 2 ^ 52) * (d1Bn / 2 ^ (2046 - E) % 2 ^ 192) + 2 ^ 183) % 2 ^ 192 = G
    at k1 k2 k3 k4 hK hid hG
  refine ⟨K, by rw [k1, ← hK]; omega, ?_⟩
  -- the conversions and the floating-point steps
  have hL := Nat.mod_lt G (show 2 ^ 184 > 0 by positivity)
  obtain ⟨hf2, hv2⟩ := cvt64M_small m (a := I.2.1) (by rw [k2]; omega)
  obtain ⟨hf1, hv1⟩ := cvt64M_small m (a := I.2.2.1) (by rw [k3]; omega)
  obtain ⟨hf0, hv0⟩ := cvt64M_small m (a := I.2.2.2) (by rw [k4]; omega)
  obtain ⟨hrhf, hrlf, hrh, hrl, hrh0, herr⟩ := hF hf2 hf1 hf0 hv2 hv1 hv0
    (by rw [k2]; omega) (by rw [k3]; omega) (by rw [k4]; omega)
  refine ⟨hrhf, hrlf, ?_⟩
  generalize (F (cvt64M m I.2.1) (cvt64M m I.2.2.1) (cvt64M m I.2.2.2)).1 = rh
    at hrhf hrh hrl hrh0 herr ⊢
  generalize (F (cvt64M m I.2.1) (cvt64M m I.2.2.1) (cvt64M m I.2.2.2)).2 = rl
    at hrlf hrl herr ⊢
  rw [k2, k3, k4] at herr
  -- the real reduction
  generalize G % 2 ^ 184 = L at hL hid herr
  have hpow : (2 : ℝ) ^ ((E : ℤ) - 1075) * 128 * 2 ^ (2046 - E) * 2 ^ 184 = 2 ^ 1162 := by
    have h : (2 : ℝ) ^ ((E : ℤ) - 1075) * 2 ^ (7 : ℤ) * 2 ^ (((2046 - E : ℕ) : ℤ)) * 2 ^ (184 : ℤ) =
        2 ^ (1162 : ℤ) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1; omega
    rw [zpow_natCast, show (2 : ℝ) ^ (7 : ℤ) = 128 by norm_num] at h
    rw [show (2 : ℝ) ^ (184 : ℤ) = 2 ^ (184 : ℕ) from zpow_natCast 2 184,
      show (2 : ℝ) ^ (1162 : ℤ) = 2 ^ (1162 : ℕ) from zpow_natCast 2 1162] at h
    exact h
  have hX : |val x| * 128 * 2 ^ (2046 - E) * 2 ^ 184 = ((f + 2 ^ 52 : ℕ) : ℝ) * 2 ^ 1162 := by
    rw [habs, ← hpow, add_comm (2 ^ 52) f]; ring
  have hid' : ((f + 2 ^ 52 : ℕ) : ℝ) * d1Bn + 2 ^ (2046 - E) * (2 ^ 184 / 2) =
      K * (2 ^ (2046 - E) * 2 ^ 184) + L * 2 ^ (2046 - E) +
        ((f + 2 ^ 52 : ℕ) : ℝ) * ((d1Bn % 2 ^ (2046 - E) : ℕ) : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hid
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [show (2 : ℝ) ^ 184 / 2 = 2 ^ 183 by norm_num]
    push_cast
    linarith only [h]
  obtain ⟨ε, hε0, hε1, hred⟩ := d1PH_red (T := 2 ^ 1162) (A := 2 ^ 184) (by positivity) hX
    d1Bn_bounds.1 d1Bn_bounds.2 hid' (Nat.mod_lt _ (by positivity)) (by omega)
  -- the chunks
  have hdec : L = L / 2 ^ 131 * 2 ^ 131 + L / 2 ^ 79 % 2 ^ 52 * 2 ^ 79 +
      L / 2 ^ 27 % 2 ^ 52 * 2 ^ 27 +
      L % 2 ^ 27 := by omega
  have hρ : L % 2 ^ 27 < 2 ^ 27 := Nat.mod_lt _ (by positivity)
  generalize L / 2 ^ 131 = n2 at hdec herr
  generalize L / 2 ^ 79 % 2 ^ 52 = n1 at hdec herr
  generalize L / 2 ^ 27 % 2 ^ 52 = n0 at hdec herr
  generalize L % 2 ^ 27 = ρ at hdec hρ
  have hdec' : (L : ℝ) / 2 ^ 184 =
      (n2 : ℝ) / 2 ^ 53 + n1 / 2 ^ 105 + n0 / 2 ^ 157 + ρ / 2 ^ 184 := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hdec
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [h]; ring
  have hρ' : (ρ : ℝ) / 2 ^ 184 ≤ 1 / 2 ^ 157 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (ρ : ℝ) ≤ 2 ^ 27 := by exact_mod_cast hρ.le
    linarith only [this]
  have hρ0 : (0 : ℝ) ≤ ρ / 2 ^ 184 := by positivity
  have hL' : (L : ℝ) / 2 ^ 184 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hL.le
  have hL0 : (0 : ℝ) ≤ L / 2 ^ 184 := by positivity
  have hε1' : ε ≤ 1 / 2 ^ 131 := by
    have : (2 : ℝ) ^ 53 / 2 ^ 184 = 1 / 2 ^ 131 := by norm_num
    linarith only [hε1, this]
  obtain ⟨hA, hB⟩ := nfPHM_fin (X := |val x|) (K := (K : ℝ)) (ε := ε + ρ / 2 ^ 184)
    (y := val rh + val rl) (by rw [hred, hdec']; ring) (by linarith only [hε0, hρ0])
    (by linarith only [hε1', hρ']) (by
      rw [show (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157 + (ε + ρ / 2 ^ 184) =
        L / 2 ^ 184 - 1 / 2 + ε by rw [hdec']; ring, abs_le]
      constructor <;> linarith only [hL', hL0, hε0, hε1']) herr
  push_cast
  refine ⟨hA, hrh, ?_, hrh0, hB⟩
  -- `rl` against `r`
  generalize |val x| - (K : ℝ) * Real.pi / 128 = r at hB ⊢
  have h1 := abs_le_of_sub hB
  have h2 : |val rh| ≤ |val rh + val rl| + |val rl| := by
    have := abs_sub (val rh + val rl) (val rl); rwa [add_sub_cancel_right] at this
  linarith only [h1, h2, hrl, abs_nonneg r, abs_nonneg (val rh)]

/-- The index, `rh` and `rl` of the reduction, in the mode `m`. -/
noncomputable def nfRedM (m : Mode) (x : Binary64) : BitVec 32 × Binary64 × Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x4050000000000000#64).toNat then
    nfCWM m x
  else
    (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
        (nfPHRM m x).1 else 0#32 - (nfPHRM m x).1,
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
        (nfPHRM m x).2.1 else -(nfPHRM m x).2.1,
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
        (nfPHRM m x).2.2 else -(nfPHRM m x).2.2)

set_option maxRecDepth 10000 in
/-- **The reduction in any mode.** -/
theorem nfRedM_ok (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    ∃ K : ℤ, ((nfRedM m x).1.toNat : ℤ) % 256 = K % 256 ∧ Fin64 (nfRedM m x).2.1 ∧
      Fin64 (nfRedM m x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (nfRedM m x).2.1| ≤ 1 / 80 ∧
      |val (nfRedM m x).2.2| ≤ 1 / 2 ^ 50 * |val x - K * Real.pi / 128| + 3 / 5 / 2 ^ 76 ∧
      (val (nfRedM m x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (nfRedM m x).2.1|) ∧
      |val (nfRedM m x).2.1 + val (nfRedM m x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 68 * |val x - K * Real.pi / 128| + 1 / 2 ^ 128 := by
  have c3 : (0x4050000000000000#64).toNat = 1029 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  unfold nfRedM
  rw [F64.word64_abs_toNat, c3, hux, c4]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1029 * 2 ^ 52
  · simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1029) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1029 : ℕ) - 1023 : ℤ) = 64 by norm_num] at hhi
    exact nfCWM_ok m hx hlo hhi
  · simp only [hc, ↓reduceIte]
    obtain ⟨h6, hpos, hneg⟩ := le_abs_of_word hx (T := 1029) (by norm_num) (by omega)
    have hP : _ := phRG_spec m (fun h2 h1 h0 => nfPHFM_spec m h2 h1 h0) hx (by refine le_trans ?_ h6; norm_num)
    unfold nfPHRM
    generalize phRG m (nfPHFM m) x = P at hP ⊢
    obtain ⟨i, rh, rl⟩ := P
    dsimp only at hP ⊢
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := hP
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · simp only [hs, ↓reduceIte]
      rw [abs_of_nonneg (hpos hs)] at hr hl hred
      exact ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩
    · simp only [hs, ↓reduceIte]
      have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
      have e : |val x| - K * Real.pi / 128 = -(val x - ((-K : ℤ) : ℝ) * Real.pi / 128) := by
        rw [hn]; push_cast; ring
      rw [e, abs_neg] at hr hl hred
      refine ⟨-K, ?_, neg_fin frh, neg_fin frl, hr, ?_, ?_, ?_, ?_⟩
      · rw [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]
        have := i.isLt
        omega
      · rwa [val_neg frh, abs_neg]
      · rwa [val_neg frl, abs_neg]
      · rwa [val_neg frh, abs_neg, neg_eq_zero]
      · rw [val_neg frh, val_neg frl, ← abs_neg]
        refine le_trans (le_of_eq ?_) hred
        congr 1; ring

/-! ## The program -/

/-- Cody–Waite without FMA for any mode (`nfCWM`), in the context `[ax, ux, x]`. -/
def nfCWMIR : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]) :=
  .note (.rem "Cody-Waite without FMA, |x| < 64, in every rounding mode: kf = round(x*128/pi)") <|
  .note (.rem "from the word of s, and rh + rl = x - kf*pi/128 by pieces of the constant whose") <|
  .note (.rem "products are exact.") <|
  .let_ "s" (.add64 (.mul64 (v# 2) (.f64 wMK)) (.f64 wSh36))
  (.note (.rem "Rounding s to an integer: an addition on its word, whatever the mode.") <|
  .let_ "b" (.iadd (.bits64 (v# 0)) (.word (0x8000#64)))
  (.let_ "kf" (.sub64 (.ofBits64 (.and (v# 0) (.word (0xffffffffffff0000#64)))) (.f64 wSh36))
  (.let_ "r1" (.sub64 (v# 5) (.mul64 (v# 0) (.f64 wCW1)))
  (.let_ "w" (.mul64 (v# 1) (.f64 wCW2))
  (.let_ "rh" (.sub64 (v# 1) (v# 0))
  (.note (.rem "r1 - rh is exact in every mode.") <|
  .let_ "rl" (.sub64 (.sub64 (.sub64 (v# 2) (v# 0)) (v# 1)) (.mul64 (v# 3) (.f64 wCW3)))
    (.tcons (.trunc (.shr (v# 5) 16)) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))

/-- The reduction for any mode, in the context `[ax, ux, x]`. -/
def nfRedMIR : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]) :=
  .ite (.expect (.ult (v# 0) (.word (0x4050000000000000#64))) true) nfCWMIR
    (.unpack (names := ["i", "rh", "rl"]) (ts := [.u32, .f64, .f64]) nfPHRIR
      -- [rl, rh, i, ax, ux, x]
      (.note (.rem "That was on |x|: negate the index and the remainder for x < 0.") <|
       .let_ "ni" (.isub (.word 0#32) (v# 2))
      (.let_ "nrh" (.neg64 (v# 2))
      (.let_ "nrl" (.neg64 (v# 2))
        (.tcons (.ite (.ult (v# 7) (.word (0x8000000000000000#64))) (v# 5) (v# 2))
        (.tcons (.ite (.ult (v# 7) (.word (0x8000000000000000#64))) (v# 4) (v# 1))
        (.tcons (.ite (.ult (v# 7) (.word (0x8000000000000000#64))) (v# 3) (v# 0)) .tnil)))))))

private theorem an_ite3 {c : Prop} [Decidable c] {A B C : Type} (p q : A × B × C) :
    (if c then (p.1, p.2.1, p.2.2, ()) else (q.1, q.2.1, q.2.2, ()) : A × B × C × Unit) =
      ((if c then p else q).1, (if c then p else q).2.1, (if c then p else q).2.2, ()) := by
  split_ifs <;> rfl

private theorem nfCWMIR_evalM (m : Mode) (x : Binary64) :
    nfCWMIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      ((nfCWM m x).1, (nfCWM m x).2.1, (nfCWM m x).2.2, ()) := by
  simp only [nfCWMIR, Exp.evalM, Env.get]
  rfl

set_option maxRecDepth 100000 in
private theorem nfPHRIR_evalM (m : Mode) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (nfPHRIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) ρ) =
      ((nfPHRM m x).1, (nfPHRM m x).2.1, (nfPHRM m x).2.2, ()) := by
  simp only [nfPHRIR, Exp.evalM, Env.pushT, Env.get]
  rfl

/-- **The program computes `nfRedM` in every mode.** -/
theorem nfRedMIR_evalM (m : Mode) (x : Binary64) :
    nfRedMIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      ((nfRedM m x).1, (nfRedM m x).2.1, (nfRedM m x).2.2, ()) := by
  rw [nfRedM, ← an_ite3, nfRedMIR]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, nfCWMIR_evalM, nfPHRIR_evalM, Env.pushT,
    List.reverseAux]

end Mathri.Sin
