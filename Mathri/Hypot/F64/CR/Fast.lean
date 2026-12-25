/-
Fast division-free kernel and FP-only wrapper for the correctly rounded binary64 `hypot`
(`Mathri.Hypot.F64.crFastFn`), with FMA or without (`nf`):

    ax = |x|, ay = |y|;  X = max(ax, ay), Y = min(ax, ay)
    if X < 2^400 ∧ 2^-400 < Y:
      P = X², Q = Y², r = P + Q, e = (Q - (r - P)) + (dx² + dy²)
      th = √r, y0 = rsqrt512(r) ≈ 1/(2√r)        (512-entry table, relative error ≤ 1/1000)
      tl = (e - RN(th² - r))·y0,  eps = th·2^-61
      lo = th + (tl - eps),  hi = th + (tl + eps)
      if lo < hi then hypot_cr_slow(x, y) else lo
    else hypot_cr_slow(x, y)

On `2^-400 < Y ≤ X < 2^400`, `lo ≤ h ≤ hi` (`rootFast_spec`), so `lo = hi` gives `RN(h)` by
`pick_eq`; otherwise the cold `hypot_cr_slow` runs the full `crFn`.
-/
module

public import Mathri.Hypot.F64.CR.FastTab
public import Mathri.Hypot.F64.CR.Fn
import Mathri.Hypot.F64.CR.Pick
import Mathri.F64.Scale
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-! ## Constants -/

/-- `2^400`. -/
def w2p400 : Nat := 0x58F0000000000000

/-- `2^-400`. -/
def w2m400 : Nat := 0x26F0000000000000

/-- `2^-61`, the fast-path half-width factor. -/
def wEpsF : Nat := 0x3C20000000000000

theorem w2p400_spec : Fin64 (ExecFloat.Binary.ofNatBits w2p400 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits w2p400 : Binary64) = 2 ^ (400 : ℤ) := by
  have h := of_decodes (w := w2p400) (q := 2 ^ 400) (by decide +kernel)
  exact ⟨h.1, by rw [h.2]; push_cast; norm_num⟩

theorem w2m400_spec : Fin64 (ExecFloat.Binary.ofNatBits w2m400 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits w2m400 : Binary64) = 2 ^ (-400 : ℤ) := by
  have h := of_decodes (w := w2m400) (q := 1 / 2 ^ 400) (by decide +kernel)
  exact ⟨h.1, by rw [h.2]; push_cast; rw [zpow_neg]; norm_num⟩

theorem wEpsF_spec : Fin64 (ExecFloat.Binary.ofNatBits wEpsF : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wEpsF : Binary64) = 2 ^ (-61 : ℤ) := by
  have h := of_decodes (w := wEpsF) (q := 1 / 2 ^ 61) (by decide +kernel)
  exact ⟨h.1, by rw [h.2]; push_cast; rw [zpow_neg]; norm_num⟩

/-! ## `rsqrt512` specification -/

private theorem rsqrt_entry_ok {j : ℕ} (hj : j < 512) :
    rsqrtEntryOK j (rsqrt512Tab.getD j 0#64) = true := by
  have h := rsqrt512Tab_ok
  unfold rsqrt512TabOK at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 j (List.mem_range.2 hj)

private theorem rsqrt_len : rsqrt512Tab.length = 512 := by
  have h := rsqrt512Tab_ok
  unfold rsqrt512TabOK at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- Algebraic identity for `4 · (sig·2^(ey+511-q-1075))² · ((mant+2^52)·2^(er-1075))`. -/
private theorem rsqrt_prod_eq {sig mant ey q b er : ℕ}
    (hey : ey = 1021 ∨ ey = 1022) (hq : q ≤ 936) (her : er = 2 * q + b) (hb : b = 0 ∨ b = 1) :
    4 * ((sig : ℝ) * 2 ^ (((ey + 511 - q : ℕ) : ℤ) - 1075)) ^ 2 *
        (((mant + 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((er : ℤ) - 1075)) =
      2 * (sig : ℝ) ^ 2 * ((mant + 2 ^ 52 : ℕ) : ℝ) *
        (if b == 1 then (2 : ℝ) else 1) / (2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey))) := by
  have h1 : ((2 : ℝ) ^ (((ey + 511 - q : ℕ) : ℤ) - 1075)) ^ 2 =
      2 ^ (2 * (((ey + 511 - q : ℕ) : ℤ) - 1075)) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]; norm_cast
  have hsb : (2 : ℝ) ^ ((er : ℤ) - 1075) =
      (if b == 1 then (2 : ℝ) else 1) * 2 ^ (2 * (q : ℤ) - 1075) := by
    rcases hb with rfl | rfl
    · simp only [beq_iff_eq, zero_ne_one, ↓reduceIte, one_mul]
      congr 1; omega
    · simp only [beq_self_eq_true, ↓reduceIte]
      rw [show (2 : ℝ) * 2 ^ (2 * (q : ℤ) - 1075) = 2 ^ (1 + (2 * (q : ℤ) - 1075)) by
        rw [zpow_add₀ (by norm_num), zpow_one]]
      congr 1; omega
  rw [mul_pow, h1, hsb]
  have hpow : (2 : ℝ) ^ (2 * (((ey + 511 - q : ℕ) : ℤ) - 1075)) * 2 ^ (2 * (q : ℤ) - 1075) =
      1 / (2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey))) * (1 / 2) := by
    rw [← zpow_add₀ (by norm_num)]
    have hexp : 2 * (((ey + 511 - q : ℕ) : ℤ) - 1075) + (2 * (q : ℤ) - 1075) =
        -(53 + ((2 * (1075 - ey) : ℕ) : ℤ)) := by
      rcases hey with rfl | rfl <;> omega
    rw [hexp, zpow_neg, zpow_add₀ (by norm_num), zpow_ofNat, zpow_natCast]
    ring
  calc 4 * ((sig : ℝ) ^ 2 * 2 ^ (2 * (((ey + 511 - q : ℕ) : ℤ) - 1075))) *
        (((mant + 2 ^ 52 : ℕ) : ℝ) * ((if b == 1 then (2 : ℝ) else 1) * 2 ^ (2 * (q : ℤ) - 1075)))
      = 4 * (sig : ℝ) ^ 2 * ((mant + 2 ^ 52 : ℕ) : ℝ) * (if b == 1 then (2 : ℝ) else 1) *
          (2 ^ (2 * (((ey + 511 - q : ℕ) : ℤ) - 1075)) * 2 ^ (2 * (q : ℤ) - 1075)) := by ring
    _ = 4 * (sig : ℝ) ^ 2 * ((mant + 2 ^ 52 : ℕ) : ℝ) * (if b == 1 then (2 : ℝ) else 1) *
          (1 / (2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey))) * (1 / 2)) := by rw [hpow]
    _ = _ := by ring

set_option maxRecDepth 10000 in
/-- **`rsqrt512 r` is within `1/1000` relatively of `1 / (2·√r)`** on `[2^-960, 2^850]`. -/
theorem rsqrt512_spec {r : Binary64} (fr : Fin64 r)
    (hlo : (2 : ℝ) ^ (-960 : ℤ) ≤ val r) (hhi : val r ≤ 2 ^ (850 : ℤ)) :
    Fin64 (rsqrt512 r) ∧
      |val (rsqrt512 r) - 1 / (2 * Real.sqrt (val r))| ≤
        1 / 1000 * (1 / (2 * Real.sqrt (val r))) := by
  have hnorm : (2 : ℝ) ^ (-1022 : ℤ) ≤ val r :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hlo
  obtain ⟨h63, h52, hrv, hrlo, hrhi⟩ := word_of fr hnorm
  set n := ExecFloat.Binary.toNatBits r with hndef
  set er := n / 2 ^ 52 with herdef
  set mant := n % 2 ^ 52 with hmantdef
  have her_lo : 63 ≤ er := by
    have hlt := hlo.trans_lt hrhi
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hlt
    omega
  have her_hi : er ≤ 1873 := by
    have hle := hrlo.trans hhi
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hle
    omega
  set q := er / 2 with hqdef
  set b := er % 2 with hbdef
  set m := (n / 2 ^ 44) % 256 with hmdef
  set j := (n / 2 ^ 44) % 512 with hjdef
  have hj512 : j < 512 := Nat.mod_lt _ (by norm_num)
  have hjb : (j >>> 8) &&& 1 = b := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hjdef, hbdef, herdef]
    omega
  have hjm : j &&& 255 = m := by
    rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, hjdef, hmdef]
    omega
  have heok := rsqrt_entry_ok hj512
  unfold rsqrtEntryOK at heok
  rw [hjb, hjm] at heok
  set w := rsqrt512Tab.getD j 0#64 with hwdef
  have hw_ge : 511 * 2 ^ 52 ≤ w.toNat := by
    by_contra hlt
    push Not at hlt
    simp only [hlt, ↓reduceIte] at heok
    exact Bool.noConfusion heok
  simp only [show ¬ w.toNat < 511 * 2 ^ 52 by omega, ↓reduceIte] at heok
  set wy := w.toNat - 511 * 2 ^ 52 with hwydef
  set ey := wy / 2 ^ 52 with heydef
  set sig := wy % 2 ^ 52 + 2 ^ 52 with hsigdef
  have hey : ey = 1021 ∨ ey = 1022 := by
    by_contra hne
    push Not at hne
    have h1 : (ey != 1021) = true := bne_iff_ne.2 hne.1
    have h2 : (ey != 1022) = true := bne_iff_ne.2 hne.2
    simp [h1, h2] at heok
  have hcond : (ey != 1021 && ey != 1022) = false := by
    rcases hey with h | h <;> simp [h]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at heok
  obtain ⟨hcertLo, hcertHi⟩ := heok
  -- Analyze the word of `rsqrt512 r`
  have hur : (BitVec.ofNat 64 n >>> 44 &&& 511#64).toNat % 512 = j := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftRight_eq_div_pow,
      show (511#64).toNat = 2 ^ 9 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, hjdef]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))
  have hsh : ((BitVec.ofNat 64 n >>> 53) <<< 52).toNat = q * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hqeq : n / 2 ^ 53 = q := by rw [hqdef, herdef]; omega
    rw [hqeq, Nat.mod_eq_of_lt (by omega : q * 2 ^ 52 < 2 ^ 64)]
  have hw_lt : w.toNat < 2 ^ 64 := BitVec.isLt w
  have hw_ub : w.toNat < 1534 * 2 ^ 52 := by
    have : ey ≤ 1022 := by rcases hey with h | h <;> omega
    have : wy < 1023 * 2 ^ 52 := by
      have := Nat.div_add_mod wy (2 ^ 52)
      have := Nat.mod_lt wy (show 0 < 2 ^ 52 by norm_num)
      omega
    omega
  have hq_lo : 31 ≤ q := by omega
  have hq_hi : q ≤ 936 := by omega
  have hsub : (w - (BitVec.ofNat 64 n >>> 53 <<< 52)).toNat = (ey + 511 - q) * 2 ^ 52 + wy % 2 ^ 52 := by
    rw [BitVec.toNat_sub, hsh]
    have h1 : q * 2 ^ 52 ≤ w.toNat := by
      have : 511 ≤ ey + 511 - q := by omega
      have : q ≤ 1532 := by omega
      have hge2 : 1532 * 2 ^ 52 ≤ w.toNat := by
        have : 1021 ≤ ey := by rcases hey with h | h <;> omega
        have := Nat.div_add_mod wy (2 ^ 52)
        omega
      exact (Nat.mul_le_mul_right (2 ^ 52) (by omega : q ≤ 1532)).trans hge2
    have h2 : (2 ^ 64 - q * 2 ^ 52 + w.toNat) % 2 ^ 64 = w.toNat - q * 2 ^ 52 := by
      have h3 : 2 ^ 64 - q * 2 ^ 52 + w.toNat = 2 ^ 64 + (w.toNat - q * 2 ^ 52) := by omega
      rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    have hwy : wy = ey * 2 ^ 52 + wy % 2 ^ 52 := by
      have hdm := Nat.div_add_mod wy (2 ^ 52)
      rw [mul_comm] at hdm; exact hdm.symm
    have hw_eq : w.toNat = (ey + 511) * 2 ^ 52 + wy % 2 ^ 52 := by
      rw [Nat.add_mul, add_assoc, add_comm (511 * 2 ^ 52), ← add_assoc, ← hwy]
      omega
    rw [hw_eq, add_comm ((ey + 511) * 2 ^ 52),
      Nat.add_sub_assoc (Nat.mul_le_mul_right (2 ^ 52) (by omega : q ≤ ey + 511)),
      ← Nat.sub_mul, add_comm]
  have hry_eq : rsqrt512 r = ExecFloat.Binary.ofNatBits ((ey + 511 - q) * 2 ^ 52 + wy % 2 ^ 52) := by
    unfold rsqrt512
    dsimp only
    rw [← hndef, hur, ← hwdef, hsub]
  set y0 := rsqrt512 r with hy0def
  have hwm_lt : wy % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have hw0_lt : (ey + 511 - q) * 2 ^ 52 + wy % 2 ^ 52 < 0x7ff0000000000000 := by
    have : ey + 511 - q ≤ 1502 := by rcases hey with h | h <;> omega
    calc (ey + 511 - q) * 2 ^ 52 + wy % 2 ^ 52
        < 1503 * 2 ^ 52 := by nlinarith only [this, hwm_lt]
      _ < 0x7ff0000000000000 := by norm_num
  have hy0_bits : ExecFloat.Binary.toNatBits y0 = (ey + 511 - q) * 2 ^ 52 + wy % 2 ^ 52 := by
    rw [show y0 = ExecFloat.Binary.ofNatBits ((ey + 511 - q) * 2 ^ 52 + wy % 2 ^ 52) from hry_eq]
    exact toNatBits_ofNatBits_lt _ (lt_trans hw0_lt (by norm_num))
  have fy0 : Fin64 y0 := by
    unfold Fin64; rw [fin_iff_word64, hy0_bits]
    have hdiv : ((ey + 511 - q) * 2 ^ 52 + wy % 2 ^ 52) / 2 ^ 52 = ey + 511 - q := by
      rw [mul_comm _ (2 ^ 52), Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hwm_lt, add_zero]
    rw [hdiv]; rcases hey with h | h <;> omega
  have hy0_val : val y0 = (sig : ℝ) * 2 ^ (((ey + 511 - q : ℕ) : ℤ) - 1075) := by
    have hdiv : ((ey + 511 - q) * 2 ^ 52 + wy % 2 ^ 52) / 2 ^ 52 = ey + 511 - q := by
      rw [mul_comm _ (2 ^ 52), Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hwm_lt, add_zero]
    have hene : ExecFloat.Binary.toNatBits y0 / 2 ^ 52 % 2048 ≠ 0 := by
      rw [hy0_bits, hdiv]; rcases hey with h | h <;> omega
    rw [val_of_word y0 fy0 hene, hy0_bits]
    have h1 : ((ey + 511 - q) * 2 ^ 52 + wy % 2 ^ 52) / 2 ^ 63 = 0 :=
      Nat.div_eq_of_lt (lt_trans hw0_lt (by norm_num))
    have h2 : ((ey + 511 - q) * 2 ^ 52 + wy % 2 ^ 52) % 2 ^ 52 = wy % 2 ^ 52 := by
      rw [mul_comm _ (2 ^ 52), Nat.mul_add_mod, Nat.mod_eq_of_lt hwm_lt]
    have h3 : ((ey + 511 - q) * 2 ^ 52 + wy % 2 ^ 52) / 2 ^ 52 % 2048 = ey + 511 - q := by
      rw [hdiv, Nat.mod_eq_of_lt (by rcases hey with h | h <;> omega)]
    rw [h1, h2, h3]
    simp only [show ¬ (0 = 1) from by norm_num, ite_false, one_mul, hsigdef]
    push_cast; ring
  -- Now compare `4 * val y0 ^ 2 * val r` against `1` using the integer certificate
  have hr_pos : 0 < val r := lt_of_lt_of_le (two_zpow_pos _) hlo
  have hsr_pos : 0 < Real.sqrt (val r) := Real.sqrt_pos.2 hr_pos
  have hy0_pos : 0 < val y0 := by
    rw [hy0_val]; positivity
  -- Bounds on `mant + 2^52` in terms of `256 + m`
  have hm_eq : m = mant / 2 ^ 44 := by
    rw [hmdef, hmantdef]
    have h1 : n = er * 2 ^ 52 + mant := by
      have := Nat.div_add_mod n (2 ^ 52); rw [mul_comm] at this; exact this.symm
    have h2 : 2 ^ 52 = 256 * 2 ^ 44 := by norm_num
    have h3 : n / 2 ^ 44 = er * 256 + mant / 2 ^ 44 := by
      rw [h1, h2, ← mul_assoc, mul_comm (er * 256) (2 ^ 44), Nat.mul_add_div (by norm_num)]
    rw [h3, mul_comm er 256, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by
      have hml : mant < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
      rw [h2] at hml; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
  have hm_lo : (256 + m) * 2 ^ 44 ≤ mant + 2 ^ 52 := by
    have hle : 2 ^ 44 * (mant / 2 ^ 44) ≤ mant := Nat.mul_div_le mant (2 ^ 44)
    have h2 : 2 ^ 52 = 256 * 2 ^ 44 := by norm_num
    rw [hm_eq, Nat.add_mul, h2, mul_comm (mant / 2 ^ 44) (2 ^ 44)]
    linarith only [hle]
  have hm_hi : mant + 2 ^ 52 ≤ (257 + m) * 2 ^ 44 := by
    have hdm := Nat.div_add_mod mant (2 ^ 44)
    have hml := Nat.mod_lt mant (show 0 < 2 ^ 44 by norm_num)
    have h2 : 2 ^ 52 = 256 * 2 ^ 44 := by norm_num
    rw [hm_eq, show (257 + mant / 2 ^ 44) * 2 ^ 44 = 256 * 2 ^ 44 + 2 ^ 44 * (mant / 2 ^ 44) + 2 ^ 44 by ring, ← h2]
    linarith only [hdm, hml]
  have hprod : 4 * val y0 ^ 2 * val r =
      2 * (sig : ℝ) ^ 2 * ((mant + 2 ^ 52 : ℕ) : ℝ) *
        (if b == 1 then (2 : ℝ) else 1) / (2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey))) := by
    have hrv' : val r = ((mant + 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((er : ℤ) - 1075) := hrv
    rw [hy0_val, hrv']
    exact rsqrt_prod_eq hey hq_hi (by omega) (by omega)
  -- Cast certificate inequalities to ℝ
  have hcs2 : ((if b == 1 then (2 : ℕ) else 1 : ℕ) : ℝ) = if b == 1 then (2 : ℝ) else 1 := by
    split_ifs <;> norm_num
  have hcertLoR : (999 : ℝ) ^ 2 * 256 * 2 ^ (2 * (1075 - ey)) ≤
      2 * 1000 ^ 2 * (sig : ℝ) ^ 2 * (256 + m : ℝ) * (if b == 1 then (2 : ℝ) else 1) := by
    have h' : ((999 * 999 * 256 * 2 ^ (2 * (1075 - ey)) : ℕ) : ℝ) ≤
        ((2 * 1000 * 1000 * sig * sig * (256 + m) * (if b == 1 then 2 else 1) : ℕ) : ℝ) := by
      exact_mod_cast hcertLo
    push_cast [hcs2] at h'
    calc (999 : ℝ) ^ 2 * 256 * 2 ^ (2 * (1075 - ey))
        = 255488256 * 2 ^ (2 * (1075 - ey)) := by ring
      _ ≤ 2000000 * (sig : ℝ) * (sig : ℝ) * (256 + (m : ℝ)) * (if b == 1 then (2 : ℝ) else 1) := h'
      _ = _ := by ring
  have hcertHiR : 2 * 1000 ^ 2 * (sig : ℝ) ^ 2 * (257 + m : ℝ) * (if b == 1 then (2 : ℝ) else 1) ≤
      (1001 : ℝ) ^ 2 * 256 * 2 ^ (2 * (1075 - ey)) := by
    have h' : ((2 * 1000 * 1000 * sig * sig * (257 + m) * (if b == 1 then 2 else 1) : ℕ) : ℝ) ≤
        ((1001 * 1001 * 256 * 2 ^ (2 * (1075 - ey)) : ℕ) : ℝ) := by
      exact_mod_cast hcertHi
    push_cast [hcs2] at h'
    calc 2 * 1000 ^ 2 * (sig : ℝ) ^ 2 * (257 + (m : ℝ)) * (if b == 1 then (2 : ℝ) else 1)
        = 2000000 * (sig : ℝ) * (sig : ℝ) * (257 + (m : ℝ)) * (if b == 1 then (2 : ℝ) else 1) := by ring
      _ ≤ 256512256 * 2 ^ (2 * (1075 - ey)) := h'
      _ = _ := by ring
  have hmlR : (256 + m : ℝ) * 2 ^ 44 ≤ ((mant + 2 ^ 52 : ℕ) : ℝ) := by
    have : (((256 + m) * 2 ^ 44 : ℕ) : ℝ) ≤ ((mant + 2 ^ 52 : ℕ) : ℝ) := by exact_mod_cast hm_lo
    push_cast at this ⊢; linarith only [this]
  have hmhR : ((mant + 2 ^ 52 : ℕ) : ℝ) ≤ (257 + m : ℝ) * 2 ^ 44 := by
    have : ((mant + 2 ^ 52 : ℕ) : ℝ) ≤ (((257 + m) * 2 ^ 44 : ℕ) : ℝ) := by exact_mod_cast hm_hi
    push_cast at this ⊢; linarith only [this]
  have hden_pos : (0 : ℝ) < 2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey)) := by positivity
  have hs2_pos : (0 : ℝ) < if b == 1 then (2 : ℝ) else 1 := by split_ifs <;> norm_num
  have hsq_lo : (999 / 1000 : ℝ) ^ 2 ≤ 4 * val y0 ^ 2 * val r := by
    rw [hprod, le_div_iff₀ hden_pos]
    have hm1 := mul_le_mul_of_nonneg_left hmlR (show 0 ≤ 2 * (sig : ℝ) ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm1 hs2_pos.le
    have h1 := mul_le_mul_of_nonneg_right hcertLoR (show (0 : ℝ) ≤ 2 ^ 44 / 1000 ^ 2 by positivity)
    calc (999 / 1000 : ℝ) ^ 2 * (2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey)))
        = (999 : ℝ) ^ 2 * 256 * 2 ^ (2 * (1075 - ey)) * (2 ^ 44 / 1000 ^ 2) := by ring
      _ ≤ 2 * 1000 ^ 2 * (sig : ℝ) ^ 2 * (256 + (m : ℝ)) * (if b == 1 then (2 : ℝ) else 1) * (2 ^ 44 / 1000 ^ 2) := h1
      _ = 2 * (sig : ℝ) ^ 2 * ((256 + (m : ℝ)) * 2 ^ 44) * (if b == 1 then (2 : ℝ) else 1) := by ring
      _ ≤ _ := hm2
  have hsq_hi : 4 * val y0 ^ 2 * val r ≤ (1001 / 1000 : ℝ) ^ 2 := by
    rw [hprod, div_le_iff₀ hden_pos]
    have hm1 := mul_le_mul_of_nonneg_left hmhR (show 0 ≤ 2 * (sig : ℝ) ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm1 hs2_pos.le
    have h1 := mul_le_mul_of_nonneg_right hcertHiR (show (0 : ℝ) ≤ 2 ^ 44 / 1000 ^ 2 by positivity)
    calc 2 * (sig : ℝ) ^ 2 * ((mant + 2 ^ 52 : ℕ) : ℝ) * (if b == 1 then (2 : ℝ) else 1)
        ≤ 2 * (sig : ℝ) ^ 2 * ((257 + (m : ℝ)) * 2 ^ 44) * (if b == 1 then (2 : ℝ) else 1) := hm2
      _ = 2 * 1000 ^ 2 * (sig : ℝ) ^ 2 * (257 + (m : ℝ)) * (if b == 1 then (2 : ℝ) else 1) * (2 ^ 44 / 1000 ^ 2) := by ring
      _ ≤ (1001 : ℝ) ^ 2 * 256 * 2 ^ (2 * (1075 - ey)) * (2 ^ 44 / 1000 ^ 2) := h1
      _ = (1001 / 1000 : ℝ) ^ 2 * (2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey))) := by ring
  have hsq_eq : 4 * val y0 ^ 2 * val r = (2 * val y0 * Real.sqrt (val r)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hr_pos.le]; ring
  rw [hsq_eq] at hsq_lo hsq_hi
  have hp2 : 0 ≤ 2 * val y0 * Real.sqrt (val r) := by positivity
  have hlo1 : 999 / 1000 ≤ 2 * val y0 * Real.sqrt (val r) := by
    by_contra hlt; push Not at hlt
    have := mul_self_lt_mul_self hp2 hlt
    rw [← sq, ← sq] at this; linarith only [this, hsq_lo]
  have hhi1 : 2 * val y0 * Real.sqrt (val r) ≤ 1001 / 1000 := by
    by_contra hlt; push Not at hlt
    have := mul_self_lt_mul_self (by norm_num) hlt
    rw [← sq, ← sq] at this; linarith only [this, hsq_hi]
  refine ⟨fy0, ?_⟩
  have hd2 : 0 < 2 * Real.sqrt (val r) := by positivity
  rw [abs_le]
  constructor
  · have h1 : (999 / 1000 : ℝ) / (2 * Real.sqrt (val r)) ≤ val y0 := by
      rw [div_le_iff₀ hd2]; linarith only [hlo1]
    have h2 : -(1 / 1000 * (1 / (2 * Real.sqrt (val r)))) =
        (999 / 1000 : ℝ) / (2 * Real.sqrt (val r)) - 1 / (2 * Real.sqrt (val r)) := by ring
    linarith only [h1, h2]
  · have h1 : val y0 ≤ (1001 / 1000 : ℝ) / (2 * Real.sqrt (val r)) := by
      rw [le_div_iff₀ hd2]; linarith only [hhi1]
    have h2 : 1 / 1000 * (1 / (2 * Real.sqrt (val r))) =
        (1001 / 1000 : ℝ) / (2 * Real.sqrt (val r)) - 1 / (2 * Real.sqrt (val r)) := by ring
    linarith only [h1, h2]

/-! ## Fast root step without division -/

/-- `tl = (e - RN(th² - r)) · rsqrt512(r)`. -/
def rTlFast (nf : Bool) (X Y : Binary64) : Binary64 :=
  (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) * rsqrt512 (sqR X Y)

/-- `eps = th · 2^-61`. -/
def rEpsFast (X Y : Binary64) : Binary64 :=
  rTh X Y * ExecFloat.Binary.ofNatBits wEpsF

/-- Lower and upper ends of the division-free fast step. -/
def rLoFast (nf : Bool) (X Y : Binary64) : Binary64 :=
  rTh X Y + (rTlFast nf X Y - rEpsFast X Y)

def rHiFast (nf : Bool) (X Y : Binary64) : Binary64 :=
  rTh X Y + (rTlFast nf X Y + rEpsFast X Y)

/-- Pure real bound for `tl = d · y0` and `lo/hi = a + (tl ± ε)`. -/
private theorem fast_err {S h r e s a ρ d y0 t ε tm tp η : ℝ}
    (hh : 0 < h) (hS : h ^ 2 = S) (hs : 0 ≤ s) (hs2 : s ^ 2 = r)
    (hη : 0 ≤ η) (hηh : η ≤ h / 2 ^ 200) (hηS : η ≤ S / 2 ^ 110)
    (hr : |r - S| ≤ 21 / 10 / 2 ^ 53 * S) (hre : |r + e - S| ≤ S / 2 ^ 104)
    (ha : |a - s| ≤ 1 / 2 ^ 53 * s + η)
    (hρ : |ρ - (a ^ 2 - r)| ≤ 1 / 2 ^ 53 * |a ^ 2 - r| + η)
    (hd : |d - (e - ρ)| ≤ 1 / 2 ^ 53 * |e - ρ| + η)
    (hy0 : |y0 - 1 / (2 * s)| ≤ 1 / 1000 * (1 / (2 * s)))
    (ht : |t - d * y0| ≤ 1 / 2 ^ 53 * |d * y0| + η)
    (hε : ε = a / 2 ^ 61)
    (htm : |tm - (t - ε)| ≤ 1 / 2 ^ 53 * |t - ε| + η)
    (htp : |tp - (t + ε)| ≤ 1 / 2 ^ 53 * |t + ε| + η) :
    |a + t - h| ≤ 25 / 10 / 2 ^ 63 * h ∧ |t| ≤ 215 / 100 / 2 ^ 53 * h ∧
      |a - h| ≤ 207 / 100 / 2 ^ 53 * h ∧ a + tm ≤ h ∧ h ≤ a + tp := by
  -- Use `root_err` with exact `t0 = d / (2 * a)` to get `|a + d/(2a) - h| ≤ 10/2^106*h` and `|d/(2a)|`
  obtain ⟨hat0, ht0, hah⟩ := root_err hh hS hs hs2 hη hηh hηS hr hre ha hρ hd
    (t := d / (2 * a)) (by rw [sub_self, abs_zero]; positivity)
  have hsh := sqrt_close hh hS hs hs2 hr
  have hsh' := abs_le.1 hsh
  have hah' := abs_le.1 hah
  have ha' := abs_le.1 ha
  have hs0 : 199 / 200 * h ≤ s := by linarith only [hsh'.1, hh]
  have hs1 : s ≤ 201 / 200 * h := by linarith only [hsh'.2, hh]
  have ha0 : 199 / 200 * h ≤ a := by linarith only [hah'.1, hh]
  have ha1 : a ≤ 201 / 200 * h := by linarith only [hah'.2, hh]
  have ha0' : 0 < a := by linarith only [ha0, hh]
  have hs0' : 0 < s := by linarith only [hs0, hh]
  -- `|2*a*y0 - 1| ≤ 11 / 10000`
  have hy0_rel : |2 * a * y0 - 1| ≤ 11 / 10000 := by
    have h1 : 2 * a * y0 - 1 = (2 * a) * (y0 - 1 / (2 * s)) + (a - s) / s := by
      field_simp; ring
    have h2 : |2 * a * (y0 - 1 / (2 * s))| ≤ 1001 / 1000 * (1 / 1000) := by
      rw [abs_mul, abs_of_pos (by linarith only [ha0'] : 0 < 2 * a)]
      have := mul_le_mul_of_nonneg_left hy0 (by linarith only [ha0'] : 0 ≤ 2 * a)
      have hdiv : 2 * a * (1 / 1000 * (1 / (2 * s))) = (a / s) * (1 / 1000) := by field_simp
      rw [hdiv] at this
      have has : a / s ≤ 1001 / 1000 := by
        rw [div_le_iff₀ hs0']; linarith only [ha'.2, hηh, hs0, hh]
      linarith only [this, has]
    have h3 : |(a - s) / s| ≤ 1 / 2 ^ 50 := by
      rw [abs_div, abs_of_pos hs0', div_le_iff₀ hs0']
      linarith only [ha, hηh, hs0, hh]
    rw [h1]
    exact (abs_add_le _ _).trans (by linarith only [h2, h3])
  -- `|d * y0 - d / (2*a)| = |d / (2*a)| * |2*a*y0 - 1| ≤ 2.11 * 11 / 10000 / 2^53 * h`
  have hdy : |d * y0 - d / (2 * a)| ≤ 235 / 100000 / 2 ^ 53 * h := by
    have hid : d * y0 - d / (2 * a) = (d / (2 * a)) * (2 * a * y0 - 1) := by field_simp
    rw [hid, abs_mul]
    have := mul_le_mul ht0 hy0_rel (abs_nonneg _) (by positivity)
    linarith only [this, hh]
  have hdy' := abs_le.1 hdy
  have ht0' := abs_le.1 ht0
  have hdyb : |d * y0| ≤ 214 / 100 / 2 ^ 53 * h := by
    rw [abs_le]; constructor <;> linarith only [hdy'.1, hdy'.2, ht0'.1, ht0'.2, hh]
  have hdyb' := abs_le.1 hdyb
  have ht' := abs_le.1 ht
  have hat0' := abs_le.1 hat0
  have hat : |a + t - h| ≤ 25 / 10 / 2 ^ 63 * h := by
    have e1 : a + t - h = (a + d / (2 * a) - h) + (d * y0 - d / (2 * a)) + (t - d * y0) := by ring
    rw [e1, abs_le]; constructor <;>
      linarith only [hat0'.1, hat0'.2, hdy'.1, hdy'.2, ht'.1, ht'.2, hdyb, hηh, hh]
  have htb : |t| ≤ 215 / 100 / 2 ^ 53 * h := by
    rw [abs_le]; constructor <;> linarith only [ht'.1, ht'.2, hdyb, hdyb'.1, hdyb'.2, hηh, hh]
  have hat' := abs_le.1 hat
  have htb' := abs_le.1 htb
  have hε0 : 0 ≤ ε := by rw [hε]; linarith only [ha0, hh]
  have hε1 : 199 / 200 / 2 ^ 61 * h ≤ ε := by rw [hε]; linarith only [ha0, hh]
  have hε2 : ε ≤ 201 / 200 / 2 ^ 61 * h := by rw [hε]; linarith only [ha1, hh]
  have b1 : |t - ε| ≤ 22 / 10 / 2 ^ 53 * h := by
    rw [abs_le]; constructor <;> linarith only [htb'.1, htb'.2, hε0, hε2, hh]
  have b2 : |t + ε| ≤ 22 / 10 / 2 ^ 53 * h := by
    rw [abs_le]; constructor <;> linarith only [htb'.1, htb'.2, hε0, hε2, hh]
  have htm' := abs_le.1 htm
  have htp' := abs_le.1 htp
  refine ⟨hat, htb, hah, ?_, ?_⟩ <;>
    linarith only [hat'.1, hat'.2, htm'.1, htm'.2, htp'.1, htp'.2, b1, b2, hε1, hε2, hηh, hh]

set_option maxRecDepth 10000 in
/-- **Fast root step**: `rLoFast` and `rHiFast` enclose `h = √(X² + Y²)`, and `th + tlFast` is within
`2.4·2^-63·h` of `h`. -/
theorem rootFast_spec (nf : Bool) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y)
    (hY : 2 ^ (-480 : ℤ) ≤ val Y) (hYX : val Y ≤ val X) (hX : val X ≤ 2 ^ (424 : ℤ)) :
    Fin64 (rTh X Y) ∧ Fin64 (rTlFast nf X Y) ∧ Fin64 (rLoFast nf X Y) ∧ Fin64 (rHiFast nf X Y) ∧
      |val (rTh X Y) + val (rTlFast nf X Y) - Real.sqrt (val X ^ 2 + val Y ^ 2)| ≤
        25 / 10 / 2 ^ 63 * Real.sqrt (val X ^ 2 + val Y ^ 2) ∧
      |val (rTh X Y) - Real.sqrt (val X ^ 2 + val Y ^ 2)| ≤
        207 / 100 / 2 ^ 53 * Real.sqrt (val X ^ 2 + val Y ^ 2) ∧
      ∃ lr hr : ℝ, val (rLoFast nf X Y) = Model.roundAt fmt lr ∧
        val (rHiFast nf X Y) = Model.roundAt fmt hr ∧
        lr ≤ Real.sqrt (val X ^ 2 + val Y ^ 2) ∧ Real.sqrt (val X ^ 2 + val Y ^ 2) ≤ hr := by
  obtain ⟨fr, fe, br, bre, be⟩ := sq_spec nf fX fY hY hYX hX
  have hp := two_zpow_pos (-480 : ℤ)
  have hY0 : 0 ≤ val Y := hp.le.trans hY
  set S := val X ^ 2 + val Y ^ 2 with hSdef
  set h := Real.sqrt S with hhdef
  have hS1 : S ≤ 2 ^ (849 : ℤ) := by
    have : val X ^ 2 ≤ (2 : ℝ) ^ (848 : ℤ) := by
      rw [show (848 : ℤ) = 424 + 424 by norm_num, zpow_add₀ (by norm_num), sq]
      exact mul_le_mul hX hX (hY0.trans hYX) (two_zpow_pos _).le
    have hYX2 : val Y ^ 2 ≤ val X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
    calc S = val X ^ 2 + val Y ^ 2 := hSdef
      _ ≤ 2 ^ (848 : ℤ) + 2 ^ (848 : ℤ) := add_le_add this (hYX2.trans this)
      _ = 2 ^ (849 : ℤ) := by rw [show (849 : ℤ) = 848 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have hS0 : (2 : ℝ) ^ (-959 : ℤ) ≤ S := by
    have : (2 : ℝ) ^ (-960 : ℤ) = 2 ^ (-480 : ℤ) * 2 ^ (-480 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have h1 := mul_le_mul hY hY hp.le hY0
    have h2 := mul_le_mul (hY.trans hYX) (hY.trans hYX) hp.le (hY0.trans hYX)
    rw [← sq] at h1
    rw [← sq] at h2
    have h3 : (2 : ℝ) ^ (-959 : ℤ) = 2 ^ (-960 : ℤ) + 2 ^ (-960 : ℤ) := by
      rw [show (-959 : ℤ) = -960 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    linarith only [h1, h2, h3, this, hSdef]
  have hSp : 0 < S := lt_of_lt_of_le (two_zpow_pos _) hS0
  have hh0 : 0 < h := Real.sqrt_pos.2 hSp
  have hhS : h ^ 2 = S := Real.sq_sqrt hSp.le
  have hh1 : h ≤ 2 ^ (425 : ℤ) := by
    rw [hhdef, show (2 : ℝ) ^ (425 : ℤ) = Real.sqrt (2 ^ (850 : ℤ)) by
      rw [show (850 : ℤ) = 425 * 2 by norm_num, zpow_mul, zpow_two,
        Real.sqrt_mul_self (two_zpow_pos _).le]]
    exact Real.sqrt_le_sqrt (hS1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hh2 : (2 : ℝ) ^ (-480 : ℤ) ≤ h := by
    rw [hhdef, show (2 : ℝ) ^ (-480 : ℤ) = Real.sqrt (2 ^ (-960 : ℤ)) by
      rw [show (-960 : ℤ) = -480 * 2 by norm_num, zpow_mul, zpow_two,
        Real.sqrt_mul_self (two_zpow_pos _).le]]
    exact Real.sqrt_le_sqrt ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hS0)
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have hηh : η ≤ h / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hh2 (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hηS : η ≤ S / 2 ^ 110 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hS0 (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 110 = 2 ^ (110 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  set r := val (sqR X Y) with hrdef
  set e := val (sqE nf X Y) with hedef
  have br' := abs_le.1 br
  have be' := abs_le.1 be
  have hr_lo : (2 : ℝ) ^ (-960 : ℤ) ≤ r := by
    have h2 : (2 : ℝ) ^ (-959 : ℤ) = 2 * 2 ^ (-960 : ℤ) := by
      rw [show (-959 : ℤ) = -960 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    linarith only [br'.1, hS0, h2, hSp, two_zpow_pos (-960 : ℤ)]
  have hr_hi : r ≤ 2 ^ (850 : ℤ) := by
    have h2 : (2 : ℝ) ^ (850 : ℤ) = 2 * 2 ^ (849 : ℤ) := by
      rw [show (850 : ℤ) = 849 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    have h1 : 21 / 10 / 2 ^ 53 * S ≤ S := by linarith only [hSp]
    rw [h2]
    generalize (2 : ℝ) ^ (849 : ℤ) = T at hS1 ⊢
    linarith only [br'.2, h1, hS1]
  have hr0 : 0 ≤ r := (two_zpow_pos _).le.trans hr_lo
  -- `th = √r`
  have fa : Fin64 (rTh X Y) := sqrt_fin fr hr0
  have va : val (rTh X Y) = Model.roundAt fmt (Real.sqrt r) := sqrt_val fr hr0
  set s := Real.sqrt r with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr0
  have ra := round_err s
  rw [← va, abs_of_nonneg hs0, hu] at ra
  set a := val (rTh X Y) with hadef
  have hsh := sqrt_close hh0 hhS hs0 hs2 br
  have hsh' := abs_le.1 hsh
  have ra' := abs_le.1 ra
  have ha1 : a ≤ 2 * h := by linarith only [ra'.2, hsh'.2, hηh, hh0]
  have ha0 : h / 2 ≤ a := by linarith only [ra'.1, hsh'.1, hsh'.2, hηh, hh0]
  have haa : a * a ≤ 4 * S := by rw [← hhS]; nlinarith only [ha1, ha0, hh0]
  -- `ρ = RN(a² - r)`
  obtain ⟨fρ, vρ⟩ := rho_spec nf fa fr hhS hh1 hh2
    (by rw [abs_le]; constructor <;> linarith only [br'.1, br'.2, hSp])
    (by rw [abs_le]; constructor <;> linarith only [ra'.1, ra'.2, hsh'.1, hsh'.2, hηh, hh0])
  have rρ := round_err (a ^ 2 - r)
  rw [← vρ, hu] at rρ
  set ρ := val (rhoF nf (rTh X Y) (sqR X Y)) with hρdef
  have hρ0 : |a ^ 2 - r| ≤ 4 * S := by
    rw [abs_le, sq]; constructor <;> linarith only [haa, br'.1, br'.2, hSp, mul_self_nonneg a]
  have rρ' := abs_le.1 rρ
  have hρb : |ρ| ≤ 5 * S := by
    have hρ0' := abs_le.1 hρ0
    rw [abs_le]; constructor <;> linarith only [rρ'.1, rρ'.2, hρ0, hρ0'.1, hρ0'.2, hηS, hSp, hη0]
  have hρb' := abs_le.1 hρb
  have hC2 : (2 : ℝ) ^ (849 : ℤ) * 16 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 849 + 174 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by
      rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (two_zpow_pos _).le
  have fd : Fin64 (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) :=
    sub_fin fe fρ (by
      rw [← hedef, ← hρdef, abs_le]
      generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC2 ⊢
      generalize (2 : ℝ) ^ (849 : ℤ) = T at hS1 hC2
      constructor <;> linarith only [be'.1, be'.2, hρb'.1, hρb'.2, hS1, hC2, hSp])
  have vd := sub_val fd
  have rd := round_err (e - ρ)
  rw [← vd, hu] at rd
  set d := val (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) with hddef
  have rd' := abs_le.1 rd
  have hdb : |d| ≤ 7 * S := by
    have : |e - ρ| ≤ 6 * S := by rw [abs_le]; constructor <;> linarith only [be'.1, be'.2, hρb'.1, hρb'.2, hSp]
    have this' := abs_le.1 this
    rw [abs_le]; constructor <;> linarith only [rd'.1, rd'.2, this, this'.1, this'.2, hηS, hSp, hη0]
  -- `y0 = rsqrt512 r`
  obtain ⟨fy0, hy0⟩ := rsqrt512_spec fr hr_lo hr_hi
  set y0 := val (rsqrt512 (sqR X Y)) with hy0def
  have hs0' : 0 < s := Real.sqrt_pos.2 (lt_of_lt_of_le (two_zpow_pos _) hr_lo)
  have hsp : h / 2 ≤ s := by linarith only [hsh'.1, hh0]
  have hy0b : |y0| ≤ 2 / h := by
    have hy0' : -(1 / 1000 * (1 / (2 * s))) ≤ y0 - 1 / (2 * s) ∧
        y0 - 1 / (2 * s) ≤ 1 / 1000 * (1 / (2 * s)) := abs_le.1 hy0
    have h1 : 1 / (2 * s) ≤ 1 / h := by
      rw [div_le_div_iff₀ (by positivity) hh0]; linarith only [hsp]
    have h2 : 0 < 1 / (2 * s) := by positivity
    rw [show (2 : ℝ) / h = 2 * (1 / h) by ring, abs_le]
    constructor <;> linarith only [hy0'.1, hy0'.2, h1, h2, show 0 < 1 / h by positivity]
  have hC1 : (2 : ℝ) ^ (425 : ℤ) * 32 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 425 + 598 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by
      rw [show (32 : ℝ) = 2 ^ (5 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (two_zpow_pos _).le
  have hbig : ∀ v : ℝ, |v| ≤ 32 * h → |v| ≤ 2 ^ (1023 : ℤ) := by
    intro v hv
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC1 ⊢
    generalize (2 : ℝ) ^ (425 : ℤ) = Q at hh1 hC1
    linarith only [hv, hh1, hC1, hh0]
  have hdy0 : |d * y0| ≤ 14 * h := by
    rw [abs_mul]
    have := mul_le_mul hdb hy0b (abs_nonneg _) (by positivity)
    have hSh : 7 * S * (2 / h) = 14 * h := by rw [← hhS, sq]; field_simp; ring
    linarith only [this, hSh]
  have ft : Fin64 (rTlFast nf X Y) := mul_fin fd fy0 (hbig _ (by linarith only [hdy0, hh0]))
  have vt : val (rTlFast nf X Y) = Model.roundAt fmt (d * y0) := by rw [rTlFast, mul_val ft]
  have rt := round_err (d * y0)
  rw [← vt, hu] at rt
  -- `ε = th · 2^-61`, exact
  obtain ⟨fq, vq⟩ := wEpsF_spec
  have hq0 := two_zpow_pos (-61 : ℤ)
  have hq1 : (2 : ℝ) ^ (-61 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have ha2 : (2 : ℝ) ^ (-480 : ℤ) / 2 ≤ a := by linarith only [hh2, ha0]
  have hn1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-480 : ℤ) / 2 := by
    rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hn' : (2 : ℝ) ^ (-1022 : ℤ) ≤ a * 2 ^ (-61 : ℤ) := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-480 : ℤ) / 2 * 2 ^ (-61 : ℤ) := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (mul_le_mul_of_nonneg_right ha2 hq0.le)
  have fε : Fin64 (rEpsFast X Y) := mul_fin fa fq (hbig _ (by
    rw [vq, abs_of_nonneg (mul_nonneg (by linarith only [ha0, hh0]) hq0.le)]
    have := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ a by linarith only [ha0, hh0])
    linarith only [this, ha1, hh0]))
  have vε : val (rEpsFast X Y) = a / 2 ^ 61 := by
    rw [rEpsFast, mul_val fε, vq, ← hadef,
      roundAt_mul_two_zpow (-61) (by rw [abs_of_pos (by linarith only [ha0, hh0])]; linarith only [hn1, ha2])
        (by rw [abs_of_pos (mul_pos (by linarith only [ha0, hh0]) hq0)]; exact hn'),
      roundAt_of_onGrid (onGrid_val fa), zpow_neg]
    norm_num [div_eq_mul_inv]; rfl
  set t := val (rTlFast nf X Y) with htdef
  set ε := val (rEpsFast X Y) with hεdef
  have htb0 : |t| ≤ 15 * h := by
    have rt' := abs_le.1 rt
    rw [abs_le]; constructor <;> linarith only [rt'.1, rt'.2, hdy0, abs_le.1 hdy0, hηh, hh0]
  have hεb : 0 ≤ ε ∧ ε ≤ h := by
    rw [vε]; constructor <;> linarith only [ha0, ha1, hh0]
  have fm : Fin64 (rTlFast nf X Y - rEpsFast X Y) := sub_fin ft fε (hbig _ (by
    have := abs_le.1 htb0; rw [← htdef, ← hεdef, abs_le]; constructor <;> linarith only [this.1, this.2, hεb.1, hεb.2, hh0]))
  have fp : Fin64 (rTlFast nf X Y + rEpsFast X Y) := add_fin ft fε (hbig _ (by
    have := abs_le.1 htb0; rw [← htdef, ← hεdef, abs_le]; constructor <;> linarith only [this.1, this.2, hεb.1, hεb.2, hh0]))
  have rm := round_err (t - ε)
  have rp := round_err (t + ε)
  rw [← sub_val fm, hu] at rm
  rw [← add_val fp, hu] at rp
  obtain ⟨hat, htb, hah, hl1, hr1⟩ := fast_err hh0 hhS hs0 hs2 hη0 hηh hηS br bre ra rρ rd hy0 rt vε rm rp
  have hlo_b : |a + val (rTlFast nf X Y - rEpsFast X Y)| ≤ 32 * h := by
    have rm' := abs_le.1 rm; have htb' := abs_le.1 htb
    have hte : |t - ε| ≤ 2 * h := by rw [abs_le]; constructor <;> linarith only [htb'.1, htb'.2, hεb.1, hεb.2, hh0]
    rw [abs_le]; constructor <;> linarith only [rm'.1, rm'.2, hte, htb'.1, htb'.2, hεb.1, hεb.2, ha0, ha1, hηh, hh0]
  have hhi_b : |a + val (rTlFast nf X Y + rEpsFast X Y)| ≤ 32 * h := by
    have rp' := abs_le.1 rp; have htb' := abs_le.1 htb
    have hte : |t + ε| ≤ 2 * h := by rw [abs_le]; constructor <;> linarith only [htb'.1, htb'.2, hεb.1, hεb.2, hh0]
    rw [abs_le]; constructor <;> linarith only [rp'.1, rp'.2, hte, htb'.1, htb'.2, hεb.1, hεb.2, ha0, ha1, hηh, hh0]
  have fl : Fin64 (rLoFast nf X Y) := add_fin fa fm (hbig _ hlo_b)
  have fh : Fin64 (rHiFast nf X Y) := add_fin fa fp (hbig _ hhi_b)
  exact ⟨fa, ft, fl, fh, hat, hah, _, _, add_val fl, add_val fh, hl1, hr1⟩

/-! ## Fast-path wrapper lemma on `X, Y` -/

private theorem not_nan_of_lt_left {a b : Binary64} (h : a < b) :
    ExecFloat.Binary.isNaN a = false := by
  rw [ExecFloat.Binary.lt_iff_compare_eq_lt] at h
  cases hn : ExecFloat.Binary.isNaN a
  · rfl
  · rw [(Model.compare_eq_none_iff _ _).2 (.inl hn)] at h
    cases h

private theorem not_nan_of_lt_right {a b : Binary64} (h : a < b) :
    ExecFloat.Binary.isNaN b = false := by
  rw [ExecFloat.Binary.lt_iff_compare_eq_lt] at h
  cases hn : ExecFloat.Binary.isNaN b
  · rfl
  · rw [(Model.compare_eq_none_iff _ _).2 (.inr hn)] at h
    cases h

private theorem not_inf_lt_hi : ¬ (inf64 < (ExecFloat.Binary.ofNatBits w2p400 : Binary64)) := by
  decide

private theorem fin_absW_of_lt_hi {x : Binary64}
    (h : absW x < ExecFloat.Binary.ofNatBits w2p400) : Fin64 x ∧ Fin64 (absW x) := by
  have hnn := not_nan_of_lt_left h
  have hw := toNatBits_lt64 x
  have habs_bits : ExecFloat.Binary.toNatBits (absW x) = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    unfold absW wAbs
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    exact toNatBits_ofNatBits_lt _ (by omega)
  have hle := word_not_nan hnn
  rw [habs_bits, Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63)] at hle
  have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0x7ff0000000000000 := by
    intro heq
    have hinf : absW x = inf64 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (absW x), habs_bits, heq]; rfl
    exact not_inf_lt_hi (hinf ▸ h)
  have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by omega
  have fx : Fin64 x := fin_of_magword hlt
  exact ⟨fx, (absW_spec fx).1⟩

private theorem fin_absW_of_lt_absW {x y : Binary64} (h : absW x < absW y) (fy : Fin64 (absW y)) :
    Fin64 x ∧ Fin64 (absW x) := by
  have hnn := not_nan_of_lt_left h
  have hw := toNatBits_lt64 x
  have habs_bits : ExecFloat.Binary.toNatBits (absW x) = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    unfold absW wAbs
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    exact toNatBits_ofNatBits_lt _ (by omega)
  have hle := word_not_nan hnn
  rw [habs_bits, Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63)] at hle
  have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0x7ff0000000000000 := by
    intro heq
    have hinf : absW x = inf64 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (absW x), habs_bits, heq]; rfl
    rw [hinf, ExecFloat.Binary.lt_iff_compare_eq_lt] at h
    have hfy : ExecFloat.Binary.isFinite (absW y) = true := fy
    have hny : Model.isNaN (ExecFloat.Binary.toModel (absW y)) = false := not_nan_of_fin hfy
    have hlt_e := (Model.compare_eq_some_lt_iff_toEReal_lt
      (show Model.toEReal? (ExecFloat.Binary.toModel inf64) = some ⊤ by decide)
      (Model.toEReal?_eq_some_toReal_of_isFinite_eq_true _ hfy)).1 h
    exact not_lt_of_ge le_top hlt_e
  have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by omega
  have fx : Fin64 x := fin_of_magword hlt
  exact ⟨fx, (absW_spec fx).1⟩

private theorem fin_absW_of_gt_lo_and_not_lt {x y : Binary64} (fx : Fin64 (absW x))
    (hnlt : ¬ absW x < absW y) (hgt : ExecFloat.Binary.ofNatBits w2m400 < absW y) :
    Fin64 y ∧ Fin64 (absW y) := by
  have hnn := not_nan_of_lt_right hgt
  have hw := toNatBits_lt64 y
  have habs_bits : ExecFloat.Binary.toNatBits (absW y) = ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
    unfold absW wAbs
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    exact toNatBits_ofNatBits_lt _ (by omega)
  have hle := word_not_nan hnn
  rw [habs_bits, Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 2 ^ 63)] at hle
  have hne : ExecFloat.Binary.toNatBits y % 2 ^ 63 ≠ 0x7ff0000000000000 := by
    intro heq
    have hinf : absW y = inf64 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (absW y), habs_bits, heq]; rfl
    apply hnlt
    rw [hinf, ExecFloat.Binary.lt_iff_compare_eq_lt]
    exact (Model.compare_eq_some_lt_iff_toEReal_lt
      (Model.toEReal?_eq_some_toReal_of_isFinite_eq_true _ fx)
      (show Model.toEReal? (ExecFloat.Binary.toModel inf64) = some ⊤ by decide)).2
      (EReal.coe_lt_top _)
  have hlt : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x7ff0000000000000 := by omega
  have fy : Fin64 y := fin_of_magword hlt
  exact ⟨fy, (absW_spec fy).1⟩

/-- If `ax < ay` picks `X, Y` and `X < 2^400` and `2^-400 < Y`, then `x, y` are finite and
`2^-400 < Y ≤ X < 2^400`. -/
theorem fp_range_spec {x y : Binary64}
    (hXlt : (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400)
    (hYgt : ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y)) :
    Fin64 x ∧ Fin64 y ∧
      Fin64 (if absW x < absW y then absW y else absW x) ∧
      Fin64 (if absW x < absW y then absW x else absW y) ∧
      2 ^ (-400 : ℤ) < val (if absW x < absW y then absW x else absW y) ∧
      val (if absW x < absW y then absW x else absW y) ≤
        val (if absW x < absW y then absW y else absW x) ∧
      val (if absW x < absW y then absW y else absW x) < 2 ^ (400 : ℤ) ∧
      val (if absW x < absW y then absW y else absW x) ^ 2 +
        val (if absW x < absW y then absW x else absW y) ^ 2 = val x ^ 2 + val y ^ 2 := by
  obtain ⟨fhi, vhi⟩ := w2p400_spec
  obtain ⟨flo, vlo⟩ := w2m400_spec
  by_cases hc : absW x < absW y
  · simp only [hc, ↓reduceIte] at hXlt hYgt ⊢
    obtain ⟨fy, fay⟩ := fin_absW_of_lt_hi hXlt
    obtain ⟨fx, fax⟩ := fin_absW_of_lt_absW hc fay
    have hvx := (absW_spec fx).2
    have hvy := (absW_spec fy).2
    refine ⟨fx, fy, fay, fax, ?_, ?_, ?_, ?_⟩
    · rw [← vlo]; exact (lt_iff flo fax).1 hYgt
    · exact ((lt_iff fax fay).1 hc).le
    · rw [← vhi]; exact (lt_iff fay fhi).1 hXlt
    · rw [hvx, hvy, sq_abs, sq_abs, add_comm]
  · simp only [hc, ↓reduceIte] at hXlt hYgt ⊢
    obtain ⟨fx, fax⟩ := fin_absW_of_lt_hi hXlt
    obtain ⟨fy, fay⟩ := fin_absW_of_gt_lo_and_not_lt fax hc hYgt
    have hvx := (absW_spec fx).2
    have hvy := (absW_spec fy).2
    refine ⟨fx, fy, fax, fay, ?_, ?_, ?_, ?_⟩
    · rw [← vlo]; exact (lt_iff flo fay).1 hYgt
    · exact not_lt.1 (fun h => hc ((lt_iff fax fay).2 h))
    · rw [← vhi]; exact (lt_iff fax fhi).1 hXlt
    · rw [hvx, hvy, sq_abs, sq_abs]

/-! ## The fast `hypot_cr` model and MathriIR program -/

/-- The fast-path `hypot_cr` model: falls back to `hypotCR nf x y` outside `2^-400 < Y ≤ X < 2^400`
or when `rLoFast < rHiFast`. -/
def hypotCRFast (nf : Bool) (x y : Binary64) : Binary64 :=
  let ax := absW x
  let ay := absW y
  let X := if ax < ay then ay else ax
  let Y := if ax < ay then ax else ay
  if X < ExecFloat.Binary.ofNatBits w2p400 then
    if ExecFloat.Binary.ofNatBits w2m400 < Y then
      if rLoFast nf X Y < rHiFast nf X Y then hypotCR nf x y else rLoFast nf X Y
    else hypotCR nf x y
  else hypotCR nf x y

theorem hypotCRFast_spec (nf : Bool) : HypotSpec64CR (hypotCRFast nf) := by
  have hcr := hypotCR_spec nf
  have hfast_fin : ∀ x y : Binary64,
      (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400 →
      ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y) →
      Fin64 x ∧ Fin64 y ∧ norm (val x) (val y) < ovf64 ∧ 0 < norm (val x) (val y) := by
    intro x y hX hY
    obtain ⟨fx, fy, -, -, hYlo, hYX, hXhi, hsq⟩ := fp_range_spec hX hY
    set X := if absW x < absW y then absW y else absW x
    set Y := if absW x < absW y then absW x else absW y
    have hY0 : 0 ≤ val Y := (two_zpow_pos (-400 : ℤ)).le.trans hYlo.le
    have hnorm : norm (val x) (val y) = Real.sqrt (val X ^ 2 + val Y ^ 2) := by
      unfold norm; rw [hsq]
    have hpos : 0 < norm (val x) (val y) := by
      rw [hnorm]
      have : val Y ≤ Real.sqrt (val X ^ 2 + val Y ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (val X)])
      exact lt_of_lt_of_le (lt_trans (two_zpow_pos (-400 : ℤ)) hYlo) this
    have hlt_ovf : norm (val x) (val y) < ovf64 := by
      rw [hnorm, ovf64_def]
      have hX2 : val X ^ 2 < 2 ^ (800 : ℤ) := by
        have : (2 : ℝ) ^ (800 : ℤ) = 2 ^ (400 : ℤ) * 2 ^ (400 : ℤ) := by
          rw [← zpow_add₀ (by norm_num)]; norm_num
        rw [this, sq]
        exact mul_lt_mul'' hXhi hXhi (hY0.trans hYX) (hY0.trans hYX)
      have hY2 : val Y ^ 2 ≤ val X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
      have hs : Real.sqrt (val X ^ 2 + val Y ^ 2) < 2 ^ (401 : ℤ) := by
        rw [show (2 : ℝ) ^ (401 : ℤ) = Real.sqrt (2 ^ (802 : ℤ)) by
          rw [show (802 : ℤ) = 401 * 2 by norm_num, zpow_mul, zpow_two,
            Real.sqrt_mul_self (two_zpow_pos _).le]]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        have h802 : (2 : ℝ) ^ (802 : ℤ) = 4 * 2 ^ (800 : ℤ) := by
          rw [show (802 : ℤ) = 800 + 2 by norm_num, zpow_add₀ (by norm_num),
            show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]; ring
        have h800p := two_zpow_pos (800 : ℤ)
        rw [h802]
        generalize (2 : ℝ) ^ (800 : ℤ) = T at hX2 h800p ⊢
        linarith only [hX2, hY2, h800p]
      have h401 : (2 : ℝ) ^ (401 : ℤ) < 2 ^ 1024 - 2 ^ 970 := by
        have h1 : (2 : ℝ) ^ (401 : ℤ) < 2 ^ (1023 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
        have h2 : (2 : ℝ) ^ (970 : ℤ) < 2 ^ (1023 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
        have h3 : (2 : ℝ) ^ (1024 : ℕ) = 2 * (2 : ℝ) ^ (1023 : ℤ) := by
          rw [← zpow_natCast (2 : ℝ) 1024, show ((1024 : ℕ) : ℤ) = 1023 + 1 by norm_num,
            zpow_add_one₀ (by norm_num)]; ring
        have h4 : (2 : ℝ) ^ (970 : ℕ) = (2 : ℝ) ^ (970 : ℤ) := (zpow_natCast 2 970).symm
        rw [h3, h4]
        generalize (2 : ℝ) ^ (1023 : ℤ) = A at h1 h2 ⊢
        generalize (2 : ℝ) ^ (970 : ℤ) = B at h2 ⊢
        generalize (2 : ℝ) ^ (401 : ℤ) = C at h1 ⊢
        linarith only [h1, h2]
      exact hs.trans h401
    exact ⟨fx, fy, hlt_ovf, hpos⟩
  have hslow : ∀ x y : Binary64,
      (¬((if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400) ∨
        ¬(ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y))) →
      hypotCRFast nf x y = hypotCR nf x y := by
    intro x y h
    unfold hypotCRFast; dsimp only
    rcases h with hX | hY
    · simp only [hX, ↓reduceIte]
    · by_cases hX : (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400
      · simp only [hX, hY, ↓reduceIte]
      · simp only [hX, ↓reduceIte]
  refine ⟨fun x y fx fy hlt => ?_, fun x y fx fy hov => ?_, ?_, ?_, ?_⟩
  · unfold hypotCRFast; dsimp only
    set X := if absW x < absW y then absW y else absW x
    set Y := if absW x < absW y then absW x else absW y
    by_cases hX : X < ExecFloat.Binary.ofNatBits w2p400
    · simp only [hX, ↓reduceIte]
      by_cases hY : ExecFloat.Binary.ofNatBits w2m400 < Y
      · simp only [hY, ↓reduceIte]
        by_cases hlt' : rLoFast nf X Y < rHiFast nf X Y
        · simp only [hlt', ↓reduceIte]; exact hcr.1 x y fx fy hlt
        · simp only [hlt', ↓reduceIte]
          obtain ⟨-, -, fX, fY, hYlo, hYX, hXhi, hsq⟩ := fp_range_spec hX hY
          have hY480 : (2 : ℝ) ^ (-480 : ℤ) ≤ val Y :=
            (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hYlo.le
          have hX424 : val X ≤ 2 ^ (424 : ℤ) :=
            hXhi.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
          obtain ⟨-, -, fl, fh, -, -, lr, hr, vlo, vhi, hl1, hr1⟩ :=
            rootFast_spec nf fX fY hY480 hYX hX424
          have hlh : val (rLoFast nf X Y) ≤ val (rHiFast nf X Y) := by
            rw [vlo, vhi]; exact Model.roundAt_mono fmt (hl1.trans hr1)
          have heq : val (rLoFast nf X Y) = val (rHiFast nf X Y) :=
            le_antisymm hlh (not_lt.1 (fun h' => hlt' ((lt_iff fl fh).2 h')))
          have hrn : val (rLoFast nf X Y) = Model.roundAt fmt (Real.sqrt (val X ^ 2 + val Y ^ 2)) :=
            (pick_eq vlo (heq.trans vhi) hl1 hr1).symm
          exact ⟨fl, by unfold norm; rw [← hsq]; exact hrn⟩
      · simp only [hY, ↓reduceIte]; exact hcr.1 x y fx fy hlt
    · simp only [hX, ↓reduceIte]; exact hcr.1 x y fx fy hlt
  · rw [hslow x y (by
      by_contra h; push Not at h
      linarith only [(hfast_fin x y h.1 h.2).2.2.1, hov])]
    exact hcr.2.1 x y fx fy hov
  · intro x y hinf
    rw [hslow x y (by
      by_contra h; push Not at h
      obtain ⟨fx, fy, -, -⟩ := hfast_fin x y h.1 h.2
      rcases hinf with (rfl | rfl) | (rfl | rfl) <;>
        first | exact Bool.noConfusion (by simpa [Fin64] using fx)
              | exact Bool.noConfusion (by simpa [Fin64] using fy))]
    exact hcr.2.2.1 x y hinf
  · intro x y hnan hni
    rw [hslow x y (by
      by_contra h; push Not at h
      obtain ⟨fx, fy, -, -⟩ := hfast_fin x y h.1 h.2
      rcases hnan with hx | hy
      · exact nan_not_fin hx fx
      · exact nan_not_fin hy fy)]
    exact hcr.2.2.2.1 x y hnan hni
  · intro x y fx fy hx0 hy0
    rw [hslow x y (by
      by_contra h; push Not at h
      have hpos := (hfast_fin x y h.1 h.2).2.2.2
      rw [norm, hx0, hy0] at hpos; norm_num at hpos)]
    exact hcr.2.2.2.2 x y fx fy hx0 hy0

/-- Cold helper name for the full `hypot_cr` fallback. -/
def crSlowName (nf : Bool) : String :=
  if nf then "hypot_cr_nf_slow" else "hypot_cr_slow"

/-- Cold call to the full `hypot_cr` fallback on `(x, y)`. -/
def crSlowCall (nf : Bool) {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["x", "y"]) (crSlowName nf) .cold
    (hShellIR (kerIR nf)) (.tcons x (.tcons y .tnil))

/-- The fast `rsqrt512` lookup on `r` in `v# 0`. -/
def rsqrt512IR {Γ : List Ty} (r : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "Table estimate of 1/(2 sqrt r), relative error 1/1000: 9 bits of r index it,") <|
  .note (.rem "the exponent of r is halved and subtracted.") <|
  .let_ "ur" (.bits64 r)
    (.ofBits64 (.isub (.table "" rsqrt512Tab (.trunc (.and (.shr (v# 0) 44) (.word 511#64))))
      (.shl (.shr (v# 0) 53) 52)))

/-- The fast-path `hypot_cr` IR on finite arguments. -/
def crFastIR0 (nf : Bool) : Exp [.f64, .f64] .f64 :=
  -- [y, x]
  -- ax: [ax, y, x]
  .note (.rem "Fast correctly rounded hypot of finite x, y. X = max(|x|, |y|),") <|
  .note (.rem "Y = min(|x|, |y|).") <|
  .let_ "ax" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
  -- ay: [ay, ax, y, x]
  (.let_ "ay" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
  -- c: [c, ay, ax, y, x]
  (.let_ "c" (.lt64 (v# 1) (v# 0))
  -- X: [X, c, ay, ax, y, x]
  (.let_ "X" (.ite (v# 0) (v# 1) (v# 2))
  -- Y: [Y, X, c, ay, ax, y, x]
  (.let_ "Y" (.ite (v# 1) (v# 3) (v# 2))
    (.note (.rem "Outside X < 2^400 and Y > 2^-400 the full program runs (cold).") <|
     .ite (.lt64 (v# 1) (.f64 w2p400))
      (.ite (.lt64 (.f64 w2m400) (v# 0))
        -- P: [P, Y, X, c, ay, ax, y, x]
        (.note (.rem "r + e = X^2 + Y^2, r = RN(P + Q), with the errors of the squares in e.") <|
         .let_ "P" (.mul64 (v# 1) (v# 1))
        -- Q: [Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "Q" (.mul64 (v# 1) (v# 1))
        -- r: [r, Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "r" (.add64 (v# 1) (v# 0))
        -- th: [th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.note (.rem "th = sqrt(r), then the correction tl = (e - RN(th^2 - r))*y0 with") <|
         .note (.rem "y0 ~ 1/(2 sqrt r).") <|
         .let_ "th" (.sqrt64 (v# 0))
        -- e: [e, th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "e" (.add64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3)))
            (.add64 (sqErrIR nf (v# 5) (v# 3)) (sqErrIR nf (v# 4) (v# 2))))
        -- y0: [y0, e, th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "y0" (rsqrt512IR (v# 2))
        -- tl: [tl, y0, e, th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "tl" (.mul64 (.sub64 (v# 1) (rhoIR nf (v# 2) (v# 3))) (v# 0))
        -- eps: [eps, tl, y0, e, th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.note (.rem "lo <= h <= hi with half width eps = th*2^-61. lo = hi: it is the rounded") <|
         .note (.rem "result; else the full program (cold).") <|
         .let_ "eps" (.mul64 (v# 3) (.f64 wEpsF))
        -- lo: [lo, eps, tl, y0, e, th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "lo" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
        -- hi: [hi, lo, eps, tl, y0, e, th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "hi" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
          (.ite (.lt64 (v# 1) (v# 0))
            (crSlowCall nf (v# 16) (v# 15))
            (v# 1))))))))))))
        (crSlowCall nf (v# 6) (v# 5)))
      (crSlowCall nf (v# 6) (v# 5)))))))

/-- The word `|x|` is below the infinity word: `x` is finite (an integer test: no flag on a NaN). -/
def finWord (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
    (0x7ff0000000000000#64).toNat

/-- The fast-path `hypot_cr` model with the integer finiteness gate (no flag on a NaN or infinity). -/
noncomputable def hypotCRFastQ (nf : Bool) (x y : Binary64) : Binary64 :=
  open Classical in if finWord x ∧ finWord y then hypotCRFast nf x y else hypotCR nf x y

/-- The fast `hypot_cr` IR behind an integer finiteness test: the comparisons of `crFastIR0` only
see finite values, so no flag is raised on a NaN. -/
def crFastIR (nf : Bool) : Exp [.f64, .f64] .f64 :=
  .note (.rem "Infinities and NaN, told by integer tests (no flag on a NaN), take the full") <|
  .note (.rem "program.") <|
  .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
      (crFastIR0 nf)
      (crSlowCall nf (v# 1) (v# 0)))
    (crSlowCall nf (v# 1) (v# 0))

/-- The fast `mathri_hypot_cr` program. -/
def crFastFn (nf : Bool) (name : String) : Fn2D := ⟨name, crFastIR nf⟩

theorem rsqrt512IR_eval {Γ : List Ty} (r : Exp Γ .f64) (ρ : Env Γ) :
    (rsqrt512IR r).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      rsqrt512 (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold rsqrt512IR rsqrt512
  simp only [Exp.evalP, Env.get, rsqrt_len]
  congr 2
  rw [BitVec.toNat_setWidth]
  have hlt : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)) >>> 44) &&& 511#64).toNat < 512 := by
    rw [BitVec.toNat_and, show (511#64).toNat = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by norm_num)
  rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32), Nat.mod_eq_of_lt hlt]
  rfl

theorem crSlowCall_eval (nf : Bool) {Γ : List Ty} (x y : Exp Γ .f64) (ρ : Env Γ) :
    (crSlowCall nf x y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      hypotCR nf (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold crSlowCall
  simp only [Exp.evalP, Env.pushT]
  exact hShellIR_run (kerIR_eval nf) _ _

/-- The inner kernel body of `crFastIR` in context `[Y, X, c, ay, ax, y, x]`. -/
private def crFastBody (nf : Bool) : Exp [.f64, .f64, .bool, .f64, .f64, .f64, .f64] .f64 :=
  .let_ "P" (.mul64 (v# 1) (v# 1))
  (.let_ "Q" (.mul64 (v# 1) (v# 1))
  (.let_ "r" (.add64 (v# 1) (v# 0))
  (.let_ "th" (.sqrt64 (v# 0))
  (.let_ "e" (.add64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3)))
      (.add64 (sqErrIR nf (v# 5) (v# 3)) (sqErrIR nf (v# 4) (v# 2))))
  (.let_ "y0" (rsqrt512IR (v# 2))
  (.let_ "tl" (.mul64 (.sub64 (v# 1) (rhoIR nf (v# 2) (v# 3))) (v# 0))
  (.let_ "eps" (.mul64 (v# 3) (.f64 wEpsF))
  (.let_ "lo" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  (.let_ "hi" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
    (.ite (.lt64 (v# 1) (v# 0))
      (crSlowCall nf (v# 16) (v# 15))
      (v# 1)))))))))))

private theorem crFastBody_eval (nf : Bool) (X Y : Binary64) (c : Bool) (ay ax y x : Binary64) :
    (crFastBody nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons Y (.cons X (.cons c (.cons ay (.cons ax (.cons y (.cons x .nil))))))) =
    if rLoFast nf X Y < rHiFast nf X Y then hypotCR nf x y else rLoFast nf X Y := by
  cases nf
  · simp only [crFastBody, Exp.evalP, Env.get, decide_eq_true_eq, rsqrt512IR_eval, crSlowCall_eval,
      sqErrIR, rhoIR, rLoFast, rHiFast, rTlFast, rEpsFast, rTh, sqR, sqE, sqEW, sqErr, rhoF]
    rfl
  · simp only [crFastBody, Exp.evalP, Env.get, decide_eq_true_eq, rsqrt512IR_eval, crSlowCall_eval,
      sqErrIR, rhoIR]
    rw [dkCall_eval (ρ := _) _ _ rfl, dkCall_eval (ρ := _) _ _ rfl, dkCall_eval (ρ := _) _ _ rfl]
    simp only [Exp.evalP, Env.get, rLoFast, rHiFast, rTlFast, rEpsFast, rTh, sqR, sqE, sqEW,
      sqErr, rhoF]
    rfl

private theorem crFastIR0_eval (nf : Bool) (x y : Binary64) :
    (crFastIR0 nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      hypotCRFast nf x y := by
  unfold crFastIR0 hypotCRFast
  simp only [Exp.evalP, Env.get]
  let ρ : Env [.f64, .f64, .bool, .f64, .f64, .f64, .f64] :=
    .cons (if decide (absW x < absW y) = true then absW x else absW y)
      (.cons (if decide (absW x < absW y) = true then absW y else absW x)
        (.cons (decide (absW x < absW y))
          (.cons (absW y) (.cons (absW x) (.cons y (.cons x .nil))))))
  change (if decide ((if decide (absW x < absW y) = true then absW y else absW x) <
      ExecFloat.Binary.ofNatBits w2p400) = true then
    if decide (ExecFloat.Binary.ofNatBits w2m400 <
        (if decide (absW x < absW y) = true then absW x else absW y)) = true then
      (crFastBody nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ
    else (crSlowCall nf (v# 6) (v# 5)).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ
  else (crSlowCall nf (v# 6) (v# 5)).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) = _
  rw [crFastBody_eval, crSlowCall_eval]
  simp only [ρ, Exp.evalP, Env.get, decide_eq_true_eq]

private theorem finWord_of_fin {x : Binary64} (hx : Fin64 x) : finWord x := by
  have hw := toNatBits_lt64 x
  have h := (fin_iff_word64 x).1 hx
  unfold finWord
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
  omega

private theorem hypotCRFastQ_eq (nf : Bool) : hypotCRFastQ nf = hypotCRFast nf := by
  funext x y
  unfold hypotCRFastQ
  by_cases h : finWord x ∧ finWord y
  · simp only [h, and_self, ite_true]
  · simp only [h, ite_false]
    symm
    unfold hypotCRFast
    by_cases h1 : (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400
    · by_cases h2 : ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y)
      · obtain ⟨fx, fy, -⟩ := fp_range_spec h1 h2
        exact absurd ⟨finWord_of_fin fx, finWord_of_fin fy⟩ h
      · simp only [h1, h2, ite_true, ite_false]
    · simp only [h1, ite_false]

private theorem crFastFn_run (nf : Bool) (name : String) :
    (crFastFn nf name).run = hypotCRFastQ nf := by
  funext x y
  unfold Fn2D.run crFastFn crFastIR hypotCRFastQ Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, crFastIR0_eval, crSlowCall_eval, finWord]
  split_ifs <;> first | (exfalso; omega) | simp_all

theorem crFastFn_spec (nf : Bool) (name : String) : HypotSpec64CR (crFastFn nf name).run := by
  rw [crFastFn_run, hypotCRFastQ_eq]; exact hypotCRFast_spec nf

end Mathri.Hypot.F64

