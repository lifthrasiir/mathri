/-
**`mathri_rsqrt_cr` is correctly rounded in every rounding mode**, with no axiom (`fn_spec`).

For a positive finite `x` (`ker_isRound`): the scaled input (`Mathri.F64.xs54_spec`) has the
exponent field `E` and fraction `fr`; `m = M·2^-52 ∈ [1, 4)` for `M = (2^52 + fr)·2^odd`, and
`x = m·4^(1022 - Eb)` for `Eb = (3067 + adj + odd - E)/2`, so `1/√x = F·2^(Eb - 1076)` with
`F = 2^80/√M`. The approximation `r0` gives `R0` within `13·2^-54` of `F` (`Ker.r0_err`); the
Newton step and the exact side place `F` against the point `b` (`Word.sel_spec`), and the output
rounds `b + s/2` in place of `F` (`Mathri.F64.isRound_cellOut_pos`).
-/
module

public import Mathri.Rsqrt.F64.CR.Fn
public import Mathri.Rsqrt.F64.Spec
import Mathri.Rsqrt.F64.CR.Dec
import Mathri.Rsqrt.F64.CR.Ker
import Mathri.Rsqrt.F64.CR.Newton
import Mathri.Rsqrt.F64.CR.Word
import Mathri.F64.CellRound
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Special
import Mathri.F64.Interval

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-! ## The words -/

private theorem wE {ws : ℕ} (h : ws < 2 ^ 64) :
    BitVec.ofNat 64 ws >>> 52 = BitVec.ofNat 64 (ws / 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem wFr {ws : ℕ} (h : ws < 2 ^ 64) :
    BitVec.ofNat 64 ws &&& 0xfffffffffffff#64 = BitVec.ofNat 64 (ws % 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 4503599627370495 % 2 ^ 64 = 2 ^ 52 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem wOdd {E : ℕ} (h : E < 2 ^ 12) :
    (BitVec.ofNat 64 E + 1#64) &&& 1#64 = BitVec.ofNat 64 ((E + 1) % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (1 : ℕ) % 2 ^ 64 = 1 by norm_num, Nat.and_one_is_mod]
  omega

private theorem wM {fr odd : ℕ} (_hfr : fr < 2 ^ 52) (hodd : odd ≤ 1) :
    (BitVec.ofNat 64 fr + 0x10000000000000#64) <<< ((BitVec.ofNat 64 odd).toNat % 64) =
      BitVec.ofNat 64 ((2 ^ 52 + fr) * 2 ^ odd) := by
  have hs : (BitVec.ofNat 64 odd).toNat % 64 = odd := by
    rw [BitVec.toNat_ofNat]; omega
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  rcases (by omega : odd = 0 ∨ odd = 1) with rfl | rfl
  · rw [pow_zero, mul_one, mul_one]; omega
  · rw [pow_one, mul_comm _ 2, mul_comm _ 2]; omega

private theorem wMd {fr odd : ℕ} (hfr : fr < 2 ^ 52) (hodd : odd ≤ 1) :
    (BitVec.ofNat 64 fr + ((0x3ff#64 + BitVec.ofNat 64 odd) <<< 52)).toNat = fr + (1023 + odd) * 2 ^ 52 := by
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem wR0 {Wr : ℕ} (h : Wr < 2 ^ 63) (h1 : 1021 ≤ Wr / 2 ^ 52) (h2 : Wr / 2 ^ 52 ≤ 1023) :
    ((BitVec.ofNat 64 Wr &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<<
        (((BitVec.ofNat 64 Wr >>> 52) - 1021#64).toNat % 64) =
      BitVec.ofNat 64 ((Wr % 2 ^ 52 + 2 ^ 52) * 2 ^ (Wr / 2 ^ 52 - 1021)) := by
  rw [wFr (by omega), wE (by omega)]
  have hs : ((BitVec.ofNat 64 (Wr / 2 ^ 52)) - 1021#64).toNat % 64 = Wr / 2 ^ 52 - 1021 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  have hf : Wr % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have hk : Wr / 2 ^ 52 - 1021 ≤ 2 := by omega
  generalize Wr / 2 ^ 52 - 1021 = k at hk ⊢
  generalize Wr % 2 ^ 52 = f at hf ⊢
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [pow_zero, mul_one, mul_one]; omega
  · rw [pow_one, mul_comm _ 2, mul_comm _ 2]; omega
  · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm _ 4, mul_comm _ 4]; omega

private theorem wEb {E adj odd : ℕ} (hE : E ≤ 2046) (hadj : adj ≤ 54) (hodd : odd ≤ 1) :
    (3067#64 + BitVec.ofNat 64 adj + BitVec.ofNat 64 odd - BitVec.ofNat 64 E) >>> 1 =
      BitVec.ofNat 64 ((3067 + adj + odd - E) / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-! ## The kernel -/

/-- `F = 2^54/√m` for `m = M·2^-52`. -/
private theorem bigF_eq {M : ℕ} (hM : 0 < M) :
    bigF M = 2 ^ 54 * (Real.sqrt ((M : ℝ) / 2 ^ 52))⁻¹ := by
  unfold bigF
  rw [Real.sqrt_div' _ (by positivity), show Real.sqrt ((2 : ℝ) ^ 52) = 2 ^ 26 by
    rw [show (2 : ℝ) ^ 52 = (2 ^ 26) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  have : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
  field_simp

/-- `1/√x = F·2^(Eb - 1076)` from the reduction `x·2^adj = (2^52 + fr)·2^(E - 1075)`. -/
private theorem rsqrt_val {v : ℝ} {fr E adj odd Eb : ℕ} (_hfr : fr < 2 ^ 52)
    (hv : v * 2 ^ adj = ((2 ^ 52 + fr : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075))
    (hEb : 2 * Eb = 3067 + adj + odd - E) (hE : E ≤ 2046) :
    rsqrtR v = bigF ((2 ^ 52 + fr) * 2 ^ odd) * 2 ^ ((Eb : ℤ) - 1076) := by
  set Mn := (2 ^ 52 + fr) * 2 ^ odd
  have hM0 : 0 < Mn := by positivity
  have hm : 0 < (Mn : ℝ) / 2 ^ 52 := by positivity
  set j : ℤ := 1022 - Eb
  -- `v = m·(2^j)²`
  have hv' : v = (Mn : ℝ) / 2 ^ 52 * ((2 : ℝ) ^ j) ^ 2 := by
    have ha : (0 : ℝ) < 2 ^ adj := by positivity
    have e : v = ((2 ^ 52 + fr : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) / 2 ^ adj := by
      rw [← hv]; field_simp
    have hEb' : ((E : ℤ) - 1075) - adj = (odd : ℤ) - 52 + 2 * j := by
      simp only [j]; omega
    have t1 : (2 : ℝ) ^ ((E : ℤ) - 1075) / 2 ^ adj = 2 ^ (((E : ℤ) - 1075) - adj) := by
      rw [← zpow_natCast (2 : ℝ) adj, ← zpow_sub₀ two_ne_zero]
    have t2 : (2 : ℝ) ^ odd / 2 ^ 52 * ((2 : ℝ) ^ j) ^ 2 = 2 ^ ((odd : ℤ) - 52 + 2 * j) := by
      rw [← zpow_natCast (2 : ℝ) odd, show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_sub₀ two_ne_zero,
        sq, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      congr 1; ring
    calc v = ((2 ^ 52 + fr : ℕ) : ℝ) * (2 ^ ((E : ℤ) - 1075) / 2 ^ adj) := by rw [e]; ring
      _ = ((2 ^ 52 + fr : ℕ) : ℝ) * 2 ^ ((odd : ℤ) - 52 + 2 * j) := by rw [t1, hEb']
      _ = ((2 ^ 52 + fr : ℕ) : ℝ) * (2 ^ odd / 2 ^ 52 * ((2 : ℝ) ^ j) ^ 2) := by rw [t2]
      _ = (Mn : ℝ) / 2 ^ 52 * ((2 : ℝ) ^ j) ^ 2 := by simp only [Mn]; push_cast; ring
  unfold rsqrtR
  rw [hv', Real.sqrt_mul hm.le, Real.sqrt_sq (by positivity), bigF_eq hM0, mul_inv, ← zpow_neg]
  have t3 : (2 : ℝ) ^ (-j) = 2 ^ 54 * 2 ^ ((Eb : ℤ) - 1076) := by
    rw [show (2 : ℝ) ^ 54 = 2 ^ (54 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
    congr 1; simp only [j]; ring
  rw [t3]; ring

/-- A side word and its signed value. -/
private theorem sel_int {s : BitVec 64}
    (h : s = 0#64 ∨ s = 1#64 ∨ s = 0xffffffffffffffff#64) :
    -1 ≤ s.toInt ∧ s.toInt ≤ 1 ∧ (s = 0#64 → s.toInt = 0) ∧ (s = 1#64 → s.toInt = 1) ∧
      (s = 0xffffffffffffffff#64 → s.toInt = -1) := by
  rcases h with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `b = 2^80/√M` is even. -/
private theorem even_of_bigF {b M : ℕ} (hb : 2 ^ 53 ≤ b) (hM : 0 < M) (h : (b : ℝ) = bigF M) :
    b % 2 = 0 := by
  have hs : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
  have h1 : (b : ℝ) * Real.sqrt M = 2 ^ 80 := by rw [h]; unfold bigF; field_simp
  have h2 : (b : ℝ) ^ 2 * M = 2 ^ 160 := by
    have this : ((b : ℝ) * Real.sqrt M) ^ 2 = (2 ^ 80) ^ 2 := by rw [h1]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
    rw [this]; norm_num
  have h3 : b ^ 2 * M = 2 ^ 160 := by exact_mod_cast h2
  have h4 : b ∣ 2 ^ 160 := ⟨b * M, by rw [← h3]; ring⟩
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h4
  rcases i with _ | i
  · exact absurd hb (by norm_num)
  · rw [pow_succ]; exact Nat.mul_mod_left _ _

/-- **The grid point of the kernel**: on every finite `x > 0`, in every mode, `rsPt` hands `k` the
point `b ∈ [2^53, 2^54]` (`b·2^(Eb - 1076)` near `1/√x = F·2^(Eb - 1076)`), the side `s` of `F`
against it, and `Eb`. -/
theorem pt_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {α : Type}
    (k : BitVec 64 → BitVec 64 → BitVec 64 → α) :
    ∃ (b Eb : ℕ) (s : BitVec 64) (F : ℝ),
      rsPt m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) x k =
        k (BitVec.ofNat 64 b) s (BitVec.ofNat 64 Eb) ∧
      2 ^ 53 ≤ b ∧ b ≤ 2 ^ 54 ∧ 511 ≤ Eb ∧ Eb ≤ 1560 ∧ -1 ≤ s.toInt ∧ s.toInt ≤ 1 ∧
      rsqrtR (val x) = F * 2 ^ ((Eb : ℤ) - 1076) ∧ 2 ^ 53 < F ∧ F ≤ 2 ^ 54 ∧
      ((s = 0#64 ∧ (b : ℝ) = F) ∨ (s = 1#64 ∧ (b : ℝ) < F ∧ F < b + 1) ∨
        (s = 0xffffffffffffffff#64 ∧ (b : ℝ) - 1 < F ∧ F < b)) ∧ (s = 0#64 → b % 2 = 0) := by
  have hW64 := toNatBits_lt64 x
  have hcond : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x10000000000000#64).toNat ↔
      ExecFloat.Binary.toNatBits x < 2 ^ 52 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW64]; rfl
  obtain ⟨fxs, vxs, ws1, ws2⟩ := xs54_spec m hx hpos
  have hxs : (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x10000000000000#64).toNat
      then mul64M m x (ExecFloat.Binary.ofNatBits 0x4350000000000000) else x) = xs54 m x := by
    unfold xs54; by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 52
    · rw [ite_eq_left (hcond.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hcond.1 h')), ite_eq_right h]
  set adj : ℕ := if ExecFloat.Binary.toNatBits x < 2 ^ 52 then 54 else 0 with hadj_def
  have hadj : (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x10000000000000#64).toNat
      then 54#64 else 0#64) = BitVec.ofNat 64 adj := by
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 52
    · rw [ite_eq_left (hcond.2 h), hadj_def, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hcond.1 h')), hadj_def, ite_eq_right h]
  have hadj54 : adj ≤ 54 := by rw [hadj_def]; split_ifs <;> norm_num
  unfold rsPt
  simp only
  rw [hxs, hadj]
  set ws := ExecFloat.Binary.toNatBits (xs54 m x) with hws
  set E := ws / 2 ^ 52 with hE
  set fr := ws % 2 ^ 52 with hfr
  have hfr52 : fr < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have hE1 : 1 ≤ E := by omega
  have hE2 : E ≤ 2046 := by omega
  set odd := (E + 1) % 2 with hodd
  have hodd1 : odd ≤ 1 := by omega
  rw [wE (ws := ws) (by omega), wFr (ws := ws) (by omega), wOdd (E := E) (by omega), wM hfr52 hodd1,
    wMd hfr52 hodd1, wEb hE2 hadj54 hodd1]
  set Mn := (2 ^ 52 + fr) * 2 ^ odd with hMn
  have hM1 : 2 ^ 52 ≤ Mn := by
    rw [hMn]; rcases (by omega : odd = 0 ∨ odd = 1) with h | h <;> rw [h] <;> omega
  have hM2 : Mn < 2 ^ 54 := by
    rw [hMn]; rcases (by omega : odd = 0 ∨ odd = 1) with h | h <;> rw [h] <;> omega
  -- `m`
  obtain ⟨fmd, vmd⟩ := md_spec hfr52 hodd1
  rw [← hMn] at vmd
  set md : Binary64 := ExecFloat.Binary.ofNatBits (fr + (1023 + odd) * 2 ^ 52)
  have hm1 : 1 ≤ val md := by
    rw [vmd, le_div_iff₀ (by positivity)]; have : (2 : ℝ) ^ 52 ≤ Mn := by exact_mod_cast hM1
    linarith only [this]
  have hm2 : val md < 4 := by
    rw [vmd, div_lt_iff₀ (by positivity)]; have : (Mn : ℝ) < 2 ^ 54 := by exact_mod_cast hM2
    linarith only [this]
  -- `r0`
  obtain ⟨fr0, er0⟩ := r0_err m fmd hm1 hm2
  have hF := bigF_eq (M := Mn) (by omega)
  rw [← vmd] at hF
  set f := (Real.sqrt (val md))⁻¹
  have hf1 : 1 / 2 < f := by
    have : Real.sqrt (val md) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith only [hm2]
    have h0 : 0 < Real.sqrt (val md) := Real.sqrt_pos.2 (by linarith only [hm1])
    rw [lt_inv_comm₀ (by norm_num) h0]; linarith only [this]
  have hf2 : f ≤ 1 := by
    have : 1 ≤ Real.sqrt (val md) := by rw [Real.le_sqrt (by norm_num) (by linarith only [hm1])]; linarith only [hm1]
    exact inv_le_one_of_one_le₀ this
  have hr1 : 1 / 4 ≤ val (rsR0 m md) := by
    have := (abs_le.1 er0).1; nlinarith only [this, hf1, hf2]
  have hr2 : val (rsR0 m md) < 2 := by
    have := (abs_le.1 er0).2; nlinarith only [this, hf1, hf2]
  obtain ⟨hEr1, hEr2, hR0v⟩ := r0_word fr0 hr1 hr2
  have hWr := toNatBits_lt64 (rsR0 m md)
  rw [wR0 (Wr := ExecFloat.Binary.toNatBits (rsR0 m md)) (by omega) hEr1 hEr2]
  set R0n := (ExecFloat.Binary.toNatBits (rsR0 m md) % 2 ^ 52 + 2 ^ 52) *
    2 ^ (ExecFloat.Binary.toNatBits (rsR0 m md) / 2 ^ 52 - 1021) with hR0n
  have hR : |(R0n : ℝ) - bigF Mn| ≤ 13 / 2 ^ 54 * bigF Mn := by
    rw [hR0v, hF]
    have : |val (rsR0 m md) * 2 ^ 54 - 2 ^ 54 * f| = 2 ^ 54 * |val (rsR0 m md) - f| := by
      rw [show val (rsR0 m md) * 2 ^ 54 - 2 ^ 54 * f = 2 ^ 54 * (val (rsR0 m md) - f) by ring, abs_mul,
        abs_of_pos (show (0 : ℝ) < 2 ^ 54 by positivity)]
    rw [this]
    have := mul_le_mul_of_nonneg_left er0 (show (0 : ℝ) ≤ 2 ^ 54 by positivity)
    linarith only [this]
  -- the point and the side
  obtain ⟨b, hbw, hbF, hcases⟩ := sel_spec hM1 hM2 hR
  have hbv : BitVec.ofNat 64 R0n + rsN (rsWk (BitVec.ofNat 64 Mn) (BitVec.ofNat 64 R0n)) = BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq; rw [hbw, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt]; rw [← hbw]; exact BitVec.isLt _
  rw [hbv]
  obtain ⟨hF1, hF2⟩ := bigF_bounds hM1 hM2
  have hb1 : 2 ^ 53 ≤ b := by
    have := (abs_lt.1 hbF).1
    have h' : ((2 ^ 53 - 1 : ℕ) : ℝ) < b := by
      rw [Nat.cast_sub (by norm_num)]; push_cast; linarith only [this, hF1]
    have := Nat.cast_lt.1 h'; omega
  have hb2 : b ≤ 2 ^ 54 := by
    have := (abs_lt.1 hbF).2
    have h' : (b : ℝ) < ((2 ^ 54 + 1 : ℕ) : ℝ) := by push_cast; linarith only [this, hF2]
    have := Nat.cast_lt.1 h'; omega
  set Eb := (3067 + adj + odd - E) / 2 with hEb
  have hEb2 : 2 * Eb = 3067 + adj + odd - E := by
    rw [hEb]; have : (E + 1) % 2 = odd := rfl
    have : (adj : ℕ) % 2 = 0 := by rw [hadj_def]; split_ifs <;> norm_num
    omega
  have hsel : rsSel (BitVec.ofNat 64 Mn) (BitVec.ofNat 64 R0n) = 0#64 ∨
      rsSel (BitVec.ofNat 64 Mn) (BitVec.ofNat 64 R0n) = 1#64 ∨
      rsSel (BitVec.ofNat 64 Mn) (BitVec.ofNat 64 R0n) = 0xffffffffffffffff#64 := by
    rcases hcases with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨hs1, hs2, hs0, hsp, hsn⟩ := sel_int hsel
  have hEb3 : 511 ≤ Eb ∧ Eb ≤ 1560 := by omega
  -- the value
  have hxv : val x * 2 ^ adj = ((2 ^ 52 + fr : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
    rw [← vxs, val_ws fxs ws1 ws2]
  have hval := rsqrt_val hfr52 hxv hEb2 hE2
  refine ⟨b, Eb, rsSel (BitVec.ofNat 64 Mn) (BitVec.ofNat 64 R0n), bigF Mn, rfl, hb1, hb2,
    hEb3.1, hEb3.2, hs1, hs2, hval, hF1, hF2, ?_, ?_⟩
  · rcases hcases with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨h, h'⟩
    · refine Or.inr (Or.inl ⟨h, h', ?_⟩)
      have := (abs_lt.1 hbF).1; linarith only [this]
    · refine Or.inr (Or.inr ⟨h, ?_, h'⟩)
      have := (abs_lt.1 hbF).2; linarith only [this]
  · intro h0
    rcases hcases with ⟨-, h'⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact even_of_bigF hb1 (by omega) h'
    · rw [h] at h0; exact absurd h0 (by decide)
    · rw [h] at h0; exact absurd h0 (by decide)

/-- **The kernel rounds `1/√x`** on every finite `x > 0`, in every mode, to a finite result. -/
theorem ker_isRound (m : Mode) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (rsKer m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) x) ∧
      IsRound m (rsqrtR (val x)) (rsKer m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) x) := by
  obtain ⟨b, Eb, s, F, hk, hb1, hb2, hE1, hE2, hs1, hs2, hval, hF1, hF2, hc, -⟩ :=
    pt_spec m hx hpos (rsOut m)
  unfold rsKer
  rw [hk]
  obtain ⟨fy, vy⟩ := cellOut_spec_pos m (Eb := Eb) (s := s) hb1 hb2 hE1 hE2 ⟨hs1, hs2⟩
  refine ⟨fy, ?_⟩
  rw [hval]
  refine isRound_cellOut_pos m fy hE1 hF1 hF2 vy ?_
  rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · subst h; exact Or.inl ⟨rfl, h'⟩
  · subst h; exact Or.inr (Or.inl ⟨rfl, h'⟩)
  · subst h; exact Or.inr (Or.inr ⟨rfl, h'⟩)

/-! ## The program -/

/-- The first test of the program holds exactly on the positive finite words. -/
theorem test_pos (w : ℕ) (hw : w < 2 ^ 64) :
    (BitVec.ofNat 64 w - 1#64).toNat < (0x7fefffffffffffff#64).toNat ↔ 1 ≤ w ∧ w < 0x7ff0000000000000 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  omega

/-- **`rsqrt` on finite positive inputs**, finite. -/
theorem rsF_isRound (m : Mode) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (rsF m x) ∧ IsRound m (rsqrtR (val x)) (rsF m x) := by
  have hw := toNatBits_lt64 x
  obtain ⟨-, h2, -, h4⟩ := val_word_sign x hx
  have hfw := sp64_fin_lt hx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h; linarith only [h2 (not_lt.1 h), hpos]
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := by
    intro h; linarith only [h4 h, hpos]
  have hc := (test_pos _ hw).2 ⟨by omega, by omega⟩
  unfold rsF
  simp only
  rw [ite_eq_left hc]
  exact ker_isRound m hx hpos

/-- The word of `x`, as a natural number. -/
theorem word_toNat (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

/-- The ends. -/
theorem rsF_ends (m : Mode) : RsqrtEnds64 (rsF m) := by
  have hmain : ∀ x : Binary64,
      ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000) →
      ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat < (0x7fefffffffffffff#64).toNat :=
    fun x h h' => h ((test_pos _ (toNatBits_lt64 x)).1 h')
  have hz : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) <<< 1 = 0#64) ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    intro x
    rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, word_toNat, Nat.shiftLeft_eq,
      show (0#64).toNat = 0 from rfl]
    have := toNatBits_lt64 x
    omega
  have hi : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x7ff0000000000000#64) ↔
      ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 := by
    intro x
    rw [← BitVec.toNat_inj, word_toNat]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rsF zero64; simp +decide only [ite_true, ite_false]
  · unfold rsF Mathri.Rsqrt.nzero64; simp +decide only [ite_true, ite_false]
  · unfold rsF inf64; simp +decide only [ite_true, ite_false]
  · intro x hx hneg
    obtain ⟨h1, -, -, h4⟩ := val_word_sign x hx
    have hw := toNatBits_lt64 x
    have hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; linarith only [h1 (not_le.1 h), hneg]
    have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := by
      intro h; linarith only [h4 h, hneg]
    have ht := hmain x (by omega)
    have ha : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) <<< 1 = 0#64 := fun h => hnz ((hz x).1 h)
    have hb : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x7ff0000000000000#64 :=
      fun h => by have := (hi x).1 h; omega
    unfold rsF; simp only [ht, ha, hb, ite_false]; decide
  · unfold rsF ninf64; simp +decide only [ite_false]
  · intro x hx
    have hn := sp64_nan_word hx
    have hw := toNatBits_lt64 x
    have ht := hmain x (by omega)
    have ha : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) <<< 1 = 0#64 := fun h => by
      have := (hz x).1 h; omega
    have hb : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x7ff0000000000000#64 :=
      fun h => by have := (hi x).1 h; omega
    unfold rsF; simp only [ht, ha, hb, ite_false]; decide

/-- **`mathri_rsqrt_cr` in every mode.** -/
theorem fn_spec (m : Mode) : RsqrtSpec64RM m (fn.runM m) := by
  rw [show fn.runM m = rsF m from funext (fn_runM m)]
  exact ⟨fun x hx hpos => (rsF_isRound m hx hpos).2, rsF_ends m⟩

/-- A finite `IsRound .nearest` is the rounding to nearest. -/
theorem rn_of_isRound {v : ℝ} {y : Binary64} (hf : Fin64 y) (hr : IsRound .nearest v y) :
    val y = Model.roundAt fmt v .nearest := by
  unfold IsRound at hr
  by_cases h1 : |Model.roundAt fmt v .nearest| ≤ maxR
  · rw [ite_eq_left h1] at hr; exact hr.2.1
  · rw [ite_eq_right h1] at hr
    by_cases h2 : 0 < Model.roundAt fmt v .nearest
    · rw [ite_eq_left h2, ite_eq_right (by decide)] at hr
      exact absurd (hr ▸ hf) pinf_not_fin
    · rw [ite_eq_right h2, ite_eq_right (by decide)] at hr
      exact absurd (hr ▸ hf) ninf_not_fin

/-- **`mathri_rsqrt_cr` in round-to-nearest**, as the family promises. -/
theorem fn_cr : RsqrtSpec64CR fn.run := by
  have e : fn.run = fn.runM .nearest := funext fun x => (Mathri.IR.Fn1D.runM_nearest _ x).symm
  rw [e, show fn.runM .nearest = rsF .nearest from funext (fn_runM .nearest)]
  refine ⟨fun x hx hpos => ?_, rsF_ends .nearest⟩
  obtain ⟨hf, hr⟩ := rsF_isRound .nearest hx hpos
  exact ⟨hf, rn_of_isRound hf hr⟩

end Mathri.Rsqrt.F64
