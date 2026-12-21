/-
**`mathri_cbrt_cr` is correctly rounded in every rounding mode**, with no axiom (`fn_spec`).

For a finite nonzero `x` (`ker_isRound` on `|x|`, with the sign put back in the output words):
the scaled input (`Mathri.F64.xs54_spec`) has the exponent field `E` and fraction `fr`;
`N = E + 2277 - adj = 3q + i` and `M = (2^52 + fr)·2^i`, so `∛|x| = B·2^(Eb - 1076)` for
`B = ∛(M·2^107)` and `Eb = q - 77` (`Dec.cbrt_val`, `Dec.bigB_eq`). The approximation `r0` gives
`R0` within `32` of `B` (`Ker.r0_err`); `qd` gives `Qs` and `sh` (`Ker.qd_err`, `Dec.qs_bounds`);
the Newton step and the exact side place `B` against the point `b` (`Newton.wk_near`,
`Word.sel_spec`), and the output rounds `±(b + s/2)` in place of `±B` (`Mathri.F64.isRound_cellOut`). `±0`, `±∞` and
NaN go through `x + x`.
-/
module

public import Mathri.Cbrt.F64.CR.Fn
public import Mathri.Cbrt.F64.Spec
public import Mathri.F64.CellRound
import Mathri.Cbrt.F64.CR.Dec
import Mathri.Cbrt.F64.CR.Ker
import Mathri.Cbrt.F64.CR.Newton
import Mathri.Cbrt.F64.CR.Word
import Mathri.F64.Normal
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Special
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (cbrt)

set_option exponentiation.threshold 2000

/-- A side word and its signed value. -/
private theorem sel_int {s : BitVec 64}
    (h : s = 0#64 ∨ s = 1#64 ∨ s = 0xffffffffffffffff#64) :
    -1 ≤ s.toInt ∧ s.toInt ≤ 1 ∧ (s = 0#64 → s.toInt = 0) ∧ (s = 1#64 → s.toInt = 1) ∧
      (s = 0xffffffffffffffff#64 → s.toInt = -1) := by
  rcases h with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `c = ∛(2^i·s) ∈ [1, 2)` for `i < 3` and `s ∈ [1, 2)`. -/
private theorem c_range {fr i : ℕ} (hfr : fr < 2 ^ 52) (hi : i < 3) :
    1 ≤ cbrt (2 ^ i * (((2 ^ 52 + fr : ℕ) : ℝ) / 2 ^ 52)) ∧
      cbrt (2 ^ i * (((2 ^ 52 + fr : ℕ) : ℝ) / 2 ^ 52)) < 2 := by
  have hs1 : (1 : ℝ) ≤ ((2 ^ 52 + fr : ℕ) : ℝ) / 2 ^ 52 := by
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith only [show (0 : ℝ) ≤ fr from Nat.cast_nonneg _]
  have hs2 : ((2 ^ 52 + fr : ℕ) : ℝ) / 2 ^ 52 < 2 := by
    rw [div_lt_iff₀ (by positivity)]; push_cast
    have : (fr : ℝ) < 2 ^ 52 := by exact_mod_cast hfr
    linarith only [this]
  have hp1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hp2 : (2 : ℝ) ^ i ≤ 4 := by
    calc (2 : ℝ) ^ i ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 4 := by norm_num
  constructor
  · rw [show (1 : ℝ) = cbrt 1 from (Mathri.Real.cbrt_eq_of_pow3 (by norm_num)).symm]
    exact Mathri.Real.cbrt_le_cbrt (by nlinarith only [hs1, hp1])
  · rw [Mathri.Real.cbrt_lt_iff]; nlinarith only [hs2, hp2, hs1]

/-- `b = ∛(M·2^107)` is even. -/
private theorem even_of_bigB {b M : ℕ} (h : (b : ℝ) = bigB M) : b % 2 = 0 := by
  have h3 : (b : ℝ) ^ 3 = (M : ℝ) * 2 ^ 107 := by rw [h]; exact bigB_cube M
  have h4 : b ^ 3 = M * 2 ^ 107 := by exact_mod_cast h3
  have h5 : 2 ∣ b ^ 3 := ⟨M * 2 ^ 106, by rw [h4]; ring⟩
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h5
  omega

/-- **The grid point of the kernel**: on every finite `ax > 0`, in every mode, `cbPt` hands
`k` the point `b ∈ [2^53, 2^54]` (`b·2^(Eb - 1076)` near `∛ax = F·2^(Eb - 1076)`), the side `s` of
`F` against it, and `Eb`. -/
theorem pt_spec (m : Mode) {ax : Binary64} (hx : Fin64 ax) (hpos : 0 < val ax) {α : Type}
    (k : BitVec 64 → BitVec 64 → BitVec 64 → α) :
    ∃ (b Eb : ℕ) (s : BitVec 64) (F : ℝ),
      cbPt m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ax)) ax k =
        k (BitVec.ofNat 64 b) s (BitVec.ofNat 64 Eb) ∧
      2 ^ 53 ≤ b ∧ b ≤ 2 ^ 54 ∧ 511 ≤ Eb ∧ Eb ≤ 1560 ∧ -1 ≤ s.toInt ∧ s.toInt ≤ 1 ∧
      cbrt (val ax) = F * 2 ^ ((Eb : ℤ) - 1076) ∧ 2 ^ 53 ≤ F ∧ F ≤ 2 ^ 54 ∧
      ((s = 0#64 ∧ (b : ℝ) = F) ∨ (s = 1#64 ∧ (b : ℝ) < F ∧ F < b + 1) ∨
        (s = 0xffffffffffffffff#64 ∧ (b : ℝ) - 1 < F ∧ F < b)) ∧ (s = 0#64 → b % 2 = 0) := by
  have hW64 := toNatBits_lt64 ax
  have hcond : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ax)).toNat < (0x10000000000000#64).toNat ↔
      ExecFloat.Binary.toNatBits ax < 2 ^ 52 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW64]; rfl
  obtain ⟨fxs, vxs, ws1, ws2⟩ := xs54_spec m hx hpos
  have hxs : (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ax)).toNat < (0x10000000000000#64).toNat
      then mul64M m ax (ExecFloat.Binary.ofNatBits 0x4350000000000000) else ax) =
        xs54 m ax := by
    unfold xs54; by_cases h : ExecFloat.Binary.toNatBits ax < 2 ^ 52
    · rw [ite_eq_left (hcond.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hcond.1 h')), ite_eq_right h]
  set adj : ℕ := if ExecFloat.Binary.toNatBits ax < 2 ^ 52 then 54 else 0 with hadj_def
  have hadj : (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ax)).toNat < (0x10000000000000#64).toNat
      then 54#64 else 0#64) = BitVec.ofNat 64 adj := by
    by_cases h : ExecFloat.Binary.toNatBits ax < 2 ^ 52
    · rw [ite_eq_left (hcond.2 h), hadj_def, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hcond.1 h')), hadj_def, ite_eq_right h]
  have hadj54 : adj ≤ 54 := by rw [hadj_def]; split_ifs <;> norm_num
  unfold cbPt
  simp only
  rw [hxs, hadj]
  set ws := ExecFloat.Binary.toNatBits (xs54 m ax) with hws
  set E := ws / 2 ^ 52 with hE
  set fr := ws % 2 ^ 52 with hfr
  have hfr52 : fr < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have hE1 : 1 ≤ E := by omega
  have hE2 : E ≤ 2046 := by omega
  rw [wN (ws := ws) ws2 hadj54]
  set Nn := ws / 2 ^ 52 + 2277 - adj with hNn
  have hN : Nn < 4400 := by omega
  rw [wQ hN, wI Nn]
  set i := Nn % 3 with hi_def
  have hi3 : i < 3 := Nat.mod_lt _ (by norm_num)
  rw [wM (ws := ws) (by omega) hi3]
  set Mn := (2 ^ 52 + fr) * 2 ^ i with hMn
  have hM1 : 2 ^ 52 ≤ Mn := by
    rw [hMn]; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with h | h | h <;> rw [h] <;> omega
  have hM2 : Mn < 2 ^ 55 := by
    rw [hMn]; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with h | h | h <;> rw [h] <;> omega
  -- `r0` and `R0`
  obtain ⟨fr0, er0⟩ := r0_err m (w := ws) (by omega) hi3
  rw [← hfr] at er0
  set r0 := cbR0 m (BitVec.ofNat 64 ws) (BitVec.ofNat 64 i)
  set c := cbrt (2 ^ i * (((2 ^ 52 + fr : ℕ) : ℝ) / 2 ^ 52)) with hc
  obtain ⟨hc1, hc2⟩ := c_range hfr52 hi3
  rw [← hc] at hc1 hc2
  have er := abs_le.1 er0
  have hr1 : 1 / 2 ≤ val r0 := by nlinarith only [er.1, hc1, hc2]
  have hr2 : val r0 < 4 := by nlinarith only [er.2, hc1, hc2]
  have hr9 : 9 / 10 ≤ val r0 := by nlinarith only [er.1, hc1, hc2]
  have hr21 : val r0 ≤ 21 / 10 := by nlinarith only [er.2, hc1, hc2]
  obtain ⟨hEr1, hEr2, hR0v⟩ := r0_word fr0 hr1 hr2
  have hWr := toNatBits_lt64 r0
  rw [wR0 (Wr := ExecFloat.Binary.toNatBits r0) hWr hEr1 hEr2]
  set R0n := (ExecFloat.Binary.toNatBits r0 % 2 ^ 52 + 2 ^ 52) *
    2 ^ (ExecFloat.Binary.toNatBits r0 / 2 ^ 52 - 1022) with hR0n
  have hB := bigB_eq fr i
  rw [← hc, ← hMn] at hB
  have hR : |(R0n : ℝ) - bigB Mn| ≤ 32 := by
    rw [hR0v, hB]
    have : |val r0 * 2 ^ 53 - c * 2 ^ 53| = 2 ^ 53 * |val r0 - c| := by
      rw [show val r0 * 2 ^ 53 - c * 2 ^ 53 = 2 ^ 53 * (val r0 - c) by ring, abs_mul,
        abs_of_pos (show (0 : ℝ) < 2 ^ 53 by positivity)]
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left er0 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    have h2 : (2 : ℝ) ^ 53 * (4 / 2 ^ 51 * c) ≤ 32 := by nlinarith only [hc2]
    linarith only [h1, h2]
  -- `qd`, `Qs`, `sh`
  obtain ⟨fq, eq, hq1, hq2⟩ := qd_err m fr0 hr9 hr21
  set qd := cbQd m r0
  obtain ⟨hEq1, hEq2, hqv⟩ := qd_word fq hq1 hq2
  set Wq := ExecFloat.Binary.toNatBits qd
  have hWq := toNatBits_lt64 qd
  obtain ⟨hQ1, hQ2, hκ⟩ := qs_bounds (X := Wq % 2 ^ 52 + 2 ^ 52) hEq1 hEq2 (by omega)
  rw [← hqv] at hQ1 hQ2 hκ
  have hq : |val qd * (3 * (R0n : ℝ) ^ 2) - 2 ^ 106| ≤ 2 ^ 106 / 2 ^ 50 := by
    rw [hR0v]
    have : val qd * (3 * (val r0 * 2 ^ 53) ^ 2) - 2 ^ 106 = 2 ^ 106 * (val qd * (3 * val r0 ^ 2) - 1) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left eq (show (0 : ℝ) ≤ 2 ^ 106 by positivity)
    linarith only [this]
  have hnear := wk_near hM1 hM2 hR hq hQ1 hQ2 hκ
  have hwk := wk_toInt hM1 hM2 hR hWq hEq1 hEq2
  -- the point and the side
  obtain ⟨b, hbw, hbF, hcases⟩ := sel_spec hM1 hM2 hR hwk hnear
  set Wk := cbWk (BitVec.ofNat 64 Mn) (BitVec.ofNat 64 R0n) (BitVec.ofNat 64 Wq)
  have hbv : BitVec.ofNat 64 R0n + cbN Wk = BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq; rw [hbw, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt]; rw [← hbw]; exact BitVec.isLt _
  rw [hbv]
  obtain ⟨hF1, hF2⟩ := bigB_bounds hM1 hM2
  have hb1 : 2 ^ 53 ≤ b := by
    have := (abs_lt.1 hbF).1
    have h' : ((2 ^ 53 - 1 : ℕ) : ℝ) < b := by
      rw [Nat.cast_sub (by norm_num)]; push_cast; linarith only [this, hF1]
    have := Nat.cast_lt.1 h'; omega
  have hb2 : b ≤ 2 ^ 54 := by
    have := (abs_lt.1 hbF).2
    have h' : (b : ℝ) < ((2 ^ 54 + 1 : ℕ) : ℝ) := by push_cast; linarith only [this, hF2]
    have := Nat.cast_lt.1 h'; omega
  have hq77 : 77 ≤ Nn / 3 := by omega
  rw [wEb hq77 (by omega)]
  set Eb := Nn / 3 - 77 with hEb
  have hEb3 : 511 ≤ Eb ∧ Eb ≤ 1560 := by omega
  have hsel : cbSel (BitVec.ofNat 64 Mn) (BitVec.ofNat 64 R0n) Wk = 0#64 ∨
      cbSel (BitVec.ofNat 64 Mn) (BitVec.ofNat 64 R0n) Wk = 1#64 ∨
      cbSel (BitVec.ofNat 64 Mn) (BitVec.ofNat 64 R0n) Wk = 0xffffffffffffffff#64 := by
    rcases hcases with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨hs1, hs2, hs0, hsp, hsn⟩ := sel_int hsel
  -- the value
  have hxv : val ax * 2 ^ adj = ((2 ^ 52 + fr : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
    rw [← vxs, val_ws fxs ws1 ws2]
  have hcv := cbrt_val hxv (show E + 2277 - adj = 3 * (Nn / 3) + i by omega) hadj54 hE1
  rw [← hc] at hcv
  have hval : cbrt (val ax) = bigB Mn * 2 ^ ((Eb : ℤ) - 1076) := by
    have hz : (2 : ℝ) ^ (((Nn / 3 : ℕ) : ℤ) - 1100) = 2 ^ (53 : ℤ) * 2 ^ ((Eb : ℤ) - 1076) := by
      rw [← zpow_add₀ two_ne_zero, show (53 : ℤ) + ((Eb : ℤ) - 1076) = ((Nn / 3 : ℕ) : ℤ) - 1100 by omega]
    rw [hcv, hB, hz, zpow_ofNat]; ring
  refine ⟨b, Eb, cbSel (BitVec.ofNat 64 Mn) (BitVec.ofNat 64 R0n) Wk, bigB Mn, rfl, hb1, hb2,
    hEb3.1, hEb3.2, hs1, hs2, hval, hF1, hF2.le, ?_, ?_⟩
  · rcases hcases with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨h, h'⟩
    · refine Or.inr (Or.inl ⟨h, h', ?_⟩)
      have := (abs_lt.1 hbF).1; linarith only [this]
    · refine Or.inr (Or.inr ⟨h, ?_, h'⟩)
      have := (abs_lt.1 hbF).2; linarith only [this]
  · intro h0
    rcases hcases with ⟨-, h'⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact even_of_bigB h'
    · rw [h] at h0; exact absurd h0 (by decide)
    · rw [h] at h0; exact absurd h0 (by decide)

/-- **The kernel rounds `±∛ax`** on every finite `ax > 0`, in every mode, to a finite result. -/
theorem ker_isRound (m : Mode) {ax : Binary64} (hx : Fin64 ax) (hpos : 0 < val ax) (sg : Bool) :
    Fin64 (cbKer m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ax)) ax (sgw sg)) ∧
      IsRound m (sgr sg * cbrt (val ax))
        (cbKer m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ax)) ax (sgw sg)) := by
  obtain ⟨b, Eb, s, F, hk, hb1, hb2, hE1, hE2, hs1, hs2, hval, hF1, hF2, hc, -⟩ :=
    pt_spec m hx hpos (cbOut m (sgw sg))
  unfold cbKer
  rw [hk]
  obtain ⟨fy, vy⟩ := cellOut_spec m sg (Eb := Eb) (s := s) hb1 hb2 hE1 hE2 ⟨hs1, hs2⟩
  refine ⟨fy, ?_⟩
  rw [hval]
  refine isRound_cellOut m sg fy hE1 hF1 hF2 vy ?_
  rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · subst h; exact Or.inl ⟨rfl, h'⟩
  · subst h; exact Or.inr (Or.inl ⟨rfl, h'⟩)
  · subst h; exact Or.inr (Or.inr ⟨rfl, h'⟩)

/-! ## The program -/

/-- The word of `|x|`. -/
theorem a_word (x : Binary64) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNatBits_abs64, BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x),
    Nat.and_two_pow_sub_one_eq_mod]
  have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num)
  omega

/-- The sign word of `x`. -/
theorem sg_word (x : Binary64) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 =
      sgw (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x)) := by
  rw [sp64_sign_mask _ (toNatBits_lt64 x)]
  unfold sgw
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · simp only [h, ↓reduceIte, show ¬ 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x by omega, decide_false,
      Bool.false_eq_true]
  · simp only [h, ↓reduceIte, show 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x by omega, decide_true]

/-- `x + x` is a NaN on a NaN. -/
theorem add_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) (m : Mode) :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.add x x m) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_add]
  exact Model.isNaN_add_of_isNaN (Or.inl hx) _

/-- The test of the program on the word of `|x|`. -/
theorem test_iff (a : ℕ) (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a - 1#64).toNat < (0x7fefffffffffffff#64).toNat ↔ 1 ≤ a ∧ a < 0x7ff0000000000000 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  omega

/-- `∛x = ±∛|x|`. -/
theorem cbrt_sign {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) :
    cbrt (val x) = sgr (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x)) * cbrt |val x| := by
  obtain ⟨h1, h2, -, -⟩ := val_word_sign x hx
  unfold sgr
  by_cases h : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
  · have hn : val x < 0 := lt_of_le_of_ne (h2 h) h0
    rw [decide_eq_true h, abs_of_neg hn, Mathri.Real.cbrt_neg]; simp
  · have hp : 0 < val x := lt_of_le_of_ne (h1 (by omega)) (Ne.symm h0)
    rw [decide_eq_false h, abs_of_pos hp]; simp

/-- **`cbrt` on finite nonzero inputs.** -/
theorem cbF_isRound (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) :
    Fin64 (cbF m x) ∧ IsRound m (cbrt (val x)) (cbF m x) := by
  have hw := toNatBits_lt64 x
  have hf := sp64_fin_lt hx
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun h => h0 ((val_word_sign x hx).2.2.2 h)
  have hab := toNatBits_abs64 x
  have hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) - 1#64).toNat <
      (0x7fefffffffffffff#64).toNat := by
    rw [hab]
    have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num)
    exact (test_iff _ this).2 ⟨by omega, by omega⟩
  have hax : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x))).toNat : Binary64) =
      ExecFloat.Binary.abs x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _), ExecFloat.Binary.ofNatBits_toNatBits]
  unfold cbF
  simp only
  rw [a_word x, sg_word x, ite_eq_left hc, hax, cbrt_sign hx h0, ← val_abs hx]
  have hpos : 0 < val (ExecFloat.Binary.abs x) := by rw [val_abs hx]; exact abs_pos.2 h0
  exact ker_isRound m (abs_fin hx) hpos _

/-- The ends: `±∞`. -/
theorem cbF_inf (m : Mode) : cbF m inf64 = inf64 ∧ cbF m ninf64 = ninf64 := by
  constructor <;>
  · unfold cbF
    simp +decide only [inf64, ninf64, ite_false]
    cases m <;> decide

/-- NaN. -/
theorem cbF_nan (m : Mode) {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (cbF m x) = true := by
  have hn := sp64_nan_word hx
  have hw := toNatBits_lt64 x
  unfold cbF
  simp only
  rw [a_word x, toNatBits_abs64]
  have h1 : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) - 1#64).toNat <
      (0x7fefffffffffffff#64).toNat := by
    have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num)
    rw [test_iff _ this]; omega
  rw [ite_eq_right h1]
  exact add_nan hx m

/-- `±0`. -/
theorem cbF_zero (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) : cbF m x = x := by
  have hw := toNatBits_lt64 x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    by_contra hc; exact (val_word_sign x hx).2.2.1 hc h0
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x8000000000000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  rcases hx' with rfl | rfl <;>
  · unfold cbF
    simp +decide only [ite_false]
    cases m <;> decide

/-- **`mathri_cbrt_cr` in every mode.** -/
theorem fn_spec (m : Mode) : CbrtSpec64RM m (fn.runM m) := by
  rw [show fn.runM m = cbF m from funext (fn_runM m)]
  obtain ⟨i1, i2⟩ := cbF_inf m
  exact ⟨fun x hx hx0 => (cbF_isRound m hx hx0).2, i1, i2,
    fun x hx => cbF_nan m hx, fun x hx h0 => cbF_zero m hx h0⟩

/-- **`mathri_cbrt_cr` in round-to-nearest**, as the family promises. -/
theorem fn_cr : CbrtSpec64CR fn.run := by
  have e : fn.run = fn.runM .nearest := funext fun x => (Mathri.IR.Fn1D.runM_nearest _ x).symm
  rw [e]
  have h := fn_spec .nearest
  refine ⟨fun x hx => ?_, h.2⟩
  by_cases h0 : val x = 0
  · rw [h.2.2.2.2 x hx h0, h0, Mathri.Real.cbrt_zero, Model.roundAt_zero fmt]
    exact ⟨hx, rfl⟩
  · rw [show fn.runM .nearest = cbF .nearest from funext (fn_runM .nearest)]
    obtain ⟨hf, hr⟩ := cbF_isRound .nearest hx h0
    unfold IsRound at hr
    by_cases h1 : |Model.roundAt fmt (cbrt (val x)) .nearest| ≤ maxR
    · rw [ite_eq_left h1] at hr; exact ⟨hr.1, hr.2.1⟩
    · rw [ite_eq_right h1] at hr
      by_cases h2 : 0 < Model.roundAt fmt (cbrt (val x)) .nearest
      · rw [ite_eq_left h2, ite_eq_right (by decide)] at hr
        exact absurd (hr ▸ hf) pinf_not_fin
      · rw [ite_eq_right h2, ite_eq_right (by decide)] at hr
        exact absurd (hr ▸ hf) ninf_not_fin

end Mathri.Cbrt.F64
