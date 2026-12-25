/-
The programs of `Mathri.Log1p.F64.DDFn` on their domain, against `log(1 + x)/L` for the base's `L`
(`LpInst`: the tables, the polynomial and the test's constant of an instance):

* `lpCr_spec`: the rounding test gives `RN`, if the slow path does;
* `lpP0_spec`: `h + l` is faithful;
* `lpIn_spec`: the neighbour test encloses strictly, if the slow path does.

`lpDom_spec` says what the test on the word of `x` means, and `lpDom_off` that it fails on the special
inputs: there the slow path's promise is the program's.
-/
module

public import Mathri.Log1p.F64.DDFn
import Mathri.Log1p.F64.CR.FastArg
import Mathri.Log1p.Real
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- An instance: base `L` (`e` for base `e`), the words `P`, a domain from the word `lo`, whose value is
at least `2^-26` in base `e` and `2^-23` in another. -/
structure LpInst (e : Bool) (P : LFWords) (L : ℝ) (lo : BitVec 64) : Prop where
  base : e = true → L = 1
  lo_le : (if e then 0x3e50000000000000 else 0x3e80000000000000) ≤ lo.toNat
  lo_lt : lo.toNat < 0x4340000000000000
  inst : ∃ Llo Lhi ch cl c0h c0l κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ,
    LFInst P L Llo Lhi ch cl c0h c0l ∧ LFPoly P (lfG L) κ B φ cE p0 p1 p2 p3 p4 p5 ∧
      κ ≤ 13 / 4 ∧ (101 / 100 : ℝ) ≤ κ * L ∧ (cE : ℝ) * L ≤ 52 / 10

private theorem wa_53 : wordAbs 0x4340000000000000 = 2 ^ 53 := by unfold wordAbs; norm_num
private theorem wa_26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
private theorem wa_23 : wordAbs 0x3e80000000000000 = 1 / 2 ^ 23 := by unfold wordAbs; norm_num
private theorem wa_1 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

/-- What the test on the word says. -/
theorem lpDom_spec {lo : BitVec 64} {x : Binary64} (hl0 : 0x3e50000000000000 ≤ lo.toNat)
    (hl1 : lo.toNat < 0x4340000000000000) (h : lpDom lo x) :
    Fin64 x ∧ 1 / 2 ^ 26 ≤ |val x| ∧ |val x| < 2 ^ 53 ∧ -1 < val x ∧
      (0x3e80000000000000 ≤ lo.toNat → 1 / 2 ^ 23 ≤ |val x|) := by
  obtain ⟨h1, h2⟩ := h
  have hw := toNatBits_lt64 x
  have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_sub, BitVec.toNat_sub, ha,
    show (0x4340000000000000#64).toNat = 0x4340000000000000 from rfl] at h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl] at h2
  have h3 : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000 := by omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have c53 := word_cmp hf (c := 0x4340000000000000) (by norm_num)
  rw [wa_53] at c53
  have low : ∀ {c : ℕ} {r : ℝ}, 2 ^ 52 ≤ c → c < 0x7ff0000000000000 → wordAbs c = r →
      c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → r ≤ |val x| := by
    intro c r c1 c2 hr hc
    have k := word_cmp hf (c := c) (by omega)
    rw [hr] at k
    rcases Nat.lt_or_eq_of_le hc with h | h
    · exact (k.2.2 h).le
    · exact (k.2.1 h.symm).ge
  refine ⟨hf, low (by norm_num) (by norm_num) wa_26 (by omega), c53.1 h3.2, ?_,
    fun hc => low (by norm_num) (by norm_num) wa_23 (by omega)⟩
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have := (sign_word hf (by omega)).1 hs; linarith only [this]
  · have c1 := (word_cmp hf (c := 0x3ff0000000000000) (by norm_num)).1 (by omega)
    rw [wa_1] at c1; exact (abs_lt.1 c1).1

/-- The test fails off `(-1, ∞)`, at `0` and on what is not finite. -/
theorem lpDom_off {lo : BitVec 64} (hl0 : 0x3e50000000000000 ≤ lo.toNat)
    (hl1 : lo.toNat < 0x4340000000000000) {x : Binary64}
    (h : ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0)) : ¬ lpDom lo x := by
  intro hd
  obtain ⟨hf, h26, -, h1, -⟩ := lpDom_spec hl0 hl1 hd
  exact h ⟨hf, h1, fun h0 => by rw [h0, abs_zero] at h26; norm_num at h26⟩

/-- The test fails at `-1`. -/
theorem lpDom_m1 (lo : BitVec 64) :
    ¬ lpDom lo (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) :=
  fun h => absurd h.2 (by decide +kernel)

theorem LpInst.lo_le' {e : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} (hI : LpInst e P L lo) :
    0x3e50000000000000 ≤ lo.toNat := by
  have hl := hI.lo_le
  split_ifs at hl <;> omega

/-- `X + T = 1 + x`, as the kernel asks for them. -/
theorem lpArg {lo : BitVec 64} {x : Binary64} (hl0 : 0x3e50000000000000 ≤ lo.toNat)
    (hl1 : lo.toNat < 0x4340000000000000) (hd : lpDom lo x) :
    Fin64 (lfOnePlus x).1 ∧ Fin64 (lfOnePlus x).2 ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ val (lfOnePlus x).1 ∧
      val (lfOnePlus x).1 ≤ 2 ^ (1020 : ℤ) ∧
      |val (lfOnePlus x).2| ≤ (101 / 100 : ℝ) / 2 ^ 53 * val (lfOnePlus x).1 ∧
      val (lfOnePlus x).1 + val (lfOnePlus x).2 = 1 + val x := by
  obtain ⟨hf, h26, h53, h1, -⟩ := lpDom_spec hl0 hl1 hd
  obtain ⟨fX, fT, vX, hXT⟩ := lfOnePlus_spec hf h53 (le_trans (by norm_num) h26)
  have hm1 := lp_ge_m1 hf h1
  have eX := rn_err (1 + val x)
  rw [← vX, abs_of_pos (by linarith only [h1] : 0 < 1 + val x)] at eX
  have hXlo : 1 / 2 ^ 54 ≤ val (lfOnePlus x).1 := by linarith only [(abs_le.1 eX).1, hm1]
  have k1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (lfOnePlus x).1 := by
    have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -54)
    rw [show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num] at h2
    exact h2.trans hXlo
  have k2 : val (lfOnePlus x).1 ≤ 2 ^ (1020 : ℤ) := by
    have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (60 : ℤ) ≤ 1020)
    rw [show (2 : ℝ) ^ (60 : ℤ) = 2 ^ 60 by norm_cast] at h2
    refine le_trans ?_ h2
    linarith only [(abs_le.1 eX).2, (abs_lt.1 h53).2]
  have k3 : |val (lfOnePlus x).2| ≤ (101 / 100 : ℝ) / 2 ^ 53 * val (lfOnePlus x).1 := by
    rw [show val (lfOnePlus x).2 = -(val (lfOnePlus x).1 - (1 + val x)) by linarith only [hXT], abs_neg]
    linarith only [eX, hXlo, (abs_le.1 eX).1]
  exact ⟨fX, fT, k1, k2, k3, hXT⟩

/-- **The kernel on `x`**: what the ends ask for. -/
theorem lpPre {e : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} (hI : LpInst e P L lo) {x : Binary64}
    (hd : lpDom lo x) : ∃ κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ,
      LFPoly P (lfG L) κ B φ cE p0 p1 p2 p3 p4 p5 ∧ L ≤ 24 / 10 ∧ (cE : ℝ) * L ≤ 52 / 10 ∧
      LFPre (lfG L) κ (lfV P (lfOnePlus x).1) (lfS P (lfOnePlus x).1) (lpT e P (lfOnePlus x).1)
        (lpA e P (lfOnePlus x).1 (lfOnePlus x).2) (Real.log (1 + val x) / L) ∧
      val (lfV P (lfOnePlus x).1) * val (lfV P (lfOnePlus x).1) ≤
        17 / 1000 * (|val (lfS P (lfOnePlus x).1) + val (lpT e P (lfOnePlus x).1)| * L) := by
  obtain ⟨hb, hl, hl2, Llo, Lhi, ch, cl, c0h, c0l, κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hT, hQ, hκ,
    hκL, hcL⟩ := hI
  obtain ⟨hf, h26, h53, h1, h23⟩ := lpDom_spec (by split_ifs at hl <;> omega) hl2 hd
  obtain ⟨fX, fT, k1, k2, k3, hXT⟩ := lpArg (by split_ifs at hl <;> omega) hl2 hd
  have hm1 := lp_ge_m1 hf h1
  have hXp : 0 ≤ val (lfOnePlus x).1 := (two_zpow_pos _).le.trans k1
  obtain ⟨-, hL2, -⟩ := lfBase_spec hT.base hT.hL
  refine ⟨κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, hL2, hcL, ?_⟩
  rw [← hXT]
  cases e
  · have h24 := log1p_abs_ge (by linarith only [hm1]) (by norm_num) (h23 hl) (by norm_num)
    rw [← hXT] at h24
    simp only [lpT, lpA, Bool.false_eq_true, ↓reduceIte]
    exact lfDDg_pre hT (by norm_num) hκL fX fT k1 k2 k3 (by linarith only [h24])
  · have hL := hb rfl
    subst hL
    rw [mul_one] at hκL
    obtain ⟨h27, -⟩ := lp_ell hf hm1 h26
    rw [← hXT] at h27
    simp only [lpT, lpA, ↓reduceIte, div_one]
    obtain ⟨k, r, h⟩ := lfRed_spec hT fX k1
    refine ⟨lfDD_pre hT hκ (by exact_mod_cast (le_trans (by norm_num) hκL : (0 : ℝ) ≤ κ)) fX fT k1 k2
      (k3.trans ?_) h27 (by rw [sub_self, abs_zero]; positivity), lfVV h⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hκL]) hXp

/-- **The rounding test**, from a slow path that rounds correctly. -/
theorem lpCr_spec {e : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} (hI : LpInst e P L lo)
    {x slow : Binary64} (hd : lpDom lo x)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.log (1 + val x) / L)) :
    Fin64 (lpCr e P x slow) ∧ val (lpCr e P x slow) = Model.roundAt fmt (Real.log (1 + val x) / L) := by
  obtain ⟨κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, -, -, hp, -⟩ := lpPre hI hd
  exact lfEnd_of (lfOut_pre hQ hp) hs

/-- **`h + l` is faithful.** -/
theorem lpP0_spec {e : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} (hI : LpInst e P L lo)
    {x : Binary64} (hd : lpDom lo x) : Fin64 ((lpHL e P x).1 + (lpHL e P x).2) ∧
      |val ((lpHL e P x).1 + (lpHL e P x).2) - Real.log (1 + val x) / L| ≤
        ulp (Real.log (1 + val x) / L) := by
  obtain ⟨κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, hL, hcL, hp, hvv⟩ := lpPre hI hd
  exact lfHL_p0 hQ hp hL hcL hvv

/-- **The neighbour test**, from a slow path that encloses strictly. -/
theorem lpIn_spec {e : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} (hI : LpInst e P L lo)
    {x : Binary64} {slow : Binary64 × Binary64} (hd : lpDom lo x)
    (hs : EnclX slow.1 slow.2 (Real.log (1 + val x) / L)) :
    EnclX (lpIn e P x slow).1 (lpIn e P x slow).2 (Real.log (1 + val x) / L) := by
  obtain ⟨κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, hL, hcL, hp, hvv⟩ := lpPre hI hd
  exact nbrSelS_enclX (fun ht => lfHL_in hQ hp hL hcL hvv ht) hs

end Mathri.Log1p
