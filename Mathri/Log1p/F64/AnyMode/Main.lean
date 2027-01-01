/-
The whole program `Mathri.Log1p.lpF` on every `x` with `|x| < 2^1000`, in the directed modes:
faithful (`lpF_faithful`) or, with the rounding test, undecided or correctly rounded (`lpF_cr`);
and the run with round-to-nearest left to the program of the name (`lp_alt64`).
-/
module

public import Mathri.Log1p.F64.AnyMode.Tiny
public import Mathri.Promise.Alt64
public import Mathri.Promise.AltDir64
import Mathri.F64.Bits
public import Mathri.F64.Special
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log1p.AnyMode

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The integer arm's constant, from the double-double `c0h + c0l` of `1/L`. -/
theorem lp_int {P : LFWords} {L : ℝ} {Llo Lhi ch cl c0h c0l : ℚ}
    (hI : LFInst P L Llo Lhi ch cl c0h c0l) {C : ℕ}
    (hC : |(C : ℚ) - 2 ^ 63 * (c0h + c0l)| ≤ 1 / 2) :
    |(C : ℝ) * L - 2 ^ 63| ≤ 2 := by
  obtain ⟨hL1, hL2, -, -, -, -, -, hc, -⟩ := lfBase_spec hI.base hI.hL
  have hL0 : 0 < L := by linarith only [hL1]
  have hC' : |(C : ℝ) - 2 ^ 63 * ((c0h : ℝ) + c0l)| ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hC
    push_cast at this
    exact this
  have e : (C : ℝ) * L - 2 ^ 63 = ((C : ℝ) - 2 ^ 63 * ((c0h : ℝ) + c0l)) * L +
      2 ^ 63 * (((c0h : ℝ) + c0l) * L - 1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hL0, abs_of_pos (show (0 : ℝ) < 2 ^ 63 by positivity)]
  have x1 := mul_le_mul hC' hL2 hL0.le (by norm_num)
  have x2 := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 2 ^ 63 by positivity)
  exact (add_le_add x1 x2).trans (by norm_num)

/-- The word of `2^1000`: the programs serve `|x|` below it. -/
def wLpBig : BitVec 64 := 0x7e70000000000000#64

/-- The side of `-1`, by the word, for `|x| ≥ 2^-8`. -/
private theorem side {x : Binary64} (hx : Fin64 x) (h : 1 / 2 ^ 8 ≤ |val x|) :
    (ExecFloat.Binary.toNatBits x < 0xbff0000000000000 → -1 < val x) ∧
      (ExecFloat.Binary.toNatBits x = 0xbff0000000000000 → val x = -1) ∧
      (0xbff0000000000000 < ExecFloat.Binary.toNatBits x → val x < -1) := by
  have h64 := toNatBits_lt64 x
  have hf := (fin_iff_word64 x).1 hx
  have ex : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) : Binary64) = x :=
    ExecFloat.Binary.ofNatBits_toNatBits x
  set w := ExecFloat.Binary.toNatBits x with hw
  rcases Nat.lt_or_ge w (2 ^ 63) with hs | hs
  · have h0 : 0 ≤ val x := by
      by_cases he : w / 2 ^ 52 % 2048 = 0
      · have := abs_lt_of_word hx (T := 1) le_rfl (by rw [← hw]; omega)
        have l : (2 : ℝ) ^ (((1 : ℕ) : ℤ) - 1023) ≤ 1 / 2 ^ 8 := by
          rw [show (1 : ℝ) / 2 ^ 8 = 2 ^ (-8 : ℤ) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        exact absurd (lt_of_lt_of_le this l) (not_lt.2 h)
      · exact (le_abs_of_word hx (T := 1) le_rfl (by rw [← hw]; omega)).2.1 (by rw [← hw]; omega)
    exact ⟨fun _ => by linarith only [h0], fun e => by omega, fun e => by omega⟩
  rcases Nat.lt_or_ge (w - 2 ^ 63) (1023 * 2 ^ 52) with ha | ha
  · have l := abs_lt_of_word hx (T := 1023) (by norm_num) (by rw [← hw]; omega)
    simp only [Nat.cast_ofNat, sub_self, zpow_zero] at l
    exact ⟨fun _ => (abs_lt.1 l).1, fun e => by omega, fun e => by omega⟩
  set E := (w - 2 ^ 63) / 2 ^ 52 with hE
  set F := (w - 2 ^ 63) % 2 ^ 52 with hF
  have hF' : F < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have ew : w = (if true then 2 ^ 63 else 0) + E * 2 ^ 52 + F := by
    simp only [↓reduceIte]; omega
  have hE1 : E < 2047 := by omega
  have v := (val_ofNatBits_normal true E F (by omega) hE1 hF').2
  rw [← ew, ex] at v
  simp only [↓reduceIte, neg_mul, one_mul] at v
  have one : ((2 ^ 52 : ℕ) : ℝ) * 2 ^ (((1023 : ℕ) : ℤ) - 1075) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    simp
  refine ⟨fun e => by omega, fun e => ?_, fun e => ?_⟩
  · have e1 : E = 1023 := by omega
    have e2 : F = 0 := by omega
    rw [v, e1, e2, add_zero, one]
  · rw [v, neg_lt_neg_iff]
    rcases Nat.lt_or_ge 1023 E with h' | h'
    · refine lt_of_lt_of_le ?_ (mul_le_mul (show ((2 ^ 52 : ℕ) : ℝ) ≤ ((2 ^ 52 + F : ℕ) : ℝ) by
        exact_mod_cast Nat.le_add_right _ _)
        (zpow_le_zpow_right₀ (by norm_num) (show ((1024 : ℕ) : ℤ) - 1075 ≤ (E : ℤ) - 1075 by
          omega)) (by positivity) (by positivity))
      rw [show ((1024 : ℕ) : ℤ) - 1075 = ((1023 : ℕ) : ℤ) - 1075 + 1 by norm_num,
        zpow_add_one₀ (by norm_num), ← mul_assoc, one]
      norm_num
    · have e1 : E = 1023 := by omega
      have e2 : 0 < F := by omega
      rw [e1]
      refine lt_of_eq_of_lt one.symm (mul_lt_mul_of_pos_right ?_ (two_zpow_pos _))
      exact_mod_cast Nat.lt_add_of_pos_right e2

private theorem lp_L {A : LPArgs} {L : ℝ} (hA : LPOK A L) : 69 / 100 ≤ L := by
  obtain ⟨_, _, -, -, -, -, h, -⟩ := lp_consts hA.all
  exact h

/-- From `2^-56` on, and above `-1`, the program is its end on a front. -/
private theorem lp_front (m : Mode) {A : LPArgs} {L : ℝ} (hA : LPOK A L) {x : Binary64}
    (hx : Fin64 x) (h1 : 1 / 2 ^ 56 ≤ |val x|) (h2 : |val x| ≤ 2 ^ 1000) (h3 : -1 < val x)
    (hw : ¬(BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wLpTiny.toNat) :
    ∃ v s t a, lpF A m x = lpEnd A m v s t a ∧
      LCRFront L v s t a (Real.log (1 + val x) / L) ∧ 70 * (val v * val v) ≤ L * |val s + val t| := by
  have hL := lp_L hA
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat < wLpSmall.toNat
  · have hx8 : |val x| ≤ 1 / 2 ^ 8 := by
      rw [ax_toNat] at hs
      have := abs_lt_of_ax hx (T := 1015) (by norm_num) (lt_of_lt_of_le hs (by decide +kernel))
      refine this.le.trans_eq ?_
      rw [show ((1015 : ℕ) : ℤ) - 1023 = -8 by norm_num, zpow_neg, one_div]
      rfl
    have F := lp_small m hA hx h1 hx8
    refine ⟨x, d64 0, _, _, ?_, F, lp_sq hL F ?_⟩
    · simp only [lpF, hw, hs, ↓reduceIte, lpSmall]
    · have g := log_near (hx8.trans (by norm_num : (1 : ℝ) / 2 ^ 8 ≤ 1 / 2 ^ 6))
      have k := abs_sub_abs_le_abs_sub (val x) (Real.log (1 + val x))
      rw [abs_sub_comm] at k
      have w := mul_le_mul_of_nonneg_left hx8 (abs_nonneg (val x))
      rw [abs_mul_abs_self] at w
      linarith only [g, k, w, abs_nonneg (val x)]
  · have hbig : 1 / 2 ^ 8 ≤ |val x| := by
      rw [ax_toNat] at hs
      have := le_abs_of_ax hx (T := 1015) (by norm_num) (by norm_num)
        (le_trans (by decide +kernel) (not_lt.1 hs))
      refine le_trans (le_of_eq ?_) this
      rw [show ((1015 : ℕ) : ℤ) - 1023 = -8 by norm_num, zpow_neg, one_div]
      rfl
    have hn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
        (0xbff0000000000000#64).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x),
        show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl]
      have s := side hx hbig
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) 0xbff0000000000000 with h | h | h
      · exact h
      · exact absurd (s.2.1 h) h3.ne'
      · exact absurd (s.2.2 h) (not_lt.2 h3.le)
    have F := lp_big m hA hx h3 hbig h2
    refine ⟨_, _, _, _, ?_, F, lp_sq hL F ?_⟩
    · simp only [lpF, hw, hs, hn, ↓reduceIte, lpBig]
    · refine le_trans ?_ (log1p_big h3 hbig)
      have w := mul_le_mul F.hv F.hv (abs_nonneg _) (by norm_num)
      rw [abs_mul_abs_self] at w
      linarith only [w]

/-- At and below `-1`, by the word. -/
private theorem lp_left (m : Mode) (A : LPArgs) {x : Binary64} (hx : Fin64 x) (h : val x ≤ -1) :
    (val x = -1 → lpF A m x = ExecFloat.Binary.ofNatBits (lpPole A).toNat) ∧
      (val x < -1 →
        lpF A m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) := by
  have hbig : 1 / 2 ^ 8 ≤ |val x| := by
    rw [abs_of_nonpos (by linarith only [h])]
    exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 8 ≤ 1) (by linarith only [h])
  have s := side hx hbig
  have hw : ∀ T : ℕ, T ≤ 1023 → ¬(BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat < T * 2 ^ 52 := by
    intro T hT c
    rw [ax_toNat] at c
    have := abs_lt_of_ax hx (T := 1023) (by norm_num) (lt_of_lt_of_le c (by omega))
    simp only [Nat.cast_ofNat, sub_self, zpow_zero] at this
    have := (abs_lt.1 this).1
    linarith only [this, h]
  have h1 := hw 967 (by norm_num)
  have h2 := hw 1015 (by norm_num)
  have e1 : wLpTiny.toNat = 967 * 2 ^ 52 := by decide +kernel
  have e2 : wLpSmall.toNat = 1015 * 2 ^ 52 := by decide +kernel
  rw [← e1] at h1; rw [← e2] at h2
  have tn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have n : ¬(BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
      (0xbff0000000000000#64).toNat := by
    rw [tn, show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl]
    intro c
    linarith only [s.1 c, h]
  have eq : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0xbff0000000000000#64) ↔
      ExecFloat.Binary.toNatBits x = 0xbff0000000000000 := by
    rw [← BitVec.toNat_inj, tn]; rfl
  constructor
  · intro hv
    have c : ExecFloat.Binary.toNatBits x = 0xbff0000000000000 := by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) 0xbff0000000000000 with c | c | c
      · have := s.1 c; linarith only [this, hv]
      · exact c
      · have := s.2.2 c; linarith only [this, hv]
    unfold lpF
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right n, ite_eq_left (eq.2 c)]
  · intro hv
    have c : ¬ExecFloat.Binary.toNatBits x = 0xbff0000000000000 := fun c => by
      have := s.2.1 c; linarith only [this, hv]
    have c' := mt eq.1 c
    unfold lpF
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right n, ite_eq_right c']

/-- **The program without the test is faithful**, with the special values. -/
theorem lpF_faithful (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {A : LPArgs} {L : ℝ}
    (hA : LPOK A L) (hcr : A.cr = false) {x : Binary64} (hx : Fin64 x) (h2 : |val x| ≤ 2 ^ 1000) :
    (-1 < val x → Fin64 (lpF A m x) ∧
      |val (lpF A m x) - Real.log (1 + val x) / L| ≤ ulp (Real.log (1 + val x) / L)) ∧
      (val x = -1 → lpF A m x = ninf64) ∧
      (val x < -1 → ExecFloat.Binary.isNaN (lpF A m x) = true) ∧
      (val x = 0 → lpF A m x = x) := by
  have tiny : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat < wLpTiny.toNat →
      |val x| ≤ 1 / 2 ^ 56 ∧ lpF A m x = lpTiny A m x := by
    intro c
    refine ⟨?_, by simp only [lpF, c, ↓reduceIte]⟩
    rw [ax_toNat] at c
    have := abs_lt_of_ax hx (T := 967) (by norm_num) (lt_of_lt_of_le c (by decide +kernel))
    refine this.le.trans_eq ?_
    rw [show ((967 : ℕ) : ℤ) - 1023 = -56 by norm_num, zpow_neg, one_div]
    rfl
  have notiny : ¬(BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat < wLpTiny.toNat → 1 / 2 ^ 56 ≤ |val x| := by
    intro c
    rw [ax_toNat] at c
    have := le_abs_of_ax hx (T := 967) (by norm_num) (by norm_num)
      (le_trans (by decide +kernel) (not_lt.1 c))
    refine le_trans (le_of_eq ?_) this
    rw [show ((967 : ℕ) : ℤ) - 1023 = -56 by norm_num, zpow_neg, one_div]
    rfl
  refine ⟨fun h1 => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
        0x7fffffffffffffff#64).toNat < wLpTiny.toNat
    · obtain ⟨b, e⟩ := tiny c
      rw [e]; exact (lp_tiny m hm hA hx b).1
    · obtain ⟨v, s, t, a, e, F, hs⟩ := lp_front m hA hx (notiny c) h2 h1 c
      obtain ⟨B, φ, cE, q0, q1, q2, q3, q4, q5, hQ, hB, hc⟩ := hA.poly
      rw [e]; exact (lpEnd_spec m hm (lt_of_lt_of_le (by norm_num) (lp_L hA)) hQ hc hB F hs).2 hcr
  · rw [(lp_left m A hx h.le).1 h]
    simp only [lpPole, hcr, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rw [(lp_left m A hx h.le).2 h]; decide +kernel
  · have c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
        0x7fffffffffffffff#64).toNat < wLpTiny.toNat := by
      by_contra c
      have := notiny c
      rw [h, abs_zero] at this
      norm_num at this
    obtain ⟨b, e⟩ := tiny c
    rw [e]; exact (lp_tiny m hm hA hx b).2 h

/-- **The program with the test is undecided or correctly rounded**, from `2^-56` on. -/
theorem lpF_cr (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {A : LPArgs} {L : ℝ}
    (hA : LPOK A L) (hcr : A.cr = true) {x : Binary64} (hx : Fin64 x) (h2 : |val x| ≤ 2 ^ 1000)
    (hlo : ¬alt64Cond wLpTiny x) :
    lpF A m x = altNaN64 ∨ IsRound m (Real.log (1 + val x) / L) (lpF A m x) := by
  unfold alt64Cond at hlo
  have h1 : 1 / 2 ^ 56 ≤ |val x| := by
    have c := hlo
    rw [ax_toNat] at c
    have := le_abs_of_ax hx (T := 967) (by norm_num) (by norm_num)
      (le_trans (by decide +kernel) (not_lt.1 c))
    refine le_trans (le_of_eq ?_) this
    rw [show ((967 : ℕ) : ℤ) - 1023 = -56 by norm_num, zpow_neg, one_div]
    rfl
  have nan : (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) = altNaN64 :=
    rfl
  rcases le_or_gt (val x) (-1) with h | h
  · left
    rcases h.lt_or_eq with h' | h'
    · rw [(lp_left m A hx h).2 h', nan]
    · rw [(lp_left m A hx h).1 h', ← nan]
      simp only [lpPole, hcr, ↓reduceIte]
  · obtain ⟨v, s, t, a, e, F, hs⟩ := lp_front m hA hx h1 h2 h hlo
    obtain ⟨B, φ, cE, q0, q1, q2, q3, q4, q5, hQ, hB, hc⟩ := hA.poly
    rw [e]; exact (lpEnd_spec m hm (lt_of_lt_of_le (by norm_num) (lp_L hA)) hQ hc hB F hs).1 hcr

/-- `f` in round-to-nearest, and `g` in the directed modes below `2^1000`: a property of the
runs, from `f`'s own and `g`'s values there. -/
theorem lp_alt64 {P : (Binary64 → Binary64) → Prop} {f g : Fn1D} (hf : P f.run)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero →
      P (fun x => if alt64Cond wLpBig x then g.runM m x else f.run x))
    (m : Mode) (hm : m.InC) : P (f.runAlt64 g wLpBig m) := by
  rcases hm with h | hd
  · have e : f.runAlt64 g wLpBig m = f.run := by
      funext x; unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun hc => absurd h hc.1)]
    rw [e]; exact hf
  · have hn : m ≠ .nearest := by rcases hd with h | h | h <;> rw [h] <;> decide
    have e : f.runAlt64 g wLpBig m =
        fun x => if alt64Cond wLpBig x then g.runM m x else f.run x := by
      funext x; unfold Fn1D.runAlt64
      simp only [ne_eq, hn, not_false_eq_true, true_and]
    rw [e]; exact hg m hd

/-- The inputs of `wLpBig` are finite and below `2^1000`. -/
theorem lp_bound {x : Binary64} (h : alt64Cond wLpBig x) : Fin64 x ∧ |val x| ≤ 2 ^ 1000 := by
  unfold alt64Cond at h
  rw [ax_toNat] at h
  have e : wLpBig.toNat = 2023 * 2 ^ 52 := by decide +kernel
  rw [e] at h
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hx, (abs_lt_of_ax hx (by norm_num) h).le.trans_eq ?_⟩
  rw [show ((2023 : ℕ) : ℤ) - 1023 = ((1000 : ℕ) : ℤ) by norm_num, zpow_natCast]

end Mathri.Log1p.AnyMode
