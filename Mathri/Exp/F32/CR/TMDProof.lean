/-
The statement of the axiom `Mathri.TMD.expf_tmd`, proved in the kernel (`expf_tmd_proved`): every
finite binary32 `x` with `-150·log 2 < x < 128·log 2` is a hard case of `Mathri.TMD.expfHard`, lies
in a region of `Mathri.Exp.F32.CR.Cert`, or is below `2^-25` in magnitude
(`Mathri.Exp.F32.CR.TMDNear`).

The default build keeps the axiom: the certificates take several minutes of kernel time. The
optional target `MathriTMD` builds this module and checks it against the axiom.
-/
import Mathri.Exp.F32.CR.TMDNear
import Mathri.F32.Cmp
import Mathri.Sin.F32.CWFn

namespace Mathri.Exp.F32.CR

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem lookup_mem {hard : List (ℕ × ℕ)} {w y : ℕ} (h : hard.lookup w = some y) :
    (w, y) ∈ hard := by
  induction hard with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hw : w = a
    · subst hw; simp [List.lookup] at h; subst h; simp
    · have : (w == a) = false := by simpa using hw
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The hard cases, each from its lane checked with no margin. -/
theorem hard_word (x : Binary32) {y : ℕ}
    (hl : expfHard.lookup (ExecFloat.Binary.toNatBits x) = some y) :
    Model.roundAt fmt (Real.exp (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hm := lookup_mem hl
  have hx : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  simp only [expfHard, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨hw, rfl⟩ | ⟨hw, rfl⟩
  · rw [hw] at hx; subst hx
    rw [(Mathri.Sin.of_decodes (w := 0xbbf0edf1) (q := -(15789553 / 2 ^ 31)) (by decide +kernel)).2,
      (Mathri.Sin.of_decodes (w := 0x3f7e1fe9) (q := 16654313 / 2 ^ 24) (by decide +kernel)).2,
      round_region ((Cert.neg_spec 17 (by norm_num)).1) (J := 987662) (dd := 1) (N := 16654313)
        (E := 149) Cert.NegM8.hard_bbf0edf1 (v := ((-(15789553 / 2 ^ 31) : ℚ) : ℝ))
        (by simp only [Cert.negM0, ↓reduceIte]; push_cast; norm_num)]
    unfold ulpE; push_cast; norm_num
  · rw [hw] at hx; subst hx
    rw [(Mathri.Sin.of_decodes (w := 0xc16912cd) (q := -(15274701 / 2 ^ 20)) (by decide +kernel)).2,
      (Mathri.Sin.of_decodes (w := 0x34fd331b) (q := 16593691 / 2 ^ 45) (by decide +kernel)).2,
      round_region ((Cert.neg_spec 28 (by norm_num)).1) (J := 1502514) (dd := 1) (N := 16593691)
        (E := 128) Cert.Neg3.hard_c16912cd (v := ((-(15274701 / 2 ^ 20) : ℚ) : ℝ))
        (by simp only [Cert.negM0, ↓reduceIte]; push_cast; norm_num)]
    unfold ulpE; push_cast; norm_num

theorem pos_nb : ∀ k < 31, (Cert.pos k).nb = 128 := by decide
theorem neg_nb : ∀ k < 31, (Cert.neg k).nb = 128 := by decide
theorem neg_M0 : ∀ k < 31, Cert.negM0 k = 2 ^ 24 - 1 := by decide
theorem pos_M0 : ∀ k ≤ 31, Cert.posM0 k = 2 ^ 23 := by decide

/-- The words `x = (2^23 + F)·2^(k-48)`, `0 ≤ k ≤ 31`. -/
theorem good_pos {k F : ℕ} (hk : k ≤ 31) (hF : F < 2 ^ 23) (hdom : k = 31 → F ≤ 3240472)
    (hl : expfHard.lookup ((k + 102) * 2 ^ 23 + F) = none) {v : ℝ}
    (hv : v = ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ k / 2 ^ 48) : Good v := by
  obtain ⟨hok, hnb, hexc⟩ := Cert.pos_spec k hk
  apply good_region hok (J := F)
  · rcases Nat.lt_or_ge k 31 with h | h
    · rw [pos_nb k h]; omega
    · obtain rfl : k = 31 := by omega
      rw [hnb]; have := hdom rfl; simp; omega
  · intro hm
    have h := hexc _ hm
    have e : (k + 102) * 2 ^ 23 + (F / 2 ^ 16 * 2 ^ 16 + F % 2 ^ 16) = (k + 102) * 2 ^ 23 + F := by
      rw [Nat.div_add_mod']
    simp only [e, hl, Option.isSome_none, Bool.false_eq_true] at h
  · rw [hv, pos_M0 k hk]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring

/-- The words `x = -(2^23 + F)·2^(k-48)`, `0 ≤ k ≤ 31`. -/
theorem good_neg {k F : ℕ} (hk : k ≤ 31) (hF : F < 2 ^ 23)
    (hdom : k = 31 → 2 ^ 23 + F ≤ 13627828)
    (hl : expfHard.lookup (2147483648 + (k + 102) * 2 ^ 23 + F) = none) {v : ℝ}
    (hv : v = -(((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ k / 2 ^ 48)) : Good v := by
  obtain ⟨hok, hnb, hexc⟩ := Cert.neg_spec k hk
  have hM : 2 ^ 23 + F ≤ Cert.negM0 k ∧ (Cert.negM0 k - 2 ^ 23 - F < (Cert.neg k).nb * 2 ^ 16) := by
    rcases Nat.lt_or_ge k 31 with h | h
    · rw [neg_M0 k h, neg_nb k h]; omega
    · obtain rfl : k = 31 := by omega
      rw [hnb]; have := hdom rfl; simp [Cert.negM0]; omega
  apply good_region hok (J := Cert.negM0 k - 2 ^ 23 - F) hM.2
  · intro hm
    have h := hexc _ hm
    have e : 2147483648 + (k + 102) * 2 ^ 23 + (Cert.negM0 k - 2 ^ 23 -
        ((Cert.negM0 k - 2 ^ 23 - F) / 2 ^ 16 * 2 ^ 16 + (Cert.negM0 k - 2 ^ 23 - F) % 2 ^ 16)) =
        2147483648 + (k + 102) * 2 ^ 23 + F := by
      rw [Nat.div_add_mod']; omega
    simp only [e, hl, Option.isSome_none, Bool.false_eq_true] at h
  · rw [hv]; simp only [↓reduceIte]
    have : ((Cert.negM0 k - 2 ^ 23 - F : ℕ) : ℝ) = (Cert.negM0 k : ℝ) - 2 ^ 23 - F := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; push_cast; ring

set_option maxRecDepth 4000 in
/-- Every input outside the hard cases. -/
theorem good_word (x : Binary32) (hx : Fin32 x) (h1 : -150 * Real.log 2 < val x)
    (h2 : val x < 128 * Real.log 2)
    (hl : expfHard.lookup (ExecFloat.Binary.toNatBits x) = none) : Good (val x) := by
  have hw := bits32_lt' x
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · apply good_tiny
    have h := abs_val_lt_of_word32 (x := x) (by omega)
    exact h.le.trans (by norm_num)
  have hv := val_of_word x hx hE0
  generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv hl
  generalize hE : w / 2 ^ 23 % 256 = E at hE0 hv
  generalize hF : w % 2 ^ 23 = F at hv
  generalize hS : w / 2 ^ 31 = S at hv
  generalize val x = v at hv h1 h2 ⊢
  have hF' : F < 2 ^ 23 := by omega
  have hp : (0 : ℝ) < 2 ^ ((E : ℤ) - 150) := zpow_pos (by norm_num) _
  rcases (show E ≤ 101 ∨ (102 ≤ E ∧ E ≤ 133) ∨ 134 ≤ E by omega) with hE1 | hE1 | hE1
  · apply good_tiny
    rw [hv, abs_mul, abs_mul]
    have hs : |(if S = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    rw [hs, one_mul, Nat.abs_cast, abs_of_pos hp]
    have hq : (2 : ℝ) ^ ((E : ℤ) - 150) ≤ 2 ^ (-49 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn : ((2 ^ 23 + F : ℕ) : ℝ) ≤ 16777215 := by
      have : 2 ^ 23 + F ≤ 16777215 := by omega
      exact_mod_cast this
    calc _ ≤ (16777215 : ℝ) * 2 ^ (-49 : ℤ) := mul_le_mul hn hq hp.le (by norm_num)
      _ = 1 / 2 ^ 25 - 1 / 2 ^ 49 := by norm_num
  · set k := E - 102
    have hz : (2 : ℝ) ^ ((E : ℤ) - 150) = 2 ^ k / 2 ^ 48 := by
      rw [show (E : ℤ) - 150 = (k : ℤ) - 48 by omega, zpow_sub₀ (by norm_num)]; norm_num
    rw [hz] at hv
    rcases (show S = 0 ∨ S = 1 by omega) with hS0 | hS1
    · simp only [hS0, zero_ne_one, ↓reduceIte, one_mul] at hv
      apply good_pos (k := k) (F := F) (by omega) hF' _ _ (by rw [hv]; ring)
      · intro hk
        have hk' : (2 : ℝ) ^ k = 2 ^ 31 := by rw [hk]
        rw [hv, hk'] at h2
        have : ((2 ^ 23 + F : ℕ) : ℝ) < 11629081 := by
          have := mul_lt_mul_of_pos_left hl1 (by norm_num : (0 : ℝ) < 128)
          norm_num at h2 this ⊢; linarith only [h2, this]
        have : 2 ^ 23 + F < 11629081 := by exact_mod_cast this
        omega
      · have e : (k + 102) * 2 ^ 23 + F = w := by omega
        rwa [e]
    · simp only [hS1, ↓reduceIte, neg_mul, one_mul] at hv
      apply good_neg (k := k) (F := F) (by omega) hF' _ _ (by rw [hv]; ring)
      · intro hk
        have hk' : (2 : ℝ) ^ k = 2 ^ 31 := by rw [hk]
        rw [hv, hk'] at h1
        have : ((2 ^ 23 + F : ℕ) : ℝ) < 13627829 := by
          have := mul_lt_mul_of_pos_left hl1 (by norm_num : (0 : ℝ) < 150)
          norm_num at h1 this ⊢; linarith only [h1, this]
        have : 2 ^ 23 + F < 13627829 := by exact_mod_cast this
        omega
      · have e : 2147483648 + (k + 102) * 2 ^ 23 + F = w := by omega
        rwa [e]
  · -- `|x| ≥ 128`, outside the domain
    exfalso
    have hq : (2 : ℝ) ^ (-16 : ℤ) ≤ 2 ^ ((E : ℤ) - 150) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + F : ℕ) : ℝ) := by
      have : 2 ^ 23 ≤ 2 ^ 23 + F := by omega
      exact_mod_cast this
    have hbig : (128 : ℝ) ≤ ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) := by
      calc (128 : ℝ) = 2 ^ 23 * 2 ^ (-16 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul hn hq (by norm_num) (by positivity)
    rcases (show S = 0 ∨ S = 1 by omega) with hS0 | hS1
    · simp only [hS0, zero_ne_one, ↓reduceIte, one_mul] at hv
      rw [hv] at h2; linarith only [h2, hbig, hl1]
    · simp only [hS1, ↓reduceIte, neg_mul, one_mul] at hv
      rw [hv] at h1; linarith only [h1, hbig, hl1]

end Mathri.Exp.F32.CR

namespace Mathri.TMD

/-- **The statement of the axiom `expf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem expf_tmd_proved : ExpfTMD expfHard := by
  intro x hx h1 h2
  split
  · rename_i y hy; exact Mathri.Exp.F32.CR.hard_word x hy
  · rename_i hy; exact Mathri.Exp.F32.CR.good_word x hx h1 h2 hy

end Mathri.TMD
