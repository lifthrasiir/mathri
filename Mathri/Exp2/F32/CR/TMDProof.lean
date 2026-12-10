/-
The statement of the axiom `Mathri.TMD.exp2f_tmd`, proved in the kernel (`exp2f_tmd_proved`):
every finite binary32 `x` with `-150 < x < 128` is a hard case of `Mathri.TMD.exp2fHard`, lies in a
region of `Mathri.Exp2.F32.CR.Cert`, is an integer, or is below `2^-25` in magnitude
(`Mathri.Exp2.F32.CR.TMDNear`).

The default build keeps the axiom: the certificates take about ten minutes of kernel time. The
optional target `MathriTMD` builds this module and checks it against the axiom.
-/
import Mathri.Exp2.F32.CR.TMDNear
import Mathri.F32.Cmp
import Mathri.Sin.F32.CWFn

namespace Mathri.Exp2.F32.CR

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
    (hl : exp2fHard.lookup (ExecFloat.Binary.toNatBits x) = some y) :
    Model.roundAt fmt ((2 : ℝ) ^ val x) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hm := lookup_mem hl
  have hx : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  simp only [exp2fHard, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨hw, rfl⟩ | ⟨hw, rfl⟩ | ⟨hw, rfl⟩ | ⟨hw, rfl⟩ | ⟨hw, rfl⟩ | ⟨hw, rfl⟩
  · rw [hw] at hx; subst hx
    rw [(Mathri.Sin.of_decodes (w := 0x3a07857c) (q := 8881532 / 2 ^ 34) (by decide +kernel)).2,
      (Mathri.Sin.of_decodes (w := 0x3f800bbe) (q := 8391614 / 2 ^ 23) (by decide +kernel)).2,
      round_pos_hard (k := 11) (j := 492924) (N := 8391614) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; norm_num) Cert.Pos11.hard_3a07857c (by norm_num)]
    push_cast; norm_num
  · rw [hw] at hx; subst hx
    rw [(Mathri.Sin.of_decodes (w := 0x3b429d37) (q := 12754231 / 2 ^ 32) (by decide +kernel)).2,
      (Mathri.Sin.of_decodes (w := 0x3f804385) (q := 8405893 / 2 ^ 23) (by decide +kernel)).2,
      round_pos_hard (k := 9) (j := 4365623) (N := 8405893) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; norm_num) Cert.Pos9.hard_3b429d37 (by norm_num)]
    push_cast; norm_num
  · rw [hw] at hx; subst hx
    rw [(Mathri.Sin.of_decodes (w := 0xb52d1f9a) (q := -(11345818 / 2 ^ 44)) (by decide +kernel)).2,
      (Mathri.Sin.of_decodes (w := 0x3f7ffff8) (q := 16777208 / 2 ^ 24) (by decide +kernel)).2,
      round_neg_hard (k := 21) (j := 2957210) (N := 16777208) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; norm_num) Cert.Neg21.hard_b52d1f9a (by norm_num)]
    push_cast; norm_num
  · rw [hw] at hx; subst hx
    rw [(Mathri.Sin.of_decodes (w := 0xb8d3d026) (q := -(13881382 / 2 ^ 37)) (by decide +kernel)).2,
      (Mathri.Sin.of_decodes (w := 0x3f7ffb69) (q := 16776041 / 2 ^ 24) (by decide +kernel)).2,
      round_neg_hard (k := 14) (j := 5492774) (N := 16776041) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; norm_num) Cert.Neg14.hard_b8d3d026 (by norm_num)]
    push_cast; norm_num
  · rw [hw] at hx; subst hx
    rw [(Mathri.Sin.of_decodes (w := 0xbaec2b40) (q := -(15477568 / 2 ^ 33)) (by decide +kernel)).2,
      (Mathri.Sin.of_decodes (w := 0x3f7fae34) (q := 16756276 / 2 ^ 24) (by decide +kernel)).2,
      round_neg_hard (k := 10) (j := 7088960) (N := 16756276) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; norm_num) Cert.Neg10.hard_baec2b40 (by norm_num)]
    push_cast; norm_num
  · rw [hw] at hx; subst hx
    rw [(Mathri.Sin.of_decodes (w := 0xbcf3a937) (q := -(15968567 / 2 ^ 29)) (by decide +kernel)).2,
      (Mathri.Sin.of_decodes (w := 0x3f7ac6b1) (q := 16434865 / 2 ^ 24) (by decide +kernel)).2,
      round_neg_hard (k := 6) (j := 7579959) (N := 16434865) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; norm_num) Cert.Neg6.hard_bcf3a937 (by norm_num)]
    push_cast; norm_num

/-- The words with exponent field `102 ≤ E ≤ 126`: `x = ±2^-k·(1 + F·2^-23)`, `k = 127 - E`. -/
theorem good_near_one {w E F S : ℕ} (hw : w < 2 ^ 32) (hE : E = w / 2 ^ 23 % 256)
    (hF : F = w % 2 ^ 23) (hS : S = w / 2 ^ 31) (hE1 : 102 ≤ E) (hE2 : E ≤ 126)
    (hl : exp2fHard.lookup w = none) {v : ℝ}
    (hv : v = (if S = 1 then -1 else 1) * ((2 ^ 23 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 150)) :
    Good v := by
  have hF' : F < 2 ^ 23 := by omega
  have hz : (2 : ℝ) ^ ((E : ℤ) - 150) = 1 / 2 ^ (23 + (127 - E)) := by
    rw [show (E : ℤ) - 150 = -((23 + (127 - E) : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  rcases (show S = 0 ∨ S = 1 by omega) with hS0 | hS1
  · apply good_pos (k := 127 - E) (j := F) (by omega) (by omega) hF'
    · intro hm
      have h := (Cert.pos_spec (127 - E) (by omega) (by omega)).2.2.2.2.2.2.2 _ hm
      have e : 0 + (127 - (127 - E)) * 2 ^ 23 + F / 2 ^ 16 * 2 ^ 16 + F % 2 ^ 16 = w := by omega
      simp only [e, hl, Option.isSome_none, Bool.false_eq_true] at h
    · rw [hv, hz]; simp only [show ¬S = 1 by omega, ↓reduceIte]; ring
  · apply good_neg (k := 127 - E) (j := F) (by omega) (by omega) hF'
    · intro hm
      have h := (Cert.neg_spec (127 - E) (by omega) (by omega)).2.2.2.2.2.2.2 _ hm
      have e : 2147483648 + (127 - (127 - E)) * 2 ^ 23 + F / 2 ^ 16 * 2 ^ 16 + F % 2 ^ 16 = w := by
        omega
      simp only [e, hl, Option.isSome_none, Bool.false_eq_true] at h
    · rw [hv, hz]; simp only [hS1, ↓reduceIte]; ring

/-- The words with exponent field `E ≥ 127` (`|x| ≥ 1`): `x = n + r·2^-23`. -/
theorem good_large {E F S : ℕ} (hF : F < 2 ^ 23) (hE1 : 127 ≤ E) {v : ℝ}
    (hv : v = (if S = 1 then -1 else 1) * ((2 ^ 23 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 150))
    (h1 : -150 < v) (h2 : v < 128) : Good v := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (2 ^ 23 + F) * 2 ^ (E - 127) := ⟨_, rfl⟩
  set Vs : ℤ := if S = 1 then -(M : ℤ) else M with hVs
  have hvV : v = (Vs : ℝ) / 2 ^ 23 := by
    rw [hv, show (E : ℤ) - 150 = ((E - 127 : ℕ) : ℤ) + (-23) by omega, zpow_add₀ (by norm_num),
      zpow_natCast, hVs, hM]
    split_ifs <;> push_cast <;> field_simp
  have hb1 : (-150 * 2 ^ 23 : ℤ) < Vs := by
    have : ((-150 * 2 ^ 23 : ℤ) : ℝ) < Vs := by
      rw [hvV, lt_div_iff₀ (by norm_num)] at h1; push_cast; linarith only [h1]
    exact_mod_cast this
  have hb2 : Vs < (128 * 2 ^ 23 : ℤ) := by
    have : (Vs : ℝ) < ((128 * 2 ^ 23 : ℤ) : ℝ) := by
      rw [hvV, div_lt_iff₀ (by norm_num)] at h2; push_cast; linarith only [h2]
    exact_mod_cast this
  set n := Vs / 2 ^ 23
  set r := Vs % 2 ^ 23
  have hdiv : Vs = 2 ^ 23 * n + r := by simp only [n, r]; omega
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have hr1 : r < 2 ^ 23 := Int.emod_lt_of_pos _ (by norm_num)
  have hvn : v = n + (r : ℝ) / 2 ^ 23 := by
    rw [hvV, hdiv]; push_cast; field_simp; ring
  have hrn : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr0
  rcases eq_or_ne r 0 with hr | hr
  · exact good_int (n := n) (by omega) (by omega) (by rw [hvn, hr]; simp)
  rcases le_or_gt (-126) n with hn | hn
  · exact good_frac (n := n) (j := r.toNat) hn (by omega) (by omega) (by rw [hvn, hrn])
  -- `x < -126`: a subnormal result, and `E ≥ 133`
  have hS1 : S = 1 := by
    by_contra h
    have : Vs = M := by rw [hVs]; simp only [h, ↓reduceIte]
    omega
  have hE133 : 133 ≤ E := by
    by_contra h
    have hp : 2 ^ (E - 127) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : M ≤ 2 ^ 24 * 2 ^ 5 := by rw [hM]; exact Nat.mul_le_mul (by omega) hp
    have : Vs = -(M : ℤ) := by rw [hVs]; simp only [hS1, ↓reduceIte]
    omega
  obtain ⟨M', hM'⟩ : ∃ M' : ℕ, M = 64 * M' := ⟨(2 ^ 23 + F) * 2 ^ (E - 133), by
    rw [hM, show E - 127 = 6 + (E - 133) by omega, pow_add]; ring⟩
  have hV : Vs = -(64 * (M' : ℤ)) := by rw [hVs, hM']; simp only [hS1, ↓reduceIte]; push_cast; ring
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = r.toNat / 64 := ⟨_, rfl⟩
  have hj : r = 64 * (J : ℤ) := by omega
  apply good_sub (m := (-n).toNat) (j := J) (by omega) (by omega) (by omega) (by omega)
  rw [hvn]
  have e1 : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
  have e2 : (r : ℝ) = 64 * (J : ℝ) := by exact_mod_cast hj
  rw [e1, e2]; push_cast; ring

set_option maxRecDepth 4000 in
/-- Every input outside the hard cases. -/
theorem good_word (x : Binary32) (hx : Fin32 x) (h1 : -150 < val x) (h2 : val x < 128)
    (hl : exp2fHard.lookup (ExecFloat.Binary.toNatBits x) = none) : Good (val x) := by
  have hw := bits32_lt' x
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · apply good_tiny
    have h := abs_val_lt_of_word32 (x := x) (by omega)
    exact lt_of_lt_of_le h (by norm_num)
  have hv := val_of_word x hx hE0
  generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv hl
  generalize hE : w / 2 ^ 23 % 256 = E at hE0 hv
  generalize hF : w % 2 ^ 23 = F at hv
  generalize hS : w / 2 ^ 31 = S at hv
  generalize val x = v at hv h1 h2 ⊢
  rcases (show E ≤ 101 ∨ (102 ≤ E ∧ E ≤ 126) ∨ 127 ≤ E by omega) with hE1 | hE1 | hE1
  · apply good_tiny
    rw [hv, abs_mul, abs_mul]
    have hs : |(if S = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    rw [hs, one_mul, Nat.abs_cast, abs_of_pos (zpow_pos (by norm_num) _)]
    have hp : (2 : ℝ) ^ ((E : ℤ) - 150) ≤ 2 ^ (-49 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn : ((2 ^ 23 + F : ℕ) : ℝ) < 2 ^ 24 := by exact_mod_cast (by omega : 2 ^ 23 + F < 2 ^ 24)
    calc _ < (2 : ℝ) ^ 24 * 2 ^ (-49 : ℤ) :=
          mul_lt_mul hn hp (zpow_pos (by norm_num) _) (by norm_num)
      _ = 1 / 2 ^ 25 := by norm_num
  · exact good_near_one hw hE.symm hF.symm hS.symm hE1.1 hE1.2 hl hv
  · exact good_large (by omega) hE1 hv h1 h2

end Mathri.Exp2.F32.CR

namespace Mathri.TMD

/-- **The statement of the axiom `exp2f_tmd`, proved**, with no axiom beyond Lean's. -/
theorem exp2f_tmd_proved : Exp2fTMD exp2fHard := by
  intro x hx h1 h2
  split
  · rename_i y hy; exact Mathri.Exp2.F32.CR.hard_word x hy
  · rename_i hy; exact Mathri.Exp2.F32.CR.good_word x hx h1 h2 hy

end Mathri.TMD
