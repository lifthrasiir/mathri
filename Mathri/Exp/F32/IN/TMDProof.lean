/-
The statement of the axiom `Mathri.TMD.expf_in_tmd`, proved in the kernel (`expf_in_tmd_proved`):
every finite binary32 `x` with `-150·log 2 < x < 128·log 2` and `|x| ≥ 2^-24` is a hard case of
`Mathri.TMD.expfInHard`, whose lane lies strictly between the two listed ends (`hard_word`), or lies in a
region of `Mathri.Exp.F32.IN.Cert`, whose lane has no binary32 within the margin `b(x)`
(`far_word`). The regions are those of `Mathri.Exp.F32.CR.Cert` from `|x| ≥ 2^-24` up, checked
against the binary32 points instead of the midpoints.

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
import Mathri.Exp.F32.Lanes
import Mathri.Exp.F32.IN.Cert
import Mathri.F32.ScaleIn
import Mathri.F32.EndsX
import Mathri.F32.Cmp
import Mathri.Sin.F32.CWFn

namespace Mathri.Exp.F32.IN

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The claim of `Mathri.TMD.ExpfInTMD` for an input `v` outside the hard cases. -/
def Far (v : ℝ) : Prop :=
  ∀ y : Binary32, Fin32 y → expfB v < |val y - Real.exp v|

/-- **A lane of a region keeps every binary32 away** from `e^v`. -/
theorem far_region {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (h : Cert.ExpOK R neg k M0 kp kn)
    {J : ℕ} (hJ : J < R.nb * 2 ^ 16) (hexc : (J / 2 ^ 16, J % 2 ^ 16) ∉ R.exc) {v : ℝ}
    (hv : v = ((J : ℝ) + (if neg then -1 else 1) * M0) * 2 ^ k / 2 ^ 48) : Far v := by
  have hc := lanesEnc h.len h.cs h.r h.a
  rw [show (96 : ℕ) = R.C.P by rw [h.C]] at hc
  have hval := lanes_val (R := R) h.E0 hv
  have hb : expfB v = 13 / 2 ^ 55 * Real.exp v := rfl
  have hp := Real.exp_pos v
  intro y hy
  by_contra hx
  exact (RegionS.farVal h.ok (by rw [h.C]) hc (by rwa [h.len]) (by rwa [h.len]) hval
    (by rw [hb, h.C]; norm_num) (by rw [hb]; linarith only [hp]) hy (not_lt.1 hx)).elim

/-- **A hard case**, from its lane checked with no margin: `e^x` lies strictly between the binary32
of the word `l`, `N·2^U`, and the next one, `(N+1)·2^U`, and so is no binary32. -/
theorem hard_case {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (h : Cert.ExpOK R neg k M0 kp kn)
    {J s N E : ℕ} (hh : R.betweenOK J s N E = true) {w l : ℕ}
    (hw : Mathri.Sin.decodes w ((((J : ℚ) + (if neg then -1 else 1) * M0) * 2 ^ k / 2 ^ 48)) = true)
    (hl : l + 1 < 0x7f800000) (hN : 0 < N)
    (hlo : Mathri.Sin.decodes l ((N : ℚ) * 2 ^ ((s : ℤ) + E - 150 - 96)) = true)
    (hhi : Mathri.Sin.decodes (l + 1) (((N : ℚ) + 1) * 2 ^ ((s : ℤ) + E - 150 - 96)) = true) :
    Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits (l + 1))
      (Real.exp (val (ExecFloat.Binary.ofNatBits w : Binary32))) ∧
      (l ≠ l + 1 → ∀ z : Binary32, Fin32 z →
        val z ≠ Real.exp (val (ExecFloat.Binary.ofNatBits w : Binary32))) := by
  have hc := lanesEnc h.len h.cs h.r h.a
  rw [show (96 : ℕ) = R.C.P by rw [h.C]] at hc
  obtain ⟨-, vx⟩ := Mathri.Sin.of_decodes hw
  have hval := lanes_val (R := R) (k := k) (M0 := M0) h.E0 (neg := neg) (J := J)
    (v := val (ExecFloat.Binary.ofNatBits w : Binary32)) (by rw [vx]; split_ifs <;> push_cast <;> ring)
  obtain ⟨b1, b2⟩ := RegionS.between h.ok h.parts hc hh hval
  rw [h.C] at b1 b2
  obtain ⟨fl, vl⟩ := Mathri.Sin.of_decodes hlo
  obtain ⟨fh, vh⟩ := Mathri.Sin.of_decodes hhi
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits l : Binary32) = l :=
    bits_lt32 l (by omega)
  have hpos : (0 : ℝ) < val (ExecFloat.Binary.ofNatBits l : Binary32) := by
    rw [vl]; push_cast
    exact mul_pos (by exact_mod_cast hN) (zpow_pos (by norm_num) _)
  have s1 : val (ExecFloat.Binary.ofNatBits l : Binary32) <
      Real.exp (val (ExecFloat.Binary.ofNatBits w : Binary32)) := by
    rw [vl]; push_cast; simpa using b1
  have s2 : Real.exp (val (ExecFloat.Binary.ofNatBits w : Binary32)) <
      val (ExecFloat.Binary.ofNatBits (l + 1) : Binary32) := by
    rw [vh]; push_cast; simpa using b2
  have := encl_next fl hpos (f := Real.exp (val (ExecFloat.Binary.ofNatBits w : Binary32)))
    s1.le (by rw [hb]; exact s2.le)
  rw [hb] at this
  exact ⟨this, fun _ => encl_ne this (.inr ⟨fl, s1⟩) (.inr ⟨fh, s2⟩)⟩

/-- The words `x = (2^23 + F)·2^(k-48)`, `1 ≤ k ≤ 31`. -/
theorem far_pos {k F : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 31) (hF : F < 2 ^ 23)
    (hdom : k = 31 → F ≤ 3240472)
    (hl : expfInHard.lookup ((k + 102) * 2 ^ 23 + F) = none) {v : ℝ}
    (hv : v = ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ k / 2 ^ 48) : Far v := by
  obtain ⟨hok, hnb, hexc⟩ := Cert.pos_spec k hk1 hk
  apply far_region hok (J := F)
  · rcases Nat.lt_or_ge k 31 with h | h
    · rw [hnb]; interval_cases k <;> simp <;> omega
    · obtain rfl : k = 31 := by omega
      rw [hnb]; have := hdom rfl; simp; omega
  · intro hm
    have h := hexc _ hm
    have e : (k + 102) * 2 ^ 23 + (F / 2 ^ 16 * 2 ^ 16 + F % 2 ^ 16) = (k + 102) * 2 ^ 23 + F := by
      rw [Nat.div_add_mod']
    simp only [e, hl, Option.isSome_none, Bool.false_eq_true] at h
  · rw [hv, show Cert.posM0 k = 2 ^ 23 by interval_cases k <;> rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring

/-- The words `x = -(2^23 + F)·2^(k-48)`, `1 ≤ k ≤ 31`. -/
theorem far_neg {k F : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 31) (hF : F < 2 ^ 23)
    (hdom : k = 31 → 2 ^ 23 + F ≤ 13627828)
    (hl : expfInHard.lookup (2147483648 + (k + 102) * 2 ^ 23 + F) = none) {v : ℝ}
    (hv : v = -(((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ k / 2 ^ 48)) : Far v := by
  obtain ⟨hok, hnb, hexc⟩ := Cert.neg_spec k hk1 hk
  have hM : 2 ^ 23 + F ≤ Cert.negM0 k ∧ (Cert.negM0 k - 2 ^ 23 - F < (Cert.neg k).nb * 2 ^ 16) := by
    rcases Nat.lt_or_ge k 31 with h | h
    · rw [hnb]; interval_cases k <;> simp [Cert.negM0] <;> omega
    · obtain rfl : k = 31 := by omega
      rw [hnb]; have := hdom rfl; simp [Cert.negM0]; omega
  apply far_region hok (J := Cert.negM0 k - 2 ^ 23 - F) hM.2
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
theorem far_word (x : Binary32) (hx : Fin32 x) (h1 : -150 * Real.log 2 < val x)
    (h2 : val x < 128 * Real.log 2) (h3 : 2 ^ (-24 : ℤ) ≤ |val x|)
    (hl : expfInHard.lookup (ExecFloat.Binary.toNatBits x) = none) : Far (val x) := by
  have hw := bits32_lt' x
  have hl1 := Real.log_two_lt_d9
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · exfalso
    have h := abs_val_lt_of_word32 (x := x) (by omega)
    have : (2 : ℝ) ^ (-126 : ℤ) < 2 ^ (-24 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h, h3, this]
  have hv := val_of_word x hx hE0
  generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv hl
  generalize hE : w / 2 ^ 23 % 256 = E at hE0 hv
  generalize hF : w % 2 ^ 23 = F at hv
  generalize hS : w / 2 ^ 31 = S at hv
  generalize val x = v at hv h1 h2 h3 ⊢
  have hF' : F < 2 ^ 23 := by omega
  have hp : (0 : ℝ) < 2 ^ ((E : ℤ) - 150) := zpow_pos (by norm_num) _
  have habs : |v| = ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) := by
    rw [hv, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos hp]
    have hs : |(if S = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    rw [hs, one_mul]
  rcases (show E ≤ 102 ∨ (103 ≤ E ∧ E ≤ 133) ∨ 134 ≤ E by omega) with hE1 | hE1 | hE1
  · -- `|x| < 2^-24`, outside the domain
    exfalso
    have hq : (2 : ℝ) ^ ((E : ℤ) - 150) ≤ 2 ^ (-48 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn : ((2 ^ 23 + F : ℕ) : ℝ) < 2 ^ 24 := by exact_mod_cast (by omega : 2 ^ 23 + F < 2 ^ 24)
    have : |v| < 2 ^ (-24 : ℤ) := by
      rw [habs]
      calc _ < (2 : ℝ) ^ 24 * 2 ^ (-48 : ℤ) := mul_lt_mul hn hq hp (by norm_num)
        _ = _ := by norm_num
    linarith only [this, h3]
  · set k := E - 102
    have hz : (2 : ℝ) ^ ((E : ℤ) - 150) = 2 ^ k / 2 ^ 48 := by
      rw [show (E : ℤ) - 150 = (k : ℤ) - 48 by omega, zpow_sub₀ (by norm_num)]; norm_num
    rw [hz] at hv
    rcases (show S = 0 ∨ S = 1 by omega) with hS0 | hS1
    · simp only [hS0, zero_ne_one, ↓reduceIte, one_mul] at hv
      apply far_pos (k := k) (F := F) (by omega) (by omega) hF' _ _ (by rw [hv]; ring)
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
      apply far_neg (k := k) (F := F) (by omega) (by omega) hF' _ _ (by rw [hv]; ring)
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

theorem lookup_mem {hard : List (ℕ × ℕ × ℕ)} {w : ℕ} {y : ℕ × ℕ} (h : hard.lookup w = some y) :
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

set_option maxRecDepth 100000 in
/-- The hard cases, each from its lane checked with no margin, strictly. -/
theorem hard_word (x : Binary32) {l h : ℕ}
    (hl : expfInHard.lookup (ExecFloat.Binary.toNatBits x) = some (l, h)) :
    Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) (Real.exp (val x)) ∧
      (l ≠ h → ∀ z : Binary32, Fin32 z → val z ≠ Real.exp (val x)) := by
  have hm := lookup_mem hl
  have hx : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  simp only [expfInHard, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 1 (by norm_num) (by norm_num)).1 Cert.PosM24.hard_33ffffff
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 2 (by norm_num) (by norm_num)).1 Cert.PosM23.hard_347ffffe
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 3 (by norm_num) (by norm_num)).1 Cert.PosM22.hard_34fffffc
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 4 (by norm_num) (by norm_num)).1 Cert.PosM21.hard_357ffff8
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 5 (by norm_num) (by norm_num)).1 Cert.PosM20.hard_35bffff7
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 5 (by norm_num) (by norm_num)).1 Cert.PosM20.hard_35fffff0
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 6 (by norm_num) (by norm_num)).1 Cert.PosM19.hard_363fffee
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 6 (by norm_num) (by norm_num)).1 Cert.PosM19.hard_367fffe0
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 7 (by norm_num) (by norm_num)).1 Cert.PosM18.hard_369fffe7
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 7 (by norm_num) (by norm_num)).1 Cert.PosM18.hard_36bfffdc
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 7 (by norm_num) (by norm_num)).1 Cert.PosM18.hard_36dfffcf
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 7 (by norm_num) (by norm_num)).1 Cert.PosM18.hard_36ffffc0
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 8 (by norm_num) (by norm_num)).1 Cert.PosM17.hard_371fffce
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.pos_spec 15 (by norm_num) (by norm_num)).1 Cert.PosM10.hard_3ab13d4f
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 3 (by norm_num) (by norm_num)).1 Cert.NegM22.hard_b4800001
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 4 (by norm_num) (by norm_num)).1 Cert.NegM21.hard_b5000002
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 5 (by norm_num) (by norm_num)).1 Cert.NegM20.hard_b5800004
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 5 (by norm_num) (by norm_num)).1 Cert.NegM20.hard_b5c00009
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 6 (by norm_num) (by norm_num)).1 Cert.NegM19.hard_b6000008
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 6 (by norm_num) (by norm_num)).1 Cert.NegM19.hard_b6400012
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 7 (by norm_num) (by norm_num)).1 Cert.NegM18.hard_b6800010
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 7 (by norm_num) (by norm_num)).1 Cert.NegM18.hard_b6a00019
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 7 (by norm_num) (by norm_num)).1 Cert.NegM18.hard_b6c00024
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 7 (by norm_num) (by norm_num)).1 Cert.NegM18.hard_b6e00031
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 8 (by norm_num) (by norm_num)).1 Cert.NegM17.hard_b7000020
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 8 (by norm_num) (by norm_num)).1 Cert.NegM17.hard_b7200032
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · rw [hw] at hx; subst hx
    exact hard_case (Cert.neg_spec 16 (by norm_num) (by norm_num)).1 Cert.NegM9.hard_bb32cf64
      (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

end Mathri.Exp.F32.IN

namespace Mathri.TMD

/-- **The statement of the axiom `expf_in_tmd`, proved**, with no axiom beyond Lean's. -/
theorem expf_in_tmd_proved : ExpfInTMD expfInHard := by
  intro x hx h1 h2 h3
  split
  · rename_i l hi hy; exact Mathri.Exp.F32.IN.hard_word x hy
  · rename_i hy; exact Mathri.Exp.F32.IN.far_word x hx h1 h2 h3 hy

end Mathri.TMD
