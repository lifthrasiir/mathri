/-
The interval shell `e2InFG` against a strict enclosure (`Mathri.F32.EnclX`) of a positive function
`F`, given what the family proves about its kernel and range (`e2InFG_enclX`), and at the special
inputs (`e2InFG_special`).

* From `hi` up `F >` the largest finite binary32, so `[largest finite, +∞]` encloses it strictly.
* Below `lo`, `0 < F < 2^-149`: `[+0, 2^-149]`.
* Below `2^-24` in magnitude `F` lies strictly between `1` and its neighbour on the side of `x`.
* Elsewhere the kernel's value `v` is within `B` of `F`, `RN(v)` is a finite nonzero binary32, and
  the strict table-maker's dilemma either lists the ends (the exceptions and the exact values,
  checked by running the program, `e2InHardOK`) or leaves no binary32 within `B` of `F`: then
  `Mathri.F32.tail_enclX`.
-/
import Mathri.Exp2.F32.IN.Fn
import Mathri.Exp2.F32.Spec
import Mathri.Exp2.F32.IN.TMD
import Mathri.F32.EndsX

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word32_toNat inf32 ninf32 zero32)

set_option maxRecDepth 8000

/-! ## Words -/

theorem word32_lit (w : ℕ) (hw : w < 2 ^ 32) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w :=
  ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := F32.fmt) w hw

theorem endsW_eq (l h : BitVec 32) :
    endsW l h = (ExecFloat.Binary.ofNatBits l.toNat, ExecFloat.Binary.ofNatBits h.toNat, ()) := rfl

/-- `[largest finite, +∞]` encloses everything from the largest finite binary32 up. -/
theorem encl_max {f : ℝ}
    (h : F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) ≤ f) :
    F32.Encl (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000) f := by
  obtain ⟨hMf, hMv⟩ := Mathri.F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  refine ⟨.inr ⟨hMf, h⟩, .inl rfl, fun z hz hlo _ => ?_⟩
  rcases hlo with hlo | ⟨-, hlo⟩
  · exact absurd (hlo ▸ hMf) (by decide)
  have := ((F32.next_spec hMf (by rw [hMv]; norm_num)).2 z hz hlo).1
  rw [word32_lit _ (by norm_num)] at this
  exact absurd this (by decide)

/-- `[+0, 2^-149]` encloses `[0, 2^-149]`. -/
theorem encl_zero {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 2 ^ (-149 : ℤ)) :
    F32.Encl (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 1) f := by
  obtain ⟨hf, hv⟩ := Mathri.F32.of_decodes (w := 1) (q := 1 / 2 ^ 149) (by decide +kernel)
  obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  have e : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
  have := F32.encl_prev (f := f) hf (by rw [hv]; norm_num) (by rw [hv]; push_cast; rw [← e]; exact h1)
    (by rw [word32_lit _ (by norm_num), hzv]; push_cast; exact h0)
  rwa [word32_lit _ (by norm_num)] at this

/-! ## Near zero -/

theorem word_and_abs (w : ℕ) (hw : w < 2 ^ 32) :
    (BitVec.ofNat 32 w &&& 0x7fffffff#32).toNat = w % 2 ^ 31 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The ends near zero: `[1, 1]` at `±0`, `[1, 1⁺]` above, `[1⁻, 1]` below. -/
theorem tiny_encl {x : Binary32} (hx : F32.Fin32 x) {f : ℝ}
    (h0 : F32.val x = 0 → f = 1)
    (hp : 0 < F32.val x → 1 ≤ f ∧ f ≤ 1 + 2 ^ (-23 : ℤ))
    (hn : F32.val x < 0 → 1 - 2 ^ (-24 : ℤ) ≤ f ∧ f ≤ 1) :
    F32.Encl (e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 f := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x hx
  obtain ⟨hof, hov⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  have hone : (0x3f800000#32).toNat = 0x3f800000 := rfl
  unfold e2TinyF
  rw [word_and_abs _ hw, word32_toNat x]
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, hone]
    rw [h0 (s4 hz)]
    have := F32.encl_self hof
    rwa [hov, Rat.cast_one] at this
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  simp only [hz', ite_false, endsW_eq, hone]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hs' : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_true]
    obtain ⟨b1, b2⟩ := hp (lt_of_le_of_ne (s1 hs) (Ne.symm (s3 hz)))
    obtain ⟨hnf, hnv⟩ := Mathri.F32.of_decodes (w := 0x3f800001) (q := 1 + 1 / 2 ^ 23)
      (by decide +kernel)
    have := F32.encl_next (f := f) hof (by rw [hov]; norm_num) (by rw [hov]; push_cast; exact b1)
      (by rw [word32_lit _ (by norm_num), hnv]; push_cast
          exact b2.trans_eq (by norm_num))
    rwa [word32_lit _ (by norm_num)] at this
  · have hs' : ¬ ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_false]
    obtain ⟨b1, b2⟩ := hn (lt_of_le_of_ne (s2 (by omega)) (s3 hz))
    obtain ⟨hpf, hpv⟩ := Mathri.F32.of_decodes (w := 0x3f7fffff) (q := 1 - 1 / 2 ^ 24)
      (by decide +kernel)
    have := F32.encl_prev (f := f) hof (by rw [hov]; norm_num) (by rw [hov]; push_cast; exact b2)
      (by rw [word32_lit _ (by norm_num), hpv]; push_cast
          exact (le_of_eq (by norm_num)).trans b1)
    rwa [word32_lit _ (by norm_num)] at this

/-! ## The exceptions -/

theorem e2InExF_skip (l : List (BitVec 32 × BitVec 32)) (ux : BitVec 32) (d : Ends32)
    (h : ∀ p ∈ l, p.1 ≠ ux) : e2InExF l ux d = d := by
  have hw : exWordF l ux = exNone := by rw [exWordF_look, exLook_none h]; rfl
  unfold e2InExF
  rw [hw]
  simp

/-- The program on the hard cases: the listed ends. -/
def e2InHardOK (hi lo : ℕ) (ker : Binary32 → Binary64)
    (ex : List (BitVec 32 × BitVec 32)) (hard : List (ℕ × ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.toNatBits (e2InFG hi lo ker ex (ExecFloat.Binary.ofNatBits p.1)).1 == p.2.1 &&
    ExecFloat.Binary.toNatBits (e2InFG hi lo ker ex (ExecFloat.Binary.ofNatBits p.1)).2.1 == p.2.2

theorem lookup_mem3 {hard : List (ℕ × ℕ × ℕ)} {w : ℕ} {y : ℕ × ℕ} (h : hard.lookup w = some y) :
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

/-! ## The finite inputs -/

/-! ## Strict enclosures

`EnclX`: the ends differ only around a value that is no binary32, and a zero lower end is `+0`.
The facts of the family are then strict: above the largest finite binary32, strictly between `0`
and `2^-149`, strictly between `1` and its neighbour, and the strict table-maker's dilemma. -/

/-- `[largest finite, +∞]` encloses strictly what lies above the largest finite binary32. -/
theorem enclX_max {f : ℝ}
    (h : F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) < f) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000) f := by
  obtain ⟨hMf, hMv⟩ := Mathri.F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  have hE := encl_max h.le
  refine F32.enclX_pos hE (lt_trans ?_ h) fun _ => F32.encl_ne hE (.inr ⟨hMf, h⟩) (.inl rfl)
  rw [hMv]; push_cast
  exact lt_of_le_of_lt (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (by norm_num)

/-- `[+0, 2^-149]` encloses strictly what lies strictly between them. -/
theorem enclX_zero {f : ℝ} (h0 : 0 < f) (h1 : f < 2 ^ (-149 : ℤ)) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 1) f := by
  obtain ⟨hf, hv⟩ := Mathri.F32.of_decodes (w := 1) (q := 1 / 2 ^ 149) (by decide +kernel)
  obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  have e : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
  have hE := encl_zero h0.le h1.le
  refine F32.enclX_of hE (F32.encl_ne hE (.inr ⟨hzf, by rw [hzv]; push_cast; exact h0⟩)
    (.inr ⟨hf, by rw [hv]; push_cast; rw [← e]; exact h1⟩)) (fun _ _ _ => by decide)
    (fun h => absurd h (not_lt.2 h0.le))

/-- `1` is strictly between its binary32 neighbours: what lies strictly between `1` and `1⁺`, or
`1⁻` and `1`, is no binary32. -/
theorem ne_near_one {f : ℝ}
    (h : (1 < f ∧ f < 1 + 2 ^ (-23 : ℤ)) ∨ (1 - 2 ^ (-24 : ℤ) < f ∧ f < 1)) :
    ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ f := by
  obtain ⟨hof, hov⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  rcases h with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · obtain ⟨hnf, hnv⟩ := Mathri.F32.of_decodes (w := 0x3f800001) (q := 1 + 1 / 2 ^ 23)
      (by decide +kernel)
    have := F32.encl_next (f := f) hof (by rw [hov]; norm_num) (by rw [hov]; push_cast; exact b1.le)
      (by rw [word32_lit _ (by norm_num), hnv]; push_cast
          exact b2.le.trans_eq (by norm_num))
    rw [word32_lit _ (by norm_num)] at this
    exact F32.encl_ne this (.inr ⟨hof, by rw [hov]; push_cast; exact b1⟩)
      (.inr ⟨hnf, by rw [hnv]; push_cast; exact b2.trans_eq (by norm_num)⟩)
  · obtain ⟨hpf, hpv⟩ := Mathri.F32.of_decodes (w := 0x3f7fffff) (q := 1 - 1 / 2 ^ 24)
      (by decide +kernel)
    have := F32.encl_prev (f := f) hof (by rw [hov]; norm_num) (by rw [hov]; push_cast; exact b2.le)
      (by rw [word32_lit _ (by norm_num), hpv]; push_cast
          exact (le_of_eq (by norm_num)).trans b1.le)
    rw [word32_lit _ (by norm_num)] at this
    exact F32.encl_ne this (.inr ⟨hpf, by rw [hpv]; push_cast; exact (le_of_eq (by norm_num)).trans_lt b1⟩)
      (.inr ⟨hof, by rw [hov]; push_cast; exact b2⟩)

/-- The ends near zero enclose strictly: `[1, 1]` at `±0`. -/
theorem tiny_enclX {x : Binary32} (hx : F32.Fin32 x) {f : ℝ}
    (h0 : F32.val x = 0 → f = 1)
    (hp : 0 < F32.val x → 1 < f ∧ f < 1 + 2 ^ (-23 : ℤ))
    (hn : F32.val x < 0 → 1 - 2 ^ (-24 : ℤ) < f ∧ f < 1) :
    F32.EnclX (e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 f := by
  have hE := tiny_encl hx h0 (fun h => ⟨(hp h).1.le, (hp h).2.le⟩)
    (fun h => ⟨(hn h).1.le, (hn h).2.le⟩)
  have h149 : (2 : ℝ) ^ (-149 : ℤ) < 1 / 2 := by norm_num
  have hf : 2 ^ (-149 : ℤ) < f := by
    refine lt_trans h149 ?_
    rcases lt_trichotomy (F32.val x) 0 with h | h | h
    · exact lt_trans (by norm_num) (hn h).1
    · rw [h0 h]; norm_num
    · linarith only [(hp h).1]
  refine F32.enclX_pos hE hf fun hne => ?_
  rcases lt_trichotomy (F32.val x) 0 with h | h | h
  · exact ne_near_one (.inr (hn h))
  · exfalso; apply hne
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra hz; exact (F32.val_word_sign x hx).2.2.1 hz h
    unfold e2TinyF
    rw [word_and_abs _ hw, word32_toNat x]
    simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true]
    rfl
  · exact ne_near_one (.inl (hp h))

/-- **The strict enclosure on finite inputs**, from the family's strict facts, for a positive `F`. -/
theorem e2InFG_enclX {hi lo : ℕ} {ker : Binary32 → Binary64}
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} {F B : ℝ → ℝ}
    (hHf : F32.Fin32 (ExecFloat.Binary.ofNatBits hi : Binary32))
    (hLf : F32.Fin32 (ExecFloat.Binary.ofNatBits lo : Binary32))
    (hFhi : ∀ x : Binary32, F32.Fin32 x →
      F32.val (ExecFloat.Binary.ofNatBits hi : Binary32) ≤ F32.val x →
      F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) < F (F32.val x))
    (hFlo : ∀ x : Binary32, F32.Fin32 x →
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) →
      0 < F (F32.val x) ∧ F (F32.val x) < 2 ^ (-149 : ℤ))
    (hTiny : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < 2 ^ (-24 : ℤ) →
      (F32.val x = 0 → F (F32.val x) = 1) ∧
      (0 < F32.val x → 1 < F (F32.val x) ∧ F (F32.val x) < 1 + 2 ^ (-23 : ℤ)) ∧
      (F32.val x < 0 → 1 - 2 ^ (-24 : ℤ) < F (F32.val x) ∧ F (F32.val x) < 1))
    (hMain : ∀ x : Binary32, F32.Fin32 x →
      F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) ≤ F32.val x →
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32) →
      2 ^ (-24 : ℤ) ≤ |F32.val x| →
      Fin64 (ker x) ∧ F32.Fin32 (rndF (ker x)) ∧
        F32.val (rndF (ker x)) = Model.roundAt F32.fmt (val (ker x)) ∧
        |val (ker x) - F (F32.val x)| ≤ B (F32.val x) ∧ 2 ^ (-150 : ℤ) < |val (ker x)| ∧
        2 ^ (-149 : ℤ) ≤ F (F32.val x))
    (htmd : ∀ x : Binary32, F32.Fin32 x →
      F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) ≤ F32.val x →
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32) →
      2 ^ (-24 : ℤ) ≤ |F32.val x| →
      match hard.lookup (ExecFloat.Binary.toNatBits x) with
      | some (l, h) => F32.Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
          (F (F32.val x)) ∧
          (l ≠ h → ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ F (F32.val x))
      | none => ∀ y : Binary32, F32.Fin32 y → B (F32.val x) < |F32.val y - F (F32.val x)|)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (hhard : e2InHardOK hi lo ker ex hard = true)
    (hsgn : hard.all (fun p => decide (p.2.1 < 2 ^ 31)) = true)
    (x : Binary32) (hx : F32.Fin32 x) :
    F32.EnclX (e2InFG hi lo ker ex x).1 (e2InFG hi lo ker ex x).2.1 (F (F32.val x)) := by
  by_cases h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32)
  swap
  · have : ¬ x < (ExecFloat.Binary.ofNatBits hi : Binary32) := by rwa [F32.lt_iff hx hHf]
    unfold e2InFG
    simp only [e2_finlt hx, this, ite_true, ite_false, endsW_eq]
    exact enclX_max (hFhi x hx (not_lt.1 h1))
  have h1' : x < (ExecFloat.Binary.ofNatBits hi : Binary32) := (F32.lt_iff hx hHf).2 h1
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits lo : Binary32)
  · unfold e2InFG
    simp only [e2_finlt hx, h1', (F32.lt_iff hx hLf).2 h2, ite_true, endsW_eq]
    obtain ⟨a, b⟩ := hFlo x hx h2
    exact enclX_zero a b
  have h2' : ¬ x < (ExecFloat.Binary.ofNatBits lo : Binary32) := by rwa [F32.lt_iff hx hLf]
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x33800000) (q := 1 / 2 ^ 24) (by decide +kernel)
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = ((1 / 2 ^ 24 : ℚ) : ℝ) := by norm_num
  by_cases h3 : |F32.val x| < 2 ^ (-24 : ℤ)
  · have h3' : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x33800000 : Binary32) := by
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv, ← e24]; exact h3
    unfold e2InFG
    simp only [e2_finlt hx, h1', h2', h3', ite_true, ite_false]
    obtain ⟨t0, tp, tn⟩ := hTiny x hx h3
    exact tiny_enclX hx t0 tp tn
  have h3' : ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x33800000 : Binary32) := by
    rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv, ← e24]; exact h3
  push Not at h2 h3
  have hT := htmd x hx h2 h1 h3
  obtain ⟨kf, rf, rv, kb, kz, hF⟩ := hMain x hx h2 h1 h3
  have hF0 : 0 < F (F32.val x) := lt_of_lt_of_le (by positivity) hF
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits x) with
  | some y =>
    obtain ⟨l, h⟩ := y
    simp only [hl] at hT
    have hmem := lookup_mem3 hl
    have hm := List.all_eq_true.1 hhard _ hmem
    have hs := List.all_eq_true.1 hsgn _ hmem
    simp only [decide_eq_true_eq] at hs
    simp only [Bool.and_eq_true, beq_iff_eq, ExecFloat.Binary.ofNatBits_toNatBits] at hm
    obtain ⟨e1, e2⟩ := hm
    rw [← e1, ← e2, ExecFloat.Binary.ofNatBits_toNatBits, ExecFloat.Binary.ofNatBits_toNatBits] at hT
    obtain ⟨hE, hn⟩ := hT
    have inj : ∀ a b : Binary32, ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b →
        a = b := fun a b h => by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits a, h, ExecFloat.Binary.ofNatBits_toNatBits]
    refine ⟨hE, fun hne => hn (fun heq => hne (inj _ _ heq)), fun _ _ _ => ?_,
      fun h => absurd h (not_lt.2 hF0.le)⟩
    · unfold F32.signBit; rw [e1]; simp only [decide_eq_false_iff_not]; omega
  | none =>
    rw [hl] at hT
    unfold e2InFG
    simp only [e2_finlt hx, h1', h2', h3', ite_true, ite_false]
    have ht := F32.tail_enclX kf rf rv (.inr (rv ▸ F32.rn_ne_zero kz)) kb hT
    unfold inTailF
    split_ifs
    · exact ht
    rw [e2InExF_skip]
    · exact ht
    · intro p hp he
      have := List.all_eq_true.1 hex p hp
      rw [he, word32_toNat, hl] at this
      simp at this

/-! ## The special inputs -/

theorem e2InFG_special (hi lo : ℕ) (ker : Binary32 → Binary64)
    (ex : List (BitVec 32 × BitVec 32)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (e2InFG hi lo ker ex x).1 = true ∧
        ExecFloat.Binary.isNaN (e2InFG hi lo ker ex x).2.1 = true) ∧
    e2InFG hi lo ker ex inf32 = endsW 0x7f800000#32 0x7f800000#32 ∧
    e2InFG hi lo ker ex ninf32 = endsW 0#32 0#32 := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hnf : ¬ F32.Fin32 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hlt : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x7f800000#32).toNat := by
      have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
        by_contra h; exact hnf ((F32.fin_iff_word x).2 h)
      rw [Mathri.F32.word_abs_toNat _ (hw x), hinf]; have := hw x; omega
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold e2InFG
    simp only [hlt, hne 0x7f800000#32 (by decide), hne 0xff800000#32 (by decide), ite_false]
    decide
  · unfold e2InFG inf32; simp +decide only [ite_true, ite_false]
  · unfold e2InFG ninf32; simp +decide only [ite_true, ite_false]

/-! ## Facts about the real functions -/

/-- `e^t` near zero, strictly between `1` and its binary32 neighbour on the side of `t ≠ 0`. -/
theorem exp_tiny_lt {t : ℝ} (ht : |t| < 2 ^ (-24 : ℤ)) :
    (t = 0 → Real.exp t = 1) ∧ (0 < t → 1 < Real.exp t ∧ Real.exp t < 1 + 2 ^ (-23 : ℤ)) ∧
      (t < 0 → 1 - 2 ^ (-24 : ℤ) < Real.exp t ∧ Real.exp t < 1) := by
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  have e23 : (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 := by norm_num
  rw [e24] at ht ⊢
  rw [e23]
  have ha := abs_lt.1 ht
  refine ⟨fun h => by rw [h, Real.exp_zero], fun h => ⟨Real.one_lt_exp_iff.2 h, ?_⟩,
    fun h => ⟨by linarith only [Real.add_one_le_exp t, ha.1], Real.exp_lt_one_iff.2 h⟩⟩
  have hb := Real.exp_bound_div_one_sub_of_interval' h (by linarith only [ha.2])
  have h1 : 0 < 1 - t := by linarith only [ha.2]
  refine hb.trans_le ?_
  rw [div_le_iff₀ h1]
  nlinarith [ha.2, h]

/-- The largest finite binary32 is strictly below `2^X` from `X = 128` up. -/
theorem max_lt_two_rpow {X : ℝ} (h : 128 ≤ X) :
    F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) < (2 : ℝ) ^ X := by
  obtain ⟨-, hMv⟩ := Mathri.F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) h
  rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  rw [hMv]; push_cast
  refine lt_of_lt_of_le ?_ this
  norm_num

/-- `2^X` strictly below `X = -149`. -/
theorem two_rpow_lt_m149 {X : ℝ} (h : X < -149) :
    0 < (2 : ℝ) ^ X ∧ (2 : ℝ) ^ X < 2 ^ (-149 : ℤ) := by
  refine ⟨Mathri.Real.two_rpow_pos X, ?_⟩
  have := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) h
  rwa [show (-149 : ℝ) = ((-149 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] at this

/-- `2^X` from `X = -149` up. -/
theorem two_rpow_ge_m149 {X : ℝ} (h : -149 ≤ X) : (2 : ℝ) ^ (-149 : ℤ) ≤ (2 : ℝ) ^ X := by
  have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) h
  rwa [show (-149 : ℝ) = ((-149 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] at this

/-- A value within a small relative error of `f ≥ 2^-149` is above `2^-150` in magnitude. -/
theorem gt_m150_of_rel {v f c : ℝ} (hf : 2 ^ (-149 : ℤ) ≤ f) (hb : |v - f| ≤ c * f)
    (hc : c ≤ 1 / 4) : 2 ^ (-150 : ℤ) < |v| := by
  have e : (2 : ℝ) ^ (-150 : ℤ) = 2 ^ (-149 : ℤ) / 2 := by
    rw [show (-150 : ℤ) = -149 - 1 by norm_num, zpow_sub_one₀ two_ne_zero]; ring
  have p := two_zpow_pos (-149 : ℤ)
  have hb' := (abs_le.1 hb).1
  have f0 : 0 < f := lt_of_lt_of_le p hf
  have : c * f ≤ f / 4 := by nlinarith
  rw [e]
  generalize (2 : ℝ) ^ (-149 : ℤ) = P at *
  exact lt_of_lt_of_le (by linarith only [hf, p, this, hb']) (le_abs_self v)

/-! ## `exp2f_in` -/

/-- The lower threshold of `exp2f_in`, `-149`: below it `0 < 2^x < 2^-149`, and at it `2^x = 2^-149`
takes the kernel's path. -/
def wLoI32 : Nat := 0xc3150000

theorem wLoI_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wLoI32 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wLoI32 : Binary32) = -149 := by
  have := Mathri.F32.of_decodes (w := wLoI32) (q := -149) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The interval program around the kernel of `W`. -/
def e2InFn (W : E2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, e2InIRG wHi32 wLoI32 (e2KerIR W) ex H⟩

theorem e2InFn_run (W : E2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash)
    (x : Binary32) : (e2InFn W ex name H).run x =
      ((e2InFG wHi32 wLoI32 (e2KerF W) ex x).1, (e2InFG wHi32 wLoI32 (e2KerF W) ex x).2.1) := by
  rw [Fn1I.run, show (e2InFn W ex name H).body = e2InIRG wHi32 wLoI32 (e2KerIR W) ex H from rfl,
    e2InIRG_eval wHi32 wLoI32 (e2KerIR_eval W) ex H x]

/-- The special inputs, for any shell run as `f`. -/
theorem in_special {f : Binary32 → Binary32 × Binary32} {hi lo : ℕ} {ker : Binary32 → Binary64}
    {ex : List (BitVec 32 × BitVec 32)}
    (hf : ∀ x, f x = ((e2InFG hi lo ker ex x).1, (e2InFG hi lo ker ex x).2.1)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
    f inf32 = (inf32, inf32) ∧ f ninf32 = (zero32, zero32) := by
  obtain ⟨hn, hi', hni⟩ := e2InFG_special hi lo ker ex
  refine ⟨fun x hx => by rw [hf]; exact hn x hx, ?_, ?_⟩
  · rw [hf, hi']; rfl
  · rw [hf, hni]; rfl

/-- **The strict enclosure of `2^x`**, given the strict axiom, with its inexact hard cases as
exceptions. -/
theorem e2InFn_spec {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.Exp2fInTMD hard)
    (hhard : e2InHardOK wHi32 wLoI32 (e2KerF W) ex hard = true)
    (hsgn : hard.all (fun p => decide (p.2.1 < 2 ^ 31)) = true) :
    Exp2Spec32In (e2InFn W ex name H).run := by
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := wLoI_spec
  refine ⟨fun x hx => ?_, in_special (e2InFn_run W ex name H)⟩
  rw [e2InFn_run]
  refine e2InFG_enclX (F := fun X => (2 : ℝ) ^ X) (B := Mathri.TMD.exp2fB) hHf hLf
    (fun x _ h => max_lt_two_rpow (by rw [hHv] at h; exact h))
    (fun x _ h => two_rpow_lt_m149 (by rw [hLv] at h; exact h))
    (fun x _ h => ?_) (fun x hx h2 h1 _ => ?_) (fun x hx h2 h1 h3 => ?_) hex hhard hsgn x hx
  · have hX := Mathri.Real.two_rpow_pos (F32.val x)
    simp only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have l1 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have ht : |Real.log 2 * F32.val x| < 2 ^ (-24 : ℤ) := by
      rw [abs_mul, abs_of_pos l0]
      nlinarith [abs_nonneg (F32.val x)]
    obtain ⟨t0, tp, tn⟩ := exp_tiny_lt ht
    exact ⟨fun h => t0 (by rw [h, mul_zero]), fun h => tp (mul_pos l0 h),
      fun h => tn (mul_neg_of_pos_of_neg l0 h)⟩
  · rw [hLv] at h2; rw [hHv] at h1
    have hlo : -150 < F32.val x := by linarith
    obtain ⟨kf, -⟩ := e2Ker_spec hI hx hlo h1
    obtain ⟨rf, rv, kb⟩ := e2Main hI hx hlo h1
    have hf := two_rpow_ge_m149 (X := F32.val x) h2
    exact ⟨kf, rf, rv, kb, gt_m150_of_rel hf kb (by norm_num), hf⟩
  · rw [hLv] at h2; rw [hHv] at h1
    exact htmd x hx (by linarith) h1 h3

end Mathri.Exp2
