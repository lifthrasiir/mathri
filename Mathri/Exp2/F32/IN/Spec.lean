/-
The interval shell `e2InFG` against an enclosure of a positive function `F`, given what the family
proves about its kernel and range (`e2InFG_encl`), and at the special inputs (`e2InFG_special`).

* From `hi` up `F ≥` the largest finite binary32, so `[largest finite, +∞]` encloses it.
* Below `lo`, `0 ≤ F ≤ 2^-149`: `[+0, 2^-149]`.
* Below `2^-24` in magnitude `F` lies between `1` and its neighbour on the side of `x`.
* Elsewhere the kernel's value `v` is within `B` of `F`, `RN(v)` is a finite nonzero binary32, and
  the punctured table-maker's dilemma either lists the ends (the exceptions, checked by running the
  program, `e2InHardOK`) or leaves no binary32 but `F` within `B` of `F`: then `Mathri.F32.tail_encl`.
-/
import Mathri.Exp2.F32.IN.Fn
import Mathri.Exp2.F32.Spec
import Mathri.Exp2.F32.IN.TMD

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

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
  obtain ⟨hMf, hMv⟩ := Mathri.Sin.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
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
  obtain ⟨hf, hv⟩ := Mathri.Sin.of_decodes (w := 1) (q := 1 / 2 ^ 149) (by decide +kernel)
  obtain ⟨hzf, hzv⟩ := Mathri.Sin.of_decodes (w := 0) (q := 0) (by decide +kernel)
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
  obtain ⟨hof, hov⟩ := Mathri.Sin.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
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
    obtain ⟨hnf, hnv⟩ := Mathri.Sin.of_decodes (w := 0x3f800001) (q := 1 + 1 / 2 ^ 23)
      (by decide +kernel)
    have := F32.encl_next (f := f) hof (by rw [hov]; norm_num) (by rw [hov]; push_cast; exact b1)
      (by rw [word32_lit _ (by norm_num), hnv]; push_cast
          exact b2.trans_eq (by norm_num))
    rwa [word32_lit _ (by norm_num)] at this
  · have hs' : ¬ ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_false]
    obtain ⟨b1, b2⟩ := hn (lt_of_le_of_ne (s2 (by omega)) (s3 hz))
    obtain ⟨hpf, hpv⟩ := Mathri.Sin.of_decodes (w := 0x3f7fffff) (q := 1 - 1 / 2 ^ 24)
      (by decide +kernel)
    have := F32.encl_prev (f := f) hof (by rw [hov]; norm_num) (by rw [hov]; push_cast; exact b2)
      (by rw [word32_lit _ (by norm_num), hpv]; push_cast
          exact (le_of_eq (by norm_num)).trans b1)
    rwa [word32_lit _ (by norm_num)] at this

/-! ## The exceptions -/

theorem e2InExF_skip (l : List (BitVec 32 × BitVec 32)) (ux : BitVec 32) (d : Ends32)
    (h : ∀ p ∈ l, p.1 ≠ ux) : e2InExF l ux d = d := by
  have hw : exWordF l ux = exNone := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨w, y⟩ := p
      have : ¬ (ux ^^^ w).toNat < (1#32).toNat := by
        intro hlt
        have h0 : ux ^^^ w = 0#32 := BitVec.eq_of_toNat_eq (by simp at hlt ⊢; omega)
        have : ux = w := by
          have := congrArg (· ^^^ w) h0
          simpa [BitVec.xor_assoc] using this
        exact h (w, y) (by simp) this.symm
      simp only [exWordF, this, ite_false]
      exact ih (fun p hp => h p (by simp [hp]))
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

/-- **The enclosure on finite inputs**, from the family's facts. -/
theorem e2InFG_encl {hi lo : ℕ} {ker : Binary32 → Binary64}
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} {F B : ℝ → ℝ}
    (hHf : F32.Fin32 (ExecFloat.Binary.ofNatBits hi : Binary32))
    (hLf : F32.Fin32 (ExecFloat.Binary.ofNatBits lo : Binary32))
    (hFhi : ∀ x : Binary32, F32.Fin32 x →
      F32.val (ExecFloat.Binary.ofNatBits hi : Binary32) ≤ F32.val x →
      F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) ≤ F (F32.val x))
    (hFlo : ∀ x : Binary32, F32.Fin32 x →
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) →
      0 ≤ F (F32.val x) ∧ F (F32.val x) ≤ 2 ^ (-149 : ℤ))
    (hTiny : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < 2 ^ (-24 : ℤ) →
      (F32.val x = 0 → F (F32.val x) = 1) ∧
      (0 < F32.val x → 1 ≤ F (F32.val x) ∧ F (F32.val x) ≤ 1 + 2 ^ (-23 : ℤ)) ∧
      (F32.val x < 0 → 1 - 2 ^ (-24 : ℤ) ≤ F (F32.val x) ∧ F (F32.val x) ≤ 1))
    (hMain : ∀ x : Binary32, F32.Fin32 x →
      F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) ≤ F32.val x →
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32) →
      2 ^ (-24 : ℤ) ≤ |F32.val x| →
      Fin64 (ker x) ∧ F32.Fin32 (rndF (ker x)) ∧
        F32.val (rndF (ker x)) = Model.roundAt F32.fmt (val (ker x)) ∧
        |val (ker x) - F (F32.val x)| ≤ B (F32.val x) ∧ 2 ^ (-150 : ℤ) < |val (ker x)|)
    (htmd : ∀ x : Binary32, F32.Fin32 x →
      F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) ≤ F32.val x →
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32) →
      2 ^ (-24 : ℤ) ≤ |F32.val x| →
      match hard.lookup (ExecFloat.Binary.toNatBits x) with
      | some (l, h) => F32.Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
          (F (F32.val x))
      | none => ∀ y : Binary32, F32.Fin32 y → |F32.val y - F (F32.val x)| ≤ B (F32.val x) →
          F32.val y = F (F32.val x))
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (hhard : e2InHardOK hi lo ker ex hard = true)
    (x : Binary32) (hx : F32.Fin32 x) :
    F32.Encl (e2InFG hi lo ker ex x).1 (e2InFG hi lo ker ex x).2.1 (F (F32.val x)) := by
  by_cases h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32)
  swap
  · have : ¬ x < (ExecFloat.Binary.ofNatBits hi : Binary32) := by rwa [F32.lt_iff hx hHf]
    unfold e2InFG
    simp only [e2_finlt hx, this, ite_true, ite_false, endsW_eq]
    exact encl_max (hFhi x hx (not_lt.1 h1))
  have h1' : x < (ExecFloat.Binary.ofNatBits hi : Binary32) := (F32.lt_iff hx hHf).2 h1
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits lo : Binary32)
  · unfold e2InFG
    simp only [e2_finlt hx, h1', (F32.lt_iff hx hLf).2 h2, ite_true, endsW_eq]
    obtain ⟨a, b⟩ := hFlo x hx h2
    exact encl_zero a b
  have h2' : ¬ x < (ExecFloat.Binary.ofNatBits lo : Binary32) := by rwa [F32.lt_iff hx hLf]
  obtain ⟨htf, htv⟩ := Mathri.Sin.of_decodes (w := 0x33800000) (q := 1 / 2 ^ 24) (by decide +kernel)
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = ((1 / 2 ^ 24 : ℚ) : ℝ) := by norm_num
  by_cases h3 : |F32.val x| < 2 ^ (-24 : ℤ)
  · have h3' : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x33800000 : Binary32) := by
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv, ← e24]; exact h3
    unfold e2InFG
    simp only [e2_finlt hx, h1', h2', h3', ite_true, ite_false]
    obtain ⟨t0, tp, tn⟩ := hTiny x hx h3
    exact tiny_encl hx t0 tp tn
  have h3' : ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x33800000 : Binary32) := by
    rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv, ← e24]; exact h3
  push Not at h2 h3
  have hT := htmd x hx h2 h1 h3
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits x) with
  | some y =>
    obtain ⟨l, h⟩ := y
    simp only [hl] at hT
    have hm := List.all_eq_true.1 hhard _ (lookup_mem3 hl)
    simp only [Bool.and_eq_true, beq_iff_eq, ExecFloat.Binary.ofNatBits_toNatBits] at hm
    obtain ⟨e1, e2⟩ := hm
    rw [← e1, ← e2, ExecFloat.Binary.ofNatBits_toNatBits, ExecFloat.Binary.ofNatBits_toNatBits] at hT
    exact hT
  | none =>
    rw [hl] at hT
    unfold e2InFG
    simp only [e2_finlt hx, h1', h2', h3', ite_true, ite_false]
    obtain ⟨kf, rf, rv, kb, kz⟩ := hMain x hx h2 h1 h3
    have ht := F32.tail_encl kf rf rv (.inr (rv ▸ F32.rn_ne_zero kz)) kb hT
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
      rw [Mathri.Sin.word_abs_toNat _ (hw x), hinf]; have := hw x; omega
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ c).toNat < (1#32).toNat := by
      intro c hc hlt'
      have h0 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ c = 0#32 :=
        BitVec.eq_of_toNat_eq (by simp at hlt' ⊢; omega)
      have hxc : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
        have := congrArg (· ^^^ c) h0
        simpa [BitVec.xor_assoc] using this
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold e2InFG
    simp only [hlt, hne 0x7f800000#32 (by decide), hne 0xff800000#32 (by decide), ite_false]
    decide
  · unfold e2InFG inf32; simp +decide only [ite_true, ite_false]
  · unfold e2InFG ninf32; simp +decide only [ite_true, ite_false]

/-! ## Facts about the real functions -/

/-- `e^t` near zero: between `1` and its binary32 neighbour on the side of `t`. -/
theorem exp_tiny {t : ℝ} (ht : |t| < 2 ^ (-24 : ℤ)) :
    (t = 0 → Real.exp t = 1) ∧ (0 < t → 1 ≤ Real.exp t ∧ Real.exp t ≤ 1 + 2 ^ (-23 : ℤ)) ∧
      (t < 0 → 1 - 2 ^ (-24 : ℤ) ≤ Real.exp t ∧ Real.exp t ≤ 1) := by
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  have e23 : (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 := by norm_num
  rw [e24] at ht ⊢
  rw [e23]
  have ha := abs_lt.1 ht
  refine ⟨fun h => by rw [h, Real.exp_zero], fun h => ⟨(Real.one_lt_exp_iff.2 h).le, ?_⟩,
    fun h => ⟨by linarith only [Real.add_one_le_exp t, ha.1], (Real.exp_lt_one_iff.2 h).le⟩⟩
  have hb := Real.exp_bound_div_one_sub_of_interval' h (by linarith only [ha.2])
  have h1 : 0 < 1 - t := by linarith only [ha.2]
  refine hb.le.trans ?_
  rw [div_le_iff₀ h1]
  nlinarith [ha.2, h]

/-- The largest finite binary32 is below `2^X` from `X = 128` up. -/
theorem max_le_two_rpow {X : ℝ} (h : 128 ≤ X) :
    F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) ≤ (2 : ℝ) ^ X := by
  obtain ⟨-, hMv⟩ := Mathri.Sin.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) h
  rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  rw [hMv]; push_cast
  refine le_trans ?_ this
  norm_num

/-- `2^X` from `X = -149` down. -/
theorem two_rpow_le_m149 {X : ℝ} (h : X ≤ -149) :
    0 ≤ (2 : ℝ) ^ X ∧ (2 : ℝ) ^ X ≤ 2 ^ (-149 : ℤ) := by
  refine ⟨(Mathri.Real.two_rpow_pos X).le, ?_⟩
  have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) h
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

/-- The lower threshold of `exp2f_in`, `-149 + 2^-16`: below it, `x ≤ -149`. -/
def wLoI32 : Nat := 0xc314ffff

theorem wLoI_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wLoI32 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wLoI32 : Binary32) = -9764863 / 65536 := by
  have := Mathri.Sin.of_decodes (w := wLoI32) (q := -9764863 / 65536) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- A binary32 below `-149 + 2^-16` is at most `-149`. -/
theorem f32_le_m149 {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x < -9764863 / 65536) :
    F32.val x ≤ -149 := by
  have h7 : (2 : ℝ) ^ (7 : ℤ) ≤ |F32.val x| := by
    rw [abs_of_neg (by linarith)]; norm_num; linarith
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 7 h7
  rw [hn] at h ⊢
  have e : (2 : ℝ) ^ ((7 : ℤ) - 23) = 1 / 65536 := by norm_num
  rw [e] at h ⊢
  have : (n : ℝ) < -9764863 := by linarith
  have : (n : ℝ) ≤ -9764864 := by
    have : n < -9764863 := by exact_mod_cast this
    have : n ≤ -9764864 := by omega
    exact_mod_cast this
  linarith

/-- The interval program around the kernel of `W`. -/
def e2InFn (W : E2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String) : Fn1I :=
  ⟨name, e2InIRG wHi32 wLoI32 (e2KerIR W) ex⟩

theorem e2InFn_run (W : E2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (x : Binary32) : (e2InFn W ex name).run x =
      ((e2InFG wHi32 wLoI32 (e2KerF W) ex x).1, (e2InFG wHi32 wLoI32 (e2KerF W) ex x).2.1) := by
  rw [Fn1I.run, show (e2InFn W ex name).body = e2InIRG wHi32 wLoI32 (e2KerIR W) ex from rfl,
    e2InIRG_eval wHi32 wLoI32 (e2KerIR_eval W) ex x]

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

/-- **The enclosure of `2^x`**, given the punctured axiom, with its hard cases as exceptions. -/
theorem e2InFn_spec {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {hard : List (ℕ × ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.Exp2fInTMD hard)
    (hhard : e2InHardOK wHi32 wLoI32 (e2KerF W) ex hard = true) :
    Exp2Spec32In (e2InFn W ex name).run := by
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := wLoI_spec
  refine ⟨fun x hx => ?_, in_special (e2InFn_run W ex name)⟩
  rw [e2InFn_run]
  refine e2InFG_encl (F := fun X => (2 : ℝ) ^ X) (B := Mathri.TMD.exp2fB) hHf hLf
    (fun x _ h => max_le_two_rpow (by rw [hHv] at h; exact h))
    (fun x hx h => two_rpow_le_m149 (f32_le_m149 hx (by rw [hLv] at h; exact h)))
    (fun x _ h => ?_) (fun x hx h2 h1 _ => ?_) (fun x hx h2 h1 h3 => ?_) hex hhard x hx
  · have hX := Mathri.Real.two_rpow_pos (F32.val x)
    simp only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have l1 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have ht : |Real.log 2 * F32.val x| < 2 ^ (-24 : ℤ) := by
      rw [abs_mul, abs_of_pos l0]
      nlinarith [abs_nonneg (F32.val x)]
    obtain ⟨t0, tp, tn⟩ := exp_tiny ht
    exact ⟨fun h => t0 (by rw [h, mul_zero]), fun h => tp (mul_pos l0 h),
      fun h => tn (mul_neg_of_pos_of_neg l0 h)⟩
  · rw [hLv] at h2; rw [hHv] at h1
    have hlo : -150 < F32.val x := by linarith
    obtain ⟨kf, -⟩ := e2Ker_spec hI hx hlo h1
    obtain ⟨rf, rv, kb⟩ := e2Main hI hx hlo h1
    refine ⟨kf, rf, rv, kb, gt_m150_of_rel (two_rpow_ge_m149 (by linarith)) kb ?_⟩
    norm_num
  · rw [hLv] at h2; rw [hHv] at h1
    exact htmd x hx (by linarith) h1 h3

end Mathri.Exp2
