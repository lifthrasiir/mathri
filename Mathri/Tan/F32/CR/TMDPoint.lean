/-
The single points of the binary32 `tan` TMD proof (`Mathri.LaneGeo.tfAt` and its kin): the
enclosures of `cos` and `sin` at `K·d`, `d = 2^(E-150)`, from the chain of doublings, their
negation and rotation, and the enclosure of `tan` they give (`tfTanRaw`, `tfStart`).
-/
module

public import Mathri.Tan.F32.CR.TMDLanes
public import Mathri.F32.SinEnc
public import Mathri.F32.TanReal

@[expose] public section

open Real

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed

private theorem SEncList_append {P : ℕ} : ∀ (l₁ l₂ : List SQ) (d : ℝ),
    SEncList P l₁ d → SEncList P l₂ (2 ^ l₁.length * d) → SEncList P (l₁ ++ l₂) d
  | [], _, d, _, h₂ => by simpa using h₂
  | c :: l₁, l₂, d, h₁, h₂ => by
    refine ⟨h₁.1, SEncList_append l₁ l₂ (2 * d) h₁.2 ?_⟩
    rw [List.length_cons, pow_succ, mul_assoc] at h₂
    exact h₂

/-- The enclosures of `tfChain`, at `2^i·d`. -/
theorem tfChain_enc {ch : List SQ} (hch : chainOK pow2Q (startS pow2Q) ch = true)
    (hlen : 162 ≤ ch.length) {E : ℕ} (hE1 : 115 ≤ E) (hE2 : E ≤ 254) :
    SEncList tfP1 (tfChain ch E) (2 ^ ((E : ℤ) - 150)) := by
  have hP : tfP1 ≤ pow2Q := by decide
  unfold tfChain
  refine SEncList_append _ _ _ (powList_enc hP hch 24 _ (by omega) (by push_cast; omega)) ?_
  rw [powList_length]
  have h1 := pow2C_enc hP hch (m := (E : ℤ) - 127) (by omega) (by omega)
  refine ⟨?_, trivial⟩
  have e : (2 : ℝ) ^ 24 * 2 ^ ((E : ℤ) - 150) = 2 ^ ((E : ℤ) - 127) + 2 ^ ((E : ℤ) - 127) := by
    rw [← two_mul, show (E : ℤ) - 127 = 23 + ((E : ℤ) - 150) by ring, zpow_add₀ (by norm_num),
      ← mul_assoc]
    norm_num
  rw [e]
  exact rotS_enc h1 h1

theorem tfChain_length (ch : List SQ) (E : ℕ) : (tfChain ch E).length = 25 := by
  simp [tfChain, powList_length]

/-- **The enclosures at `K·d`**, `K < 2^25`. -/
theorem tfAt_enc {cs : List SQ} {d : ℝ} (hcs : SEncList tfP1 cs d) (hl : cs.length = 25) {K : ℕ}
    (hK : K < 2 ^ 25) : SEnc tfP1 (tfAt cs K) (K * d) := by
  have h0 : SEnc tfP1 (SQ.one tfP1) 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [SQ.one, pow2_eq]
  have := rgeoS_enc cs (SQ.one tfP1) 0 d K h0 hcs (by rw [hl]; exact hK)
  simpa [tfAt] using this

/-- The enclosures at `-t`. -/
theorem neg_enc {P : ℕ} {q : SQ} {t : ℝ} (h : SEnc P q t) : SEnc P q.neg (-t) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.cos_neg]; exact h1
  · rw [Real.cos_neg]; exact h2
  · show ((-q.sHi : ℤ) : ℝ) ≤ _
    rw [Real.sin_neg]; push_cast; linarith
  · show _ ≤ ((-q.sLo : ℤ) : ℝ)
    rw [Real.sin_neg]; push_cast; linarith

/-- The enclosures at `Δ·d`, `|Δ| < 2^25`. -/
theorem tfStepQ_enc {cs : List SQ} {d : ℝ} (hcs : SEncList tfP1 cs d) (hl : cs.length = 25) {Δ : ℤ}
    (hΔ : Δ.natAbs < 2 ^ 25) : SEnc tfP1 (tfStepQ cs Δ) (Δ * d) := by
  unfold tfStepQ
  have h := tfAt_enc hcs hl hΔ
  split
  · rename_i hn
    have e : (Δ : ℝ) * d = -((Δ.natAbs : ℕ) * d) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hn)]; ring
    rw [e]; exact neg_enc h
  · rename_i hn
    have e : (Δ : ℝ) * d = (Δ.natAbs : ℕ) * d := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast not_lt.1 hn)]
    rw [e]; exact h

/-- `absEnc` of an enclosure `[lo, hi]` of `X`: `|X|` within `[a, b]`, `a > 0`, and the sign. -/
theorem absEnc_spec {lo hi : ℤ} {X : ℝ} (h1 : (lo : ℝ) ≤ X) (h2 : X ≤ hi) {a b : ℕ} {p : Bool}
    (h : absEnc lo hi = some (a, b, p)) :
    0 < a ∧ (a : ℝ) ≤ |X| ∧ |X| ≤ b ∧ (p = true → 0 < X) ∧ (p = false → X < 0) := by
  unfold absEnc at h
  split at h
  · rename_i hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hl' : (0 : ℝ) < lo := by exact_mod_cast hl
    have hX : 0 < X := lt_of_lt_of_le hl' h1
    have hh : (0 : ℤ) ≤ hi := by
      have : (0 : ℝ) < hi := lt_of_lt_of_le hX h2
      exact_mod_cast this.le
    refine ⟨by omega, ?_, ?_, fun _ => hX, fun h => absurd h (by simp)⟩
    · rw [abs_of_pos hX]
      have : ((lo.toNat : ℕ) : ℝ) = (lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hl.le
      rw [this]; exact h1
    · rw [abs_of_pos hX]
      have : ((hi.toNat : ℕ) : ℝ) = (hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hh
      rw [this]; exact h2
  · split at h
    · rename_i hl hh
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hh' : (hi : ℝ) < 0 := by exact_mod_cast hh
      have hX : X < 0 := lt_of_le_of_lt h2 hh'
      have hl0 : lo ≤ 0 := by
        have : (lo : ℝ) < 0 := lt_of_le_of_lt h1 hX
        exact_mod_cast this.le
      refine ⟨by omega, ?_, ?_, fun h => absurd h (by simp), fun _ => hX⟩
      · rw [abs_of_neg hX]
        have : (((-hi).toNat : ℕ) : ℝ) = -(hi : ℝ) := by
          rw [show ((-hi).toNat : ℝ) = (((-hi).toNat : ℤ) : ℝ) by norm_cast,
            Int.toNat_of_nonneg (by omega)]; push_cast; ring
        rw [this]; linarith
      · rw [abs_of_neg hX]
        have : (((-lo).toNat : ℕ) : ℝ) = -(lo : ℝ) := by
          rw [show ((-lo).toNat : ℝ) = (((-lo).toNat : ℤ) : ℝ) by norm_cast,
            Int.toNat_of_nonneg (by omega)]; push_cast; ring
        rw [this]; linarith
    · exact absurd h (by simp)

private theorem le_cdiv_mul (a : ℕ) {c : ℕ} (hc : 0 < c) : a ≤ (a + c - 1) / c * c := by
  have h1 := Nat.div_add_mod (a + c - 1) c
  have h2 := Nat.mod_lt (a + c - 1) hc
  rw [mul_comm]
  generalize c * ((a + c - 1) / c) = q at h1 ⊢
  omega

private theorem pos_of_pow_mul {P : ℕ} {X : ℝ} (h : 0 < 2 ^ P * X) : 0 < X :=
  pos_of_mul_pos_right h (by positivity)

private theorem neg_of_pow_mul {P : ℕ} {X : ℝ} (h : 2 ^ P * X < 0) : X < 0 := by
  by_contra hc
  exact absurd h (not_lt.2 (mul_nonneg (by positivity) (not_lt.1 hc)))

/-- **`tfTanRaw`**: `cos t ≠ 0`, `2^(P+64)·|tan t|` within `t'`, and the sign of `tan t`. -/
theorem tfTanRaw_spec {q : SQ} {t : ℝ} (hq : SEnc tfP1 q t) {pos : Bool} {tt : ℕ × ℕ}
    (h : tfTanRaw q = some (pos, tt)) :
    cos t ≠ 0 ∧ (tt.1 : ℝ) ≤ 2 ^ (tfP + 64) * |tan t| ∧ 2 ^ (tfP + 64) * |tan t| ≤ tt.2 ∧
      (pos = true → 0 < tan t) ∧ (pos = false → tan t < 0) := by
  unfold tfTanRaw at h
  generalize tfP + 64 = Z at h ⊢
  generalize tfP1 = P1 at hq
  obtain ⟨h1, h2, h3, h4⟩ := hq
  split at h
  · rename_i c1 c2 cp s1 s2 sp hc hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hc0, hc1, hc2, hcp, hcn⟩ := absEnc_spec h1 h2 hc
    obtain ⟨hs0, hs1, hs2, hsp, hsn⟩ := absEnc_spec h3 h4 hs
    have hP : (0 : ℝ) < 2 ^ P1 := by positivity
    have hc0' : (0 : ℝ) < c1 := by exact_mod_cast hc0
    have hcos : 0 < |cos t| := by
      have : (0 : ℝ) < |2 ^ P1 * cos t| := lt_of_lt_of_le hc0' hc1
      rw [abs_mul, abs_of_pos hP] at this
      exact pos_of_mul_pos_right this hP.le
    have hcos' : cos t ≠ 0 := abs_pos.1 hcos
    have et : |tan t| = (|2 ^ P1 * sin t|) / |2 ^ P1 * cos t| := by
      rw [tan_eq_sin_div_cos, abs_div, abs_mul, abs_mul, abs_of_pos hP]
      field_simp
    have hZ : (0 : ℝ) < 2 ^ Z := by positivity
    refine ⟨hcos', ?_, ?_, ?_, ?_⟩
    · -- ⌊s1·2^Z / c2⌋ ≤ 2^Z·|tan t|
      have hc2' : (0 : ℝ) < c2 := lt_of_lt_of_le hc0' (hc1.trans hc2)
      calc ((s1 * 2 ^ Z / c2 : ℕ) : ℝ) ≤ (s1 * 2 ^ Z : ℕ) / (c2 : ℝ) :=
            Nat.cast_div_le
        _ = 2 ^ Z * (s1 / c2) := by push_cast; ring
        _ ≤ 2 ^ Z * |tan t| := by
          refine mul_le_mul_of_nonneg_left ?_ hZ.le
          rw [et]
          exact div_le_div₀ (abs_nonneg _) hs1 (lt_of_lt_of_le hc0' hc1) hc2
    · -- 2^Z·|tan t| ≤ ⌈s2·2^Z / c1⌉
      have : 2 ^ Z * |tan t| ≤ (s2 * 2 ^ Z : ℕ) / (c1 : ℝ) := by
        rw [et, mul_div_assoc']; push_cast
        rw [mul_comm (s2 : ℝ)]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hs2 hZ.le) hc0' hc1
      refine this.trans ?_
      rw [div_le_iff₀ hc0']
      exact_mod_cast le_cdiv_mul _ hc0
    · intro hp
      simp only [beq_iff_eq] at hp
      rw [tan_eq_sin_div_cos]
      cases cp
      · exact div_pos_of_neg_of_neg (neg_of_pow_mul (hsn (by rw [← hp]))) (neg_of_pow_mul (hcn rfl))
      · exact div_pos (pos_of_pow_mul (hsp (by rw [← hp]))) (pos_of_pow_mul (hcp rfl))
    · intro hp
      simp only [beq_eq_false_iff_ne, ne_eq] at hp
      rw [tan_eq_sin_div_cos]
      cases cp <;> cases sp
      · exact absurd rfl hp
      · exact div_neg_of_pos_of_neg (pos_of_pow_mul (hsp rfl)) (neg_of_pow_mul (hcn rfl))
      · exact div_neg_of_neg_of_pos (neg_of_pow_mul (hsn rfl)) (pos_of_pow_mul (hcp rfl))
      · exact absurd rfl hp
  · exact absurd h (by simp)

/-- **`tfStart`**: `tan y > 0`, and `t` encloses `2^(P + 150 - Eo)·tan y`, from `2^(P-1)`. -/
theorem tfStart_spec {q : SQ} {y : ℝ} (hq : SEnc tfP1 q y) {Eo : ℕ} {tt : ℕ × ℕ}
    (h : tfStart q = some (Eo, tt)) :
    0 < tan y ∧ 86 ≤ Eo ∧ 2 ^ (tfP - 1) ≤ tt.1 ∧
      (tt.1 : ℝ) ≤ 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * tan y) ∧
      2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * tan y) ≤ tt.2 := by
  unfold tfStart at h
  split at h
  · rename_i pos r hr
    obtain ⟨-, r1, r2, hp, -⟩ := tfTanRaw_spec hq hr
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      obtain ⟨hpos, hge⟩ := hc
      have hT := hp hpos
      rw [abs_of_pos hT] at r1 r2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hP1 : 1 ≤ tfP := by decide
      generalize tfP = P at *
      generalize hk : Nat.log2 r.1 + 1 - P = k
      have hr0 : r.1 ≠ 0 := by have := Nat.two_pow_pos (P - 1); omega
      have hl1 := Nat.log2_self_le hr0
      have hl2 := Nat.lt_log2_self (n := r.1)
      have hPl : P - 1 ≤ Nat.log2 r.1 := by
        by_contra hc
        have : 2 ^ (Nat.log2 r.1 + 1) ≤ 2 ^ (P - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hkP : Nat.log2 r.1 = k + (P - 1) := by omega
      refine ⟨hT, by omega, ?_, ?_, ?_⟩
      · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add]
        rw [hkP] at hl1; rwa [Nat.add_comm]
      · have e : (2 : ℝ) ^ P * (2 ^ ((150 : ℤ) - (86 + k : ℕ)) * tan y) =
            2 ^ (P + 64) * tan y / 2 ^ k := by
          rw [show (150 : ℤ) - (86 + k : ℕ) = 64 - k by push_cast; ring, zpow_sub₀ (by norm_num)]
          rw [pow_add, zpow_natCast]; field_simp
        rw [e, le_div_iff₀ (by positivity)]
        calc ((r.1 / 2 ^ k : ℕ) : ℝ) * 2 ^ k ≤ r.1 := by
              exact_mod_cast Nat.div_mul_le_self _ _
          _ ≤ _ := r1
      · have e : (2 : ℝ) ^ P * (2 ^ ((150 : ℤ) - (86 + k : ℕ)) * tan y) =
            2 ^ (P + 64) * tan y / 2 ^ k := by
          rw [show (150 : ℤ) - (86 + k : ℕ) = 64 - k by push_cast; ring, zpow_sub₀ (by norm_num)]
          rw [pow_add, zpow_natCast]; field_simp
        rw [e, div_le_iff₀ (by positivity)]
        refine r2.trans ?_
        exact_mod_cast le_cdiv_mul r.2 (Nat.two_pow_pos k)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ## The series at a point -/

private theorem tfQs_eq : ∀ n ≤ 17, tfQs.getD n [] = Mathri.Real.tanQ n := by decide

/-- `tfView` is `tnview` of `tan`, for at most 16 powers. -/
private theorem tfView_eq {S G Dn ul uh tLo tHi : ℕ} (hD : Dn ≤ 16) :
    tfView S G Dn ul uh tLo tHi = tnview S G Dn ul uh tLo tHi false := by
  unfold tfView tnview
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hm : ∀ i ∈ List.range Dn, tfQs.getD (i + 1) [] = Mathri.Real.tanQ (i + 1) := fun i hi =>
    tfQs_eq _ (by rw [List.mem_range] at hi; omega)
  rw [tfQs_eq (Dn + 1) (by omega)]
  congr 2
  · exact List.map_congr_left fun i hi => by rw [hm i hi]
  · exact List.map_congr_left fun i hi => by rw [hm i hi]

theorem tfAtV_eq {C : TCfg} {G : TnCfg} (hl : G.lin = false) (hD : G.Dn ≤ 16) (t : ℕ × ℕ) :
    tfAtV C G t = tnAt C G t := by
  unfold tfAtV tnAt
  rw [tfView_eq hD, hl]

/-- **`tfTanAt`** encloses `2^(P+64)·tan(u/2^GX)`, `u ≤ 2^GX`. -/
private theorem tfTanAt_spec {u : ℕ} (hu : u ≤ 2 ^ tfGX) :
    ((tfTanAt u).1 : ℝ) ≤ 2 ^ (tfP + 64) * tan (u / 2 ^ tfGX) ∧
      2 ^ (tfP + 64) * tan (u / 2 ^ tfGX) ≤ (tfTanAt u).2 := by
  set C := tfC 0 86 14
  set G : TnCfg := ⟨0, 14, u, u, tfGX, 0, false⟩
  have hc : tncfgOK C G = true := by
    have : tncfgOK C G = tncfgOK (tfC 0 86 14) ⟨0, 14, 0, 0, tfGX, 0, false⟩ := rfl
    rw [this]; decide
  have ht : TnEnc C G 0 (0, 0) := by
    refine ⟨le_rfl, fun _ => by positivity, ?_, ?_⟩ <;> simp [fTn]
  have hU : UEnc G (u / 2 ^ tfGX) := ⟨le_rfl, le_rfl⟩
  have hok : tnOK C G (0, 0) = true := by
    simp only [tnOK, Bool.false_or, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, G]
    exact ⟨hu, by simp⟩
  have h := step_tn hc ht hU hok
  rw [zero_add] at h
  obtain ⟨-, -, h1, h2⟩ := h
  have hs : sigTn C G = 2 ^ 64 := by
    simp only [sigTn, C, G, tfC]; norm_num
  have e : tfTanAt u = stepA C.D (tnAt C G (0, 0)) := by
    unfold tfTanAt; rw [tfAtV_eq rfl (by show 14 ≤ 16; decide)]; rfl
  have eP : C.P = tfP := rfl
  have el : G.lin = false := rfl
  simp only [fTn, el, Bool.false_eq_true, ↓reduceIte, hs, eP] at h1 h2
  rw [e, pow_add]
  exact ⟨by linarith, by linarith⟩

/-- **`tfDelta`**: `m·d = δ + k·π` with `dl/2^GX < δ < dh/2^GX ≤ 1/64`. -/
theorem tfDelta_spec {cs : List SQ} {d : ℝ} (hcs : SEncList tfP1 cs d) (hl : cs.length = 25)
    {m : ℤ} {dl dh : ℕ} (h : tfDelta cs m dl dh = true) :
    ∃ δ : ℝ, ∃ k : ℤ, (dl : ℝ) / 2 ^ tfGX < δ ∧ δ < dh / 2 ^ tfGX ∧ (dh : ℝ) / 2 ^ tfGX ≤ 1 / 64 ∧
      (m : ℝ) * d = δ + k * π := by
  unfold tfDelta at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨hm, h⟩ := h
  have hq := tfStepQ_enc hcs hl hm
  split at h
  · rename_i pos t hr
    obtain ⟨hcos, r1, r2, hp, -⟩ := tfTanRaw_spec hq hr
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨hpos, hdl⟩, hdd⟩, hdh⟩, hlo⟩, hhi⟩ := h
    have hT := hp hpos
    rw [abs_of_pos hT] at r1 r2
    have hdh1 : dh ≤ 2 ^ tfGX := le_trans hdh (Nat.div_le_self _ _)
    have hdl1 : dl ≤ 2 ^ tfGX := hdd.trans hdh1
    have hdd' : (dl : ℝ) ≤ dh := by exact_mod_cast hdd
    obtain ⟨a1, -⟩ := tfTanAt_spec (u := dh) hdh1
    obtain ⟨-, b2⟩ := tfTanAt_spec (u := dl) hdl1
    have hlo' : ((tfTanAt dl).2 : ℝ) < t.1 := by exact_mod_cast hlo
    have hhi' : (t.2 : ℝ) < (tfTanAt dh).1 := by exact_mod_cast hhi
    have hdh2 : (dh : ℝ) ≤ ((2 ^ tfGX / 64 : ℕ) : ℝ) := by exact_mod_cast hdh
    clear hlo hhi hp hr hq hdh
    generalize tfP + 64 = Z at *
    generalize tfGX = GX at *
    have hGX : (0 : ℝ) < 2 ^ GX := by positivity
    have hdh' : (dh : ℝ) / 2 ^ GX ≤ 1 / 64 := by
      rw [div_le_iff₀ hGX]
      refine hdh2.trans ?_
      have := Nat.cast_div_le (α := ℝ) (m := 2 ^ GX) (n := 64)
      push_cast at this ⊢; linarith
    have hZ : (0 : ℝ) < 2 ^ Z := by positivity
    -- tan(dl') < tan(m d) < tan(dh')
    have l1 : tan ((dl : ℝ) / 2 ^ GX) < tan ((m : ℝ) * d) := by
      have : (2 : ℝ) ^ Z * tan (dl / 2 ^ GX) < 2 ^ Z * tan (m * d) := by
        linarith
      exact lt_of_mul_lt_mul_left this hZ.le
    have l2 : tan ((m : ℝ) * d) < tan ((dh : ℝ) / 2 ^ GX) := by
      have : (2 : ℝ) ^ Z * tan (m * d) < 2 ^ Z * tan (dh / 2 ^ GX) := by
        linarith
      exact lt_of_mul_lt_mul_left this hZ.le
    have hpi : (1 : ℝ) / 64 < π / 2 := by linarith [pi_gt_three]
    have hdl0 : (0 : ℝ) ≤ dl / 2 ^ GX := by positivity
    have hdh0 : (0 : ℝ) ≤ dh / 2 ^ GX := by positivity
    have hdlπ : (dl : ℝ) / 2 ^ GX < π / 2 := by
      have : (dl : ℝ) / 2 ^ GX ≤ dh / 2 ^ GX := by gcongr
      linarith
    have hdhπ : (dh : ℝ) / 2 ^ GX < π / 2 := by linarith
    obtain ⟨δ, hδ1, hδ2, hδ⟩ : ∃ δ, -(π / 2) < δ ∧ δ < π / 2 ∧ tan δ = tan ((m : ℝ) * d) :=
      ⟨_, neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _, tan_arctan _⟩
    have hcδ : cos δ ≠ 0 := (cos_pos_of_mem_Ioo ⟨hδ1, hδ2⟩).ne'
    have hs : sin ((m : ℝ) * d - δ) = 0 := by
      rw [sin_sub, show sin ((m : ℝ) * d) = tan ((m : ℝ) * d) * cos ((m : ℝ) * d) by
          rw [tan_eq_sin_div_cos]; field_simp,
        show sin δ = tan δ * cos δ by rw [tan_eq_sin_div_cos]; field_simp, hδ]
      ring
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hs
    refine ⟨δ, k, ?_, ?_, hdh', by linarith⟩
    · rw [← hδ] at l1
      exact (strictMonoOn_tan.lt_iff_lt ⟨by linarith, hdlπ⟩ ⟨hδ1, hδ2⟩).1 l1
    · rw [← hδ] at l2
      exact (strictMonoOn_tan.lt_iff_lt ⟨hδ1, hδ2⟩ ⟨by linarith, hdhπ⟩).1 l2
  · exact absurd h (by simp)

end Mathri.F32
