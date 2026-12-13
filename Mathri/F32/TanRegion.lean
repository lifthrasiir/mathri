/-
What a passing region of `Mathri.LaneGeo.checkTn` says about real numbers: lane `J` stands for
`F = f(c0 + J·d)/2^e0`, `f = tan` or the identity, from an enclosure of `f(c0)` and one of
`U = 2^L·d`.

* `RegionTn.enc`: the lanes enclose `2^P·F/2^(E-150)`.
* `RegionTn.good`, `RegionTn.round`, `RegionTn.far`: what they say about `RN(F ± b)`, about a hard
  case, and about the binary32 numbers near `F` (a region of points).
-/
module

public import Mathri.F32.TanReal

@[expose] public section

namespace Mathri.LaneGeo

open Mathri.F32 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  FloatLib.Numerics.Packed

private theorem checkTn_facts {C : TCfg} {G : TnCfg} {exc : List (ℕ × ℕ)} {b0 nb : ℕ} {t0 tEnd : ℕ × ℕ}
    (h : checkTn C G exc b0 nb t0 tEnd = true) :
    tncfgOK C G = true ∧ blocksTn C G (aRows C.W C.P G.L G.Dn) exc tEnd nb b0 t0 = true := by
  simpa [checkTn] using h

/-- The parts of a region follow each other. -/
private theorem RegionTn.cover_facts {R : RegionTn} (h : R.covers = true) :
    0 < R.parts.length ∧ (R.parts.getD 0 (0, 0, (0, 0))).1 = 0 ∧
      ∀ i < R.parts.length,
        (i + 1 < R.parts.length → (R.parts.getD (i + 1) (0, 0, (0, 0))).1 =
          (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1) ∧
        (¬ i + 1 < R.parts.length →
          (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 = R.nb) := by
  simp only [RegionTn.covers, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨Nat.pos_of_ne_zero h1, h2, fun i hi => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · have := h3 i hi; simpa [hn] using this
  · have := h3 i hi; simpa [hn] using this

theorem RegionTn.cfg {R : RegionTn} (h : R.OK) : tncfgOK R.C R.G = true :=
  (checkTn_facts (h.parts 0 (RegionTn.cover_facts h.cover).1)).1

private theorem RegionTn.P26 {R : RegionTn} (h : R.OK) : 26 ≤ R.C.P :=
  (cfgOK_facts (tncfgOK_facts (RegionTn.cfg h)).1).1

section Region

variable {R : RegionTn} {c0 d : ℝ}

/-- The block `b` of a region starts at `c0 + b·U`. -/
local notation "U" => 2 ^ R.G.L * d

/-- The enclosure at the start of every part, and at the end. -/
private theorem RegionTn.part_enc (h : R.OK) (hU : UEnc R.G U)
    (h0 : TnEnc R.C R.G c0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) :
    ∀ i < R.parts.length,
      TnEnc R.C R.G (c0 + (R.parts.getD i (0, 0, (0, 0))).1 * U) (R.parts.getD i (0, 0, (0, 0))).2.2 ∧
      TnEnc R.C R.G (c0 + ((R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 : ℕ) * U)
        (R.target i) := by
  obtain ⟨hlen, hz, hnext⟩ := RegionTn.cover_facts h.cover
  have hA := RegionTn.cfg h
  have step : ∀ i < R.parts.length,
      TnEnc R.C R.G (c0 + (R.parts.getD i (0, 0, (0, 0))).1 * U) (R.parts.getD i (0, 0, (0, 0))).2.2 →
      TnEnc R.C R.G (c0 + ((R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 : ℕ) * U)
        (R.target i) := fun i hi ht => by
    have := (blocksTn_spec hA hU _ _ _ _ (checkTn_facts (h.parts i hi)).2 ht).2
    rw [show c0 + ((R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 : ℕ) * U =
      c0 + ((R.parts.getD i (0, 0, (0, 0))).1 : ℕ) * U + ((R.parts.getD i (0, 0, (0, 0))).2.1 : ℕ) * U by
      push_cast; ring]
    exact this
  intro i hi
  induction i with
  | zero =>
    have h0' : TnEnc R.C R.G (c0 + (R.parts.getD 0 (0, 0, (0, 0))).1 * U)
        (R.parts.getD 0 (0, 0, (0, 0))).2.2 := by
      rw [hz]; simpa using h0
    exact ⟨h0', step 0 hi h0'⟩
  | succ i ih =>
    obtain ⟨-, hend⟩ := ih (by omega)
    have hb := (hnext i (by omega)).1 hi
    have ht : R.target i = (R.parts.getD (i + 1) (0, 0, (0, 0))).2.2 := by
      unfold RegionTn.target; simp only [hi, ↓reduceIte]
    rw [ht, ← hb] at hend
    exact ⟨hend, step (i + 1) hi hend⟩

/-- Every block below `nb` is in a part. -/
private theorem RegionTn.exists_part (h : R.covers = true) {b : ℕ} (hb : b < R.nb) :
    ∃ i < R.parts.length, (R.parts.getD i (0, 0, (0, 0))).1 ≤ b ∧
      b < (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 := by
  obtain ⟨hlen, hz, hnext⟩ := RegionTn.cover_facts h
  have key : ∀ e i, i + e + 1 = R.parts.length → (R.parts.getD i (0, 0, (0, 0))).1 ≤ b →
      ∃ i < R.parts.length, (R.parts.getD i (0, 0, (0, 0))).1 ≤ b ∧
        b < (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 := by
    intro e
    induction e with
    | zero =>
      intro i hi hs
      refine ⟨i, by omega, hs, ?_⟩
      rw [(hnext i (by omega)).2 (by omega)]; exact hb
    | succ e ih =>
      intro i hi hs
      by_cases hlt : b < (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1
      · exact ⟨i, by omega, hs, hlt⟩
      · exact ih (i + 1) (by omega) (by rw [(hnext i (by omega)).1 (by omega)]; omega)
  exact key (R.parts.length - 1) 0 (by omega) (by rw [hz]; exact Nat.zero_le _)

/-- The enclosure `tAt` of block `b`, from the part that holds it. -/
private theorem RegionTn.tAt_spec (h : R.OK) {b : ℕ} (hb : b < R.nb) :
    ∃ i < R.parts.length, (R.parts.getD i (0, 0, (0, 0))).1 ≤ b ∧
      b < (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 ∧
      R.tAt b = chainTn R.C R.G (b - (R.parts.getD i (0, 0, (0, 0))).1)
        (R.parts.getD i (0, 0, (0, 0))).2.2 := by
  set f := fun p : ℕ × ℕ × (ℕ × ℕ) => Nat.ble p.1 b && Nat.blt b (p.1 + p.2.1)
  obtain ⟨i0, hi0, h1, h2⟩ := RegionTn.exists_part h.cover hb
  have hne : R.parts.find? f ≠ none := by
    rw [ne_eq, List.find?_eq_none]
    intro hall
    have hg : R.parts.getD i0 (0, 0, (0, 0)) = R.parts[i0] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0, Option.getD_some]
    have := hall (R.parts.getD i0 (0, 0, (0, 0))) (by rw [hg]; exact List.getElem_mem hi0)
    simp only [f, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
    exact this ⟨h1, h2⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
  have hpf : f p = true := List.find?_some hp
  have hpm : p ∈ R.parts := List.mem_of_find?_eq_some hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpm
  have hgd : R.parts.getD i (0, 0, (0, 0)) = R.parts[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [f, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hpf
  refine ⟨i, hi, by rw [hgd]; exact hpf.1, by rw [hgd]; exact hpf.2, ?_⟩
  unfold RegionTn.tAt
  rw [hp, hgd]

/-- **Block `b` of a region**: its enclosure from `tAt`, and its checks. -/
private theorem RegionTn.block_at (h : R.OK) (hU : UEnc R.G U)
    (h0 : TnEnc R.C R.G c0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {b : ℕ} (hb : b < R.nb) :
    TnEnc R.C R.G (c0 + b * U) (R.tAt b) ∧ tnOK R.C R.G (R.tAt b) = true ∧
      blockT R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn) (aRows R.C.W R.C.P R.G.L R.G.Dn)
        (excAt R.exc b) (tnAt R.C R.G (R.tAt b)) = true := by
  obtain ⟨i, hi, hs1, hs2, htAt⟩ := RegionTn.tAt_spec h hb
  have hpart := (RegionTn.part_enc h hU h0 i hi).1
  have := (blocksTn_spec (RegionTn.cfg h) hU _ _ _ _ (checkTn_facts (h.parts i hi)).2 hpart).1
    (b - (R.parts.getD i (0, 0, (0, 0))).1) (by omega)
  rw [Nat.add_sub_cancel' hs1, ← htAt] at this
  obtain ⟨a1, a2, a3⟩ := this
  refine ⟨?_, a2, a3⟩
  rw [show c0 + (b : ℝ) * U = c0 + (R.parts.getD i (0, 0, (0, 0))).1 * U +
    ((b - (R.parts.getD i (0, 0, (0, 0))).1 : ℕ) : ℝ) * U by
    rw [Nat.cast_sub hs1]; ring]
  exact a1

/-- One lane checked alone. -/
private theorem laneTn_sound {C : TCfg} {G : TnCfg} {K M : ℕ} {t : ℕ × ℕ} {j : ℕ}
    (h : laneTn C G K M t j = true) :
    blockTnOK C G t = true ∧
    LaneOK C.pt C.P C.E (lane C.W j (lanesTn C G t).1) (lane C.W j (lanesTn C G t).2)
      (cl M (lane C.W j (lanesTn C G t).2) K) := by
  simp only [laneTn, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq,
    pow2_eq] at h
  obtain ⟨⟨⟨⟨⟨hv, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨hv, h1, h2, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · rcases h3 with h | h
    · omega
    · exact h
  · rcases h4 with h | h
    · omega
    · exact h
  · rcases h5 with h | h
    · omega
    · exact h

private theorem blockTnOK_facts {C : TCfg} {G : TnCfg} {t : ℕ × ℕ} (h : blockTnOK C G t = true) :
    tnOK C G t = true ∧
      viewOK C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn) (tnAt C G t) = true := by
  simp only [blockTnOK, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

/-- The lanes of a region: every lane of a block it checks, or that it excepts, passes. -/
private theorem RegionTn.lane_ok (h : R.OK) (hU : UEnc R.G U)
    (h0 : TnEnc R.C R.G c0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.G.L) (hJh : J ∉ R.hard) :
    ∃ K M : ℕ, (R.C.K = K ∧ R.C.M = M ∨ R.Kx = K ∧ R.Mx = M) ∧
      tnOK R.C R.G (R.tAt (J / 2 ^ R.G.L)) = true ∧
      viewOK R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn) (aRows R.C.W R.C.P R.G.L R.G.Dn)
        (tnAt R.C R.G (R.tAt (J / 2 ^ R.G.L))) = true ∧
      LaneOK R.C.pt R.C.P R.C.E
        (lane R.C.W (J % 2 ^ R.G.L) (lanesTn R.C R.G (R.tAt (J / 2 ^ R.G.L))).1)
        (lane R.C.W (J % 2 ^ R.G.L) (lanesTn R.C R.G (R.tAt (J / 2 ^ R.G.L))).2)
        (cl M (lane R.C.W (J % 2 ^ R.G.L) (lanesTn R.C R.G (R.tAt (J / 2 ^ R.G.L))).2) K) := by
  set L := R.G.L
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases hexc : (J / 2 ^ L, J % 2 ^ L) ∈ R.exc
  · have hx := List.all_eq_true.1 h.exc _ hexc
    rw [show J / 2 ^ L * 2 ^ R.G.L + J % 2 ^ L = J from Nat.div_add_mod' J _] at hx
    simp only [Bool.or_eq_true, List.contains_iff_mem, hJh, false_or] at hx
    obtain ⟨hb, hl⟩ := laneTn_sound hx
    obtain ⟨a1, a2⟩ := blockTnOK_facts hb
    exact ⟨R.Kx, R.Mx, Or.inr ⟨rfl, rfl⟩, a1, a2, hl⟩
  · have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    obtain ⟨-, hok, hb⟩ := RegionTn.block_at h hU h0 hblk
    obtain ⟨hv, hl⟩ := blockT_sound (tncfgOK_facts (RegionTn.cfg h)).1
      (aRows_facts' (RegionTn.cfg h)).1 hb hj (by rw [mem_excAt]; exact hexc)
    exact ⟨R.C.K, R.C.M, Or.inl ⟨rfl, rfl⟩, hok, hv, hl⟩

/-- The value of lane `J`: `F = f(c0 + J·d)/2^e0`. -/
noncomputable def RegionTn.val (R : RegionTn) (c0 d : ℝ) (J : ℕ) : ℝ :=
  fTn R.G.lin (c0 + J * d) / 2 ^ R.G.e0

/-- **The enclosure of lane `J`**: `2^P·F/2^(E-150)`. -/
private theorem RegionTn.enc (h : R.OK) (hU : UEnc R.G U)
    (h0 : TnEnc R.C R.G c0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J : ℕ} (hJ : J < R.nb * 2 ^ R.G.L)
    (hok : tnOK R.C R.G (R.tAt (J / 2 ^ R.G.L)) = true)
    (hv : viewOK R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn) (aRows R.C.W R.C.P R.G.L R.G.Dn)
        (tnAt R.C R.G (R.tAt (J / 2 ^ R.G.L))) = true) :
    (lane R.C.W (J % 2 ^ R.G.L) (lanesTn R.C R.G (R.tAt (J / 2 ^ R.G.L))).1 : ℝ) ≤
        2 ^ R.C.P * (R.val c0 d J / 2 ^ ((R.C.E : ℤ) - 150)) ∧
      2 ^ R.C.P * (R.val c0 d J / 2 ^ ((R.C.E : ℤ) - 150)) ≤
        lane R.C.W (J % 2 ^ R.G.L) (lanesTn R.C R.G (R.tAt (J / 2 ^ R.G.L))).2 := by
  set L := R.G.L
  have hA := RegionTn.cfg h
  obtain ⟨hc, -, -, -, -, -, -⟩ := tncfgOK_facts hA
  obtain ⟨-, -, -, -, -, -, hE150, -, -⟩ := cfgOK_facts hc
  have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  obtain ⟨ht, -, -⟩ := RegionTn.block_at h hU h0 hblk
  have e := lane_tn hA ht hU hok hv (Nat.mod_lt J (Nat.two_pow_pos L))
  have hx : c0 + ((J / 2 ^ L : ℕ) : ℝ) * U + ((J % 2 ^ L : ℕ) / 2 ^ L : ℝ) * U = c0 + J * d := by
    have hJ' : ((J / 2 ^ L : ℕ) : ℝ) * 2 ^ L + ((J % 2 ^ L : ℕ) : ℝ) = J := by
      have := Nat.div_add_mod' J (2 ^ L); exact_mod_cast this
    rw [← hJ']
    field_simp
    ring
  rw [hx] at e
  have hS : (2 : ℝ) ^ (150 - R.C.E) = 1 / 2 ^ ((R.C.E : ℤ) - 150) := two_pow_sub_eq hE150
  have eV : 2 ^ R.C.P * (R.val c0 d J / 2 ^ ((R.C.E : ℤ) - 150)) =
      2 ^ R.C.P * (sigTn R.C R.G * fTn R.G.lin (c0 + J * d)) := by
    unfold RegionTn.val sigTn; rw [hS]; ring
  rw [eV]
  exact e

/-- **A lane of a region decides its input** `F`, for a margin below both the check's and the
excepted lanes'. -/
theorem RegionTn.good (h : R.OK) (hpt : R.C.pt = false) (hU : UEnc R.G U)
    (h0 : TnEnc R.C R.G c0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.G.L) (hJh : J ∉ R.hard) {b : ℝ} (hb0 : 0 ≤ b)
    (hbK : b ≤ R.C.K / 2 ^ R.C.M * R.val c0 d J) (hbKx : b ≤ R.Kx / 2 ^ R.Mx * R.val c0 d J)
    (hbV : b ≤ R.val c0 d J / 2 ^ 30) :
    Model.roundAt fmt (R.val c0 d J - b) = Model.roundAt fmt (R.val c0 d J + b) := by
  obtain ⟨K, M, hKM, hok, hv, hl⟩ := RegionTn.lane_ok h hU h0 hJ hJh
  obtain ⟨e1, e2⟩ := RegionTn.enc h hU h0 hJ hok hv
  rw [hpt] at hl
  refine good_of_laneH hl (RegionTn.P26 h) (fun _ => e1) e2 hb0 ?_ hbV
  rcases hKM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hbK
  · exact hbKx

/-- **A lane of a region of points** outside its hard lanes has no binary32 number within
`m ≤ min(K/2^M, Kx/2^Mx)·F`. -/
theorem RegionTn.far (h : R.OK) (hpt : R.C.pt = true) (hU : UEnc R.G U)
    (h0 : TnEnc R.C R.G c0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.G.L) (hJh : J ∉ R.hard) {m : ℝ}
    (hm : m ≤ R.C.K / 2 ^ R.C.M * R.val c0 d J) (hmx : m ≤ R.Kx / 2 ^ R.Mx * R.val c0 d J)
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |(n : ℝ) * 2 ^ e - R.val c0 d J| ≤ m) : False := by
  obtain ⟨K, M, hKM, hok, hv, hl⟩ := RegionTn.lane_ok h hU h0 hJ hJh
  obtain ⟨e1, e2⟩ := RegionTn.enc h hU h0 hJ hok hv
  rw [hpt] at hl
  have hm' : m ≤ K / 2 ^ M * R.val c0 d J := by
    rcases hKM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm
    · exact hmx
  exact far_of_lane hl (RegionTn.P26 h) e1 e2 (margin_le hm' e2) he hn hx

/-- **A hard case of a region**, from its lane checked with no margin: `RN(F) = N·2^ulp`, `F` in
the binade `2^KB`, `KB = E - 151 + dd`. -/
theorem RegionTn.round (h : R.OK) (hU : UEnc R.G U)
    (h0 : TnEnc R.C R.G c0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J dd N : ℕ}
    (hJ : J < R.nb * 2 ^ R.G.L) (hh : R.hardOK J dd N = true) :
    Model.roundAt fmt (R.val c0 d J) =
      N * 2 ^ ulpE ((R.C.E : ℤ) - 151 + dd) ∧ (2 : ℝ) ^ ((R.C.E : ℤ) - 151 + dd) ≤ R.val c0 d J := by
  have hP := RegionTn.P26 h
  simp only [RegionTn.hardOK, hardTn, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq,
    beq_iff_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨hb, hd1⟩, hd2⟩, hlo⟩, hhi⟩, hsep⟩, hN⟩ := hh
  obtain ⟨hok, hv⟩ := blockTnOK_facts hb
  obtain ⟨e1, e2⟩ := RegionTn.enc h hU h0 hJ hok hv
  set V := R.val c0 d J
  set E := R.C.E
  rw [pow2_eq] at hlo hhi
  have h1 : (2 : ℝ) ^ (R.C.P + dd - 1) ≤ 2 ^ R.C.P * (V / 2 ^ ((E : ℤ) - 150)) :=
    le_trans (by exact_mod_cast hlo) e1
  have h2 : 2 ^ R.C.P * (V / 2 ^ ((E : ℤ) - 150)) < 2 ^ (R.C.P + dd) :=
    lt_of_le_of_lt e2 (by exact_mod_cast hhi)
  obtain ⟨b1, b2⟩ := binade_of dd h1 h2 (by omega)
  have hn := near_of_sep hP (gridS_pos hP) hsep e1 e2 le_rfl (by simp) V (Or.inl (by ring))
  rw [hN] at hn
  set KB : ℤ := (E : ℤ) - 151 + dd
  set Ue := ulpE KB with hUe
  have hmul := roundAt_mul_ulp (z := V) (KB := KB)
    (by have := two_zpow_pos' KB
        have e1 : (2 : ℝ) ^ (KB + 1) = 2 * 2 ^ KB := by rw [zpow_add_one₀ (by norm_num)]; ring
        have e2 : (2 : ℝ) ^ (KB + 2) = 4 * 2 ^ KB := by
          rw [show KB + 2 = KB + 1 + 1 by ring, zpow_add_one₀ (by norm_num), e1]; ring
        rw [e2]; rw [e1] at b2; linarith only [b2, this])
    (Or.inl b1)
  have hpos := two_zpow_pos' Ue
  have hg : OnGrid (((N : ℤ) : ℝ) * 2 ^ Ue) := by
    apply onGrid_of_int_le _ _ _ (by rw [hUe]; unfold ulpE; omega)
    have hz := (abs_lt.1 hn).1
    have hV2 : V < 2 ^ 24 * 2 ^ Ue := by
      have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (((24 : ℕ) : ℤ) + Ue) :=
        zpow_le_zpow_right₀ (by norm_num) (by rw [hUe]; unfold ulpE; omega)
      rw [zpow_add₀ two_ne_zero ((24 : ℕ) : ℤ) Ue, zpow_natCast] at this
      exact lt_of_lt_of_le b2 this
    have : (N : ℝ) * 2 ^ Ue < (2 ^ 24 + 1) * 2 ^ Ue := by linarith only [hz, hV2, hpos]
    have h3 : (N : ℝ) < 2 ^ 24 + 1 := lt_of_mul_lt_mul_right this hpos.le
    have h4 : N < 2 ^ 24 + 1 := by exact_mod_cast h3
    rw [Int.abs_natCast]; omega
  have := roundAt_eq_of_near hmul hg (by push_cast; simpa using hn)
  exact ⟨by simpa using this, b1⟩

end Region

end Mathri.LaneGeo
