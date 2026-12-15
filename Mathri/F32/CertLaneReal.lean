/-
What a passing `Mathri.LaneGeo.checkCellA` says about real numbers and the cells of the 25-bit grid
(`Mathri.F32.g25`).

* `blockCellT_sound`: a passing block, lane by lane (`Mathri.LaneGeo.LaneCellOK`).
* `RegionA.cellEnd`: the end of a region checked by `checkCellA` encloses `arctan` there.
* `RegionA.cell`: a lane of such a region outside its listed lanes keeps `arctan x`, widened by its
  margin, strictly inside one cell; `RegionA.cellNear_sound`: a lane checked by `cellNear` lies,
  with no margin, inside the given cell.

The lanes' enclosures are those of `Mathri.F32.AtanReal`, whose private lemmas this module opens
(`import all`).
-/
module

public import Mathri.F32.CertLane
public import Mathri.F32.AtanReal
public import Mathri.F32.ScaleCellReal
import all Mathri.F32.AtanReal

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed Mathri.F32

/-! ## The blocks of `arctan` -/

/-- **A passing block**, lane by lane. -/
theorem blockCellT_sound {C : TCfg} (hc : cfgOK C = true) {m : ℕ} {los his : List ℕ}
    (hI : RowsLt C.W (C.P + 1) C.D m los his) {ks : List ℕ} {v : TView}
    (h : blockCellT C m los his ks v = true) {j : ℕ} (hj : j < m) (hks : j ∉ ks) :
    viewOK C m los his v = true ∧
    LaneCellOK C.P C.E (lane C.W j (blockLo C m los his v)) (lane C.W j (blockHi C m los his v))
      (cl C.M (lane C.W j (blockHi C m los his v)) C.K) := by
  obtain ⟨hP, hW9, hW1, -, hMB, hK, -, -, -⟩ := cfgOK_facts hc
  simp only [blockCellT, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hv, hsl⟩, hsh⟩, hge1⟩, hs1⟩, hs0⟩, hs2⟩ := h
  obtain ⟨bl, bh, -⟩ := block_rows hc hI hv
  have hW : 1 ≤ C.W := by omega
  set lo := blockLo C m los his v
  set hi := blockHi C m los his v
  have rlo : Row C.W m (fun k => lane C.W k lo) lo := row_lane bl.1
  have rhi : Row C.W m (fun k => lane C.W k hi) hi := row_lane bh.1
  set B := C.P + 2
  have hlo' : ∀ k < m, lane C.W k lo < 2 ^ B := fun k hk => small_sound hW (by omega) hsl k hk
  have hhi' : ∀ k < m, lane C.W k hi < 2 ^ B := fun k hk => small_sound hW (by omega) hsh k hk
  have hBB : 2 ^ B * 2 ^ B * 2 ≤ 2 ^ C.W := by
    rw [← Nat.pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hMB' : 2 ^ C.M ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hMB
  have rm := row_cl hW (P := C.M) (by omega) rhi (c := C.K) fun k hk => by
    show lane C.W k hi * C.K + (2 ^ C.M - 1) < 2 ^ C.W
    have h1 := Nat.mul_lt_mul'' (hhi' k hk) hK
    have h4 : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have sep := fun {s : ℕ} (hs : s ≤ C.P + 1) (hr' : sepRow C.W true s m _ _ _ ks = true) =>
    sepRow_sound hW (by omega) (B := B) (by omega) (by omega) (by omega) rlo rhi rm hlo' hhi' hr'
      hj hks
  have hge := allGe_sound hW (B := C.P - 1) (by omega) rlo
    (fun k hk => by have := hlo' k hk; rwa [show C.P - 1 + 3 = B + 0 by omega]) hge1
  refine ⟨hv, ⟨hge j hj, hhi' j hj, fun h1 => ?_, fun h0 => ?_, fun h2 => ?_⟩⟩
  · rcases hs1 with h | h
    · have := allGe_sound hW (B := C.P + 1) (by omega) rlo
        (fun k hk => lt_of_lt_of_le (hlo' k hk) (Nat.pow_le_pow_right (by decide) (by omega)))
        h j hj
      omega
    · exact sep (gridC_le _ _ _ (by decide) hP) h
  · rcases hs0 with h | h
    · have := allGe_sound hW (B := C.P) (by omega) rlo
        (fun k hk => lt_of_lt_of_le (hlo' k hk) (Nat.pow_le_pow_right (by decide) (by omega)))
        h j hj
      omega
    · exact sep (gridC_le _ _ _ (by decide) hP) h
  · rcases hs2 with h | h
    · have := small_sound hW (by omega) h j hj; omega
    · exact sep (gridC_le _ _ _ (by decide) hP) h

/-- **Passing blocks**: every lane they check passes, and their end lies in `tEnd`. -/
private theorem blocksCellA_spec {C : TCfg} {G : ACfg} (h : acfgOK C G = true)
    {exc : List (ℕ × ℕ)} {tEnd : ℕ × ℕ} :
    ∀ (k b : ℕ) (t : ℕ × ℕ), blocksCellA C G (aRows C.W C.P G.L G.Dn) exc tEnd k b t = true →
      TEnc C G b t →
      (∀ i < k, ∀ j < 2 ^ G.L, j ∉ excAt exc (b + i) →
        viewOK C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn)
          (aviewAt C G (b + i) (chainA C G i b t)) = true ∧
        LaneCellOK C.P C.E
          (lane C.W j (blockLo C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn)
            (aviewAt C G (b + i) (chainA C G i b t))))
          (lane C.W j (blockHi C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn)
            (aviewAt C G (b + i) (chainA C G i b t))))
          (cl C.M (lane C.W j (blockHi C (2 ^ G.L) (aRows C.W C.P G.L G.Dn)
            (aRows C.W C.P G.L G.Dn) (aviewAt C G (b + i) (chainA C G i b t)))) C.K)) ∧
      TEnc C G (b + k) tEnd
  | 0, b, t, hb, ht => by
    simp only [blocksCellA, Bool.and_eq_true, Nat.ble_eq] at hb
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    have h1 : (tEnd.1 : ℝ) ≤ t.1 := by exact_mod_cast hb.1
    have h2 : (t.2 : ℝ) ≤ tEnd.2 := by exact_mod_cast hb.2
    simp only [Nat.add_zero]
    exact ⟨h1.trans ht.1, ht.2.trans h2⟩
  | k + 1, b, t, hb, ht => by
    simp only [blocksCellA, Bool.and_eq_true] at hb
    obtain ⟨hblk, hrest⟩ := hb
    obtain ⟨hl, hend⟩ := blocksCellA_spec h k (b + 1) _ hrest (stepA_atan h ht)
    refine ⟨fun i hi j hj hexc => ?_, by rwa [show b + 1 + k = b + (k + 1) by ring] at hend⟩
    cases i with
    | zero =>
      simp only [Nat.add_zero] at hexc ⊢
      exact blockCellT_sound (acfgOK_facts h).1 (aRows_facts h).1 hblk hj hexc
    | succ i =>
      have := hl i (by omega) j hj (by rwa [show b + 1 + i = b + (i + 1) by ring])
      rwa [show b + 1 + i = b + (i + 1) by ring] at this

private theorem checkCellA_facts {C : TCfg} {G : ACfg} {exc : List (ℕ × ℕ)} {b0 nb : ℕ}
    {t0 tEnd : ℕ × ℕ} (h : checkCellA C G exc b0 nb t0 tEnd = true) :
    acfgOK C G = true ∧ blocksCellA C G (aRows C.W C.P G.L G.Dn) exc tEnd nb b0 t0 = true := by
  simpa [checkCellA] using h

private theorem RegionA.cellAcfg {R : RegionA} (h : R.CellOK) : acfgOK R.C R.G = true :=
  (checkCellA_facts (h.parts 0 (RegionA.cover_facts h.cover).1)).1

theorem RegionA.cellP26 {R : RegionA} (h : R.CellOK) : 26 ≤ R.C.P :=
  (cfgOK_facts (acfgOK_facts (RegionA.cellAcfg h)).1).1

/-- The enclosure at the start of every part, and at the end. -/
private theorem RegionA.cellPart_enc {R : RegionA} (h : R.CellOK)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) :
    ∀ i < R.parts.length,
      TEnc R.C R.G (R.parts.getD i (0, 0, (0, 0))).1 (R.parts.getD i (0, 0, (0, 0))).2.2 ∧
      TEnc R.C R.G ((R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1)
        (R.target i) := by
  obtain ⟨hlen, hz, hnext⟩ := RegionA.cover_facts h.cover
  have hA := RegionA.cellAcfg h
  have step : ∀ i < R.parts.length,
      TEnc R.C R.G (R.parts.getD i (0, 0, (0, 0))).1 (R.parts.getD i (0, 0, (0, 0))).2.2 →
      TEnc R.C R.G ((R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1)
        (R.target i) := fun i hi ht =>
    (blocksCellA_spec hA _ _ _ (checkCellA_facts (h.parts i hi)).2 ht).2
  intro i hi
  induction i with
  | zero =>
    have h0' : TEnc R.C R.G (R.parts.getD 0 (0, 0, (0, 0))).1
        (R.parts.getD 0 (0, 0, (0, 0))).2.2 := by
      rw [hz]; exact h0
    exact ⟨h0', step 0 hi h0'⟩
  | succ i ih =>
    obtain ⟨-, hend⟩ := ih (by omega)
    have hb := (hnext i (by omega)).1 hi
    have ht : R.target i = (R.parts.getD (i + 1) (0, 0, (0, 0))).2.2 := by
      unfold RegionA.target; simp only [hi, ↓reduceIte]
    rw [ht, ← hb] at hend
    exact ⟨hend, step (i + 1) hi hend⟩

/-- **The end of a region** checked by `checkCellA`: `tEnd` encloses `arctan` at block `nb`. -/
theorem RegionA.cellEnd {R : RegionA} (h : R.CellOK)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) : TEnc R.C R.G R.nb R.tEnd := by
  obtain ⟨hlen, -, hnext⟩ := RegionA.cover_facts h.cover
  have hl : R.parts.length - 1 < R.parts.length := by omega
  have := (RegionA.cellPart_enc h h0 _ hl).2
  have hn : ¬ R.parts.length - 1 + 1 < R.parts.length := by omega
  rw [(hnext _ hl).2 hn] at this
  have ht : R.target (R.parts.length - 1) = R.tEnd := by
    unfold RegionA.target; simp only [hn, ↓reduceIte]
  rwa [ht] at this

/-- The enclosure `tAt` of block `b`, from the part that holds it. -/
private theorem RegionA.cellTAt {R : RegionA} (h : R.covers = true) {b : ℕ} (hb : b < R.nb) :
    ∃ i < R.parts.length, (R.parts.getD i (0, 0, (0, 0))).1 ≤ b ∧
      b < (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 ∧
      R.tAt b = chainA R.C R.G (b - (R.parts.getD i (0, 0, (0, 0))).1)
        (R.parts.getD i (0, 0, (0, 0))).1 (R.parts.getD i (0, 0, (0, 0))).2.2 := by
  set f := fun p : ℕ × ℕ × (ℕ × ℕ) => Nat.ble p.1 b && Nat.blt b (p.1 + p.2.1)
  obtain ⟨i0, hi0, h1, h2⟩ := RegionA.exists_part h hb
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
  unfold RegionA.tAt
  rw [hp, hgd]

/-- `TEnc` at every block of a region, from `tAt`. -/
private theorem RegionA.cellTEnc {R : RegionA} (h : R.CellOK)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {b : ℕ} (hb : b < R.nb) :
    TEnc R.C R.G b (R.tAt b) := by
  obtain ⟨i, hi, hs1, -, htAt⟩ := RegionA.cellTAt h.cover hb
  have := chainA_enc (RegionA.cellAcfg h) (b - (R.parts.getD i (0, 0, (0, 0))).1) _ _
    (RegionA.cellPart_enc h h0 i hi).1
  rwa [Nat.add_sub_cancel' hs1, ← htAt] at this

/-- The lane `J` of a region, checked by its block, outside the excepted lanes. -/
private theorem RegionA.cellLane {R : RegionA} (h : R.CellOK)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.G.L) (hJh : J ∉ R.hard) :
    viewOK R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn) (aRows R.C.W R.C.P R.G.L R.G.Dn)
        (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L))) = true ∧
      LaneCellOK R.C.P R.C.E
        (lane R.C.W (J % 2 ^ R.G.L) (blockLo R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn)
          (aRows R.C.W R.C.P R.G.L R.G.Dn) (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L)))))
        (lane R.C.W (J % 2 ^ R.G.L) (blockHi R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn)
          (aRows R.C.W R.C.P R.G.L R.G.Dn) (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L)))))
        (cl R.C.M (lane R.C.W (J % 2 ^ R.G.L) (blockHi R.C (2 ^ R.G.L)
          (aRows R.C.W R.C.P R.G.L R.G.Dn) (aRows R.C.W R.C.P R.G.L R.G.Dn)
          (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L))))) R.C.K) := by
  set L := R.G.L
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hexc : (J / 2 ^ L, J % 2 ^ L) ∉ R.exc := by
    intro hm
    have hx := List.all_eq_true.1 h.exc _ hm
    rw [show J / 2 ^ L * 2 ^ R.G.L + J % 2 ^ L = J from Nat.div_add_mod' J _] at hx
    exact hJh (List.contains_iff_mem.1 hx)
  have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  obtain ⟨i, hi, hs1, hs2, htAt⟩ := RegionA.cellTAt h.cover hblk
  have hok := (blocksCellA_spec (RegionA.cellAcfg h) _ _ _ (checkCellA_facts (h.parts i hi)).2
    (RegionA.cellPart_enc h h0 i hi).1).1
    (J / 2 ^ L - (R.parts.getD i (0, 0, (0, 0))).1) (by omega) (J % 2 ^ L) hj
    (by rw [Nat.add_sub_cancel' hs1, mem_excAt]; exact hexc)
  rw [Nat.add_sub_cancel' hs1, ← htAt] at hok
  exact hok

/-- The enclosure of the lane `J` of a region: `x = Cn0/A + J·Un/(A·2^L)`. -/
private theorem RegionA.cellEnc {R : RegionA} (h : R.CellOK)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J : ℕ} (hJ : J < R.nb * 2 ^ R.G.L)
    (hv : viewOK R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn) (aRows R.C.W R.C.P R.G.L R.G.Dn)
        (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L))) = true) :
    (lane R.C.W (J % 2 ^ R.G.L) (blockLo R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn)
        (aRows R.C.W R.C.P R.G.L R.G.Dn) (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L)))) : ℝ) ≤
        2 ^ R.C.P * (Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))) /
          2 ^ ((R.C.E : ℤ) - 150)) ∧
      2 ^ R.C.P * (Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))) /
          2 ^ ((R.C.E : ℤ) - 150)) ≤
        lane R.C.W (J % 2 ^ R.G.L) (blockHi R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn)
          (aRows R.C.W R.C.P R.G.L R.G.Dn) (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L)))) := by
  set L := R.G.L
  have hA := RegionA.cellAcfg h
  obtain ⟨hc, -, -, -, -, -, hA1, -⟩ := acfgOK_facts hA
  obtain ⟨-, -, -, -, -, -, hE150, -, -⟩ := cfgOK_facts hc
  have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have e := lane_atan hA (RegionA.cellTEnc h h0 hblk) hv (Nat.mod_lt J (Nat.two_pow_pos L))
  have hA' : (0 : ℝ) < R.G.A := by exact_mod_cast hA1
  have hx : xb R.G (J / 2 ^ L) + ((J % 2 ^ L : ℕ) / 2 ^ L : ℝ) * (R.G.Un / R.G.A) =
      R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ L)) := by
    have hJ' : ((J / 2 ^ L : ℕ) : ℝ) * 2 ^ L + ((J % 2 ^ L : ℕ) : ℝ) = J := by
      have := Nat.div_add_mod' J (2 ^ L); exact_mod_cast this
    unfold xb
    rw [← hJ']
    push_cast
    field_simp
    ring
  rw [hx] at e
  have hS : (2 : ℝ) ^ (150 - R.C.E) = 1 / 2 ^ ((R.C.E : ℤ) - 150) := two_pow_sub_eq hE150
  have eV : ∀ V : ℝ,
      2 ^ R.C.P * (V / 2 ^ ((R.C.E : ℤ) - 150)) = 2 ^ R.C.P * (2 ^ (150 - R.C.E) * V) :=
    fun V => by rw [hS]; ring
  rw [eV]
  exact e

/-- **A lane of a region checked by `checkCellA`**: `V = arctan x`, `x = Cn0/A + J·h`, outside
the listed lanes, widened by any margin `b ≤ K/2^M·V`, lies strictly inside one cell of the
25-bit grid. -/
theorem RegionA.cell {R : RegionA} (h : R.CellOK)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.G.L) (hJh : J ∉ R.hard) {b : ℝ} (hb0 : 0 ≤ b)
    (hbK : b ≤ R.C.K / 2 ^ R.C.M *
      Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L)))) :
    ∃ n : ℕ,
      g25 n < Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))) - b ∧
      Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))) + b < g25 (n + 1) := by
  obtain ⟨hv, hok⟩ := RegionA.cellLane h h0 hJ hJh
  obtain ⟨e1, e2⟩ := RegionA.cellEnc h h0 hJ hv
  refine cell_of_laneOK hok (RegionA.cellP26 h) e1 e2 hb0 ?_
  set V := Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L)))
  set hi := lane R.C.W (J % 2 ^ R.G.L) (blockHi R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn)
    (aRows R.C.W R.C.P R.G.L R.G.Dn) (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L))))
  have hD := two_zpow_pos' ((R.C.E : ℤ) - 150)
  have hM : (0 : ℝ) < 2 ^ R.C.M := by positivity
  calc 2 ^ R.C.P * (b / 2 ^ ((R.C.E : ℤ) - 150))
      ≤ 2 ^ R.C.P * (R.C.K / 2 ^ R.C.M * V / 2 ^ ((R.C.E : ℤ) - 150)) := by gcongr
    _ = (2 ^ R.C.P * (V / 2 ^ ((R.C.E : ℤ) - 150))) * R.C.K / 2 ^ R.C.M := by ring
    _ ≤ (hi : ℝ) * R.C.K / 2 ^ R.C.M := by gcongr
    _ ≤ _ := le_cl _ _ _

/-- `cellIdxS` is the index of `cellIdx`. -/
private theorem cellIdx_eqA {P E dd N : ℕ} (hP : 26 ≤ P) :
    cellIdx ((gridC P E dd : ℤ) - P + E - 150) N = cellIdxS P E (gridC P E dd) N := by
  unfold cellIdx cellIdxS
  split_ifs
  · congr 2; unfold gridC gridS; omega
  · rfl

/-- **A listed lane of a region**, checked with no margin: `arctan x` lies strictly inside the
cell `n`. -/
theorem RegionA.cellNear_sound {R : RegionA} (h : R.CellOK)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J n : ℕ}
    (hJ : J < R.nb * 2 ^ R.G.L) (hh : R.cellNear J n = true) :
    g25 n < Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))) ∧
      Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))) < g25 (n + 1) := by
  have hP := RegionA.cellP26 h
  simp only [RegionA.cellNear, List.any_eq_true] at hh
  obtain ⟨dd, -, hd⟩ := hh
  simp only [nearCellA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq, beq_iff_eq,
    pow2_eq] at hd
  obtain ⟨⟨⟨⟨⟨hv, -⟩, hlo⟩, hhi⟩, hs⟩, hn⟩ := hd
  obtain ⟨e1, e2⟩ := RegionA.cellEnc h h0 hJ hv
  set V := Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L)))
  have h1 : (2 : ℝ) ^ (R.C.P + dd - 1) ≤ 2 ^ R.C.P * (V / 2 ^ ((R.C.E : ℤ) - 150)) :=
    le_trans (by exact_mod_cast hlo) e1
  have h2 : 2 ^ R.C.P * (V / 2 ^ ((R.C.E : ℤ) - 150)) < 2 ^ (R.C.P + dd) :=
    lt_of_le_of_lt e2 (by exact_mod_cast hhi)
  have := cell_of_binade hP hs e1 e2 le_rfl (by simp) h1 h2
  rw [Nat.add_zero, cellIdx_eqA hP, hn] at this
  simpa only [sub_zero, add_zero] using this

end Mathri.LaneGeo
