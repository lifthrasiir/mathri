/-
What a passing region of `Mathri.LaneGeo.checkCellTn` says about real numbers and the cells of the
25-bit grid (`Mathri.F32.g25`): lane `J` stands for `F = f(c0 + J·d)/2^e0`
(`Mathri.LaneGeo.RegionTn.val`), `f = tan` or the identity.

* `RegionTn.cellP26`, `RegionTn.cellCfg`: the facts of its configuration.
* `RegionTn.cell`: a lane outside the listed lanes keeps `F`, widened by its margin, strictly inside
  one cell.

The proofs are those of `Mathri.F32.TanRegion`, whose private lemmas this module opens
(`import all`), with the blocks of `Mathri.LaneGeo.blockCellT`.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.CertLaneTn
public import Mathri.F32.CertLaneReal
public import Mathri.F32.TanRegion
import all Mathri.F32.TanRegion
import all Mathri.F32.TanReal

@[expose] public section

namespace Mathri.LaneGeo

open Mathri.F32 FloatLib.Numerics.Packed

/-- **Passing blocks** against the 25-bit grid: at each, the enclosure holds and the block's checks
pass; their end lies in `tEnd`. -/
private theorem blocksCellTn_spec {C : TCfg} {G : TnCfg} (h : tncfgOK C G = true) {U : ℝ}
    (hU : UEnc G U) {exc : List (ℕ × ℕ)} {tEnd : ℕ × ℕ} :
    ∀ (k b : ℕ) (t : ℕ × ℕ) (c : ℝ),
      blocksCellTn C G (aRows C.W C.P G.L G.Dn) exc tEnd k b t = true → TnEnc C G c t →
      (∀ i < k, TnEnc C G (c + i * U) (chainTn C G i t) ∧ tnOK C G (chainTn C G i t) = true ∧
        blockCellT C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn)
          (excAt exc (b + i)) (tnAt C G (chainTn C G i t)) = true) ∧
      TnEnc C G (c + k * U) tEnd
  | 0, b, t, c, hb, ht => by
    simp only [blocksCellTn, Bool.and_eq_true, Nat.ble_eq] at hb
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    have h1 : (tEnd.1 : ℝ) ≤ t.1 := by exact_mod_cast hb.1
    have h2 : (t.2 : ℝ) ≤ tEnd.2 := by exact_mod_cast hb.2
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact ⟨ht.1, ht.2.1, h1.trans ht.2.2.1, ht.2.2.2.trans h2⟩
  | k + 1, b, t, c, hb, ht => by
    simp only [blocksCellTn, Bool.and_eq_true] at hb
    obtain ⟨⟨hok, hblk⟩, hrest⟩ := hb
    obtain ⟨hl, hend⟩ := blocksCellTn_spec h hU k (b + 1) _ (c + U) hrest (step_tn h ht hU hok)
    refine ⟨fun i hi => ?_, ?_⟩
    · cases i with
      | zero => simpa using ⟨ht, hok, hblk⟩
      | succ i =>
        obtain ⟨a1, a2, a3⟩ := hl i (by omega)
        rw [chainTn_succ]
        refine ⟨?_, a2, ?_⟩
        · rw [show c + ((i + 1 : ℕ) : ℝ) * U = c + U + i * U by push_cast; ring]; exact a1
        · rwa [show b + (i + 1) = b + 1 + i by ring]
    · rw [show c + ((k + 1 : ℕ) : ℝ) * U = c + U + k * U by push_cast; ring]; exact hend

private theorem checkCellTn_facts {C : TCfg} {G : TnCfg} {exc : List (ℕ × ℕ)} {b0 nb : ℕ}
    {t0 tEnd : ℕ × ℕ} (h : checkCellTn C G exc b0 nb t0 tEnd = true) :
    tncfgOK C G = true ∧ blocksCellTn C G (aRows C.W C.P G.L G.Dn) exc tEnd nb b0 t0 = true := by
  simpa [checkCellTn] using h

theorem RegionTn.cellCfg {R : RegionTn} (h : R.CellOK) : tncfgOK R.C R.G = true :=
  (checkCellTn_facts (h.parts 0 (RegionTn.cover_facts h.cover).1)).1

theorem RegionTn.cellP26 {R : RegionTn} (h : R.CellOK) : 26 ≤ R.C.P :=
  (cfgOK_facts (tncfgOK_facts (RegionTn.cellCfg h)).1).1

section Region

variable {R : RegionTn} {c0 d : ℝ}

local notation "U" => 2 ^ R.G.L * d

/-- The enclosure at the start of every part, and at the end. -/
private theorem RegionTn.cellPart_enc (h : R.CellOK) (hU : UEnc R.G U)
    (h0 : TnEnc R.C R.G c0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) :
    ∀ i < R.parts.length,
      TnEnc R.C R.G (c0 + (R.parts.getD i (0, 0, (0, 0))).1 * U) (R.parts.getD i (0, 0, (0, 0))).2.2 ∧
      TnEnc R.C R.G (c0 + ((R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 : ℕ) * U)
        (R.target i) := by
  obtain ⟨hlen, hz, hnext⟩ := RegionTn.cover_facts h.cover
  have hA := RegionTn.cellCfg h
  have step : ∀ i < R.parts.length,
      TnEnc R.C R.G (c0 + (R.parts.getD i (0, 0, (0, 0))).1 * U) (R.parts.getD i (0, 0, (0, 0))).2.2 →
      TnEnc R.C R.G (c0 + ((R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 : ℕ) * U)
        (R.target i) := fun i hi ht => by
    have := (blocksCellTn_spec hA hU _ _ _ _ (checkCellTn_facts (h.parts i hi)).2 ht).2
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

/-- The enclosure `tAt` of block `b`, from the part that holds it. -/
private theorem RegionTn.cellTAt (h : R.covers = true) {b : ℕ} (hb : b < R.nb) :
    ∃ i < R.parts.length, (R.parts.getD i (0, 0, (0, 0))).1 ≤ b ∧
      b < (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 ∧
      R.tAt b = chainTn R.C R.G (b - (R.parts.getD i (0, 0, (0, 0))).1)
        (R.parts.getD i (0, 0, (0, 0))).2.2 := by
  set f := fun p : ℕ × ℕ × (ℕ × ℕ) => Nat.ble p.1 b && Nat.blt b (p.1 + p.2.1)
  obtain ⟨i0, hi0, h1, h2⟩ := RegionTn.exists_part h hb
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
private theorem RegionTn.cellBlock (h : R.CellOK) (hU : UEnc R.G U)
    (h0 : TnEnc R.C R.G c0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {b : ℕ} (hb : b < R.nb) :
    TnEnc R.C R.G (c0 + b * U) (R.tAt b) ∧ tnOK R.C R.G (R.tAt b) = true ∧
      blockCellT R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn) (aRows R.C.W R.C.P R.G.L R.G.Dn)
        (excAt R.exc b) (tnAt R.C R.G (R.tAt b)) = true := by
  obtain ⟨i, hi, hs1, hs2, htAt⟩ := RegionTn.cellTAt h.cover hb
  have hpart := (RegionTn.cellPart_enc h hU h0 i hi).1
  have := (blocksCellTn_spec (RegionTn.cellCfg h) hU _ _ _ _ (checkCellTn_facts (h.parts i hi)).2
    hpart).1 (b - (R.parts.getD i (0, 0, (0, 0))).1) (by omega)
  rw [Nat.add_sub_cancel' hs1, ← htAt] at this
  obtain ⟨a1, a2, a3⟩ := this
  refine ⟨?_, a2, a3⟩
  rw [show c0 + (b : ℝ) * U = c0 + (R.parts.getD i (0, 0, (0, 0))).1 * U +
    ((b - (R.parts.getD i (0, 0, (0, 0))).1 : ℕ) : ℝ) * U by
    rw [Nat.cast_sub hs1]; ring]
  exact a1

/-- **A lane of a region checked against the 25-bit grid**, outside its listed lanes:
`F = f(c0 + J·d)/2^e0`, widened by `b ≤ K/2^M·F`, lies strictly inside one cell. -/
theorem RegionTn.cell (h : R.CellOK) (hU : UEnc R.G U)
    (h0 : TnEnc R.C R.G c0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.G.L) (hJh : J ∉ R.hard) {b : ℝ} (hb0 : 0 ≤ b)
    (hbK : b ≤ R.C.K / 2 ^ R.C.M * R.val c0 d J) :
    ∃ n : ℕ, g25 n < R.val c0 d J - b ∧ R.val c0 d J + b < g25 (n + 1) := by
  set L := R.G.L
  have hA := RegionTn.cellCfg h
  obtain ⟨hc, -, -, -, -, -, -⟩ := tncfgOK_facts hA
  obtain ⟨-, -, -, -, -, -, hE150, -, -⟩ := cfgOK_facts hc
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hexc : (J / 2 ^ L, J % 2 ^ L) ∉ R.exc := by
    intro hm
    have hx := List.all_eq_true.1 h.exc _ hm
    rw [show J / 2 ^ L * 2 ^ R.G.L + J % 2 ^ L = J from Nat.div_add_mod' J _] at hx
    exact hJh (List.contains_iff_mem.1 hx)
  have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  obtain ⟨ht, hok, hb⟩ := RegionTn.cellBlock h hU h0 hblk
  obtain ⟨hv, hl⟩ := blockCellT_sound hc (aRows_facts' hA).1 hb hj (by rw [mem_excAt]; exact hexc)
  have e := lane_tn hA ht hU hok hv hj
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
  obtain ⟨e1, e2⟩ := e
  rw [← eV] at e1 e2
  exact cell_of_laneOK hl (RegionTn.cellP26 h) e1 e2 hb0 (margin_le hbK e2)

end Region

end Mathri.LaneGeo
