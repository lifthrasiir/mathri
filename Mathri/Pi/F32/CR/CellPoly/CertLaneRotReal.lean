/-
What a passing `Mathri.LaneGeo.checkRCell` says about real numbers and the cells of the 25-bit grid
(`Mathri.F32.g25`).

* `blockHCell_sound`, `checkRCell_sound`: a passing check, lane by lane
  (`Mathri.LaneGeo.LaneCellOK`), as `blockH_sound` and `checkR_sound` for `checkR`.
* `RegionR.cell`: a lane of a region checked by `checkRCell`, outside its listed lanes, keeps
  `V = A·sin(μ0 + J·d)·2^(E0-150)`, widened by its margin, strictly inside one cell.

The proofs are those of `Mathri.F32.LaneHyp` and `Mathri.F32.LaneRot`, whose private lemmas this
module opens (`import all`), with the check of `Mathri.LaneGeo.blockCellT`.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.CertLaneRot
public import Mathri.F32.CertLaneReal
public import Mathri.F32.RotReal
import all Mathri.F32.LaneHyp
import all Mathri.F32.LaneRot
import all Mathri.F32.RotReal

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

section Sound

variable {W : Nat}

/-- **A passing block against the 25-bit grid**, lane by lane. -/
theorem blockHCell_sound {C : HCfg} (hW1 : 2 * (C.P + 2) + 1 ≤ C.W) (hWQ : C.P + C.Q + 4 ≤ C.W)
    (hP : 26 ≤ C.P) (hMB : C.M ≤ C.P + 2) (hK : C.K < 2 ^ (C.P + 2)) {n cL cH dL dH : Nat}
    {ks : List Nat} {st : HSt} {f₁ g₁ f₂ g₂ : Nat → Nat}
    (hr : BaseRows C.W C.P n cL cH dL dH C.sg f₁ g₁ f₂ g₂)
    (h : blockHCell C n cL cH dL dH ks st = true) {j : Nat} (hj : j < n) (hks : j ∉ ks) :
    LaneCellOK C.P st.E (hLo C.P C.sg (f₁ j) (f₂ j) (g₂ j) st)
      (hHi C.P C.sg (g₁ j) (f₂ j) (g₂ j) st)
      (cl C.M (hHi C.P C.sg (g₁ j) (f₂ j) (g₂ j) st) C.K) := by
  simp only [blockHCell, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, pow2_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haL, haH⟩, hbL⟩, hbH⟩, hord⟩, hsl⟩, hsh⟩, hge1⟩, hs1⟩, hs0⟩, hs2⟩ := h
  have hW : 1 ≤ C.W := by omega
  set B := C.P + 2
  have hPW : C.P ≤ C.W := by omega
  have hPB : 2 ^ C.P ≤ 2 ^ (C.P + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hW2 : 2 ^ C.W / 2 ≤ 2 ^ C.W := Nat.div_le_self _ _
  have hP0 := Nat.two_pow_pos C.P
  have hlt : ∀ {x y : Nat}, x < 2 ^ (C.P + 2) → y < 2 ^ C.Q → x * y + 2 ^ C.P < 2 ^ C.W / 2 :=
    fun hx hy => by
      have h1 := Nat.mul_lt_mul'' hx hy
      have h2 : 2 ^ C.P ≤ 2 ^ (C.P + 2) * 2 ^ C.Q :=
        le_trans hPB (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      have : 2 ^ C.W / 2 * 2 = 2 ^ C.W := Nat.div_mul_cancel (dvd_pow_self 2 (by omega))
      have hQW : 2 ^ (C.P + 2) * 2 ^ C.Q * 4 ≤ 2 ^ C.W := by
        rw [← Nat.pow_add, show 4 = 2 ^ 2 by rfl, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have r1 := row_fl hW (P := C.P) hPW hr.cL (c := st.aLo) fun k hk => by
    have := hlt (hr.f₁lt k hk) haL; omega
  have r2 := row_cl hW (P := C.P) hPW hr.cH (c := st.aHi) fun k hk => by
    have := hlt (hr.g₁lt k hk) haH; have := Nat.one_le_two_pow (n := C.P); omega
  have r3 := row_fl hW (P := C.P) hPW hr.dL (c := st.bLo) fun k hk => by
    have := hlt (hr.f₂lt k hk) hbL; omega
  have r4 := row_cl hW (P := C.P) hPW hr.dH (c := st.bHi) fun k hk => by
    have := hlt (hr.g₂lt k hk) hbH; have := Nat.one_le_two_pow (n := C.P); omega
  have hflt : ∀ {x y : Nat}, x < 2 ^ (C.P + 2) → y < 2 ^ C.Q → fl C.P x y < 2 ^ C.W / 2 :=
    fun hx hy => by
      have := hlt hx hy
      unfold fl; rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hclt : ∀ {x y : Nat}, x < 2 ^ (C.P + 2) → y < 2 ^ C.Q → cl C.P x y < 2 ^ C.W / 2 :=
    fun hx hy => by
      have := hlt hx hy
      unfold cl; rw [Nat.shiftRight_eq_div_pow, pow2_eq]
      have := Nat.one_le_two_pow (n := C.P)
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hWW : 2 ^ C.W / 2 * 2 = 2 ^ C.W := Nat.div_mul_cancel (dvd_pow_self 2 (by omega))
  have rlo : Row C.W n (fun k => hLo C.P C.sg (f₁ k) (f₂ k) (g₂ k) st)
      (rowLoH C.W C.P n C.sg cL dL dH st) := by
    unfold rowLoH hLo
    cases hsg : C.sg with
    | true =>
      simp only [↓reduceIte]
      exact row_add hW r1 r3 fun k hk => by
        have := hflt (hr.f₁lt k hk) haL; have := hflt (hr.f₂lt k hk) hbL; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hsg, Bool.false_eq_true, false_or] at hord
      exact row_sub hW r1 r4 fun k hk =>
        le_trans (by rw [cl_comm]; exact cl_le_self (hr.g₂le hsg k hk))
          (le_trans hord.1 (by rw [fl_comm]; exact le_fl_self (hr.f₁ge hsg k hk)))
  have rhi : Row C.W n (fun k => hHi C.P C.sg (g₁ k) (f₂ k) (g₂ k) st)
      (rowHiH C.W C.P n C.sg cH dL dH st) := by
    unfold rowHiH hHi
    cases hsg : C.sg with
    | true =>
      simp only [↓reduceIte]
      exact row_add hW r2 r4 fun k hk => by
        have := hclt (hr.g₁lt k hk) haH; have := hclt (hr.g₂lt k hk) hbH; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hsg, Bool.false_eq_true, false_or] at hord
      exact row_sub hW r2 r3 fun k hk =>
        le_trans (by rw [fl_comm]; exact fl_le_self (hr.f₂le hsg k hk))
          (le_trans hord.2 (by rw [cl_comm]; exact le_cl_self (hr.g₁ge hsg k hk)))
  have hlB := small_sound hW (by omega) hsl
  have hhB := small_sound hW (by omega) hsh
  have hlo' : ∀ k < n, hLo C.P C.sg (f₁ k) (f₂ k) (g₂ k) st < 2 ^ B := fun k hk => by
    have := hlB k hk; rwa [rlo.2 k hk] at this
  have hhi' : ∀ k < n, hHi C.P C.sg (g₁ k) (f₂ k) (g₂ k) st < 2 ^ B := fun k hk => by
    have := hhB k hk; rwa [rhi.2 k hk] at this
  have hBB : 2 ^ B * 2 ^ B * 2 ≤ 2 ^ C.W := by
    rw [← Nat.pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hMB' : 2 ^ C.M ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hMB
  have rm := row_cl hW (P := C.M) (by omega) rhi (c := C.K) fun k hk => by
    show hHi C.P C.sg (g₁ k) (f₂ k) (g₂ k) st * C.K + (2 ^ C.M - 1) < 2 ^ C.W
    have h1 := Nat.mul_lt_mul'' (hhi' k hk) hK
    have h4 : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have sep := fun {s : Nat} (hs : s ≤ C.P + 1) (hr' : sepRow C.W true s n _ _ _ ks = true) =>
    sepRow_sound hW (by omega) (B := B) (by omega) (by omega) (by omega) rlo rhi rm hlo' hhi' hr'
      hj hks
  have hge := allGe_sound hW (B := C.P - 1) (by omega) rlo
    (fun k hk => by have := hlo' k hk; rwa [show C.P - 1 + 3 = B + 0 by omega]) hge1
  refine ⟨hge j hj, hhi' j hj, fun h1 => ?_, fun h0 => ?_, fun h2 => ?_⟩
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
    · have := small_sound hW (by omega) h j hj; rw [rhi.2 j hj] at this; dsimp only at this; omega
    · exact sep (gridC_le _ _ _ (by decide) hP) h

private theorem blocksRCell_spec {C : HCfg} (hsg : C.sg = true) (hW1 : 2 * (C.P + 2) + 1 ≤ C.W)
    (hWQ : C.P + C.Q + 4 ≤ C.W) (hP : 26 ≤ C.P) (hMB : C.M ≤ C.P + 2) (hK : C.K < 2 ^ (C.P + 2))
    {n : Nat} {r c : RQ} {exc : List (Nat × Nat)} {f₁ g₁ f₂ g₂ : Nat → Nat}
    (hr : BaseRows C.W C.P n r.cLo r.cHi r.sLo r.sHi C.sg f₁ g₁ f₂ g₂) :
    ∀ (k b : Nat) (st : HSt), blocksRCell C n r c exc k b st = true →
      ∀ i < k, ∀ j < n, j ∉ excAt exc (b + i) →
        LaneCellOK C.P (chainR C.P c i st).E
          (hLo C.P true (f₁ j) (f₂ j) (g₂ j) (chainR C.P c i st))
          (hHi C.P true (g₁ j) (f₂ j) (g₂ j) (chainR C.P c i st))
          (cl C.M (hHi C.P true (g₁ j) (f₂ j) (g₂ j) (chainR C.P c i st)) C.K)
  | 0, _, _, _, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, b, st, h, i, hi, j, hj, hexc => by
    simp only [blocksRCell, Bool.and_eq_true] at h
    cases i with
    | succ i =>
      have := blocksRCell_spec hsg hW1 hWQ hP hMB hK hr k (b + 1) _ h.2 i (by omega) j hj
        (by rwa [show b + 1 + i = b + (i + 1) by omega])
      simpa only [chainR_succ] using this
    | zero =>
      simp only [chainR, Nat.add_zero] at hexc ⊢
      have := blockHCell_sound hW1 hWQ hP hMB hK hr h.1 hj hexc
      rwa [hsg] at this

/-- **A passing check of a rotation against the 25-bit grid**, lane by lane. -/
theorem checkRCell_sound {C : HCfg} {cs : List RQ} {st0 : HSt} {c : RQ} {exc : List (Nat × Nat)}
    {b0 nb : Nat} (h : checkRCell C cs st0 c exc b0 nb = true) :
    ∀ i < nb, ∀ j < 2 ^ cs.length, j ∉ excAt exc (b0 + i) →
      LaneCellOK C.P (chainR C.P c (b0 + i) st0).E
        (lnLoR C.P cs (chainR C.P c (b0 + i) st0) j)
        (lnHiR C.P cs (chainR C.P c (b0 + i) st0) j)
        (cl C.M (lnHiR C.P cs (chainR C.P c (b0 + i) st0) j) C.K) := by
  simp only [checkRCell, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hrr, hsg⟩, hWQ⟩, hBW⟩, hP⟩, hMB⟩, hK⟩, hblk⟩ := h
  rw [pow2_eq] at hK hblk
  have hW : 1 ≤ C.W := by omega
  have hPW : C.P < C.W := by omega
  have r0 : RowQ C.W 1 (fun _ => RQ.one C.P) (RQ.one C.P) := by
    have hp : Row C.W 1 (fun _ => pow2 C.P) (pow2 C.P) := by
      refine ⟨?_, fun k hk => ?_⟩
      · rw [pow2_eq, Nat.mul_one]; exact Nat.pow_lt_pow_right (by decide) hPW
      · obtain rfl : k = 0 := by omega
        rw [lane_eq, pow2_eq, Nat.mul_zero, pow_zero, Nat.div_one,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hPW)]
    have hz : Row C.W 1 (fun _ => 0) 0 :=
      ⟨Nat.two_pow_pos _, fun k _ => lane_zero' k⟩
    exact ⟨hp, hp, hz, hz⟩
  obtain ⟨rr, hb⟩ := rotRows_spec hW (P := C.P) (B := C.P + 2) (by omega) le_rfl hBW cs 1 _ true _
    Nat.one_pos r0 hrr
  rw [Nat.one_mul] at rr hb
  have eG : ∀ j < 2 ^ cs.length, GQ C.P cs (fun _ => RQ.one C.P) 1 j = rgeo C.P (RQ.one C.P) cs j :=
    fun j hj => by rw [GQ_eq _ _ _ 1 j Nat.one_pos (by simpa using hj)]; simp
  have hr : BaseRows C.W C.P (2 ^ cs.length) _ _ _ _ C.sg
      (fun k => (GQ C.P cs (fun _ => RQ.one C.P) 1 k).cLo)
      (fun k => (GQ C.P cs (fun _ => RQ.one C.P) 1 k).cHi)
      (fun k => (GQ C.P cs (fun _ => RQ.one C.P) 1 k).sLo)
      (fun k => (GQ C.P cs (fun _ => RQ.one C.P) 1 k).sHi) :=
    { cL := rr.cLo, cH := rr.cHi, dL := rr.sLo, dH := rr.sHi
      f₁lt := fun k hk => (hb k hk).cLo, g₁lt := fun k hk => (hb k hk).cHi
      f₂lt := fun k hk => (hb k hk).sLo, g₂lt := fun k hk => (hb k hk).sHi
      f₁ge := fun h => by rw [hsg] at h; cases h
      g₁ge := fun h => by rw [hsg] at h; cases h
      f₂le := fun h => by rw [hsg] at h; cases h
      g₂le := fun h => by rw [hsg] at h; cases h }
  intro i hi j hj hexc
  have := blocksRCell_spec hsg (by omega) hWQ hP hMB hK hr nb b0 _ hblk i hi j hj hexc
  simp only [eG j hj, chainR_add] at this
  exact this

theorem checkRCell_facts {C : HCfg} {cs : List RQ} {st0 : HSt} {c : RQ} {exc : List (Nat × Nat)}
    {b0 nb : Nat} (h : checkRCell C cs st0 c exc b0 nb = true) : 26 ≤ C.P := by
  simp only [checkRCell, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  exact h.1.1.1.2

end Sound

end Mathri.LaneGeo

namespace Mathri.F32

open Mathri.LaneGeo _root_.Real

/-- **A lane of a region of rotations checked against the 25-bit grid**, outside its listed lanes:
`V = A·sin(μ0 + J·d)·2^(E0-150)`, widened by `b ≤ K/2^M·V`, lies strictly inside one cell. -/
theorem RegionR.cell {R : RegionR} (h : R.CellOK) (hp : R.parts ≠ []) {A μ0 d : ℝ}
    (hc : ConstEncR R.C.P R.cs R.st0 R.c A μ0 d) {J : ℕ} (hJ : J < R.nb * 2 ^ R.cs.length)
    (hJh : J ∉ R.hard) (hμ : μ0 + J * d ≤ π / 2) {V b : ℝ}
    (hV : V = A * sin (μ0 + J * d) * 2 ^ ((R.st0.E : ℤ) - 150)) (hb0 : 0 ≤ b)
    (hbK : b ≤ R.C.K / 2 ^ R.C.M * V) :
    ∃ n : ℕ, g25 n < V - b ∧ V + b < g25 (n + 1) := by
  set L := R.cs.length
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  have hP := checkRCell_facts (h.parts p0 hp0)
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := laneR_enc hc (J / 2 ^ L) hj (by rw [Nat.div_add_mod']; exact hμ)
  rw [Nat.div_add_mod', ← hV] at e1 e2
  have hexc : (J / 2 ^ L, J % 2 ^ L) ∉ R.exc := fun hx => by
    have := List.all_eq_true.1 h.exc _ hx
    rw [show J / 2 ^ L * 2 ^ R.cs.length + J % 2 ^ L = J from Nat.div_add_mod' J _] at this
    exact hJh (List.contains_iff_mem.1 this)
  have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hcov := h.cover
  unfold RegionR.covers at hcov
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq] at hcov
  obtain ⟨p, hpp, hp1, hp2⟩ := hcov _ hblk
  have hok := checkRCell_sound (h.parts p hpp) (J / 2 ^ L - p.1) (by omega) (J % 2 ^ L) hj
    (by rw [Nat.add_sub_cancel' hp1, mem_excAt]; exact hexc)
  rw [Nat.add_sub_cancel' hp1] at hok
  exact cell_of_laneOK hok hP e1 e2 hb0 (margin_le hbK e2)

end Mathri.F32
