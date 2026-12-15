/-
The rounding of the CellPoly `sinpif` and `cospif` on their reduced path, for a function `F`
(`sin(π·)` or `cos(π·)`) whose magnitude is even, under an axiom `Mathri.TMD.PifCell F …`:

* the kernel (`pc_kernel`): `y` within `2^-49·sin(πr)` of `|F(x)|` (`pcKer_rel`), so in the cell
  of `|F(x)|` when the axiom does not list `|x|`; for a listed `|x|`, the rational check
  (`pcNearOK_spec`), or for a hard input the program's own binary64 (`pcHardEval`, `pcHardOK`);
* the exceptions (`pc_exc`): `z` in the cell of `|F(x)|`, with the sign of `F(x)`.

Either way a binary64 of the sign of `F(x)` in the cell of `|F(x)|` rounds like `F(x)` in every
mode (`Mathri.F32.isRound_of_cell_signed`).
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Check
public import Mathri.Pi.F32.CR.CellPoly.Near
public import Mathri.Pi.F32.CR.CellPoly.Path
public import Mathri.Pi.F32.CR.CellPoly.TMD
import Mathri.F32.Bits
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The checks of one instance, beside the axiom. -/
structure PCOK (cos : Bool) (P : PCPoly) (c : ℚ) (cs : List ℚ) (N : ℕ) (ε : ℚ) (lo : ℕ)
    (E near : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) (skip : List ℕ) : Prop where
  ker : PCKerOK (f64w P.c) (P.cs.map f64w) N (2 ^ (-52 : ℤ)) ε
  dec : val (f64w P.c) = (c : ℝ) ∧ (P.cs.map f64w).map val = cs.map (fun q : ℚ => (q : ℝ))
  nearOK : pcNearOK cos c cs ε near skip = true
  hardOK : pcHardOK near hard = true
  hardEvalOK : ∀ m : Mode, pcHardEval cos m P hard = true
  excOK : pcExcOK lo near E = true
  excSgnOK : ∀ m : Mode, pcExcSgn cos m E = true
  skipOK : pcSkipOK skip (hard.map Prod.fst ++ E.map Prod.fst) = true
  tinyOK : pcNoTiny near = true

theorem pcSgn_eq (sg : BitVec 32) : pcSgn sg = 1 ∨ pcSgn sg = -1 := by
  unfold pcSgn; split_ifs <;> simp

/-- The axiom at `|x|`, for the word of `x`. -/
theorem pc_axiom {F : ℝ → ℝ} {flo fhi : ℝ} {q : ℕ} {near : List (ℕ × ℕ)}
    (hax : Mathri.TMD.PifCell F flo fhi q near) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : 0 < |F32.val x|) (hlo : flo ≤ |F32.val x|) (hhi : |F32.val x| < fhi)
    (hq : ∀ k : ℤ, q * |F32.val x| ≠ k) :
    match near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
    | some n => F32.g25 n < |F (|F32.val x|)| ∧ |F (|F32.val x|)| < F32.g25 (n + 1)
    | none => ∃ n : ℕ, F32.g25 n < |F (|F32.val x|)| - Mathri.TMD.pifCellB (F (|F32.val x|)) ∧
        |F (|F32.val x|)| + Mathri.TMD.pifCellB (F (|F32.val x|)) < F32.g25 (n + 1) := by
  have h := hax (ExecFloat.Binary.abs x) (F32.abs_fin hx)
  rw [F32.val_abs hx, F32.toNatBits_abs32] at h
  exact h h0 hlo hhi hq

/-- The sign of a binary64 of the form `sgn·y` against `F = sgn·S`. -/
private theorem sign_iff {g Y S : ℝ} (hg : g = 1 ∨ g = -1) (hY : 0 < Y) (hS : 0 < S) :
    g * Y < 0 ↔ g * S < 0 := by
  rcases hg with rfl | rfl
  · simp only [one_mul]; exact ⟨fun h => absurd h (not_lt.2 hY.le), fun h => absurd h (not_lt.2 hS.le)⟩
  · constructor <;> intro _ <;> linarith

private theorem abs_sgn {g Y : ℝ} (hg : g = 1 ∨ g = -1) : |g * Y| = |Y| := by
  rcases hg with rfl | rfl <;> simp

set_option maxHeartbeats 1000000 in
/-- **The kernel's result rounds like `F(x)`**, on the reduced path with `2^-52 ≤ r ≤ 1/2`, for an
input that is no exception. -/
theorem pc_kernel {cos : Bool} {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ} {lo : ℕ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK cos P c cs N ε lo E near hard skip) {F : ℝ → ℝ} {flo fhi : ℝ} {q : ℕ}
    (hax : Mathri.TMD.PifCell F flo fhi q near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hE : ∀ p ∈ E, BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ≠ BitVec.ofNat 32 p.1)
    (hFa : |F (|F32.val x|)| = |F (F32.val x)|)
    (h0 : 0 < |F32.val x|) (hlo : flo ≤ |F32.val x|) (hhi : |F32.val x| < fhi)
    (hq : ∀ k : ℤ, q * |F32.val x| ≠ k)
    (hrf : Fin64 (pcR cos m x)) (hr0 : 2 ^ (-52 : ℤ) ≤ val (pcR cos m x))
    (hr1 : val (pcR cos m x) ≤ 1 / 2)
    (hK : ∃ K : ℤ, |(|F32.val x|) - K| ≤ 1 ∧ val (pcR cos m x) = pcRR cos (|F32.val x| - K))
    (hF : F (F32.val x) = pcSgn (pcSg cos m x) * Real.sin (Real.pi * val (pcR cos m x))) :
    F32.IsRound m (F (F32.val x))
      (rndM m (pcSigned (pcSg cos m x) (pcKer m (f64w P.c) (P.cs.map f64w) (pcR cos m x)))) := by
  obtain ⟨hyf, hyq, hys⟩ := pcKer_rel m h.ker hrf hr0 hr1
  generalize hr : pcR cos m x = r at hrf hr0 hr1 hK hF hyf hyq hys ⊢
  generalize hy : pcKer m (f64w P.c) (P.cs.map f64w) r = y at hyf hyq hys ⊢
  generalize hsg : pcSg cos m x = sg at hF ⊢
  have hp52 : (0 : ℝ) < 2 ^ (-52 : ℤ) := by positivity
  have hS : 0 < Real.sin (Real.pi * val r) :=
    Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity)
      (by nlinarith [Real.pi_pos])
  generalize hSd : Real.sin (Real.pi * val r) = S at hS hF hys
  have hB : (0 : ℝ) ≤ 1 / 2 ^ 49 * S := by positivity
  have hy0 : 0 < val y := by
    obtain ⟨a1, -⟩ := abs_le.1 hys
    have : 1 / 2 ^ 49 * S < S := by linarith only [hS]
    linarith only [a1, this]
  have hFS : |F (F32.val x)| = S := by
    rw [hF, abs_sgn (pcSgn_eq sg), abs_of_pos hS]
  have hFS' : |F (|F32.val x|)| = S := hFa.trans hFS
  obtain ⟨haf, hav⟩ := pcSigned_spec sg hyf
  have hav' : val (pcSigned sg y) = pcSgn sg * val y := hav
  have hsgn : val (pcSigned sg y) < 0 ↔ F (F32.val x) < 0 := by
    rw [hav', hF]; exact sign_iff (pcSgn_eq sg) hy0 hS
  have haabs : |val (pcSigned sg y)| = val y := by
    rw [hav', abs_sgn (pcSgn_eq sg), abs_of_pos hy0]
  have ha0 : val (pcSigned sg y) ≠ 0 := by
    intro e; rw [e, abs_zero] at haabs; linarith only [haabs, hy0]
  have hmax : val y ≤ F32.maxR := by
    have hS1 : S ≤ 1 := hSd ▸ Real.sin_le_one _
    have hM : (2 : ℝ) ≤ F32.maxR := by
      rw [F32.maxR, F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num
    obtain ⟨-, a2⟩ := abs_le.1 hys
    have : 1 / 2 ^ 49 * S ≤ 1 := by linarith only [hS1]
    linarith only [a2, this, hS1, hM]
  have hax' := pc_axiom hax hx h0 hlo hhi hq
  generalize hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = o at hax'
  cases o with
  | none =>
    obtain ⟨n, hn1, hn2⟩ := hax'
    unfold Mathri.TMD.pifCellB at hn1 hn2
    rw [hFS'] at hn1 hn2
    obtain ⟨a1, a2⟩ := abs_le.1 hys
    exact F32.isRound_of_cell_signed m n haf ha0 hsgn (by rw [haabs]; exact hmax)
      (by rw [haabs]; linarith only [hn1, a1]) (by rw [haabs]; linarith only [hn2, a2])
      (by rw [hFS]; linarith only [hn1, hB]) (by rw [hFS]; linarith only [hn2, hB])
  | some n =>
    obtain ⟨hn1, hn2⟩ := hax'
    rw [hFS'] at hn1 hn2
    by_cases hh : ∃ p ∈ hard, p.1 = ExecFloat.Binary.toNatBits x
    · obtain ⟨p, hp, hpw⟩ := hh
      have h1 := all_mem h.hardOK hp
      have h2 := all_mem (h.hardEvalOK m) hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      obtain ⟨-, h1⟩ := h1
      rw [hpw, hl] at h1
      have h3 := all_mem h1 (mem_allModes m)
      rw [hpw, ExecFloat.Binary.ofNatBits_toNatBits, hsg, hr, hy] at h2
      rw [h2]
      obtain ⟨zf, z0, zl, zh, ztz, zaw, zmax⟩ := pcInCellSgn_spec h3
      exact F32.isRound_of_cell_closed_signed m n zf z0 (by rw [← h2]; exact hsgn) zmax zl zh ztz
        zaw (by rw [hFS]; exact hn1) (by rw [hFS]; exact hn2)
    · have hw := F32.bits32_lt x
      have hs : skip.contains (ExecFloat.Binary.toNatBits x % 2 ^ 31) = false := by
        by_contra hc
        have hc' : skip.contains (ExecFloat.Binary.toNatBits x % 2 ^ 31) = true := by
          simpa using hc
        have := all_mem h.skipOK (by simpa using hc')
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_append, List.mem_map] at this
        have hor : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits x % 2 ^ 31 ∨
            ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 := by
          omega
        have hin : ∀ w, ((∃ a ∈ hard, a.1 = w) ∨ ∃ a ∈ E, a.1 = w) →
            w = ExecFloat.Binary.toNatBits x → False := by
          rintro w (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) e
          · exact hh ⟨p, hp, e⟩
          · exact hE p hp (by rw [e])
        rcases hor with e | e
        · exact hin _ this.1 e.symm
        · exact hin _ this.2 e.symm
      obtain ⟨K, hK1, hKr⟩ := hK
      have hxa := F32.val_abs hx
      rw [← F32.toNatBits_abs32] at hl hs
      rw [← hxa] at hK1 hKr
      rw [h.dec.1, h.dec.2, hKr] at hyq
      obtain ⟨b1, b2⟩ := pcNearOK_spec h.nearOK (mem_of_lookup hl) hs hK1 hyq
      exact F32.isRound_of_cell_signed m n haf ha0 hsgn (by rw [haabs]; exact hmax)
        (by rw [haabs]; exact b1) (by rw [haabs]; exact b2) (by rw [hFS]; exact hn1)
        (by rw [hFS]; exact hn2)

set_option maxHeartbeats 1000000 in
/-- **An exception rounds like `F(x)`**: its `z` lies in the cell of `|F(x)|`, with the sign of
`F(x)`. -/
theorem pc_exc {cos : Bool} {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ} {lo : ℕ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK cos P c cs N ε lo E near hard skip) {F : ℝ → ℝ} {flo fhi : ℝ} {q : ℕ}
    (hax : Mathri.TMD.PifCell F flo fhi q near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    {p : ℕ × ℕ} (hp : p ∈ E) (hw : ExecFloat.Binary.toNatBits x = p.1)
    (hFa : |F (|F32.val x|)| = |F (F32.val x)|)
    (h0 : 0 < |F32.val x|) (hlo : flo ≤ |F32.val x|) (hhi : |F32.val x| < fhi)
    (hq : ∀ k : ℤ, q * |F32.val x| ≠ k)
    (hr0 : 0 < val (pcR cos m x)) (hr1 : val (pcR cos m x) ≤ 1 / 2)
    (hF : F (F32.val x) = pcSgn (pcSg cos m x) * Real.sin (Real.pi * val (pcR cos m x))) :
    F32.IsRound m (F (F32.val x)) (rndM m (f64w p.2)) := by
  have hS : 0 < Real.sin (Real.pi * val (pcR cos m x)) :=
    Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity)
      (by nlinarith [Real.pi_pos])
  generalize Real.sin (Real.pi * val (pcR cos m x)) = S at hS hF
  have hFS : |F (F32.val x)| = S := by
    rw [hF, abs_sgn (pcSgn_eq _), abs_of_pos hS]
  have hFS' : |F (|F32.val x|)| = S := hFa.trans hFS
  have hsg := all_mem (h.excSgnOK m) hp
  simp only [decide_eq_true_eq] at hsg
  rw [← hw, ExecFloat.Binary.ofNatBits_toNatBits] at hsg
  have he := all_mem h.excOK hp
  simp only [Bool.and_eq_true] at he
  obtain ⟨-, he⟩ := he
  have hax' := pc_axiom hax hx h0 hlo hhi hq
  rw [hw] at hax'
  generalize near.lookup (p.1 % 2 ^ 31) = o at hax' he
  cases o with
  | none => exact absurd he (by simp)
  | some n =>
    obtain ⟨hn1, hn2⟩ := hax'
    rw [hFS'] at hn1 hn2
    simp only [Bool.and_eq_true] at he
    obtain ⟨hz, hs⟩ := he
    obtain ⟨zf, z1, z2, zmax⟩ := pcInCellAbs_spec hz
    generalize hqz : ExecFloat.Binary.toRat? (f64w p.2) = oq at hs
    cases oq with
    | none => exact absurd hs (by simp)
    | some qz =>
      simp only [decide_eq_true_eq] at hs
      have hv : val (f64w p.2) = qz := ExecFloat.Binary.toReal_of_toRat?_eq_some hqz
      have hz0 : val (f64w p.2) ≠ 0 := by
        intro e; rw [e, abs_zero] at z1; exact absurd z1 (not_lt.2 (g25_nonneg n))
      have hsgn : val (f64w p.2) < 0 ↔ F (F32.val x) < 0 := by
        rw [hv, Rat.cast_lt_zero, hs, hF, hsg]
        unfold pcSgn
        split_ifs with h1 h2 h2
        · simp only [neg_mul, one_mul, Left.neg_neg_iff]; exact ⟨fun _ => hS, fun _ => h1⟩
        · exact absurd rfl h2
        · simp at h2
        · simp only [one_mul]; exact ⟨fun e => absurd e h1, fun e => absurd e (not_lt.2 hS.le)⟩
      exact F32.isRound_of_cell_signed m n zf hz0 hsgn zmax z1 z2 (by rw [hFS]; exact hn1)
        (by rw [hFS]; exact hn2)

end Mathri.Pi
