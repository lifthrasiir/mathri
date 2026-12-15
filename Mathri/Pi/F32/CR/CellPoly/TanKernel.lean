/-
The CellPoly `tanpif` on its reduced path (docs/pif.md, "CellPoly"): the quotient of the two kernels
rounds like `tan(πx)` (`pt_kernel`), by the margin of `Mathri.TMD.tanpif_cell` or, at a listed
input, by the rational check (`ptNearOK`); an exception's `z` rounds like it (`pt_exc`).
-/
module

public import Mathri.Pi.F32.CR.CellPoly.TanRound
import Mathri.F32.Ops
import Mathri.Pi.F32.CR.CellPoly.Common

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.Kernel Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

private theorem wordAbs_21 : F32.wordAbs32 0x4a000000 = 2 ^ 21 := by
  norm_num [F32.wordAbs32]

private theorem sgn_cases (sg : BitVec 32) : pcSgn sg = 1 ∨ pcSgn sg = -1 := by
  unfold pcSgn; split_ifs <;> simp

private theorem sign_iff {g Y S : ℝ} (hg : g = 1 ∨ g = -1) (hY : 0 < Y) (hS : 0 < S) :
    g * Y < 0 ↔ g * S < 0 := by
  rcases hg with rfl | rfl
  · simp only [one_mul]
    exact ⟨fun h => absurd h (not_lt.2 hY.le), fun h => absurd h (not_lt.2 hS.le)⟩
  · constructor <;> intro _ <;> linarith

private theorem abs_sgn {g Y : ℝ} (hg : g = 1 ∨ g = -1) : |g * Y| = |Y| := by
  rcases hg with rfl | rfl <;> simp

/-- The word of `|x|` is no exception's when that of `x` is none. -/
theorem pt_not_exc {E : List (ℕ × ℕ)} (hP : ptPairsOK E = true) {x : Binary32}
    (hE : ∀ p ∈ E, BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ≠ BitVec.ofNat 32 p.1) :
    ptIsExc E (ExecFloat.Binary.toNatBits x % 2 ^ 31) = false := by
  have hw := F32.bits32_lt x
  by_contra hc
  have hc' : ptIsExc E (ExecFloat.Binary.toNatBits x % 2 ^ 31) = true := by simpa using hc
  obtain ⟨e, he, hew⟩ := (ptIsExc_iff _ _).1 hc'
  have hp := all_mem hP he
  simp only [Bool.and_eq_true] at hp
  rw [hew, Nat.mod_mod] at hp
  have hno : ∀ w, ptIsExc E w = true → w = ExecFloat.Binary.toNatBits x → False := by
    intro w hw' e'
    obtain ⟨q, hq, hqw⟩ := (ptIsExc_iff _ _).1 hw'
    exact hE q hq (by rw [hqw, e'])
  rcases (show ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits x % 2 ^ 31 ∨
      ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 by omega)
    with e | e
  · exact hno _ hp.1 e.symm
  · exact hno _ hp.2 e.symm

set_option maxHeartbeats 1000000 in
/-- **The quotient rounds like `tan(πx)`**, on the reduced path with `2^-52 ≤ rs, rc ≤ 1/2`, for
an input that is no exception and no multiple of `1/4`. -/
theorem pt_kernel {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    (h : PTOK P c cs N E near)
    (hax : Mathri.TMD.PifCellT (fun v => Real.tan (Real.pi * v)) 0 (2 ^ 21) 4 near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x)
    (hE : ∀ p ∈ E, BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ≠ BitVec.ofNat 32 p.1)
    (hlo : 0x31000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h0 : 0 < |F32.val x|) (hhi : |F32.val x| < 2 ^ 21)
    (hq : ∀ k : ℤ, ((4 : ℕ) : ℝ) * |F32.val x| ≠ k)
    {rs rc : Binary64} (hsf : Fin64 rs) (hcf : Fin64 rc) (hs0 : 2 ^ (-52 : ℤ) ≤ val rs)
    (hs1 : val rs ≤ 1 / 2) (hc0 : 2 ^ (-52 : ℤ) ≤ val rc) (hc1 : val rc ≤ 1 / 2)
    (hK : ∃ K : ℤ, |(|F32.val x|) - K| ≤ 1 ∧ val rs = pcRR false (|F32.val x| - K) ∧
      val rc = pcRR true (|F32.val x| - K))
    {sg : BitVec 32} (hT : Real.tan (Real.pi * F32.val x) =
      pcSgn sg * (Real.sin (Real.pi * val rs) / Real.sin (Real.pi * val rc))) :
    F32.IsRound m (Real.tan (Real.pi * F32.val x)) (rndM m (pcSigned sg (ptQuot m P rs rc))) := by
  obtain ⟨zf, z0, zmax, zT, zQ⟩ := pt_quot m h.ker hsf hcf hs0 hs1 hc0 hc1
  have hp52 : (0 : ℝ) < 2 ^ (-52 : ℤ) := by positivity
  have hpi := Real.pi_pos
  have hS : 0 < Real.sin (Real.pi * val rs) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hC : 0 < Real.sin (Real.pi * val rc) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hT0 := div_pos hS hC
  obtain ⟨K, hK1, hKs, hKc⟩ := hK
  rw [h.dec.1, h.dec.2, hKs, hKc] at zQ
  rw [hKs, hKc] at zT hT hT0
  unfold ptQuot
  generalize ExecFloat.Binary.div (pcKer m (f64w P.c) (P.cs.map f64w) rs)
    (pcKer m (f64w P.c) (P.cs.map f64w) rc) m = z at zf z0 zmax zT zQ ⊢
  generalize Real.sin (Real.pi * pcRR false (|F32.val x| - K)) /
    Real.sin (Real.pi * pcRR true (|F32.val x| - K)) = T at zT hT hT0
  have hFT : |Real.tan (Real.pi * F32.val x)| = T := by
    rw [hT, abs_sgn (sgn_cases sg), abs_of_pos hT0]
  have hFT' : |Real.tan (Real.pi * |F32.val x|)| = T := (pt_tan_abs _).trans hFT
  obtain ⟨af, av⟩ := pcSigned_spec sg zf
  have av' : val (pcSigned sg z) = pcSgn sg * val z := av
  have hsgn : val (pcSigned sg z) < 0 ↔ Real.tan (Real.pi * F32.val x) < 0 := by
    rw [av', hT]; exact sign_iff (sgn_cases sg) z0 hT0
  have haabs : |val (pcSigned sg z)| = val z := by
    rw [av', abs_sgn (sgn_cases sg), abs_of_pos z0]
  have ha0 : val (pcSigned sg z) ≠ 0 := by
    intro e; rw [e, abs_zero] at haabs; linarith only [haabs, z0]
  have hmax : |val (pcSigned sg z)| ≤ F32.maxR := by
    rw [haabs, F32.maxR, F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]
    refine zmax.trans ?_
    norm_num
  have hB : (0 : ℝ) ≤ 1 / 2 ^ 47 * T := by positivity
  obtain ⟨t1, t2⟩ := abs_le.1 zT
  have hax' := pt_axiom hax hx h0 hhi hq
  generalize hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = o at hax'
  cases o with
  | none =>
    obtain ⟨n, hn1, hn2⟩ := hax'
    unfold Mathri.TMD.pifCellBT at hn1 hn2
    rw [hFT'] at hn1 hn2
    exact F32.isRound_of_cell_signed m n af ha0 hsgn hmax
      (by rw [haabs]; linarith only [hn1, t1]) (by rw [haabs]; linarith only [hn2, t2])
      (by rw [hFT]; linarith only [hn1, hB]) (by rw [hFT]; linarith only [hn2, hB])
  | some n =>
    obtain ⟨hn1, hn2⟩ := hax'
    rw [hFT'] at hn1 hn2
    have hs := pt_not_exc h.pairsOK hE
    have hxa := F32.val_abs hx
    rw [← F32.toNatBits_abs32] at hl hs hlo
    rw [← hxa] at hK1 zQ
    obtain ⟨b1, b2⟩ := ptNearOK_spec h.nearOK (mem_of_lookup hl) hlo hs hK1 zQ
    exact F32.isRound_of_cell_signed m n af ha0 hsgn hmax
      (by rw [haabs]; exact b1) (by rw [haabs]; exact b2) (by rw [hFT]; exact hn1)
      (by rw [hFT]; exact hn2)

/-- **An exception rounds like `tan(πx)`**: its `z` lies in the cell of `|tan(πx)|`, with its
sign. -/
theorem pt_exc {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    (h : PTOK P c cs N E near)
    (hax : Mathri.TMD.PifCellT (fun v => Real.tan (Real.pi * v)) 0 (2 ^ 21) 4 near) (m : Mode)
    {x : Binary32} {p : ℕ × ℕ} (hp : p ∈ E) (hw : ExecFloat.Binary.toNatBits x = p.1) :
    F32.IsRound m (Real.tan (Real.pi * F32.val x)) (rndM m (f64w p.2)) := by
  have he := all_mem h.excOK hp
  simp only [Bool.and_eq_true] at he
  obtain ⟨hd, he⟩ := he
  rw [← hw] at hd
  obtain ⟨hx, hlo, hhi, hq4⟩ := ptDom_spec hd
  have h2 : ∀ k : ℤ, 2 * F32.val x ≠ k := fun k e => hq4 (2 * k) (by push_cast; linarith)
  have hX0 : F32.val x ≠ 0 := fun e => h2 0 (by rw [e]; simp)
  have h0 : 0 < |F32.val x| := abs_pos.2 hX0
  have hhi' : |F32.val x| < 2 ^ 21 := by
    rw [← wordAbs_21]; exact pc_lt_word hx (by norm_num) hhi
  have hq : ∀ k : ℤ, ((4 : ℕ) : ℝ) * |F32.val x| ≠ k := by
    intro k hk
    rcases abs_choice (F32.val x) with e | e <;> rw [e] at hk
    · exact hq4 k (by push_cast at hk; exact hk)
    · exact hq4 (-k) (by push_cast at hk ⊢; linarith)
  have hax' := pt_axiom hax hx h0 hhi' hq
  rw [hw] at hax'
  generalize near.lookup (p.1 % 2 ^ 31) = o at hax' he
  cases o with
  | none => exact absurd he (by simp)
  | some n =>
    obtain ⟨hn1, hn2⟩ := hax'
    rw [pt_tan_abs] at hn1 hn2
    simp only [Bool.and_eq_true] at he
    obtain ⟨hz, hs⟩ := he
    obtain ⟨zf, z1, z2, zmax⟩ := pcInCellAbs_spec hz
    have hs' : ptSgnOK (ExecFloat.Binary.toNatBits x) p.2 = true := by rw [hw]; exact hs
    have hsgn := ptSgnOK_spec hs' h2
    have hz0 : val (f64w p.2) ≠ 0 := by
      intro e; rw [e, abs_zero] at z1; exact absurd z1 (not_lt.2 (g25_nonneg n))
    exact F32.isRound_of_cell_signed m n zf hz0 hsgn zmax z1 z2 hn1 hn2

end Mathri.Pi
