/-
The interval CellPoly `tanpif` (`Mathri.Pi.F32.IN.CellTanFn`) in every mode: the ends of the
quotient of the kernels, of an exception's binary64 and of the tiny product enclose `tan(πx)`
strictly (`pt_kernel_in`, `pt_exc_in`; the tiny product in `Mathri.Pi.F32.IN.CellTanTiny`), as
`pt_kernel`, `pt_exc` show they round like it. An exception's cell lies above `2^-149` (`ptExcLo`).
-/
module

public import Mathri.Pi.F32.IN.CellTanFn
public import Mathri.Pi.F32.IN.CellRound
public import Mathri.Pi.F32.CR.CellPoly.TanKernel
import Mathri.F32.Ops
import Mathri.Pi.F32.CR.CellPoly.Common

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.Kernel Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- Every exception's cell starts at `2^-149` or above. -/
def ptExcLo (near E : List (ℕ × ℕ)) : Bool :=
  E.all fun p => match near.lookup (p.1 % 2 ^ 31) with
    | some n => decide ((1 / 2 ^ 149 : ℚ) ≤ g25Q n)
    | none => false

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

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **The ends of the quotient enclose `tan(πx)`**, on the reduced path with `2^-52 ≤ rs, rc ≤ 1/2`,
for an input that is no exception and no multiple of `1/4`. -/
theorem pt_kernel_in {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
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
    F32.EnclX (F32.tail2FM m (pcSigned sg (ptQuot m P rs rc))).1
      (F32.tail2FM m (pcSigned sg (ptQuot m P rs rc))).2.1 (Real.tan (Real.pi * F32.val x)) := by
  obtain ⟨zf, z0, zmax, zT, zQ⟩ := pt_quot m h.ker hsf hcf hs0 hs1 hc0 hc1
  have hp52 : (0 : ℝ) < 2 ^ (-52 : ℤ) := by positivity
  have hpi := Real.pi_pos
  have hS : 0 < Real.sin (Real.pi * val rs) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hC : 0 < Real.sin (Real.pi * val rc) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hT0 := div_pos hS hC
  have hT149 : (2 : ℝ) ^ (-149 : ℤ) ≤
      Real.sin (Real.pi * val rs) / Real.sin (Real.pi * val rc) := by
    have a := pc_sin_lo hs0 hs1
    have b := Real.sin_le_one (Real.pi * val rc)
    rw [le_div_iff₀ hC]
    have : (0 : ℝ) ≤ 2 ^ (-149 : ℤ) := by positivity
    nlinarith
  obtain ⟨K, hK1, hKs, hKc⟩ := hK
  rw [h.dec.1, h.dec.2, hKs, hKc] at zQ
  rw [hKs, hKc] at zT hT hT0 hT149
  unfold ptQuot
  generalize ExecFloat.Binary.div (pcKer m (f64w P.c) (P.cs.map f64w) rs)
    (pcKer m (f64w P.c) (P.cs.map f64w) rc) m = z at zf z0 zmax zT zQ ⊢
  generalize Real.sin (Real.pi * pcRR false (|F32.val x| - K)) /
    Real.sin (Real.pi * pcRR true (|F32.val x| - K)) = T at zT hT hT0 hT149
  have hFT : |Real.tan (Real.pi * F32.val x)| = T := by
    rw [hT, abs_sgn (sgn_cases sg), abs_of_pos hT0]
  have h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |Real.tan (Real.pi * F32.val x)| := by rw [hFT]; exact hT149
  have hFT' : |Real.tan (Real.pi * |F32.val x|)| = T := (pt_tan_abs _).trans hFT
  obtain ⟨af, av⟩ := pcSigned_spec sg zf
  have av' : val (pcSigned sg z) = pcSgn sg * val z := av
  have hsgn : val (pcSigned sg z) < 0 ↔ Real.tan (Real.pi * F32.val x) < 0 := by
    rw [av', hT]; exact sign_iff (sgn_cases sg) z0 hT0
  have haabs : |val (pcSigned sg z)| = val z := by
    rw [av', abs_sgn (sgn_cases sg), abs_of_pos z0]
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
    exact F32.tail2M_enclX_cell_signed m (n := n) af hmax h149 hsgn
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
    exact F32.tail2M_enclX_cell_signed m (n := n) af hmax h149 hsgn
      (by rw [haabs]; exact b1) (by rw [haabs]; exact b2) (by rw [hFT]; exact hn1)
      (by rw [hFT]; exact hn2)

/-- **The ends of an exception enclose `tan(πx)`**: its `z` lies in the cell of `|tan(πx)|`, with
its sign. -/
theorem pt_exc_in {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    (h : PTOK P c cs N E near) (hlo : ptExcLo near E = true)
    (hax : Mathri.TMD.PifCellT (fun v => Real.tan (Real.pi * v)) 0 (2 ^ 21) 4 near) (m : Mode)
    {x : Binary32} {p : ℕ × ℕ} (hp : p ∈ E) (hw : ExecFloat.Binary.toNatBits x = p.1) :
    F32.EnclX (F32.tail2FM m (f64w p.2)).1 (F32.tail2FM m (f64w p.2)).2.1
      (Real.tan (Real.pi * F32.val x)) := by
  have hl := all_mem hlo hp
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
  generalize near.lookup (p.1 % 2 ^ 31) = o at hax' he hl
  cases o with
  | none => exact absurd he (by simp)
  | some n =>
    obtain ⟨hn1, hn2⟩ := hax'
    rw [pt_tan_abs] at hn1 hn2
    simp only [decide_eq_true_eq] at hl
    have hg : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.g25 n := by
      rw [← g25Q_eq, show (2 : ℝ) ^ (-149 : ℤ) = ((1 / 2 ^ 149 : ℚ) : ℝ) by norm_num]
      exact_mod_cast hl
    have h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |Real.tan (Real.pi * F32.val x)| := hg.trans hn1.le
    simp only [Bool.and_eq_true] at he
    obtain ⟨hz, hs⟩ := he
    obtain ⟨zf, z1, z2, zmax⟩ := pcInCellAbs_spec hz
    have hs' : ptSgnOK (ExecFloat.Binary.toNatBits x) p.2 = true := by rw [hw]; exact hs
    have hsgn := ptSgnOK_spec hs' h2
    exact F32.tail2M_enclX_cell_signed m zf zmax h149 hsgn z1 z2 hn1 hn2

end Mathri.Pi
