/-
`expf_in` on the kernel of `expf_cr`, in every rounding mode (`efInCPFn_spec`): the interval shell
`Mathri.Exp2.e2InMF` around the ends of the kernel's binary64, or of a listed one.

Away from the 25-bit grid the kernel's binary64 lies in the cell of `e^x` in every mode, by the
axiom `Mathri.TMD.expf_cell` and the kernel's error (`efCPKer_exp`). Every input the axiom lists
is listed in `Ein` with a binary64 inside the cell of `e^x` (`efCPExcOK`, the cell's midpoint), so
the kernel's result on those does not matter. A binary64 in the cell of `e^x` has the ends of
`e^x` in every mode (`Mathri.F32.tailM_enclX_cell`). No other axiom: the strict axiom of
`expf_in` is not used.
-/
module

public import Mathri.Exp2.F32.IN.CellSpec
public import Mathri.Exp.F32.CR.Spec
public import Mathri.Exp.F32.IN.Spec
import Mathri.Exp.F32.Spec
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.Exp2.F32.Spec
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000

/-! ## The program -/

private theorem efKerIR_evalM'' (m : Mode) (E : EfWords) (ux : BitVec 32) (x : Binary32) :
    (efKerIR E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efKerM m E x := by
  simp only [efKerIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

/-- The interval program around the kernel of `E` of `expf_cr`, with the exceptions `X`. -/
def efInCPFn (E : EfWords) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, e2InMIR wHiE32 wLoEI32 (F32.cpTailIR H X (efKerIR E))⟩

theorem efInCPFn_runM (m : Mode) (E : EfWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (name : String) (x : Binary32) :
    (efInCPFn E X H name).runM m x =
      ((e2InMF wHiE32 wLoEI32 (fun ux x => F32.cpTailFM m X ux (efKerM m E x)) x).1,
        (e2InMF wHiE32 wLoEI32 (fun ux x => F32.cpTailFM m X ux (efKerM m E x)) x).2.1) := by
  rw [Fn1I.runM, show (efInCPFn E X H name).body =
      e2InMIR wHiE32 wLoEI32 (F32.cpTailIR H X (efKerIR E)) from rfl,
    e2InMIR_evalM m wHiE32 wLoEI32 (bodyF := fun ux x => F32.cpTailFM m X ux (efKerM m E x))
      (fun ux x => by rw [F32.cpTailIR_evalM m hok, efKerIR_evalM'']) x]

/-! ## The body -/

private theorem cpLook_none {E : List (ℕ × ℕ)} {a : BitVec 32} (h : cpLook E a = none) :
    ∀ p ∈ E, BitVec.ofNat 32 p.1 ≠ a := by
  induction E with
  | nil => simp
  | cons q r ih =>
    by_cases hw : a = BitVec.ofNat 32 q.1
    · simp [cpLook, hw] at h
    · simp only [cpLook, hw, ↓reduceIte] at h
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact fun e => hw e.symm
      · exact ih h p hp

private theorem cpLook_some {E : List (ℕ × ℕ)} {a : BitVec 32} {z : ℕ} (h : cpLook E a = some z) :
    ∃ p ∈ E, BitVec.ofNat 32 p.1 = a ∧ p.2 = z := by
  induction E with
  | nil => simp [cpLook] at h
  | cons q r ih =>
    by_cases hw : a = BitVec.ofNat 32 q.1
    · simp only [cpLook, hw, ↓reduceIte, Option.some_inj] at h
      exact ⟨q, List.mem_cons_self .., hw.symm, h⟩
    · simp only [cpLook, hw, ↓reduceIte] at h
      obtain ⟨q', hq', e⟩ := ih h
      exact ⟨q', List.mem_cons_of_mem _ hq', e⟩

/-- **The ends of `expf_in`'s body** in the mode `m`, between the thresholds and for
`2^-24 ≤ |x|`. -/
theorem efInCP_body {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n0 : ℕ} {il : ℚ}
    {X near Ein : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : EfCPOK E c1 c2 c3 c4 c5 n0 il X near hard) (hax : Mathri.TMD.ExpfCell near)
    (hexc : efCPExcOK Ein near = true)
    (hcov : near.all (fun p => (Ein.map Prod.fst).contains p.1) = true)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : F32.val (ExecFloat.Binary.ofNatBits wLoEI32 : Binary32) ≤ F32.val x)
    (hhi : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiE32 : Binary32))
    (hn : 2 ^ (-24 : ℤ) ≤ |F32.val x|) :
    F32.EnclX (F32.cpTailFM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (efKerM m E x)).1
      (F32.cpTailFM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (efKerM m E x)).2.1
      (Real.exp (F32.val x)) := by
  have hB0 := Real.exp_pos (F32.val x)
  have hL0 := Mathri.Real.log2_pos
  have hlo1 := efI_lo' hlo
  have hhi1 := ef_hi hx hhi
  have hlo2 : -150 * Real.log 2 < F32.val x := by
    have := (le_div_iff₀ hL0).1 hlo1; linarith only [this, hL0]
  have hhi2 : F32.val x < 128 * Real.log 2 := by
    have := (div_le_iff₀ hL0).1 hhi1
    have : (0 : ℝ) < 1 / 2 ^ 17 * Real.log 2 := by positivity
    linarith
  have hf149 : (2 : ℝ) ^ (-149 : ℤ) ≤ Real.exp (F32.val x) := by
    rw [Mathri.Real.exp_eq_two_rpow]; exact two_rpow_ge_m149 hlo1
  have hn26 : 1 / 2 ^ 26 ≤ |F32.val x| := by
    refine le_trans ?_ hn
    rw [show (1 : ℝ) / 2 ^ 26 = 2 ^ (-26 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  unfold F32.cpTailFM
  cases hl : cpLook Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    -- a listed input: its binary64 lies in the cell of `e^x`
    obtain ⟨p, hpE, hpu, hpz⟩ := cpLook_some hl
    have hp := List.all_eq_true.1 hexc p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32,
        eq_comm] at this
    rw [← hpx] at hpc
    rw [← hpz]
    cases hnl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none => rw [hnl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hnl] at hpc
      obtain ⟨zf, z1, z2, zmax⟩ := cpInCell_spec hpc
      have hc := hax x hx hlo2 hhi2 hn26
      rw [hnl] at hc
      exact F32.tailM_enclX_cell m zf zmax hf149 z1 z2 hc.1 hc.2
  | none =>
    -- unlisted: far from the grid, and the kernel's binary64 in the cell of `e^x`
    have hnl : near.lookup (ExecFloat.Binary.toNatBits x) = none := by
      cases hq : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none => rfl
      | some n =>
        have hm := List.all_eq_true.1 hcov _ (mem_of_lookup hq)
        obtain ⟨p, hp, e⟩ : ∃ p ∈ Ein, p.1 = ExecFloat.Binary.toNatBits x := by simpa using hm
        exact absurd (by rw [e]) (cpLook_none hl p hp)
    obtain ⟨hyf, hyX⟩ := efCPKer_exp m h.inst h.red h.poly hx (by linarith only [hlo1])
      (by linarith only [hhi1])
    set y := efKerM m E x
    have hmax : val y ≤ F32.maxR := by
      have h45 : |val y - (2 : ℝ) ^ (F32.val x / Real.log 2)| ≤
          1 / 2 ^ 45 * (2 : ℝ) ^ (F32.val x / Real.log 2) := by
        rw [← Mathri.Real.exp_eq_two_rpow]
        exact hyX.trans (mul_le_mul_of_nonneg_right (by norm_num) hB0.le)
      exact (le_abs_self _).trans (e2_range45 hhi1 h45)
    have hc := hax x hx hlo2 hhi2 hn26
    rw [hnl] at hc
    obtain ⟨n, h1, h2⟩ := hc
    unfold Mathri.TMD.expfCellB at h1 h2
    have hb : 6 / 2 ^ 52 * Real.exp (F32.val x) < 1 / 2 ^ 49 * Real.exp (F32.val x) :=
      mul_lt_mul_of_pos_right (by norm_num) hB0
    have hb0 : 0 < 1 / 2 ^ 49 * Real.exp (F32.val x) := by positivity
    have hy := abs_le.1 hyX
    exact F32.tailM_enclX_cell m hyf hmax hf149 (n := n) (by linarith only [h1, hy.1, hb])
      (by linarith only [h2, hy.2, hb]) (by linarith only [h1, hb0]) (by linarith only [h2, hb0])

/-! ## `expf_in` -/

/-- **The strict enclosure of `e^x` in every mode**, from the checks of `expf_cr`, the axiom of
`expf_cr`, and the exceptions `Ein`. -/
theorem efInCPFn_spec {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n0 : ℕ} {il : ℚ}
    {X near Ein : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : EfCPOK E c1 c2 c3 c4 c5 n0 il X near hard) (hax : Mathri.TMD.ExpfCell near)
    (hexc : efCPExcOK Ein near = true)
    (hcov : near.all (fun p => (Ein.map Prod.fst).contains p.1) = true)
    {H : ExHash} (hH : cpHashOK H Ein = true) (name : String) (m : Mode) :
    ExpSpec32In ((efInCPFn E Ein H name).runM m) := by
  obtain ⟨hHf, -⟩ := wHiE_spec
  obtain ⟨hLf, -⟩ := wLoEI_spec
  have hrun := efInCPFn_runM m E hH name
  refine ⟨fun x hx => ?_, in_specialM hrun⟩
  rw [hrun]
  exact e2InMF_enclX (F := Real.exp) hHf hLf
    (fun x _ h => by rw [Mathri.Real.exp_eq_two_rpow]; exact max_lt_two_rpow (efI_hi h))
    (fun x hx h => by rw [Mathri.Real.exp_eq_two_rpow]; exact two_rpow_lt_m149 (efI_lo hx h))
    (fun x _ h => exp_tiny_lt h) (fun x hx h2 h1 h3 => efInCP_body h hax hexc hcov m hx h2 h1 h3)
    x hx

end Mathri.Exp
