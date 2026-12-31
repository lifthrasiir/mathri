/-
The FMA-free directed alternatives of sinhf and coshf. The cell polynomial from the CR program
already handles every mode. Use it only between 2^-12 and the overflow threshold. Below this
interval x and 1 are faithful, respectively. Above it use the ends of the faithful programs:
the required overflow result is infinity even when the current mode would give MAX.
These are what the FMA-free `mathri_sinhf_p0`, `mathri_coshf_p0` and `mathri_coshf_p2` run outside
round-to-nearest (`Mathri.Registry.altModes32NoFma`).
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.GenSinh
public import Mathri.Sinh.F32.CR.CellPoly.GenCosh
public import Mathri.Sinh.F32.P0.Inst
import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.F32.RoundUlp
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.InTiny
import Mathri.F32.Class
import Mathri.Sinh.F32.CR.CellPoly.Tiny
import Mathri.Sinh.F32.Kernel
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh.F32.P0.DirInst

open Mathri.IR Mathri.F32 Mathri.CellPoly FloatLib.Floats Mathri.Sinh.F32.CR.CellPoly

/-- An unsigned range test puts both tails in the same branch. -/
def shellFn (name : String) (W : HCPWords) (kind : HKind) (E : List (ℕ × ℕ)) (H : ExHash)
    (tiny big : Exp [.u32, .u32, .f32] .f32) : Fn1 := ⟨name,
  .let_ "ux" (.bits (v# 0))
  (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32))
      (.word 0x0932d4fd#32)) true)
    (cpExcIR H E (.rnd (hcpKerIR W kind)))
    (.note (.rem "Below 2^-12 use the leading term. Overflow to infinity in every mode.") <|
      .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
      (.ite (.ult (v# 0) (.word 0x7f800001#32))
        (.ite (.ult (v# 0) (.word 0x39800000#32)) tiny (ovfIR big))
        (.ofBits (.word 0x7fc00000#32)))))⟩

private theorem middle (a : BitVec 32) :
    (a - 0x39800000#32).toNat < (0x0932d4fd#32).toNat ↔
    ¬ a.toNat < (0x39800000#32).toNat ∧ a.toNat < (0x42b2d4fd#32).toNat := by
  rw [BitVec.toNat_sub, show (0x39800000#32).toNat = 0x39800000 from rfl,
    show (0x0932d4fd#32).toNat = 0x0932d4fd from rfl,
    show (0x42b2d4fd#32).toNat = 0x42b2d4fd from rfl]
  omega

/-- `mathri_sinhf_p0_dir`. -/
def sinhf_fn : Fn1 :=
  shellFn "mathri_sinhf_p0_dir" GenSinh.W .sinh GenSinh.E GenSinh.H
    (.flag .underflow (v# 2) (v# 2))
    (.ofBits (.xor (.word 0x7f800000#32) (.and (v# 1) (.word 0x80000000#32))))

private theorem sinhf_runM (m : IR.Mode) (x : Binary32) :
    sinhf_fn.runM m x =
      if (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat
      then (if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
        then x else GenSinh.fn.runM m x) else Inst.sinhf_p0NoFma.fn.runM m x := by
  simp only [sinhf_fn, shellFn, GenSinh.fn, hcpFn, hcpIR, hcpLim, Inst.sinhf_p0NoFma, sinhfFnB, oddIRB,
    Fn1.runM, Exp.evalM, Env.get, decide_eq_true_eq, wordOf]
  simp only [middle, wHTiny, show (0x39800000#32).toNat = 0x39800000 from rfl,
    show (0x42b2d4fd#32).toNat = 0x42b2d4fd from rfl, show (0x7f800001#32).toNat = 0x7f800001 from rfl]
  split_ifs <;> first | rfl | omega

/-- `mathri_coshf_p0_dir`. -/
def coshf_fn : Fn1 :=
  shellFn "mathri_coshf_p0_dir" GenCosh.W .cosh GenCosh.E GenCosh.H
    (.ofBits (.word 0x3f800000#32))
    (.ofBits (.word 0x7f800000#32))

private theorem coshf_runM (m : IR.Mode) (x : Binary32) :
    coshf_fn.runM m x =
      if (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat
      then (if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
        then (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) else GenCosh.fn.runM m x) else Inst.coshf_p0NoFma.fn.runM m x := by
  simp only [coshf_fn, shellFn, GenCosh.fn, hcpFn, hcpIR, hcpLim, Inst.coshf_p0NoFma, coshfFnB, coshfIRB,
    Fn1.runM, Exp.evalM, Env.get, decide_eq_true_eq, wordOf]
  simp only [middle, wHTiny, show (0x39800000#32).toNat = 0x39800000 from rfl,
    show (0x42b2d4fd#32).toNat = 0x42b2d4fd from rfl, show (0x7f800001#32).toNat = 0x7f800001 from rfl]
  split_ifs <;> first | rfl | omega

private theorem near_bound {x : Binary32}
    (h : (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat) :
    Fin32 x ∧ |val x| ≤ 11719932 / 131072 := by
  have fx := (Mathri.Exp2.e2_hot (fw := 0x42b2d4fd) (by norm_num) (by norm_num) h).1
  exact ⟨fx, abs_le_thr fx h⟩

private theorem cosh_le {v : ℝ} (h : |v| ≤ 11719932 / 131072) : Real.cosh v ≤ maxR := by
  have h1 := Mathri.Real.exp_ovf_lo h
  have h2 : Real.exp (-|v|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr (abs_nonneg v))
  have e : Real.cosh |v| = Real.cosh v := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cosh_neg]
  rw [← e, Real.cosh_eq, maxR, posMax_eq]
  linarith only [h1, h2]

private theorem abs_sinh_le {v : ℝ} (h : |v| ≤ 11719932 / 131072) : |Real.sinh v| ≤ maxR := by
  refine le_trans ?_ (cosh_le h)
  rw [Real.sinh_eq, Real.cosh_eq, abs_le]
  constructor <;> linarith only [Real.exp_pos v, Real.exp_pos (-v)]

private theorem tiny_bound {x : Binary32}
    (h : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat) : |val x| < 1 / 2 ^ 12 := by
  have hv := (Mathri.Exp2.e2_hot (fw := 0x39800000) (by norm_num) (by norm_num) h).2
  rw [show wordAbs32 0x39800000 = 1 / 2 ^ 12 by norm_num [wordAbs32]] at hv
  exact hv

private theorem sinh_small {v : ℝ} (h : |v| < 1 / 2 ^ 12) :
    |v - Real.sinh v| ≤ ulp (Real.sinh v) := by
  refine le_trans ?_ (ulp_ge _)
  have pos : ∀ a : ℝ, 0 < a → a < 1 / 2 ^ 12 →
      |a - Real.sinh a| ≤ 2 ^ (-24 : ℤ) * |Real.sinh a| := by
    intro a ha ht
    obtain ⟨hl, hu⟩ := hcp_sinh_tiny ha ht
    rw [abs_of_neg (sub_neg.mpr hl), abs_of_pos (ha.trans hl)]
    norm_num
    linarith only [ha, hl, hu]
  rcases lt_trichotomy v 0 with hv | hv | hv
  · rw [abs_of_neg hv] at h
    simpa only [Real.sinh_neg, neg_sub_neg, abs_neg, abs_sub_comm] using pos (-v) (neg_pos.mpr hv) h
  · simp [hv]
  · exact pos v hv ((abs_of_pos hv) ▸ h)

private theorem cosh_small {v : ℝ} (h : |v| < 1 / 2 ^ 12) :
    |1 - Real.cosh v| ≤ ulp (Real.cosh v) := by
  refine le_trans ?_ (ulp_ge _)
  rw [abs_of_pos (Real.cosh_pos v), abs_of_nonpos (sub_nonpos.mpr (Real.one_le_cosh v))]
  by_cases hv : v = 0
  · norm_num [hv]
  · obtain ⟨hl, hu⟩ := hcp_cosh_tiny hv h
    norm_num
    linarith only [hl, hu]

private theorem sinhf_faithful (m : IR.Mode) : SinhSpec32 (sinhf_fn.runM m) 0 := by
  have p := Inst.sinhf_p0NoFma_any m
  have c := GenSinh.spec m
  have far : ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| ≤ 11719932 / 131072) →
      sinhf_fn.runM m x = Inst.sinhf_p0NoFma.fn.runM m x := fun x h => by
    rw [sinhf_runM]
    exact ite_eq_right fun e => h (near_bound e)
  have near : ∀ x : Binary32, ∀ P : Binary32 → Prop, P (Inst.sinhf_p0NoFma.fn.runM m x) →
      (Fin32 x → |val x| ≤ 11719932 / 131072 →
        P (if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
          then x else GenSinh.fn.runM m x)) → P (sinhf_fn.runM m x) := by
    intro x P hp hc
    rw [sinhf_runM]
    split
    next e => exact hc (near_bound e).1 (near_bound e).2
    next => exact hp
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, ?_, ?_, fun x hx => ?_,
    fun x fx h0 => ?_⟩
  · refine near x (fun y => Fin32 y ∧ |val y - Real.sinh (val x)| ≤
      2 ^ (0 : ℤ) * ulp (Real.sinh (val x))) (p.1 x fx hx) fun _ hb => ?_
    split
    next e =>
      rw [zpow_zero, one_mul]
      exact ⟨fx, sinh_small (tiny_bound e)⟩
    by_cases h0 : val x = 0
    · rw [c.2.2.2.2 x fx h0, h0, Real.sinh_zero, sub_zero, abs_zero, zpow_zero, one_mul]
      exact ⟨fx, (ulp_spec 0).elim fun c hc => hc.2.1 ▸ (two_zpow_pos c).le⟩
    · rw [zpow_zero, one_mul]
      exact Mathri.Exp2.isRound_err_ulp_abs (c.1 x fx h0) (abs_sinh_le hb)
  · refine near x (fun y => y = inf32) (p.2.1 x fx hx) fun _ hb => ?_
    have h1 := (le_abs_self _).trans (abs_sinh_le hb)
    exact absurd (hx.trans h1) (by norm_num [maxR, posMax_eq])
  · refine near x (fun y => y = ninf32) (p.2.2.1 x fx hx) fun _ hb => ?_
    have h1 := (neg_le_abs _).trans (abs_sinh_le hb)
    exact absurd ((le_neg_of_le_neg hx).trans h1) (by norm_num [maxR, posMax_eq])
  · rw [far inf32 fun h => absurd h.1 (by decide)]; exact p.2.2.2.1
  · rw [far ninf32 fun h => absurd h.1 (by decide)]; exact p.2.2.2.2.1
  · refine near x (fun y => ExecFloat.Binary.isNaN y = true) (p.2.2.2.2.2.1 x hx) fun fx _ => ?_
    exact (nan_not_fin hx fx).elim
  · refine near x (fun y => y = x) (p.2.2.2.2.2.2 x fx h0) fun _ _ => ?_
    split
    · rfl
    · exact c.2.2.2.2 x fx h0

def sinhf_p0 : CertifiedSinhf where
  fn := sinhf_fn
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.DirInst.sinhf_p0"
  sound := by
    have h := sinhf_faithful .nearest
    rwa [show sinhf_fn.runM .nearest = sinhf_fn.run from funext sinhf_fn.runM_nearest] at h

/-- **Faithful in every rounding mode.** -/
theorem sinhf_any (m : IR.Mode) : SinhSpec32 (sinhf_p0.fn.runM m) sinhf_p0.p :=
  sinhf_faithful m

private theorem coshf_faithful (m : IR.Mode) : CoshSpec32 (coshf_fn.runM m) 0 := by
  have p := Inst.coshf_p0NoFma_any m
  have c := GenCosh.spec m
  have far : ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| ≤ 11719932 / 131072) →
      coshf_fn.runM m x = Inst.coshf_p0NoFma.fn.runM m x := fun x h => by
    rw [coshf_runM]
    exact ite_eq_right fun e => h (near_bound e)
  have near : ∀ x : Binary32, ∀ P : Binary32 → Prop, P (Inst.coshf_p0NoFma.fn.runM m x) →
      (Fin32 x → |val x| ≤ 11719932 / 131072 →
        P (if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
          then (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) else GenCosh.fn.runM m x)) → P (coshf_fn.runM m x) := by
    intro x P hp hc
    rw [coshf_runM]
    split
    next e => exact hc (near_bound e).1 (near_bound e).2
    next => exact hp
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · refine near x (fun y => Fin32 y ∧ |val y - Real.cosh (val x)| ≤
      2 ^ (0 : ℤ) * ulp (Real.cosh (val x))) (p.1 x fx hx) fun _ hb => ?_
    rw [zpow_zero, one_mul]
    split
    next e =>
      refine ⟨one32_spec.1, ?_⟩
      rw [one32_spec.2]
      exact cosh_small (tiny_bound e)
    exact Mathri.Exp2.isRound_err_ulp (c.1 x fx) (Real.cosh_pos _).le
      (cosh_le hb)
  · refine near x (fun y => y = inf32) (p.2.1 x fx hx) fun _ hb => ?_
    exact absurd (hx.trans (cosh_le hb)) (by norm_num [maxR, posMax_eq])
  · refine near x (fun y => ExecFloat.Binary.isNaN y = true) (p.2.2.1 x hx) fun fx _ => ?_
    exact (nan_not_fin hx fx).elim
  · rw [far inf32 fun h => absurd h.1 (by decide)]; exact p.2.2.2.1
  · rw [far ninf32 fun h => absurd h.1 (by decide)]; exact p.2.2.2.2

def coshf_p0 : CertifiedCoshf where
  fn := coshf_fn
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.DirInst.coshf_p0"
  sound := by
    have h := coshf_faithful .nearest
    rwa [show coshf_fn.runM .nearest = coshf_fn.run from funext coshf_fn.runM_nearest] at h

/-- **Faithful in every rounding mode.** -/
theorem coshf_any (m : IR.Mode) : CoshSpec32 (coshf_p0.fn.runM m) coshf_p0.p :=
  coshf_faithful m

end Mathri.Sinh.F32.P0.DirInst
