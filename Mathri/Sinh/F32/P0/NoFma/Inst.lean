/-
The FMA-free binary32 `sinhf`, `coshf` and `tanhf` with one binary64 kernel and no table
(`Mathri.Sinh.nfSinhfFn`, …), faithful in round-to-nearest: the kernels are within `2^-28`,
`2^-29` and `2^-26` relative (`nfSinhA_spec`, `nfCoshA_spec`, `nfTanhA_spec`), and the shells of
`Mathri.Sinh.F32.Spec` round them faithfully.
-/
module

public import Mathri.Sinh.F32.P0.NoFma.Fn
public import Mathri.Sinh.Spec
import Mathri.Sinh.F32.P0.NoFma.TanhKernel
import Mathri.Sinh.F32.Spec
import Mathri.Sinh.F32.Kernel
import Mathri.Atan.F32.Arc
import Mathri.F32.Dual
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Sinh.F32.P0.NoFma.Inst

open FloatLib.Floats Mathri.Sinh Mathri.F64
open Mathri.F32 (wordOf)

/-- `|x|` as the binary64 `a` of the kernels. -/
private theorem nf_a {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    Fin64 (F32.ofW (wordOf x &&& 0x7fffffff#32)) ∧
      val (F32.ofW (wordOf x &&& 0x7fffffff#32)) = |F32.val x| ∧ 1 / 2 ^ 149 ≤ |F32.val x| := by
  obtain ⟨f, v⟩ := Mathri.Atan.ofW_spec hx
  refine ⟨f, v, ?_⟩
  have := F32.min_le_abs_val hx h0
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at this
  exact this

private theorem sinhf_zero : Mathri.Atan.ZeroOK (sinhfG nfSinhK []) = true := by
  float_decide [Mathri.Atan.ZeroOK, sinhfG, nfSinhK, nfSinhA, nfA, nfB, nfC, nfS, nfCP, nfSP, nfR,
    nfT, nfK, nfHi, nfLo, F32.ofW]

private theorem tanhf_zero : Mathri.Atan.ZeroOK (tanhfG nfTanhK []) = true := by
  float_decide [Mathri.Atan.ZeroOK, tanhfG, nfTanhK, nfSinhK, nfCoshK, nfSinhA, nfCoshA, nfA, nfB,
    nfC, nfS, nfCP, nfSP, nfR, nfT, nfK, nfHi, nfLo, F32.ofW]

/-- `sinhf`, faithful in round-to-nearest. -/
def sinhf_p0 : CertifiedSinhf where
  fn := nfSinhfFn "mathri_sinhf_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.NoFma.Inst.sinhf_p0"
  sound := by
    rw [show (nfSinhfFn "mathri_sinhf_p0").run = sinhfG nfSinhK [] from funext (nfSinhfFn_run _)]
    refine sinhfG_faithful (fun x hx hs h0 => ?_) sinhf_zero
    obtain ⟨fa, va, hmin⟩ := nf_a hx h0
    obtain ⟨f1, e1, o1⟩ := nfSinhA_spec fa (va ▸ hmin) (va ▸ hs)
    rw [va] at e1
    have hs0 : 0 ≤ Real.sinh |F32.val x| := Real.sinh_nonneg_iff.2 (abs_nonneg _)
    exact ⟨f1, e1.trans (by linarith only [hs0]), o1⟩

/-- `coshf`, faithful in round-to-nearest. -/
def coshf_p0 : CertifiedCoshf where
  fn := nfCoshfFn "mathri_coshf_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.NoFma.Inst.coshf_p0"
  sound := by
    rw [show (nfCoshfFn "mathri_coshf_p0").run = coshfG nfCoshK [] from funext (nfCoshfFn_run _)]
    refine coshfG_faithful (fun x hx hs => ?_)
    obtain ⟨fa, va⟩ := Mathri.Atan.ofW_spec hx
    obtain ⟨f1, e1, o1⟩ := nfCoshA_spec fa (va ▸ abs_nonneg _) (va ▸ hs)
    rw [va, Real.cosh_abs] at e1
    have hc0 : 0 ≤ Real.cosh (F32.val x) := (Real.cosh_pos _).le
    exact ⟨f1, e1.trans (by linarith only [hc0]), o1⟩

/-- `tanhf`, faithful in round-to-nearest. -/
def tanhf_p0 : CertifiedTanhf where
  fn := nfTanhfFn "mathri_tanhf_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.NoFma.Inst.tanhf_p0"
  sound := by
    rw [show (nfTanhfFn "mathri_tanhf_p0").run = tanhfG nfTanhK [] from funext (nfTanhfFn_run _)]
    refine tanhfG_faithful (fun x hx hw h0 => ?_) tanhf_zero
    obtain ⟨fa, va, hmin⟩ := nf_a hx h0
    have h10 : |F32.val x| ≤ 10 := by
      rw [F32.ax_toNat] at hw
      have hc := F32.word_cmp32 hx (c := 0x41200000) (by norm_num)
      have hwd : F32.wordAbs32 0x41200000 = 10 := by unfold F32.wordAbs32; norm_num
      rw [hwd] at hc
      exact (hc.1 hw).le
    have := nfTanhA_spec fa (va ▸ hmin) (va ▸ h10)
    rwa [va] at this

end Mathri.Sinh.F32.P0.NoFma.Inst

