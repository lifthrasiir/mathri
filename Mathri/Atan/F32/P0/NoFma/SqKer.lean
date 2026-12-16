/-
The kernels of the FMA-free binary32 `asinf_p0` and `acosf_p0` (`Mathri.Atan.F32.P0.NoFma.SqFn`)
are within `2^-26` of `arcsin |x|` and `arccos x`, relatively, in round-to-nearest
(`nfAsinK_spec`, `nfAcosK_spec`), by the proofs of `Mathri.Atan.F32.P0.SqKer` for any core step
and last operation: the step `u + (u·w)·P̃(w)` is within `2^-52·u + 2^-190` of `u + u·w·P(w)`
(`Mathri.Atan.nf_t`, with `P̃` within `2^-53.7` of `P`), and `t·k` is exact for `k = ±1, ±2`, so
`RN(t·k) + c` rounds `t·k + c` once.
-/
module

public import Mathri.Atan.F32.P0.NoFma.SqFn
public import Mathri.Atan.F32.P0.SqKer
import Mathri.Atan.F32.P0.SqApprox
import Mathri.Atan.F32.NoFma.Eval
import Mathri.Atan.F64.P0.SqFn
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats Mathri.Sinh Mathri.Atan.F32.P0.SqData
  Mathri.Atan.F32.P0.NoFma.SqPoly
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

private theorem nfStep_ok : SfStepOK nfStep := fun {u w} fu fw hu0 hu1 hw0 hw1 => by
  obtain ⟨fp, ep⟩ := nfSqPoly_err fw hw0 hw1
  have hP := sfP_le hw0 hw1
  obtain ⟨f, e⟩ := nf_t (C := 1 / 2 ^ 52) fu fw fp hu0 (hu1.trans (by norm_num)) hw0 hw1
    (by norm_num) ep hP (by norm_num) (by norm_num)
  exact ⟨f, e.trans_eq (by ring)⟩

/-- `t·k` is exact for `k = ±1, ±2`. -/
private theorem mul_k {t k : Binary64} (ft : Fin64 t) (fk : Fin64 k) (ht : |val t| ≤ 1)
    (hk : val k = 1 ∨ val k = -1 ∨ val k = 2 ∨ val k = -2) :
    Fin64 (t * k) ∧ val (t * k) = val t * val k := by
  have hk2 : |val k| ≤ 2 := by rcases hk with h | h | h | h <;> rw [h] <;> norm_num
  obtain ⟨f, -, -⟩ := rn_mul ft fk ht hk2 (by norm_num)
  refine ⟨f, mul_exact f ?_⟩
  obtain ⟨m, e, hv, hm, he⟩ := onGrid_val ft
  have hm' : |(-m : ℤ)| < 2 ^ 53 := by rwa [abs_neg]
  rcases hk with h | h | h | h <;> rw [h, hv]
  · exact ⟨m, e, by ring, hm, he⟩
  · exact ⟨-m, e, by push_cast; ring, hm', he⟩
  · exact ⟨m, e + 1, by rw [zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩
  · exact ⟨-m, e + 1, by push_cast; rw [zpow_add_one₀ (by norm_num)]; ring, hm', by omega⟩

private theorem nfLast_ok : SfLastOK nfLast := fun {t k c} ft fk fc ht hk hc => by
  obtain ⟨fm, vm⟩ := mul_k ft fk ht hk
  have hk2 : |val k| ≤ 2 := by rcases hk with h | h | h | h <;> rw [h] <;> norm_num
  have bm : |val (t * k)| ≤ 2 := by
    rw [vm, abs_mul]; nlinarith only [ht, hk2, abs_nonneg (val t), abs_nonneg (val k)]
  obtain ⟨f, e, -⟩ := rn_add fm fc bm hc (by norm_num)
  have e' := weaken_η e
  rw [vm] at e'
  exact ⟨f, by unfold nfLast; linarith only [e']⟩

/-- **The FMA-free `asin` kernel**: within `2^-26·arcsin |x|` of `arcsin |x|`, for
`2^-12 ≤ |x| ≤ 1`. -/
theorem nfAsinK_spec {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1)
    (h12 : 1 / 2 ^ 12 ≤ |F32.val x|) :
    Fin64 (sfAsinKG nfStep nfLast (wordOf x &&& 0x7fffffff#32)) ∧
      |val (sfAsinKG nfStep nfLast (wordOf x &&& 0x7fffffff#32)) - Real.arcsin (|F32.val x|)| ≤
        Real.arcsin |F32.val x| / 2 ^ 26 :=
  sfAsinKG_spec nfStep_ok nfLast_ok
    (by float_decide [sfAsinKG, sfCoreG, nfStep, nfLast, sfLo, sfW, nfSqPoly, Mathri.F32.ofW,
      Mathri.F64.extF]) hx h1 h12

/-- **The FMA-free `acos` kernel**: within `2^-26·arccos x` of `arccos x`, for `|x| ≤ 1`. -/
theorem nfAcosK_spec {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) :
    Fin64 (sfAcosKG nfStep nfLast (wordOf x)) ∧
      |val (sfAcosKG nfStep nfLast (wordOf x)) - Real.arccos (F32.val x)| ≤
        Real.arccos (F32.val x) / 2 ^ 26 :=
  sfAcosKG_spec nfStep_ok nfLast_ok
    (by float_decide [sfAcosKG, sfAcosKk, sfAcosKc, sfCoreG, nfStep, nfLast, sfLo, sfW,
      nfSqPoly, Mathri.F32.ofW, Mathri.F64.extF])
    (by float_decide [sfAcosKG, sfAcosKk, sfAcosKc, sfCoreG, nfStep, nfLast, sfLo, sfW,
      nfSqPoly, Mathri.F32.ofW, Mathri.F64.extF]) hx h1

end Mathri.Atan
