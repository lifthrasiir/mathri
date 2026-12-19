/-
`log10f_in` on the kernel of `log10f_cr`, in every rounding mode (`lgInCPFn_spec`), as `log2f_in`
(`Mathri.Log2.F32.IN.CellSpec`): the shell `Mathri.Log2.l2InMF` around the ends of the kernel's
binary64 `LG2·y2` (`Mathri.Log10.lgcpKerM`), or of a listed one.

The kernel's binary64 has the sign of `log10 x` and its magnitude lies in the cell of `|log10 x|`
in every mode (as `Mathri.Log10.lgcp_main` shows for `log10f_cr`): far from the grid by the axiom
`Mathri.TMD.log10f_cell`, near it by the rational check of `LgCPOK`. The exceptions of `log10f_cr`
and the inputs it evaluates in each mode are listed in `Ex` with a binary64 strictly inside the
cell; the powers of ten `10^k`, `k = 1 … 10`, are listed after them with the binary64 `k`
(`Mathri.Log10.exactE`), whose ends are `[k, k]` (`Mathri.F32.tailM_exact`). No other axiom.
-/
module

public import Mathri.Log2.F32.IN.CellSpec
public import Mathri.Log10.F32.CR.Spec
public import Mathri.Log10.Spec
import Mathri.Log10.F32.Spec
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log10

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (cpLook_some' notin_of_cover word32_toNat)

set_option maxRecDepth 8000

/-- `log10f_in` around the kernel of `log10f_cr` (`Mathri.Log10.lgcpKerIR`), with the listed
inputs `E`. -/
abbrev lgInCPFn (W : L2Words) (C : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) :
    Fn1I :=
  l2InCPFnOf (lgcpKerIR W C) E H name

private theorem lgcpKerIR_evalM' (m : Mode) (W : L2Words) (C : CPWords) (ux : BitVec 32)
    (x : Binary32) :
    (lgcpKerIR W C).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      lgcpKerM m W C x := by
  simp only [lgcpKerIR, Exp.evalM, lcpKerIR_evalM]
  rfl

theorem lgInCPFn_runM (m : Mode) (W : L2Words) (C : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ CellPoly.cpHashOK H E = true) (name : String) (x : Binary32) :
    (lgInCPFn W C E H name).runM m x =
      ((l2InMF (fun ux x => F32.cpTailFM m E ux (lgcpKerM m W C x)) x).1,
        (l2InMF (fun ux x => F32.cpTailFM m E ux (lgcpKerM m W C x)) x).2.1) :=
  l2InCPFnOf_runM m (lgcpKerIR_evalM' m W C) hok name x

/-- A power of ten listed in `exactE`: its binary64 is `k = log10 x`, an integer `≤ 10`. -/
private theorem exact_val {x : Binary32} {p : ℕ × ℕ} (hp : p ∈ exactE)
    (hpx : BitVec.ofNat 32 p.1 = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) :
    ∃ k : ℕ, k ≤ 10 ∧ Fin64 (f64w p.2) ∧ val (f64w p.2) = k ∧ Real.logb 10 (F32.val x) = k := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
  have h := List.all_eq_true.1 exactOK_true e he
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx, hk64⟩, -⟩, -⟩ := h
  obtain ⟨-, vx⟩ := F32.of_decodes hx
  obtain ⟨fk, vk⟩ := F64.of_decodes hk64
  have hk10 : e.1 ≤ 10 ∧ e.2.1 < 2 ^ 32 := by
    unfold exact10 at he; simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hxw : ExecFloat.Binary.toNatBits x = e.2.1 := by
    have := congrArg BitVec.toNat hpx
    rwa [word32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk10.2, eq_comm] at this
  have hxe : x = ExecFloat.Binary.ofNatBits e.2.1 := by
    rw [← hxw, ExecFloat.Binary.ofNatBits_toNatBits]
  refine ⟨e.1, hk10.1, fk, by rw [vk]; push_cast; rfl, ?_⟩
  rw [hxe, vx]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- At a power of ten the ends of the listed binary64 `k` are `[k, k]` in every mode. -/
private theorem exact_encl (m : Mode) {x : Binary32} {p : ℕ × ℕ} (hp : p ∈ exactE)
    (hpx : BitVec.ofNat 32 p.1 = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) :
    F32.EnclX (F32.tailFM m (f64w p.2)).1 (F32.tailFM m (f64w p.2)).2.1
      (Real.logb 10 (F32.val x)) := by
  obtain ⟨k, hk, fv, vv, hl⟩ := exact_val hp hpx
  have hmaxR : (151 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hk' : (k : ℝ) ≤ 10 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have habs : |val (f64w p.2)| ≤ F32.maxR := by
    rw [vv, abs_of_nonneg hk0]; linarith only [hk', hmaxR]
  obtain ⟨hc, hcv⟩ := F32.rndM_roundAt m fv habs
  have hg : F32.OnGrid (val (f64w p.2)) := by
    have := F32.onGrid_of_int (k : ℤ) 0 (by rw [abs_lt]; constructor <;> push_cast <;> omega)
      (by norm_num)
    rw [vv]; simpa using this
  have hcy : F32.val (rndM m (f64w p.2)) = val (f64w p.2) := by
    rw [hcv]; exact Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m
  rw [hl, ← vv]
  exact F32.tailM_exact m fv hc hcv hg (by rw [hcy, sub_self, abs_zero]; positivity)

/-- The margin of the axiom covers the kernel's error `B·|log10 x| + 16η`, with
`|log10 x| ≥ 2^-26`. -/
private theorem margin_ok' {d f e H B M : ℝ} (hd : d ≤ e * f + 16 * H) (hH : H ≤ 1 / 2 ^ 200)
    (hf : 1 / 2 ^ 26 ≤ f) (he : e ≤ B)
    (hB : (16 : ℝ) * (1 / 2 ^ 200) < (M - B) * (1 / 2 ^ 26)) (hBM : B ≤ M) :
    d < M * f := by
  have hf0 : 0 ≤ f := le_trans (by norm_num) hf
  have h1 : e * f ≤ B * f := mul_le_mul_of_nonneg_right he hf0
  have h3 : (M - B) * (1 / 2 ^ 26) ≤ (M - B) * f :=
    mul_le_mul_of_nonneg_left hf (by linarith only [hBM])
  have h5 : B * f + (M - B) * f = M * f := by ring
  have h6 : 16 * H ≤ 16 * (1 / 2 ^ 200) := by linarith only [hH]
  linarith only [hd, h1, hB, h3, h5, h6]

set_option maxHeartbeats 1000000 in
/-- **The ends of `log10f_in`'s body** in the mode `m`, for a finite `x > 0` other than `1`. -/
theorem lgInCP_body {W : L2Words} {C : CPWords} {c : CPC} {Ec near Ex : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {hard : List (ℕ × ℕ)} (h : LgCPOK W C c Ec near red hard)
    (hax : Mathri.TMD.Log10fCell near) (hexc : lcpExcOK Ex near = true)
    (hcov : (hard.map Prod.fst ++ (Ec ++ exactE).map Prod.fst).all
      (fun w => ((Ex ++ exactE).map Prod.fst).contains w) = true)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) (hx1 : F32.val x ≠ 1) :
    F32.EnclX
      (F32.cpTailFM m (Ex ++ exactE) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (lgcpKerM m W C x)).1
      (F32.cpTailFM m (Ex ++ exactE) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (lgcpKerM m W C x)).2.1
      (Real.logb 10 (F32.val x)) := by
  have hfa : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.val x ≠ 1 →
      1 / 2 ^ 26 ≤ |Real.logb 10 (F32.val x)| := fun x hx hpos hx1 => (log10_ok x hx hpos).2.2 hx1
  have h149 : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.val x ≠ 1 →
      (2 : ℝ) ^ (-149 : ℤ) ≤ |Real.logb 10 (F32.val x)| := fun x hx hpos hx1 =>
    le_trans (by norm_num) (hfa x hx hpos hx1)
  have hmaxR : (151 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have h150 := abs_log10_le hx hpos
  have hcell : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → (∀ k : ℤ, F32.val x ≠ 2 ^ k) →
      ∀ n, near.lookup (ExecFloat.Binary.toNatBits x) = some n →
        F32.g25 n < |Real.logb 10 (F32.val x)| ∧ |Real.logb 10 (F32.val x)| < F32.g25 (n + 1) := by
    intro x hx hpos _ n hl
    have hne : ExecFloat.Binary.toNatBits x ∉ Mathri.TMD.log10fExact := by
      intro hm
      have := List.all_eq_true.1 h.exNear _ hm
      rw [hl] at this; simp at this
    have := hax x hx hpos hne
    rw [hl] at this; exact this
  unfold F32.cpTailFM
  cases hl : cpLook (Ex ++ exactE) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    obtain ⟨p, hpE, hpu, hpz⟩ := cpLook_some' hl
    rw [← hpz]
    rcases List.mem_append.1 hpE with hp | hp
    · exact lcpIn_exc hexc m hcell (fun X hX => log10_neg_iff hX) h149 hp hpu
    · exact exact_encl m hp hpu
  | none =>
  have hnotin := notin_of_cover hcov hl
  -- `x` is no power of ten
  have hnx : ExecFloat.Binary.toNatBits x ∉ Mathri.TMD.log10fExact := by
    rw [log10fExact_eq]
    intro hm
    rcases List.mem_cons.1 hm with h1 | h1
    · apply hx1
      obtain ⟨-, hv⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      rw [← h1, ExecFloat.Binary.ofNatBits_toNatBits] at hv
      rw [hv]; norm_num
    · rw [Bool.eq_false_iff] at hnotin
      apply hnotin
      rw [List.contains_iff_mem, List.mem_append, List.map_append, List.mem_append]
      exact .inr (.inr h1)
  set f := Real.logb 10 (F32.val x) with hfd
  have hax' := hax x hx hpos hnx
  have hf149 := h149 x hx hpos hx1
  have hfa' := hfa x hx hpos hx1
  cases hn : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hn] at hax'
    obtain ⟨n, h1, h2⟩ := hax'
    obtain ⟨fy, ey⟩ := lgcpKerM_err m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
    rw [← hfd] at ey h1 h2 hfa'
    have hf0 := abs_nonneg f
    set b := Mathri.TMD.log10fCellB (F32.val x) with hbd
    have hb : |val (lgcpKerM m W C x) - f| < b := by
      rw [hbd, Mathri.TMD.log10fCellB, ← hfd]
      split_ifs at ey ⊢
      · exact margin_ok' ey η_le hfa' (B := 12 / 2 ^ 52) le_rfl (by norm_num) (by norm_num)
      · exact margin_ok' ey η_le hfa' (B := 37 / 10 / 2 ^ 52) le_rfl (by norm_num) (by norm_num)
    have hbf : b ≤ |f| := by
      rw [hbd, Mathri.TMD.log10fCellB, ← hfd]
      split_ifs <;> nlinarith only [hf0]
    have hb150 : |f| + b ≤ 151 := by
      rw [hbd, Mathri.TMD.log10fCellB, ← hfd]
      split_ifs <;> nlinarith only [hf0, h150]
    exact F32.enclX_of_margin m fy hb hbf (by linarith only [hb150, hmaxR]) hf149 h1 h2
  | some n =>
    rw [hn] at hax'
    obtain ⟨hv1, hv2⟩ := hax'
    obtain ⟨k, j, z, hj, hz1, hz2, hzx, hQ⟩ :=
      lgcpKerM_Q m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
    obtain ⟨fy, -⟩ := lgcpKerM_err m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
    obtain ⟨-, hysg, hy1, hy2, hymax⟩ := lcpNearOK_spec h.nearOK hn hnotin hj hz1 hz2 hzx hQ
    exact F32.tailM_enclX_cell_signed m fy hymax hf149 (hysg.trans (log10_neg_iff hpos).symm)
      hy1 hy2 hv1 hv2

/-- **The strict enclosure of `log10 x` in every mode**, from the checks of `log10f_cr`, the axiom
of `log10f_cr`, and the listed inputs `Ex ++ exactE`. -/
theorem lgInCPFn_spec {W : L2Words} {C : CPWords} {c : CPC} {Ec near Ex : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {hard : List (ℕ × ℕ)} (h : LgCPOK W C c Ec near red hard)
    (hax : Mathri.TMD.Log10fCell near) (hexc : lcpExcOK Ex near = true)
    (hcov : (hard.map Prod.fst ++ (Ec ++ exactE).map Prod.fst).all
      (fun w => ((Ex ++ exactE).map Prod.fst).contains w) = true)
    {H : ExHash} (hH : cpHashOK H (Ex ++ exactE) = true) (name : String) (m : Mode) :
    Log10Spec32In ((lgInCPFn W C (Ex ++ exactE) H name).runM m) := by
  have hrun := lgInCPFn_runM m W C (Or.inr hH) name
  refine ⟨fun x hx hpos => ?_, l2InMF_ends hrun⟩
  rw [hrun]
  exact l2InMF_enclX Real.logb_one
    (fun x hx hpos hx1 => lgInCP_body h hax hexc hcov m hx hpos hx1) x hx hpos

end Mathri.Log10
