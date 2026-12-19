/-
`logf_in` on the kernel of `logf_cr`, in every rounding mode (`lInCPFn_spec`), as `log2f_in`
(`Mathri.Log2.F32.IN.CellSpec`): the shell `Mathri.Log2.l2InMF` around the ends of the kernel's
binary64 `LN2·y2`, or of a listed one. The kernel's binary64 has the sign of `log x` and its
magnitude lies in the cell of `|log x|` in every mode (as `Mathri.Log.lcpE_main` shows for
`logf_cr`): far from the grid by the axiom `Mathri.TMD.logf_cell`, near it by the rational check of
`LCPOKE`. The exceptions of `logf_cr` and the inputs it evaluates in each mode are listed in `Ein`
with a binary64 strictly inside the cell. No other axiom.
-/
module

public import Mathri.Log2.F32.IN.CellSpec
public import Mathri.F32.EndsSel
public import Mathri.Log.F32.CR.CellPoly.Spec
public import Mathri.Log.Spec
import Mathri.Log2.F32.Spec
import Mathri.Log.F32.CR.CellPoly.Err
import Mathri.F64.Err
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (cpLook_some' notin_of_cover word32_toNat)

set_option maxRecDepth 8000

/-- A listed input: the ends of its binary64 enclose `g x` strictly in every mode, for a `g` with
the sign of `log x` whose magnitude, at least `2^-149`, lies in the listed cell. -/
private theorem lcpIn_exc2 {Ein near : List (ℕ × ℕ)} (hE : lcpExcOK Ein near = true) (m : Mode)
    {g : ℝ → ℝ}
    (hcell : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → (∀ k : ℤ, F32.val x ≠ 2 ^ k) →
      ∀ n, near.lookup (ExecFloat.Binary.toNatBits x) = some n →
        F32.g25 n < |g (F32.val x)| ∧ |g (F32.val x)| < F32.g25 (n + 1))
    (hsg : ∀ X : ℝ, 0 < X → (g X < 0 ↔ X < 1))
    (h149 : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.val x ≠ 1 →
      2 ^ (-149 : ℤ) ≤ |g (F32.val x)|)
    {x : Binary32} {p : ℕ × ℕ} (hp : p ∈ Ein)
    (hpx : BitVec.ofNat 32 p.1 = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) :
    F32.EnclX (F32.tail2FM m (f64w p.2)).1 (F32.tail2FM m (f64w p.2)).2.1 (g (F32.val x)) := by
  unfold lcpExcOK at hE
  have h := List.all_eq_true.1 hE p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp32, hnp⟩, hc⟩ := h
  have hxw : ExecFloat.Binary.toNatBits x = p.1 := by
    have := congrArg BitVec.toNat hpx
    rwa [word32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32, eq_comm] at this
  rw [← hxw] at hnp hc
  obtain ⟨hx, hpos, hnp'⟩ := cpNotPow2_spec hnp
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at hc
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none => rw [hl] at hc; exact absurd hc (by simp)
  | some n =>
  cases hq : ExecFloat.Binary.toRat? x with
  | none => rw [hl, hq] at hc; exact absurd hc (by simp)
  | some q =>
  rw [hl, hq] at hc
  have hxq : F32.val x = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
  have hm := List.all_eq_true.1 hc .nearest (mem_allModes .nearest)
  obtain ⟨fz, zs, zmax, z1, z2⟩ := cpInCellMS_nearest hm
  obtain ⟨c1, c2⟩ := hcell x hx hpos hnp' n hl
  have hx1 : F32.val x ≠ 1 := fun e => hnp' 0 (by rw [e]; norm_num)
  refine F32.tail2M_enclX_cell_signed m fz zmax (h149 x hx hpos hx1) ?_ z1 z2 c1 c2
  rw [zs, hsg _ hpos, hxq, decide_eq_true_iff]; norm_cast


private theorem cpTail2IR_evalM' (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : E = [] ∨ CellPoly.cpHashOK H E = true) (k : Exp [.u32, .f32] .f64) (ux : BitVec 32)
    (x : Binary32) :
    (F32.cpTail2IR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      F32.cpTail2FM m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  rcases hok with rfl | hok
  · rfl
  · exact F32.cpTail2IR_evalM m hok k ux (.cons x .nil)

/-- `logf_in` around the kernel of `logf_cr`, the ends from one comparison and two selects
(`Mathri.F32.cpTail2IR`). -/
def lInCPFn2 (W : L2Words) (C : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) :
    Fn1I :=
  ⟨name, l2InMIR (F32.cpTail2IR H E (lcpKerEIR W C))⟩

theorem lInCPFn2_runM (m : Mode) (W : L2Words) (C : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ CellPoly.cpHashOK H E = true) (name : String) (x : Binary32) :
    (lInCPFn2 W C E H name).runM m x =
      ((l2InMF (fun ux x => F32.cpTail2FM m E ux (lcpKerEM m W C x)) x).1,
        (l2InMF (fun ux x => F32.cpTail2FM m E ux (lcpKerEM m W C x)) x).2.1) := by
  have hk : ∀ (ux : BitVec 32) (x : Binary32), (lcpKerEIR W C).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = lcpKerEM m W C x := by
    intro ux x
    simp only [lcpKerEIR, Exp.evalM, lcpKerIR_evalM]
    rfl
  rw [Fn1I.runM, show (lInCPFn2 W C E H name).body =
      l2InMIR (F32.cpTail2IR H E (lcpKerEIR W C)) from rfl,
    l2InMIR_evalM m (bodyF := fun ux x => F32.cpTail2FM m E ux (lcpKerEM m W C x))
      (fun ux x => by rw [cpTail2IR_evalM' m hok, hk]) x]


/-- The margin `M·|log x|` of the axiom covers the kernel's error `B·|log x| + 16η`, with
`|log x| ≥ 0.69·2^-26`. -/
private theorem margin_ok' {d f a e H B M : ℝ} (hd : d ≤ e * f + 16 * H) (hH : H ≤ 1 / 2 ^ 200)
    (hf : a ≤ f) (ha : 69 / 100 * (1 / 2 ^ 26) ≤ a) (he : e ≤ B)
    (hB : (16 : ℝ) * (1 / 2 ^ 200) < (M - B) * (69 / 100 * (1 / 2 ^ 26))) (hBM : B ≤ M) :
    d < M * f := by
  have hf0 : 0 ≤ f := by linarith only [hf, ha]
  have h1 : e * f ≤ B * f := mul_le_mul_of_nonneg_right he hf0
  have h3 : (M - B) * (69 / 100 * (1 / 2 ^ 26)) ≤ (M - B) * f :=
    mul_le_mul_of_nonneg_left (by linarith only [hf, ha]) (by linarith only [hBM])
  have h5 : B * f + (M - B) * f = M * f := by ring
  have h6 : 16 * H ≤ 16 * (1 / 2 ^ 200) := by linarith only [hH]
  linarith only [hd, h1, hB, h3, h5, h6]

set_option maxHeartbeats 1000000 in
/-- **The ends of `logf_in`'s body** in the mode `m`, for a finite `x > 0` other than `1`. -/
theorem lInCP_body {W : L2Words} {C : CPWords} {c : CPC} {E near Ein : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {hard : List (ℕ × ℕ)} (h : LCPOKE W C c E near red hard)
    (hax : Mathri.TMD.LogfCell near) (hexc : lcpExcOK Ein near = true)
    (hcov : (hard.map Prod.fst ++ E.map Prod.fst).all (fun w => (Ein.map Prod.fst).contains w) = true)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) (hx1 : F32.val x ≠ 1) :
    F32.EnclX (F32.cpTail2FM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (lcpKerEM m W C x)).1
      (F32.cpTail2FM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (lcpKerEM m W C x)).2.1
      (Real.log (F32.val x)) := by
  have hla : 69 / 100 * (1 / 2 ^ 26) ≤ Real.log 2 * (1 / 2 ^ 26) :=
    mul_le_mul_of_nonneg_right log2_bounds.1 (by norm_num)
  have hfa : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.val x ≠ 1 →
      Real.log 2 * (1 / 2 ^ 26) ≤ |Real.log (F32.val x)| := fun x hx hpos hx1 => by
    rw [abs_log_eq]
    exact mul_le_mul_of_nonneg_left ((logb2_ok x hx hpos).2.2 hx1) (by linarith [log2_bounds.1])
  have h149 : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.val x ≠ 1 →
      (2 : ℝ) ^ (-149 : ℤ) ≤ |Real.log (F32.val x)| := fun x hx hpos hx1 =>
    le_trans (le_trans (by norm_num) hla) (hfa x hx hpos hx1)
  have hmaxR : (151 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have h150 := abs_log_le hx hpos
  unfold F32.cpTail2FM
  cases hl : cpLook Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    obtain ⟨p, hpE, hpu, hpz⟩ := cpLook_some' hl
    rw [← hpz]
    refine lcpIn_exc2 hexc m (fun x hx hpos hnp n hl => ?_) (fun X hX => log_neg_iff hX) h149
      hpE hpu
    have := hax x hx hpos (by simpa using hnp 0)
    rw [hl] at this; exact this
  | none =>
  have hnotin := notin_of_cover hcov hl
  set f := Real.log (F32.val x) with hfd
  have hax' := hax x hx hpos hx1
  have hf149 := h149 x hx hpos hx1
  have hfa' := hfa x hx hpos hx1
  cases hn : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hn] at hax'
    obtain ⟨n, h1, h2⟩ := hax'
    obtain ⟨fy, ey⟩ := lcpKerEM_err m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
    rw [← hfd] at ey h1 h2 hfa'
    have hf0 := abs_nonneg f
    set b := Mathri.TMD.logfCellB (F32.val x) with hbd
    have hb : |val (lcpKerEM m W C x) - f| < b := by
      rw [hbd, Mathri.TMD.logfCellB, ← hfd]
      split_ifs at ey ⊢
      · exact margin_ok' ey η_le hfa' hla (B := 12 / 2 ^ 52) le_rfl (by norm_num) (by norm_num)
      · exact margin_ok' ey η_le hfa' hla (B := 37 / 10 / 2 ^ 52) le_rfl (by norm_num) (by norm_num)
    have hbf : b ≤ |f| := by
      rw [hbd, Mathri.TMD.logfCellB, ← hfd]
      split_ifs <;> nlinarith only [hf0]
    have hb150 : |f| + b ≤ 151 := by
      rw [hbd, Mathri.TMD.logfCellB, ← hfd]
      split_ifs <;> nlinarith only [hf0, h150]
    exact F32.enclX2_of_margin m fy hb hbf (by linarith only [hb150, hmaxR]) hf149 h1 h2
  | some n =>
    rw [hn] at hax'
    obtain ⟨hv1, hv2⟩ := hax'
    obtain ⟨k, j, z, hj, hz1, hz2, hzx, hQ⟩ :=
      lcpKerEM_Q m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
    obtain ⟨fy, -⟩ := lcpKerEM_err m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
    obtain ⟨-, hysg, hy1, hy2, hymax⟩ := lcpNearOK_spec h.nearOK hn hnotin hj hz1 hz2 hzx hQ
    exact F32.tail2M_enclX_cell_signed m fy hymax hf149 (hysg.trans (log_neg_iff hpos).symm)
      hy1 hy2 hv1 hv2

/-- **The strict enclosure of `log x` in every mode**, from the checks of `logf_cr`, the axiom of
`logf_cr`, and the listed inputs `Ein`. -/
theorem lInCPFn_spec {W : L2Words} {C : CPWords} {c : CPC} {E near Ein : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {hard : List (ℕ × ℕ)} (h : LCPOKE W C c E near red hard)
    (hax : Mathri.TMD.LogfCell near) (hexc : lcpExcOK Ein near = true)
    (hcov : (hard.map Prod.fst ++ E.map Prod.fst).all (fun w => (Ein.map Prod.fst).contains w) = true)
    {H : ExHash} (hH : Ein = [] ∨ cpHashOK H Ein = true) (name : String) (m : Mode) :
    LogSpec32In ((lInCPFn2 W C Ein H name).runM m) := by
  have hrun := lInCPFn2_runM m W C hH name
  refine ⟨fun x hx hpos => ?_, l2InMF_ends hrun⟩
  rw [hrun]
  exact l2InMF_enclX Real.log_one (fun x hx hpos hx1 => lInCP_body h hax hexc hcov m hx hpos hx1)
    x hx hpos

end Mathri.Log
