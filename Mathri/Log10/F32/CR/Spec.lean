/-
`mathri_log10f_cr` with one polynomial (`Mathri.Log10.lgcpFn`) rounds `log10 x` correctly in every
rounding mode, under the axiom `Mathri.TMD.log10f_cell` (`lgcpFn_spec`), as `mathri_logf_cr`
(`Mathri.Log.F32.CR.CellPoly.Spec`).

The kernel is that of `mathri_log2f_cr` times `LG2 = RN(log10 2)` (`Mathri.Log10.lgcpKerM_err`). For
a finite `x > 0`:
* at `x = 1` the shell returns `+0`, the rounding of `0` in every mode;
* at `x = 10^k`, `k = 1 … 10`, an exception returns the binary64 `k`, which rounds to `k` in every
  mode (`exactOK`), and `log10 x = k`;
* at another exception, the listed binary64 lies in the cell of `log10 x` (`Mathri.Log2.lcpExcOK`);
* at an input of the axiom's list, the kernel's result lies in the cell of `log10 x`: by the
  rational check of `LG2·Q`, `Q` the real result of `log2f`'s kernel, and its error (`lcpNearOK`
  with `lgS`), or by evaluation in each mode (`lcpHardEval`);
* at every other input, the kernel is within `12·2^-52·|log10 x|` of `log10 x` near `1` and
  `3.7·2^-52·|log10 x|` elsewhere, less than the axiom's margin `2^-48·|log10 x|` and
  `2^-50·|log10 x|`, so in the cell of `log10 x` with its sign.
-/
module

public import Mathri.Log10.F32.CR.Err
public import Mathri.Log10.F32.CR.TMD
public import Mathri.Log2.F32.CR.CellPoly.Shell
public import Mathri.Log2.F32.CR.CellPoly.Poly
public import Mathri.Log10.Spec
import Mathri.Log10.F32.Spec
import Mathri.Log10.Real
import Mathri.F64.Err
import Mathri.F32.Bits
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Log10

open Mathri.Log2 Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The promise in every mode -/

/-- What `mathri_log10f_cr` promises in the mode `m`: on every finite positive input the rounding
of `log10 x` in `m` (`F32.IsRound`; at `x = 1`, `+0`), and the special inputs. -/
def Log10Spec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.IsRound m (Real.logb 10 (F32.val x)) (f x)) ∧
  Log2SpecEnds32 f

/-- **Round-to-nearest**: a function that rounds `log10 x` in `.nearest` keeps the family's promise
`.cr` (`Log10Spec32CR`). -/
theorem log10Spec32CR_of_RM {f : Binary32 → Binary32} (h : Log10Spec32RM .nearest f) :
    Log10Spec32CR f := by
  refine ⟨fun x hx hpos => ?_, h.2⟩
  have hr := h.1 x hx hpos
  unfold F32.IsRound at hr
  rw [ite_eq_left (roundAt_le_max ((abs_log10_le hx hpos).trans (by norm_num)))] at hr
  exact ⟨hr.1, hr.2.1⟩

/-! ## The exact results -/

/-- The powers of ten `10^k`, `k = 1 … 10`: `(k, word of 10^k, word of the binary64 k, word of the
binary32 k)`. -/
def exact10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 0x41200000, 0x3ff0000000000000, 0x3f800000), (2, 0x42c80000, 0x4000000000000000, 0x40000000),
   (3, 0x447a0000, 0x4008000000000000, 0x40400000), (4, 0x461c4000, 0x4010000000000000, 0x40800000),
   (5, 0x47c35000, 0x4014000000000000, 0x40a00000), (6, 0x49742400, 0x4018000000000000, 0x40c00000),
   (7, 0x4b189680, 0x401c000000000000, 0x40e00000), (8, 0x4cbebc20, 0x4020000000000000, 0x41000000),
   (9, 0x4e6e6b28, 0x4022000000000000, 0x41100000), (10, 0x501502f9, 0x4024000000000000, 0x41200000)]

/-- Their exceptions: the word of `10^k` and that of the binary64 `k`. -/
def exactE : List (ℕ × ℕ) := exact10.map fun e => (e.2.1, e.2.2.1)

/-- The check of `exact10`: the words decode to `10^k` and `k`, and the binary64 `k` rounds to the
binary32 `k` in every mode. -/
def exactOK : Bool :=
  exact10.all fun e =>
    F32.decodes e.2.1 ((10 : ℚ) ^ e.1) && decodes e.2.2.1 e.1 && F32.decodes e.2.2.2 e.1 &&
      allModes.all fun m => ExecFloat.Binary.toNatBits (rndM m (f64w e.2.2.1)) == e.2.2.2

set_option maxRecDepth 100000 in
theorem exactOK_true : exactOK = true := by decide +kernel

/-- The rounding of the value `v` of a finite binary32 `y ≥ 1` is `y` in every mode. -/
private theorem isRound_exact (m : Mode) {y : Binary32} (hy : F32.Fin32 y) (h1 : 1 ≤ F32.val y) :
    F32.IsRound m (F32.val y) y := by
  have h0 : Model.roundAt F32.fmt (F32.val y) m = F32.val y :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 (F32.onGrid_val hy)) _
  unfold F32.IsRound
  rw [h0, ite_eq_left (F32.abs_val_le_max hy)]
  exact ⟨hy, rfl, fun h => by linarith⟩

/-- **An exact exception** gives the rounding of `log10 x = k` in every mode. -/
theorem exact_exc (m : Mode) {x : Binary32} {p : ℕ × ℕ} (hp : p ∈ exactE)
    (hpx : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 32 p.1) :
    F32.IsRound m (Real.logb 10 (F32.val x)) (rndM m (f64w p.2)) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
  have h := List.all_eq_true.1 exactOK_true e he
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx, -⟩, hk⟩, hm⟩ := h
  obtain ⟨-, vx⟩ := F32.of_decodes hx
  obtain ⟨fk, vk⟩ := F32.of_decodes hk
  have hw : e.2.1 < 2 ^ 32 := by
    have := (ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits e.2.1 : Binary32)).toNatBits_lt_two_pow
    by_contra hc
    revert hx; unfold exact10 at he; simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hc
  have hxw : ExecFloat.Binary.toNatBits x = e.2.1 := by
    have := congrArg BitVec.toNat hpx
    rwa [Mathri.F32.word32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this
  have hxe : x = ExecFloat.Binary.ofNatBits e.2.1 := by
    rw [← hxw, ExecFloat.Binary.ofNatBits_toNatBits]
  have hr : rndM m (f64w e.2.2.1) = ExecFloat.Binary.ofNatBits e.2.2.2 := by
    have := List.all_eq_true.1 hm m (mem_allModes m)
    rw [beq_iff_eq] at this
    rw [← this, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hr, hxe, vx]
  have hl : Real.logb 10 (((10 : ℚ) ^ e.1 : ℚ) : ℝ) = (e.1 : ℝ) := by
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have vk' : ((e.1 : ℕ) : ℝ) = F32.val (ExecFloat.Binary.ofNatBits e.2.2.2 : Binary32) := by
    rw [vk]; push_cast; rfl
  rw [hl, vk']
  refine isRound_exact m fk ?_
  rw [← vk']
  unfold exact10 at he; simp at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-! ## The checks of an instance -/

/-- The checks of one instance of `mathri_log10f_cr`, beside the axiom: those of `mathri_logf_cr`
(`Mathri.Log.LCPOKE`) for the exceptions `Ec` of the polynomial, with the exact exceptions
`exactE` after them, and no power of ten in the axiom's list. -/
structure LgCPOK (W : L2Words) (C : CPWords) (c : CPC) (Ec near : List (ℕ × ℕ))
    (red : List (ℕ × (ℤ × ℕ))) (hard : List (ℕ × ℕ)) : Prop where
  tab : l2TabOK W.R W.Lh W.Ll = true
  inst : CPInst C c
  poly : CPPolyOK c
  nearOK : lcpNearOK W c lgS near red (hard.map Prod.fst ++ (Ec ++ exactE).map Prod.fst) = true
  excOK : lcpExcOK Ec near = true
  hardCell : lcpExcOK hard near = true
  hardEval : ∀ m : Mode, lcpHardEval m (lgcpKerM m W C) hard = true
  exNear : (Mathri.TMD.log10fExact.all fun w => (near.lookup w).isNone) = true

/-! ## The program -/

theorem log10_neg_iff {X : ℝ} (hX : 0 < X) : Real.logb 10 X < 0 ↔ X < 1 :=
  Real.logb_neg_iff (by norm_num) hX

theorem log10fExact_eq : Mathri.TMD.log10fExact = 0x3f800000 :: exactE.map Prod.fst := rfl

/-- The margin of the axiom covers the kernel's error, with `|log10 x| ≥ 2^-27`. -/
private theorem margin_ok {d f a e H : ℝ} (hd : d ≤ e * f + 16 * H) (hH : H ≤ 1 / 2 ^ 200)
    (hf : a ≤ f) (ha : 1 / 2 ^ 27 ≤ a) (he : e ≤ 37 / 10 / 2 ^ 52) :
    d < 1 / 2 ^ 50 * f := by
  have h1 : e * f ≤ 37 / 10 / 2 ^ 52 * f :=
    mul_le_mul_of_nonneg_right he (by linarith only [hf, ha])
  have h2 : (16 : ℝ) * H < (1 / 2 ^ 50 - 37 / 10 / 2 ^ 52) * (1 / 2 ^ 27) := by
    have : (16 : ℝ) * (1 / 2 ^ 200) < (1 / 2 ^ 50 - 37 / 10 / 2 ^ 52) * (1 / 2 ^ 27) := by
      norm_num
    linarith only [this, hH]
  have h3 : (1 / 2 ^ 50 - 37 / 10 / 2 ^ 52) * (1 / 2 ^ 27) ≤
      (1 / 2 ^ 50 - 37 / 10 / 2 ^ 52) * f :=
    mul_le_mul_of_nonneg_left (by linarith only [hf, ha]) (by norm_num)
  have h4 : 37 / 10 / 2 ^ 52 * f + (1 / 2 ^ 50 - 37 / 10 / 2 ^ 52) * f = 1 / 2 ^ 50 * f := by ring
  linarith only [hd, h1, h2, h3, h4]

private theorem margin_ok_near {d f a e H : ℝ} (hd : d ≤ e * f + 16 * H) (hH : H ≤ 1 / 2 ^ 200)
    (hf : a ≤ f) (ha : 1 / 2 ^ 27 ≤ a) (he : e ≤ 12 / 2 ^ 52) :
    d < 1 / 2 ^ 48 * f := by
  have h1 : e * f ≤ 12 / 2 ^ 52 * f :=
    mul_le_mul_of_nonneg_right he (by linarith only [hf, ha])
  have h2 : (16 : ℝ) * H < (1 / 2 ^ 48 - 12 / 2 ^ 52) * (1 / 2 ^ 27) := by
    have : (16 : ℝ) * (1 / 2 ^ 200) < (1 / 2 ^ 48 - 12 / 2 ^ 52) * (1 / 2 ^ 27) := by
      norm_num
    linarith only [this, hH]
  have h3 : (1 / 2 ^ 48 - 12 / 2 ^ 52) * (1 / 2 ^ 27) ≤
      (1 / 2 ^ 48 - 12 / 2 ^ 52) * f :=
    mul_le_mul_of_nonneg_left (by linarith only [hf, ha]) (by norm_num)
  have h4 : 12 / 2 ^ 52 * f + (1 / 2 ^ 48 - 12 / 2 ^ 52) * f = 1 / 2 ^ 48 * f := by ring
  linarith only [hd, h1, h2, h3, h4]

set_option maxHeartbeats 1000000 in
/-- **The kernel path**: on a finite `x > 0` other than `1`, the exceptions around the rounded
kernel give the rounding of `log10 x` in `m`. -/
theorem lgcp_main {W : L2Words} {C : CPWords} {c : CPC} {Ec near : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {hard : List (ℕ × ℕ)} (h : LgCPOK W C c Ec near red hard)
    (hax : Mathri.TMD.Log10fCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hpos : 0 < F32.val x) (hx1 : F32.val x ≠ 1) :
    F32.IsRound m (Real.logb 10 (F32.val x))
      (cpExc m (Ec ++ exactE) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (rndM m (lgcpKerM m W C x))) := by
  have hsg : ∀ X : ℝ, 0 < X → (Real.logb 10 X < 0 ↔ X < 1) := fun X hX => log10_neg_iff hX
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
  rcases cpExc_cases m (Ec ++ exactE) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    (rndM m (lgcpKerM m W C x)) with ⟨he, hnE⟩ | ⟨p, hp, hpx, he⟩
  swap
  · rw [he]
    rcases List.mem_append.1 hp with hp | hp
    · exact lcp_exc h.excOK m hcell hsg hp hpx
    · exact exact_exc m hp hpx
  rw [he]
  -- `x` is no power of ten
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hnx : ExecFloat.Binary.toNatBits x ∉ Mathri.TMD.log10fExact := by
    rw [log10fExact_eq]
    intro hm
    rcases List.mem_cons.1 hm with h1 | h1
    · apply hx1
      obtain ⟨-, hv⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      rw [← h1, ExecFloat.Binary.ofNatBits_toNatBits] at hv
      rw [hv]; norm_num
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 h1
      exact hnE p (List.mem_append_right _ hp) (by rw [hpe])
  have h150 := abs_log10_le hx hpos
  have hfa : 1 / 2 ^ 26 ≤ |Real.logb 10 (F32.val x)| := (log10_ok x hx hpos).2.2 hx1
  have hla : (1 : ℝ) / 2 ^ 27 ≤ 1 / 2 ^ 26 := by norm_num
  set f := Real.logb 10 (F32.val x) with hfd
  have hax' := hax x hx hpos hnx
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hax'
    obtain ⟨n, h1, h2⟩ := hax'
    obtain ⟨fy, ey⟩ := lgcpKerM_err m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
    rw [← hfd] at ey h1 h2
    have hf0 := abs_nonneg f
    set b := Mathri.TMD.log10fCellB (F32.val x) with hbd
    have hb : |val (lgcpKerM m W C x) - f| < b := by
      rw [hbd, Mathri.TMD.log10fCellB, ← hfd]
      split_ifs at ey ⊢
      · exact margin_ok_near ey η_le hfa hla le_rfl
      · exact margin_ok ey η_le hfa hla le_rfl
    have hbf : b ≤ |f| := by
      rw [hbd, Mathri.TMD.log10fCellB, ← hfd]
      split_ifs <;> nlinarith only [hf0]
    have hb150 : |f| + b ≤ 151 := by
      rw [hbd, Mathri.TMD.log10fCellB, ← hfd]
      split_ifs <;> nlinarith only [hf0, h150]
    exact isRound_of_margin m fy hb hbf hb150 h1 h2
  | some n =>
    rw [hl] at hax'
    obtain ⟨hv1, hv2⟩ := hax'
    by_cases hh : ExecFloat.Binary.toNatBits x ∈ hard.map Prod.fst
    · -- evaluated in each mode
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hh
      rw [lcp_hardEq (h.hardEval m) hp hpx]
      exact lcp_exc h.hardCell m hcell hsg hp (by rw [hpx])
    · -- the rational check
      have hs : (hard.map Prod.fst ++ (Ec ++ exactE).map Prod.fst).contains
          (ExecFloat.Binary.toNatBits x) = false := by
        rw [Bool.eq_false_iff]
        intro hc
        rw [List.contains_iff_mem, List.mem_append] at hc
        rcases hc with hc | hc
        · exact hh hc
        · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hc
          apply hnE p hp
          rw [hpe]
      obtain ⟨k, j, z, hj, hz1, hz2, hzx, hQ⟩ :=
        lgcpKerM_Q m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
      obtain ⟨fy, -⟩ := lgcpKerM_err m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
      obtain ⟨hy0, hysg, hy1, hy2, hymax⟩ := lcpNearOK_spec h.nearOK hl hs hj hz1 hz2 hzx hQ
      exact F32.isRound_of_cell_signed m n fy hy0 (hysg.trans (hsg _ hpos).symm) hymax hy1 hy2
        hv1 hv2

/-- **`mathri_log10f_cr` rounds `log10 x` correctly in every mode**, under
`Mathri.TMD.log10f_cell` for the list `near`. -/
theorem lgcpFn_spec {W : L2Words} {C : CPWords} {c : CPC} {Ec near : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {hard : List (ℕ × ℕ)} {H : ExHash}
    (h : LgCPOK W C c Ec near red hard) (hH : cpHashOK H (Ec ++ exactE) = true)
    (hax : Mathri.TMD.Log10fCell near) (name : String) (m : Mode) :
    Log10Spec32RM m ((lgcpFn W C (Ec ++ exactE) H name).runM m) := by
  have hrun : (lgcpFn W C (Ec ++ exactE) H name).runM m = lcpShell m (Ec ++ exactE) (lgcpKerM m W C) :=
    funext (lgcpFn_runM m W C (Or.inr hH) name)
  rw [hrun]
  exact ⟨fun x hx hpos => lcpShell_pos m _ _ hx hpos (Real.logb_one)
    (fun hx1 => lgcp_main h hax m hx hpos hx1), lcpShell_ends m _ _⟩

end Mathri.Log10
