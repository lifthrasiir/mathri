/-
`mathri_exp10m1f_in` (`Mathri.Exp10m1.x1InFn`) keeps `Exp10m1Spec32In` in every rounding mode
(`x1InFn_spec`), on the axiom of `mathri_exp10m1f_cr`, `Mathri.TMD.exp10m1f_cell`, alone, with the
exceptions of `mathri_exp10m1f_cr` as its listed inputs (`X1CROK`):

* the body (`x1In_body`), for `x ≠ 0` with `-8 ≤ x < 0x1.344136p5`: an integer `1 … 7` is listed
  with `10^x - 1` itself, a binary32, whose ends are `[10^x - 1, 10^x - 1]`
  (`Mathri.F32.tailM_exact`); an input the axiom lists is listed with a binary64 strictly inside the
  cell of `|10^x - 1|`, with its sign (`Mathri.F32.tailM_enclX_cell_signed`); every other input is
  far from the 25-bit grid by the axiom, and the kernel's binary64, within the axiom's margin, lies
  in the same cell (`Mathri.F32.tail2M_enclX_cell_signed`);
* below `-8`, `10^x - 1` lies in `(-1, -1 + 2^-25)`; from `0x1.344136p5` up at or above `2^128`;
  at `±0` it is `0`.
-/
module

public import Mathri.Exp10m1.F32.IN.Fn
public import Mathri.Exp10m1.F32.CR.Spec
public import Mathri.Exp10m1.Spec
import Mathri.Exp10m1.F32.Kernel
import Mathri.Exp10m1.F32.Range
import Mathri.Exp10m1.Real
import Mathri.Exp2.F32.IN.Spec
import Mathri.F32.CellInSigned
import Mathri.F32.CellSign
import Mathri.F32.EndsSel
import Mathri.F32.EndsX
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Ends32 endsW endsW_eq cpTailXFM inf32 ninf32)

set_option exponentiation.threshold 2000

/-- The sign of a finite binary32 from its word. -/
private theorem neg_iff_word' {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.val x < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
  obtain ⟨h1, h2, -, -⟩ := F32.val_word_sign x hx
  constructor
  · intro h; by_contra h'; have := h1 (by omega); linarith only [h, this]
  · intro h; exact lt_of_le_of_ne (h2 h) h0

/-- `|10^x - 1| ≥ 2^-149` for finite `x ≠ 0`. -/
private theorem abs_ge {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |(10 : ℝ) ^ F32.val x - 1| := by
  have hm := F32.abs_ge_m149 hx h0
  have hL : (138 : ℝ) / 100 ≤ Real.log 10 := by
    have := ln10_mem.1
    refine le_trans ?_ this
    unfold ln10Lo l10N l54N Mathri.Real.ln2N256; push_cast; norm_num
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
  refine F32.abs_exp_sub_one_ge ?_
  rw [abs_mul, abs_of_pos (by linarith only [hL])]
  have hp : (0 : ℝ) ≤ 2 ^ (-149 : ℤ) := (zpow_pos (by norm_num) _).le
  calc 138 / 100 * (2 : ℝ) ^ (-149 : ℤ) ≤ 138 / 100 * |F32.val x| :=
        mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ Real.log 10 * |F32.val x| := mul_le_mul_of_nonneg_right hL (abs_nonneg _)

/-- `10^i - 1` for `1 ≤ i ≤ 7` is a binary32 value. -/
private theorem onGrid_ten_pow_sub_one (i : ℕ) (h7 : i ≤ 7) :
    F32.OnGrid ((10 : ℝ) ^ i - 1) := by
  refine ⟨10 ^ i - 1, 0, by push_cast; simp, ?_, by norm_num⟩
  have : (10 : ℤ) ^ i ≤ 10 ^ 7 := pow_le_pow_right₀ (by norm_num) h7
  have : (1 : ℤ) ≤ 10 ^ i := one_le_pow₀ (by norm_num)
  rw [abs_of_nonneg (by omega)]; omega

/-- **The ends of the body** in the mode `m`, for `x ≠ 0` with `-8 ≤ x < 0x1.344136p5`. -/
theorem x1In_body {W : X1Words} {nLH : ℕ} {cS : List ℚ} {n0 : ℕ} {il : ℚ} {L : List (BitVec 64)}
    {cQ : List ℚ} {X near : List (ℕ × ℕ)} (h : X1CROK W nLH cS n0 il L cQ X near)
    (hax : Mathri.TMD.Exp10m1fCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) (hlo : -8 ≤ F32.val x) (hhi : F32.val x < 10100891 / 262144) :
    F32.EnclX (cpTailXFM m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (x1KerM m W x)).1
      (cpTailXFM m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (x1KerM m W x)).2.1
      ((10 : ℝ) ^ F32.val x - 1) := by
  set F := (10 : ℝ) ^ F32.val x - 1 with hFd
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hf : (2 : ℝ) ^ (-149 : ℤ) ≤ |F| := abs_ge hx h0
  have hF0 : F ≠ 0 := by
    intro e; rw [e, abs_zero] at hf
    linarith only [hf, (zpow_pos (by norm_num) _ : (0 : ℝ) < 2 ^ (-149 : ℤ))]
  have hsF : F < 0 ↔ F32.val x < 0 := e10_neg_iff _
  have hFmax : F ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := x1_below hx hhi
  have hF1 : -1 < F := by
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) (F32.val x); linarith only [this]
  unfold cpTailXFM
  cases hlk : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    obtain ⟨p, hpE, hpu, hpz⟩ := F32.cpLook_some' hlk
    rw [← hpz]
    have hp := List.all_eq_true.1 h.excOK p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32,
        eq_comm] at this
    rw [← hpx] at hpc
    cases hi : x1Ints.lookup (ExecFloat.Binary.toNatBits x) with
    | some i =>
      -- an integer `1 … 7`: the binary64 is `10^i - 1`, a binary32
      rw [hi] at hpc
      obtain ⟨zf, zv⟩ := of_decodes hpc
      obtain ⟨hv, hi1, hi7⟩ := x1Ints_val hi
      rw [ExecFloat.Binary.ofNatBits_toNatBits] at hv
      push_cast at zv
      have hFi : F = val (f64w p.2) := by rw [hFd, hv, Real.rpow_natCast, zv]
      have hmax : |val (f64w p.2)| ≤ (Model.posMaxFinite F32.fmt).toReal := by
        rw [← hFi, F32.posMax_eq, abs_le]
        constructor <;> norm_num <;> linarith only [hF1, hFmax]
      obtain ⟨hc, hcv⟩ := F32.rndM_roundAt m zf hmax
      have hg : F32.OnGrid (val (f64w p.2)) := by rw [zv]; exact onGrid_ten_pow_sub_one i hi7
      have hcy : F32.val (rndM m (f64w p.2)) = val (f64w p.2) := by
        rw [hcv]; exact Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m
      have := F32.tailM_exact m zf hc hcv hg (by rw [hcy, sub_self, abs_zero]; positivity)
      rwa [← hFi] at this
    | none =>
      rw [hi] at hpc
      have hint : ∀ i : ℕ, 1 ≤ i → i ≤ 7 → F32.val x ≠ i := by
        intro i h1 h7 hv
        rw [x1Ints_of_val hx h1 h7 hv] at hi; exact absurd hi (by simp)
      cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none => rw [hl] at hpc; exact absurd hpc (by simp)
      | some n =>
        -- listed by the axiom: the binary64 lies in the cell of `|10^x - 1|`, with its sign
        rw [hl] at hpc
        obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
        have hc := hax x hx hlo hhi h0 hint
        rw [hl] at hc
        obtain ⟨hv1, hv2⟩ := hc
        have hs : val (f64w p.2) < 0 ↔ F < 0 := by
          rw [zs, hsF, neg_iff_word' hx h0]; simp
        exact F32.tailM_enclX_cell_signed m zf zmax hf hs z1 z2 hv1 hv2
  | none =>
    have hnotX : ∀ p ∈ X, p.1 ≠ ExecFloat.Binary.toNatBits x := by
      intro p hp hpx
      exact F32.cpLook_none' hlk p hp (by rw [hpx])
    have hcov : ∀ v, (ExecFloat.Binary.toNatBits x, v) ∈ near ++ x1Ints →
        ∃ p ∈ X, p.1 = ExecFloat.Binary.toNatBits x := by
      intro v hv
      have := List.all_eq_true.1 h.cover _ hv
      obtain ⟨b, hb⟩ : ∃ b, (ExecFloat.Binary.toNatBits x, b) ∈ X := by simpa using this
      exact ⟨_, hb, rfl⟩
    have hint : ∀ i : ℕ, 1 ≤ i → i ≤ 7 → F32.val x ≠ i := by
      intro i h1 h7 hv
      obtain ⟨p, hp, hpx⟩ := hcov i
        (List.mem_append_right _ (mem_of_lookup (x1Ints_of_val hx h1 h7 hv)))
      exact hnotX p hp hpx
    have hl : near.lookup (ExecFloat.Binary.toNatBits x) = none := by
      cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none => rfl
      | some v =>
        obtain ⟨p, hp, hpx⟩ := hcov v (List.mem_append_left _ (mem_of_lookup hl))
        exact absurd hpx (hnotX p hp)
    have hc := hax x hx hlo hhi h0 hint
    rw [hl] at hc
    obtain ⟨n, h1, h2⟩ := hc
    unfold Mathri.TMD.exp10m1fCellB at h1 h2
    obtain ⟨hyf, hyF⟩ := x1Ker_spec m h.small h.red h.tab hx h0 hlo (by linarith only [hhi])
    rw [← hFd] at hyF h1 h2
    set y := x1KerM m W x
    have hB : x1B (F32.val x) = if |F32.val x| < 1 / 64 then 1 / 2 ^ 51 else 1 / 2 ^ 49 := rfl
    rw [← hB] at h1 h2
    have hB1 : x1B (F32.val x) ≤ 1 / 2 ^ 49 := by
      unfold x1B; split_ifs <;> norm_num
    have hB0 : 0 < x1B (F32.val x) := by unfold x1B; split_ifs <;> norm_num
    have hFa : 0 < |F| := abs_pos.2 hF0
    have hyF' : |val y - F| ≤ x1B (F32.val x) * |F| := hyF
    have hd : x1B (F32.val x) * |F| < |F| := by
      have : x1B (F32.val x) * |F| ≤ 1 / 2 ^ 49 * |F| := mul_le_mul_of_nonneg_right hB1 hFa.le
      linarith [show 1 / 2 ^ 49 * |F| < |F| by nlinarith]
    have hya : |F| - x1B (F32.val x) * |F| ≤ |val y| ∧ |val y| ≤ |F| + x1B (F32.val x) * |F| := by
      constructor
      · have := abs_sub_abs_le_abs_sub F (val y)
        have h2 : |F - val y| = |val y - F| := abs_sub_comm _ _
        linarith only [hyF', this, h2]
      · have := abs_sub_abs_le_abs_sub (val y) F; linarith only [hyF', this]
    have hys : val y < 0 ↔ F < 0 := by
      have := abs_le.1 hyF'
      constructor
      · intro hy; by_contra hF; push Not at hF
        rw [abs_of_nonneg hF] at this hd; linarith only [hd, this, hy]
      · intro hF; rw [abs_of_neg hF] at this hd; linarith only [hd, this]
    have hmax : |val y| ≤ F32.maxR := by
      rw [F32.maxR, F32.posMax_eq]
      have : |F| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
        rw [abs_le]; constructor <;> linarith only [hF1, hFmax]
      have : x1B (F32.val x) * |F| ≤ 1 / 2 ^ 49 * (2 ^ 128 * (1 - 1 / 2 ^ 21)) :=
        mul_le_mul hB1 this (abs_nonneg _) (by norm_num)
      have : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 21) + 1 / 2 ^ 49 * (2 ^ 128 * (1 - 1 / 2 ^ 21)) ≤
          16777215 * 2 ^ (104 : ℤ) := by norm_num
      linarith [hya.2]
    exact F32.tail2M_enclX_cell_signed m hyf hmax hf hys (by linarith only [h1, hya])
      (by linarith only [h2, hya]) (by linarith only [h1, hB0, hFa, mul_pos hB0 hFa])
      (by linarith only [h2, hB0, hFa, mul_pos hB0 hFa])

/-! ## The whole function -/

private theorem xlo_spec' : F32.Fin32 (ExecFloat.Binary.ofNatBits wXLO : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wXLO : Binary32) = -8 := by
  have := Mathri.F32.of_decodes (w := wXLO) (q := -8) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem xhi_spec' : F32.Fin32 (ExecFloat.Binary.ofNatBits wXHI : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wXHI : Binary32) = 10100891 / 262144 := by
  have := Mathri.F32.of_decodes (w := wXHI) (q := 10100891 / 262144) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- **Every finite input**: the ends enclose `10^x - 1` strictly, in the mode `m`. -/
theorem x1InF_enclX {W : X1Words} {nLH : ℕ} {cS : List ℚ} {n0 : ℕ} {il : ℚ}
    {L : List (BitVec 64)} {cQ : List ℚ} {X near : List (ℕ × ℕ)}
    (h : X1CROK W nLH cS n0 il L cQ X near) (hax : Mathri.TMD.Exp10m1fCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (x1InF m W X x).1 (x1InF m W X x).2.1 ((10 : ℝ) ^ F32.val x - 1) := by
  obtain ⟨hLf, hLv⟩ := xlo_spec'
  obtain ⟨hHf, hHv⟩ := xhi_spec'
  refine F32.m1InF_enclX (F := fun X => (10 : ℝ) ^ X - 1) m hLf hHf (fun x _ hl => ?_)
    (fun x _ hh => ?_) (fun x hx ht _ _ => ?_) (fun x hx ht hl hh => ?_) (by norm_num) hx
  · rw [hLv] at hl
    obtain ⟨hneg, h1, h2⟩ := x1_below8 hl
    rw [abs_of_neg hneg] at h1 h2
    have e : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
    rw [e]
    constructor
    · linarith only [h2]
    · have : (1 : ℝ) / 2 ^ 25 < 1 / 2 ^ 24 := by norm_num
      linarith only [h1, this]
  · rw [hHv] at hh
    refine Mathri.Exp2.enclX_max (lt_of_lt_of_le ?_ (x1_above hh))
    obtain ⟨-, hMv⟩ := Mathri.F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
      (by decide +kernel)
    rw [hMv]; push_cast; norm_num
  · have h0 : F32.val x = 0 := (F32.val_word_sign x hx).2.2.2 (by omega)
    have e : (x1ZeroF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1 = x ∧
        (x1ZeroF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 = x := by
      unfold x1ZeroF endsW
      rw [F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      exact ⟨rfl, rfl⟩
    rw [e.1, e.2]
    have := F32.enclX_self hx
    rwa [show F32.val x = (10 : ℝ) ^ F32.val x - 1 by rw [h0]; simp] at this
  · have h0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
    rw [hLv] at hl
    rw [hHv] at hh
    exact x1In_body h hax m hx h0 hl hh

/-- **`mathri_exp10m1f_in` in every mode**, from the axiom of `mathri_exp10m1f_cr` and the checks
of its instance, whose exceptions are the listed inputs. -/
theorem x1InFn_spec {W : X1Words} {nLH : ℕ} {cS : List ℚ} {n0 : ℕ} {il : ℚ}
    {L : List (BitVec 64)} {cQ : List ℚ} {X near : List (ℕ × ℕ)}
    (h : X1CROK W nLH cS n0 il L cQ X near) (hax : Mathri.TMD.Exp10m1fCell near) {H : ExHash}
    (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    Exp10m1Spec32In ((x1InFn W X H name).runM m) := by
  have hrun := x1InFn_runM m W hH name
  obtain ⟨s1, s2, s3⟩ := F32.m1InF_special false m (x1KerM m W) X 1 x1ZeroF wXLO wXHI
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hrun]; exact x1InF_enclX h hax m hx
  · rw [hrun]; exact s1 x hx
  · rw [hrun, x1InF, s2]; rfl
  · rw [hrun, x1InF, s3]; rfl

end Mathri.Exp10m1
