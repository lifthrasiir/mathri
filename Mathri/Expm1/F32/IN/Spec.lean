/-
`mathri_expm1f_in` (`Mathri.Expm1.e1InFn`) keeps `Expm1Spec32In` in every rounding mode
(`e1InFn_spec`), on the axiom of `mathri_expm1f_cr`, `Mathri.TMD.expm1f_cell`, alone, and the checks
of a `_cr` instance (`CROK`):

* `0 < |x| < 2^-25`: `x < e^x - 1 ≤ x + x²`, and no binary32 but `x` lies within `x²` of `x`
  (`e1Tiny_enclX`);
* `2^-25 ≤ |x|`, `-18 < x < 0x1.62e43p6` (`e1In_body`): an input of `Ein` is listed with a binary64
  of its sign strictly inside the cell of `|e^x - 1|` (`e1ExcOK`,
  `Mathri.F32.tailM_enclX_cell_signed`); another input the axiom lists is one that `_cr` evaluates,
  and its kernel binary64 is the one checked in the cell, in every mode (`Mathri.Sinh.hcpEvSame`);
  every other input is far from the 25-bit grid by the axiom, and the kernel's binary64, within
  `13·2^-52` of `e^x - 1` (`crY_err`), lies in the same cell (`Mathri.F32.tail2M_enclX_cell_signed`);
* `x ≤ -18`: `e^x - 1` lies in `(-1, -1 + 2^-25)`; `x ≥ 0x1.62e43p6`: at or above `2^128`.
-/
module

public import Mathri.Expm1.F32.IN.Fn
public import Mathri.Expm1.F32.CR.Main
public import Mathri.Expm1.Spec
public import Mathri.Sinh.F32.IN.CellMain
import Mathri.Expm1.F32.Bounds
import Mathri.Expm1.F32.Word
import Mathri.Expm1.Real
import Mathri.Exp2.F32.IN.Spec
import Mathri.Sinh.F32.CR.CellPoly.Check
import Mathri.F32.CellInSigned
import Mathri.F32.EndsSel
import Mathri.F32.EndsX
import Mathri.F32.Ends
import Mathri.F32.EFT
import Mathri.F32.Interval
import Mathri.F32.InTiny
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Sinh Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Ends32 endsW endsW_eq cpTailXFM inf32 ninf32)

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- Every listed `(w, z)`: `w` is a word the axiom lists with a cell `n`, and `z` lies strictly
inside that cell, of the sign of `w`. -/
def e1ExcOK (Ein near : List (ℕ × ℕ)) : Bool :=
  Ein.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => hcpInCellS (decide (2 ^ 31 ≤ p.1)) n (f64w p.2)
    | none => false

private theorem getD_same' {l : List (ℕ × ℕ)} (h : l.all (fun q => decide (q.1 = q.2)) = true)
    (i : ℕ) : (l.getD i (0, 0)).1 = (l.getD i (0, 0)).2 := by
  induction l generalizing i with
  | nil => rfl
  | cons q r ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i

/-! ## The tiny path -/

/-- Two grid points `a ≠ b` with `0 < |b| < 2^-25` lie more than `b²` apart. -/
private theorem grid_gap2 {a b : ℝ} (ha : F32.OnGrid a) (hb : F32.OnGrid b) (hb0 : b ≠ 0)
    (hb1 : |b| < 1 / 2 ^ 25) (hab : a ≠ b) : |b| ^ 2 < |a - b| := by
  by_contra hlt
  push Not at hlt
  obtain ⟨E, hE1, hE2⟩ := F32.exists_binade hb0
  have hgE := F32.two_zpow_pos E
  have hE1' : (2 : ℝ) ^ (E + 1) = 2 * 2 ^ E := by rw [zpow_add_one₀ (by norm_num)]; ring
  have hEm : (2 : ℝ) ^ (E - 1) = 2 ^ E / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
  have hE24 : (2 : ℝ) ^ (E - 1 - 23) = 2 ^ E / 2 ^ 24 := by
    rw [show E - 1 - 23 = E - 24 by ring, zpow_sub₀ (by norm_num)]; norm_num
  have hsmall : |b| ^ 2 < 2 ^ E / 2 ^ 24 := by
    rw [hE1'] at hE2
    have : |b| * |b| < (2 * 2 ^ E) * (1 / 2 ^ 25) :=
      mul_lt_mul'' hE2 hb1 (abs_nonneg _) (abs_nonneg _)
    have e : |b| ^ 2 = |b| * |b| := by ring
    have e2 : (2 * (2 : ℝ) ^ E) * (1 / 2 ^ 25) = 2 ^ E / 2 ^ 24 := by ring
    linarith only [this, e, e2]
  have h24 : (2 : ℝ) ^ E / 2 ^ 24 ≤ 2 ^ E / 2 :=
    div_le_div_of_nonneg_left hgE.le (by norm_num) (by norm_num)
  refine hab (F32.grid_eq_of_close ha hb (E - 1) ?_ ?_ ?_)
  · rw [hEm]
    have := abs_sub_abs_le_abs_sub b a
    rw [abs_sub_comm] at this
    linarith only [this, hE1, hlt, hsmall, h24]
  · rw [hEm]; linarith only [hE1, hgE]
  · rw [hE24]; linarith only [hlt, hsmall]

/-- `x < e^x - 1 ≤ x + x²` for `0 < |x| ≤ 1`. -/
private theorem tiny_bounds {X : ℝ} (h0 : X ≠ 0) (h1 : |X| ≤ 1) :
    X < Real.exp X - 1 ∧ Real.exp X - 1 ≤ X + X ^ 2 := by
  have a := Real.add_one_lt_exp h0
  have b := (abs_le.1 (expm1_lin h1)).2
  constructor <;> linarith only [a, b]

/-- **The tiny path**: below `2^-25`, `e1TinyF` encloses `e^x - 1` strictly. -/
theorem e1Tiny_enclX {x : Binary32} (hx : F32.Fin32 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000) :
    F32.EnclX (e1TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (e1TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1
      (Real.exp (F32.val x) - 1) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x hx
  have ht' : |F32.val x| < 1 / 2 ^ 25 := by
    have := (ax_lt_iff hx (by norm_num)).1 ht; rwa [wa25] at this
  unfold e1TinyF
  rw [F32.ax_toNat, F32.word32_toNat x]
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq,
      F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
    have h0 := s4 hz
    have e : Real.exp (F32.val x) - 1 = F32.val x := by rw [h0]; simp
    rw [e]
    exact F32.enclX_self hx
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  have hx0 := s3 hz
  have hg := F32.onGrid_val hx
  obtain ⟨b1, b2⟩ := tiny_bounds hx0 (by linarith only [ht'])
  have hsq : F32.val x ^ 2 = |F32.val x| ^ 2 := (sq_abs _).symm
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hs' : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    have hfin1 : ExecFloat.Binary.toNatBits x + 1 < 2 ^ 32 := by omega
    have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + 1#32).toNat =
        ExecFloat.Binary.toNatBits x + 1 := F32.word32_add_one hfin1
    simp only [hz', hs', ite_true, ite_false, endsW_eq, F32.word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits, e1]
    have xp : 0 < F32.val x := lt_of_le_of_ne (s1 hs) (Ne.symm hx0)
    obtain ⟨-, aN⟩ := F32.next_spec hx xp
    obtain ⟨o1, o2⟩ := F32.one32_spec
    obtain ⟨fN, lN⟩ := aN _ o1 (by rw [o2, ← abs_of_pos xp]; linarith only [ht'])
    have hcN : F32.val x < F32.val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x + 1) :
        Binary32) := by
      rcases (F32.next_spec hx xp).1 with h | ⟨-, h⟩
      · rw [h] at fN; exact absurd fN (by decide)
      · exact h
    have hhi : Real.exp (F32.val x) - 1 <
        F32.val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x + 1) : Binary32) := by
      by_contra hle
      push Not at hle
      have := grid_gap2 (F32.onGrid_val fN) hg hx0 ht' hcN.ne'
      rw [abs_of_pos (sub_pos.2 hcN)] at this
      linarith only [this, hle, b2, hsq]
    have hE := F32.encl_next hx xp b1.le hhi.le
    refine F32.enclX_of hE (fun z hz e => ?_) (fun _ _ h0 => absurd h0 (by linarith only [xp]))
      (fun hn => absurd hn (by linarith only [xp, b1]))
    rcases le_or_gt (F32.val z) (F32.val x) with h | h
    · linarith only [h, e, b1]
    · have := (aN z hz h).2; linarith only [this, e, hhi]
  · have hs' : ¬ ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    have hpos : 0 < ExecFloat.Binary.toNatBits x := by omega
    have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat =
        ExecFloat.Binary.toNatBits x - 1 := F32.word32_sub_one hpos hw
    simp only [hz', hs', ite_false, endsW_eq, F32.word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits, e1]
    have xn : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) hx0
    obtain ⟨fN, lN, aN⟩ := F32.next_neg hx xn
    have hhi : Real.exp (F32.val x) - 1 <
        F32.val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x - 1) : Binary32) := by
      by_contra hle
      push Not at hle
      have := grid_gap2 (F32.onGrid_val fN) hg hx0 ht' lN.ne'
      rw [abs_of_pos (sub_pos.2 lN)] at this
      linarith only [this, hle, b2, hsq]
    have hE := F32.encl_up hx (.inr ⟨fN, lN⟩) (fun z hz hcz => ⟨fN, aN z hz hcz⟩) b1.le
      (fun z hz hcz => hhi.le.trans (aN z hz hcz))
    have hF0 : Real.exp (F32.val x) - 1 < 0 := expm1_neg_iff.2 xn
    refine F32.enclX_of hE (fun z hz e => ?_) (fun hp => absurd hp (by linarith only [hF0]))
      (fun _ _ _ => ?_)
    · have := aN z hz (e ▸ b1); linarith only [this, e, hhi]
    · rw [F32.signBit_word _ (by omega)]; simp only [decide_eq_true_eq]; omega

/-! ## The body -/

/-- `e1KerM` is the kernel of `_cr` off its exception. -/
private theorem e1KerM_eq (m : Mode) (W : HCPWords) {x : Binary32}
    (hex : ExecFloat.Binary.toNatBits x ≠ wEx) :
    e1KerM m W x = crYM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := by
  have hne : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ≠ BitVec.ofNat 32 wEx := by
    intro h; apply hex
    have := congrArg BitVec.toNat h
    rwa [F32.word32_toNat, show (BitVec.ofNat 32 wEx).toNat = wEx from rfl] at this
  unfold e1KerM crYM
  dsimp only
  rw [ite_eq_right hne, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]

private theorem maxR_eq' : F32.maxR = 2 ^ 128 * (1 - 1 / 2 ^ 24) := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

/-- **The body**: for `2^-25 ≤ |x|`, `-18 < x < 0x1.62e43p6`, the ends of the listed or the
kernel's binary64 enclose `e^x - 1` strictly. -/
theorem e1In_body {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ} {ev : List (ℕ × List (ℕ × ℕ))}
    {Ein : List (ℕ × ℕ)} (h : CROK W c1 c2 c3 c4 c5 c6 Mathri.TMD.expm1fCellNear ev)
    (hexc : e1ExcOK Ein Mathri.TMD.expm1fCellNear = true) (hs : hcpEvSame Ein ev = true)
    (hEx : (Ein.map Prod.fst).contains wEx = true) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hlo25 : 0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hlo' : -18 < F32.val x) (hhi : F32.val x < 11629080 / 2 ^ 17) :
    F32.EnclX (cpTailXFM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (e1KerM m W x)).1
      (cpTailXFM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (e1KerM m W x)).2.1
      (Real.exp (F32.val x) - 1) := by
  have hw := F32.bits32_lt x
  set X := F32.val x
  have hlo : 1 / 2 ^ 25 ≤ |X| := by
    have := mt (ax_lt_iff hx (by norm_num)).2 (not_lt.2 hlo25); rwa [wa25, not_lt] at this
  have hx0 : X ≠ 0 := by intro h0; rw [h0, abs_zero] at hlo; norm_num at hlo
  have hsign := neg_iff hx hx0
  have hFp : 0 < |Real.exp X - 1| := abs_pos.2 (fun h0 => hx0 (by
    have := Real.exp_eq_one_iff X |>.1 (by linarith only [h0]); exact this))
  have hFs : Real.exp X - 1 < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
    rw [expm1_neg_iff]; exact hsign.symm
  have hf : (2 : ℝ) ^ (-149 : ℤ) ≤ |Real.exp X - 1| := by
    refine F32.abs_exp_sub_one_ge (le_trans ?_ hlo)
    rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num]; norm_num
  have hFt : |Real.exp X - 1| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) := by
    have := exp_le_top hx hhi
    have he := Real.exp_pos X
    rw [abs_le]; constructor <;> linarith only [this, he]
  -- the axiom at `x`
  have hax' : match Mathri.TMD.expm1fCellNear.lookup (ExecFloat.Binary.toNatBits x) with
      | some n => F32.g25 n < |Real.exp X - 1| ∧ |Real.exp X - 1| < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < |Real.exp X - 1| - 1 / 2 ^ 48 * |Real.exp X - 1| ∧
          |Real.exp X - 1| + 1 / 2 ^ 48 * |Real.exp X - 1| < F32.g25 (n + 1) := by
    by_cases hn : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
    · have hneg := hsign.1 hn
      have h18 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41900000 := by
        rw [ax_lt_iff hx (by norm_num), wa18, abs_of_neg hneg]; linarith only [hlo']
      exact Mathri.TMD.expm1f_cell.2 x (by omega) (by omega)
    · have hpos : 0 ≤ X := by by_contra hc; exact hn (hsign.2 (not_le.1 hc))
      have hhi' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b17218 := by
        rw [ax_lt_iff hx (by norm_num), waHi, abs_of_nonneg hpos]; exact hhi
      exact Mathri.TMD.expm1f_cell.1 x (by omega) (by omega)
  unfold cpTailXFM
  cases hL : cpLook Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    -- listed in `Ein`: `z` in the cell, of the sign of `x`
    obtain ⟨p, hpE, hpu, hpz⟩ := F32.cpLook_some' hL
    rw [← hpz]
    have hp := List.all_eq_true.1 hexc p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32,
        eq_comm] at this
    rw [← hpx] at hpc
    cases hl : Mathri.TMD.expm1fCellNear.lookup (ExecFloat.Binary.toNatBits x) with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc hax'
      obtain ⟨zf, -, zs, z1, z2, zmax⟩ := hcpInCellS_spec hpc
      exact F32.tailM_enclX_cell_signed m zf zmax hf
        (by rw [zs, hFs, decide_eq_true_iff]) z1 z2 hax'.1 hax'.2
  | none =>
    have hnone := F32.cpLook_none' hL
    have hnc : (Ein.map Prod.fst).contains (ExecFloat.Binary.toNatBits x) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨p, hp, hp1⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
      exact hnone p hp (by rw [hp1])
    have hex : ExecFloat.Binary.toNatBits x ≠ wEx := by
      intro he; rw [he, hEx] at hnc; exact Bool.noConfusion hnc
    rw [e1KerM_eq m W hex]
    cases hl : Mathri.TMD.expm1fCellNear.lookup (ExecFloat.Binary.toNatBits x) with
    | none =>
      -- away from the grid: the kernel's error
      rw [hl] at hax'
      obtain ⟨n, c1', c2'⟩ := hax'
      obtain ⟨yf, ye⟩ := crY_err m h.coeffs h.poly h.tab hx hlo hlo' hhi hex
      set y := crYM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      set F := Real.exp X - 1
      have hya : |(|val y| - |F|)| ≤ 13 / 2 ^ 52 * |F| :=
        (abs_abs_sub_abs_le_abs_sub (val y) F).trans ye
      have hya' := abs_le.1 hya
      have hb : 13 / 2 ^ 52 * |F| < 1 / 2 ^ 48 * |F| := mul_lt_mul_of_pos_right (by norm_num) hFp
      have hsy : val y < 0 ↔ F < 0 := by
        have hye := abs_le.1 ye
        rcases lt_or_gt_of_ne (show F ≠ 0 from abs_pos.1 hFp) with hF | hF
        · rw [abs_of_neg hF] at hye hb
          constructor
          · intro _; exact hF
          · intro _; linarith only [hye.2, hb, hF]
        · rw [abs_of_pos hF] at hye hb
          constructor
          · intro h1; linarith only [hye.1, h1, hb, hF]
          · intro h1; linarith only [h1, hF]
      have hmax : |val y| ≤ F32.maxR := by
        rw [maxR_eq']
        have : 13 / 2 ^ 52 * |F| ≤ 13 / 2 ^ 52 * (2 ^ 128 * (1 - 1 / 2 ^ 20)) :=
          mul_le_mul_of_nonneg_left hFt (by norm_num)
        linarith only [hya'.2, hFt, this]
      exact F32.tail2M_enclX_cell_signed m yf hmax hf hsy
        (by linarith only [hya'.1, c1', hb]) (by linarith only [hya'.2, c2', hb])
        (by linarith only [c1', hFp, hb])
        (by linarith only [c2', show (0 : ℝ) < 1 / 2 ^ 48 * |F| by positivity])
    | some n =>
      -- listed by the axiom, not in `Ein`: the kernel's binary64 is checked in the cell
      rw [hl] at hax'
      have hmem := crCover_spec h.cover hl
      obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hmem
      have hr := List.all_eq_true.1 (h.run m) p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      have ho := List.all_eq_true.1 h.evalOK p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
      have hsp := List.all_eq_true.1 hs p hp
      rw [hp1, hnc, Bool.false_or] at hsp
      obtain ⟨-, ho⟩ := ho
      rw [hp1, hl] at ho
      have hz := List.all_eq_true.1 ho m (mem_allModes m)
      rw [← getD_same' hsp, ← hp1, ← hr.1] at hz
      rw [hp1] at hz
      obtain ⟨zf, -, zs, z1, z2, zmax⟩ := hcpInCellS_spec hz
      exact F32.tail2M_enclX_cell_signed m zf zmax hf
        (by rw [zs, hFs, decide_eq_true_iff]) z1 z2 hax'.1 hax'.2

/-! ## The whole function -/

private theorem wLoN_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wLoN : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wLoN : Binary32) = -(18 - 1 / 2 ^ 19) := by
  have := Mathri.F32.of_decodes (w := wLoN) (q := -(18 - 1 / 2 ^ 19)) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wM18_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits 0xc1900000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0xc1900000 : Binary32) = -18 := by
  have := Mathri.F32.of_decodes (w := 0xc1900000) (q := -18) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wCHi_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wCHi : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wCHi : Binary32) = 11629080 / 2 ^ 17 := by
  have := Mathri.F32.of_decodes (w := wCHi) (q := 11629080 / 2 ^ 17) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `e^-18 < 2^-25`. -/
private theorem exp_m18 {X : ℝ} (hX : X ≤ -18) : Real.exp X < 1 / 2 ^ 25 := by
  have h1 : Real.exp X ≤ Real.exp (-18) := Real.exp_le_exp.2 hX
  have h3 : 2 ^ 25 < Real.exp 18 := by
    have := Real.exp_one_gt_d9
    have h4 : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    calc (2 : ℝ) ^ 25 < (2.7182818283 : ℝ) ^ 18 := by norm_num
      _ ≤ Real.exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) this.le 18
  have e : Real.exp (-18) * Real.exp 18 = 1 := by rw [← Real.exp_add]; simp
  have h5 : (0 : ℝ) < Real.exp 18 := Real.exp_pos _
  have h6 : Real.exp (-18) < 1 / 2 ^ 25 := by
    rw [lt_div_iff₀ (by norm_num)]; nlinarith only [e, h3, h5]
  linarith only [h1, h6]

/-- **Every finite input**: the ends enclose `e^x - 1` strictly, in the mode `m`. -/
theorem e1InF_enclX {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ} {ev : List (ℕ × List (ℕ × ℕ))}
    {Ein : List (ℕ × ℕ)} (h : CROK W c1 c2 c3 c4 c5 c6 Mathri.TMD.expm1fCellNear ev)
    (hexc : e1ExcOK Ein Mathri.TMD.expm1fCellNear = true) (hs : hcpEvSame Ein ev = true)
    (hEx : (Ein.map Prod.fst).contains wEx = true) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (e1InF m W Ein x).1 (e1InF m W Ein x).2.1 (Real.exp (F32.val x) - 1) := by
  obtain ⟨hLf, hLv⟩ := wLoN_spec
  obtain ⟨hHf, hHv⟩ := wCHi_spec
  obtain ⟨hMf, hMv⟩ := wM18_spec
  obtain ⟨-, -, aN⟩ := F32.next_neg hMf (by rw [hMv]; norm_num)
  rw [show ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xc1900000 : Binary32) - 1 = wLoN
    by rw [F32.toNatBits_ofNatBits32 _ (by decide)]; rfl, hMv] at aN
  refine F32.m1InF_enclX (F := fun X => Real.exp X - 1) m hLf hHf (fun x hx hl => ?_)
    (fun x _ hh => ?_) (fun x hx ht _ _ => e1Tiny_enclX hx ht)
    (fun x hx ht hl hh => ?_) (by decide) hx
  · have h18 : F32.val x ≤ -18 := by
      by_contra hc
      push Not at hc
      have := aN x hx hc
      linarith only [this, hl]
    have hm := exp_m18 h18
    have hp := Real.exp_pos (F32.val x)
    have e : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
    rw [e]
    constructor
    · linarith only [hp]
    · have : (1 : ℝ) / 2 ^ 25 < 1 / 2 ^ 24 := by norm_num
      linarith only [this, hm]
  · rw [hHv] at hh
    refine Mathri.Exp2.enclX_max (lt_of_lt_of_le ?_ (expm1_ge_top hh))
    obtain ⟨-, hMv'⟩ := Mathri.F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
      (by decide +kernel)
    rw [hMv']; push_cast; norm_num
  · rw [hLv] at hl
    rw [hHv] at hh
    exact e1In_body h hexc hs hEx m hx ht (by linarith only [hl]) hh

/-- **`mathri_expm1f_in` in every mode**, from the axiom of `mathri_expm1f_cr`, the checks of a
`_cr` instance and those of the listed inputs. -/
theorem e1InFn_spec {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ} {ev : List (ℕ × List (ℕ × ℕ))}
    {Ein : List (ℕ × ℕ)} (h : CROK W c1 c2 c3 c4 c5 c6 Mathri.TMD.expm1fCellNear ev)
    (hexc : e1ExcOK Ein Mathri.TMD.expm1fCellNear = true) (hs : hcpEvSame Ein ev = true)
    (hEx : (Ein.map Prod.fst).contains wEx = true) {H : ExHash} (hH : cpHashOK H Ein = true)
    (name : String) (m : Mode) :
    Expm1Spec32In ((e1InFn W Ein H name).runM m) := by
  have hrun := e1InFn_runM m W hH name
  obtain ⟨s1, s2, s3⟩ := F32.m1InF_special false m (e1KerM m W) Ein wCTiny e1TinyF wLoN wCHi
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hrun]; exact e1InF_enclX h hexc hs hEx m hx
  · rw [hrun]; exact s1 x hx
  · rw [hrun, e1InF, s2]; rfl
  · rw [hrun, e1InF, s3]; rfl

end Mathri.Expm1
