/-
The statements of the axioms `Mathri.TMD.asinhf_tmd` and `acoshf_tmd`, proved in the kernel
(`asinhf_tmd_proved`, `acoshf_tmd_proved`): every finite binary32 `x` of the domain is a hard case
checked directly (`Mathri.Asinh.F32.CR.Cells`), another input checked directly, kept from the
midpoints of the output by the lanes of `Mathri.Asinh.F32.CR.Cert` (`good_lanes`), or one of the
small inputs: `asinh` up to `2^-13` (`good_small`), `acosh 1 = 0`.

The default build keeps the axioms: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axioms.
-/
import Mathri.Asinh.F32.CR.TMDNear
import Mathri.Asinh.F32.CR.TMDSmall
import Mathri.F32.Cmp

namespace Mathri.Asinh.F32.CR

open Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sinh.F32.CR (hyp hyp_taylor)

set_option maxRecDepth 4000

theorem lookup_mem {hard : List (ℕ × ℕ)} {w y : ℕ} (h : hard.lookup w = some y) :
    (w, y) ∈ hard := by
  induction hard with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hw : w = a
    · subst hw; simp [List.lookup] at h; subst h; simp
    · have : (w == a) = false := by simpa using hw
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

def asinhFam : Family false :=
  ⟨Cert.asinh, Cert.asinhkp, Cert.asinhkn, Cert.asinhK, 0, Cells.asinhListed, Cert.asinh_spec,
    by decide +kernel⟩

def acoshFam : Family true :=
  ⟨Cert.acosh, Cert.acoshkp, Cert.acoshkn, Cert.acoshK, 1, Cells.acoshListed, Cert.acosh_spec,
    by decide +kernel⟩

/-- The hard cases, each checked directly. -/
theorem hard_word {sg : Bool} {hard : List (ℕ × ℕ)} {cells : List HCell}
    (hok : cells.all (hardCellOK sg hard) = true)
    (hcov : hard.all (fun p => cells.any (·.w == p.1)) = true) (x : Binary32) {y : ℕ}
    (hl : hard.lookup (ExecFloat.Binary.toNatBits x) = some y) :
    Model.roundAt fmt (finv sg (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hm := List.all_eq_true.1 hcov _ (lookup_mem hl)
  obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 hm
  have hcw : c.w = ExecFloat.Binary.toNatBits x := by simpa using hcw
  have hx : x = ExecFloat.Binary.ofNatBits c.w := by
    rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx]
  exact hard_cell (List.all_eq_true.1 hok c hc) (by rw [hcw]; exact hl)

/-- An input checked directly. -/
theorem good_listed {sg : Bool} {cells : List HCell} (hok : cells.all (goodCellOK sg) = true)
    (x : Binary32) (hg : cells.any (·.w == ExecFloat.Binary.toNatBits x) = true) :
    Good sg (val x) := by
  obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 hg
  have hcw : c.w = ExecFloat.Binary.toNatBits x := by simpa using hcw
  have hx : x = ExecFloat.Binary.ofNatBits c.w := by
    rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx]; exact good_cell (List.all_eq_true.1 hok c hc)

/-! ## The range of `F(y)` -/

/-- `2^128 < sinh 89.43`. -/
theorem two_pow_lt_sinh : (2 : ℝ) ^ 128 < Real.sinh (8943 / 100) := by
  have l2 := Real.log_two_lt_d9
  have e129 : Real.exp (129 * Real.log 2) = 2 ^ 129 := by
    rw [show (129 : ℝ) * Real.log 2 = ((129 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log two_pos]
  have hca : 14 / 1000 ≤ 8943 / 100 - 129 * Real.log 2 := by linarith only [l2]
  have h1 := Real.add_one_le_exp (8943 / 100 - 129 * Real.log 2)
  have hexp : Real.exp (8943 / 100) = 2 ^ 129 * Real.exp (8943 / 100 - 129 * Real.log 2) := by
    rw [← e129, ← Real.exp_add, add_sub_cancel]
  have hneg : Real.exp (-(8943 / 100)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  rw [Real.sinh_eq, hexp]
  linarith only [hca, h1, hneg]

/-- A word at or above `c` (normal, positive) holds at least `wordAbs32 c`. -/
theorem val_ge_word {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (hw : c ≤ ExecFloat.Binary.toNatBits x) (hw2 : ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    wordAbs32 c ≤ val x := by
  have hs := (val_word_sign x hx).1 hw2
  have h := word_cmp32 hx hc
  rw [Nat.mod_eq_of_lt hw2, abs_of_nonneg hs] at h
  rcases Nat.lt_or_eq_of_le hw with h' | h'
  · exact (h.2.2 h').le
  · exact (h.2.1 h'.symm).ge

/-- The words checked directly are not those of the lanes: `listed` fails at an unlisted word. -/
theorem not_listed {x : Binary32} (hx : Fin32 x) (hpos : 0 < val x) {hard : List (ℕ × ℕ)}
    {cells : List HCell} {listed : ℕ → Bool}
    (hlist : ∀ w, listed w = ((hard.lookup w).isSome || cells.any (·.w == w)))
    (hl : hard.lookup (ExecFloat.Binary.toNatBits x) = none)
    (hg : ¬cells.any (·.w == ExecFloat.Binary.toNatBits x) = true) :
    ∀ N E dd : ℕ, val x = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) → N < 2 ^ 24 →
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) → listed (Mathri.LaneGeo.nearWord E dd N) = false := by
  intro N E dd hv hN2 hN1
  rw [← Mathri.Log.F32.CR.word_of_near x hx hpos hv hN2 hN1, hlist, hl, Option.isSome_none,
    Bool.false_or]
  exact Bool.eq_false_of_ne_true hg

/-- Every input of `asinh` outside the hard cases. -/
theorem asinh_good (x : Binary32) (hx : Fin32 x) (hdom : ExecFloat.Binary.toNatBits x < 0x7f800000)
    (hl : asinhfHard.lookup (ExecFloat.Binary.toNatBits x) = none) : Good false (val x) := by
  by_cases hg : Cells.asinhGood.any (·.w == ExecFloat.Binary.toNatBits x) = true
  · exact good_listed Cells.asinhGood_ok x hg
  by_cases hs : ExecFloat.Binary.toNatBits x ≤ 114 * 2 ^ 23
  · exact good_small x hx hs
  have hylo := val_ge_word hx (c := 0x39000001) (by norm_num) (by omega) (by omega)
  have hw0 : wordAbs32 0x39000001 = (2 ^ 23 + 1) / 2 ^ 36 := by unfold wordAbs32; norm_num
  rw [hw0] at hylo
  have hpos : 0 < val x := lt_of_lt_of_le (by norm_num) hylo
  have hyhi := Mathri.Log.F32.CR.val_lt_128 x hx
  refine good_lanes asinhFam (onGrid_val hx) rfl ?_ ?_ ?_ (by decide)
    (not_listed hx hpos (fun _ => rfl) hl hg)
  · unfold hyp finv; simp only [Bool.false_eq_true, ↓reduceIte, Real.sinh_arsinh]
  · show (2 : ℝ) ^ 0 / 2 ^ 13 ≤ _
    unfold finv; simp only [Bool.false_eq_true, ↓reduceIte]
    refine (lt_arsinh ?_).le
    obtain ⟨ht, -⟩ := hyp_taylor (v := 2 ^ 0 / 2 ^ 13) (by norm_num)
    have := (abs_le.1 ht).2
    norm_num at this ⊢; linarith only [this, hylo]
  · unfold finv; simp only [Bool.false_eq_true, ↓reduceIte]
    exact arsinh_lt (hyhi.trans two_pow_lt_sinh)

/-- Every input of `acosh` outside the hard cases. -/
theorem acosh_good (x : Binary32) (hx : Fin32 x)
    (hdom : 0x3f800000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000)
    (hl : acoshfHard.lookup (ExecFloat.Binary.toNatBits x) = none) : Good true (val x) := by
  by_cases hg : Cells.acoshGood.any (·.w == ExecFloat.Binary.toNatBits x) = true
  · exact good_listed Cells.acoshGood_ok x hg
  have hs := (val_word_sign x hx).1 (by omega)
  by_cases h1 : ExecFloat.Binary.toNatBits x = 0x3f800000
  · have h := (word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.1
    rw [Nat.mod_eq_of_lt (by omega), abs_of_nonneg hs] at h
    have hv1 : val x = 1 := by rw [h h1]; unfold wordAbs32; norm_num
    rw [hv1]; unfold Good finv; simp
  have hylo := val_ge_word hx (c := 0x3f800001) (by norm_num) (by omega) (by omega)
  have hw0 : wordAbs32 0x3f800001 = 1 + 1 / 2 ^ 23 := by unfold wordAbs32; norm_num
  rw [hw0] at hylo
  have hy1 : 1 ≤ val x := le_trans (by norm_num) hylo
  have hpos : 0 < val x := lt_of_lt_of_le one_pos hy1
  have hyhi := Mathri.Log.F32.CR.val_lt_128 x hx
  refine good_lanes acoshFam (onGrid_val hx) rfl ?_ ?_ ?_ (by decide)
    (not_listed hx hpos (fun _ => rfl) hl hg)
  · unfold hyp finv; simp only [↓reduceIte]; exact Real.cosh_arcosh hy1
  · show (2 : ℝ) ^ 1 / 2 ^ 13 ≤ _
    unfold finv; simp only [↓reduceIte]
    refine (lt_arcosh (by norm_num) ?_).le
    obtain ⟨-, ht⟩ := hyp_taylor (v := 2 ^ 1 / 2 ^ 13) (by norm_num)
    have := (abs_le.1 ht).2
    norm_num at this ⊢; linarith only [this, hylo]
  · unfold finv; simp only [↓reduceIte]
    have := arcosh_lt hy1 (hyhi.trans (two_pow_lt_sinh.trans (Real.sinh_lt_cosh _)))
    rwa [abs_of_pos (by norm_num)] at this

end Mathri.Asinh.F32.CR

namespace Mathri.TMD

open Mathri.Asinh.F32.CR

/-- **The statement of the axiom `asinhf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem asinhf_tmd_proved : HypTMD 16 Real.arsinh (· < 0x7f800000) asinhfHard := by
  intro x hx hdom
  split
  · rename_i y hy
    simpa [finv] using hard_word Cells.asinhHard_ok Cells.asinhHard_cover x hy
  · rename_i hy
    simpa [Good, finv] using asinh_good x hx hdom hy

/-- **The statement of the axiom `acoshf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem acoshf_tmd_proved :
    HypTMD 16 Real.arcosh (fun w => 0x3f800000 ≤ w ∧ w < 0x7f800000) acoshfHard := by
  intro x hx hdom
  split
  · rename_i y hy
    simpa [finv] using hard_word Cells.acoshHard_ok Cells.acoshHard_cover x hy
  · rename_i hy
    simpa [Good, finv] using acosh_good x hx hdom hy

end Mathri.TMD
