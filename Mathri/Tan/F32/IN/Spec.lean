/-
`tanf_in` meets `TanSpec32In` (`tanInFn_spec`): the shell's strict enclosure
(`F32.absInShell_enclX`) with the tiny path `[x, x⁺]` / `[x⁻, x]` (`tanTiny_enclX`) and the binary64 quotient within the bound
of `tfMainQ_spec` of `tan x`, `|tan x| ≤ 2^61` (`tf_bound`); `tan x ≠ 0` on a nonzero binary32, as
`π` is irrational.
-/
module

public import Mathri.Tan.F32.IN.Fn
public import Mathri.Tan.F32.IN.TMD
public import Mathri.Sin.F32.IN.Spec
import Mathri.Tan.F32.Tiny

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (absInHardOK absInShell absInShellIR absInShellIR_eval absInShell_enclX
  absInShell_nan absInShell_zero hardWords inMainV rn_side_dn rn_side_up tinyAboveF tinyAboveIR
  tinyAboveIR_eval)
open Mathri.F32 (endsW_eq word_and_abs)
open Mathri.F32 (word32_toNat)

set_option maxRecDepth 8000

/-- The ends of `tinyAboveF` enclose `tan x` below `2^-12`. -/
private theorem tanTiny_encl {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.Encl (tinyAboveF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (tinyAboveF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Real.tan (F32.val x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hfw := (F32.fin_iff_word x).1 hx
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x hx
  have hpi := Real.pi_gt_three
  unfold tinyAboveF
  rw [word_and_abs _ hw, word32_toNat x]
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]
    rw [s4 hz, Real.tan_zero, ← s4 hz]
    exact F32.encl_self hx
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  have hx0 := s3 hz
  have hr := roundAt_tan_tiny32 (F32.onGrid_val hx) hx0 ht
  have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + 1#32).toNat =
      ExecFloat.Binary.toNatBits x + 1 := F32.word32_add_one (by omega)
  simp only [hz', ite_false, endsW_eq, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits, e1]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hs' : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_true]
    have xp : 0 < F32.val x := lt_of_le_of_ne (s1 hs) (Ne.symm hx0)
    have h1 : F32.val x ≤ Real.tan (F32.val x) := (Real.lt_tan xp (by
      have := le_abs_self (F32.val x); linarith)).le
    obtain ⟨a1, a2⟩ := F32.next_spec hx xp
    exact F32.encl_up hx a1 a2 h1 (rn_side_up hr)
  · have hs' : ¬ ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_false]
    have xn : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) hx0
    have h1 : Real.tan (F32.val x) ≤ F32.val x := by
      have := (Real.lt_tan (x := -F32.val x) (by linarith) (by
        have := neg_abs_le (F32.val x); linarith)).le
      rw [Real.tan_neg] at this; linarith
    obtain ⟨a1, a2⟩ := F32.prev_neg hx xn
    exact F32.encl_dn hx a1 a2 h1 (rn_side_dn hr)

/-- The ends of `tinyAboveF` enclose `tan x` strictly below `2^-12`: `[x, x]` at the zeros, and
elsewhere `tan x` rounds to nearest to `x ≠ tan x`; the inner end is `x`. -/
private theorem tanTiny_enclX {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.EnclX (tinyAboveF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (tinyAboveF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Real.tan (F32.val x)) := by
  have hE := tanTiny_encl hx ht
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hfw := (F32.fin_iff_word x).1 hx
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x hx
  have hpi := Real.pi_gt_three
  unfold tinyAboveF at hE ⊢
  rw [word_and_abs _ hw, word32_toNat x] at hE ⊢
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]
    rw [s4 hz, Real.tan_zero, ← s4 hz]
    exact F32.enclX_self hx
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  have hx0 := s3 hz
  have hr := roundAt_tan_tiny32 (F32.onGrid_val hx) hx0 ht
  have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + 1#32).toNat =
      ExecFloat.Binary.toNatBits x + 1 := F32.word32_add_one (by omega)
  simp only [hz', ite_false, endsW_eq, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits, e1] at hE ⊢
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hs' : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_true] at hE ⊢
    have xp : 0 < F32.val x := lt_of_le_of_ne (s1 hs) (Ne.symm hx0)
    have h1 : F32.val x < Real.tan (F32.val x) := Real.lt_tan xp (by
      have := le_abs_self (F32.val x); linarith)
    refine F32.enclX_rn hE hr h1.ne' (fun _ _ _ => ?_) (fun hn => absurd hn (not_lt.2 (by linarith)))
    unfold F32.signBit; simp only [decide_eq_false_iff_not]; omega
  · have hs' : ¬ ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_false] at hE ⊢
    have xn : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) hx0
    have h1 : Real.tan (F32.val x) < F32.val x := by
      have := Real.lt_tan (x := -F32.val x) (by linarith) (by
        have := neg_abs_le (F32.val x); linarith)
      rw [Real.tan_neg] at this; linarith
    refine F32.enclX_rn hE hr h1.ne (fun hp => absurd hp (not_lt.2 (by linarith))) (fun _ _ _ => ?_)
    unfold F32.signBit; simp only [decide_eq_true_eq]; omega

set_option maxHeartbeats 1000000 in
/-- The facts on the quotient that `absInShell_enclX` needs, for `tan`. -/
private theorem tfQV_main {P : CRTab} {W : CRWords} (hI : CRInst P W) (x : Binary32) (hx : F32.Fin32 x)
    (hlo : 1 / 4096 ≤ |F32.val x|)
    (hp : ∀ y : Binary32, F32.Fin32 y → |F32.val y - Real.tan (F32.val x)| ≤
      Mathri.TMD.tanfInB (F32.val x) → F32.val y = Real.tan (F32.val x)) :
    Fin64 (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      F32.Fin32 (rndF (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      F32.val (rndF (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) =
        Model.roundAt F32.fmt (val (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      |val (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - Real.tan (F32.val x)| ≤
        Mathri.TMD.tanfInB (F32.val x) ∧
      2 ^ (-150 : ℤ) < |val (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))| := by
  obtain ⟨fq, eq⟩ := tfMainQ_spec hI x hx hlo
  obtain ⟨hC, hb⟩ := tf_bound hx hlo
  set t := Real.tan (F32.val x) with ht
  set q := tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  have hT : |t| ≤ 2 ^ 61 := by
    rw [ht, Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
    have := Real.abs_sin_le_one (F32.val x)
    nlinarith
  have hr2 : |val q| ≤ 2 ^ (127 : ℤ) := by
    have h1 := abs_sub_abs_le_abs_sub (val q) t
    have : (2 : ℝ) ^ 62 ≤ 2 ^ (127 : ℤ) := by
      rw [show (2 : ℝ) ^ 62 = 2 ^ (62 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have := abs_nonneg t
    nlinarith
  have hx0 : F32.val x ≠ 0 := by
    intro h; rw [h, abs_zero] at hlo; norm_num at hlo
  have ht0 : t ≠ 0 := by
    rw [ht, Real.tan_eq_sin_div_cos]
    exact div_ne_zero (sin_ne_zero_of_grid (F32.onGrid_val hx) hx0)
      (cos_ne_zero_of_grid (F32.onGrid_val hx))
  exact inMainV fq eq hr2 ht0 hp

private theorem tanInFn_run (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash)
    (x : Binary32) : (tanInFn W ex name H).run x =
      ((absInShell true tinyAboveF (fun x => tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
        ex x).1,
       (absInShell true tinyAboveF (fun x => tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
        ex x).2.1) := by
  rw [Fn1I.run, show (tanInFn W ex name H).body = absInShellIR true tinyAboveIR (tfQVIR W) ex H from rfl,
    absInShellIR_eval true (fun x => tinyAboveIR_eval _ x) (tfQVIR_eval W) ex H x]

/-- **The strict enclosure of `tan x`**, given the strict axiom, with its hard cases as exceptions. -/
theorem tanInFn_spec {P : CRTab} {W : CRWords} (hI : CRInst P W)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.TanfInTMD hard)
    (hhard : absInHardOK true tinyAboveF
      (fun x => tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ex hard = true) :
    TanSpec32In (tanInFn W ex name H).run := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [tanInFn_run]
    exact absInShell_enclX (F := Real.tan) (B := Mathri.TMD.tanfInB)
      (fun t => by simp [Real.tan_neg]) (fun t => by simp [Mathri.TMD.tanfInB, Real.tan_neg, Real.cos_neg, abs_neg])
      (fun x hx ht => tanTiny_enclX hx ht) (fun x hx hlo hp => tfQV_main hI x hx hlo hp) htmd hw hex
      hhard x hx
  · rw [tanInFn_run]; exact absInShell_nan _ _ _ _ hx
  · rw [tanInFn_run]
    refine absInShell_zero _ _ _ (fun x hx h0 => ?_) hx h0
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
    unfold tinyAboveF
    rw [word_and_abs _ hw, hz]
    simp only [show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]

end Mathri.Tan
