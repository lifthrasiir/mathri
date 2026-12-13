/-
The interval shell `l2InShell` against an enclosure of a function `F` with `F 1 = 0`, given what the
family proves about its kernel (`l2InShell_enclX`), and at the special inputs (`l2InShell_ends`); and
`log2f_in` (`l2InFn_spec`).

* At `x = 1` the program's result is checked by running it: `[+0, +0]` (`l2InHardOK` on `1`).
* Elsewhere the kernel's value `v` is within `B` of `F`, `RN(v)` is a finite nonzero binary32, and the
  strict table-maker's dilemma either lists the ends (the exceptions and the exact values, checked
  by running the program) or leaves no binary32 within `B` of `F`: then `F32.tail_enclX`.
  The ends are strict (`F32.EnclX`).
-/
module

public import Mathri.Log2.F32.IN.Fn
public import Mathri.Log2.F32.Spec
public import Mathri.Log2.F32.IN.TMD
public import Mathri.F32.EndsEx
import Mathri.F32.Decode
import Mathri.F32.Hard
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inExF_skip inTailF)
open Mathri.F32 (lookup_mem)
open Mathri.F32 (word32_toNat inf32 ninf32)

set_option maxRecDepth 8000

/-- The program on the hard cases: the listed ends. -/
def l2InHardOK (ker : Binary32 → Binary64) (ex : List (BitVec 32 × BitVec 32))
    (hard : List (ℕ × ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.toNatBits (l2InShell ker ex (ExecFloat.Binary.ofNatBits p.1)).1 == p.2.1 &&
    ExecFloat.Binary.toNatBits (l2InShell ker ex (ExecFloat.Binary.ofNatBits p.1)).2.1 == p.2.2

/-- The only binary32 of value `1`. -/
private theorem val_one_eq {x : Binary32} (hx : F32.Fin32 x) (h1 : F32.val x = 1) :
    x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
  obtain ⟨hof, hov⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  have sx := (F32.word_pos hx (by rw [h1]; norm_num)).2
  have so := (F32.word_pos hof (by rw [hov]; norm_num)).2
  have e1 := F32.val_eq_wordVal hx (by omega)
  have e2 := F32.val_eq_wordVal hof (by omega)
  have hw : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x)
      (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32)) with h | h | h
    · have := F32.wordVal_lt h; rw [← e1, ← e2, h1, hov] at this; norm_num at this
    · exact h
    · have := F32.wordVal_lt h; rw [← e1, ← e2, h1, hov] at this; norm_num at this
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, hw, ExecFloat.Binary.ofNatBits_toNatBits]

/-- A value within a small relative error of `f`, `|f| ≥ 2^-149`, is above `2^-150` in magnitude. -/
theorem gt_m150_of_abs {v f c : ℝ} (hf : 2 ^ (-149 : ℤ) ≤ |f|) (hb : |v - f| ≤ c * |f|)
    (hc : c ≤ 1 / 4) : 2 ^ (-150 : ℤ) < |v| := by
  have e : (2 : ℝ) ^ (-150 : ℤ) = 2 ^ (-149 : ℤ) / 2 := by
    rw [show (-150 : ℤ) = -149 - 1 by norm_num, zpow_sub_one₀ two_ne_zero]; ring
  have p := two_zpow_pos (-149 : ℤ)
  have t := abs_sub_abs_le_abs_sub f v
  rw [abs_sub_comm] at t
  have : c * |f| ≤ |f| / 4 := by nlinarith [abs_nonneg f]
  rw [e]
  generalize (2 : ℝ) ^ (-149 : ℤ) = P at *
  linarith only [hf, p, this, hb, t]

/-- The main path of the program on a positive finite input. -/
private theorem l2InShell_pos (ker : Binary32 → Binary64) (ex : List (BitVec 32 × BitVec 32))
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    l2InShell ker ex x =
      inTailF ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ker x) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have ht := (l2Test _ hw).2 (word_pos hx hpos)
  unfold l2InShell; simp only [ht, ite_true]

/-- **The strict enclosure on finite positive inputs**, from the family's facts. -/
theorem l2InShell_enclX {ker : Binary32 → Binary64}
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} {F B : ℝ → ℝ}
    (hF1 : F 1 = 0)
    (hMain : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.val x ≠ 1 →
      Fin64 (ker x) ∧ F32.Fin32 (rndF (ker x)) ∧
        F32.val (rndF (ker x)) = Model.roundAt F32.fmt (val (ker x)) ∧
        |val (ker x) - F (F32.val x)| ≤ B (F32.val x) ∧ 2 ^ (-150 : ℤ) < |val (ker x)| ∧
        2 ^ (-149 : ℤ) < |F (F32.val x)|)
    (htmd : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x →
      match hard.lookup (ExecFloat.Binary.toNatBits x) with
      | some (l, h) => F32.Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
          (F (F32.val x)) ∧
          (l ≠ h → ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ F (F32.val x))
      | none => ∀ y : Binary32, F32.Fin32 y → B (F32.val x) < |F32.val y - F (F32.val x)|)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (hhard : l2InHardOK ker ex hard = true)
    (hone : l2InHardOK ker ex [(0x3f800000, 0, 0)] = true)
    (x : Binary32) (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    F32.EnclX (l2InShell ker ex x).1 (l2InShell ker ex x).2.1 (F (F32.val x)) := by
  by_cases h1 : F32.val x = 1
  · rw [h1, hF1, val_one_eq hx h1]
    simp only [l2InHardOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      beq_iff_eq] at hone
    obtain ⟨e1, e2⟩ := hone
    obtain ⟨hzf, hzv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (l2InShell ker ex _).1, e1,
      ← ExecFloat.Binary.ofNatBits_toNatBits (l2InShell ker ex _).2.1, e2]
    have := F32.enclX_self hzf
    rwa [hzv, Rat.cast_zero] at this
  have hT := htmd x hx hpos
  obtain ⟨kf, rf, rv, kb, kz, hF⟩ := hMain x hx hpos h1
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits x) with
  | some y =>
    obtain ⟨l, h⟩ := y
    simp only [hl] at hT
    have hm := List.all_eq_true.1 hhard _ (lookup_mem hl)
    simp only [Bool.and_eq_true, beq_iff_eq, ExecFloat.Binary.ofNatBits_toNatBits] at hm
    obtain ⟨e1, e2⟩ := hm
    rw [← e1, ← e2, ExecFloat.Binary.ofNatBits_toNatBits, ExecFloat.Binary.ofNatBits_toNatBits] at hT
    obtain ⟨hE, hn⟩ := hT
    have inj : ∀ a b : Binary32, ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b →
        a = b := fun a b h => by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits a, h, ExecFloat.Binary.ofNatBits_toNatBits]
    exact F32.enclX_abs hE hF fun hne => hn fun heq => hne (inj _ _ heq)
  | none =>
    rw [hl] at hT
    have ht := F32.tail_enclX kf rf rv (.inr (rv ▸ F32.rn_ne_zero kz)) kb hT
    rw [l2InShell_pos ker ex hx hpos]
    unfold inTailF
    split_ifs
    · exact ht
    rw [inExF_skip]
    · exact ht
    · intro p hp he
      have := List.all_eq_true.1 hex p hp
      rw [he, word32_toNat, hl] at this
      simp at this

/-- The special inputs, for any shell run as `f`. -/
theorem l2InShell_ends {f : Binary32 → Binary32 × Binary32} {ker : Binary32 → Binary64}
    {ex : List (BitVec 32 × BitVec 32)}
    (hf : ∀ x, f x = ((l2InShell ker ex x).1, (l2InShell ker ex x).2.1)) :
    Log2SpecEnds32In f := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hmain : ∀ x : Binary32,
      ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000) →
      ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat :=
    fun x h h' => h ((l2Test _ (hw x)).1 h')
  have hne : ∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ∀ c : BitVec 32,
      (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
      ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
    intro x hx c hc hxc
    have : x = ExecFloat.Binary.ofNatBits c.toNat := by
      rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [this, hc] at hx; exact Bool.false_ne_true hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx h0
    obtain ⟨-, -, h3, -⟩ := F32.val_word_sign x hx
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact h3 h h0
    have ht := hmain x (by omega)
    have ha : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [F32.word_abs_toNat _ (hw x), hz]; decide
    rw [hf]; unfold l2InShell; simp only [ht, ha, ite_false, ite_true]; rfl
  · intro x hx hneg
    obtain ⟨h1, -, h3, h4⟩ := F32.val_word_sign x hx
    have hs : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; push Not at h; linarith [h1 h]
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
      intro h; linarith [h4 h]
    have ht := hmain x (by omega)
    have ha : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [F32.word_abs_toNat _ (hw x)]; simp only [BitVec.toNat_ofNat]; omega
    have hi : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [F32.word32_toNat] at this
      simp only [BitVec.toNat_ofNat] at this; omega
    rw [hf]; unfold l2InShell; simp only [ht, ha, hi, ite_false]; decide
  · intro x hx
    have hnf : ¬ F32.Fin32 x := by
      intro hf'
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf')
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hnf ((F32.fin_iff_word x).2 h)
    have ht := hmain x (by have := hw x; omega)
    have ha : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [F32.word_abs_toNat _ (hw x)]; simp only [BitVec.toNat_ofNat]; omega
    rw [hf]; unfold l2InShell
    simp only [ht, ha, hne x hx 0x7f800000#32 (by decide), ite_false]
    decide
  · rw [hf]; unfold l2InShell inf32; simp +decide only [ite_true, ite_false]
  · rw [hf]; unfold l2InShell ninf32; simp +decide only [ite_false]

/-! ## `log2f_in` -/

/-- The interval program around the kernel of `W`. -/
def l2InFn (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, l2InShellIR (l2KerIR W) ex H⟩

private theorem l2InFn_run (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash)
    (x : Binary32) : (l2InFn W ex name H).run x =
      ((l2InShell (l2KerF W) ex x).1, (l2InShell (l2KerF W) ex x).2.1) := by
  rw [Fn1I.run, show (l2InFn W ex name H).body = l2InShellIR (l2KerIR W) ex H from rfl,
    l2InShellIR_eval (l2KerIR_eval W) ex H x]

/-- **The strict enclosure of `log2 x`**, given the strict axiom, with its inexact hard cases as
exceptions. -/
theorem l2InFn_spec {W : L2Words} {c1 c2 c3 c4 c5 c6 c7 : ℚ} (hI : L2Inst W c1 c2 c3 c4 c5 c6 c7)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.Log2fInTMD hard)
    (hhard : l2InHardOK (l2KerF W) ex hard = true)
    (hone : l2InHardOK (l2KerF W) ex [(0x3f800000, 0, 0)] = true) :
    Log2Spec32In (l2InFn W ex name H).run := by
  refine ⟨fun x hx hpos => ?_, l2InShell_ends (l2InFn_run W ex name H)⟩
  rw [l2InFn_run]
  refine l2InShell_enclX (F := Real.logb 2) (B := Mathri.TMD.log2fB) Real.logb_one
    (fun x hx hpos h1 => ?_) htmd hex hhard hone x hx hpos
  obtain ⟨kf, -⟩ := l2Ker_spec hI hx hpos
  obtain ⟨rf, rv, -, kb⟩ := l2Main hI hx hpos
  obtain ⟨-, -, hl⟩ := logb2_ok x hx hpos
  refine ⟨kf, rf, rv, kb h1, gt_m150_of_abs
    (c := (if |F32.val x - 1| < 1 / 32 then (8 : ℝ) else 2) / 2 ^ 53)
    ((show (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 26 by norm_num).trans (hl h1)) (kb h1)
    (by split_ifs <;> norm_num), lt_of_lt_of_le (by norm_num) (hl h1)⟩

end Mathri.Log2
