/-
`mathri_dawsonf_cr` and `mathri_dawsonf_in` in every rounding mode, from the axiom
`Mathri.TMD.dawsonf_cell` and the checks of an instance (`CROK`): on `a = |x|`, the exception listed
for the word of `a` or the kernel's value lies in the cell of the 25-bit grid that holds `F(a)`
(`cell_spec`: by the axiom, or by `cell_near` and `cell_pow`). With the sign of `x`, it rounds like
`F(x)` (`Mathri.F32.isRound_of_cell_signed`), and its ends are those of `F(x)`.
-/
module

public import Mathri.Special.Dawson.F32.CR.Grid
public import Mathri.Special.Dawson.F32.CR.TMD
public import Mathri.Special.Dawson.F32.P0.Spec
public import Mathri.Erfc.F32.CR.Spec
public import Mathri.Erfc.F32.IN.CellFn
import Mathri.F32.CellNeg
import Mathri.F32.CellInSigned
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Dawson

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash Exp Ty Env)
open Mathri.F32 (cpLook_some' cpLook_none')
open Mathri.Erfc (erfcExcOK erfcCover erfcZ erfcZIR erfcZIR_evalM)
open Mathri.Special.Dawson.F32.Data (Q words)

/-- Every listed word is in the axiom's range. -/
def nearInRange (near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (0x39000000 ≤ p.1) &&
    !(decide (0x4b800000 ≤ p.1) && decide (p.1 % 2 ^ 23 = 0))

/-- The checks of an instance, beside the axiom and the kernel's. -/
structure CROK (X near : List (ℕ × ℕ)) : Prop where
  nearOK : nearInRange near = true
  cover : erfcCover near X = true
  excOK : erfcExcOK X near = true

/-- The kernel with the exceptions, on the word of `|x|`. -/
def zval (m : Mode) (X : List (ℕ × ℕ)) (ax : BitVec 32) : Binary64 :=
  erfcZ X ax (valM m Q words ax)

/-- An unlisted word has no exception. -/
theorem zval_none {X near : List (ℕ × ℕ)} (h : erfcExcOK X near = true) (m : Mode) {w : ℕ}
    (hw : w < 2 ^ 32) (hl : near.lookup w = none) :
    zval m X (BitVec.ofNat 32 w) = valM m Q words (BitVec.ofNat 32 w) := by
  unfold zval erfcZ
  cases hL : cpLook X (BitVec.ofNat 32 w) with
  | none => rfl
  | some z =>
    exfalso
    obtain ⟨p, hp, hp1, -⟩ := cpLook_some' hL
    have hh := List.all_eq_true.1 h p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    have hpx : p.1 = w := by
      have := congrArg BitVec.toNat hp1
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh.1,
        Nat.mod_eq_of_lt hw] at this
    rw [hpx, hl] at hh
    exact absurd hh.2 (by simp)

/-- A word outside the axiom's range is not listed. -/
theorem lookup_none {near : List (ℕ × ℕ)} (h : nearInRange near = true) {w : ℕ}
    (hout : w < 0x39000000 ∨ (0x4b800000 ≤ w ∧ w % 2 ^ 23 = 0)) : near.lookup w = none := by
  cases hl : near.lookup w with
  | none => rfl
  | some n =>
    exfalso
    have := List.all_eq_true.1 h _ (mem_of_lookup hl)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    omega

/-- **Every positive finite `a`**: the binary64 is in the cell of `F(a)`. -/
theorem cell_spec {X near : List (ℕ × ℕ)} (h : CROK X near) (hax : Mathri.TMD.DawsonfCell near)
    (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (h31 : ExecFloat.Binary.toNatBits a < 0x7f800000) :
    InCellOf (zval m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a))) (dawsonR (F32.val a)) := by
  have hw : ExecFloat.Binary.toNatBits a < 2 ^ 32 := by omega
  by_cases h1 : ExecFloat.Binary.toNatBits a < 0x39000000
  · rw [zval_none h.excOK m hw (lookup_none h.nearOK (Or.inl h1))]
    exact cell_near m ha hp h1
  by_cases h2 : 0x4b800000 ≤ ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a % 2 ^ 23 = 0
  · rw [zval_none h.excOK m hw (lookup_none h.nearOK (Or.inr h2))]
    exact cell_pow m ha hp h31 h2.1 h2.2
  have h13 : 1 / 2 ^ 13 ≤ F32.val a := by
    have := Mathri.Erfc.le_abs_word ha (c := 0x39000000) (v := 1 / 2 ^ 13) (by norm_num)
      (by unfold F32.wordAbs32; norm_num) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rwa [abs_of_pos hp] at this
  have hc := hax a ha h13 h2
  have hF0 := dawsonR_pos hp
  have hF1 := dawsonR_le_one hp.le
  set F := dawsonR (F32.val a) with hFd
  unfold zval erfcZ
  cases hL : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) with
  | some z =>
    simp only
    obtain ⟨p, hpE, hp1, hp2⟩ := cpLook_some' hL
    have hpp := List.all_eq_true.1 h.excOK p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpp
    obtain ⟨hp32, hpc⟩ := hpp
    have hpx : ExecFloat.Binary.toNatBits a = p.1 := by
      have := congrArg BitVec.toNat hp1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
        Nat.mod_eq_of_lt hw] at this
      exact this.symm
    rw [← hpx] at hpc
    cases hl : near.lookup (ExecFloat.Binary.toNatBits a) with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc hc
      obtain ⟨zf, z1, z2, zmax⟩ := cpInCell_spec hpc
      rw [← hp2]
      exact ⟨zf, n, z1, z2, zmax, hc.1, hc.2⟩
  | none =>
    simp only
    have hnone := cpLook_none' hL
    have hl : near.lookup (ExecFloat.Binary.toNatBits a) = none := by
      cases hl : near.lookup (ExecFloat.Binary.toNatBits a) with
      | none => rfl
      | some v =>
        exfalso
        have := List.all_eq_true.1 h.cover _ (mem_of_lookup hl)
        simp only [List.contains_iff_mem, List.mem_map] at this
        obtain ⟨p, hp, hp1⟩ := this
        exact hnone p hp (by rw [hp1])
    rw [hl] at hc
    obtain ⟨n, h1', h2'⟩ := hc
    obtain ⟨hyf, hyF⟩ := val_spec m ha hp (by omega) (by omega)
    obtain ⟨hy1, hy2⟩ := abs_le.1 hyF
    have hM : (4 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    refine ⟨hyf, n, by linarith only [hy1, h1'], by linarith only [hy2, h2'], ?_, ?_, ?_⟩
    · linarith only [hy2, hF1, hF0, hM]
    · linarith only [h1', hF0]
    · linarith only [h2', hF0]

/-- `|x|` for a finite nonzero `x`. -/
theorem abs_facts {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.Fin32 (ExecFloat.Binary.abs x) ∧ 0 < F32.val (ExecFloat.Binary.abs x) ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 0x7f800000 := by
  refine ⟨F32.abs_fin hx, by rw [F32.val_abs hx]; exact abs_pos.2 h0, ?_⟩
  rw [F32.toNatBits_abs32]
  have := F32.fin_ax hx; rwa [F32.ax_toNat] at this

/-- The shell on a finite nonzero `x`. -/
theorem shellF_nz (m : Mode) (K : BitVec 32 → Binary64) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) :
    shellF m K x = rndM m (sgnF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (K (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x))))) := by
  have hw := F32.bits32_lt x
  have hnz : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    intro hz
    have := congrArg BitVec.toNat hz
    rw [F32.word_abs_toNat _ hw] at this
    exact h0 ((F32.val_word_sign x hx).2.2.2 this)
  unfold shellF
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this),
    ite_eq_right hnz, mask_abs]

/-- **Every finite nonzero input**: the rounding of `F(x)` in `m`. -/
theorem cr_isRound {X near : List (ℕ × ℕ)} (h : CROK X near) (hax : Mathri.TMD.DawsonfCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.IsRound m (dawsonR (F32.val x)) (shellF m (zval m X) x) := by
  obtain ⟨haf, hap, ha31⟩ := abs_facts hx h0
  obtain ⟨zf, n, z1, z2, z3, f1, f2⟩ := cell_spec h hax m haf hap ha31
  rw [shellF_nz m _ hx h0]
  rw [F32.val_abs hx, ← abs_dawsonR] at f1 f2
  set z := zval m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)))
  obtain ⟨sf, -, sa⟩ := sgn_spec hx zf
  have hz0 : 0 < val z := (g25_nonneg n).trans_lt z1
  rw [← abs_of_pos hz0, ← sa] at z1 z2 z3
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  refine F32.isRound_of_cell_signed m n sf (fun h => ?_) ?_ z3 z1 z2 f1 f2
  · rw [h, abs_zero, abs_of_pos hz0] at sa; exact hz0.ne sa
  · unfold sgnF
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x)]
    by_cases hs : ExecFloat.Binary.toNatBits x < 0x80000000
    · rw [ite_eq_left hs]
      have := dawsonR_pos (lt_of_le_of_ne (s1 hs) (Ne.symm h0))
      constructor <;> intro h' <;> linarith only [h', this, hz0]
    · rw [ite_eq_right hs, val_neg zf]
      have := dawsonR_pos (neg_pos.2 (lt_of_le_of_ne (s2 (by omega)) h0))
      rw [dawsonR_neg] at this
      constructor <;> intro _ <;> linarith only [this, hz0]

/-- The program of `mathri_dawsonf_cr`. -/
def crFn (X : List (ℕ × ℕ)) (H : ExHash) (name : String) : Mathri.IR.Fn1 :=
  shellFn (erfcZIR H X (valIR Q words)) name

/-- **`mathri_dawsonf_cr` in every mode**, from the checks and the axiom's statement. -/
theorem crFn_spec {X near : List (ℕ × ℕ)} (h : CROK X near) (hax : Mathri.TMD.DawsonfCell near)
    {H : ExHash} (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    DawsonSpec32RM m ((crFn X H name).runM m) := by
  rw [show (crFn X H name).runM m = shellF m (zval m X) from by
    funext x
    refine shellFn_runM m (fun ax ux x => ?_) name x
    rw [erfcZIR_evalM m hH, valIR_evalM]; rfl]
  obtain ⟨s1, s2, s3⟩ := shellF_special m (zval m X)
  exact ⟨fun x hx h0 => cr_isRound h hax m hx h0, s1, s2, s3,
    fun x hx h0 => shellF_zero _ _ hx h0⟩

/-- **Round to nearest**: `DawsonSpec32CR`. -/
theorem spec32CR_of_RM {f : Binary32 → Binary32} (h : DawsonSpec32RM .nearest f) :
    DawsonSpec32CR f := by
  have g : ∀ z : ℤ, |z| < 2 ^ 24 → Model.roundAt F32.fmt (z : ℝ) .nearest = z := fun z hz =>
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨z, 0, by norm_num, hz,
      by norm_num⟩) _
  obtain ⟨hr, he⟩ := h
  refine ⟨fun x hx => ?_, he⟩
  by_cases h0 : F32.val x = 0
  · have hz := g 0 (by norm_num)
    rw [Int.cast_zero] at hz
    rw [he.2.2.2 x hx h0, h0, dawsonR_zero, hz]
    exact ⟨hx, rfl⟩
  · have hb : |dawsonR (F32.val x)| ≤ 1 := by
      rw [abs_dawsonR]; exact dawsonR_le_one (abs_nonneg _)
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    have r1 := Model.roundAt_mono F32.fmt b2 .nearest
    have r2 := Model.roundAt_mono F32.fmt b1 .nearest
    have h1 := g 1 (by norm_num)
    have h2 := g (-1) (by norm_num)
    push_cast at h1 h2
    rw [h1] at r1; rw [h2] at r2
    have hr' := hr x hx h0
    have hM : (4 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    unfold F32.IsRound at hr'
    rw [ite_eq_left (by rw [abs_le]; constructor <;> linarith only [r1, r2, hM])] at hr'
    exact ⟨hr'.1, hr'.2.1⟩

end Mathri.Special.Dawson
