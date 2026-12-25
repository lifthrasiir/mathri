/-
The `erfif` programs keep their promises in every rounding mode, from the axiom's statement
`Mathri.TMD.ErfifCell` and the checks `ExcOK` of the exceptions: `erfiF_spec` (correct rounding) and
`erfiInF_spec` (the strict enclosure).

For `0 < |x| < 1254107/2^17` the binary64 that the program rounds, the signed kernel or the one
listed, has the sign of `erfi x` and its magnitude lies in the cell of `|erfi x|` on the 25-bit grid
(`erfi_cell`), below the largest binary32 (`erfi_below`). From there on `|erfi x| ≥ 2^128`
(`erfi_top`), and `±2^200` rounds like it (`Mathri.Tgamma.huge_isRound`).
-/
module

public import Mathri.Special.Erfi.F32.Kernel
public import Mathri.Special.Erfi.F32.CR.TMD
public import Mathri.F32.CellSign
public import Mathri.Special.Silu.F32.GateSpec
import Mathri.Tgamma.F32.Ovf
import Mathri.Tgamma.F32.IN.Tail
import Mathri.F32.CellInSigned
import Mathri.F32.EndsSel
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Dual
import Mathri.F64.Mode
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Special.Erfi

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 endsW tail2FM cpLook_some' cpLook_none')
open Mathri.Erfc (erfcZ)
open Mathri.Special.Silu (SameCell sameCell_of zero_cases)
open Mathri.Special.Erfi.F32.Data (words smallQ)
open Mathri.Exp2.F64.AnyMode.Data (T512)

set_option exponentiation.threshold 2000

/-- The checks of the exceptions `X` against the axiom's list `near`: the listed words are positive
and below `wTop`, both signs of each are in `X`, and each binary64 of `X` lies in the cell listed for
the magnitude of its word, with the sign of its word. -/
structure ExcOK (X near : List (ℕ × ℕ)) : Prop where
  dom : near.all (fun p => decide (0 < p.1) && decide (p.1 < wTop)) = true
  cover : near.all (fun p => (X.map Prod.fst).contains p.1 &&
    (X.map Prod.fst).contains (p.1 + 2 ^ 31)) = true
  exc : X.all (fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup (p.1 % 2 ^ 31) with
    | some n => cpInCellS (decide (2 ^ 31 ≤ p.1)) n (f64w p.2)
    | none => false) = true

private theorem exc_spec {X near : List (ℕ × ℕ)} (h : ExcOK X near) {w z : ℕ}
    (hw : w < 2 ^ 32) (hz : cpLook X (BitVec.ofNat 32 w) = some z) :
    ∃ n, near.lookup (w % 2 ^ 31) = some n ∧
      cpInCellS (decide (2 ^ 31 ≤ w)) n (f64w z) = true := by
  obtain ⟨p, hp, hp1, hp2⟩ := cpLook_some' hz
  have hh := List.all_eq_true.1 h.exc p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hpx : p.1 = w := by
    have := congrArg BitVec.toNat hp1
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh.1, Nat.mod_eq_of_lt hw] at this
  rw [hpx, hp2] at hh
  cases hl : near.lookup (w % 2 ^ 31) with
  | none => rw [hl] at hh; exact absurd hh.2 (by simp)
  | some n => rw [hl] at hh; exact ⟨n, rfl, hh.2⟩

/-- Zeros and overflowing inputs are no exceptions. -/
private theorem look_none {X near : List (ℕ × ℕ)} (h : ExcOK X near) {w : ℕ} (hw : w < 2 ^ 32)
    (hs : w % 2 ^ 31 = 0 ∨ wTop ≤ w % 2 ^ 31) : cpLook X (BitVec.ofNat 32 w) = none := by
  cases hL : cpLook X (BitVec.ofNat 32 w) with
  | none => rfl
  | some z =>
    obtain ⟨n, hl, -⟩ := exc_spec h hw hL
    have := List.all_eq_true.1 h.dom _ (mem_of_lookup hl)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    omega

/-- What `erfiY` computes on the word `w`. -/
private theorem erfiY_eq (m : Mode) {w : ℕ} (hw : w < 2 ^ 32) :
    erfiY m T512 smallQ words (BitVec.ofNat 32 w) =
      if w % 2 ^ 31 < wTop then
        (if w < 2 ^ 31 then erfiK m T512 smallQ words (BitVec.ofNat 32 (w % 2 ^ 31))
          else -erfiK m T512 smallQ words (BitVec.ofNat 32 (w % 2 ^ 31)))
      else (if w < 2 ^ 31 then f64w Mathri.Tgamma.wHuge else f64w Mathri.Tgamma.wNHuge) := by
  have hax : BitVec.ofNat 32 w &&& 0x7fffffff#32 = BitVec.ofNat 32 (w % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.word_abs_toNat _ hw, BitVec.toNat_ofNat]; omega
  unfold erfiY
  dsimp only
  rw [hax, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt (by omega : w % 2 ^ 31 < 2 ^ 32),
    show (0x80000000#32).toNat = 2 ^ 31 from rfl]

theorem erfi_neg_iff {x : ℝ} : erfi x < 0 ↔ x < 0 := by
  have h := erfi_mono.lt_iff_lt (a := x) (b := 0)
  rwa [erfi_zero] at h

theorem erfi_abs (x : ℝ) : erfi |x| = |erfi x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (erfi_zero ▸ erfi_mono.monotone h)]
  · rw [abs_of_neg h, erfi_neg, abs_of_neg (erfi_neg_iff.2 h)]

set_option maxHeartbeats 1000000 in
/-- **The cell of the binary64 that the program rounds**, for `0 < |x|` below the word `wTop`. -/
theorem erfi_cell {X near : List (ℕ × ℕ)} (hX : ExcOK X near) (hax : Mathri.TMD.ErfifCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wTop) :
    SameCell (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (erfiY m T512 smallQ words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))
      (erfi (F32.val x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  have haf := F32.abs_fin hx
  have hav := F32.val_abs hx
  have hab := F32.toNatBits_abs32 x
  have hap : 0 < F32.val (ExecFloat.Binary.abs x) := by rw [hav]; exact abs_pos.2 h0
  have hneg : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ↔ F32.val x < 0 :=
    ⟨fun h => lt_of_le_of_ne (s2 h) h0, fun h => by
      by_contra hc; exact absurd (s1 (by omega)) (not_le.2 h)⟩
  -- the magnitude
  have hP : |F32.val x| ≤ 10032855 / 2 ^ 20 := by
    have hc := F32.word_cmp32 hx (c := 0x411916d7) (by norm_num)
    have hv : F32.wordAbs32 0x411916d7 = 10032855 / 2 ^ 20 := by
      unfold F32.wordAbs32; norm_num
    rw [hv] at hc
    unfold wTop at hhi
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x411916d7 with h | h
    · exact (hc.1 h).le
    · exact (hc.2.1 (by omega)).le
  have hbel := erfi_below hP
  rw [erfi_abs] at hbel
  have hmaxR : F32.maxR = 2 ^ 128 - 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hF0 : erfi (F32.val x) ≠ 0 := by
    intro h; rw [← erfi_zero] at h; exact h0 (erfi_mono.injective h)
  have hFp : 0 < |erfi (F32.val x)| := abs_pos.2 hF0
  have ha := hax _ haf hap (by rw [hav]; exact lt_of_le_of_lt hP (by norm_num))
  rw [hab, hav, erfi_abs] at ha
  set w := ExecFloat.Binary.toNatBits x with hwd
  unfold erfcZ
  cases hL : cpLook X (BitVec.ofNat 32 w) with
  | some z =>
    obtain ⟨n, hl, hc⟩ := exc_spec hX hw hL
    rw [hl] at ha
    obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hc
    refine ⟨zf, ?_, ?_, zmax, n, z1, z2, ha.1, ha.2⟩
    · intro hz; rw [hz, abs_zero] at z1; exact absurd z1 (not_lt.2 (g25_nonneg n))
    · rw [erfi_neg_iff, ← hneg, zs, decide_eq_true_eq]
  | none =>
    simp only
    have hl : near.lookup (w % 2 ^ 31) = none := by
      cases hl : near.lookup (w % 2 ^ 31) with
      | none => rfl
      | some v =>
        exfalso
        have := List.all_eq_true.1 hX.cover _ (mem_of_lookup hl)
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map] at this
        by_cases hs : w < 2 ^ 31
        · obtain ⟨p, hp, hp1⟩ := this.1
          exact cpLook_none' hL p hp (by rw [hp1, Nat.mod_eq_of_lt hs])
        · obtain ⟨p, hp, hp1⟩ := this.2
          exact cpLook_none' hL p hp (by rw [hp1]; congr 1; omega)
    rw [hl] at ha
    obtain ⟨n, a1, a2⟩ := ha
    obtain ⟨kf, ke⟩ := erfiK_spec m haf hap (by rw [hab]; exact hhi)
    rw [hab, hav, erfi_abs] at ke
    rw [hab] at kf
    rw [erfiY_eq m hw, ite_eq_left hhi]
    have key : ∀ {y : Binary64}, Fin64 y →
        |val y - erfi (F32.val x)| ≤ 1 / 2 ^ 49 * |erfi (F32.val x)| →
        SameCell y (erfi (F32.val x)) := fun {y} yf ye =>
      sameCell_of yf hF0 (by norm_num) ye (by rw [hmaxR]; linarith only [hbel, hFp]) a1 a2
        (by linarith only [a1, hFp]) (by linarith only [a2, hFp])
    by_cases hs : w < 2 ^ 31
    · rw [ite_eq_left hs]
      have hnn : 0 ≤ erfi (F32.val x) := erfi_zero ▸ erfi_mono.monotone (s1 hs)
      refine key kf ?_
      rw [abs_of_nonneg hnn] at ke ⊢; exact ke
    · rw [ite_eq_right hs]
      have hn := erfi_neg_iff.2 (hneg.1 (by omega))
      refine key (neg_fin kf) ?_
      rw [val_neg kf]
      rw [abs_of_neg hn] at ke ⊢
      rw [show -val (erfiK m T512 smallQ words (BitVec.ofNat 32 (w % 2 ^ 31))) - erfi (F32.val x) =
        -(val (erfiK m T512 smallQ words (BitVec.ofNat 32 (w % 2 ^ 31))) - -erfi (F32.val x)) by ring,
        abs_neg]
      exact ke

/-- From the word `wTop` on, `|erfi x| ≥ 2^128`, of the sign of `x`. -/
private theorem over {x : Binary32} (hx : F32.Fin32 x) (h : wTop ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 31 → 2 ^ 128 ≤ erfi (F32.val x)) ∧
    (¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 → erfi (F32.val x) ≤ -2 ^ 128) := by
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  have hv : F32.wordAbs32 wTop = 1254107 / 2 ^ 17 := by unfold F32.wordAbs32 wTop; norm_num
  have ha := erfi_top (Mathri.Special.Silu.le_abs_word hx (by unfold wTop; norm_num) hv h)
  constructor
  · intro hs; rwa [abs_of_nonneg (s1 hs)] at ha
  · intro hs; rw [abs_of_nonpos (s2 (by omega)), erfi_neg] at ha; linarith only [ha]

/-! ## The correctly rounded program -/

set_option maxRecDepth 100000 in
/-- `±0` give `±0` in every mode, by evaluation. -/
private theorem zeros (m : Mode) :
    rndM m (mul64M m (extM m (ExecFloat.Binary.ofNatBits 0)) (Exp10m1.hornerM m
      (mul64M m (extM m (ExecFloat.Binary.ofNatBits 0)) (extM m (ExecFloat.Binary.ofNatBits 0)))
        smallQ)) = ExecFloat.Binary.ofNatBits 0 ∧
    rndM m (-(mul64M m (extM m (ExecFloat.Binary.ofNatBits 0)) (Exp10m1.hornerM m
      (mul64M m (extM m (ExecFloat.Binary.ofNatBits 0)) (extM m (ExecFloat.Binary.ofNatBits 0)))
        smallQ))) = ExecFloat.Binary.ofNatBits 0x80000000 := by
  cases m <;> float_decide [rndM, mul64M, add64M, extM, f64w, Exp10m1.hornerM, smallQ]

/-- A NaN's word is none of the shell's constants. -/
private theorem nan_ne {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) (c : BitVec 32)
    (hc : (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false) :
    ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
  intro hxc
  have : x = ExecFloat.Binary.ofNatBits c.toNat := by
    rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [this, hc] at hx; exact Bool.false_ne_true hx

/-- **The correctly rounded program in every mode.** -/
theorem erfiF_spec {X near : List (ℕ × ℕ)} (hX : ExcOK X near) (hax : Mathri.TMD.ErfifCell near)
    (m : Mode) : ErfiSpec32RM m (erfiF m T512 smallQ words X) := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  have hfin : ∀ {x : Binary32}, F32.Fin32 x → erfiF m T512 smallQ words X x =
      rndM m (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (erfiY m T512 smallQ words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) := by
    intro x hx
    unfold erfiF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x),
      ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this), cpExc_look]
    unfold erfcZ
    cases cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) <;> rfl
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rw [hfin hx]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wTop
    · exact (erfi_cell hX hax m hx h0 ht).isRound m
    · obtain ⟨o1, o2⟩ := over hx (not_lt.1 ht)
      unfold erfcZ
      rw [look_none hX (F32.bits32_lt x) (Or.inr (not_lt.1 ht))]
      simp only
      rw [erfiY_eq m (F32.bits32_lt x), ite_eq_right ht]
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · rw [ite_eq_left hs]
        exact Mathri.Tgamma.huge_isRound m (lt_of_lt_of_le (by norm_num) (o1 hs))
      · rw [ite_eq_right hs]
        exact Mathri.Tgamma.nhuge_isRound m (o2 hs)
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    unfold erfiF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf, ite_eq_right (by omega),
      ite_eq_right (nan_ne hx _ (by decide)), ite_eq_right (nan_ne hx _ (by decide))]
    decide
  · unfold erfiF inf32; simp +decide only [ite_true, ite_false]
  · unfold erfiF ninf32; simp +decide only [ite_true, ite_false]
  · have hz := F32.word_zero hx h0
    rw [hfin hx]
    unfold erfcZ
    rw [look_none hX (F32.bits32_lt x) (Or.inl hz)]
    simp only
    rw [erfiY_eq m (F32.bits32_lt x), hz, ite_eq_left (by decide)]
    have hK : erfiK m T512 smallQ words (BitVec.ofNat 32 0) =
        mul64M m (extM m (ExecFloat.Binary.ofNatBits 0)) (Exp10m1.hornerM m
          (mul64M m (extM m (ExecFloat.Binary.ofNatBits 0)) (extM m (ExecFloat.Binary.ofNatBits 0)))
          smallQ) := by
      unfold erfiK
      dsimp only
      rw [ite_eq_left (by decide)]
      rfl
    rw [hK]
    obtain ⟨z1, z2⟩ := zeros m
    rcases zero_cases hx h0 with rfl | rfl
    · rw [ite_eq_left (by decide)]; exact z1
    · rw [ite_eq_right (by decide)]; exact z2

/-! ## The interval program -/

/-- **The interval program in every mode.** -/
theorem erfiInF_spec {X near : List (ℕ × ℕ)} (hX : ExcOK X near) (hax : Mathri.TMD.ErfifCell near)
    (m : Mode) : ErfiSpec32In (fun x =>
      ((erfiInF m T512 smallQ words X x).1, (erfiInF m T512 smallQ words X x).2.1)) := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  have htop : (BitVec.ofNat 32 wTop).toNat = wTop := by decide
  have hmaxR : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hw := F32.bits32_lt x
    have hz' : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
      intro hz
      have := congrArg BitVec.toNat hz
      rw [F32.word_abs_toNat _ hw] at this
      exact F32.word_nonzero hx h0 this
    show F32.EnclX (erfiInF m T512 smallQ words X x).1 (erfiInF m T512 smallQ words X x).2.1 _
    unfold erfiInF
    dsimp only
    rw [F32.word_abs_toNat _ hw,
      ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this), ite_eq_right hz', htop,
      F32.word32_toNat, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wTop
    · rw [ite_eq_left ht]
      obtain ⟨zf, -, zs, zm, n, h1, h2, h3, h4⟩ := erfi_cell hX hax m hx h0 ht
      refine F32.tail2M_enclX_cell_signed m zf zm ?_ zs h1 h2 h3 h4
      rw [← erfi_abs]
      exact (F32.min_le_abs_val hx h0).trans (le_erfi (abs_nonneg _))
    · rw [ite_eq_right ht]
      obtain ⟨o1, o2⟩ := over hx (not_lt.1 ht)
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · rw [ite_eq_left hs]; exact Mathri.Tgamma.enclX_big (hmaxR.trans_le (o1 hs))
      · rw [ite_eq_right hs]
        exact Mathri.Tgamma.enclX_nbig (by linarith only [hmaxR, o2 hs])
  · unfold erfiInF inf32 endsW; simp +decide only [ite_true, ite_false]
  · unfold erfiInF ninf32 endsW; simp +decide only [ite_true, ite_false]
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    unfold erfiInF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf, ite_eq_right (by omega),
      ite_eq_right (nan_ne hx _ (by decide)), ite_eq_right (nan_ne hx _ (by decide))]
    decide
  · have hw := F32.bits32_lt x
    have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 :=
      BitVec.eq_of_toNat_eq (by rw [F32.word_abs_toNat _ hw, F32.word_zero hx h0]; rfl)
    unfold erfiInF
    dsimp only
    rw [ite_eq_left (by rw [e]; decide), ite_eq_left e]

end Mathri.Special.Erfi
