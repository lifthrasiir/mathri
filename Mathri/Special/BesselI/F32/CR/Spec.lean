/-
`mathri_i0f_cr`, `mathri_i1f_cr` and their interval versions against their promises, given the checks and
the axioms: a binary64 in the cell of `T` rounds like `T` (`Mathri.Special.Sech.cell_rn`) and has its ends
(`Mathri.Cbrt.F32.CellOf.enclX2`); from the overflow threshold on the results are constants. The interval
versions keep their promise in every rounding mode, `_cr` in round-to-nearest.
-/
module

public import Mathri.Special.BesselI.F32.CR.Kernel
public import Mathri.Special.Sech.F32.CR.Spec
public import Mathri.Special.Sech.F32.IN.Spec
import Mathri.F32.InMin
import Mathri.F32.EndsX
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.BesselI

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64 Mathri.CellPoly
open Mathri.IR (Mode)
open Mathri.F32 (inf32 ninf32 EnclX wordAbs32 wordOf)
open Mathri.Cbrt.F32 (CellOf)
open Mathri.TMD (BesCell)
open Mathri.Special.Sech (RecipOK zOf fw cell_rn enclX_max enclX_nmax word_fin word_nan ax_eq)

set_option exponentiation.threshold 2000

section

variable {q fm odd : Bool} {T : BitVec 32} {w : ℕ} {ws : List ℕ} {S : List (BitVec 32 × ℕ)}
  {X : List (ℕ × ℕ)}

/-- What `bes_cell` gives, and the size of the function from the threshold on. -/
structure CellOK (m : Mode) (q fm odd : Bool) (T : BitVec 32) (w : ℕ) (ws : List ℕ) (S : List (BitVec 32 × ℕ))
    (X : List (ℕ × ℕ)) : Prop where
  hT : 2 ^ 23 < T.toNat ∧ T.toNat < 0x7f800000
  cell : ∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < T.toNat →
    CellOf (besG odd.toNat (F32.val x)) (zOf X (wordOf x) (besK m q fm odd w ws S x))
  big : ∀ x : Binary32, F32.Fin32 x → T.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
    2 ^ 128 ≤ |besG odd.toNat (F32.val x)|
  small : ∀ x : Binary32, F32.Fin32 x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < T.toNat →
    |besG odd.toNat (F32.val x)| < 2 ^ 128

theorem cellOK {m : Mode} {C : List (ℕ × ℕ)} {c : ℕ × ℕ}
    (ok : BesOK 50 odd.toNat T w ws S C c) (hc2 : c.2 ≤ 2116) {K : Sech.Ker} (hK : K.lo = 0x39800000#32)
    {near : List (ℕ × ℕ)} (okX : RecipOK odd K X near) {hi : ℝ} (hhi : hi = wordAbs32 T.toNat)
    (hax : BesCell (besG odd.toNat) hi near) : CellOK m q fm odd T w ws S X where
  hT := ok.hT
  cell := fun _ hx h0 h => bes_cell m q fm odd ok hc2 hK okX hhi hax hx h0 h
  big := fun x hx h => by
    rw [abs_besG]
    refine ok.big ?_
    obtain ⟨-, k2, k3⟩ := F32.word_cmp32 hx ok.hT.1.le
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · exact (k3 h').le
    · exact (k2 h'.symm).ge
  small := fun x hx h => by
    rw [abs_besG]
    exact (ok.small (abs_nonneg _) (F32.word_lt_le32 hx ok.hT.1 h)).1.trans_lt (by norm_num)

theorem besG_zero0 : besG 0 0 = 1 := by
  have h := serS_eq 0 0 0 0
  have : serF 0 0 = 1 := by
    unfold serF
    rw [tsum_eq_single 0 (fun k hk => by rw [zero_pow hk, mul_zero])]
    unfold bC bD; norm_num
  unfold besG; norm_num [this]

/-- The rounding of the zero input of `I₀`. -/
private theorem one_word : F32.Fin32 (fw 0x3f800000#32) ∧ F32.val (fw 0x3f800000#32) = 1 := by
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  push_cast at v1; exact ⟨f1, v1⟩

/-- **The finite inputs of the correctly rounded programs.** -/
theorem besCRF_fin (ok : CellOK .nearest q fm odd T w ws S X) (hz : zOf X (0#32) (f64w 0x3ff0000000001000) =
      f64w 0x3ff0000000001000) (hz' : zOf X (0x80000000#32) (f64w 0x3ff0000000001000) =
      f64w 0x3ff0000000001000) {x : Binary32} (hx : F32.Fin32 x) :
    (|besG odd.toNat (F32.val x)| < 2 ^ 128 → F32.Fin32 (besCRF q fm odd T w ws S X x) ∧
      F32.val (besCRF q fm odd T w ws S X x) =
        Model.roundAt F32.fmt (besG odd.toNat (F32.val x))) ∧
    (2 ^ 128 ≤ |besG odd.toNat (F32.val x)| → besCRF q fm odd T w ws S X x = infF odd (wordOf x)) := by
  unfold besCRF
  rw [F32.ax_toNat]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < T.toNat
  · rw [ite_eq_left h1]
    refine ⟨fun _ => ?_, fun h => absurd (ok.small x hx h1) (not_lt.2 h)⟩
    by_cases h0 : F32.val x = 0
    · have hw := F32.word_zero hx h0
      have hax : wordOf x &&& 0x7fffffff#32 = 0#32 := ax_eq.2 hw
      cases odd with
      | true =>
        rw [ite_eq_left ⟨rfl, hax⟩, h0]
        refine ⟨hx, ?_⟩
        rw [show besG true.toNat 0 = 0 by simp [besG]]
        have := F32.roundAt_of_onGrid (F32.onGrid_val hx)
        rw [h0] at this; exact this.symm
      | false =>
        rw [ite_eq_right (by simp), h0, Bool.toNat_false, besG_zero0]
        have hk : besK .nearest q fm false w ws S x = f64w 0x3ff0000000001000 := by
          unfold besK; rw [hax, ite_eq_left (by decide), ite_eq_right (by decide)]
        have hx2 : wordOf x = 0#32 ∨ wordOf x = 0x80000000#32 := by
          have := F32.bits32_lt x
          rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨
            ExecFloat.Binary.toNatBits x = 0x80000000) with h | h
          · left; unfold F32.wordOf; rw [h]
          · right; unfold F32.wordOf; rw [h]
        have e : rndM .nearest (f64w 0x3ff0000000001000) = fw 0x3f800000#32 := by decide +kernel
        have hz2 : zOf X (wordOf x) (besK .nearest q fm false w ws S x) = f64w 0x3ff0000000001000 := by
          rw [hk]; rcases hx2 with h | h <;> rw [h] <;> assumption
        rw [hz2, e]
        obtain ⟨f1, v1⟩ := one_word
        refine ⟨f1, ?_⟩
        have hg := F32.onGrid_val f1
        rw [v1] at hg ⊢
        exact (F32.roundAt_of_onGrid hg).symm
    · rw [ite_eq_right fun h => F32.word_nonzero hx h0 (ax_eq.1 h.2)]
      exact cell_rn (ok.cell x hx h0 h1)
  · rw [ite_eq_right h1, ite_eq_left (by exact word_fin hx)]
    exact ⟨fun h => absurd h (not_lt.2 (ok.big x hx (not_lt.1 h1))), fun _ => rfl⟩

/-- Past the finite numbers the programs agree with those of `_p0`. -/
theorem besCRF_ends (hT : T.toNat < 0x7f800000) {x : Binary32}
    (h : 0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    besCRF q fm odd T w ws S X x = besF q fm odd T w ws S x := by
  have e0 : (0x7f800000#32).toNat = 0x7f800000 := rfl
  unfold besCRF besF
  rw [F32.ax_toNat, e0]
  simp only [ite_eq_right (show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < T.toNat by omega),
    ite_eq_right (show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 by omega)]

/-- The sign of an odd function's `∞`. -/
theorem infF_sign {x : Binary32} (hx : F32.Fin32 x) :
    (2 ^ 128 ≤ besG 1 (F32.val x) → ExecFloat.Binary.toNatBits x < 2 ^ 31) ∧
      (besG 1 (F32.val x) ≤ -2 ^ 128 → ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31) := by
  have hF := (serF_pos 1 (sq_nonneg (F32.val x / 2))).le
  unfold besG
  rw [pow_one]
  constructor
  · intro h; by_contra hs
    have h1 := (F32.val_word_sign x hx).2.1 (not_lt.1 hs)
    have h2 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [h1] : F32.val x / 2 ≤ 0) hF
    exact absurd (h.trans h2) (by norm_num)
  · intro h hs
    have h1 := (F32.val_word_sign x hx).1 hs
    have h2 := mul_nonneg (by linarith only [h1] : 0 ≤ F32.val x / 2) hF
    exact absurd (h2.trans h) (by norm_num)

theorem i0CR_spec (ok : CellOK .nearest q fm false T w ws S X) (hz : zOf X (0#32) (f64w 0x3ff0000000001000) =
      f64w 0x3ff0000000001000) (hz' : zOf X (0x80000000#32) (f64w 0x3ff0000000001000) =
      f64w 0x3ff0000000001000) : I0Spec32CR (besCRF q fm false T w ws S X) := by
  obtain ⟨e1, e2, e3⟩ := besF_ends q fm false ok.hT.2 w ws S
  have hp : ∀ v, |besG 0 v| = besG 0 v := fun v => abs_of_pos (by
    rw [besG, pow_zero, one_mul]; exact serF_pos 0 (sq_nonneg _))
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [i0R_besG] at h ⊢
    exact (besCRF_fin ok hz hz' hx).1 (by rw [Bool.toNat_false, hp]; exact h)
  · rw [i0R_besG] at h
    exact (besCRF_fin ok hz hz' hx).2 (by rw [Bool.toNat_false, hp]; exact h)
  · rw [besCRF_ends ok.hT.2 (word_nan hx).le]; exact e3 x hx
  · rw [besCRF_ends ok.hT.2 (by decide)]; exact e1
  · rw [besCRF_ends ok.hT.2 (by decide)]; exact e2

theorem i1CR_spec (ok : CellOK .nearest q fm true T w ws S X) (hz : zOf X (0#32) (f64w 0x3ff0000000001000) =
      f64w 0x3ff0000000001000) (hz' : zOf X (0x80000000#32) (f64w 0x3ff0000000001000) =
      f64w 0x3ff0000000001000) : I1Spec32CR (besCRF q fm true T w ws S X) := by
  obtain ⟨e1, e2, e3⟩ := besF_ends q fm true ok.hT.2 w ws S
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_,
    fun x hx h0 => ?_⟩
  · rw [i1R_besG] at h ⊢
    exact (besCRF_fin ok hz hz' hx).1 h
  · rw [i1R_besG] at h
    rw [(besCRF_fin ok hz hz' hx).2 (h.trans (le_abs_self _)), infF_odd,
      ite_eq_left ((infF_sign hx).1 h)]
  · rw [i1R_besG] at h
    rw [(besCRF_fin ok hz hz' hx).2 ((le_neg.1 h).trans (neg_le_abs _)), infF_odd,
      ite_eq_right ((infF_sign hx).2 h)]
  · rw [besCRF_ends ok.hT.2 (word_nan hx).le]; exact e3 x hx
  · rw [besCRF_ends ok.hT.2 (by decide)]; exact e1
  · rw [besCRF_ends ok.hT.2 (by decide)]; exact e2
  · have hw := F32.word_zero hx h0
    unfold besCRF
    rw [F32.ax_toNat, hw, ite_eq_left (by have := ok.hT.1; omega), ite_eq_left ⟨rfl, ax_eq.2 hw⟩]

/-! ## The interval versions -/

/-- Past the finite numbers. -/
theorem besInF_ends (m : Mode) (hT : T.toNat < 0x7f800000) :
    besInF m q fm odd T w ws S X inf32 = (inf32, inf32, ()) ∧
      besInF m q fm odd T w ws S X ninf32 =
        (if odd then ninf32 else inf32, if odd then ninf32 else inf32, ()) ∧
      ∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
        besInF m q fm odd T w ws S X x = (fw 0x7fc00000#32, fw 0x7fc00000#32, ()) := by
  have e0 : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · have h1 : wordOf inf32 = 0x7f800000#32 := by decide
    have h2 : 0x7f800000#32 &&& 0x7fffffff#32 = 0x7f800000#32 := by decide
    unfold besInF
    rw [h1, h2, ite_eq_right (by rw [e0]; omega), ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    cases odd <;> rfl
  · have h1 : wordOf ninf32 = 0xff800000#32 := by decide
    have h2 : 0xff800000#32 &&& 0x7fffffff#32 = 0x7f800000#32 := by decide
    unfold besInF
    rw [h1, h2, ite_eq_right (by rw [e0]; omega), ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    cases odd <;> rfl
  · have hw := word_nan hx
    unfold besInF
    rw [F32.ax_toNat, ite_eq_right (by omega), ite_eq_right (by rw [e0]; omega),
      ite_eq_right (by rw [ax_eq, e0]; omega)]

/-- `1 ≤ |F|` or `|x|/2 < |F|`: what the smallest inputs need. -/
theorem besG_ge {x : Binary32} (h0 : F32.val x ≠ 0) :
    1 ≤ besG 0 (F32.val x) ∧ |F32.val x| / 2 < |besG 1 (F32.val x)| := by
  have hc : ∀ ν, ν ≤ 1 → bC ν 0 = 1 := fun ν h => by
    interval_cases ν <;> (unfold bC bD; norm_num)
  have ht : 0 < (F32.val x / 2) ^ 2 := by positivity
  constructor
  · rw [besG, pow_zero, one_mul]
    exact (hc 0 (by norm_num)).ge.trans ((bC_le_serS 0 ht.le 0 0).trans (serS_le 0 ht.le 0 0))
  · have h := serS_le 1 ht.le 0 1
    rw [serS, serS, hc 1 le_rfl] at h
    have := mul_pos (bC_pos 1 (0 + 1)) ht
    rw [besG, pow_one, abs_mul, abs_div, abs_two, abs_of_pos (serF_pos 1 ht.le)]
    have h1 : 0 < |F32.val x| / 2 := by have := abs_pos.2 h0; positivity
    exact lt_mul_of_one_lt_right h1 (by linarith only [h, this])

/-- **The finite inputs of the interval programs**, `x ≠ 0`. -/
theorem besInF_fin {m : Mode} (ok : CellOK m q fm odd T w ws S X) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) :
    EnclX (besInF m q fm odd T w ws S X x).1 (besInF m q fm odd T w ws S X x).2.1
      (besG odd.toNat (F32.val x)) := by
  have hF := serF_pos odd.toNat (sq_nonneg (F32.val x / 2))
  have hpos : (odd = true ∧ ¬ (wordOf x).toNat < (0x80000000#32).toNat) ∧
      besG odd.toNat (F32.val x) < 0 ∨
      ¬ (odd = true ∧ ¬ (wordOf x).toNat < (0x80000000#32).toNat) ∧
        0 < besG odd.toNat (F32.val x) := by
    rw [F32.wordOf_toNat, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
    obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
    cases odd with
    | false => right; rw [besG, Bool.toNat_false, pow_zero, one_mul]; exact ⟨by simp, hF⟩
    | true =>
      rw [besG, Bool.toNat_true, pow_one]
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · right
        have := lt_of_le_of_ne (s1 hs) (Ne.symm h0)
        exact ⟨fun h => h.2 hs, mul_pos (by linarith only [this]) hF⟩
      · left
        have := lt_of_le_of_ne (s2 (not_lt.1 hs)) h0
        exact ⟨⟨rfl, hs⟩, mul_neg_of_neg_of_pos (by linarith only [this]) hF⟩
  have hge := besG_ge h0
  unfold besInF bySignF
  rw [F32.ax_toNat]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < T.toNat
  · rw [ite_eq_left h1, ite_eq_right fun h => F32.word_nonzero hx h0 (ax_eq.1 h)]
    by_cases h2 : odd = true ∧ wordOf x &&& 0x7fffffff#32 = 1#32
    · rw [ite_eq_left h2]
      have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 1 := ax_eq.1 h2.2
      have hv : |F32.val x| = 2 ^ (-149 : ℤ) := by
        have := F32.bits32_lt x
        rw [F32.val_of_word_sub x (by omega), abs_mul, abs_mul]
        have e : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
          split_ifs <;> simp
        rw [e, one_mul, Nat.abs_cast, abs_of_pos (zpow_pos (by norm_num) _),
          show ExecFloat.Binary.toNatBits x % 2 ^ 23 = 1 by omega, Nat.cast_one, one_mul]
      have hlt : |besG odd.toNat (F32.val x)| < 2 ^ (-149 : ℤ) := by
        rw [h2.1, Bool.toNat_true, besG, pow_one, abs_mul, abs_div, abs_two, hv,
          abs_of_pos (serF_pos 1 (sq_nonneg _))]
        have hs : (F32.val x / 2) ^ 2 < 1 / 2 ^ 26 := by
          rw [← sq_abs, abs_div, abs_two, hv]; norm_num
        have := (serF_tiny (ν := 1) (by positivity) hs (by unfold bC bD; norm_num)).2
        have hz : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
        have := mul_lt_mul_of_pos_left this hz
        generalize (2 : ℝ) ^ (-149 : ℤ) = z at *
        linarith only [this, hz]
      rcases hpos with ⟨hs, hn⟩ | ⟨hs, hp⟩
      · rw [ite_eq_left hs]
        rw [abs_of_neg hn] at hlt
        exact F32.enclX_min_neg hn (by linarith only [hlt])
      · rw [ite_eq_right hs]
        rw [abs_of_pos hp] at hlt
        exact F32.enclX_min_pos hp hlt
    · rw [ite_eq_right h2]
      refine (ok.cell x hx h0 h1).enclX2 m ?_
      cases odd with
      | false =>
        rw [Bool.toNat_false]
        exact le_trans (by norm_num) (hge.1.trans (le_abs_self _))
      | true =>
        refine le_trans ?_ hge.2.le
        have hne : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 1 := fun h => h2 ⟨rfl, ax_eq.2 h⟩
        have hn0 := F32.word_nonzero hx h0
        have hv2 : (2 : ℝ) * 2 ^ (-149 : ℤ) ≤ |F32.val x| := by
          have := F32.bits32_lt x
          by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23
          · rw [F32.val_of_word_sub x (by omega), abs_mul, abs_mul]
            have e : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
              split_ifs <;> simp
            rw [e, one_mul, Nat.abs_cast, abs_of_pos (zpow_pos (by norm_num) _)]
            refine mul_le_mul_of_nonneg_right ?_ (zpow_pos (by norm_num) _).le
            exact_mod_cast (by omega : 2 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 23)
          · rw [F32.abs_val_word hx (by omega)]
            refine le_trans ?_ (F32.wordAbs32_bounds _).1
            calc (2 : ℝ) * 2 ^ (-149 : ℤ) ≤ 2 ^ (-126 : ℤ) := by norm_num
              _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [le_div_iff₀ (by norm_num), mul_comm]; exact hv2
  · rw [ite_eq_right h1, ite_eq_left (by exact word_fin hx)]
    have hb := ok.big x hx (not_lt.1 h1)
    have h3 : (2 : ℝ) ^ 128 - 2 ^ 103 ≤ 2 ^ 128 := by norm_num
    rcases hpos with ⟨hs, hn⟩ | ⟨hs, hp⟩
    · rw [ite_eq_left hs]
      rw [abs_of_neg hn] at hb
      exact enclX_nmax (by linarith only [hb, h3])
    · rw [ite_eq_right hs]
      rw [abs_of_pos hp] at hb
      exact enclX_max (h3.trans hb)

theorem i0In_spec {m : Mode} (ok : CellOK m q fm false T w ws S X) :
    I0Spec32In (fun x => ((besInF m q fm false T w ws S X x).1, (besInF m q fm false T w ws S X x).2.1)) := by
  obtain ⟨e1, e2, e3⟩ := besInF_ends m (q := q) (fm := fm) (odd := false) (w := w) (ws := ws) (S := S) (X := X)
    ok.hT.2
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [i0R_besG]
    by_cases h0 : F32.val x = 0
    · have hw := F32.word_zero hx h0
      dsimp only
      unfold besInF
      rw [F32.ax_toNat, hw, ite_eq_left (by have := ok.hT.1; omega), ite_eq_left (ax_eq.2 hw),
        ite_eq_right (by decide), h0, besG_zero0]
      have := F32.enclX_self one_word.1
      rw [one_word.2] at this
      exact this
    · exact besInF_fin ok hx h0
  · dsimp only; rw [e1]
  · dsimp only; rw [e2]; rfl
  · dsimp only; rw [e3 x hx]; exact ⟨F32.nan32_isNaN, F32.nan32_isNaN⟩

theorem i1In_spec {m : Mode} (ok : CellOK m q fm true T w ws S X) :
    I1Spec32In (fun x => ((besInF m q fm true T w ws S X x).1, (besInF m q fm true T w ws S X x).2.1)) := by
  obtain ⟨e1, e2, e3⟩ := besInF_ends m (q := q) (fm := fm) (odd := true) (w := w) (ws := ws) (S := S) (X := X)
    ok.hT.2
  have hz : ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 →
      besInF m q fm true T w ws S X x = (x, x, ()) := fun x hx h0 => by
    have hw := F32.word_zero hx h0
    unfold besInF
    rw [F32.ax_toNat, hw, ite_eq_left (by have := ok.hT.1; omega), ite_eq_left (ax_eq.2 hw),
      ite_eq_left rfl]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [i1R_besG]
    by_cases h0 : F32.val x = 0
    · dsimp only
      rw [hz x hx h0]
      have := F32.enclX_self hx
      rw [h0] at this ⊢
      rw [show besG 1 0 = 0 by simp [besG]]
      exact this
    · exact besInF_fin ok hx h0
  · dsimp only; rw [e1]
  · dsimp only; rw [e2]; rfl
  · dsimp only; rw [e3 x hx]; exact ⟨F32.nan32_isNaN, F32.nan32_isNaN⟩
  · dsimp only; rw [hz x hx h0]

end

end Mathri.Special.BesselI
