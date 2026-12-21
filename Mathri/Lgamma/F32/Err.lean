/-
The accuracy of the binary32 `lgamma`'s binary64 (`Mathri.Lgamma.coreM`) on each path, as one
bound `Mathri.TMD.lgB x l` on `|coreM - l|`, `l = log |Γ(x)|` (docs/lgamma.md), the bound of the
axiom `Mathri.TMD.lgammaf_cell`:

    x ≥ 0x1.18522p5        16·2^-52·|l|                  Stirling's series (`stir_err`)
    x < -42.5              32·2^-52·|l|                  the reflection (`refl_err`)
    |x| < 2^-18            (9·|l| + 21)·2^-52            log of tgammaf's kernel (`lker_err`)
    -2.5 ≤ x < 6.5         (9·|l| + 33)·2^-52
    elsewhere              (9·|l| + 81)·2^-52

`core_err`: for every finite nonzero non-pole `x` below `x₀ = 0x1.895f1cp121`.
-/
module

public import Mathri.Lgamma.F32.Model
public import Mathri.Lgamma.F32.Ovf
public import Mathri.Lgamma.F32.CR.TMD
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
open Mathri.Tgamma (TgWords PolyOK TinyOK EndsOK kerB)
open Mathri.Real (TMod)
open Mathri.TMD (lgB)

private theorem lgB_ker {X : ℝ} (l : ℝ) (h1 : -85 / 2 ≤ X) (h2 : X < 574097 / 16384) :
    9 / 2 ^ 52 * |l| + (kerB X * (1 + 1 / 2 ^ 37) + 16 / 2 ^ 52) ≤ lgB X l := by
  unfold lgB kerB
  rw [ite_eq_right (not_le.2 h2), ite_eq_right (not_lt.2 h1)]
  have hl := abs_nonneg l
  split_ifs <;> linarith only [hl]

/-- `x₀`'s value. -/
private theorem vX0 : F32.wordAbs32 wX0 = (q0 : ℝ) := by
  unfold F32.wordAbs32 wX0 q0; norm_num

private theorem vX1 : F32.wordAbs32 (wX0 - 1) = (q1 : ℝ) := by
  unfold F32.wordAbs32 wX0 q1; norm_num

private theorem maxR_eq : F32.maxR = 2 ^ 128 - 2 ^ 104 := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

private theorem vXHI : F32.wordAbs32 Tgamma.wXHI = 574097 / 16384 := by
  unfold F32.wordAbs32 Tgamma.wXHI; norm_num

private theorem vNeg : F32.wordAbs32 Tgamma.wNeg = 85 / 2 := by
  unfold F32.wordAbs32 Tgamma.wNeg; norm_num

private theorem cmp_ge {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : F32.wordAbs32 c ≤ |F32.val x| := by
  rcases h.eq_or_lt with h' | h'
  · exact ((F32.word_cmp32 hx hc).2.1 h'.symm).ge
  · exact ((F32.word_cmp32 hx hc).2.2 h').le

private theorem cmp_le {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ c) : |F32.val x| ≤ F32.wordAbs32 c := by
  rcases h.eq_or_lt with h' | h'
  · exact ((F32.word_cmp32 hx hc).2.1 h').le
  · exact ((F32.word_cmp32 hx hc).1 h').le

/-- **The binary64 of every finite nonzero non-pole `x` below `x₀`**: finite, within `lgB`, at most
`maxR - 2^100`. -/
theorem core_err (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7)
    {TW : TgWords} {cs : List ℚ} {E : ℚ} {G : TMod} (hQ : PolyOK TW cs E) (hT : TinyOK G)
    (hE : EndsOK cs E) {x : Binary32} (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (hq : F32.val x < (q0 : ℝ)) :
    Fin64 (coreM m W TW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (coreM m W TW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - lgam (F32.val x)| ≤
        lgB (F32.val x) (lgam (F32.val x)) ∧
      |val (coreM m W TW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))| ≤ F32.maxR - 2 ^ 100 := by
  have hw := F32.bits32_lt x
  set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) with hux
  have hs : ux.toNat = ExecFloat.Binary.toNatBits x := F32.word32_toNat x
  have ha : (ux &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.word_abs_toNat _ hw
  have h0 : F32.val x ≠ 0 := fun h => hreg 0 (by rw [h]; simp)
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x hx
  have hz : Tgamma.ofW ux = x := by
    show (ExecFloat.Binary.ofNatBits ux.toNat : Binary32) = x
    rw [hs, ExecFloat.Binary.ofNatBits_toNatBits]
  have hax : (ux &&& 0x7fffffff#32) = axW x := rfl
  set a := ExecFloat.Binary.toNatBits x % 2 ^ 31 with had
  set X := F32.val x
  have hM : (2 : ℝ) ^ 60 ≤ F32.maxR - 2 ^ 100 := by rw [maxR_eq]; norm_num
  unfold coreM
  simp only []
  rw [hz, ha, hs, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
    show (BitVec.ofNat 32 Tgamma.wXHI).toNat = Tgamma.wXHI from rfl,
    show (BitVec.ofNat 32 wX0).toNat = wX0 from rfl,
    show (BitVec.ofNat 32 Tgamma.wNeg).toNat = Tgamma.wNeg from rfl, hax]
  by_cases hpos : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · rw [ite_eq_left hpos]
    have hX0 : 0 < X := lt_of_le_of_ne (hs1 hpos) (Ne.symm h0)
    by_cases hk : a < Tgamma.wXHI
    · rw [ite_eq_left hk]
      have hhi := (F32.word_cmp32 hx (c := Tgamma.wXHI) (by unfold Tgamma.wXHI; norm_num)).1 hk
      rw [vXHI, abs_of_pos hX0] at hhi
      obtain ⟨f, e, b⟩ := lker_err m hF hP hQ hT hE hx hreg (by linarith only [hX0]) hhi
      exact ⟨f, e.trans (lgB_ker _ (by linarith only [hX0]) hhi), b.trans (by linarith only [hM])⟩
    · rw [ite_eq_right hk]
      have hlo := cmp_ge hx (by unfold Tgamma.wXHI; norm_num) (not_lt.1 hk)
      rw [vXHI, abs_of_pos hX0] at hlo
      by_cases ho : a < wX0
      · rw [ite_eq_left ho]
        obtain ⟨fe, ve⟩ := extM_spec m hx
        have h35 : (35 : ℝ) ≤ X := by linarith only [hlo]
        have h123 : X ≤ 2 ^ 123 := by
          have : (q0 : ℝ) ≤ 2 ^ 123 := by norm_num [q0]
          linarith only [hq, this]
        obtain ⟨f, e⟩ := stir_err m hF hP fe (by rw [ve]; exact h35) (by rw [ve]; exact h123)
        rw [ve] at e
        have hl : lgam X = Real.log (Real.Gamma X) := by
          unfold lgam; rw [abs_of_pos (Real.Gamma_pos_of_pos hX0)]
        have hlp : 0 ≤ Real.log (Real.Gamma X) := by
          have := logGamma_ge h35; linarith only [this, h35]
        have hq1 : X ≤ (q1 : ℝ) := by
          have h' : a ≤ wX0 - 1 := by omega
          have := cmp_le hx (by unfold wX0; norm_num) h'
          rw [vX1, abs_of_pos hX0] at this; exact this
        have ht := lgam_le_top h35 hq1
        rw [hl] at ht
        refine ⟨f, ?_, ?_⟩
        · unfold lgB
          rw [ite_eq_left hlo, hl, abs_of_nonneg hlp]
          exact e
        · have hm : 16 / 2 ^ 52 * Real.log (Real.Gamma X) ≤ 2 ^ 101 := by
            have := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 16 / 2 ^ 52 by norm_num)
            have h2 : (16 : ℝ) / 2 ^ 52 * (F32.maxR - 2 ^ 102) ≤ 2 ^ 101 := by
              rw [maxR_eq]; norm_num
            linarith only [this, h2]
          obtain ⟨t1, t2⟩ := abs_le.1 e
          rw [abs_le]; constructor <;> linarith only [t1, t2, hm, ht, hlp, hM]
      · exfalso
        have := cmp_ge hx (by unfold wX0; norm_num) (not_lt.1 ho)
        rw [vX0, abs_of_pos hX0] at this
        linarith only [this, hq]
  · rw [ite_eq_right hpos]
    have hXn : X < 0 := lt_of_le_of_ne (hs2 (not_lt.1 hpos)) h0
    by_cases hk : Tgamma.wNeg < a
    · rw [ite_eq_left hk]
      have := (F32.word_cmp32 hx (c := Tgamma.wNeg) (by unfold Tgamma.wNeg; norm_num)).2.2 hk
      rw [vNeg, abs_of_neg hXn] at this
      have hX : X < -85 / 2 := by linarith only [this]
      obtain ⟨f, e, b⟩ := refl_err m hF hP hQ hx hX hreg
      refine ⟨f, ?_, ?_⟩
      · unfold lgB
        rw [ite_eq_right (by linarith only [hX]), ite_eq_left hX]
        exact e
      · have hm : 32 / 2 ^ 52 * |lgam X| ≤ 1 := by
          have := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 32 / 2 ^ 52 by norm_num)
          linarith only [this]
        have := abs_sub_abs_le_abs_sub (val (reflM m W TW (extM m x))) (lgam X)
        have h47 : (2 : ℝ) ^ 47 + 1 ≤ 2 ^ 60 := by norm_num
        linarith only [this, e, hm, b, hM, h47]
    · rw [ite_eq_right hk]
      have := cmp_le hx (by unfold Tgamma.wNeg; norm_num) (not_lt.1 hk)
      rw [vNeg, abs_of_neg hXn] at this
      have hlo : -85 / 2 ≤ X := by linarith only [this]
      have hhi : X < 574097 / 16384 := by linarith only [hXn]
      obtain ⟨f, e, b⟩ := lker_err m hF hP hQ hT hE hx hreg hlo hhi
      exact ⟨f, e.trans (lgB_ker _ hlo hhi), b.trans (by linarith only [hM])⟩

/-- **`|log |Γ(x)||` is no tiny** where the bound of `lgB` is relative (`x ≥ 0x1.18522p5`,
`x < -42.5`): at least `2^-149`, there. -/
theorem lgam_rel_ge {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7)
    {TW : TgWords} {cs : List ℚ} {E : ℚ} (hQ : PolyOK TW cs E) {x : Binary32}
    (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (hr : 574097 / 16384 ≤ F32.val x ∨ F32.val x < -85 / 2) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |lgam (F32.val x)| := by
  have h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 := by norm_num
  rcases hr with h | h
  · have h35 : (35 : ℝ) ≤ F32.val x := by linarith only [h]
    have hX0 : 0 < F32.val x := by linarith only [h35]
    have hl : lgam (F32.val x) = Real.log (Real.Gamma (F32.val x)) := by
      unfold lgam; rw [abs_of_pos (Real.Gamma_pos_of_pos hX0)]
    have := logGamma_ge h35
    rw [hl, abs_of_nonneg (by linarith only [this, h35])]
    linarith only [this, h35, h149]
  · obtain ⟨-, -, -, hl⟩ := refl_err' .nearest hF hP hQ hx h hreg
    rw [abs_of_neg (by linarith only [hl])]
    linarith only [hl, h149]

/-- `2^128 - 2^102` and `2^200` round to the same binary32 in every mode. -/
private theorem rnd_top (m : Mode) : rndM m (f64w wTop) = rndM m (f64w Tgamma.wHuge) := by
  cases m <;> float_decide [rndM, f64w, wTop, Tgamma.wHuge]

/-- The overflow's constant for the words from `x₀` on. -/
theorem core_ovf' (m : Mode) (W : CPWords) (TW : TgWords) {x : Binary32} (hx : F32.Fin32 x)
    (hq : (q0 : ℝ) ≤ F32.val x) :
    coreM m W TW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) = BitVec.ofNat 32 wX0
      then f64w wTop else f64w Tgamma.wHuge := by
  have hw := F32.bits32_lt x
  have hs : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    F32.word32_toNat x
  have ha : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.word_abs_toNat _ hw
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x hx
  have hq0 : (0 : ℝ) < q0 := by norm_num [q0]
  have hX0 : 0 < F32.val x := hq0.trans_le hq
  have hpos : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; push Not at h; have := hs2 h; linarith only [this, hX0]
  have hge : wX0 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_contra h; push Not at h
    have := (F32.word_cmp32 hx (c := wX0) (by unfold wX0; norm_num)).1 h
    rw [vX0, abs_of_pos hX0] at this; linarith only [this, hq]
  have hge' : Tgamma.wXHI ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    unfold wX0 at hge; unfold Tgamma.wXHI; omega
  unfold coreM
  simp only []
  rw [ha, hs, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
    show (BitVec.ofNat 32 Tgamma.wXHI).toNat = Tgamma.wXHI from rfl,
    show (BitVec.ofNat 32 wX0).toNat = wX0 from rfl, ite_eq_left hpos, ite_eq_right (not_lt.2 hge'),
    ite_eq_right (not_lt.2 hge)]

/-- **From `x₀` on**: the overflow's constant, `2^128 - 2^102` at `x₀` and `2^200` above it, which
round alike. -/
theorem core_ovf (m : Mode) (W : CPWords) (TW : TgWords) {x : Binary32} (hx : F32.Fin32 x)
    (hq : (q0 : ℝ) ≤ F32.val x) :
    rndM m (coreM m W TW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) =
      rndM m (f64w Tgamma.wHuge) := by
  rw [core_ovf' m W TW hx hq]
  split_ifs
  · exact rnd_top m
  · rfl

end Mathri.Lgamma
