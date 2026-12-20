/-
The products of the fast path of the binary64 `erfc_cr`, in every rounding mode, without FMA:

    Ph' = Ph + Pl,  Pl' = (Ph - Ph') + Pl                         (`cfNorm`, the cell's pair renormalized)
    (S, L) = (th + tl)·(Ph' + Pl')                                (`Mathri.Erfc.c64Comb`, `u = tl`)
    S1 = hi(S), t1h = hi(t1), p = S1·t1h (exact), H = S + p, e = (S - H) + p
    c = S1·(t1 - t1h) + (S - S1)·t1,  d = S·wl,  f = L·(t1 + wl)
    Lo = d + ((e + L) + (c + f))                                  (`cfMul`)

`H + Lo` is within `2^-65·S` of `(S + L)·(1 + t1 + wl)` (`cfMul_spec`): `S·t1 = p + c` is split so
that no product of the size of `S·t1` rounds, and every rounding of `Lo` acts on at most `2^-14·S`.
-/
module

public import Mathri.Erfc.F64.Fn
import Mathri.F64.Err
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- The cell's pair renormalized: `(Ph + Pl, (Ph - (Ph + Pl)) + Pl)`. -/
noncomputable def cfNorm (m : Mode) (Ph Pl : Binary64) : Binary64 × Binary64 :=
  (add64M m Ph Pl, add64M m (sub64M m Ph (add64M m Ph Pl)) Pl)

/-- `(S + L)·(1 + t1 + wl)` as `H + Lo`. -/
noncomputable def cfMul (m : Mode) (S L t1 wl : Binary64) : Binary64 × Binary64 :=
  let S1 := NoFma.hi S 26
  let t1h := NoFma.hi t1 27
  let p := mul64M m S1 t1h
  let H := add64M m S p
  let e := add64M m (sub64M m S H) p
  let c := add64M m (mul64M m S1 (sub64M m t1 t1h)) (mul64M m (sub64M m S S1) t1)
  let d := mul64M m S wl
  let f := mul64M m L (add64M m t1 wl)
  (H, add64M m d (add64M m (add64M m e L) (add64M m c f)))

/-! ## Roundings -/

/-- One rounding, with `2u = 2^-52` and `2η ≤ 2^-199`. -/
private abbrev Rd (a b : ℝ) : Prop := |a - b| ≤ 1 / 2 ^ 52 * |b| + 1 / 2 ^ 199

private theorem rd_of {a b : ℝ} (h : |a - b| ≤ 2 * u * |b| + 2 * η) : Rd a b := by
  have := η_le; rw [u_eq] at h; unfold Rd; linarith only [h, this]

private theorem rd_le {a b B : ℝ} (h : Rd a b) (hB : |b| ≤ B) : |a - b| ≤ 1 / 2 ^ 52 * B + 1 / 2 ^ 199 := by
  unfold Rd at h
  have := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  linarith only [h, this]


/-! ## The renormalization -/

/-- **The renormalization**: `Ph' + Pl'` within `2^-100` of `Ph + Pl`, `|Pl'| ≤ Ph'/2^51`. -/
theorem cfNorm_spec (m : Mode) {Ph Pl : Binary64} (fPh : Fin64 Ph) (fPl : Fin64 Pl)
    (hP1 : 1 / 512 ≤ val Ph + val Pl) (hP2 : val Ph + val Pl ≤ 1) (hPl : |val Pl| ≤ val Ph / 512)
    (hPh : val Ph ≤ 1) :
    Fin64 (cfNorm m Ph Pl).1 ∧ Fin64 (cfNorm m Ph Pl).2 ∧
      1 / 512 ≤ val (cfNorm m Ph Pl).1 ∧ val (cfNorm m Ph Pl).1 ≤ 1 ∧
      |val (cfNorm m Ph Pl).2| ≤ val (cfNorm m Ph Pl).1 / 2 ^ 49 ∧
      |val (cfNorm m Ph Pl).1 + val (cfNorm m Ph Pl).2 - (val Ph + val Pl)| ≤
        (val Ph + val Pl) / 2 ^ 100 := by
  have hη := η_le
  have P0 : 0 ≤ val Ph := by
    have := neg_abs_le (val Pl); have := abs_nonneg (val Pl); linarith only [this, hPl, hP1,
      neg_abs_le (val Pl)]
  have hPhb : |val Ph| ≤ 1 := by rw [abs_of_nonneg P0]; exact hPh
  have hPlb : |val Pl| ≤ 1 := by linarith only [hPl, hPh]
  have b1023 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨fS, vS⟩ := addM_spec m fPh fPl (by
    have := abs_add_le (val Ph) (val Pl); linarith only [this, hPhb, hPlb, b1023])
  set S := ExecFloat.Binary.add Ph Pl m
  -- `S` between `1/512` and `1`, grid points
  have g512 : OnGrid ((1 : ℝ) / 512) := by
    have h := onGrid_of_int 1 (-9) (by norm_num) (by norm_num); convert h using 1; norm_num
  have g1 : OnGrid (1 : ℝ) := by
    have h := onGrid_of_int 1 0 (by norm_num) (by norm_num); convert h using 1; norm_num
  have hS1 : 1 / 512 ≤ val S := by
    rw [vS]; calc (1 : ℝ) / 512 = Model.roundAt fmt (1 / 512) m := (roundAtM_of_onGrid m g512).symm
      _ ≤ _ := Model.roundAt_mono fmt hP1 m
  have hS2 : val S ≤ 1 := by
    rw [vS]; calc _ ≤ Model.roundAt fmt 1 m := Model.roundAt_mono fmt hP2 m
      _ = 1 := roundAtM_of_onGrid m g1
  have eS := roundAtM_err m (val Ph + val Pl)
  rw [← vS, u_eq] at eS
  have hPP : |val Ph + val Pl| ≤ 1 := by
    rw [abs_of_pos (by linarith only [hP1])]; exact hP2
  -- `D = Ph - S`, exactly (Fast2Sum)
  have hD : OnGrid (val Ph - val S) := by
    rw [vS]
    refine f2s_first_onGrid m (onGrid_val fPh) (onGrid_val fPl) ?_ ?_
    · rw [abs_of_nonneg P0]; linarith only [hPl, P0]
    · rw [abs_of_nonneg P0]
      have : val Ph ≥ 1 / 1024 := by
        have := (abs_le.1 hPl).2; linarith only [this, hP1]
      exact le_trans (by norm_num) this
  obtain ⟨fD, vD⟩ := subM_exact (m := m) fPh fS (by
    have := abs_sub (val Ph) (val S); rw [abs_of_nonneg (show 0 ≤ val S by linarith only [hS1])] at this
    linarith only [this, hPhb, hS2, b1023]) hD
  set D := ExecFloat.Binary.sub Ph S m
  have hDb : |val D| ≤ 2 := by
    rw [vD]; have := abs_sub (val Ph) (val S); rw [abs_of_nonneg (show 0 ≤ val S by linarith only [hS1])] at this
    linarith only [this, hPhb, hS2]
  obtain ⟨fL, eL, -⟩ := rm_add (m := m) fD fPl hDb hPlb (by norm_num)
  rw [u_eq, vD] at eL
  have hPP0 : |val Ph + val Pl| = val Ph + val Pl := abs_of_pos (by linarith only [hP1])
  rw [hPP0] at eS
  have hDP : |val Ph - val S + val Pl| ≤ 1 / 2 ^ 52 * (val Ph + val Pl) + 2 * η := by
    have : val Ph - val S + val Pl = -(val S - (val Ph + val Pl)) := by ring
    rw [this, abs_neg]
    have e2 : 2 * (1 / 9007199254740992 : ℝ) = 1 / 2 ^ 52 := by norm_num
    rw [e2] at eS; exact eS
  have hLe : |val (ExecFloat.Binary.add D Pl m) - (val Ph - val S + val Pl)| ≤
      (val Ph + val Pl) / 2 ^ 102 := by
    have h1 : |val Ph - val S + val Pl| ≤ (val Ph + val Pl) / 2 ^ 51 := by
      linarith only [hDP, hP1, hη]
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2 * (1 / 9007199254740992))
    linarith only [eL, this, hη, hP1]
  have hPS : val Ph + val Pl ≤ 2 * val S := by
    have := (abs_le.1 eS).1; linarith only [this, hη, hP2, hS1]
  have hcn : cfNorm m Ph Pl = (S, ExecFloat.Binary.add D Pl m) := rfl
  rw [hcn]
  refine ⟨fS, fL, hS1, hS2, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.add D Pl m)) (val Ph - val S + val Pl)
    linarith only [this, hLe, hDP, hS1, hη, hPS]
  · have k : val S + val (ExecFloat.Binary.add D Pl m) - (val Ph + val Pl) =
        val (ExecFloat.Binary.add D Pl m) - (val Ph - val S + val Pl) := by ring
    rw [k]; linarith only [hLe, hP1]

/-! ## `(th + tl)·(Ph + Pl)` -/

/-- The combination on reals, with `Pl` and `u` small. -/
private theorem comb_real2 {th Ph Pl u P1 B S E2 F1 G F2 F L : ℝ}
    (ht1 : 1 / 2 ≤ th) (ht2 : th ≤ 1) (hP1 : 1 / 512 ≤ Ph) (hPl : |Pl| ≤ Ph / 2 ^ 49)
    (hu : |u| ≤ 1 / 2 ^ 26) (hD : |Ph - P1| ≤ Ph / 2 ^ 26) (hP1p : 0 ≤ P1) (hP1le : P1 ≤ Ph)
    (hB : Rd B (th * (Ph - P1))) (hS : Rd S (th * P1 + B))
    (hE2 : Rd E2 (th * P1 - S + B)) (hF1 : Rd F1 (th * Pl)) (hG : Rd G (Ph + Pl))
    (hF2 : Rd F2 (u * G)) (hF : Rd F (F1 + F2)) (hL : Rd L (E2 + F)) :
    |S + L - (th * Ph + th * Pl + u * (Ph + Pl))| ≤ Ph / 2 ^ 75 ∧ |L| ≤ Ph / 2 ^ 25 ∧
      Ph / 3 ≤ S ∧ S ≤ 2 * Ph := by
  have t0 : 0 ≤ th := by linarith only [ht1]
  have P0 : 0 ≤ Ph := by linarith only [hP1]
  have tiny : (1 : ℝ) / 2 ^ 199 ≤ Ph / 2 ^ 180 := by linarith only [hP1]
  have b0 : |th * (Ph - P1)| ≤ Ph / 2 ^ 26 := by
    rw [abs_mul, abs_of_nonneg t0]
    have := mul_le_mul ht2 hD (abs_nonneg _) zero_le_one; linarith only [this]
  have eB := rd_le hB b0
  have bB : |B| ≤ Ph / 2 ^ 25 := by
    have := abs_sub_abs_le_abs_sub B (th * (Ph - P1))
    have h2 : 1 / 2 ^ 52 * (Ph / 2 ^ 26) ≤ Ph / 2 ^ 27 := by linarith only [P0]
    linarith only [this, eB, b0, tiny, h2]
  have hA : th * P1 = th * Ph - th * (Ph - P1) := by ring
  have aA : th * P1 ≤ Ph := by
    have := mul_le_mul ht2 hP1le hP1p zero_le_one
    linarith only [this]
  have aA0 : 0 ≤ th * P1 := mul_nonneg t0 hP1p
  have aAB : |th * P1 + B| ≤ 2 * Ph := by
    rw [abs_le]; constructor <;> linarith only [aA, aA0, (abs_le.1 bB).1, (abs_le.1 bB).2, P0]
  have eS := rd_le hS aAB
  have e2b : |th * P1 - S + B| ≤ Ph / 2 ^ 50 := by
    have : th * P1 - S + B = -(S - (th * P1 + B)) := by ring
    rw [this, abs_neg]; linarith only [eS, tiny]
  have eE2 := rd_le hE2 e2b
  have f1b : |th * Pl| ≤ Ph / 2 ^ 49 := by
    rw [abs_mul, abs_of_nonneg t0]
    have := mul_le_mul ht2 hPl (abs_nonneg _) zero_le_one; linarith only [this]
  have eF1 := rd_le hF1 f1b
  have gb : |Ph + Pl| ≤ (1 + 1 / 2 ^ 40) * Ph := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hPl).1, (abs_le.1 hPl).2, P0]
  have eG := rd_le hG gb
  have gG : |G| ≤ (1 + 1 / 2 ^ 39) * Ph := by
    have := abs_sub_abs_le_abs_sub G (Ph + Pl); linarith only [this, eG, gb, tiny, P0]
  have ugb : |u * G| ≤ 1 / 2 ^ 26 * ((1 + 1 / 2 ^ 39) * Ph) := by
    rw [abs_mul]; exact mul_le_mul hu gG (abs_nonneg _) (by norm_num)
  have eF2 := rd_le hF2 ugb
  have fb : |F1 + F2| ≤ Ph * (1 / 2 ^ 26 + 1 / 2 ^ 48) := by
    have a1 := abs_add_le F1 F2
    have a2 := abs_sub_abs_le_abs_sub F1 (th * Pl)
    have a3 := abs_sub_abs_le_abs_sub F2 (u * G)
    linarith only [a1, a2, a3, eF1, eF2, f1b, ugb, tiny, P0]
  have eF := rd_le hF fb
  have lb : |E2 + F| ≤ Ph * (1 / 2 ^ 26 + 1 / 2 ^ 47) := by
    have a1 := abs_add_le E2 F
    have a2 := abs_sub_abs_le_abs_sub E2 (th * P1 - S + B)
    have a3 := abs_sub_abs_le_abs_sub F (F1 + F2)
    linarith only [a1, a2, a3, eE2, eF, e2b, fb, tiny, P0]
  have eL := rd_le hL lb
  have k : S + L - (th * Ph + th * Pl + u * (Ph + Pl)) =
      (L - (E2 + F)) + (E2 - (th * P1 - S + B)) + (F - (F1 + F2)) + (F1 - th * Pl) +
        (F2 - u * G) + u * (G - (Ph + Pl)) + (B - th * (Ph - P1)) := by ring
  have uG : |u * (G - (Ph + Pl))| ≤ 1 / 2 ^ 26 * (1 / 2 ^ 52 * ((1 + 1 / 2 ^ 40) * Ph) + 1 / 2 ^ 199) := by
    rw [abs_mul]; exact mul_le_mul hu eG (abs_nonneg _) (by norm_num)
  have hsum : |S + L - (th * Ph + th * Pl + u * (Ph + Pl))| ≤ Ph / 2 ^ 75 := by
    rw [k]
    have a1 := abs_add_le ((L - (E2 + F)) + (E2 - (th * P1 - S + B)) + (F - (F1 + F2)) +
      (F1 - th * Pl) + (F2 - u * G) + u * (G - (Ph + Pl))) (B - th * (Ph - P1))
    have a2 := abs_add_le ((L - (E2 + F)) + (E2 - (th * P1 - S + B)) + (F - (F1 + F2)) +
      (F1 - th * Pl) + (F2 - u * G)) (u * (G - (Ph + Pl)))
    have a3 := abs_add_le ((L - (E2 + F)) + (E2 - (th * P1 - S + B)) + (F - (F1 + F2)) +
      (F1 - th * Pl)) (F2 - u * G)
    have a4 := abs_add_le ((L - (E2 + F)) + (E2 - (th * P1 - S + B)) + (F - (F1 + F2))) (F1 - th * Pl)
    have a5 := abs_add_le ((L - (E2 + F)) + (E2 - (th * P1 - S + B))) (F - (F1 + F2))
    have a6 := abs_add_le (L - (E2 + F)) (E2 - (th * P1 - S + B))
    linarith only [a1, a2, a3, a4, a5, a6, eL, eE2, eF, eF1, eF2, uG, eB, tiny, P0]
  refine ⟨hsum, ?_, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub L (E2 + F); linarith only [this, eL, lb, tiny, P0]
  · have hs' := (abs_le.1 eS).1
    have hA' : th * P1 ≥ th * Ph - Ph / 2 ^ 26 := by
      have := (abs_le.1 b0).2; linarith only [this, hA]
    have hth : th * Ph ≥ Ph / 2 := by nlinarith only [ht1, P0]
    linarith only [hs', hA', hth, (abs_le.1 bB).1, tiny, P0]
  · have hs' := (abs_le.1 eS).2
    linarith only [hs', aA, (abs_le.1 bB).2, tiny, P0]

/-- **The combination**, for a renormalized pair and `|tl| ≤ 2^-26`. -/
theorem c64Comb_spec2 (m : Mode) {th u Ph Pl : Binary64} (fth : Fin64 th) (fu : Fin64 u)
    (fPh : Fin64 Ph) (fPl : Fin64 Pl) (hth27 : NoFma.hi th 27 = th) (ht1 : 1 / 2 ≤ val th)
    (ht2 : val th ≤ 1) (hP1 : 1 / 512 ≤ val Ph) (hP2 : val Ph ≤ 1) (hPl : |val Pl| ≤ val Ph / 2 ^ 49)
    (hu : |val u| ≤ 1 / 2 ^ 26) :
    Fin64 (c64Comb m th u Ph Pl).1 ∧ Fin64 (c64Comb m th u Ph Pl).2 ∧
      |val (c64Comb m th u Ph Pl).1 + val (c64Comb m th u Ph Pl).2 -
        (val th * val Ph + val th * val Pl + val u * (val Ph + val Pl))| ≤ val Ph / 2 ^ 75 ∧
      |val (c64Comb m th u Ph Pl).2| ≤ val Ph / 2 ^ 25 ∧ val Ph / 3 ≤ val (c64Comb m th u Ph Pl).1 ∧
      val (c64Comb m th u Ph Pl).1 ≤ 2 * val Ph := by
  have P0 : 0 ≤ val Ph := by linarith only [hP1]
  have b1023 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨f1, ⟨M1, e1, hM1e, hM1, -⟩, hg1, hd1, hle1⟩ := NoFma.hi_spec fPh
    (Or.inr (le_trans (by norm_num : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 512)
      (by rw [abs_of_nonneg P0]; exact hP1))) 26 ⟨le_rfl, by norm_num⟩
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num, abs_of_nonneg P0] at hd1
  replace hd1 : |val Ph - val (NoFma.hi Ph 26)| ≤ val Ph / 2 ^ 26 := by linarith only [hd1]
  rw [abs_of_nonneg P0] at hle1
  obtain ⟨-, ⟨M2, e2, hM2e, hM2, -⟩, -, -, -⟩ := NoFma.hi_spec fth
    (Or.inr (le_trans (by norm_num : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2)
      (by rw [abs_of_nonneg (by linarith only [ht1])]; exact ht1)))
    27 ⟨by norm_num, by norm_num⟩
  rw [hth27] at hM2e
  unfold c64Comb
  dsimp only [add64M, sub64M, mul64M]
  generalize hP1d : NoFma.hi Ph 26 = P1 at *
  have hP1v : val Ph / 2 ≤ val P1 := by
    have := (abs_le.1 hd1).2; linarith only [this, hP1]
  have hP1p : 0 ≤ val P1 := by linarith only [hP1v, P0]
  have hP1le : val P1 ≤ val Ph := (le_abs_self _).trans hle1
  obtain ⟨fA, vA⟩ := mulM_exact (m := m) fth f1 (by
      rw [abs_mul, abs_of_nonneg (by linarith only [ht1]), abs_of_nonneg hP1p]
      have := mul_le_mul ht2 hP1le hP1p zero_le_one; linarith only [this, hP2, b1023])
    (by
      rw [mul_comm]
      refine NoFma.onGrid_mul_split hM1e hM2e (by simpa using hM1) (by simpa using hM2) ?_ ?_
      · rw [abs_of_nonneg hP1p]
        exact le_trans (by norm_num : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 1024) (by linarith only [hP1v, hP1])
      · rw [abs_of_nonneg (by linarith only [ht1])]
        exact le_trans (by norm_num : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 2) ht1)
  generalize hAd : ExecFloat.Binary.mul th P1 m = A at *
  obtain ⟨fD, vD⟩ := subM_exact (m := m) fPh f1 (by linarith only [hd1, hP2, b1023]) hg1
  generalize hDd : ExecFloat.Binary.sub Ph P1 m = D at *
  have hthb : |val th| ≤ 1 := by rw [abs_of_nonneg (by linarith only [ht1])]; exact ht2
  have hDb : |val D| ≤ 1 := by rw [vD]; linarith only [hd1, hP2]
  obtain ⟨fB, eB, -⟩ := rm_mul (m := m) fth fD hthb hDb (by norm_num)
  generalize hBd : ExecFloat.Binary.mul th D m = B at *
  have hAb : |val A| ≤ 1 := by
    rw [vA, abs_mul, abs_of_nonneg (by linarith only [ht1]), abs_of_nonneg hP1p]
    have := mul_le_mul ht2 hP1le hP1p zero_le_one; linarith only [this, hP2]
  have hBb : |val B| ≤ 1 := by
    have hab := abs_sub_abs_le_abs_sub (val B) (val th * val D)
    have e : |val th * val D| ≤ 1 / 2 ^ 26 := by
      rw [abs_mul, vD]
      have := mul_le_mul hthb hd1 (abs_nonneg _) zero_le_one; linarith only [this, hP2]
    have hη := η_le; rw [u_eq] at eB; linarith only [hab, e, eB, hη]
  obtain ⟨fS, eS, -⟩ := rm_add (m := m) fA fB hAb hBb (by norm_num)
  have hBA : |val B| ≤ |val A| := by
    have hab := abs_sub_abs_le_abs_sub (val B) (val th * val D)
    have e : |val th * val D| ≤ val Ph / 2 ^ 26 := by
      rw [abs_mul, vD]
      have := mul_le_mul hthb hd1 (abs_nonneg _) zero_le_one; linarith only [this]
    have hA' : val Ph / 4 ≤ |val A| := by
      rw [vA, abs_mul, abs_of_nonneg (by linarith only [ht1]), abs_of_nonneg hP1p]
      nlinarith only [ht1, hP1v, P0]
    have hη := η_le; rw [u_eq] at eB; linarith only [hab, e, hA', eB, hη, hP1]
  have gAS : OnGrid (val A - val (ExecFloat.Binary.add A B m)) := by
    obtain ⟨-, vS⟩ := addM_spec m fA fB (by
      have := abs_add_le (val A) (val B); linarith only [this, hAb, hBb, b1023])
    rw [vS]
    refine f2s_first_onGrid m (onGrid_val fA) (onGrid_val fB) hBA ?_
    rw [vA, abs_mul, abs_of_nonneg (by linarith only [ht1]), abs_of_nonneg hP1p]
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2048 := by norm_num
    have hp : (1 / 2 : ℝ) * (1 / 1024) ≤ val th * val P1 :=
      mul_le_mul ht1 (by linarith only [hP1v, hP1]) (by norm_num) (by linarith only [ht1])
    exact this.trans (le_trans (by norm_num) hp)
  generalize hSd : ExecFloat.Binary.add A B m = S at *
  have hSb : |val S| ≤ 3 := by
    have h1 := abs_sub_abs_le_abs_sub (val S) (val A + val B)
    have h2 := abs_add_le (val A) (val B)
    have hη := η_le; rw [u_eq] at eS; linarith only [h1, h2, hη, eS, hAb, hBb]
  obtain ⟨fE1, vE1⟩ := subM_exact (m := m) fA fS (by
    have := abs_sub (val A) (val S); linarith only [this, hAb, hSb, b1023]) gAS
  generalize hE1d : ExecFloat.Binary.sub A S m = E1 at *
  have hE1b : |val E1| ≤ 4 := by rw [vE1]; have := abs_sub (val A) (val S); linarith only [this, hAb, hSb]
  obtain ⟨fE2, eE2, -⟩ := rm_add (m := m) fE1 fB hE1b hBb (by norm_num)
  generalize hE2d : ExecFloat.Binary.add E1 B m = E2 at *
  have hPlb : |val Pl| ≤ 1 := by linarith only [hPl, hP2]
  obtain ⟨fF1, eF1, bF1⟩ := rm_mul (m := m) fth fPl hthb hPlb (by norm_num)
  generalize hF1d : ExecFloat.Binary.mul th Pl m = F1 at *
  have hPhb : |val Ph| ≤ 1 := by rw [abs_of_nonneg P0]; exact hP2
  obtain ⟨fG, eG, bG⟩ := rm_add (m := m) fPh fPl hPhb hPlb (by norm_num)
  generalize hGd : ExecFloat.Binary.add Ph Pl m = G at *
  have hub : |val u| ≤ 1 := hu.trans (by norm_num)
  obtain ⟨fF2, eF2, bF2⟩ := rm_mul (m := m) fu fG hub bG (by norm_num)
  generalize hF2d : ExecFloat.Binary.mul u G m = F2 at *
  obtain ⟨fF, eF, bF⟩ := rm_add (m := m) fF1 fF2 bF1 bF2 (by norm_num)
  generalize hFd : ExecFloat.Binary.add F1 F2 m = F at *
  have hE2b : |val E2| ≤ 2 * (4 + 1) + 1 := by
    obtain ⟨-, -, b⟩ := rm_add (m := m) fE1 fB hE1b hBb (by norm_num); rw [hE2d] at b; exact b
  obtain ⟨fL, eL, -⟩ := rm_add (m := m) fE2 fF hE2b bF (by norm_num)
  generalize hLd : ExecFloat.Binary.add E2 F m = L at *
  rw [vA, vE1] at *
  rw [vD] at eB
  obtain ⟨r1, r2, r3, r4⟩ := comb_real2 ht1 ht2 hP1 hPl hu hd1 hP1p hP1le
    (rd_of eB) (rd_of eS) (rd_of eE2) (rd_of eF1) (rd_of eG) (rd_of eF2) (rd_of eF) (rd_of eL)
  exact ⟨fS, fL, r1, r2, r3, r4⟩

/-! ## `(S + L)·(1 + t1 + wl)` -/

/-- The product on reals. -/
private theorem mul_real {S L t1 wl S1 t1h H e cA cB c d tw f g h k Lo : ℝ}
    (hS0 : 1 / 2 ^ 11 ≤ S) (hL : |L| ≤ S / 2 ^ 22) (ht1 : |t1| ≤ 272 / 100000)
    (hwl : |wl| ≤ 50 / 2 ^ 20) (hS1 : |S - S1| ≤ S / 2 ^ 26) (hS1b : |S1| ≤ S)
    (ht1l : |t1 - t1h| ≤ |t1| / 2 ^ 25)
    (hH : Rd H (S + S1 * t1h)) (he : Rd e (S - H + S1 * t1h))
    (hcA : Rd cA (S1 * (t1 - t1h))) (hcB : Rd cB ((S - S1) * t1)) (hc : Rd c (cA + cB))
    (hd : Rd d (S * wl)) (htw : Rd tw (t1 + wl)) (hf : Rd f (L * tw)) (hg : Rd g (e + L))
    (hh : Rd h (c + f)) (hk : Rd k (g + h)) (hLo : Rd Lo (d + k)) :
    |H + Lo - (S + L) * (1 + t1 + wl)| ≤ S / 2 ^ 65 ∧ |Lo| ≤ S / 2 ^ 14 ∧
      S * (1 - 3 / 1000) ≤ H ∧ H ≤ S * (1 + 3 / 1000) := by
  have S0 : 0 ≤ S := by linarith only [hS0]
  have tiny : (1 : ℝ) / 2 ^ 199 ≤ S / 2 ^ 180 := by linarith only [hS0]
  have t0 := abs_nonneg t1
  -- `P = S1·t1h`
  have ht1h : |t1h| ≤ 2721 / 1000000 := by
    have := abs_sub_abs_le_abs_sub t1h t1; rw [abs_sub_comm] at this
    linarith only [this, ht1l, ht1, t0]
  have hP : |S1 * t1h| ≤ S * (2721 / 1000000) := by
    rw [abs_mul]; exact mul_le_mul hS1b ht1h (abs_nonneg _) S0
  have hSP : |S + S1 * t1h| ≤ S * (1 + 2721 / 1000000) := by
    have := abs_add_le S (S1 * t1h); rw [abs_of_nonneg S0] at this; linarith only [this, hP]
  have eH := rd_le hH hSP
  have hSHP : |S - H + S1 * t1h| ≤ S / 2 ^ 51 := by
    have : S - H + S1 * t1h = -(H - (S + S1 * t1h)) := by ring
    rw [this, abs_neg]; linarith only [eH, tiny, S0]
  have ee := rd_le he hSHP
  have be : |e| ≤ S / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub e (S - H + S1 * t1h); linarith only [this, ee, hSHP, tiny, S0]
  -- `c`
  have hcA0 : |S1 * (t1 - t1h)| ≤ S / 2 ^ 33 := by
    rw [abs_mul]
    have h1 : |t1 - t1h| ≤ 1 / 2 ^ 33 := by linarith only [ht1l, ht1]
    have := mul_le_mul hS1b h1 (abs_nonneg _) S0; linarith only [this]
  have hcB0 : |(S - S1) * t1| ≤ S / 2 ^ 34 := by
    rw [abs_mul]
    have := mul_le_mul hS1 ht1 t0 (by positivity); linarith only [this, S0]
  have ecA := rd_le hcA hcA0
  have ecB := rd_le hcB hcB0
  have bcA : |cA| ≤ S / 2 ^ 32 := by
    have := abs_sub_abs_le_abs_sub cA (S1 * (t1 - t1h)); linarith only [this, ecA, hcA0, tiny, S0]
  have bcB : |cB| ≤ S / 2 ^ 33 := by
    have := abs_sub_abs_le_abs_sub cB ((S - S1) * t1); linarith only [this, ecB, hcB0, tiny, S0]
  have hcAB : |cA + cB| ≤ S / 2 ^ 31 := by
    have := abs_add_le cA cB; linarith only [this, bcA, bcB, S0]
  have ec := rd_le hc hcAB
  have bc : |c| ≤ S / 2 ^ 30 := by
    have := abs_sub_abs_le_abs_sub c (cA + cB); linarith only [this, ec, hcAB, tiny, S0]
  -- `d`
  have hSw : |S * wl| ≤ S * (50 / 2 ^ 20) := by
    rw [abs_mul, abs_of_nonneg S0]; exact mul_le_mul_of_nonneg_left hwl S0
  have ed := rd_le hd hSw
  have bd : |d| ≤ S * (50 / 2 ^ 20) + S / 2 ^ 65 := by
    have := abs_sub_abs_le_abs_sub d (S * wl); linarith only [this, ed, hSw, tiny, S0]
  -- `f`
  have htw0 : |t1 + wl| ≤ 28 / 10000 := by
    have := abs_add_le t1 wl; linarith only [this, ht1, hwl]
  have etw := rd_le htw htw0
  have btw : |tw| ≤ 29 / 10000 := by
    have := abs_sub_abs_le_abs_sub tw (t1 + wl); linarith only [this, etw, htw0]
  have hLt : |L * tw| ≤ S / 2 ^ 30 := by
    rw [abs_mul]
    have := mul_le_mul hL btw (abs_nonneg _) (by positivity); linarith only [this, S0]
  have ef := rd_le hf hLt
  have bf : |f| ≤ S / 2 ^ 29 := by
    have := abs_sub_abs_le_abs_sub f (L * tw); linarith only [this, ef, hLt, tiny, S0]
  -- `g`, `h`, `k`
  have heL : |e + L| ≤ S / 2 ^ 21 := by
    have := abs_add_le e L; linarith only [this, be, hL, S0]
  have eg := rd_le hg heL
  have bg : |g| ≤ S / 2 ^ 20 := by
    have := abs_sub_abs_le_abs_sub g (e + L); linarith only [this, eg, heL, tiny, S0]
  have hcf : |c + f| ≤ S / 2 ^ 28 := by
    have := abs_add_le c f; linarith only [this, bc, bf, S0]
  have eh := rd_le hh hcf
  have bh : |h| ≤ S / 2 ^ 27 := by
    have := abs_sub_abs_le_abs_sub h (c + f); linarith only [this, eh, hcf, tiny, S0]
  have hgh : |g + h| ≤ S / 2 ^ 19 := by
    have := abs_add_le g h; linarith only [this, bg, bh, S0]
  have ek := rd_le hk hgh
  have bk : |k| ≤ S / 2 ^ 18 := by
    have := abs_sub_abs_le_abs_sub k (g + h); linarith only [this, ek, hgh, tiny, S0]
  have hdk : |d + k| ≤ S * (50 / 2 ^ 20) + S / 2 ^ 65 + S / 2 ^ 18 := by
    have := abs_add_le d k; linarith only [this, bd, bk]
  have eLo := rd_le hLo hdk
  -- `L·(tw - (t1 + wl))`
  have hLtw : |L * (tw - (t1 + wl))| ≤ S / 2 ^ 22 * (1 / 2 ^ 52 * (28 / 10000) + 1 / 2 ^ 199) := by
    rw [abs_mul]; exact mul_le_mul hL etw (abs_nonneg _) (by positivity)
  have key : H + Lo - (S + L) * (1 + t1 + wl) =
      (e - (S - H + S1 * t1h)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)) + (g - (e + L)) +
        (h - (c + f)) + (c - (cA + cB)) + (cA - S1 * (t1 - t1h)) + (cB - (S - S1) * t1) +
        (f - L * tw) + L * (tw - (t1 + wl)) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key]
    have a1 := abs_add_le ((e - (S - H + S1 * t1h)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)) +
      (g - (e + L)) + (h - (c + f)) + (c - (cA + cB)) + (cA - S1 * (t1 - t1h)) +
      (cB - (S - S1) * t1) + (f - L * tw)) (L * (tw - (t1 + wl)))
    have a2 := abs_add_le ((e - (S - H + S1 * t1h)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)) +
      (g - (e + L)) + (h - (c + f)) + (c - (cA + cB)) + (cA - S1 * (t1 - t1h)) +
      (cB - (S - S1) * t1)) (f - L * tw)
    have a3 := abs_add_le ((e - (S - H + S1 * t1h)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)) +
      (g - (e + L)) + (h - (c + f)) + (c - (cA + cB)) + (cA - S1 * (t1 - t1h))) (cB - (S - S1) * t1)
    have a4 := abs_add_le ((e - (S - H + S1 * t1h)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)) +
      (g - (e + L)) + (h - (c + f)) + (c - (cA + cB))) (cA - S1 * (t1 - t1h))
    have a5 := abs_add_le ((e - (S - H + S1 * t1h)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)) +
      (g - (e + L)) + (h - (c + f))) (c - (cA + cB))
    have a6 := abs_add_le ((e - (S - H + S1 * t1h)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)) +
      (g - (e + L))) (h - (c + f))
    have a7 := abs_add_le ((e - (S - H + S1 * t1h)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)))
      (g - (e + L))
    have a8 := abs_add_le ((e - (S - H + S1 * t1h)) + (Lo - (d + k)) + (d - S * wl)) (k - (g + h))
    have a9 := abs_add_le ((e - (S - H + S1 * t1h)) + (Lo - (d + k))) (d - S * wl)
    have a10 := abs_add_le (e - (S - H + S1 * t1h)) (Lo - (d + k))
    linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ee, eLo, ed, ek, eg, eh, ec, ecA, ecB, ef,
      hLtw, tiny, S0]
  · have := abs_sub_abs_le_abs_sub Lo (d + k); linarith only [this, eLo, hdk, tiny, S0]
  · have := (abs_le.1 eH).1; have := (abs_le.1 hP).1
    linarith only [(abs_le.1 eH).1, (abs_le.1 hP).1, tiny, S0]
  · linarith only [(abs_le.1 eH).2, (abs_le.1 hP).2, tiny, S0]

/-- **The product** `(S + L)·(1 + t1 + wl)` as `H + Lo`, in any mode. -/
theorem cfMul_spec (m : Mode) {S L t1 wl : Binary64} (fS : Fin64 S) (fL : Fin64 L) (ft1 : Fin64 t1)
    (fwl : Fin64 wl) (hS0 : 1 / 2 ^ 11 ≤ val S) (hS2 : val S ≤ 2) (hL : |val L| ≤ val S / 2 ^ 22)
    (ht1 : |val t1| ≤ 272 / 100000) (ht0 : val t1 = 0 ∨ 2 ^ (-400 : ℤ) ≤ |val t1|)
    (hwl : |val wl| ≤ 50 / 2 ^ 20) :
    Fin64 (cfMul m S L t1 wl).1 ∧ Fin64 (cfMul m S L t1 wl).2 ∧
      |val (cfMul m S L t1 wl).1 + val (cfMul m S L t1 wl).2 -
        (val S + val L) * (1 + val t1 + val wl)| ≤ val S / 2 ^ 65 ∧
      |val (cfMul m S L t1 wl).2| ≤ val S / 2 ^ 14 ∧
      val S * (1 - 3 / 1000) ≤ val (cfMul m S L t1 wl).1 ∧
      val (cfMul m S L t1 wl).1 ≤ val S * (1 + 3 / 1000) := by
  have S0 : 0 ≤ val S := by linarith only [hS0]
  have b1023 : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  -- the splits
  obtain ⟨f1, ⟨M1, e1, hM1e, hM1, -⟩, hg1, hd1, hle1⟩ := NoFma.hi_spec fS
    (Or.inr (le_trans (by norm_num : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 11)
      (by rw [abs_of_nonneg S0]; exact hS0))) 26 ⟨le_rfl, by norm_num⟩
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num, abs_of_nonneg S0] at hd1
  replace hd1 : |val S - val (NoFma.hi S 26)| ≤ val S / 2 ^ 26 := by linarith only [hd1]
  rw [abs_of_nonneg S0] at hle1
  have ht0' : val t1 = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |val t1| := by
    rcases ht0 with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans (by norm_num) h)
  obtain ⟨f2, ⟨M2, e2, hM2e, hM2, -⟩, hg2, hd2, hle2⟩ := NoFma.hi_spec ft1 ht0' 27 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hd2
  replace hd2 : |val t1 - val (NoFma.hi t1 27)| ≤ |val t1| / 2 ^ 25 := by linarith only [hd2]
  unfold cfMul
  dsimp only [add64M, sub64M, mul64M]
  generalize hS1d : NoFma.hi S 26 = S1 at *
  generalize ht1d : NoFma.hi t1 27 = t1h at *
  have hS1b : |val S1| ≤ 2 := hle1.trans hS2
  have ht1hb : |val t1h| ≤ 1 := by linarith only [hle2, ht1]
  -- `p = S1·t1h`, exactly
  have gp : OnGrid (val S1 * val t1h) := by
    rcases ht0 with h | h
    · have : val t1h = 0 := by
        rw [h, abs_zero] at hle2; exact abs_nonpos_iff.1 hle2
      rw [this, mul_zero]; exact onGrid_zero
    · refine NoFma.onGrid_mul_split hM1e hM2e (by simpa using hM1) (by simpa using hM2) ?_ ?_
      · have : val S / 2 ≤ |val S1| := by
          have := abs_sub_abs_le_abs_sub (val S) (val S1)
          rw [abs_of_nonneg S0] at this; linarith only [this, hd1, S0]
        exact le_trans (by norm_num : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 2 ^ 12) (by linarith only [this, hS0])
      · have : |val t1| / 2 ≤ |val t1h| := by
          have := abs_sub_abs_le_abs_sub (val t1) (val t1h); linarith only [this, hd2, abs_nonneg (val t1)]
        exact le_trans (by norm_num : (2 : ℝ) ^ (-500 : ℤ) ≤ 2 ^ (-400 : ℤ) / 2) ((div_le_div_of_nonneg_right h (by norm_num)).trans this)
  obtain ⟨fp, vp⟩ := mulM_exact (m := m) f1 f2 (by
    rw [abs_mul]; have := mul_le_mul hS1b ht1hb (abs_nonneg _) (by norm_num); linarith only [this, b1023]) gp
  generalize hpd : ExecFloat.Binary.mul S1 t1h m = p at *
  have hpS : |val p| ≤ |val S| := by
    rw [vp, abs_mul, abs_of_nonneg S0]
    have := mul_le_mul hle1 (show |val t1h| ≤ 1 / 2 ^ 8 by linarith only [hle2, ht1]) (abs_nonneg _) S0
    linarith only [this, S0]
  have hpb : |val p| ≤ 2 := by rw [abs_of_nonneg S0] at hpS; linarith only [hpS, hS2]
  have hSb : |val S| ≤ 2 := by rw [abs_of_nonneg S0]; exact hS2
  -- `H = S + p` and `D = S - H`, exactly
  obtain ⟨fH, eH, bH⟩ := rm_add (m := m) fS fp hSb hpb (by norm_num)
  have gSH : OnGrid (val S - val (ExecFloat.Binary.add S p m)) := by
    obtain ⟨-, vH⟩ := addM_spec m fS fp (by
      have := abs_add_le (val S) (val p); linarith only [this, hSb, hpb, b1023])
    rw [vH]
    refine f2s_first_onGrid m (onGrid_val fS) (onGrid_val fp) hpS ?_
    rw [abs_of_nonneg S0]; exact le_trans (by norm_num) hS0
  generalize hHd : ExecFloat.Binary.add S p m = H at *
  obtain ⟨fD, vD⟩ := subM_exact (m := m) fS fH (by
    have := abs_sub (val S) (val H); linarith only [this, hSb, bH, b1023]) gSH
  generalize hDd : ExecFloat.Binary.sub S H m = D at *
  have hDb : |val D| ≤ 2 + (2 * (2 + 2) + 1) := by
    rw [vD]; have := abs_sub (val S) (val H); linarith only [this, hSb, bH]
  obtain ⟨fe, ee, be⟩ := rm_add (m := m) fD fp hDb hpb (by norm_num)
  generalize hed : ExecFloat.Binary.add D p m = e at *
  -- `c = S1·(t1 - t1h) + (S - S1)·t1`
  have ht1b : |val t1| ≤ 1 := by linarith only [ht1]
  obtain ⟨fl, vl⟩ := subM_exact (m := m) ft1 f2 (by
    have := abs_sub (val t1) (val t1h); linarith only [this, ht1b, hle2, b1023]) hg2
  generalize hld : ExecFloat.Binary.sub t1 t1h m = t1l at *
  have hlb : |val t1l| ≤ 1 := by rw [vl]; linarith only [hd2, ht1]
  obtain ⟨fcA, ecA, bcA⟩ := rm_mul (m := m) f1 fl hS1b hlb (by norm_num)
  generalize hcAd : ExecFloat.Binary.mul S1 t1l m = cA at *
  obtain ⟨fSs, vSs⟩ := subM_exact (m := m) fS f1 (by linarith only [hd1, hS2, b1023]) hg1
  generalize hSsd : ExecFloat.Binary.sub S S1 m = Ss at *
  have hSsb : |val Ss| ≤ 1 := by rw [vSs]; linarith only [hd1, hS2]
  obtain ⟨fcB, ecB, bcB⟩ := rm_mul (m := m) fSs ft1 hSsb ht1b (by norm_num)
  generalize hcBd : ExecFloat.Binary.mul Ss t1 m = cB at *
  obtain ⟨fc, ec, bc⟩ := rm_add (m := m) fcA fcB bcA bcB (by norm_num)
  generalize hcd : ExecFloat.Binary.add cA cB m = c at *
  -- `d`, `f`
  have hwlb : |val wl| ≤ 1 := by linarith only [hwl]
  obtain ⟨fd, ed, bd⟩ := rm_mul (m := m) fS fwl hSb hwlb (by norm_num)
  generalize hdd : ExecFloat.Binary.mul S wl m = d at *
  obtain ⟨ftw, etw, btw⟩ := rm_add (m := m) ft1 fwl ht1b hwlb (by norm_num)
  generalize htwd : ExecFloat.Binary.add t1 wl m = tw at *
  have hLb : |val L| ≤ 1 := by linarith only [hL, hS2]
  obtain ⟨ff, ef, bf⟩ := rm_mul (m := m) fL ftw hLb btw (by norm_num)
  generalize hfd : ExecFloat.Binary.mul L tw m = f at *
  -- the sums
  obtain ⟨fg, eg, bg⟩ := rm_add (m := m) fe fL be hLb (by norm_num)
  generalize hgd : ExecFloat.Binary.add e L m = g at *
  obtain ⟨fh, eh, bh⟩ := rm_add (m := m) fc ff bc bf (by norm_num)
  generalize hhd : ExecFloat.Binary.add c f m = h at *
  obtain ⟨fk, ek, bk⟩ := rm_add (m := m) fg fh bg bh (by norm_num)
  generalize hkd : ExecFloat.Binary.add g h m = k at *
  obtain ⟨fLo, eLo, -⟩ := rm_add (m := m) fd fk bd bk (by norm_num)
  generalize hLod : ExecFloat.Binary.add d k m = Lo at *
  rw [vD, vp] at ee
  rw [vp] at eH
  rw [vl] at ecA
  rw [vSs] at ecB
  obtain ⟨r1, r2, r3, r4⟩ := mul_real (S := val S) (S1 := val S1) (t1h := val t1h) hS0 hL ht1 hwl
    hd1 hle1 hd2 (rd_of eH) (rd_of ee) (rd_of ecA) (rd_of ecB) (rd_of ec) (rd_of ed) (rd_of etw)
    (rd_of ef) (rd_of eg) (rd_of eh) (rd_of ek) (rd_of eLo)
  exact ⟨fH, fLo, r1, r2, r3, r4⟩

end Mathri.Erfc
