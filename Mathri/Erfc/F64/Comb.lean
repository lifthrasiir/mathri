/-
The last product of the binary64 `erfc` kernel, in every rounding mode, without FMA
(`Mathri.Erfc.c64Comb`): `(th + u)·(Ph + Pl)` as `S + L`, `th` of 26 bits, `Ph` split as
`P1 + (Ph - P1)` (`P1` of 26 bits) so that `th·P1` is exact and `A + B` a Fast2Sum, within
`6·2^-60·Ph`, with `|L| ≤ Ph/128` and `S ≥ Ph/3` (`c64Comb_spec`).
-/
module

public import Mathri.Erfc.F64.Fn
import Mathri.F64.Err
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- One rounding, with `2u = 2^-52` and `2η ≤ 2^-199`. -/
private abbrev Rd (a b : ℝ) : Prop := |a - b| ≤ 1 / 2 ^ 52 * |b| + 1 / 2 ^ 199

private theorem rd_of {a b : ℝ} (h : |a - b| ≤ 2 * u * |b| + 2 * η) : Rd a b := by
  have := η_le; rw [u_eq] at h; unfold Rd; linarith only [h, this]

/-- A rounding of a value at most `B`: within `2^-52·B + 2^-199`. -/
private theorem rd_le {a b B : ℝ} (h : Rd a b) (hB : |b| ≤ B) : |a - b| ≤ 1 / 2 ^ 52 * B + 1 / 2 ^ 199 := by
  unfold Rd at h; linarith only [h, hB]

/-- The combination on reals. -/
private theorem comb_real {th Ph Pl u P1 B S E2 F1 G F2 F L : ℝ}
    (ht1 : 1 / 2 ≤ th) (ht2 : th ≤ 1) (hP1 : 1 / 256 ≤ Ph) (hPl : |Pl| ≤ Ph / 512)
    (hu : |u| ≤ 33 / 10000) (hD : |Ph - P1| ≤ Ph / 2 ^ 26) (hP1p : 0 ≤ P1) (hP1le : P1 ≤ Ph)
    (hB : Rd B (th * (Ph - P1))) (hS : Rd S (th * P1 + B))
    (hE2 : Rd E2 (th * P1 - S + B)) (hF1 : Rd F1 (th * Pl)) (hG : Rd G (Ph + Pl))
    (hF2 : Rd F2 (u * G)) (hF : Rd F (F1 + F2)) (hL : Rd L (E2 + F)) :
    |S + L - (th * Ph + th * Pl + u * (Ph + Pl))| ≤ 6 * Ph / 2 ^ 60 ∧ |L| ≤ Ph / 128 ∧
      Ph / 3 ≤ S ∧ S ≤ 2 * Ph := by
  have t0 : 0 ≤ th := by linarith only [ht1]
  have P0 : 0 ≤ Ph := by linarith only [hP1]
  have tiny : (1 : ℝ) / 2 ^ 199 ≤ Ph / 2 ^ 180 := by linarith only [hP1]
  -- `B ≈ th·(Ph - P1)`, small
  have b0 : |th * (Ph - P1)| ≤ Ph / 2 ^ 26 := by
    rw [abs_mul, abs_of_nonneg t0]
    have := mul_le_mul ht2 hD (abs_nonneg _) zero_le_one; linarith only [this]
  have eB := rd_le hB b0
  have bB : |B| ≤ Ph / 2 ^ 25 := by
    have := abs_sub_abs_le_abs_sub B (th * (Ph - P1)); linarith only [this, eB, b0, tiny]
  -- `A = th·P1`
  have hA : th * P1 = th * Ph - th * (Ph - P1) := by ring
  have aA : th * P1 ≤ Ph := by
    have := mul_le_mul ht2 hP1le hP1p zero_le_one
    linarith only [this]
  have aA0 : 0 ≤ th * P1 := mul_nonneg t0 hP1p
  have aAB : |th * P1 + B| ≤ 2 * Ph := by
    rw [abs_le]; constructor <;> linarith only [aA, aA0, (abs_le.1 bB).1, (abs_le.1 bB).2, P0]
  have eS := rd_le hS aAB
  -- `E2 ≈ A + B - S`
  have e2b : |th * P1 - S + B| ≤ Ph / 2 ^ 50 := by
    have : th * P1 - S + B = -(S - (th * P1 + B)) := by ring
    rw [this, abs_neg]; linarith only [eS, tiny]
  have eE2 := rd_le hE2 e2b
  -- the low part
  have f1b : |th * Pl| ≤ Ph / 512 := by
    rw [abs_mul, abs_of_nonneg t0]
    have := mul_le_mul ht2 hPl (abs_nonneg _) zero_le_one; linarith only [this]
  have eF1 := rd_le hF1 f1b
  have gb : |Ph + Pl| ≤ 513 / 512 * Ph := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hPl).1, (abs_le.1 hPl).2, P0]
  have eG := rd_le hG gb
  have gG : |G| ≤ 1003 / 1000 * Ph := by
    have := abs_sub_abs_le_abs_sub G (Ph + Pl); linarith only [this, eG, gb, tiny]
  have ugb : |u * G| ≤ 33 / 10000 * (1003 / 1000 * Ph) := by
    rw [abs_mul]; exact mul_le_mul hu gG (abs_nonneg _) (by norm_num)
  have eF2 := rd_le hF2 ugb
  have fb : |F1 + F2| ≤ 6 / 1000 * Ph := by
    have a1 := abs_add_le F1 F2
    have a2 := abs_sub_abs_le_abs_sub F1 (th * Pl)
    have a3 := abs_sub_abs_le_abs_sub F2 (u * G)
    linarith only [a1, a2, a3, eF1, eF2, f1b, ugb, tiny, P0]
  have eF := rd_le hF fb
  have lb : |E2 + F| ≤ 7 / 1000 * Ph := by
    have a1 := abs_add_le E2 F
    have a2 := abs_sub_abs_le_abs_sub E2 (th * P1 - S + B)
    have a3 := abs_sub_abs_le_abs_sub F (F1 + F2)
    linarith only [a1, a2, a3, eE2, eF, e2b, fb, tiny, P0]
  have eL := rd_le hL lb
  -- the sum
  have k : S + L - (th * Ph + th * Pl + u * (Ph + Pl)) =
      (L - (E2 + F)) + (E2 - (th * P1 - S + B)) + (F - (F1 + F2)) + (F1 - th * Pl) +
        (F2 - u * G) + u * (G - (Ph + Pl)) + (B - th * (Ph - P1)) := by ring
  have uG : |u * (G - (Ph + Pl))| ≤ 33 / 10000 * (1 / 2 ^ 52 * (513 / 512 * Ph) + 1 / 2 ^ 199) := by
    rw [abs_mul]; exact mul_le_mul hu eG (abs_nonneg _) (by norm_num)
  have hsum : |S + L - (th * Ph + th * Pl + u * (Ph + Pl))| ≤ 6 * Ph / 2 ^ 60 := by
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
  · -- `S ≥ A + B - small`, `A ≥ th·Ph(1 - 2^-26)`
    have hs := (abs_le.1 eS).1
    have hs' := (abs_le.1 (show |S - (th * P1 + B)| ≤ 1 / 2 ^ 52 * (2 * Ph) + 1 / 2 ^ 199 from eS)).1
    have : th * Ph / 2 ≥ Ph / 4 := by nlinarith only [ht1, P0]
    have hA' : th * P1 ≥ th * Ph - Ph / 2 ^ 26 := by
      have := (abs_le.1 b0).2; linarith only [this, hA]
    have hth : th * Ph ≥ Ph / 2 := by nlinarith only [ht1, P0]
    linarith only [hs', hA', hth, (abs_le.1 bB).1, tiny, P0]
  · have hs' := (abs_le.1 (show |S - (th * P1 + B)| ≤ 1 / 2 ^ 52 * (2 * Ph) + 1 / 2 ^ 199 from eS)).2
    linarith only [hs', aA, (abs_le.1 bB).2, tiny, P0]

/-- **The combination.** -/
theorem c64Comb_spec (m : Mode) {th u Ph Pl : Binary64} (fth : Fin64 th) (fu : Fin64 u)
    (fPh : Fin64 Ph) (fPl : Fin64 Pl) (hth27 : NoFma.hi th 27 = th) (ht1 : 1 / 2 ≤ val th)
    (ht2 : val th ≤ 1) (hP1 : 1 / 256 ≤ val Ph) (hP2 : val Ph ≤ 1) (hPl : |val Pl| ≤ val Ph / 512)
    (hu : |val u| ≤ 33 / 10000) :
    Fin64 (c64Comb m th u Ph Pl).1 ∧ Fin64 (c64Comb m th u Ph Pl).2 ∧
      |val (c64Comb m th u Ph Pl).1 + val (c64Comb m th u Ph Pl).2 -
        (val th * val Ph + val th * val Pl + val u * (val Ph + val Pl))| ≤ 6 * val Ph / 2 ^ 60 ∧
      |val (c64Comb m th u Ph Pl).2| ≤ val Ph / 128 ∧ val Ph / 3 ≤ val (c64Comb m th u Ph Pl).1 ∧
      val (c64Comb m th u Ph Pl).1 ≤ 2 * val Ph := by
  have P0 : 0 ≤ val Ph := by linarith only [hP1]
  have b1023 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  -- `P1`, the upper 26 bits of `Ph`
  obtain ⟨f1, ⟨M1, e1, hM1e, hM1, -⟩, hg1, hd1, hle1⟩ := NoFma.hi_spec fPh
    (Or.inr (le_trans (by norm_num : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 256)
      (by rw [abs_of_nonneg P0]; exact hP1))) 26 ⟨le_rfl, by norm_num⟩
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num, abs_of_nonneg P0] at hd1
  replace hd1 : |val Ph - val (NoFma.hi Ph 26)| ≤ val Ph / 2 ^ 26 := by linarith only [hd1]
  rw [abs_of_nonneg P0] at hle1
  -- `th` has 26 bits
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
  -- `A = th·P1`, exactly
  obtain ⟨fA, vA⟩ := mulM_exact (m := m) fth f1 (by
      rw [abs_mul, abs_of_nonneg (by linarith only [ht1]), abs_of_nonneg hP1p]
      have := mul_le_mul ht2 hP1le hP1p zero_le_one; linarith only [this, hP2, b1023])
    (by
      rw [mul_comm]
      refine NoFma.onGrid_mul_split hM1e hM2e (by simpa using hM1) (by simpa using hM2) ?_ ?_
      · rw [abs_of_nonneg hP1p]
        exact le_trans (by norm_num : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 512) (by linarith only [hP1v, hP1])
      · rw [abs_of_nonneg (by linarith only [ht1])]
        exact le_trans (by norm_num : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 2) ht1)
  generalize hAd : ExecFloat.Binary.mul th P1 m = A at *
  -- `D = Ph - P1`, exactly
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
  -- `A - S`, exactly (Fast2Sum)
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
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 1024 := by norm_num
    have hp : (1 / 2 : ℝ) * (1 / 512) ≤ val th * val P1 :=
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
  -- the low part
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
  obtain ⟨r1, r2, r3, r4⟩ := comb_real ht1 ht2 hP1 hPl hu hd1 hP1p hP1le (rd_of eB) (rd_of eS)
    (rd_of eE2) (rd_of eF1) (rd_of eG) (rd_of eF2) (rd_of eF) (rd_of eL)
  exact ⟨fS, fL, r1, r2, r3, r4⟩

end Mathri.Erfc
