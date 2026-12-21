/-
The product `(th + tl)·(Ph + Pl)` of the fast path of the binary64 `erfc_cr` with FMA, in every
rounding mode (the FMA variant of `Mathri.Erfc.c64Comb_spec2`):

    S = th·Ph,  E = fma(th, Ph, -S)                  S + E = th·Ph exactly (`twoProd400`)
    L = E + (th·Pl + tl·(Ph + Pl))

in place of the split of `Ph` into two halves (`th` has 26 bits) and the two exact products.
-/
module

public import Mathri.Erfc.F64.CR.FastComb
public import Mathri.Erf.F64.Fma.TwoProd
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Erf (twoProd400)

set_option exponentiation.threshold 2000

/-- `(th + u)·(Ph + Pl)` as `S + L`, with FMA. -/
noncomputable def cfCombF (m : Mode) (th tl Ph Pl : Binary64) : Binary64 × Binary64 :=
  let S := mul64M m th Ph
  (S, add64M m (fma64M m th Ph (-S)) (add64M m (mul64M m th Pl) (mul64M m tl (add64M m Ph Pl))))

/-- **The combination with FMA**, for a renormalized pair and `|tl| ≤ 2^-26`. -/
theorem cfCombF_spec (m : Mode) {th tl Ph Pl : Binary64} (fth : Fin64 th) (fu : Fin64 tl)
    (fPh : Fin64 Ph) (fPl : Fin64 Pl) (ht1 : 1 / 2 ≤ val th)
    (ht2 : val th ≤ 1) (hP1 : 1 / 512 ≤ val Ph) (hP2 : val Ph ≤ 1) (hPl : |val Pl| ≤
    val Ph / 2 ^
      49)
    (hu : |val tl| ≤ 1 / 2 ^ 26) :
    Fin64 (cfCombF m th tl Ph Pl).1 ∧ Fin64 (cfCombF m th tl Ph Pl).2 ∧
      |val (cfCombF m th tl Ph Pl).1 + val (cfCombF m th tl Ph Pl).2 -
        (val th * val Ph + val th * val Pl + val tl * (val Ph + val Pl))| ≤ val Ph / 2 ^ 75 ∧
      |val (cfCombF m th tl Ph Pl).2| ≤ val Ph / 2 ^ 25 ∧
      val Ph / 3 ≤ val (cfCombF m th tl Ph Pl).1
        ∧
      val (cfCombF m th tl Ph Pl).1 ≤ 2 * val Ph := by
  have P0 : 0 ≤ val Ph := by linarith only [hP1]
  have t0 : 0 ≤ val th := by linarith only [ht1]
  have tiny : (1 : ℝ) / 2 ^ 199 ≤ val Ph / 2 ^ 180 := by linarith only [hP1]
  have hthb : |val th| ≤ 1 := by rw [abs_of_nonneg t0]; exact ht2
  have hPhb : |val Ph| ≤ 1 := by rw [abs_of_nonneg P0]; exact hP2
  have hthPh : |val th * val Ph| ≤ val Ph := by
    rw [abs_mul, abs_of_nonneg t0, abs_of_nonneg P0]
    have := mul_le_mul_of_nonneg_right ht2 P0; linarith only [this]
  unfold cfCombF
  dsimp only [add64M, sub64M, mul64M, fma64M]
  obtain ⟨-, fE, vE⟩ := twoProd400 m fth fPh (by
    rw [abs_mul, abs_of_nonneg t0, abs_of_nonneg P0]
    have := mul_le_mul ht2 hP2 P0 zero_le_one
    exact (by linarith only [this] : val th * val Ph ≤ 1).trans (by norm_num))
    (Or.inr ⟨by rw [abs_of_nonneg t0]; exact ht1.trans' (by norm_num),
      by rw [abs_of_nonneg P0]; exact hP1.trans' (by norm_num)⟩)
  obtain ⟨fS, vS⟩ := mulM_spec m fth fPh (by
    have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    linarith only [hthPh, hP2, this])
  generalize hSd : ExecFloat.Binary.mul th Ph m = S at *
  generalize hEd : ExecFloat.Binary.fma th Ph (-S) m = E at *
  have eS := roundAtM_err m (val th * val Ph)
  rw [← vS] at eS
  have hu52 : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hη := η_le
  rw [hu52] at eS
  have eS' : |val S - val th * val Ph| ≤ val Ph / 2 ^ 52 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hthPh (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [eS, this, hη]
  have hEb : |val E| ≤ val Ph / 2 ^ 51 := by
    rw [vE, abs_sub_comm]; linarith only [eS', tiny, P0]
  have hPlb : |val Pl| ≤ 1 := by linarith only [hPl, hP2]
  obtain ⟨fF1, eF1, bF1⟩ := rm_mul (m := m) fth fPl hthb hPlb (by norm_num)
  generalize hF1d : ExecFloat.Binary.mul th Pl m = F1 at *
  obtain ⟨fG, eG, bG⟩ := rm_add (m := m) fPh fPl hPhb hPlb (by norm_num)
  generalize hGd : ExecFloat.Binary.add Ph Pl m = G at *
  have hub : |val tl| ≤ 1 := hu.trans (by norm_num)
  obtain ⟨fF2, eF2, bF2⟩ := rm_mul (m := m) fu fG hub bG (by norm_num)
  generalize hF2d : ExecFloat.Binary.mul tl G m = F2 at *
  obtain ⟨fF, eF, bF⟩ := rm_add (m := m) fF1 fF2 bF1 bF2 (by norm_num)
  generalize hFd : ExecFloat.Binary.add F1 F2 m = F at *
  have hEb' : |val E| ≤ 1 := by linarith only [hEb, hP2, P0]
  obtain ⟨fL, eL, -⟩ := rm_add (m := m) fE fF hEb' (bF.trans (by norm_num : _ ≤
      (100 : ℝ))) (A :=
    1) (B := 100) (by norm_num)
  generalize hLd : ExecFloat.Binary.add E F m = L at *
  have rF1 := rd_of eF1
  have rG := rd_of eG
  have rF2 := rd_of eF2
  have rF := rd_of eF
  have rL := rd_of eL
  have f1b : |val th * val Pl| ≤ val Ph / 2 ^ 49 := by
    rw [abs_mul]; have := mul_le_mul hthb hPl (abs_nonneg _) zero_le_one; linarith only [this]
  have eF1' := rd_le rF1 f1b
  have gb : |val Ph + val Pl| ≤ (1 + 1 / 2 ^ 40) * val Ph := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hPl).1, (abs_le.1 hPl).2, P0]
  have eG' := rd_le rG gb
  have gG : |val G| ≤ (1 + 1 / 2 ^ 39) * val Ph := by
    have := abs_sub_abs_le_abs_sub (val G) (val Ph + val Pl); linarith only [this, eG', gb, tiny,
      P0]
  have ugb : |val tl * val G| ≤ 1 / 2 ^ 26 * ((1 + 1 / 2 ^ 39) * val Ph) := by
    rw [abs_mul]; exact mul_le_mul hu gG (abs_nonneg _) (by norm_num)
  have eF2' := rd_le rF2 ugb
  have fb : |val F1 + val F2| ≤ val Ph * (1 / 2 ^ 26 + 1 / 2 ^ 48) := by
    have a1 := abs_add_le (val F1) (val F2)
    have a2 := abs_sub_abs_le_abs_sub (val F1) (val th * val Pl)
    have a3 := abs_sub_abs_le_abs_sub (val F2) (val tl * val G)
    linarith only [a1, a2, a3, eF1', eF2', f1b, ugb, tiny, P0]
  have eF' := rd_le rF fb
  have lb : |val E + val F| ≤ val Ph * (1 / 2 ^ 26 + 1 / 2 ^ 47) := by
    have a1 := abs_add_le (val E) (val F)
    have a3 := abs_sub_abs_le_abs_sub (val F) (val F1 + val F2)
    linarith only [a1, a3, eF', hEb, fb, tiny, P0]
  have eL' := rd_le rL lb
  have k : val S + val L - (val th * val Ph + val th * val Pl + val tl * (val Ph + val Pl)) =
      (val L - (val E + val F)) + (val F - (val F1 + val F2)) + (val F1 - val th * val Pl) +
        (val F2 - val tl * val G) + val tl * (val G - (val Ph + val Pl)) := by
    rw [show val S + val L - (val th * val Ph + val th * val Pl + val tl * (val Ph + val Pl)) =
      (val S + val E - val th * val Ph) + ((val L - (val E + val F)) + (val F - (val F1 + val F2)) +
        (val F1 - val th * val Pl) + (val F2 - val tl * val G) +
        val tl * (val G - (val Ph + val Pl))) by ring, vE]
    ring
  have uG : |val tl * (val G - (val Ph + val Pl))| ≤
      1 / 2 ^ 26 * (1 / 2 ^ 52 * ((1 + 1 / 2 ^ 40) * val Ph) + 1 / 2 ^ 199) := by
    rw [abs_mul]; exact mul_le_mul hu eG' (abs_nonneg _) (by norm_num)
  refine ⟨fS, fL, ?_, ?_, ?_, ?_⟩
  · rw [k]
    have a1 := abs_add_le ((val L - (val E + val F)) + (val F - (val F1 + val F2)) +
      (val F1 - val th * val Pl) + (val F2 - val tl * val G)) (val tl * (val G - (val Ph + val Pl)))
    have a2 := abs_add_le ((val L - (val E + val F)) + (val F - (val F1 + val F2)) +
      (val F1 - val th * val Pl)) (val F2 - val tl * val G)
    have a3 := abs_add_le ((val L - (val E + val F)) + (val F - (val F1 + val F2)))
      (val F1 - val th * val Pl)
    have a4 := abs_add_le (val L - (val E + val F)) (val F - (val F1 + val F2))
    linarith only [a1, a2, a3, a4, eL', eF', eF1', eF2', uG, tiny, P0]
  · have := abs_sub_abs_le_abs_sub (val L) (val E + val F); linarith only [this, eL', lb, tiny, P0]
  · have hs' := (abs_le.1 eS').1
    have hth : val th * val Ph ≥ val Ph / 2 := by nlinarith only [ht1, P0]
    have := (abs_le.1 hthPh).1
    linarith only [hs', hth, tiny, P0]
  · have hs' := (abs_le.1 eS').2
    have := (abs_le.1 hthPh).2
    linarith only [hs', this, tiny, P0]

end Mathri.Erfc
