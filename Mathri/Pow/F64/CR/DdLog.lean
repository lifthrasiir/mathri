/-
The logarithm of the double-double stage of `pow_cr`: the first 22 operations of
`Mathri.Pow.F64.Dd.ddOps`, before the last Fast2Sum. With `t` and `l5` their results, `t + l5` is
within `2^-75.8` of `log2 x`, and within `2^-67.2·|log2 x|` (`ddLog_spec`).

* The rounding errors against the ideal `s0 + tl + C1·r + C2·r² + r³·(c3 + … + c9·r⁶)` are two
  evaluations of `Mathri.IR.SL.absRun`, with `ρ = |r|`: one around `1`, where `s0 = tl = 0` and every
  error is relative to `r`, and one for the other cells.
* The polynomial is the one of the binary64 `log2`: within `|r|/2^69` of `log2(1 + r)`
  (`Mathri.Log2.l64Approx`).
-/
module

public import Mathri.Pow.F64.CR.DdRed
import Mathri.IR.SL.Sound
import Mathri.Log2.F64.Table
import Mathri.F64.Err
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.Dd

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The operations up to `l5`. -/
def ddOps1 : List SL.Op := ddOps.take 22

/-- The coefficients of the logarithm, `C1h + C1l`, `C2h + C2l`, `c3`, …, `c9`. -/
private def cs : List ℚ := [3248660424278399 / 2251799813685248 +
    1651415998432073 / 81129638414606681695789005144064,
  -3248660424278399 / 4503599627370496 + -1651415998432073 / 162259276829213363391578010288128,
  8663094464742397 / 18014398509481984, -3248660424278399 / 9007199254740992,
  2598928339422719 / 9007199254740992, -8663094464742397 / 36028797018963968,
  7425509541207769 / 36028797018963968, -3248660424278399 / 18014398509481984,
  5775396309828265 / 36028797018963968]

private theorem cs_ok : Mathri.Log2.l64PolyOK cs = true := by decide +kernel

/-- `r·P(r)`, the ideal of the program's sum without `s0` and `tl`. -/
private noncomputable def pL (r : ℝ) : ℝ := r * Mathri.Log2.hornR (cs.map (fun c : ℚ => (c : ℝ))) r

/-! ## The ideal -/

private theorem cw (w : ℕ) (q : ℚ) (h : decodes w q = true) : val (SL.word w) = q := (of_decodes h).2

set_option maxHeartbeats 1000000 in
/-- The ideals of `t` and `l5` add up to `s0 + tl + r·P(r)`, but for the error `s2e` of `r²`, which
the terms in `C2l` and in `r³` leave out. -/
private theorem ideal (xs : List Binary64) (tl s0 r y : ℝ) :
    (SL.irun ddOps1 xs [tl, s0, r, y]).getD 6 0 + (SL.irun ddOps1 xs [tl, s0, r, y]).getD 0 0 =
      s0 + tl + pL r - (SL.irun ddOps1 xs [tl, s0, r, y]).getD 22 0 *
        (-1651415998432073 / 162259276829213363391578010288128 +
          r * (SL.irun ddOps1 xs [tl, s0, r, y]).getD 11 0) := by
  obtain ⟨ps, h⟩ := SL.irun_eq ddOps1 xs [tl, s0, r, y]
  rw [h]
  simp only [ddOps1, ddOps, List.take, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3ff71547652b82fe (3248660424278399 / 2251799813685248) (by decide +kernel),
    cw 0x3c7777d0ffda0d24 (1651415998432073 / 81129638414606681695789005144064) (by decide +kernel),
    cw 0xbfe71547652b82fe (-3248660424278399 / 4503599627370496) (by decide +kernel),
    cw 0xbc6777d0ffda0d24 (-1651415998432073 / 162259276829213363391578010288128) (by decide +kernel),
    cw 0x3fdec709dc3a03fd (8663094464742397 / 18014398509481984) (by decide +kernel),
    cw 0xbfd71547652b82fe (-3248660424278399 / 9007199254740992) (by decide +kernel),
    cw 0x3fd2776c50ef9bfe (2598928339422719 / 9007199254740992) (by decide +kernel),
    cw 0xbfcec709dc3a03fd (-8663094464742397 / 36028797018963968) (by decide +kernel),
    cw 0x3fca61762a7aded9 (7425509541207769 / 36028797018963968) (by decide +kernel),
    cw 0xbfc71547652b82fe (-3248660424278399 / 18014398509481984) (by decide +kernel),
    cw 0x3fc484b13d7c02a9 (5775396309828265 / 36028797018963968) (by decide +kernel)]
  simp only [pL, cs, List.map_cons, List.map_nil, Mathri.Log2.hornR]
  push_cast
  ring

/-! ## The certificates -/

private def aY : SL.AV := ⟨2 ^ 320, 0, 0, 0, 1074⟩
private def aR : SL.AV := ⟨2 ^ 256, 2 ^ 256, 0, 1, 61⟩
private def aZ : SL.AV := ⟨0, 0, 0, 0, 0⟩
private def aS : SL.AV := ⟨1100 * 2 ^ 256, 1439 * 2 ^ 256 / 256000, 0, 0, 42⟩
private def aT : SL.AV := ⟨2 ^ 213, 0, 0, 0, 1074⟩
private def cfg : SL.Cfg := ⟨3 * 2 ^ 246, 61⟩

private theorem c1 : SL.chk cfg ddOps1 [aZ, aZ, aR, aY] 6 1 (145 * 2 ^ 256 / 100) (144 * 2 ^ 256 / 100) 0 =
    true := by decide +kernel
private theorem c2 : SL.chk cfg ddOps1 [aZ, aZ, aR, aY] 0 1 (2 ^ 239) 0 (2 ^ 187) = true := by
  decide +kernel
private theorem n1 : SL.chk cfg ddOps1 [aT, aS, aR, aY] 6 0 (1101 * 2 ^ 256) (2 ^ 246) 0 = true := by
  decide +kernel
private theorem n2 : SL.chk cfg ddOps1 [aT, aS, aR, aY] 0 0 (7 * 2 ^ 227) 0 (13 * 2 ^ 175) = true := by
  decide +kernel

private theorem c3 : SL.chk cfg ddOps1 [aZ, aZ, aR, aY] 22 2 (2 ^ 203 + 2 ^ 190) 0 0 = true := by decide +kernel
private theorem c4 : SL.chk cfg ddOps1 [aZ, aZ, aR, aY] 11 0 (2 ^ 255) 0 (2 ^ 202) = true := by
  decide +kernel
private theorem n3 : SL.chk cfg ddOps1 [aT, aS, aR, aY] 22 2 (2 ^ 203 + 2 ^ 190) 0 0 = true := by decide +kernel
private theorem n4 : SL.chk cfg ddOps1 [aT, aS, aR, aY] 11 0 (2 ^ 255) 0 (2 ^ 202) = true := by
  decide +kernel

/-! ## The error -/

/-- The term `ideal` leaves out. -/
private theorem left_out {r A B : ℝ} (hr : |r| ≤ 3 / 1024) (hA : |A| ≤ 1001 / 1000 / 2 ^ 53 * |r| ^ 2)
    (hB : |B| ≤ 1 / 2) :
    |A * (-1651415998432073 / 162259276829213363391578010288128 + r * B)| ≤ 15 / 100 / 2 ^ 68 * |r| := by
  have h0 := abs_nonneg r
  have h1 : |r| ^ 2 ≤ 3 / 1024 * |r| := by rw [sq]; exact mul_le_mul_of_nonneg_right hr h0
  have h2 := pm hr hB
  have h3 := abs_add_le (-1651415998432073 / 162259276829213363391578010288128 : ℝ) (r * B)
  rw [show |(-1651415998432073 / 162259276829213363391578010288128 : ℝ)| =
    1651415998432073 / 162259276829213363391578010288128 by rw [abs_of_neg (by norm_num)]; ring] at h3
  have h4 : |A| ≤ 1001 / 1000 / 2 ^ 53 * (3 / 1024 * |r|) := hA.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have h5 := pm h4 (h3.trans (by linarith only [h2] :
    _ ≤ (1501 / 1000000 : ℝ)))
  linarith only [h5, h0]

private theorem poly {r : ℝ} (hr : |r| ≤ 3 / 1024) : |pL r - Real.logb 2 (1 + r)| ≤ |r| / 2 ^ 69 :=
  Mathri.Log2.l64Approx rfl cs_ok (hr.trans (by norm_num))

/-- **The logarithm.** -/
theorem ddLog_spec {X : ℝ} (hX : Real.logb 2 X ≠ 0) {r s0 tl y : Binary64} (H : In X r s0 tl)
    (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64) {t l5 : Binary64}
    (ht : (SL.run ddOps1 [tl, s0, r, y]).getD 6 (SL.word 0) = t)
    (hl : (SL.run ddOps1 [tl, s0, r, y]).getD 0 (SL.word 0) = l5) :
    Fin64 t ∧ Fin64 l5 ∧ |val l5| ≤ |val t| / 2 ^ 16 ∧ |val t| ≤ 1101 ∧ 1 / 2 ^ 61 ≤ |val t| ∧
      |val t + val l5 - Real.logb 2 X| ≤ 1 / 2 ^ 76 ∧
      |val t + val l5 - Real.logb 2 X| ≤ 3 / 4 / 2 ^ 67 * |Real.logb 2 X| := by
  obtain ⟨fr, fs, ftl, hr, ⟨n, hn⟩, cs⟩ := H
  have hr0 := abs_nonneg (val r)
  have rge : val r = 0 ∨ 1 / 2 ^ 61 ≤ |val r| := by
    rcases eq_or_ne n 0 with h | h
    · left; rw [hn, h]; simp
    · right
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      rw [hn, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 61)]
      exact div_le_div_of_nonneg_right h1 (by positivity)
  have ok : cfg.Ok |val r| := by
    refine ⟨hr0, hr.trans (by norm_num), ?_, ?_⟩
    · rw [SL.S_eq]; unfold cfg; push_cast
      calc |val r| * 2 ^ 256 ≤ 3 / 1024 * 2 ^ 256 := mul_le_mul_of_nonneg_right hr (by positivity)
        _ = 3 * 2 ^ 246 := by norm_num
        _ ≤ _ := le_of_eq (by norm_num)
    · rcases rge with h | h
      · left; rw [h, abs_zero]
      · right; unfold cfg
        rw [div_le_iff₀ (by positivity)] at h; exact h
  have gy : SL.AV.Good |val r| aY y (val y) := SL.good_exact fy (by
      push_cast; rw [pow_zero]; refine hy.trans (by norm_num)) (by simp) hr0 (by norm_num)
  have gr : SL.AV.Good |val r| aR r (val r) := SL.good_exact fr (by push_cast; norm_num)
    (by push_cast; norm_num) hr0 (fun _ => ⟨n, by rw [hn]; field_simp⟩)
  have I := ideal [tl, s0, r, y] (val tl) (val s0) (val r) (val y)
  have hp := poly hr
  rcases cs with ⟨z1, z2, e⟩ | ⟨⟨k, hk⟩, b1, b2, b3, b4, b5⟩
  · have gz : ∀ {v : Binary64}, Fin64 v → val v = 0 → SL.AV.Good |val r| aZ v (val v) :=
      fun f h => SL.good_exact f (by rw [h]; simp) (by rw [h]; simp) hr0
        (fun _ => ⟨0, by rw [h]; simp⟩)
    have G : SL.Goods |val r| [aZ, aZ, aR, aY] [tl, s0, r, y] [val tl, val s0, val r, val y] :=
      ⟨gz ftl z2, gz fs z1, gr, gy, trivial⟩
    obtain ⟨ft, t1, t2, t3⟩ := SL.chk_spec ok G c1
    obtain ⟨fl, l1, -, l3⟩ := SL.chk_spec ok G c2
    obtain ⟨-, m1, -, -⟩ := SL.chk_spec ok G c3
    obtain ⟨-, m2, -, -⟩ := SL.chk_spec ok G c4
    rw [ht] at ft t3
    rw [hl] at fl l3
    generalize (SL.irun ddOps1 [tl, s0, r, y] [val tl, val s0, val r, val y]).getD 6 0 = A at *
    generalize (SL.irun ddOps1 [tl, s0, r, y] [val tl, val s0, val r, val y]).getD 0 0 = B at *
    generalize (SL.irun ddOps1 [tl, s0, r, y] [val tl, val s0, val r, val y]).getD 22 0 = C at *
    generalize (SL.irun ddOps1 [tl, s0, r, y] [val tl, val s0, val r, val y]).getD 11 0 = D at *
    have lo := left_out hr (m1.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))
      (m2.trans (by rw [pow_zero]; norm_num))
    set Q := C * (-1651415998432073 / 162259276829213363391578010288128 + val r * D)
    simp only [pow_one, Nat.cast_zero, zero_div, zero_mul] at t1 t2 t3 l1 l3
    have eA : val t = A := by
      have := abs_nonpos_iff.1 t3; linarith only [this]
    have rne : val r ≠ 0 := fun h => hX (by rw [e, h, add_zero, Real.logb_one])
    have rg := rge.resolve_left rne
    have hw := Mathri.Real.logb2_near (z := 1 + val r) (by linarith only [(abs_le.1 hr).1])
      (by linarith only [(abs_le.1 hr).2])
    rw [add_sub_cancel_left, ← e] at hw
    have t1' : |A| ≤ 145 / 100 * |val r| := t1.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)
    have t2' : 143 / 100 * |val r| ≤ |A| := le_trans (mul_le_mul_of_nonneg_right (by norm_num) hr0) t2
    have l1' : |B| ≤ 1 / 2 ^ 17 * |val r| := l1.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)
    have l3' : |val l5 - B| ≤ 1 / 2 ^ 69 * |val r| :=
      l3.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)
    have bl := abs_le_of_sub l3'
    rw [z1, z2, add_zero, zero_add] at I
    have E : |val t + val l5 - Real.logb 2 X| ≤ 12 / 10 / 2 ^ 68 * |val r| := by
      rw [eA, e, show A + val l5 - Real.logb 2 (1 + val r) =
        (val l5 - B) + (pL (val r) - Real.logb 2 (1 + val r)) - Q by linear_combination I]
      have a1 := abs_sub ((val l5 - B) + (pL (val r) - Real.logb 2 (1 + val r))) Q
      have a2 := abs_add_le (val l5 - B) (pL (val r) - Real.logb 2 (1 + val r))
      linarith only [l3', hp, lo, a1, a2, hr0]
    rw [eA] at *
    exact ⟨ft, fl, by linarith only [bl, l1', t2', hr0], by linarith only [t1', hr],
      by linarith only [t2', rg], by linarith only [E, hr], by linarith only [E, hw, hr0]⟩
  · have G : SL.Goods |val r| [aT, aS, aR, aY] [tl, s0, r, y] [val tl, val s0, val r, val y] := by
      refine ⟨SL.good_exact ftl (by push_cast; rw [pow_zero]; exact b3.trans (by norm_num)) (by simp)
        hr0 (by norm_num), SL.good_exact fs (by push_cast; rw [pow_zero]; exact b2.trans (by norm_num))
        ?_ hr0 (fun _ => ⟨k, by rw [hk]; field_simp⟩), gr, gy, trivial⟩
      rw [pow_zero, mul_one]
      refine le_trans ?_ b1
      norm_num
    obtain ⟨ft, t1, t2, t3⟩ := SL.chk_spec ok G n1
    obtain ⟨fl, l1, -, l3⟩ := SL.chk_spec ok G n2
    obtain ⟨-, m1, -, -⟩ := SL.chk_spec ok G n3
    obtain ⟨-, m2, -, -⟩ := SL.chk_spec ok G n4
    rw [ht] at ft t3
    rw [hl] at fl l3
    generalize (SL.irun ddOps1 [tl, s0, r, y] [val tl, val s0, val r, val y]).getD 6 0 = A at *
    generalize (SL.irun ddOps1 [tl, s0, r, y] [val tl, val s0, val r, val y]).getD 0 0 = B at *
    generalize (SL.irun ddOps1 [tl, s0, r, y] [val tl, val s0, val r, val y]).getD 22 0 = C at *
    generalize (SL.irun ddOps1 [tl, s0, r, y] [val tl, val s0, val r, val y]).getD 11 0 = D at *
    have lo := left_out hr (m1.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))
      (m2.trans (by rw [pow_zero]; norm_num))
    set Q := C * (-1651415998432073 / 162259276829213363391578010288128 + val r * D)
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_div] at t1 t2 t3 l1 l3
    push_cast at t1 t2 l1 l3
    have eA : val t = A := by
      have := abs_nonpos_iff.1 t3; linarith only [this]
    have bl := abs_le_of_sub l3
    have E : |val t + val l5 - Real.logb 2 X| ≤ 29 / 2 ^ 81 := by
      rw [eA, show A + val l5 - Real.logb 2 X = (val l5 - B) +
        (pL (val r) - Real.logb 2 (1 + val r)) +
        (val s0 + val tl + Real.logb 2 (1 + val r) - Real.logb 2 X) - Q by linear_combination I]
      have a0 := abs_sub ((val l5 - B) + (pL (val r) - Real.logb 2 (1 + val r)) +
        (val s0 + val tl + Real.logb 2 (1 + val r) - Real.logb 2 X)) Q
      have a1 := abs_add_le ((val l5 - B) + (pL (val r) - Real.logb 2 (1 + val r)))
        (val s0 + val tl + Real.logb 2 (1 + val r) - Real.logb 2 X)
      have a2 := abs_add_le (val l5 - B) (pL (val r) - Real.logb 2 (1 + val r))
      linarith only [a0, a1, a2, l3, hp, hr, b4, lo]
    rw [eA] at *
    exact ⟨ft, fl, by linarith only [bl, l1, l3, t2], by linarith only [t1], by linarith only [t2],
      by linarith only [E], by linarith only [E, b5]⟩

end Mathri.Pow.F64.Dd
