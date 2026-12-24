/-
The kernel of `2^(a + b)` in the double-double stage of `pow_cr`: the first 26 operations of
`Mathri.Pow.F64.Dd.ddOpsE`. For `|a| ≤ 1/512`, `|b| ≤ 2^-41` and a table entry `h·(1 + t)` within
`2^-90` of `τ`, relatively, `hi + l` is within `2^-71` of `τ·2^(a + b)`, `hi ≥ 0.98` and `|l| ≤ 2^-29`
(`ddExp_err`).

Most of the error is the product `b·(τ·2^a - hi)`, of about `2^-41·2^-31`, which `l` leaves out; the
rounding errors (`Mathri.IR.SL.absRun`, `ρ = |a|`) are `2^-80`.
-/
module

public import Mathri.Pow.F64.CR.DdFn
import Mathri.Pow.F64.CR.DdTay
import Mathri.IR.SL.Sound
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow.F64.Dd

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The operations up to `l`. -/
def ddOpsE1 : List SL.Op := ddOpsE.take 26

private theorem cw (w : ℕ) (q : ℚ) (h : decodes w q = true) : val (SL.word w) = q := (of_decodes h).2

set_option maxHeartbeats 1000000 in
/-- The ideals of `hi` and `l`, with those of `a2e` (26), `c3` (17), `v3` (10) and `hi` (7). -/
private theorem ideal (xs : List Binary64) (t h a b w : ℝ) :
    (SL.irun ddOpsE1 xs [t, h, a, b, w]).getD 7 0 + (SL.irun ddOpsE1 xs [t, h, a, b, w]).getD 0 0 =
      h * (1 + t) * (1 + ddG a - (SL.irun ddOpsE1 xs [t, h, a, b, w]).getD 26 0 *
        (qEl + a * (SL.irun ddOpsE1 xs [t, h, a, b, w]).getD 17 0)) -
      h * t * (SL.irun ddOpsE1 xs [t, h, a, b, w]).getD 10 0 +
      (SL.irun ddOpsE1 xs [t, h, a, b, w]).getD 7 0 * (b * qLh) := by
  obtain ⟨ps, H⟩ := SL.irun_eq ddOpsE1 xs [t, h, a, b, w]
  rw [H]
  simp only [ddOpsE1, ddOpsE, List.take, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fe62e42fefa39ef qLh (by decide +kernel), cw 0x3c7abc9e3b39803f qLl (by decide +kernel),
    cw 0x3fcebfbdff82c58f qEh (by decide +kernel), cw 0xbc65e43a53e44da3 qEl (by decide +kernel),
    cw 0x3fac6b08d704a0c0 qE3 (by decide +kernel), cw 0x3f83b2ab6fba4e77 qE4 (by decide +kernel),
    cw 0x3f55d87fe78a6731 qE5 (by decide +kernel), cw 0x3f2430912f86c787 qE6 (by decide +kernel),
    cw 0x3eeffcbfc588b0c7 qE7 (by decide +kernel)]
  simp only [ddG]
  ring

private def aT : SL.AV := ⟨2 ^ 203, 0, 0, 0, 1074⟩
private def aH : SL.AV := ⟨2 ^ 257, 2 ^ 256, 0, 0, 52⟩
private def aA : SL.AV := ⟨2 ^ 256, 2 ^ 256, 0, 1, 1074⟩
private def aB : SL.AV := ⟨2 ^ 215, 0, 0, 0, 1074⟩
private def aW : SL.AV := ⟨2 ^ 256, 0, 0, 0, 1074⟩
private def cfg : SL.Cfg := ⟨2 ^ 247, 140⟩

private theorem k0 : SL.chk cfg ddOpsE1 [aT, aH, aA, aB, aW] 0 0 (2 ^ 226) 0 (2 ^ 176) = true := by
  decide +kernel
private theorem k7 : SL.chk cfg ddOpsE1 [aT, aH, aA, aB, aW] 7 0 (2 ^ 258) (99 * 2 ^ 256 / 100) 0 =
    true := by decide +kernel
private theorem k26 : SL.chk cfg ddOpsE1 [aT, aH, aA, aB, aW] 26 2 (2 ^ 204) 0 0 = true := by
  decide +kernel
private theorem k17 : SL.chk cfg ddOpsE1 [aT, aH, aA, aB, aW] 17 0 (2 ^ 252) 0 (2 ^ 200) = true := by
  decide +kernel
private theorem k10 : SL.chk cfg ddOpsE1 [aT, aH, aA, aB, aW] 10 1 (2 ^ 234) 0 (2 ^ 200) = true := by
  decide +kernel

/-- The real-number part: from the ideal to `τ·2^a·2^b`. -/
private theorem real {h t a b τ A L l A26 A17 A10 : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 1995 / 1000)
    (ht : |t| ≤ 1 / 2 ^ 53) (hτ : |h * (1 + t) - τ| ≤ h * (1 + t) / 2 ^ 90) (ha : |a| ≤ 1 / 512)
    (hb : |b| ≤ 1 / 2 ^ 41)
    (I : A + L = h * (1 + t) * (1 + ddG a - A26 * (qEl + a * A17)) - h * t * A10 + A * (b * qLh))
    (hL : |L| ≤ 1 / 2 ^ 30) (hl : |l - L| ≤ 1 / 2 ^ 80) (h26 : |A26| ≤ 1 / 2 ^ 52 * |a| ^ 2)
    (h17 : |A17| ≤ 1 / 16) (h10 : |A10| ≤ 1 / 2 ^ 22 * |a|) (hA : |A| ≤ 4) :
    |A + l - τ * ((2 : ℝ) ^ a * (2 : ℝ) ^ b)| ≤ 1 / 2 ^ 71 := by
  have hG := ddG_spec ha
  have hB := ddB_spec hb
  have gb := Mathri.Real.ln2_mem
  have qb : (0 : ℝ) ≤ qLh ∧ (qLh : ℝ) ≤ 7 / 10 := by unfold qLh; push_cast; constructor <;> norm_num
  have ht' := abs_le.1 ht
  set M := h * (1 + t) with hM
  have M1 : 99 / 100 ≤ M := by nlinarith only [h1, ht'.1]
  have M2 : M ≤ 2 := by nlinarith only [h1, h2, ht'.2]
  have hM' : |M| ≤ 2 := by rw [abs_of_nonneg (by linarith only [M1])]; exact M2
  set S := (2 : ℝ) ^ a with hS
  -- `1 + G` and `2^a`
  have a2 : |a| ^ 2 ≤ (1 / 512) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have g1 : |A26 * (qEl + a * A17)| ≤ 1 / 2 ^ 70 * (1 / 2 ^ 12) := by
    refine pm (h26.trans (by linarith only [a2])) ?_
    have q : |(qEl : ℝ)| ≤ 1 / 2 ^ 50 := by
      unfold qEl; push_cast; rw [abs_le]; constructor <;> norm_num
    have := abs_add_le (qEl : ℝ) (a * A17)
    linarith only [this, q, pm ha h17]
  have S1 : |1 + ddG a - A26 * (qEl + a * A17) - S| ≤ 1 / 2 ^ 81 := by
    have := abs_sub (ddG a - (S - 1)) (A26 * (qEl + a * A17))
    rw [show ddG a - (S - 1) - A26 * (qEl + a * A17) =
      1 + ddG a - A26 * (qEl + a * A17) - S by ring] at this
    linarith only [this, hG, g1]
  have g2 : |h * t * A10| ≤ 2 * (1 / 2 ^ 53) * (1 / 2 ^ 31) :=
    pm (pm (by rw [abs_of_nonneg (by linarith only [h1])]; linarith only [h2]) ht)
      (h10.trans (by linarith only [ha]))
  -- `S ≤ 2`
  have S2 : 0 < S ∧ S ≤ 2 := by
    refine ⟨Mathri.Real.two_rpow_pos a, ?_⟩
    have := Mathri.Real.two_rpow_le (x := a) (y := 1) (by linarith only [(abs_le.1 ha).2])
    rwa [Real.rpow_one] at this
  have S2' : |S| ≤ 2 := by rw [abs_of_pos S2.1]; exact S2.2
  -- `A` against `M·S`
  have g3 := pm hM' S1
  have hbq : |b * qLh| ≤ 1 / 2 ^ 41 * (7 / 10) := pm hb (by rw [abs_of_nonneg qb.1]; exact qb.2)
  have g4 := pm hA hbq
  have eA : |A - M * S| ≤ 1 / 2 ^ 30 + 1 / 2 ^ 38 := by
    have e : A - M * S = M * (1 + ddG a - A26 * (qEl + a * A17) - S) - h * t * A10 + A * (b * qLh) - L := by
      linear_combination I
    rw [e]
    have b1 := abs_sub (M * (1 + ddG a - A26 * (qEl + a * A17) - S) - h * t * A10 + A * (b * qLh)) L
    have b2 := abs_add_le (M * (1 + ddG a - A26 * (qEl + a * A17) - S) - h * t * A10) (A * (b * qLh))
    have b3 := abs_sub (M * (1 + ddG a - A26 * (qEl + a * A17) - S)) (h * t * A10)
    linarith only [b1, b2, b3, g2, g3, g4, hL]
  have g5 := pm eA hbq
  -- `2^b` and `τ`
  have g6 := pm (pm hM' S2') hB
  have B2 : |(2 : ℝ) ^ b| ≤ 2 := by
    have := abs_le_of_sub hB
    have h3 := abs_add_le 1 (b * (qLh : ℝ)); rw [abs_one] at h3
    linarith only [this, h3, hbq]
  have hτ' : |M - τ| ≤ 1 / 2 ^ 89 := hτ.trans (by linarith only [M2])
  have g7 := pm hτ' (pm S2' B2)
  have e : A + l - τ * (S * (2 : ℝ) ^ b) =
      (l - L) + M * (1 + ddG a - A26 * (qEl + a * A17) - S) - h * t * A10 + (A - M * S) * (b * qLh) -
        M * S * ((2 : ℝ) ^ b - (1 + b * qLh)) + (M - τ) * (S * (2 : ℝ) ^ b) := by
    linear_combination I
  rw [e]
  generalize M * (1 + ddG a - A26 * (qEl + a * A17) - S) = y1 at *
  generalize h * t * A10 = y2 at *
  generalize (A - M * S) * (b * qLh) = y3 at *
  generalize M * S * ((2 : ℝ) ^ b - (1 + b * qLh)) = y4 at *
  generalize (M - τ) * (S * (2 : ℝ) ^ b) = y5 at *
  generalize l - L = y0 at *
  clear e eA I
  rw [abs_le] at hl g3 g2 g5 g6 g7 ⊢
  constructor <;> linarith only [hl.1, hl.2, g3.1, g3.2, g2.1, g2.2, g5.1, g5.2, g6.1, g6.2, g7.1, g7.2]

/-- **The kernel.** -/
theorem ddExp_err {t h a b w : Binary64} (ft : Fin64 t) (fh : Fin64 h) (fa : Fin64 a) (fb : Fin64 b)
    (fw : Fin64 w) (h1 : 1 ≤ val h) (h2 : val h ≤ 1995 / 1000) (ht : |val t| ≤ 1 / 2 ^ 53) {τ : ℝ}
    (hτ : |val h * (1 + val t) - τ| ≤ val h * (1 + val t) / 2 ^ 90) (ha : |val a| ≤ 1 / 512)
    (ha0 : val a = 0 ∨ 1 / 2 ^ 140 ≤ |val a|) (hb : |val b| ≤ 1 / 2 ^ 41) (hw : |val w| ≤ 1)
    {hi l : Binary64} (dh : (SL.run ddOpsE1 [t, h, a, b, w]).getD 7 (SL.word 0) = hi)
    (dl : (SL.run ddOpsE1 [t, h, a, b, w]).getD 0 (SL.word 0) = l) :
    Fin64 hi ∧ Fin64 l ∧ 98 / 100 ≤ val hi ∧ val hi ≤ 4 ∧ |val l| ≤ 1 / 2 ^ 29 ∧
      |val hi + val l - τ * ((2 : ℝ) ^ val a * (2 : ℝ) ^ val b)| ≤ 1 / 2 ^ 71 := by
  have hr0 := abs_nonneg (val a)
  have ok : cfg.Ok |val a| := by
    refine ⟨hr0, ha.trans (by norm_num), ?_, ?_⟩
    · rw [SL.S_eq]; unfold cfg; push_cast
      calc |val a| * 2 ^ 256 ≤ 1 / 512 * 2 ^ 256 := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = 2 ^ 247 := by norm_num
        _ ≤ _ := le_of_eq (by norm_num)
    · rcases ha0 with h | h
      · left; rw [h, abs_zero]
      · right; unfold cfg
        rw [div_le_iff₀ (by positivity)] at h; exact h
  have hh : |val h| = val h := abs_of_nonneg (by linarith only [h1])
  have G : SL.Goods |val a| [aT, aH, aA, aB, aW] [t, h, a, b, w] [val t, val h, val a, val b, val w] := by
    refine ⟨SL.good_exact ft (by push_cast; rw [pow_zero]; exact ht.trans (by norm_num)) (by simp) hr0
        (by norm_num),
      SL.good_exact fh (by push_cast; rw [pow_zero, hh]; exact h2.trans (by norm_num))
        (by push_cast; rw [pow_zero, hh]; norm_num; exact h1) hr0 (fun _ => ?_),
      SL.good_exact fa (by push_cast; norm_num) (by push_cast; norm_num) hr0 (by norm_num),
      SL.good_exact fb (by push_cast; rw [pow_zero]; exact hb.trans (by norm_num)) (by simp) hr0
        (by norm_num),
      SL.good_exact fw (by push_cast; rw [pow_zero]; exact hw.trans (by norm_num)) (by simp) hr0
        (by norm_num), trivial⟩
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fh) 0 (by rw [zpow_zero, hh]; exact h1)
    refine ⟨m, ?_⟩
    rw [hm, show (0 : ℤ) - 52 = -52 by norm_num, mul_assoc,
      show (2 : ℝ) ^ (-52 : ℤ) * 2 ^ 52 = 1 by norm_num, mul_one]
  obtain ⟨fl, l1, -, l3⟩ := SL.chk_spec ok G k0
  obtain ⟨fi, i1, i2, i3⟩ := SL.chk_spec ok G k7
  obtain ⟨-, m26, -, -⟩ := SL.chk_spec ok G k26
  obtain ⟨-, m17, -, -⟩ := SL.chk_spec ok G k17
  obtain ⟨-, m10, -, -⟩ := SL.chk_spec ok G k10
  have I := ideal [t, h, a, b, w] (val t) (val h) (val a) (val b) (val w)
  rw [dl] at fl l3
  rw [dh] at fi i3
  generalize (SL.irun ddOpsE1 [t, h, a, b, w] [val t, val h, val a, val b, val w]).getD 7 0 = A at *
  generalize (SL.irun ddOpsE1 [t, h, a, b, w] [val t, val h, val a, val b, val w]).getD 0 0 = L at *
  generalize (SL.irun ddOpsE1 [t, h, a, b, w] [val t, val h, val a, val b, val w]).getD 26 0 = A26 at *
  generalize (SL.irun ddOpsE1 [t, h, a, b, w] [val t, val h, val a, val b, val w]).getD 17 0 = A17 at *
  generalize (SL.irun ddOpsE1 [t, h, a, b, w] [val t, val h, val a, val b, val w]).getD 10 0 = A10 at *
  simp only [pow_zero, pow_one, mul_one, Nat.cast_zero, zero_div] at l1 l3 i1 i2 i3 m17 m10
  have eA : val hi = A := by
    have := abs_nonpos_iff.1 i3; linarith only [this]
  have l1' : |L| ≤ 1 / 2 ^ 30 := l1.trans (by norm_num)
  have l3' : |val l - L| ≤ 1 / 2 ^ 80 := l3.trans (by norm_num)
  have i1' : |A| ≤ 4 := i1.trans (by norm_num)
  have i2' : 98 / 100 ≤ |A| := le_trans (by norm_num) i2
  have R := real h1 h2 ht hτ ha hb I l1' l3'
    (m26.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))
    (m17.trans (by norm_num)) (m10.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)) i1'
  have bl := abs_le_of_sub l3'
  have bl' : |val l| ≤ 1 / 2 ^ 29 := by linarith only [bl, l1']
  have ht' := abs_le.1 ht
  have M0 : 0 < val h * (1 + val t) := mul_pos (by linarith only [h1]) (by linarith only [ht'.1])
  have τ0 : 0 < τ := by have := (abs_le.1 hτ).2; linarith only [this, M0]
  have V0 := mul_pos τ0 (mul_pos (Mathri.Real.two_rpow_pos (val a)) (Mathri.Real.two_rpow_pos (val b)))
  have A0 : 0 < A := by
    by_contra hc
    rw [abs_of_nonpos (not_lt.1 hc)] at i2'
    linarith only [(abs_le.1 R).1, V0, (abs_le.1 bl').2, i2']
  rw [abs_of_pos A0] at i1' i2'
  rw [eA]
  exact ⟨fi, fl, i2', i1', bl', R⟩

end Mathri.Pow.F64.Dd
