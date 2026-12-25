/-
A pair over a binary64, without FMA, rounded once (`dqPair`):

    q = h/d;  p = q·d;  e = q·d - p (Dekker's product, exact)
    r = ((h - p) - e) + l;  q + r/d

For `h + l ≈ S`, `2^-64 ≤ |S| ≤ 2^40` and `2^-240 ≤ d ≤ 2^400` the sum before its rounding is within
`2^-55` relatively of `S/d` (`dqPair_wide`). Where `S/d` leaves this range, `d` is scaled first and the
rounded quotient after (`scale_spec`): the result is still within an ulp, underflow included.
-/
module

public import Mathri.F64.TwoProd
public import Mathri.F64.EFT
import Mathri.F64.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinc

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `(h + l)/d` as `(q, c)`. -/
def dqPairT (h l d : Binary64) : Binary64 × Binary64 :=
  let q := h / d
  let p := q * d
  (q, (((h - p) - dkP q d p) + l) / d)

/-- `(h + l)/d`, rounded once. -/
def dqPair (h l d : Binary64) : Binary64 := (dqPairT h l d).1 + (dqPairT h l d).2

/-- `dqPair` in the context `[l, h, d, …]`. -/
def dqPairIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [q, l, h, d]
  .let_ "q" (.div64 (v# 1) (v# 2))
  -- [p, q, l, h, d]
  (.let_ "p" (.mul64 (v# 0) (v# 3))
    (.add64 (v# 1) (.div64 (.add64 (.sub64 (.sub64 (v# 3) (v# 0)) (dkPCall (v# 1) (v# 4) (v# 0)))
      (v# 2)) (v# 4))))

theorem dqPairIR_eval {Γ : List Ty} (h l d : Binary64) (ρ : Env Γ) :
    (dqPairIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons h (.cons d ρ))) =
      dqPair h l d := by
  simp only [dqPairIR, Exp.evalP, Env.get, dkPCall_eval]
  rfl

/-- One rounding, with `β = 2^-1000`. -/
theorem rnQ (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 := by
  have h := roundAt_err z
  have h1 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  have h2 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold u η at h
  rw [h1] at h
  linarith only [h, h2]

/-- The errors, on reals, `s = |S|`: `Q ≈ H/D`, `P ≈ Q·D`, `R1 ≈ H - P`, `R2 ≈ R1 - (Q·D - P)`,
`R ≈ R2 + L`, `C ≈ R/D`. -/
theorem dq_real {S H L D Q P R1 R2 R C β : ℝ} (hS : 1 / 2 ^ 64 ≤ |S|) (hD0 : 0 < D)
    (hD1 : D ≤ 2 ^ 400) (hβ : β ≤ 1 / 2 ^ 1000)
    (h1 : |H + L - S| ≤ 9 / 2 ^ 59 * |S|) (h2 : |L| ≤ 1 / 2 ^ 8 * |S|)
    (hQ : |Q - H / D| ≤ 1 / 2 ^ 53 * |H / D| + β) (hP : |P - Q * D| ≤ 1 / 2 ^ 53 * |Q * D| + β)
    (hR1 : |R1 - (H - P)| ≤ 1 / 2 ^ 53 * |H - P| + β)
    (hR2 : |R2 - (R1 - (Q * D - P))| ≤ 1 / 2 ^ 53 * |R1 - (Q * D - P)| + β)
    (hR : |R - (R2 + L)| ≤ 1 / 2 ^ 53 * |R2 + L| + β)
    (hC : |C - R / D| ≤ 1 / 2 ^ 53 * |R / D| + β) :
    |Q + C - S / D| ≤ 1 / 2 ^ 55 * |S / D| := by
  set s := |S| with hs
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) hS
  -- `β` and `β·D` against `s`
  have hβD : β * D ≤ 1 / 2 ^ 500 * s := by
    have k1 : β * D ≤ 1 / 2 ^ 1000 * 2 ^ 400 := by gcongr
    have k2 : (1 : ℝ) / 2 ^ 1000 * 2 ^ 400 = 1 / 2 ^ 500 * (1 / 2 ^ 100) := by
      rw [show (2 : ℝ) ^ 1000 = 2 ^ 500 * 2 ^ 100 * 2 ^ 400 by rw [← pow_add, ← pow_add]]
      field_simp
    have k3 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 64 := by norm_num
    have k4 : (1 : ℝ) / 2 ^ 500 * (1 / 2 ^ 100) ≤ 1 / 2 ^ 500 * s := by gcongr; exact k3.trans hS
    linarith only [k1, k2, k4]
  have hβs : β ≤ 1 / 2 ^ 500 * s := by
    have k1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * (1 / 2 ^ 64) := by
      rw [div_mul_div_comm, one_mul, ← pow_add]
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have k4 : (1 : ℝ) / 2 ^ 500 * (1 / 2 ^ 64) ≤ 1 / 2 ^ 500 * s := by gcongr
    linarith only [hβ, k1, k4]
  have t500 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 120 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have ts : (1 : ℝ) / 2 ^ 500 * s ≤ 1 / 2 ^ 120 * s := by gcongr
  replace hβD := hβD.trans ts
  replace hβs := hβs.trans ts
  have bH : |H| ≤ 9 / 8 * s := by
    have e : H = (H + L - S) + S - L := by ring
    have k1 := abs_sub (H + L - S + S) L
    have k2 := abs_add_le (H + L - S) S
    rw [← e] at k1
    linarith only [k1, k2, h1, h2, s0]
  -- `Q·D` against `H`
  have aD : |D| = D := abs_of_pos hD0
  have dQ : |Q * D - H| ≤ 1 / 2 ^ 52 * s := by
    have e : Q * D - H = (Q - H / D) * D := by field_simp
    have k1 : |Q - H / D| * D ≤ (1 / 2 ^ 53 * |H / D| + β) * D := by gcongr
    have k2 : (1 / 2 ^ 53 * |H / D| + β) * D = 1 / 2 ^ 53 * |H| + β * D := by
      rw [abs_div, aD]; field_simp
    rw [e, abs_mul, aD]
    linarith only [k1, k2, bH, hβD, s0]
  have bQD : |Q * D| ≤ 5 / 4 * s := by
    have := abs_sub_abs_le_abs_sub (Q * D) H; linarith only [this, dQ, bH, s0]
  have dP : |P - Q * D| ≤ 1 / 2 ^ 52 * s := by linarith only [hP, bQD, hβs, s0]
  have bHP : |H - P| ≤ 1 / 2 ^ 51 * s := by
    have := abs_add_le (H - Q * D) (Q * D - P)
    rw [show H - Q * D + (Q * D - P) = H - P by ring, abs_sub_comm H (Q * D),
      abs_sub_comm (Q * D) P] at this
    linarith only [this, dQ, dP]
  have dR1 : |R1 - (H - P)| ≤ 1 / 2 ^ 100 * s := by linarith only [hR1, bHP, hβs, s0]
  have bR12 : |R1 - (Q * D - P)| ≤ 1 / 2 ^ 50 * s := by
    have k1 := abs_add_le (R1 - (H - P)) (H - Q * D)
    rw [show R1 - (H - P) + (H - Q * D) = R1 - (Q * D - P) by ring, abs_sub_comm H] at k1
    linarith only [k1, dR1, dQ, s0]
  have dR2 : |R2 - (R1 - (Q * D - P))| ≤ 1 / 2 ^ 100 * s := by linarith only [hR2, bR12, hβs, s0]
  -- `R2 + L` against `S - Q·D`
  have dRL : |R2 + L - (S - Q * D)| ≤ 10 / 2 ^ 59 * s := by
    have e : R2 + L - (S - Q * D) = (R2 - (R1 - (Q * D - P))) + ((R1 - (H - P)) + (H + L - S)) := by
      ring
    have k1 := abs_add_le (R2 - (R1 - (Q * D - P))) ((R1 - (H - P)) + (H + L - S))
    have k2 := abs_add_le (R1 - (H - P)) (H + L - S)
    rw [e]; linarith only [k1, k2, dR1, dR2, h1, s0]
  have bRL : |R2 + L| ≤ 1 / 2 ^ 7 * s := by
    have k1 := abs_add_le R2 L
    have k2 := abs_sub_abs_le_abs_sub R2 (R1 - (Q * D - P))
    linarith only [k1, k2, dR2, bR12, h2, s0]
  have dR : |R - (R2 + L)| ≤ 3 / 2 ^ 61 * s := by linarith only [hR, bRL, hβs, s0]
  have bR : |R| ≤ 1 / 2 ^ 6 * s := by
    have := abs_sub_abs_le_abs_sub R (R2 + L); linarith only [this, dR, bRL, s0]
  have dC : |C * D - R| ≤ 1 / 2 ^ 58 * s := by
    have e : C * D - R = (C - R / D) * D := by field_simp
    have k1 : |C - R / D| * D ≤ (1 / 2 ^ 53 * |R / D| + β) * D := by gcongr
    have k2 : (1 / 2 ^ 53 * |R / D| + β) * D = 1 / 2 ^ 53 * |R| + β * D := by
      rw [abs_div, aD]; field_simp
    rw [e, abs_mul, aD]
    linarith only [k1, k2, bR, hβD, s0]
  have key : |(Q + C) * D - S| ≤ 1 / 2 ^ 55 * s := by
    have e : (Q + C) * D - S = (C * D - R) + ((R - (R2 + L)) + (R2 + L - (S - Q * D))) := by ring
    have k1 := abs_add_le (C * D - R) ((R - (R2 + L)) + (R2 + L - (S - Q * D)))
    have k2 := abs_add_le (R - (R2 + L)) (R2 + L - (S - Q * D))
    rw [e]; linarith only [k1, k2, dC, dR, dRL, s0]
  have e : Q + C - S / D = ((Q + C) * D - S) / D := by field_simp
  rw [e, abs_div, abs_div, aD, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right key hD0.le

/-- `2^300` is far from overflow. -/
theorem mid_big {z : ℝ} (h : |z| ≤ 2 ^ 700) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num))

set_option maxHeartbeats 800000 in
/-- **`(h + l)/d` against `S/d`**, before its one rounding: `val` of it is `RN(z)`. -/
theorem dqPair_wide {h l d : Binary64} {S : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fd : Fin64 d)
    (hS : 1 / 2 ^ 64 ≤ |S|) (hS1 : |S| ≤ 2 ^ 40) (h1 : |val h + val l - S| ≤ 9 / 2 ^ 59 * |S|)
    (h2 : |val l| ≤ 1 / 2 ^ 8 * |S|) (hd0 : 1 / 2 ^ 240 ≤ val d) (hd1 : val d ≤ 2 ^ 400) :
    Fin64 (dqPair h l d) ∧ ∃ z : ℝ, val (dqPair h l d) = Model.roundAt fmt z ∧
      |z - S / val d| ≤ 1 / 2 ^ 55 * |S / val d| := by
  have d0 : 0 < val d := lt_of_lt_of_le (by positivity) hd0
  have ad : |val d| = val d := abs_of_pos d0
  have b1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have rb : ∀ z B : ℝ, |z| ≤ B → 1 ≤ B → |Model.roundAt fmt z| ≤ 4 * B := fun z B hz hB => by
    have k1 := rnQ z
    have k2 := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
    have k3 := abs_nonneg z
    linarith only [k1, k2, k3, hz, hB, b1]
  have bH : |val h| ≤ 2 ^ 41 := by
    have k1 := abs_sub (val h + val l - S + S) (val l)
    have k2 := abs_add_le (val h + val l - S) S
    rw [show val h + val l - S + S - val l = val h by ring] at k1
    linarith only [k1, k2, h1, h2, hS1]
  have bH0 : 1 / 2 ^ 65 ≤ |val h| := by
    have k1 := abs_sub_abs_le_abs_sub S (S - val h)
    rw [show S - (S - val h) = val h by ring] at k1
    have k2 := abs_add_le (val h + val l - S) (-val l)
    rw [show val h + val l - S + -val l = -(S - val h) by ring, abs_neg, abs_neg] at k2
    linarith only [k1, k2, h1, h2, hS]
  have bL : |val l| ≤ 2 ^ 32 := by linarith only [h2, hS1]
  -- a quotient by `d`
  have qb : ∀ x B : ℝ, |x| ≤ B → 0 ≤ B → |x / val d| ≤ B * 2 ^ 240 := fun x B hx hB => by
    rw [abs_div, ad, div_le_iff₀ d0]
    have : B * 1 ≤ B * (2 ^ 240 * val d) := by
      apply mul_le_mul_of_nonneg_left _ hB
      calc (1 : ℝ) = 2 ^ 240 * (1 / 2 ^ 240) := by field_simp
        _ ≤ 2 ^ 240 * val d := by gcongr
    linarith only [this, hx]
  -- `q`
  have bq := qb _ _ bH (by positivity)
  have fq : Fin64 (h / d) := div_fin fh fd d0.ne' (mid_big (bq.trans (by norm_num)))
  have eq := div_val fd fq
  have bq' := rb _ _ bq (by norm_num)
  rw [← eq] at bq'
  have bq0 : 1 / 2 ^ 466 ≤ |val (h / d)| := by
    have k0 : 1 / 2 ^ 465 ≤ |val h / val d| := by
      rw [abs_div, ad, le_div_iff₀ d0]
      calc 1 / 2 ^ 465 * val d ≤ 1 / 2 ^ 465 * 2 ^ 400 := by gcongr
        _ = 1 / 2 ^ 65 := by norm_num
        _ ≤ |val h| := bH0
    have k1 := rnQ (val h / val d)
    have k2 := abs_sub_abs_le_abs_sub (val h / val d) (val (h / d))
    rw [abs_sub_comm, eq] at k2
    rw [eq]
    have k3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 * (1 / 2 ^ 465) := by
      rw [show (1 : ℝ) / 4 * (1 / 2 ^ 465) = 1 / 2 ^ 467 by norm_num]
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have k4 : (1 : ℝ) / 2 ^ 466 = 1 / 2 * (1 / 2 ^ 465) := by norm_num
    rw [k4]
    linarith only [k0, k1, k2, k3]
  unfold dqPair dqPairT
  dsimp only
  set q := h / d
  -- `p`, `e`
  have zz : ∀ n : ℕ, n ≤ 484 → (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ n := fun n hn => by
    rw [show (1 : ℝ) / 2 ^ n = 2 ^ (-(n : ℤ)) by rw [zpow_neg, one_div, zpow_natCast]]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have z500 : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 := by norm_cast
  have z1000 : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 := by norm_cast
  have bQD : |val q * val d| ≤ 2 ^ 43 := by
    have k1 := rnQ (val h / val d)
    rw [← eq] at k1
    have e : val q * val d = (val q - val h / val d) * val d + val h := by field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, ad]
    have k2 : |val q - val h / val d| * val d ≤ (1 / 2 ^ 53 * |val h / val d| + 1 / 2 ^ 1000) * val d := by
      gcongr
    have k3 : (1 / 2 ^ 53 * |val h / val d| + 1 / 2 ^ 1000) * val d =
        1 / 2 ^ 53 * |val h| + 1 / 2 ^ 1000 * val d := by rw [abs_div, ad]; field_simp
    have k4 : (1 : ℝ) / 2 ^ 1000 * val d ≤ 1 := by
      calc (1 : ℝ) / 2 ^ 1000 * val d ≤ 1 / 2 ^ 1000 * 2 ^ 1000 := by
            gcongr; exact hd1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
        _ = 1 := by field_simp
    norm_num at bH ⊢
    linarith only [k2, k3, k4, bH]
  obtain ⟨fp, fe, ee⟩ := dkP_spec fq fd ((zz 466 (by norm_num)).trans bq0)
    (by rw [z500]; exact bq'.trans (by norm_num)) (by rw [ad]; exact (zz 240 (by norm_num)).trans hd0)
    (by rw [ad, z500]; exact hd1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [z1000]; exact bQD.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have ep := mul_val fp
  have bp := rb _ _ bQD (by norm_num)
  rw [← ep] at bp
  have be : |val (dkP q d (q * d))| ≤ 2 ^ 46 := by
    rw [ee]; have := abs_sub (val q * val d) (val (q * d)); norm_num at this bQD bp ⊢
    linarith only [this, bQD, bp]
  have b2 : |val h - val (q * d)| ≤ 2 ^ 46 := by
    have := abs_sub (val h) (val (q * d)); norm_num at this bH bp ⊢; linarith only [this, bH, bp]
  have f2 : Fin64 (h - q * d) := sub_fin fh fp (mid_big (b2.trans (by norm_num)))
  have e2 := sub_val f2
  have b2' := rb _ _ b2 (by norm_num)
  rw [← e2] at b2'
  have b3 : |val (h - q * d) - val (dkP q d (q * d))| ≤ 2 ^ 49 := by
    have := abs_sub (val (h - q * d)) (val (dkP q d (q * d)))
    norm_num at this b2' be ⊢; linarith only [this, b2', be]
  have f3 : Fin64 (h - q * d - dkP q d (q * d)) := sub_fin f2 fe (mid_big (b3.trans (by norm_num)))
  have e3 := sub_val f3
  have b3' := rb _ _ b3 (by norm_num)
  rw [← e3] at b3'
  have b4 : |val (h - q * d - dkP q d (q * d)) + val l| ≤ 2 ^ 52 := by
    have := abs_add_le (val (h - q * d - dkP q d (q * d))) (val l)
    norm_num at this b3' ⊢; linarith only [this, b3', bL]
  have f4 : Fin64 (h - q * d - dkP q d (q * d) + l) := add_fin f3 fl (mid_big (b4.trans (by norm_num)))
  have e4 := add_val f4
  have b4' := rb _ _ b4 (by norm_num)
  rw [← e4] at b4'
  have b5 := qb _ _ b4' (by positivity)
  have f5 : Fin64 ((h - q * d - dkP q d (q * d) + l) / d) :=
    div_fin f4 fd d0.ne' (mid_big (b5.trans (by norm_num)))
  have e5 := div_val fd f5
  have b5' := rb _ _ b5 (by norm_num)
  rw [← e5] at b5'
  have f6 : Fin64 (q + (h - q * d - dkP q d (q * d) + l) / d) := add_fin fq f5 (mid_big (by
    have := abs_add_le (val q) (val ((h - q * d - dkP q d (q * d) + l) / d))
    refine this.trans ((add_le_add bq' b5').trans (by norm_num))))
  refine ⟨f6, _, add_val f6, ?_⟩
  exact dq_real (β := 1 / 2 ^ 1000) (P := val (q * d)) (R1 := val (h - q * d))
    (R2 := val (h - q * d - dkP q d (q * d))) (R := val (h - q * d - dkP q d (q * d) + l))
    (C := val ((h - q * d - dkP q d (q * d) + l) / d)) hS d0 hd1 le_rfl h1 h2 (by rw [eq]; exact rnQ _)
    (by rw [ep]; exact rnQ _) (by rw [e2]; exact rnQ _) (by rw [e3, ee]; exact rnQ _)
    (by rw [e4]; exact rnQ _) (by rw [e5]; exact rnQ _)

/-- `dqPair_wide` for `|S| ≤ 2^10` and a more accurate pair. -/
theorem dqPair_spec {h l d : Binary64} {S : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fd : Fin64 d)
    (hS : 1 / 2 ^ 64 ≤ |S|) (hS1 : |S| ≤ 2 ^ 10) (h1 : |val h + val l - S| ≤ 1 / 2 ^ 57 * |S|)
    (h2 : |val l| ≤ 1 / 2 ^ 9 * |S|) (hd0 : 1 / 2 ^ 240 ≤ val d) (hd1 : val d ≤ 2 ^ 400) :
    Fin64 (dqPair h l d) ∧ ∃ z : ℝ, val (dqPair h l d) = Model.roundAt fmt z ∧
      |z - S / val d| ≤ 1 / 2 ^ 55 * |S / val d| :=
  have s0 := abs_nonneg S
  dqPair_wide fh fl fd hS (by linarith only [hS1]) (by linarith only [h1, s0])
    (by linarith only [h2, s0]) hd0 hd1

/-! ## The scaled quotient -/

/-- Rounding below `2^(K+53)` is within `2^(K-1)`, `K ≥ -1074`. -/
theorem round_fix {z : ℝ} {K : ℤ} (hK : -1074 ≤ K) (h : |z| ≤ 2 ^ (K + 53)) :
    |Model.roundAt fmt z - z| ≤ 2 ^ (K - 1) := by
  have hg := two_zpow_pos K
  have e53 : (2 : ℝ) ^ (K + 53) = 2 ^ 53 * 2 ^ K := by
    rw [zpow_add₀ (by norm_num), mul_comm]; norm_cast
  set n := round (z / 2 ^ K) with hn
  have hr := abs_sub_round (z / 2 ^ K)
  rw [← hn] at hr
  have hz : |z / 2 ^ K| ≤ 2 ^ 53 := by
    rw [abs_div, abs_of_pos hg, div_le_iff₀ hg, ← e53]; exact h
  have hnb : |n| ≤ 2 ^ 53 := by
    have h1 : |(n : ℝ)| < 2 ^ 53 + 1 := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) (z / 2 ^ K)
      rw [abs_sub_comm] at this
      linarith only [this, hr, hz]
    have h2 : |n| < 2 ^ 53 + 1 := by exact_mod_cast h1
    omega
  refine (round_nearest (onGrid_of_int_le n K hnb hK) z).trans ?_
  have e : (n : ℝ) * 2 ^ K - z = -((z / 2 ^ K - n) * 2 ^ K) := by field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos hg, zpow_sub_one₀ (by norm_num)]
  have := mul_le_mul_of_nonneg_right hr hg.le
  linarith only [this]

/-- **The scaling back**: `RN(RN(z)·2^-640)` is within an ulp of `V·2^-640` for `z` within `2^-55`
relatively of `V`, underflow included. -/
theorem scale_spec {z V : ℝ} (hV0 : V ≠ 0) (h : |z - V| ≤ 1 / 2 ^ 55 * |V|) :
    |Model.roundAt fmt (Model.roundAt fmt z * 2 ^ (-640 : ℤ)) - V * 2 ^ (-640 : ℤ)| ≤
      ulp (V * 2 ^ (-640 : ℤ)) := by
  have hκ := two_zpow_pos (-640)
  rcases le_or_gt |z| (2 ^ (-382 : ℤ)) with hz | hz
  · -- into the subnormals
    have r1 := round_fix (K := -435) (by norm_num) (by norm_num at hz ⊢; exact hz)
    have hm := ulp64_ge_min (V * 2 ^ (-640 : ℤ))
    have hzg : |Model.roundAt fmt z| ≤ 2 ^ (-382 : ℤ) := by
      have g : OnGrid ((2 : ℝ) ^ (-382 : ℤ)) := by
        have := onGrid_of_int 1 (-382) (by norm_num) (by norm_num)
        rwa [Int.cast_one, one_mul] at this
      have g' := onGrid_neg g
      obtain ⟨l1, l2⟩ := abs_le.1 hz
      rw [abs_le]
      constructor
      · have := Model.roundAt_mono fmt l1; rwa [roundAt_of_onGrid g'] at this
      · have := Model.roundAt_mono fmt l2; rwa [roundAt_of_onGrid g] at this
    have r2 := round_fix (z := Model.roundAt fmt z * 2 ^ (-640 : ℤ)) (K := -1074) (by norm_num) (by
      rw [abs_mul, abs_of_pos hκ, show (-1074 + 53 : ℤ) = -381 + -640 by norm_num,
        zpow_add₀ (by norm_num)]
      gcongr
      exact hzg.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have r3 : |z - V| ≤ 2 ^ (-436 : ℤ) := by
      have k1 := abs_sub_abs_le_abs_sub V z
      rw [abs_sub_comm] at k1
      have k2 := abs_nonneg V
      have k3 : (2 : ℝ) ^ (-436 : ℤ) = 1 / 2 ^ 54 * 2 ^ (-382 : ℤ) := by
        rw [show (-436 : ℤ) = -54 + -382 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      have k4 := two_zpow_pos (-382)
      rw [k3]
      generalize (2 : ℝ) ^ (-382 : ℤ) = c at hz k4 ⊢
      linarith only [h, k1, k2, hz, k4]
    have e : Model.roundAt fmt (Model.roundAt fmt z * 2 ^ (-640 : ℤ)) - V * 2 ^ (-640 : ℤ) =
        (Model.roundAt fmt (Model.roundAt fmt z * 2 ^ (-640 : ℤ)) - Model.roundAt fmt z * 2 ^ (-640 : ℤ)) +
          ((Model.roundAt fmt z - z) + (z - V)) * 2 ^ (-640 : ℤ) := by ring
    have k1 := abs_add_le (Model.roundAt fmt z - z) (z - V)
    have k2 : |((Model.roundAt fmt z - z) + (z - V)) * 2 ^ (-640 : ℤ)| ≤
        (2 ^ (-436 : ℤ) + 2 ^ (-436 : ℤ)) * 2 ^ (-640 : ℤ) := by
      rw [abs_mul, abs_of_pos hκ]
      gcongr
      refine k1.trans (add_le_add ?_ r3)
      rwa [show (-435 - 1 : ℤ) = -436 by norm_num] at r1
    have k3 : ((2 : ℝ) ^ (-436 : ℤ) + 2 ^ (-436 : ℤ)) * 2 ^ (-640 : ℤ) = 2 ^ (-1075 : ℤ) := by
      rw [← two_mul, show (-1075 : ℤ) = 1 + -436 + -640 by norm_num, zpow_add₀ (by norm_num),
        zpow_add₀ (by norm_num), zpow_one]
    have k4 : (2 : ℝ) ^ (-1075 : ℤ) + 2 ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) := by
      rw [← two_mul, show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    rw [show (-1074 - 1 : ℤ) = -1075 by norm_num] at r2
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [k3] at k2
    linarith only [r2, k2, k4, hm]
  · -- exact
    have hw : (2 : ℝ) ^ (-382 : ℤ) ≤ |Model.roundAt fmt z| := by
      have g : OnGrid ((2 : ℝ) ^ (-382 : ℤ)) := by
        have := onGrid_of_int 1 (-382) (by norm_num) (by norm_num)
        rwa [Int.cast_one, one_mul] at this
      have g' := onGrid_neg g
      rcases le_or_gt 0 z with h0 | h0
      · rw [abs_of_nonneg h0] at hz
        have := Model.roundAt_mono fmt hz.le
        rw [roundAt_of_onGrid g] at this
        exact this.trans (le_abs_self _)
      · rw [abs_of_neg h0] at hz
        have := Model.roundAt_mono fmt (show z ≤ -2 ^ (-382 : ℤ) by linarith only [hz])
        rw [roundAt_of_onGrid g'] at this
        have k := neg_abs_le (Model.roundAt fmt z)
        linarith only [this, k]
    have hex : Model.roundAt fmt (Model.roundAt fmt z * 2 ^ (-640 : ℤ)) =
        Model.roundAt fmt z * 2 ^ (-640 : ℤ) := by
      obtain ⟨m, e, hv, hm, -⟩ := onGrid_roundAt z
      rw [hv] at hw ⊢
      refine roundAt_of_onGrid ⟨m, e + -640, by rw [zpow_add₀ (by norm_num)]; ring, hm, ?_⟩
      by_contra hc
      have h1 : e ≤ -435 := by omega
      rw [abs_mul, abs_of_pos (two_zpow_pos e)] at hw
      have h3 : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
      have h4 : (2 : ℝ) ^ e ≤ 2 ^ (-435 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h1
      have h5 : |(m : ℝ)| * 2 ^ e < 2 ^ 53 * 2 ^ (-435 : ℤ) :=
        mul_lt_mul h3 h4 (two_zpow_pos e) (by positivity)
      have h6 : (2 : ℝ) ^ 53 * 2 ^ (-435 : ℤ) = 2 ^ (-382 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      rw [h6] at h5
      linarith only [hw, h5]
    rw [hex, ← sub_mul, abs_mul, abs_of_pos hκ]
    have hf : |Model.roundAt fmt z - V| ≤ ulp V := by
      refine faithful (h.trans ?_)
      have h3 := ulp_ge V
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h3
      have h4 := abs_nonneg V
      linarith only [h3, h4]
    obtain ⟨c, hc, hu, hlt, -⟩ := ulp_spec (V * 2 ^ (-640 : ℤ))
    have hV : |V| < 2 ^ (c + 693) := by
      rw [abs_mul, abs_of_pos hκ, show c + 53 = c + 693 + -640 by ring,
        zpow_add₀ (by norm_num) (c + 693)] at hlt
      exact lt_of_mul_lt_mul_right hlt hκ.le
    have hu2 := ulp_le_of_lt hV0 (by omega) hV
    rw [hu, show c = c + 693 - 53 + -640 by ring, zpow_add₀ (by norm_num) (c + 693 - 53)]
    exact mul_le_mul_of_nonneg_right (hf.trans hu2) hκ.le

end Mathri.Special.Sinc
