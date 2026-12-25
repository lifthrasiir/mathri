/-
`-2·S²` from a pair `h + l ≈ S`, without FMA, rounded once at the end (`sqPair`):

    w = -2h (exact); p = w·h; e = w·h - p (Dekker's product, exact)
    t = e + (l + l)·(w - l)
    p + t

`-2(h + l)² = w·h + 2l·(w - l)`, so that `p + t` is within `2^-55` relatively of `-2·S²` before its one
rounding, which makes it faithful (`sqPair_spec`).
-/
module

public import Mathri.F64.TwoProd
public import Mathri.F64.EFT
import Mathri.F64.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Cosm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `-2·(h + l)²` as `(p, t)`. -/
def sqPairT (h l : Binary64) : Binary64 × Binary64 :=
  let w := d64 0xc000000000000000 * h
  let p := w * h
  (p, dkP w h p + (l + l) * (w - l))

/-- `-2·(h + l)²`. -/
def sqPair (h l : Binary64) : Binary64 := (sqPairT h l).1 + (sqPairT h l).2

/-- `sqPair` in the context `[l, h, …]`. -/
def sqPairIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [w, l, h]
  .let_ "w" (.mul64 (.f64 0xc000000000000000) (v# 1))
  -- [p, w, l, h]
  (.let_ "p" (.mul64 (v# 0) (v# 2))
    (.add64 (v# 0) (.add64 (dkPCall (v# 1) (v# 3) (v# 0))
      (.mul64 (.add64 (v# 2) (v# 2)) (.sub64 (v# 1) (v# 2))))))

theorem sqPairIR_eval {Γ : List Ty} (h l : Binary64) (ρ : Env Γ) :
    (sqPairIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons h ρ)) =
      sqPair h l := by
  simp only [sqPairIR, Exp.evalP, Env.get, dkPCall_eval]
  rfl

/-- The errors, on reals: `L2 ≈ 2L`, `D ≈ W - L`, `M ≈ L2·D`, `T ≈ E + M`, for `W = -2H`,
`E = W·H - P`, `β` below everything. -/
theorem sq_real {S H L P E L2 D M T u β : ℝ} (hS : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1)
    (hu : u = 1 / 2 ^ 53) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2 ^ 300)
    (h1 : |H + L - S| ≤ 41 / 2 ^ 64 * |S|) (h2 : |L| ≤ 1 / 2 ^ 10 * |S|)
    (hE : E = -2 * H * H - P) (hP : |P - -2 * H * H| ≤ u * |-2 * H * H| + β)
    (hL2 : |L2 - (L + L)| ≤ u * |L + L| + β) (hD : |D - (-2 * H - L)| ≤ u * |-2 * H - L| + β)
    (hM : |M - L2 * D| ≤ u * |L2 * D| + β) (hT : |T - (E + M)| ≤ u * |E + M| + β) :
    |P + T - -2 * S * S| ≤ 1 / 2 ^ 55 * |-2 * S * S| := by
  set s := |S| with hs
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) hS
  have hσ : 1 / 2 ^ 122 ≤ s * s := by
    have := mul_le_mul hS hS (by positivity) s0.le
    norm_num at this ⊢; linarith only [this]
  have hsσ : s * s ≤ s := by nlinarith only [s0, hS1]
  have hβs : β ≤ 1 / 2 ^ 170 * (s * s) := by
    have : 1 / 2 ^ 170 * (1 / 2 ^ 122 : ℝ) ≤ 1 / 2 ^ 170 * (s * s) := by gcongr
    have k : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 170 * (1 / 2 ^ 122) := by norm_num
    linarith only [this, hβ, k]
  have hβs' : β ≤ 1 / 2 ^ 170 * s := hβs.trans (by gcongr)
  -- magnitudes
  have bH : |H| ≤ 1025 / 1024 * s + 1 / 2 ^ 50 * s := by
    have e : H = (H + L - S) + S - L := by ring
    rw [e]
    have k1 := abs_sub (H + L - S + S) L
    have k2 := abs_add_le (H + L - S) S
    linarith only [k1, k2, h1, h2, s0]
  have bH' : |H| ≤ 9 / 8 * s := by linarith only [bH, s0]
  have bLL : |L + L| ≤ 1 / 2 ^ 9 * s := by
    have := abs_add_le L L; linarith only [this, h2]
  have bWL : |-2 * H - L| ≤ 3 * s := by
    have k1 := abs_sub (-2 * H) L
    rw [abs_mul, abs_neg, abs_two] at k1
    linarith only [k1, bH', h2, s0]
  subst hu
  have dL : |L2 - (L + L)| ≤ 1 / 2 ^ 61 * s := by linarith only [hL2, bLL, hβs', s0]
  have dD : |D - (-2 * H - L)| ≤ 1 / 2 ^ 51 * s := by linarith only [hD, bWL, hβs', s0]
  have bL2 : |L2| ≤ 1 / 2 ^ 8 * s := by
    have := abs_sub_abs_le_abs_sub L2 (L + L); linarith only [this, dL, bLL, s0]
  have bD : |D| ≤ 4 * s := by
    have := abs_sub_abs_le_abs_sub D (-2 * H - L); linarith only [this, dD, bWL, s0]
  have bLD : |L2 * D| ≤ 1 / 2 ^ 6 * (s * s) := by
    rw [abs_mul]
    calc |L2| * |D| ≤ (1 / 2 ^ 8 * s) * (4 * s) := by gcongr
      _ = 1 / 2 ^ 6 * (s * s) := by ring
  have dM : |M - (L + L) * (-2 * H - L)| ≤ 1 / 2 ^ 57 * (s * s) := by
    have e : M - (L + L) * (-2 * H - L) =
        (M - L2 * D) + ((L2 - (L + L)) * D + (L + L) * (D - (-2 * H - L))) := by ring
    rw [e]
    have k1 := abs_add_le (M - L2 * D) ((L2 - (L + L)) * D + (L + L) * (D - (-2 * H - L)))
    have k2 := abs_add_le ((L2 - (L + L)) * D) ((L + L) * (D - (-2 * H - L)))
    have k3 : |(L2 - (L + L)) * D| ≤ (1 / 2 ^ 61 * s) * (4 * s) := by rw [abs_mul]; gcongr
    have k4 : |(L + L) * (D - (-2 * H - L))| ≤ (1 / 2 ^ 9 * s) * (1 / 2 ^ 51 * s) := by
      rw [abs_mul]; gcongr
    have k5 : (1 / 2 ^ 61 * s) * (4 * s) = 1 / 2 ^ 59 * (s * s) := by ring
    have k6 : (1 / 2 ^ 9 * s) * (1 / 2 ^ 51 * s) = 1 / 2 ^ 60 * (s * s) := by ring
    rw [k5] at k3; rw [k6] at k4
    have ss : 0 ≤ s * s := by positivity
    linarith only [k1, k2, k3, k4, hM, bLD, hβs, ss]
  have ss : 0 ≤ s * s := by positivity
  have bHH : |-2 * H * H| ≤ 3 * (s * s) := by
    rw [abs_mul, abs_mul, abs_neg, abs_two]
    calc 2 * |H| * |H| ≤ 2 * (9 / 8 * s) * (9 / 8 * s) := by gcongr
      _ ≤ 3 * (s * s) := by linarith only [ss]
  have bE : |E| ≤ 1 / 2 ^ 51 * (s * s) := by
    rw [hE, abs_sub_comm]; linarith only [hP, bHH, hβs, ss]
  have bM : |M| ≤ 1 / 2 ^ 5 * (s * s) := by
    have := abs_sub_abs_le_abs_sub M (L2 * D); linarith only [this, hM, bLD, hβs, ss]
  have dT : |T - (E + M)| ≤ 1 / 2 ^ 57 * (s * s) := by
    have := abs_add_le E M; linarith only [this, hT, bE, bM, hβs, ss]
  -- `(H + L)²` against `S²`
  have dS : |-2 * (H + L) * (H + L) - -2 * S * S| ≤ 1 / 2 ^ 56 * (s * s) := by
    have e : -2 * (H + L) * (H + L) - -2 * S * S = -2 * (H + L - S) * (H + L - S + 2 * S) := by ring
    rw [e, abs_mul, abs_mul, abs_neg, abs_two]
    have k1 := abs_add_le (H + L - S) (2 * S)
    rw [abs_mul, abs_two] at k1
    have k2 : |H + L - S + 2 * S| ≤ 3 * s := by linarith only [k1, h1, s0]
    calc 2 * |H + L - S| * |H + L - S + 2 * S| ≤ 2 * (41 / 2 ^ 64 * s) * (3 * s) := by gcongr
      _ ≤ 1 / 2 ^ 56 * (s * s) := by linarith only [ss]
  have e : P + T - -2 * S * S = (T - (E + M)) + ((M - (L + L) * (-2 * H - L)) +
      (-2 * (H + L) * (H + L) - -2 * S * S)) := by rw [hE]; ring
  have eS : |-2 * S * S| = 2 * (s * s) := by
    rw [abs_mul, abs_mul, abs_neg, abs_two]; ring
  rw [e, eS]
  have k1 := abs_add_le (T - (E + M)) ((M - (L + L) * (-2 * H - L)) +
      (-2 * (H + L) * (H + L) - -2 * S * S))
  have k2 := abs_add_le (M - (L + L) * (-2 * H - L)) (-2 * (H + L) * (H + L) - -2 * S * S)
  linarith only [k1, k2, dT, dM, dS, ss]

/-- One rounding, with `β = 2^-1000`. -/
theorem rnU (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 := by
  have h := roundAt_err z
  have h1 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  have h2 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold u η at h
  rw [h1] at h
  linarith only [h, h2]

/-- A bound of `16` is far from overflow. -/
theorem small_big {z : ℝ} (h : |z| ≤ 16) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by
    calc (16 : ℝ) = 2 ^ (4 : ℤ) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- **`-2·S²` within an ulp** from `h + l ≈ S`. -/
theorem sqPair_spec {h l : Binary64} {S : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hS : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1) (h1 : |val h + val l - S| ≤ 41 / 2 ^ 64 * |S|)
    (h2 : |val l| ≤ 1 / 2 ^ 10 * |S|) :
    Fin64 (sqPair h l) ∧ |val (sqPair h l) - -2 * S * S| ≤ ulp (-2 * S * S) := by
  have b1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by
    apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b0 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
  have rb : ∀ z : ℝ, |z| ≤ 7 → |Model.roundAt fmt z| ≤ 8 := fun z hz => by
    have k1 := rnU z
    have k2 := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
    have : (1 : ℝ) / 2 ^ 300 ≤ 1 / 4 := by norm_num
    linarith only [k1, k2, hz, b1000, this]
  -- `h`
  have bH : |val h| ≤ 5 / 4 := by
    have k1 := abs_sub (val h + val l - S + S) (val l)
    have k2 := abs_add_le (val h + val l - S) S
    rw [show val h + val l - S + S - val l = val h by ring] at k1
    linarith only [k1, k2, h1, h2, hS1]
  have bH0 : 1 / 2 ^ 62 ≤ |val h| := by
    have k1 := abs_sub_abs_le_abs_sub S (S - val h)
    rw [show S - (S - val h) = val h by ring] at k1
    have k2 := abs_add_le (val h + val l - S) (-val l)
    rw [show val h + val l - S + -val l = -(S - val h) by ring, abs_neg, abs_neg] at k2
    linarith only [k1, k2, h1, h2, hS]
  have bL : |val l| ≤ 1 := by linarith only [h2, hS1]
  -- `w = -2h`, exact
  obtain ⟨f2, e2⟩ := of_decodes (w := 0xc000000000000000) (q := -2) (by decide +kernel)
  push_cast at e2
  have a2H : |-2 * val h| = 2 * |val h| := by rw [abs_mul, abs_neg, abs_two]
  have fw : Fin64 (d64 0xc000000000000000 * h) := mul_fin f2 fh (small_big (by
    rw [e2, a2H]; linarith only [bH]))
  have ew : val (d64 0xc000000000000000 * h) = -2 * val h := by
    rw [mul_exact fw ?_, e2]
    rw [e2]
    obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fh
    refine ⟨-m, e + 1, ?_, by rwa [abs_neg], by omega⟩
    rw [hv, zpow_add₀ (by norm_num), zpow_one]; push_cast; ring
  unfold sqPair sqPairT
  dsimp only
  set w := d64 0xc000000000000000 * h
  -- `p`, `e`
  have r1 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 62 := by
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have r2 : (16 : ℝ) ≤ 2 ^ (500 : ℤ) := by
    calc (16 : ℝ) = 2 ^ (4 : ℤ) := by norm_num
      _ ≤ 2 ^ (500 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have r3 : (16 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    calc (16 : ℝ) = 2 ^ (4 : ℤ) := by norm_num
      _ ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have bwh : |val w * val h| ≤ 4 := by
    rw [abs_mul, ew, a2H]
    calc 2 * |val h| * |val h| ≤ 2 * (5 / 4) * (5 / 4) := by gcongr
      _ ≤ 4 := by norm_num
  obtain ⟨fp, fe, ee⟩ := dkP_spec fw fh (by rw [ew, a2H]; exact r1.trans (bH0.trans (by linarith only [abs_nonneg (val h)])))
    (by rw [ew, a2H]; linarith only [r2, bH]) (r1.trans bH0)
    (by linarith only [r2, bH]) (by linarith only [bwh, r3])
  have ep := mul_val fp
  have bp := rb _ (bwh.trans (by norm_num))
  rw [← ep] at bp
  have be : |val (dkP w h (w * h))| ≤ 12 := by
    rw [ee]; have := abs_sub (val w * val h) (val (w * h)); linarith only [this, bwh, bp]
  -- `l + l`, `w - l`, their product
  have b2 : |val l + val l| ≤ 2 := by have := abs_add_le (val l) (val l); linarith only [this, bL]
  have f3 : Fin64 (l + l) := add_fin fl fl (small_big (by linarith only [b2]))
  have b4 : |val w - val l| ≤ 7 / 2 := by
    have := abs_sub (val w) (val l); rw [ew, a2H] at this; rw [ew]; linarith only [this, bL, bH]
  have f4 : Fin64 (w - l) := sub_fin fw fl (small_big (by linarith only [b4]))
  have e3 := add_val f3
  have e4 := sub_val f4
  have rc : ∀ z B : ℝ, |z| ≤ B → 1 ≤ B → B ≤ 7 → |Model.roundAt fmt z| ≤ 9 / 8 * B := fun z B hz hB hB7 => by
    have k1 := rnU z
    have k2 := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
    have : (1 : ℝ) / 2 ^ 300 ≤ 1 / 16 := by norm_num
    linarith only [k1, k2, hz, b1000, this, hB, hB7]
  have b3' := rc _ 2 b2 (by norm_num) (by norm_num)
  have b4' := rc _ (7 / 2) b4 (by norm_num) (by norm_num)
  rw [← e3] at b3'; rw [← e4] at b4'
  have b5 : |val (l + l) * val (w - l)| ≤ 9 := by
    rw [abs_mul]
    calc |val (l + l)| * |val (w - l)| ≤ (9 / 8 * 2) * (9 / 8 * (7 / 2)) := by gcongr
      _ ≤ 9 := by norm_num
  have f5 : Fin64 ((l + l) * (w - l)) := mul_fin f3 f4 (small_big (by linarith only [b5]))
  have e5 := mul_val f5
  -- sharper sizes, for the sum
  have S0 := abs_nonneg S
  have hm5 : |val ((l + l) * (w - l))| ≤ 1 := by
    have c1 : |val l + val l| ≤ 1 / 2 ^ 9 := by
      have := abs_add_le (val l) (val l); linarith only [this, h2, hS1]
    have c2 : |val (l + l)| ≤ 1 / 2 ^ 8 := by
      have k1 := rnU (val l + val l)
      have k2 := abs_sub_abs_le_abs_sub (Model.roundAt fmt (val l + val l)) (val l + val l)
      have : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 20 := by norm_num
      rw [e3]; linarith only [k1, k2, c1, b1000, this]
    have c3 : |val (l + l) * val (w - l)| ≤ 1 / 4 := by
      rw [abs_mul]
      calc |val (l + l)| * |val (w - l)| ≤ (1 / 2 ^ 8) * (9 / 8 * (7 / 2)) := by gcongr
        _ ≤ 1 / 4 := by norm_num
    have k1 := rnU (val (l + l) * val (w - l))
    have k2 := abs_sub_abs_le_abs_sub (Model.roundAt fmt (val (l + l) * val (w - l)))
      (val (l + l) * val (w - l))
    have : (1 : ℝ) / 2 ^ 300 ≤ 1 / 4 := by norm_num
    rw [e5]; linarith only [k1, k2, c3, b1000, this]
  have b6 : |val (dkP w h (w * h)) + val ((l + l) * (w - l))| ≤ 13 := by
    have := abs_add_le (val (dkP w h (w * h))) (val ((l + l) * (w - l)))
    linarith only [this, be, hm5]
  have f6 := add_fin fe f5 (small_big (by linarith only [b6]))
  have e6 := add_val f6
  -- the real error
  have key := sq_real (S := S) (H := val h) (L := val l) (P := val (w * h))
    (E := val (dkP w h (w * h))) (L2 := val (l + l)) (D := val (w - l))
    (M := val ((l + l) * (w - l))) (T := val (dkP w h (w * h) + (l + l) * (w - l)))
    hS hS1 rfl b0 b1000 h1 h2 (by rw [ee, ew]) (by rw [ep, ew]; exact rnU _)
    (by rw [e3]; exact rnU _) (by rw [e4, ew]; exact rnU _) (by rw [e5]; exact rnU _)
    (by rw [e6]; exact rnU _)
  have bS : |-2 * S * S| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_two]
    have := mul_le_mul hS1 hS1 S0 (by norm_num); linarith only [this]
  have f7 : Fin64 (w * h + (dkP w h (w * h) + (l + l) * (w - l))) := add_fin fp f6 (small_big (by
    have := abs_sub_abs_le_abs_sub
      (val (w * h) + val (dkP w h (w * h) + (l + l) * (w - l))) (-2 * S * S)
    linarith only [this, key, bS]))
  refine ⟨f7, ?_⟩
  rw [add_val f7]
  refine faithful (key.trans ?_)
  have h3 := ulp_ge (-2 * S * S)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h3
  have h4 := abs_nonneg (-2 * S * S)
  linarith only [h3, h4]

end Mathri.Cosm1
