/-
The kernel `log(X + T)` of `Mathri.Log.F64.CR.FastDD` as a MathriIR program (`lfDDIR`), and `X + T = 1 + x`
exactly for `|x| < 2^53` (`lfOnePlus`):

    X = 1 + x,  T = x - (X - 1)

Fast2Sum with `1` as the larger term: `X - 1` is a binary64 even where `x` is larger, since `1` is a
multiple of the unit of `x` below `2^53`. No comparison of `|x|` with `1` is needed.
-/
module

public import Mathri.Log.F64.CR.FastDD
public import Mathri.Log.F64.CR.FastFn
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `lfDD` on `[X, T]` on top of the context: `slow`, and `fin` for `f` of `h + l`, see
`[e, l, v2, h, a, t, s, v, d, lo, s, kf, v, iw, kk, u, ix, X, T, …]`. -/
def lfDDIR (P : LFWords) {Γ : List Ty} (slow fin : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 ::
    .f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  lfFrontIR P
    -- d: [lo, s, kf, v, iw, kk, u, ix, X, T, …]
    (.note (.rem "\nX + T = 1 + x: d = T/X, the rest of the sum, joins the low part") <|
     .let_ "d" (.mul64 (v# 9) (.mul64 (.ofBits64 (.shl (.isub (.word 2047#64) (v# 5)) 52))
      (l64TabIR P.R (v# 4))))
    -- v, s, t = v, a on top of [d, lo, s, kf, v, …]
    (.let_ "v" (v# 4) (.let_ "s" (v# 3) (.let_ "t" (v# 1)
      (.let_ "a" (.add64 (v# 4) (.fma64 (.neg64 (v# 2)) (v# 3) (v# 3)))
        (lfEndIR P slow fin))))))

theorem lfDDIR_eval (P : LFWords) {Γ : List Ty} {slow fin : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 ::
    .f64 :: .f64 :: Γ) .f64} {w : Binary64} {f : Binary64 → Binary64} (X T : Binary64) (ρ : Env Γ)
    (pool : Nat → Binary32)
    (hs : ∀ e l v2 h a t s v d lo s' kf v' iw kk u ix, slow.evalP pool (.cons e (.cons l (.cons v2
      (.cons h (.cons a (.cons t (.cons s (.cons v (.cons d (.cons lo (.cons s' (.cons kf (.cons v'
      (.cons iw (.cons kk (.cons u (.cons ix (.cons X (.cons T ρ))))))))))))))))))) = w)
    (hf : ∀ e l v2 h a t s v d lo s' kf v' iw kk u ix, fin.evalP pool (.cons e (.cons l (.cons v2
      (.cons h (.cons a (.cons t (.cons s (.cons v (.cons d (.cons lo (.cons s' (.cons kf (.cons v'
      (.cons iw (.cons kk (.cons u (.cons ix (.cons X (.cons T ρ))))))))))))))))))) = f (h + l)) :
    (lfDDIR P slow fin).evalP pool (.cons X (.cons T ρ)) = lfDD P X T f w := by
  unfold lfDDIR
  rw [lfFrontIR_eval]
  simp only [l64TabIR, Exp.evalP, Env.get]
  exact lfEndIR_eval P _ _ _ _ _ _ (fun e l v2 h => hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (fun e l v2 h => hf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-! ## `1 + x` -/

/-- `X = 1 + x` and `T = x - (X - 1)`. -/
def lfOnePlus (x : Binary64) : Binary64 × Binary64 :=
  (d64 wOne64 + x, x - ((d64 wOne64 + x) - d64 wOne64))

/-- **`X + T = 1 + x`** exactly for `|x| < 2^53`, with `|T|` about half a unit of `X`. -/
theorem lfOnePlus_spec {x : Binary64} (hx : Fin64 x) (h53 : |val x| < 2 ^ 53)
    (h0 : 1 / 2 ^ 1000 ≤ |val x|) :
    Fin64 (lfOnePlus x).1 ∧ Fin64 (lfOnePlus x).2 ∧
      val (lfOnePlus x).1 = Model.roundAt fmt (1 + val x) ∧
      val (lfOnePlus x).1 + val (lfOnePlus x).2 = 1 + val x := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hb := abs_lt.1 h53
  have big : ∀ {y : ℝ}, |y| ≤ 2 ^ 56 → |y| ≤ 2 ^ 64 := fun h => h.trans (by norm_num)
  have b1 : |1 + val x| ≤ 2 ^ 53 + 1 := by
    rw [abs_le]; constructor <;> linarith only [hb.1, hb.2]
  obtain ⟨fX, vX⟩ := add_ok f1 hx (by rw [v1]; exact big (b1.trans (by norm_num)))
  rw [v1] at vX
  have eX := rn_err (1 + val x)
  rw [← vX] at eX
  have bX : |val (d64 wOne64 + x)| ≤ 2 ^ 54 := by
    have := abs_sub_abs_le_abs_sub (val (d64 wOne64 + x)) (1 + val x)
    linarith only [this, eX, b1]
  -- `X - 1` is a binary64
  have hxne : -val x ≠ 0 := by
    intro h; rw [neg_eq_zero] at h; rw [h, abs_zero] at h0; norm_num at h0
  obtain ⟨E, hE1, hE2⟩ := exists_binade hxne
  rw [abs_neg] at hE1 hE2
  have hElo : -1022 ≤ E := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 := by
      rw [zpow_neg, one_div]; norm_cast
    rw [h2] at h1; exact absurd (hE2.trans_le (h1.trans h0)) (lt_irrefl _)
  have hEhi : E ≤ 52 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (53 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 := by norm_cast
    rw [h2] at h1; exact absurd (h53.trans_le (h1.trans hE1)) (lt_irrefl _)
  have g1 := sub_round_onGrid2 (a := 1) (b := -val x) 0 E ⟨1, by norm_num⟩
    (onGrid_neg (onGrid_val hx)) (by rwa [abs_neg]) (by rwa [abs_neg]) (by omega)
    (by rw [sub_neg_eq_add]; refine b1.trans_lt ?_; norm_num) hElo
  rw [sub_neg_eq_add, ← vX] at g1
  obtain ⟨fb, vb⟩ := sub_ex fX f1 (by rw [v1]; have := onGrid_neg g1; rwa [neg_sub] at this) (by
    rw [v1]; have := abs_sub (val (d64 wOne64 + x)) 1; rw [abs_one] at this
    exact big (by linarith only [this, bX]))
  rw [v1] at vb
  have g2 := add_err_onGrid (a := 1) (b := val x) onGrid_one (onGrid_val hx)
  rw [← vX] at g2
  have e2 : val x - val (d64 wOne64 + x - d64 wOne64) = 1 + val x - val (d64 wOne64 + x) := by
    rw [vb]; ring
  obtain ⟨fT, vT⟩ := sub_ex hx fb (by rw [e2]; exact g2) (by
    rw [e2, abs_sub_comm]; exact big (by linarith only [eX, b1]))
  exact ⟨fX, fT, vX, by unfold lfOnePlus; rw [vT, e2]; ring⟩

end Mathri.Log
