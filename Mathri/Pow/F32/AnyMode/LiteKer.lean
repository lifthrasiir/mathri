/-
The short kernels of `powf_p7` and `powf_p14` in any rounding mode `m`: the logarithms of `Mathri.Pow.F32.Fast.t7` and
`t14`, and one exponential,

    g = fma(w², Q(w), fma(w, C1, kt)) ≈ log2 x,  t = y·g
    v = t + 1.5·2^44, r = t - (v - 1.5·2^44)     |r| ≤ 1/256 in every mode
    2^t ≈ T + T·(r·c)                            T = 2^(k/256) from the table of `exp2_p0`

Adding `1.5·2^44` rounds `t` to a multiple of `1/256` next to it on the side of the mode, so a table twice as fine as
that of round-to-nearest keeps `r` as small, and the same `c` serves. The result is `2^t` rounded to binary32 in the
mode where `-150 < t < 128 - 7·10^-6`, and `0` or `∞` beyond, by one select (`endV_spec`).
-/
module

public import Mathri.Pow.F32.AnyMode.Clamp
public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Exp2.F64.P0.Data
public import Mathri.Exp2.F64.P1.Fn
import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.CR.DdData
import Mathri.Pow.F32.FastTier
import Mathri.Pow.F32.FastCore
import Mathri.Pow.F32.AnyMode.Poly
import Mathri.F32.RoundUlp
import Mathri.F32.EFT
import Mathri.F32.Interval
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F32.Any.Lite

open Mathri.Exp2 (wSH44)
open Mathri.IR Mathri.F64 Mathri.Pow.F32.Fast Mathri.Pow.F32.Any FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (fsT fsExp)

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- `11` and the slope of the exponential. -/
def wMid : Nat := 0x4026000000000000
def wSl : Nat := 0x3fe62e44c5aad24c
/-- `139 - 7.0035·10^-6`. -/
def wHalf : BitVec 64 := 0x40615ffff1500000#64

/-- The table of the exponential. -/
def eTab : List (BitVec 64) := fsExp Mathri.Exp2.F64.P0.Data.T256

/-- `Q(w)` of `t7` (`d`) or `t14`. -/
def qIR (d : Bool) {Γ : List Ty} (w : Exp Γ .f64) : Exp Γ .f64 :=
  if d then .fma64 w (.f64 0x3fdec71c53b385b2) (.f64 0xbfe715500c041b5b) else .f64 0xbfe71552efd6e75c

/-- On `[t, …]`: `2^t` rounded to binary32. -/
def endIR {Γ : List Ty} : Exp (.f64 :: Γ) .f32 :=
  .note (.rem "2^t = T*(1 + c*r): T from the table, r the rest of t, v being t rounded to a multiple of 2^-8") <|
  .let_ "v" (.add64 (v# 0) (.f64 wSH44))
  (.let_ "n" (.bits64 (v# 0))
  (.let_ "r" (.sub64 (v# 2) (.sub64 (v# 1) (.f64 wSH44)))
  (.let_ "T" (.ofBits64 (.iadd (.shl (v# 1) 44)
    (.table "powE" eTab (.trunc (.shl (.and (v# 1) (.word 255#64)) 1)))))
  (.let_ "E" (.fma64 (v# 0) (.mul64 (v# 1) (.f64 wSl)) (v# 0))
  (.note (.rem "0 or +inf unless -150 < t < 128 - 7e-6") <|
  .let_ "far" (.ofBits64 (.ite (.lt64 (v# 5) (.f64 0)) (.word 0#64) (.word 0x7ff0000000000000#64)))
  (.let_ "at" (.and (.bits64 (.add64 (v# 6) (.f64 wMid))) (.word 0x7fffffffffffffff#64))
  (.rnd (.ite (.ult (v# 0) (.word wHalf)) (v# 2) (v# 1)))))))))

/-! ## The values -/

def qV (d : Bool) (m : Mode) (w : Binary64) : Binary64 :=
  if d then fma64M m w (d64 0x3fdec71c53b385b2) (d64 0xbfe715500c041b5b) else d64 0xbfe71552efd6e75c

/-- `log2 x` from `w` and `kt`. -/
def gV (d : Bool) (m : Mode) (w kt : Binary64) : Binary64 :=
  fma64M m (mul64M m w w) (qV d m w) (fma64M m w (d64 wC1) kt)

/-- `2^t`. -/
def expV (m : Mode) (t : Binary64) : Binary64 :=
  let v := add64M m t (d64 wSH44)
  let T := fsT eTab v
  fma64M m T (mul64M m (sub64M m t (sub64M m v (d64 wSH44))) (f64w wSl)) T

/-- The word of `|t + 11|`. -/
def atW (m : Mode) (t : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m t (f64w wMid))) &&& 0x7fffffffffffffff#64

def endV (m : Mode) (t : Binary64) : Binary32 :=
  rndM m (if (atW m t).toNat < wHalf.toNat then expV m t else
    ExecFloat.Binary.ofNatBits (if t < f64w 0 then 0#64 else 0x7ff0000000000000#64).toNat)

theorem qIR_evalM (d : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (w : Exp Γ .f64) (ρ : Env Γ) :
    (qIR d w).evalM m pool ρ = qV d m (w.evalM m pool ρ) := by cases d <;> rfl

theorem endIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (t : Binary64) (ρ : Env Γ) :
    endIR.evalM m pool (.cons t ρ) = endV m t := by
  unfold endIR endV expV atW fsT
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-! ## The logarithm -/

/-- The error of `gV`. -/
noncomputable def κg (d : Bool) : ℝ := if d then 62 / 10 ^ 10 else 826 / 10 ^ 8

private theorem qV_near (d : Bool) (m : Mode) {w : Binary64} (fw : Fin64 w) (hw : |val w| ≤ 1 / 256) :
    Fin64 (qV d m w) ∧ |val (qV d m w) - val (qV d .nearest w)| ≤ 1 / 2 ^ 48 := by
  cases d
  · obtain ⟨f, -⟩ := dec (w := 0xbfe71552efd6e75c) (q := -1624342604921303 / 2251799813685248) (by decide +kernel)
    exact ⟨f, by change |val (d64 _) - val (d64 _)| ≤ _; rw [sub_self, abs_zero]; positivity⟩
  · obtain ⟨fa, va⟩ := dec (w := 0x3fdec71c53b385b2) (q := 4331586889302745 / 9007199254740992) (by decide +kernel)
    obtain ⟨fb, vb⟩ := dec (w := 0xbfe715500c041b5b) (q := -6497358007507803 / 9007199254740992) (by decide +kernel)
    have A : |val (d64 0x3fdec71c53b385b2)| ≤ 1 := by rw [va, abs_of_pos (by norm_num)]; norm_num
    have B : |val (d64 0xbfe715500c041b5b)| ≤ 1 := by rw [vb, abs_of_neg (by norm_num)]; norm_num
    obtain ⟨f, e⟩ := maM_spec false m fw fa fb hw A B (by norm_num)
    obtain ⟨-, e'⟩ := maM_spec false .nearest fw fa fb hw A B (by norm_num)
    refine ⟨f, ?_⟩
    change |val (maM false m w _ _) - val (maM false .nearest w _ _)| ≤ _
    have p : |val w * val (d64 0x3fdec71c53b385b2)| ≤ 1 / 256 * 1 := by
      rw [abs_mul]; exact mul_le_mul hw A (abs_nonneg _) (by norm_num)
    have s := abs_add_le (val w * val (d64 0x3fdec71c53b385b2)) (val (d64 0xbfe715500c041b5b))
    have t := abs_sub_le (val (maM false m w (d64 0x3fdec71c53b385b2) (d64 0xbfe715500c041b5b)))
      (val w * val (d64 0x3fdec71c53b385b2) + val (d64 0xbfe715500c041b5b))
      (val (maM false .nearest w (d64 0x3fdec71c53b385b2) (d64 0xbfe715500c041b5b)))
    rw [abs_sub_comm (_ + _)] at t
    have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
    have e9 := eta_small
    rw [hu] at e e'
    linarith only [t, e, e', p, s, B, e9]

private theorem tier_q (d : Bool) {w : Binary64} (fw : Fin64 w) (hw : |val w| ≤ 1 / 256) :
    |val (qV d .nearest w)| ≤ 3 / 4 ∧
      |val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * val (qV d .nearest w) -
        Real.logb 2 (1 + val w)| ≤ (if d then 5601 / 10 ^ 12 else 75 / 10 ^ 7) * |val w| := by
  cases d
  · exact (t14_ok.q w fw hw).2
  · obtain ⟨-, a, b⟩ := t7_ok.q w fw hw
    exact ⟨a, b.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

/-- **The short logarithm in any mode.** -/
theorem gV_spec (d : Bool) (m : Mode) {L : ℝ} {w kt : Binary64} (H : InM L w kt) :
    Fin64 (gV d m w kt) ∧ |val (gV d m w kt) - L| ≤ κg d * |L| := by
  obtain ⟨fw, fk, hw, wL, L0, hL, err⟩ := H
  obtain ⟨fQ, dq⟩ := qV_near d m fw hw
  obtain ⟨bQn, aQ⟩ := tier_q d fw hw
  obtain ⟨fC, vC⟩ := dec (w := wC1) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  push_cast at vC
  have l0 := abs_nonneg L
  have w0 := abs_nonneg (val w)
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have e0 : η ≤ 1 / 2 ^ 80 * |L| := by
    have := eta_small
    have := mul_le_mul_of_nonneg_left L0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 80)
    norm_num at this ⊢
    linarith only [this]
  have bk : |val kt| ≤ 200 := by
    have a := abs_le_of_sub err
    have b := abs_sub (val kt + Real.logb 2 (1 + val w)) (Real.logb 2 (1 + val w))
    rw [add_sub_cancel_right] at b
    linarith only [a, b, Mathri.Real.abs_logb2_one_add_le hw, hw, hL]
  obtain ⟨fs, es, -⟩ := rm_mul m fw fw hw hw (by norm_num)
  change Fin64 (mul64M m w w) at fs
  change |val (mul64M m w w) - val w * val w| ≤ 2 * u * |val w * val w| + 2 * η at es
  have w2 : |val w * val w| ≤ 1 / 200 * |L| := by
    rw [abs_mul]
    exact (mul_le_mul hw wL w0 (by norm_num)).trans (by linarith only [l0])
  have bs' : |val (mul64M m w w)| ≤ 1 := by
    have ab := abs_le_of_sub es
    rw [hu] at ab
    linarith only [ab, eta_small, w2, hL]
  have hC : |val (d64 wC1)| ≤ 1443 / 1000 := by
    rw [vC, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨fp, ep⟩ := maM_spec false m fw fC fk hw hC bk (by norm_num)
  have wc : |val w * val (d64 wC1)| ≤ 16 / 10 * |L| := by
    rw [abs_mul]
    exact (mul_le_mul wL hC (abs_nonneg _) (by positivity)).trans (by linarith only [l0])
  have kl : |val kt| ≤ 3 * |L| := by
    have a := abs_le_of_sub err
    have b := abs_sub (val kt + Real.logb 2 (1 + val w)) (Real.logb 2 (1 + val w))
    rw [add_sub_cancel_right] at b
    have c := Mathri.Real.abs_logb2_one_add_le hw
    linarith only [a, b, c, wL, l0]
  change Fin64 (maM false m _ _ (maM false m w (d64 wC1) kt)) ∧
    |val (maM false m _ _ (maM false m w (d64 wC1) kt)) - L| ≤ _
  generalize maM false m w (d64 wC1) kt = p at *
  generalize qV d m w = q at *
  generalize val (qV d .nearest w) = qn at *
  generalize mul64M m w w = s at *
  rw [hu] at es ep
  have sm := abs_add_le (val w * val (d64 wC1)) (val kt)
  have bQ : |val q| ≤ 76 / 100 := by
    have := abs_le_of_sub dq
    linarith only [this, bQn]
  have bp : |val p| ≤ 5 * |L| := by
    have a := abs_le_of_sub ep
    linarith only [a, sm, wc, kl, e0, l0]
  obtain ⟨fg, eg⟩ := maM_spec false m fs fQ fp bs' (B := 1) (by linarith only [bQ])
    (C := 1000) (by linarith only [bp, hL]) (by norm_num)
  refine ⟨fg, ?_⟩
  rw [hu] at eg
  have ab : |val s| ≤ 1 / 100 * |L| := by
    have := abs_le_of_sub es
    linarith only [this, w2, e0, l0]
  have sQ : |val s * val q| ≤ 1 / 100 * |L| * 1 := by
    rw [abs_mul]; exact mul_le_mul ab (by linarith only [bQ]) (abs_nonneg _) (by positivity)
  have sp := abs_add_le (val s * val q) (val p)
  have q1 : |(val s - val w * val w) * val q| ≤ (1 / 2 ^ 52 * |L|) * 1 := by
    rw [abs_mul]
    exact mul_le_mul (by linarith only [es, w2, e0, l0]) (by linarith only [bQ]) (abs_nonneg _) (by positivity)
  have q2 : |val w * val w * (val q - qn)| ≤ 1 / 200 * |L| * (1 / 2 ^ 48) := by
    rw [abs_mul]; exact mul_le_mul w2 dq (abs_nonneg _) (by positivity)
  have aQ' : |val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * qn - Real.logb 2 (1 + val w)| ≤
      (κg d - 1 / 10 ^ 12) * |L| := by
    refine aQ.trans ((mul_le_mul_of_nonneg_left wL (by split_ifs <;> norm_num)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ l0
    unfold κg
    cases d <;> norm_num
  rw [← vC] at aQ'
  have id : val (maM false m s q p) - L =
      (val (maM false m s q p) - (val s * val q + val p)) + ((val s - val w * val w) * val q +
        (val w * val w * (val q - qn) + ((val p - (val w * val (d64 wC1) + val kt)) +
          ((val w * val (d64 wC1) + val w ^ 2 * qn - Real.logb 2 (1 + val w)) +
            (val kt + Real.logb 2 (1 + val w) - L))))) := by ring
  rw [id]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl
    ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _)))))))).trans ?_
  have l1 : (κg d - 1 / 10 ^ 12) * |L| = κg d * |L| - 1 / 10 ^ 12 * |L| := by ring
  rw [l1] at aQ'
  linarith only [eg, q1, q2, ep, aQ', err, sp, sQ, bp, sm, wc, kl, e0, l0]

end Mathri.Pow.F32.Any.Lite
