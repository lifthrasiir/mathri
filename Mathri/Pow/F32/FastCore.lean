/-
The binary64 kernel of `powf_cr` (`Mathri.Pow.F32.CR.Fma.FastFn`) for the other binary32 powers and tiers:
on `(y, w, kt)`, where `kt + log2(1 + w)` stands for a real `L` (`InK`) and the exponent `X` is next to `y·L`,
with the polynomials of a tier `S` (`Mathri.Pow.F32.FastTier`),

    g = fma(w², Q(w), fma(w, C1, kt)),  t = y·g,  E = fma(T, r·P(r), T) ≈ 2^t

or, for `nf`, with a product and a sum for each `fma`.

`t` is within `|t|/40000` of `X` (`t_spec`), and `E` within `ρ·E` of `2^X` for `t` from `-153` up to `129`
(`fk_spec`); where the results are normal, `fkN_spec` bounds `E` as well. The programs are in
`Mathri.Pow.F32.FastEnds`.
-/
module

public import Mathri.Pow.F32.FastTier
public import Mathri.Pow.F32.CR.Fma.FastRed
public import Mathri.Pow.F32.CR.Fma.FastGate
public import Mathri.Pow.Spec
import Mathri.Pow.F32.CR.Fma.FastExp
import Mathri.F32.EFT
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Lite (Poly)
open Mathri.Exp2 (p0TabOK)

set_option exponentiation.threshold 2000

/-- `kt + log2(1 + w)` stands for `L`. -/
structure InK (L : ℝ) (w kt : Binary64) : Prop where
  fw : Fin64 w
  fk : Fin64 kt
  hw : |val w| ≤ 1 / 256
  wL : |val w| ≤ 11 / 10 * |L|
  L0 : 1 / 2 ^ 150 ≤ |L|
  hL : |L| ≤ 130
  err : |val kt + Real.logb 2 (1 + val w) - L| ≤ 5 / 2 ^ 53 * |L|

/-- Only the value of `w` matters. -/
theorem InK.congr {L : ℝ} {w w' kt : Binary64} (H : InK L w kt) (f : Fin64 w') (e : val w' = val w) :
    InK L w' kt :=
  ⟨f, H.fk, e ▸ H.hw, e ▸ H.wL, H.L0, H.hL, e ▸ H.err⟩

theorem In.toK {X : ℝ} {w kt : Binary64} (H : In X w kt) (hX : |Real.logb 2 X| ≤ 128) :
    InK (Real.logb 2 X) w kt :=
  ⟨H.fw, H.fk, H.hw, H.wL, le_trans (by norm_num) H.L0, hX.trans (by norm_num),
    H.err.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

/-! ## The logarithm -/

/-- `ltL`, without FMA for `nf`. -/
def kL (nf : Bool) (S : Poly) (w kt : Binary64) : Binary64 :=
  ma nf (w * w) (S.Q w (w * w)) (ma nf w (d64 Mathri.Pow.F64.Fs.wC1h) kt)

/-- `η` as an absolute term far below any `y·L`. -/
private theorem weaken300 {a z : ℝ} (h : |a| ≤ u * |z| + η) :
    |a| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 300 := by
  rw [u_eq] at h
  refine h.trans (add_le_add le_rfl ?_)
  unfold η
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `ma` with one rounding or two. -/
private theorem ma_err (nf : Bool) {a b c : Binary64} {A B C : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (h : A * B + C ≤ 2 ^ 60) :
    Fin64 (ma nf a b c) ∧ |val (ma nf a b c) - (val a * val b + val c)| ≤
      1 / 9007199254740992 * (|val a * val b + val c| + 1001 / 1000 * |val a * val b|) + 3 / 2 ^ 300 := by
  have m0 := abs_nonneg (val a * val b)
  have c0 := (abs_nonneg _).trans hC
  have mb := pm hA hB
  cases nf
  · obtain ⟨f, e, -⟩ := rn_fma fa fb fc hA hB hC (h.trans (by norm_num))
    exact ⟨f, (weaken300 e).trans (by linarith only [m0])⟩
  · obtain ⟨f1, e1, -⟩ := rn_mul fa fb hA hB (by linarith only [h, c0])
    have e1 := weaken300 e1
    have b1 := abs_le_of_sub e1
    obtain ⟨f2, e2, -⟩ := rn_add f1 fc (le_refl |val (a * b)|) hC (by linarith only [b1, mb, h, c0])
    have e2 := weaken300 e2
    refine ⟨f2, ?_⟩
    have t := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
    rw [show val (a * b + c) - (val (a * b) + val c) + (val (a * b) - val a * val b) =
      val (a * b + c) - (val a * val b + val c) by ring] at t
    have q := abs_add_le (val (a * b) - val a * val b) (val a * val b + val c)
    rw [show val (a * b) - val a * val b + (val a * val b + val c) = val (a * b) + val c by ring] at q
    change |val (a * b + c) - _| ≤ _
    linarith only [t, q, e1, e2, m0]

theorem fkL_spec (nf : Bool) {S : Poly} {κ ε L : ℝ} (hS : TierOK S κ ε) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 16)
    {w kt : Binary64} (H : InK L w kt) :
    Fin64 (kL nf S w kt) ∧ |val (kL nf S w kt) - L| ≤ (11 / 10 * κ + 10 / 2 ^ 53) * |L| := by
  obtain ⟨fr, fs, hr, hrL, hL0, hL, err⟩ := H
  obtain ⟨fQ, bQ, eQ⟩ := hS.q w fr hr
  have r0 := abs_nonneg (val w)
  have l0 := abs_nonneg L
  have sq0 := sq_nonneg (val w)
  have sq1 : val w ^ 2 ≤ 11 / 2560 * |L| := by
    rw [← sq_abs, sq]
    refine (mul_le_mul hr hrL r0 (by norm_num)).trans ?_
    linarith only [l0]
  have eK := eQ.trans (mul_le_mul_of_nonneg_left hrL hκ0)
  have eK' := eQ.trans (mul_le_mul hκ hrL r0 (by norm_num))
  have el := Mathri.Real.abs_logb2_one_add_le hr
  have hC : Fin64 (d64 Mathri.Pow.F64.Fs.wC1h) ∧ val (d64 Mathri.Pow.F64.Fs.wC1h) =
      3248660424278399 / 2251799813685248 := by
    have := of_decodes (w := Mathri.Pow.F64.Fs.wC1h) (q := 3248660424278399 / 2251799813685248)
      (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have bs : |val kt| ≤ 200 := by
    have a := abs_le_of_sub err
    have b := abs_sub (val kt + Real.logb 2 (1 + val w)) (Real.logb 2 (1 + val w))
    rw [add_sub_cancel_right] at b
    linarith only [a, b, el, hr, hL]
  -- `fma(w, C1, kt)`
  obtain ⟨f1, e1⟩ := ma_err nf fr hC.1 fs hr (B := 2)
    (by rw [hC.2, abs_of_pos (by norm_num)]; norm_num) bs (by norm_num)
  rw [hC.2] at e1
  have wc : |val w * (3248660424278399 / 2251799813685248)| ≤ 144270 / 100000 * |val w| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 2251799813685248)]; linarith only [r0]
  have p2 := pm (le_of_eq (abs_of_nonneg sq0) : |val w ^ 2| ≤ val w ^ 2) bQ
  have b1 : |val w * (3248660424278399 / 2251799813685248) + val kt| ≤ 1004 / 1000 * |L| := by
    have a := abs_add_le (val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * val (S.Q w (w * w)) -
      Real.logb 2 (1 + val w)) ((val kt + Real.logb 2 (1 + val w) - L) + (L - val w ^ 2 * val (S.Q w (w * w))))
    have b := abs_add_le (val kt + Real.logb 2 (1 + val w) - L) (L - val w ^ 2 * val (S.Q w (w * w)))
    have c := abs_sub L (val w ^ 2 * val (S.Q w (w * w)))
    rw [show val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * val (S.Q w (w * w)) -
      Real.logb 2 (1 + val w) + ((val kt + Real.logb 2 (1 + val w) - L) +
        (L - val w ^ 2 * val (S.Q w (w * w)))) =
      val w * (3248660424278399 / 2251799813685248) + val kt by ring] at a
    linarith only [a, b, c, p2, eK', err, sq1, l0]
  -- `w²`
  obtain ⟨f2, e2, -⟩ := rn_mul fr fr hr hr (by norm_num)
  have e2 := weaken300 e2
  rw [← sq, abs_of_nonneg sq0] at e2
  have b2 : |val (w * w)| ≤ 1 := by
    have := abs_le_of_sub e2
    rw [abs_of_nonneg sq0] at this
    have sq2 : val w ^ 2 ≤ (1 / 256) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ r0 hr 2
    linarith only [this, sq2]
  have m := pm e2 bQ
  -- the last FMA
  unfold kL
  generalize ma nf w (d64 Mathri.Pow.F64.Fs.wC1h) kt = p at *
  have bp := abs_le_of_sub e1
  obtain ⟨f3, e3⟩ := ma_err nf f2 fQ f1 b2 (B := 1) (by linarith only [bQ]) (C := 200)
    (by linarith only [bp, b1, hL, wc, hr]) (by norm_num)
  refine ⟨f3, ?_⟩
  generalize val (ma nf (w * w) (S.Q w (w * w)) p) = ℓ at *
  generalize val (S.Q w (w * w)) = q at *
  have a1 := abs_add_le (val (w * w) * q) (val p)
  have a2 := abs_add_le ((val (w * w) - val w ^ 2) * q) (val w ^ 2 * q)
  rw [show (val (w * w) - val w ^ 2) * q + val w ^ 2 * q = val (w * w) * q by ring] at a2
  have t1 := abs_add_le (ℓ - (val (w * w) * q + val p)) (((val (w * w) - val w ^ 2) * q +
    (val p - (val w * (3248660424278399 / 2251799813685248) + val kt))) +
      ((val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * q - Real.logb 2 (1 + val w)) +
        (val kt + Real.logb 2 (1 + val w) - L)))
  have t2 := abs_add_le ((val (w * w) - val w ^ 2) * q + (val p - (val w * (3248660424278399 /
    2251799813685248) + val kt))) ((val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * q -
      Real.logb 2 (1 + val w)) + (val kt + Real.logb 2 (1 + val w) - L))
  have t3 := abs_add_le ((val (w * w) - val w ^ 2) * q)
    (val p - (val w * (3248660424278399 / 2251799813685248) + val kt))
  have t4 := abs_add_le (val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * q -
    Real.logb 2 (1 + val w)) (val kt + Real.logb 2 (1 + val w) - L)
  rw [show ℓ - (val (w * w) * q + val p) + (((val (w * w) - val w ^ 2) * q +
    (val p - (val w * (3248660424278399 / 2251799813685248) + val kt))) +
      ((val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * q - Real.logb 2 (1 + val w)) +
        (val kt + Real.logb 2 (1 + val w) - L))) = ℓ - L by ring] at t1
  rw [add_mul]
  rw [show κ * (11 / 10 * |L|) = 11 / 10 * κ * |L| by ring] at eK
  linarith only [t1, t2, t3, t4, a1, a2, m, p2, e3, e1, b1, bp, err, eK, sq1, hL0, l0, wc, hrL]

/-! ## The product -/

/-- The relative error of a rounding in the normal range. -/
private theorem round_rel {v : ℝ} (h : 1 / 2 ^ 1000 ≤ |v|) :
    |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 53 * |v| := by
  have hv : 0 < |v| := lt_of_lt_of_le (by positivity) h
  obtain ⟨E, h1, h2⟩ := exists_mem_Ico_zpow (y := (2 : ℝ)) hv (by norm_num)
  have hE : -1021 ≤ E := by
    have a : (2 : ℝ) ^ (-1000 : ℤ) < 2 ^ (E + 1) :=
      lt_of_le_of_lt (le_trans (le_of_eq (by rw [zpow_neg]; norm_cast; rw [one_div])) h) h2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 a
    omega
  refine (round_near v E hE h1 h2).1.trans ?_
  rw [zpow_sub₀ (by norm_num), div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `t = y·g` against `X`. -/
structure TOK (X Y L κ : ℝ) (t g : ℝ) : Prop where
  hg : |g - L| ≤ (11 / 10 * κ + 10 / 2 ^ 53) * |L|
  ht : |t - Y * g| ≤ 1 / 2 ^ 53 * |Y * g|
  hX : |X - t| ≤ 1 / 40000 * |t|
  t0 : t ≠ 0

theorem t_spec (nf : Bool) {S : Poly} {κ ε L X : ℝ} (hS : TierOK S κ ε)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 16) {y w kt : Binary64} (H : InK L w kt) (fy : Fin64 y)
    (hy0 : 1 / 2 ^ 150 ≤ |val y|) (hy : |val y| ≤ 2 ^ (128 : ℤ)) (hX : |X - val y * L| ≤ 1 / 2 ^ 51 * |val y * L|) :
    Fin64 (y * kL nf S w kt) ∧ TOK X (val y) L κ (val (y * kL nf S w kt)) (val (kL nf S w kt)) := by
  obtain ⟨fg, eg⟩ := fkL_spec nf hS hκ0 hκ H
  generalize kL nf S w kt = g at *
  have l0 := abs_nonneg L
  have γ1 : 11 / 10 * κ + 10 / 2 ^ 53 ≤ (1 / 50000 : ℝ) := by linarith only [hκ]
  have eg' := eg.trans (mul_le_mul_of_nonneg_right γ1 l0)
  have hgb : |val g| ≤ 131 := by
    have a := abs_le_of_sub eg'
    linarith only [a, H.hL]
  have ft : Fin64 (y * g) := mul_fin fy fg ((pm hy hgb).trans (by
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (136 : ℤ) ≤ 1023))
    norm_num))
  have g0 : 1 / 2 ^ 151 ≤ |val g| := by
    have a := abs_sub_abs_le_abs_sub L (val g)
    rw [abs_sub_comm] at a
    linarith only [a, eg', H.L0]
  have p0 : 1 / 2 ^ 1000 ≤ |val y * val g| := by
    rw [abs_mul]
    refine le_trans ?_ (mul_le_mul hy0 g0 (by positivity) (abs_nonneg _))
    norm_num
  have et := round_rel p0
  rw [← mul_val ft] at et
  have P0 : 0 < |val y * val g| := lt_of_lt_of_le (by positivity) p0
  have t1 := abs_sub_abs_le_abs_sub (val y * val g) (val (y * g))
  rw [abs_sub_comm] at t1
  refine ⟨ft, eg, et, ?_, fun h => ?_⟩
  · have a : |val y * val g - val y * L| ≤ 1 / 50000 * |val y * L| := by
      rw [← mul_sub, abs_mul, abs_mul (val y) L]
      have := mul_le_mul_of_nonneg_left eg' (abs_nonneg (val y))
      linarith only [this]
    have b := abs_sub_abs_le_abs_sub (val y * L) (val y * val g)
    rw [abs_sub_comm] at b
    have c := abs_sub_le X (val y * L) (val (y * g))
    rw [abs_sub_comm (val y * L) (val (y * g))] at c
    have d := abs_sub_le (val (y * g)) (val y * val g) (val y * L)
    linarith only [a, b, c, d, hX, et, t1, P0]
  · have h' : |val (y * g)| = 0 := by rw [h, abs_zero]
    linarith only [t1, et, P0, h']

/-! ## The kernel -/

/-- `E` for `2^X`. -/
structure EPN (ρ X : ℝ) (e : Binary64) : Prop where
  fin : Fin64 e
  pos : 0 < val e
  err : |val e - (2 : ℝ) ^ X| ≤ ρ * val e

/-- What `E` is good for. -/
structure EOK (ρ X : ℝ) (e : Binary64) : Prop where
  fin : Fin64 e
  lo : (2 : ℝ) ^ (-126 : ℤ) ≤ val e
  hi : val e ≤ 2 ^ (127 : ℤ)
  err : |val e - (2 : ℝ) ^ X| ≤ ρ * val e

/-- What the bound of a tier must be for `2^p` ulp. -/
def PNok (ρ : ℝ) (p : ℤ) : Prop :=
  (0 ≤ p ∧ ρ ≤ 1 / 2 ^ 26) ∨ (ρ ≤ 1 / 128 ∧ 102 / 100 * (ρ + 1 / 2 ^ 23) ≤ 2 ^ p / 2 ^ 24)

/-- `2^d` near `1`. -/
theorem pow_near {d : ℝ} (h : |d| ≤ 1 / 256) : |(2 : ℝ) ^ d - 1| ≤ 696 / 1000 * |d| := by
  have g := Real.log_two_lt_d9
  have g0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have d0 := abs_nonneg d
  have a : |d * Real.log 2| ≤ 6932 / 10000 * |d| := by
    rw [abs_mul, abs_of_pos g0, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [g]) d0
  have b := Real.abs_exp_sub_one_sub_id_le (x := d * Real.log 2) (a.trans (by linarith only [h]))
  rw [← Mathri.Real.two_rpow_eq, ← sq_abs, sq] at b
  have c := mul_le_mul (a.trans (by linarith only [h] : _ ≤ (28 / 10000 : ℝ))) a (abs_nonneg _) (by norm_num)
  have e := abs_add_le ((2 : ℝ) ^ d - 1 - d * Real.log 2) (d * Real.log 2)
  rw [sub_add_cancel] at e
  linarith only [a, b, c, e, d0]

/-- From `L` and `2^t` to `2^X`. -/
private theorem comb {L Y g t e κ ε ρ X : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 16) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2 ^ 17) (hρ : 120 * κ + 102 / 100 * ε + 1 / 2 ^ 42 ≤ ρ) (hX : |X - Y * L| ≤ 1 / 2 ^ 51 * |Y * L|)
    (H : TOK X Y L κ t g) (t1 : |t| ≤ 154) (e0 : 0 ≤ e)
    (he : |e - (2 : ℝ) ^ t| ≤ (101 / 100 * ε + 1 / 2 ^ 45) * e) : |e - (2 : ℝ) ^ X| ≤ ρ * e := by
  obtain ⟨hg, ht, -, -⟩ := H
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 11 / 10 * κ + 10 / 2 ^ 53 := ⟨_, rfl⟩
  rw [← hγ] at hg
  have γ1 : γ ≤ 1 / 50000 := by rw [hγ]; linarith only [hκ]
  have a : |Y * g - Y * L| ≤ γ * |Y * L| := by
    rw [← mul_sub, abs_mul, abs_mul Y L]
    have := mul_le_mul_of_nonneg_left hg (abs_nonneg Y)
    linarith only [this]
  have a' := a.trans (mul_le_mul_of_nonneg_right γ1 (abs_nonneg _))
  have b := abs_le_of_sub a'
  have c := abs_sub_abs_le_abs_sub (Y * g) t
  rw [abs_sub_comm] at c
  have c2 := abs_sub_abs_le_abs_sub (Y * L) (Y * g)
  rw [abs_sub_comm] at c2
  have yL : |Y * L| ≤ 15401 / 100 := by linarith only [a', b, c, c2, ht, t1]
  have γ0 : 0 ≤ γ := by rw [hγ]; positivity
  have m := a.trans (mul_le_mul_of_nonneg_left yL γ0)
  have d1 := abs_add_le (X - Y * L) ((Y * L - Y * g) + (Y * g - t))
  have d2 := abs_add_le (Y * L - Y * g) (Y * g - t)
  rw [show X - Y * L + ((Y * L - Y * g) + (Y * g - t)) = X - t by ring] at d1
  rw [abs_sub_comm (Y * L), abs_sub_comm (Y * g) t] at d2
  have d : |X - t| ≤ 170 * κ + 23 / 10 / 2 ^ 43 := by
    rw [hγ] at m
    linarith only [d1, d2, m, hX, ht, a', yL, b, hκ0]
  have n := pow_near (d := X - t) (d.trans (by linarith only [hκ]))
  have p := Mathri.Real.two_rpow_pos t
  have q : (2 : ℝ) ^ X - (2 : ℝ) ^ t = (2 : ℝ) ^ t * ((2 : ℝ) ^ (X - t) - 1) := by
    rw [mul_sub, ← Mathri.Real.two_rpow_add, mul_one]; congr 2; ring
  have r := pm (abs_of_pos p).le (n.trans (mul_le_mul_of_nonneg_left d (by norm_num)))
  rw [← q] at r
  have he' := he.trans (mul_le_mul_of_nonneg_right (by linarith only [hε] : _ ≤ (1 / 100000 : ℝ)) e0)
  have T : (2 : ℝ) ^ t ≤ 100001 / 100000 * e := by linarith only [(abs_le.1 he').1]
  have r2 := r.trans (mul_le_mul_of_nonneg_right T (by positivity))
  have s := abs_sub (e - (2 : ℝ) ^ t) ((2 : ℝ) ^ X - (2 : ℝ) ^ t)
  rw [sub_sub_sub_cancel_right] at s
  have k1 := mul_nonneg hκ0 e0
  have k2 := mul_nonneg hε0 e0
  have k3 := mul_le_mul_of_nonneg_right hρ e0
  linarith only [r2, s, he, e0, k1, k2, k3]

/-! ### The ranges -/

/-- The test of a range of `sz` words of `t + 3·2^44` from `lo`. -/
def rng (lo sz : BitVec 64) (t : Binary64) : Bool :=
  decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + d64 wS)) - lo).toNat < sz.toNat)

/-- Normal results: from `-126` up to `127`. -/
def loN : BitVec 64 := 0x42c7ffffffffc101#64
def szN : BitVec 64 := 32383#64
/-- From `-153` up to `129`. -/
def loA : BitVec 64 := 0x42c7ffffffffb380#64
def szA : BitVec 64 := 36096#64

/-- **The kernel** from `-153` up to `129`. -/
theorem fk_spec {T : List (BitVec 64)} (hT : p0TabOK T = true) (nf : Bool) {S : Poly} {κ ε ρ L X : ℝ} (hS : TierOK S κ ε)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 16) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 17)
    (hρ : 120 * κ + 102 / 100 * ε + 1 / 2 ^ 42 ≤ ρ) {t : Binary64} {Y g : ℝ} (ft : Fin64 t)
    (hX : |X - Y * L| ≤ 1 / 2 ^ 51 * |Y * L|) (H : TOK X Y L κ (val t) g) (h : rng loA szA t = true) :
    EPN ρ X (fkEP S.P (fkExp T) t nf) := by
  obtain ⟨f, e0, t1, t2, err⟩ := fkEP_gen hT nf hS.p hε ft (K := -153) (β := 1 / 2 ^ 47) (a := -19584)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (of_decide_eq_true h)
  rw [show szA.toNat = 36096 from rfl] at t2
  push_cast at t1 t2
  exact ⟨f, e0, comb hκ0 hκ hε0 hε hρ hX H (abs_le.2 ⟨by linarith only [t1], by linarith only [t2]⟩) e0.le
    (err.trans (mul_le_mul_of_nonneg_right (by linarith only []) e0.le))⟩

/-- Where the test of the normal results passes. -/
theorem fkN_spec {T : List (BitVec 64)} (hT : p0TabOK T = true) (nf : Bool) {S : Poly} {κ ε ρ L X : ℝ} (hS : TierOK S κ ε)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 16) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 17)
    (hρ : 120 * κ + 102 / 100 * ε + 1 / 2 ^ 42 ≤ ρ) {t : Binary64} {Y g : ℝ} (ft : Fin64 t)
    (hX : |X - Y * L| ≤ 1 / 2 ^ 51 * |Y * L|) (H : TOK X Y L κ (val t) g) (h : rng loN szN t = true) :
    EOK ρ X (fkEP S.P (fkExp T) t nf) := by
  obtain ⟨f, e0, t1, t2, err⟩ := fkEP_gen hT nf hS.p hε ft (K := -126) (β := 1 / 2 ^ 47) (a := -16127)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (of_decide_eq_true h)
  rw [show szN.toNat = 32383 from rfl] at t2
  push_cast at t1 t2
  obtain ⟨b1, b2⟩ := fkEP_ends (err.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hε] : _ ≤ (1 / 10000 : ℝ)) e0.le)) (by linarith only [t1]) (by linarith only [t2])
  exact ⟨f, b1, b2, comb hκ0 hκ hε0 hε hρ hX H (abs_le.2 ⟨by linarith only [t1], by linarith only [t2]⟩) e0.le
    (err.trans (mul_le_mul_of_nonneg_right (by linarith only []) e0.le))⟩

end Mathri.Pow.F32.Fast
