/-
The binary64 kernels of `erf⁻¹` behind `erfinv`, `erfcinv` and `ndtri`: their model and their error.

* `cenK t = t·(c₀ + v·(c₁ + …))`, `v = t² - 1/8`: `erf⁻¹ t` for `|t| ≤ 1/2` (`cenK_spec`);
* `tailK s`: `erfc⁻¹ (e^(-s))` for `11/16 ≤ s < 1024`, from the row of the table that the top bits of
  the word of `s` choose: `v = s·2^(2-e) - C`, then `c₀ + v·(c₁ + …)` (`tailK_spec`, for an `s`
  within an ulp of the logarithm).

They are within `3.4·2^-53` and `3.95·2^-53` of the result, relatively. The polynomials come from the certificates
of `Mathri.Special.Erfinv.Check`; `rowOK` and `cenOK` compare the rounded coefficients with them and add up
the roundings.
-/
module

public import Mathri.Special.Erfinv.Check
public import Mathri.Erf.F32.Poly
public import Mathri.Exp10m1.Horner
public import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Erf (dq isFinW decodes_dq forall₂_dq hornerR_eq_pv)
open Mathri.Exp10m1 (hornerM hornerR hornerE hornerB hornerM_err hornerR_le hornerBE_le hornerB_nonneg
  hornerE_nonneg)

set_option exponentiation.threshold 2000

/-! ## `c₀ + v·(c₁ + …)` -/

/-- `c₀ + v·(c₁ + …)`, the last two operations apart. -/
def polyK (v : Binary64) (w0 : ℕ) (ws : List ℕ) : Binary64 := f64w w0 + v * hornerM .nearest v ws

/-- The roundings of `polyK` but the last. -/
def polyE (r : ℚ) (cs : List ℚ) : ℚ :=
  r * hornerE r cs + r * (hornerB r cs + hornerE r cs) / 2 ^ 53 + 1 / 2 ^ 1000

/-- The checks of the words. -/
def wordsOK (w0 : ℕ) (ws : List ℕ) : Bool :=
  isFinW w0 && decide (|dq w0| ≤ 100) && ws.all isFinW && decide (0 < ws.length) &&
    (ws.map dq).all fun c => decide (|c| ≤ 8)

theorem polyK_spec {v : Binary64} {r : ℚ} {w0 : ℕ} {ws : List ℕ} (h : wordsOK w0 ws = true)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (fv : Fin64 v) (hv : |val v| ≤ r) :
    Fin64 (polyK v w0 ws) ∧ ∀ y B : ℝ, |pv (dq w0 :: ws.map dq) (val v) - y| ≤ B →
      |val (polyK v w0 ws) - y| ≤ u * (|y| + (B + polyE r (ws.map dq))) + η +
        (B + polyE r (ws.map dq)) := by
  simp only [wordsOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h0b⟩, hws⟩, hl⟩, h8⟩ := h
  obtain ⟨f0, v0⟩ := of_decodes (decodes_dq h0)
  have h8' : ∀ c ∈ ws.map dq, |c| ≤ 8 := fun c hc => of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hne : ws.map dq ≠ [] := by
    intro e; rw [List.map_eq_nil_iff] at e; rw [e] at hl; exact absurd hl (by simp)
  obtain ⟨fT, eT⟩ := hornerM_err .nearest hr0 hr fv hv (forall₂_dq hws) h8' hne
  have hB := hornerR_le hr0 hv (ws.map dq)
  obtain ⟨hB16, hE1⟩ := hornerBE_le r hr0 hr _ h8'
  have hB16' : (hornerB r (ws.map dq) : ℝ) ≤ 16 := by exact_mod_cast hB16
  have hE1' : (hornerE r (ws.map dq) : ℝ) ≤ 1 := by exact_mod_cast hE1
  unfold polyK
  set T := hornerM .nearest v ws
  set cs := ws.map dq
  have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hr' : (r : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hr; push_cast at this; exact this
  have hT : |val T| ≤ hornerB r cs + hornerE r cs := by
    have := abs_sub_abs_le_abs_sub (val T) (hornerR (val v) cs); linarith only [this, eT, hB]
  obtain ⟨fm, em, am⟩ := rn_mul fv fT (hv.trans hr') (hT.trans (add_le_add hB16' hE1')) (by norm_num)
  have h0b' : |val (f64w w0)| ≤ 100 := by
    rw [v0]; have := (Rat.cast_le (K := ℝ)).2 h0b; push_cast at this; exact this
  obtain ⟨fa, ea, -⟩ := rn_add f0 fm h0b' am (by norm_num)
  refine ⟨fa, fun y B hy => ?_⟩
  -- the sum before its rounding
  have hvT : |val v * val T| ≤ r * (hornerB r cs + hornerE r cs) := pm hv hT
  have hp : |val (f64w w0) + val (v * T) - y| ≤ B + polyE r cs := by
    have e : val (f64w w0) + val (v * T) - y = (pv (dq w0 :: cs) (val v) - y) +
        (val (v * T) - val v * val T) + val v * (val T - hornerR (val v) cs) := by
      rw [v0, pv_cons, hornerR_eq_pv]; ring
    have h1 : |val v * (val T - hornerR (val v) cs)| ≤ r * hornerE r cs := pm hv eT
    have h2 : u * |val v * val T| ≤ u * (r * (hornerB r cs + hornerE r cs)) :=
      mul_le_mul_of_nonneg_left hvT (by positivity)
    have h3 : η ≤ 1 / 2 ^ 1000 := by
      rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h4 : (polyE r cs : ℝ) = r * hornerE r cs + u * (r * (hornerB r cs + hornerE r cs)) +
        1 / 2 ^ 1000 := by
      unfold polyE; rw [u_eq]; push_cast; ring
    rw [e, h4]
    have a1 := abs_add_le ((pv (dq w0 :: cs) (val v) - y) + (val (v * T) - val v * val T))
      (val v * (val T - hornerR (val v) cs))
    have a2 := abs_add_le (pv (dq w0 :: cs) (val v) - y) (val (v * T) - val v * val T)
    generalize η = et at em h3
    generalize (1 : ℝ) / 2 ^ 1000 = tt at h3 ⊢
    generalize u = uu at em h2 ⊢
    linarith only [a1, a2, h1, h2, h3, hy, em]
  exact (err_rnd (by positivity) ea hp).trans (le_of_eq (by ring))

/-! ## The center -/

/-- `erf⁻¹ t` for `|t| ≤ 1/2`. -/
def cenK (Z : List ℕ) (t : Binary64) : Binary64 :=
  t * polyK (t * t - f64w 0x3fc0000000000000) (Z.getD 0 0) (Z.drop 1)

/-- The radius of the center's polynomial, `1/8` and a rounding. -/
def cR : ℚ := 1 / 8 + 1 / 2 ^ 40

/-- The checks of the center's words `Z` against its certificate. -/
def cenOK (Z : List ℕ) (e : CCell) : Bool :=
  let S := pshift e.R (1 / 8)
  let cs := dq (Z.getD 0 0) :: (Z.drop 1).map dq
  let B := pabs (padd S (psmul (-1) cs)) (1 / 8) + plip cs cR / 2 ^ 53 + polyE cR ((Z.drop 1).map dq)
  let w := 7 * (e.b + 5 * e.L)
  e.ok && wordsOK (Z.getD 0 0) (Z.drop 1) && decide (e.r = 1 / 2) &&
    decide ((pabs S (1 / 8) + B) / 2 ^ 53 + 1 / 2 ^ 1000 + B + w ≤ 21 / 10 / 2 ^ 53) &&
    decide (22 / 25 + w ≤ plow S (1 / 8)) && decide (pabs S (1 / 8) ≤ 1)

theorem erfInv_abs_lt {t : ℝ} (ht : |t| ≤ 1 / 2) : |erfInv t| ≤ 1 := by
  have h1 : |t| < 1 := by linarith only [ht]
  have h : (1 : ℝ) / 2 ≤ erf 1 := by
    have := half_le_erf (x := 1 / 2) (by norm_num) le_rfl
    have h2 := erfc_le_exp_neg_sq (x := 1) le_rfl
    have h3 : Real.exp (-1 ^ 2) ≤ 1 / 2 := by
      have := exp_neg_natCast_le_one_div_two_pow 1; norm_num at this ⊢; exact this
    unfold erfc at h2; linarith only [h2.trans h3]
  obtain ⟨a, b⟩ := abs_le.1 ht
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [le_erfInv_iff h1, erf_neg]; linarith only [h, a]
  · rw [erfInv_le_iff h1]; linarith only [h, b]

theorem cenK_spec {Z : List ℕ} {e : CCell} (h : cenOK Z e = true) {t : Binary64} (ft : Fin64 t)
    (ht : |val t| ≤ 1 / 2) :
    Fin64 (cenK Z t) ∧
      |val (cenK Z t) - erfInv (val t)| ≤ 34 / 10 * u * |erfInv (val t)| + η := by
  simp only [cenOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hok, hw⟩, hr⟩, hB⟩, hlo⟩, hhi⟩ := h
  have hC := CCell.spec hok (t := val t) (by rw [hr]; push_cast; exact ht)
  set S := pshift e.R (1 / 8) with hS
  set cs := dq (Z.getD 0 0) :: (Z.drop 1).map dq with hcs
  set w : ℚ := 7 * (e.b + 5 * e.L) with hwd
  -- `v`
  obtain ⟨f8, v8⟩ := of_decodes (w := 0x3fc0000000000000) (q := 1 / 8) (by decide +kernel)
  obtain ⟨fz, ez, az⟩ := rn_mul ft ft ht ht (by norm_num)
  obtain ⟨fv, ev, -⟩ := rn_sub fz f8 az (B := 1) (by rw [v8]; norm_num) (by norm_num)
  have htt : |val t * val t| ≤ 1 / 4 := by have := pm ht ht; linarith only [this]
  have ev' := weaken_η ev
  have ez' := weaken_η ez
  rw [v8] at ev'
  push_cast at ev'
  set v := t * t - f64w 0x3fc0000000000000 with hvd
  have hsq0 : 0 ≤ val t * val t := mul_self_nonneg _
  have hsq1 : val t * val t ≤ 1 / 4 := (le_abs_self _).trans htt
  have hzz : |val (t * t) - val t * val t| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200 := by linarith only [ez', htt]
  have h18 : |val (t * t) - 1 / 8| ≤ 1 / 8 + 1 / 2 ^ 54 := by
    obtain ⟨a, b⟩ := abs_le.1 hzz
    rw [abs_le]; constructor <;> linarith only [a, b, hsq0, hsq1]
  have hdv : |(val t ^ 2 - 1 / 8) - val v| ≤ 1 / 2 ^ 53 := by
    obtain ⟨a, b⟩ := abs_le.1 hzz
    obtain ⟨c, d⟩ := abs_le.1 (ev'.trans (add_le_add_left (mul_le_mul_of_nonneg_left h18 (by norm_num)) _))
    rw [abs_le]; constructor <;> linarith only [a, b, c, d]
  have hvt : |val t ^ 2 - 1 / 8| ≤ ((1 / 8 : ℚ) : ℝ) := by
    push_cast; rw [abs_le]; constructor <;> linarith only [hsq0, hsq1]
  have hvt' : |val t ^ 2 - 1 / 8| ≤ (cR : ℝ) := hvt.trans (by unfold cR; push_cast; norm_num)
  have hvr : |val v| ≤ (cR : ℝ) := by
    push_cast at hvt
    have a := abs_sub_abs_le_abs_sub (val v) (val t ^ 2 - 1 / 8)
    have b := abs_sub_comm (val v) (val t ^ 2 - 1 / 8)
    unfold cR; push_cast; linarith only [a, b, hdv, hvt]
  obtain ⟨fq, eq⟩ := polyK_spec hw (r := cR) (by unfold cR; norm_num) (by unfold cR; norm_num) fv hvr
  -- the polynomials
  have hRS : pv e.R (val t ^ 2) = pv S (val t ^ 2 - 1 / 8) := by
    rw [hS, pv_pshift]; congr 1; push_cast; ring
  have h1 : |pv S (val t ^ 2 - 1 / 8) - pv cs (val t ^ 2 - 1 / 8)| ≤
      pabs (padd S (psmul (-1) cs)) (1 / 8) := by
    have := abs_pv_le hvt (padd S (psmul (-1) cs))
    rw [pv_padd, pv_psmul] at this
    rwa [show ((-1 : ℚ) : ℝ) * pv cs (val t ^ 2 - 1 / 8) = -pv cs (val t ^ 2 - 1 / 8) by push_cast; ring,
      ← sub_eq_add_neg] at this
  have h2 := abs_pv_sub_le hvt' hvr cs
  have hpl : (0 : ℝ) ≤ plip cs cR := by exact_mod_cast plip_nonneg (by unfold cR; norm_num) cs
  have h3 : |pv cs (val v) - pv e.R (val t ^ 2)| ≤
      pabs (padd S (psmul (-1) cs)) (1 / 8) + plip cs cR / 2 ^ 53 := by
    rw [hRS]
    have a := abs_sub_le (pv cs (val v)) (pv cs (val t ^ 2 - 1 / 8)) (pv S (val t ^ 2 - 1 / 8))
    have a1 := abs_sub_comm (pv cs (val v)) (pv cs (val t ^ 2 - 1 / 8))
    have a2 := abs_sub_comm (pv cs (val t ^ 2 - 1 / 8)) (pv S (val t ^ 2 - 1 / 8))
    have b := mul_le_mul_of_nonneg_left hdv hpl
    have c : (plip cs cR : ℝ) * (1 / 2 ^ 53) = plip cs cR / 2 ^ 53 := by ring
    linarith only [a, a1, a2, b, c, h1, h2]
  have h4 := eq _ _ h3
  have hq : |val (polyK v (Z.getD 0 0) (Z.drop 1)) - pv e.R (val t ^ 2)| + w ≤ 21 / 10 * u := by
    have a := abs_pv_le hvt S
    rw [← hRS] at a
    have b := (Rat.cast_le (K := ℝ)).2 hB
    push_cast at b
    have c : η ≤ 1 / 2 ^ 1000 := by
      rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have d := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ u by positivity)
    rw [u_eq] at h4 d ⊢
    linarith only [h4, a, b, c, d]
  set q := polyK v (Z.getD 0 0) (Z.drop 1) with hqd
  have hR1 : |pv e.R (val t ^ 2)| ≤ 1 := by
    rw [hRS]; have a := abs_pv_le hvt S
    exact a.trans (by have := (Rat.cast_le (K := ℝ)).2 hhi; push_cast at this; exact this)
  have hlo' : 22 / 25 + (w : ℝ) ≤ pv e.R (val t ^ 2) := by
    rw [hRS]; have a := plow_le hvt S
    exact le_trans (by have := (Rat.cast_le (K := ℝ)).2 hlo; push_cast at this ⊢; exact this) a
  have hw0 : (0 : ℝ) ≤ w := by
    rcases eq_or_ne (val t) 0 with h0 | h0
    · -- the bounds `b`, `L` are nonnegative
      have hok' := hok
      simp only [CCell.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
      have hL0 := hok'.1.2
      have hb0 : 0 ≤ e.b := by
        have := hok'.2
        have hk := (abs_nonneg _).trans (abs_sub_enclMidK e.k (erfK0Encl_contains e.n))
        have hk' : (0 : ℚ) ≤ (enclMidK e.k (erfK0Encl e.n)).2 := by exact_mod_cast hk
        exact le_trans (add_nonneg (abs_nonneg _) (mul_nonneg hk' (abs_nonneg _))) this
      have : 0 ≤ w := by rw [hwd]; positivity
      exact_mod_cast this
    · have := (abs_nonneg _).trans hC
      by_contra hneg
      push Not at hneg
      have h0' := abs_pos.2 h0
      have := mul_neg_of_neg_of_pos hneg h0'
      rw [hwd] at this; push_cast at this hC
      linarith only [this, hC, abs_nonneg (val t * pv e.R (val t ^ 2) - erfInv (val t))]
  have hu : u ≤ 1 / 2 ^ 50 := by rw [u_eq]; norm_num
  have hq2 : |val q| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val q) (pv e.R (val t ^ 2))
    linarith only [this, hR1, hq, hw0, hu]
  obtain ⟨fr, er, -⟩ := rn_mul ft fq ht hq2 (by norm_num)
  have hC' : |val t * pv e.R (val t ^ 2) - erfInv (val t)| ≤ w * |val t| := by
    rw [hwd]; push_cast at hC ⊢; exact hC
  refine ⟨fr, ?_⟩
  change |val (t * q) - erfInv (val t)| ≤ _
  set y := erfInv (val t)
  -- `|t|` against `|y|`
  have hty : 22 / 25 * |val t| ≤ |y| := by
    have a := abs_sub_abs_le_abs_sub (val t * pv e.R (val t ^ 2)) y
    rw [abs_mul, abs_of_nonneg (by linarith only [hlo', hw0] : 0 ≤ pv e.R (val t ^ 2))] at a
    have b := mul_le_mul_of_nonneg_left hlo' (abs_nonneg (val t))
    linarith only [a, b, hC']
  have hd : |val t * val q - y| ≤ 21 / 10 * u * |val t| := by
    have e1 : val t * val q - y = val t * (val q - pv e.R (val t ^ 2)) +
        (val t * pv e.R (val t ^ 2) - y) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have b := mul_le_mul_of_nonneg_left hq (abs_nonneg (val t))
    linarith only [b, hC']
  have hfin := err_rnd (show (0 : ℝ) ≤ u by positivity) er hd
  have a1 : 21 / 10 * u * |val t| ≤ 21 / 10 * u * (25 / 22 * |y|) :=
    mul_le_mul_of_nonneg_left (by linarith only [hty]) (by positivity)
  have a2 : u * (21 / 10 * u * (25 / 22 * |y|)) ≤ u * (1 / 100 * |y|) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right hu (abs_nonneg y)
    linarith only [this, abs_nonneg y]
  have a3 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ u by positivity)
  have a4 : 0 ≤ u * |y| := by positivity
  linarith only [hfin, a1, a2, a3, a4]

/-! ## The tail -/

/-- The word `k` of the row `i`. -/
def tw (T : List (BitVec 64)) (i k : ℕ) : ℕ := (T.getD (16 * i + k) 0).toNat

/-- The words `c₁ … c₁₂` of the row `i`. -/
def rowW (T : List (BitVec 64)) (i : ℕ) : List ℕ := (List.range 12).map fun k => tw T i (k + 3)

/-- The row of `s`. -/
def rowI (s : Binary64) : ℕ := ExecFloat.Binary.toNatBits s / 2 ^ 49 - 8176

/-- `erfc⁻¹ (e^(-s))`, from the row `i`. -/
def tailR (T : List (BitVec 64)) (i : ℕ) (s : Binary64) : Binary64 :=
  polyK (s * f64w (tw T i 0) - f64w (tw T i 1)) (tw T i 2) (rowW T i)

/-- `erfc⁻¹ (e^(-s))`. -/
def tailK (T : List (BitVec 64)) (s : Binary64) : Binary64 := tailR T (rowI s) s

/-- `κ` of the row `i`. -/
def rκ (i : ℕ) : ℚ := 2 ^ (i / 8) / 4
/-- The middle of the row `i`. -/
def rC (i : ℕ) : ℚ := 2 + (2 * (i % 8 : ℕ) + 1) / 8

/-- The checks of the row `i` against its certificate `e`. -/
def rowOK (T : List (BitVec 64)) (i : ℕ) (e : TCell) : Bool :=
  let cs := dq (tw T i 2) :: (rowW T i).map dq
  let E := 4 * (e.a + (e.b + 5 * e.L))
  let B := E + pabs (padd e.P (psmul (-1) cs)) e.r +
    plip e.P e.r * ((e.C + e.r) / 2 ^ 52 + 1 / 2 ^ 54) + polyE e.r ((rowW T i).map dq)
  e.okD && decodes (tw T i 0) (1 / e.κ) && decodes (tw T i 1) e.C && wordsOK (tw T i 2) (rowW T i) &&
    decide (e.κ = rκ i) && decide (|e.C - rC i| + 1 / 2 ^ 40 ≤ e.r - 1 / 8) && decide (e.r ≤ 1 / 4) &&
    decide (e.C ≤ 5) && decide (2 / 5 + E ≤ plow e.P e.r) && decide (0 ≤ E) &&
    decide (B ≤ 29 / 10 / 2 ^ 53 * (plow e.P e.r - E))

/-- Scaling by a power of two is exact away from the ends. -/
theorem onGrid_scale {x : ℝ} (hx : OnGrid x) (h : 1 / 2 ≤ |x|) (k : ℤ) (hk : -900 ≤ k) :
    OnGrid (x * 2 ^ k) := by
  obtain ⟨m, e, hxe, hm, he⟩ := hx
  have he' : -54 ≤ e := by
    by_contra hlt
    push Not at hlt
    have h1 : |x| ≤ 2 ^ (53 : ℤ) * 2 ^ (-55 : ℤ) := by
      rw [hxe, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ e by positivity)]
      refine mul_le_mul ?_ (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
      have : ((|m| : ℤ) : ℝ) ≤ ((2 ^ 53 : ℤ) : ℝ) := Int.cast_le.2 hm.le
      rw [Int.cast_abs] at this; push_cast at this
      norm_num; exact this
    norm_num at h1
    linarith only [h, h1]
  exact ⟨m, e + k, by rw [hxe, zpow_add₀ (by norm_num)]; ring, hm, by omega⟩

/-- The row of `11/16 ≤ s < 1024` holds `s`. -/
theorem rowI_spec {s : Binary64} (fs : Fin64 s) (h0 : 11 / 16 ≤ val s) (h1 : val s < 1024) :
    3 ≤ rowI s ∧ rowI s < 88 ∧ |val s / rκ (rowI s) - rC (rowI s)| ≤ 1 / 8 := by
  have hpos : 0 < val s := by linarith only [h0]
  have habs : |val s| = val s := abs_of_pos hpos
  set W := ExecFloat.Binary.toNatBits s with hW
  have hlt := toNatBits_lt64 s
  have hsg : W < 2 ^ 63 := by
    by_contra hge
    have := (val_word_sign s fs).2.1 (by omega)
    linarith only [this, hpos]
  have hmod : W % 2 ^ 63 = W := Nat.mod_eq_of_lt hsg
  -- the word lies between those of `11/16` and `1024`
  have w0 : 0x3fe6000000000000 ≤ W := by
    by_contra hge
    have := (word_cmp fs (c := 0x3fe6000000000000) (by norm_num)).1 (by rw [hmod]; omega)
    have e : wordAbs 0x3fe6000000000000 = 11 / 16 := by unfold wordAbs; norm_num
    rw [e, habs] at this; linarith only [this, h0]
  have w1 : W < 0x4090000000000000 := by
    by_contra hge
    have := word_ge fs (c := 0x4090000000000000) (by norm_num) (by rw [hmod]; exact hge)
    have e : wordAbs 0x4090000000000000 = 1024 := by unfold wordAbs; norm_num
    rw [e, habs] at this; linarith only [this, h1]
  have hv := val_word fs (by rw [hmod]; omega)
  rw [hmod, ite_eq_left hsg, one_mul] at hv
  have hi : rowI s = W / 2 ^ 49 - 8176 := rfl
  refine ⟨by omega, by omega, ?_⟩
  set i := rowI s
  obtain ⟨F, hF⟩ : ∃ F, F = W % 2 ^ 52 := ⟨_, rfl⟩
  have hE : W / 2 ^ 52 = 1022 + i / 8 := by omega
  have hF1 : i % 8 * 2 ^ 49 ≤ F := by omega
  have hF2 : F < (i % 8 + 1) * 2 ^ 49 := by omega
  have hq : val s / rκ i = (2 ^ 52 + (F : ℝ)) / 2 ^ 51 := by
    rw [hv]; unfold wordAbs rκ
    rw [hE, ← hF]
    have : ((1022 + i / 8 : ℕ) : ℤ) - 1075 = ((i / 8 : ℕ) : ℤ) - 53 := by push_cast; ring
    rw [this, zpow_sub₀ (by norm_num), zpow_natCast]
    push_cast
    field_simp
    norm_num
    ring
  rw [hq]
  have hF1' : ((i % 8 : ℕ) : ℝ) * 2 ^ 49 ≤ F := by exact_mod_cast hF1
  have hF2' : (F : ℝ) ≤ (((i % 8 : ℕ) : ℝ) + 1) * 2 ^ 49 := by exact_mod_cast hF2.le
  unfold rC
  push_cast
  rw [abs_le]
  constructor
  · linarith only [hF1']
  · linarith only [hF2']

/-- **A checked row**: `s` finite in the row `i`, the exact `σ` within `2^-52·σ + 2^-1074` of it. -/
theorem tailR_spec {T : List (BitVec 64)} {i : ℕ} {e : TCell} (h : rowOK T i e = true)
    (hA : e.okA = true) {s : Binary64} (fs : Fin64 s) (hs0 : 1 / 2 ≤ val s) (hs1 : val s < 1024)
    (hi : |val s / rκ i - rC i| ≤ 1 / 8) {σ : ℝ}
    (hσ : |val s - σ| ≤ 1 / 2 ^ 52 * σ + 1 / 2 ^ 1074) :
    Fin64 (tailR T i s) ∧ 2 / 5 ≤ erfcInv (Real.exp (-σ)) ∧
      |val (tailR T i s) - erfcInv (Real.exp (-σ))| ≤
        395 / 100 * u * erfcInv (Real.exp (-σ)) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hq⟩, hC⟩, hw⟩, hκi⟩, hCr⟩, hr4⟩, hC5⟩, hlo⟩, hE0⟩, hB⟩ := h
  have hD' := hD
  simp only [TCell.okD, Bool.and_eq_true, decide_eq_true_eq] at hD'
  have hκ0 : 0 < e.κ := hD'.1.1.1.1.1.1.1
  have hr0 : 0 < e.r := hD'.1.1.1.1.1.1.2
  obtain ⟨fq, vq⟩ := of_decodes hq
  obtain ⟨fC, vC⟩ := of_decodes hC
  set cs := dq (tw T i 2) :: (rowW T i).map dq with hcs
  set E : ℚ := 4 * (e.a + (e.b + 5 * e.L)) with hEd
  have hκ : (0 : ℝ) < e.κ := by exact_mod_cast hκ0
  have hκ4 : (1 : ℝ) / 4 ≤ e.κ := by
    rw [hκi]; unfold rκ; push_cast
    have : (1 : ℝ) ≤ 2 ^ (i / 8) := one_le_pow₀ (by norm_num)
    linarith only [this]
  have hr0' : (0 : ℝ) < e.r := by exact_mod_cast hr0
  have hr4' : (e.r : ℝ) ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hr4; push_cast at this; exact this
  have hC5' : (e.C : ℝ) ≤ 5 := by exact_mod_cast hC5
  have hCr' : |(e.C : ℝ) - rC i| + 1 / 2 ^ 40 ≤ e.r - 1 / 8 := by
    have := (Rat.cast_le (K := ℝ)).2 hCr; push_cast at this; exact this
  -- the exact scaling
  have vq' : val (f64w (tw T i 0)) = 2 ^ (2 - ((i / 8 : ℕ) : ℤ)) := by
    rw [vq, hκi]; unfold rκ
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; push_cast; field_simp; norm_num
  have hq4 : |val (f64w (tw T i 0))| ≤ 4 := by
    rw [vq]; push_cast
    rw [abs_of_pos (by positivity), div_le_iff₀ hκ]; linarith only [hκ4]
  have hsa : |val s| ≤ 1024 := by rw [abs_of_pos (by linarith only [hs0])]; exact hs1.le
  obtain ⟨fm, -, am⟩ := rn_mul fs fq hsa hq4 (by norm_num)
  have hi8 : ((i / 8 : ℕ) : ℤ) ≤ 12 := by
    by_contra hge
    push Not at hge
    have h1 : (2 : ℝ) ^ 13 ≤ 2 ^ (i / 8) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : val s / rκ i < 1 := by
      rw [div_lt_one (by rw [← hκi]; exact hκ)]
      unfold rκ; push_cast; norm_num at h1 ⊢; linarith only [h1, hs1]
    have h3 := (abs_le.1 hi).1
    have h4 : (2 : ℝ) ≤ rC i := by
      have : (0 : ℝ) ≤ ((i % 8 : ℕ) : ℝ) := Nat.cast_nonneg _
      unfold rC; push_cast; linarith only [this]
    linarith only [h2, h3, h4]
  have vm : val (s * f64w (tw T i 0)) = val s / e.κ := by
    rw [mul_exact fm (by
      rw [vq']
      exact onGrid_scale (onGrid_val fs) (by rw [abs_of_pos (by linarith only [hs0])]; exact hs0) _ (by omega)), vq]
    push_cast; ring
  rw [← hκi] at hi
  -- `v`
  have hm : |val s / e.κ - e.C| ≤ e.r - 1 / 2 ^ 40 := by
    have := abs_sub_le (val s / e.κ) (rC i) e.C
    have b := abs_sub_comm (rC i : ℝ) e.C
    linarith only [this, b, hi, hCr']
  have hCa : |val (f64w (tw T i 1))| ≤ 5 := by
    rw [vC]
    have h4 : (0 : ℝ) ≤ e.C := by
      have : (1 : ℝ) / 2 ≤ e.κ * (e.C - e.r) := by
        have := (Rat.cast_le (K := ℝ)).2 hD'.1.1.1.1.1.2; push_cast at this; exact this
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_pos_of_neg hκ (by linarith only [hneg, hr0'] : (e.C : ℝ) - e.r < 0)
      linarith only [this, ‹(1 : ℝ) / 2 ≤ e.κ * (e.C - e.r)›]
    rw [abs_of_nonneg h4]; exact hC5'
  obtain ⟨fv, ev, -⟩ := rn_sub fm fC am hCa (by norm_num)
  have ev' := weaken_η ev
  rw [vm, vC] at ev'
  set v := s * f64w (tw T i 0) - f64w (tw T i 1) with hvd
  have hv1 : |val v - (val s / e.κ - e.C)| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200 := by
    linarith only [ev', hm, hr4', (by norm_num : (0 : ℝ) < 1 / 2 ^ 40)]
  have hv : |val v| ≤ e.r := by
    have := abs_sub_abs_le_abs_sub (val v) (val s / e.κ - e.C)
    linarith only [this, hv1, hm, (by norm_num : (1 : ℝ) / 2 ^ 55 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 40)]
  -- the exact point `v'` of `σ`
  set v' := σ / e.κ - e.C with hv'
  have hδ : |v' - (val s / e.κ - e.C)| ≤ (e.C + e.r) / 2 ^ 52 := by
    have e1 : v' - (val s / e.κ - e.C) = -((val s - σ) / e.κ) := by rw [hv']; ring
    rw [e1, abs_neg, abs_div, abs_of_pos hκ]
    have hms : val s / e.κ ≤ e.C + e.r - 1 / 2 ^ 40 := by linarith only [(abs_le.1 hm).2]
    have hσs : σ ≤ val s * (1 + 1 / 2 ^ 51) := by
      have := (abs_le.1 hσ).1
      have h2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 200 := by
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      nlinarith only [this, hs0, h2]
    have h3 : |val s - σ| / e.κ ≤ (1 / 2 ^ 52 * (val s * (1 + 1 / 2 ^ 51)) + 1 / 2 ^ 1074) / e.κ :=
      div_le_div_of_nonneg_right (hσ.trans (by linarith only [hσs])) hκ.le
    have h4 : (1 / 2 ^ 52 * (val s * (1 + 1 / 2 ^ 51)) + 1 / 2 ^ 1074) / e.κ =
        1 / 2 ^ 52 * (1 + 1 / 2 ^ 51) * (val s / e.κ) + 1 / 2 ^ 1074 / e.κ := by ring
    have h5 : (1 : ℝ) / 2 ^ 1074 / e.κ ≤ 1 / 2 ^ 200 := by
      rw [div_le_iff₀ hκ]
      have h2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 202 := by
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have h6 := mul_le_mul_of_nonneg_left hκ4 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 200)
      linarith only [h2, h6, (by norm_num : (1 : ℝ) / 2 ^ 202 = 1 / 2 ^ 200 * (1 / 4))]
    have h7 := mul_le_mul_of_nonneg_left hms (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52 * (1 + 1 / 2 ^ 51))
    rw [h4] at h3
    linarith only [h3, h5, h7, hC5', hr4']
  have hdv : |v' - val v| ≤ (e.C + e.r) / 2 ^ 52 + 1 / 2 ^ 54 := by
    have := abs_sub_le v' (val s / e.κ - e.C) (val v)
    have b := abs_sub_comm (val s / e.κ - e.C : ℝ) (val v)
    linarith only [this, b, hδ, hv1]
  have hvr : |v'| ≤ e.r := by
    have := abs_sub_abs_le_abs_sub v' (val s / e.κ - e.C)
    linarith only [this, hδ, hm, hC5', hr4']
  have hsv : (e.κ : ℝ) * (e.C + v') = σ := by rw [hv']; field_simp; ring
  have hcell := TCell.spec hD hA hvr
  have hE4 : 4 * ((e.a + (e.b + 5 * e.L) : ℚ) : ℝ) = E := by rw [hEd]; push_cast; ring
  rw [hsv, hE4] at hcell
  set y := erfcInv (Real.exp (-σ)) with hy
  -- the polynomials
  have h1 : |pv e.P (val v) - pv cs (val v)| ≤ pabs (padd e.P (psmul (-1) cs)) e.r := by
    have := abs_pv_le hv (padd e.P (psmul (-1) cs))
    rw [pv_padd, pv_psmul] at this
    rwa [show ((-1 : ℚ) : ℝ) * pv cs (val v) = -pv cs (val v) by push_cast; ring,
      ← sub_eq_add_neg] at this
  have hpl : (0 : ℝ) ≤ plip e.P e.r := by exact_mod_cast plip_nonneg hr0.le e.P
  have h2 := (abs_pv_sub_le hvr hv e.P).trans (mul_le_mul_of_nonneg_left hdv hpl)
  have h3 : |pv cs (val v) - y| ≤ E + pabs (padd e.P (psmul (-1) cs)) e.r +
      plip e.P e.r * ((e.C + e.r) / 2 ^ 52 + 1 / 2 ^ 54) := by
    have a := abs_sub_le (pv cs (val v)) (pv e.P (val v)) y
    have b := abs_sub_le (pv e.P (val v)) (pv e.P v') y
    have a1 := abs_sub_comm (pv cs (val v)) (pv e.P (val v))
    have b1 := abs_sub_comm (pv e.P (val v)) (pv e.P v')
    linarith only [a, b, a1, b1, h1, h2, hcell]
  obtain ⟨fr, er⟩ := polyK_spec hw hr0.le (hr4.trans (by norm_num)) fv hv
  have h4 := er _ _ h3
  -- `y` from below
  have hyl : (plow e.P e.r : ℝ) - E ≤ y := by
    have a := plow_le hvr e.P
    linarith only [a, (abs_le.1 hcell).2]
  have hlo' : 2 / 5 + (E : ℝ) ≤ plow e.P e.r := by
    have := (Rat.cast_le (K := ℝ)).2 hlo; push_cast at this ⊢; exact this
  have hy0 : 2 / 5 ≤ y := by linarith only [hyl, hlo']
  refine ⟨fr, hy0, ?_⟩
  change |val (polyK v _ _) - y| ≤ _
  have hB' := (Rat.cast_le (K := ℝ)).2 hB
  push_cast at hB'
  rw [abs_of_pos (by linarith only [hy0] : 0 < y)] at h4
  set Bs : ℝ := E + pabs (padd e.P (psmul (-1) cs)) e.r +
      plip e.P e.r * ((e.C + e.r) / 2 ^ 52 + 1 / 2 ^ 54) + polyE e.r ((rowW T i).map dq) with hBs
  have hBy : Bs ≤ 29 / 10 * (1 / 2 ^ 53) * y := by
    refine hB'.trans ?_
    calc _ ≤ 29 / 10 / 2 ^ 53 * y := mul_le_mul_of_nonneg_left hyl (by positivity)
      _ = _ := by ring
  have hη := η_le
  rw [u_val] at h4 ⊢
  have k1 : 1 / 2 ^ 53 * Bs ≤ 1 / 2 ^ 53 * (29 / 10 * (1 / 2 ^ 53) * y) :=
    mul_le_mul_of_nonneg_left hBy (by positivity)
  linarith only [h4, k1, hBy, hη, hy0]

end Mathri.Special.Erfinv
