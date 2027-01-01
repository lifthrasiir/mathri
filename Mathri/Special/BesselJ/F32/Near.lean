/-
The binary32 `Y₀` and `Y₁` below `1/2` in binary64: with `s = x²` and two polynomials `a`, `b` of degree 4,

    Y₀ = log x·a(s) + b(s),   Y₁ = x·(log x·a(s) + b(s)) - (2/π)/x

(`smY`, `smYIR`). `yOK` checks the coefficients, and `smY_spec` gives the value within `2^-27` relatively.
-/
module

public import Mathri.Special.BesselJ.Small
public import Mathri.Special.BesselK.F32.Small
public import Mathri.Special.BesselK.Const
import Mathri.Special.BesselJ.F32.FarErr
import Mathri.F64.Exact
import Mathri.F64.ModeDiv
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Poly Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32
  Mathri.Special.BesselK.F32 Mathri.Special.BesselK FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `-2/π`. -/
def wC : ℕ := 0xbfe45f306dc9c883
def cQ : ℚ := 5734161139222659 / 2 ^ 53

/-- The value, `0 < x < 1/2`, in the mode `m`, around the logarithm `L` of `x`. -/
def smY (m : Mode) (fma : Bool) (n : ℕ) (A B : List ℕ) (L x : Binary64) : Binary64 :=
  let s := mul64M m x x
  let a := farPM m fma A s
  let b := farPM m fma B s
  let w := maM m fma L a b
  if n = 0 then w else maM m fma x w (div64M m (ExecFloat.Binary.ofNatBits wC) x)

/-- `smY`, on `[x, …]`, around the logarithm `lx` of `x` (which finds `[s, x, …]`). -/
def smYIR (fma : Bool) (n : ℕ) (A B : List ℕ) {Γ : List Ty} (lx : Exp (.f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: Γ) .f64 :=
  .let_ "s" (.mul64 (v# 0) (v# 0)) <|
  .let_ "l" lx <|
  .let_ "pa" (.let_ "sa" (v# 1) (farPIR fma A)) <|
  .let_ "pb" (.let_ "sb" (v# 2) (farPIR fma B)) <|
  .let_ "w" (maIR fma (v# 2) (v# 1) (v# 0)) <|
  if n = 0 then v# 0 else maIR fma (v# 5) (v# 0) (.div64 (.f64 wC) (v# 5))

theorem smYIR_eval (m : Mode) (fma : Bool) (n : ℕ) (A B : List ℕ) {Γ : List Ty} (lx : Exp (.f64 :: .f64 :: Γ) .f64) (x l : Binary64)
    (ρ : Env Γ) (h : lx.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (mul64M m x x) (.cons x ρ)) = l) :
    (smYIR fma n A B lx).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = smY m fma n A B l x := by
  unfold smYIR smY
  simp only [Exp.evalM, Env.get, farPIR_evalM, maIR_evalM, h]
  split_ifs with h0
  · simp only [Exp.evalM, Env.get]
  · simp only [Exp.evalM, Env.get, maIR_evalM]

/-- `gK`, rounded. -/
def gQ : ℚ := mkRat Const.G.m (2 ^ 280)

/-- `p(a + u)` as a polynomial in `u`: about the centre, the alternating error of a minimax polynomial has small coefficients. -/
def psh (a : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: p => let q := psh a p; padd (c :: q) (psmul a q)

theorem pv_psh (a : ℚ) (u : ℝ) : ∀ p : List ℚ, pv (psh a p) u = pv p (a + u)
  | [] => rfl
  | c :: p => by simp only [psh, pv_padd, pv_psmul, pv_cons, pv_psh a u p]; ring

/-- The check of the words. -/
def yOK (n : ℕ) (A B : List ℕ) : Bool :=
  wordsOK 120 A (A.map (wz 120)) && wordsOK 120 B (B.map (wz 120)) && decide (A.length ≤ 8) && decide (B.length ≤ 8) &&
  decide (l1 (A.map (wz 120)) ≤ 2 ^ 120) && decide (l1 (B.map (wz 120)) ≤ 2 ^ 120) &&
  decide (pabs (psh (1 / 8) (padd (rl A) (psmul (-1) (if n = 0 then psmul cQ n0 else psmul (cQ / 2) n1)))) (1 / 8) ≤ 1 / 2 ^ 36) &&
  decide (pabs (psh (1 / 8) (padd (rl B) (psmul (-1) (if n = 0 then yB0 cQ gQ else yB1 cQ gQ)))) (1 / 8) ≤ 1 / 2 ^ 36)

theorem near_ok {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) : Near x cQ gQ := by
  have hg := Const.G_ok
  have hG : |gK - gQ| ≤ 1 / 2 ^ 50 := by
    have h2 : (Const.G.r : ℝ) ≤ 2 ^ 230 := by exact_mod_cast (by decide +kernel : Const.G.r ≤ 2 ^ 230)
    have h3 : |2 ^ 280 * gK - Const.G.m| ≤ 2 ^ 230 := le_trans hg h2
    rw [gQ, mkRat_real]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 280)
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 280), ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 280)]
    refine le_trans (le_of_eq ?_) (h3.trans (by norm_num))
    congr 1; field_simp
  have b1 := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : (111 / 1000 : ℚ) ≤ gQ)
  have b2 := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : gQ ≤ (119 / 1000 : ℚ))
  obtain ⟨g1, g2⟩ := abs_le.1 hG
  push_cast at b1 b2
  refine ⟨h0, h1, ?_, hG, ?_, ?_⟩
  · have h2 := Real.pi_gt_d20
    have h3 := Real.pi_lt_d20
    have p0 := Real.pi_pos
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ p0]; norm_num [cQ] at h3 ⊢; linarith only [h3]
    · rw [sub_le_iff_le_add, div_le_iff₀ p0]; norm_num [cQ] at h2 ⊢; linarith only [h2]
  · norm_num at b1 g1 ⊢; linarith only [b1, g1]
  · norm_num at b2 g2 ⊢; linarith only [b2, g2]

private theorem poly_ok (m : Mode) (fma : Bool) {W : List ℕ} (hW : wordsOK 120 W (W.map (wz 120)) = true) (hl : W.length ≤ 8)
    (h1 : l1 (W.map (wz 120)) ≤ 2 ^ 120) {s : Binary64} {t : ℝ} (fs : Fin64 s) (hs : |val s| ≤ 1) (ht : |t| ≤ 1)
    (e : |val s - t| ≤ 1 / 2 ^ 51) :
    Fin64 (farPM m fma W s) ∧ |val (farPM m fma W s) - pvF (fls W) t| ≤ 1 / 2 ^ 45 ∧ |pvF (fls W) t| ≤ 1 := by
  obtain ⟨w1, -, w3⟩ := wordsOK_spec hW
  have hK : (0 : ℝ) < 2 ^ 120 := by positivity
  have hA : absF (fls W) ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ hK
    rw [w3, mul_one]; exact_mod_cast h1
  obtain ⟨fe, h⟩ := est_ok m fma fs hs ht e le_rfl hl w1 hA (by norm_num)
  refine ⟨fe, h.trans ?_, (abs_pvF_le ht _).trans hA⟩
  norm_num

/-- `w`, near `log x·PA + PB`. -/
private theorem w_err {v L a b l A Bb A' B' : ℝ} (hv : |v - (L * a + b)| ≤ 1 / 2 ^ 50 * (2 * |l| + 2) + 1 / 2 ^ 197)
    (hL : |L - l| ≤ 1 / 2 ^ 32 * |l|) (ha : |a - A| ≤ 1 / 2 ^ 45) (hb : |b - Bb| ≤ 1 / 2 ^ 45)
    (hA : |A| ≤ 1) (hl : 69 / 100 ≤ |l|) (hA' : |A - A'| ≤ 1 / 2 ^ 36) (hB' : |Bb - B'| ≤ 1 / 2 ^ 36) :
    |v - (l * A' + B')| ≤ 1 / 2 ^ 31 * |l| := by
  have e : v - (l * A' + B') = (v - (L * a + b)) + ((L - l) * (a - A) + (L - l) * A + l * (a - A) + l * (A - A') +
    ((b - Bb) + (Bb - B'))) := by ring
  have h1 : |(L - l) * (a - A)| ≤ 1 / 2 ^ 32 * |l| * (1 / 2 ^ 45) := by
    rw [abs_mul]; exact mul_le_mul hL ha (abs_nonneg _) (by positivity)
  have h2 : |(L - l) * A| ≤ 1 / 2 ^ 32 * |l| * 1 := by
    rw [abs_mul]; exact mul_le_mul hL hA (abs_nonneg _) (by positivity)
  have h3 : |l * (a - A)| ≤ |l| * (1 / 2 ^ 45) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have h4 : |l * (A - A')| ≤ |l| * (1 / 2 ^ 36) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hA' (abs_nonneg _)
  have h5 : |(b - Bb) + (Bb - B')| ≤ 1 / 2 ^ 45 + 1 / 2 ^ 36 := (abs_add_le _ _).trans (add_le_add hb hB')
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add hv ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)) h5))).trans ?_)
  have a := abs_nonneg l
  norm_num
  linarith only [hl, a]

theorem wC_ok : Fin64 (ExecFloat.Binary.ofNatBits wC : Binary64) ∧ val (ExecFloat.Binary.ofNatBits wC : Binary64) = -cQ := by
  have := of_decodes (w := wC) (q := -cQ) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; rfl⟩

/-- **`Y₀` and `Y₁` below `1/2`.** -/
theorem smY_spec (m : Mode) (fma : Bool) {n : ℕ} (hn : n ≤ 1) {A B : List ℕ} (hk : yOK n A B = true) {x L : Binary64} (fx : Fin64 x)
    (h0 : 1 / 2 ^ 149 ≤ val x) (h1 : val x ≤ 1 / 2)
    (hL : Fin64 L ∧ |val L - Real.log (val x)| ≤ 1 / 2 ^ 32 * |Real.log (val x)|) :
    Fin64 (smY m fma n A B L x) ∧ |val (smY m fma n A B L x) - yR n (val x)| ≤ 1 / 2 ^ 27 * |yR n (val x)| := by
  simp only [yOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, lA⟩, lB⟩, nA⟩, nB⟩, pA⟩, pB⟩ := hk
  have hx0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have hN := near_ok hx0 h1
  obtain ⟨t0, t1⟩ := hN.s
  have ll := hN.l
  obtain ⟨fL, eL⟩ := hL
  have ht : |val x ^ 2| ≤ 1 := by rw [abs_of_nonneg t0]; linarith only [t1]
  obtain ⟨fs, vs⟩ := mulM_spec m fx fx (by rw [← sq]; exact ht.trans (by norm_num))
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
  have es : |val (mul64M m x x) - val x ^ 2| ≤ 1 / 2 ^ 51 := by
    have := roundAtM_err m (val x * val x)
    rw [← vs, ← sq, abs_of_nonneg t0, u_val] at this
    norm_num at this hη ⊢; linarith only [this, t1, hη]
  have hs1 : |val (mul64M m x x)| ≤ 1 := by
    have := abs_le_of_sub es; rw [abs_of_nonneg t0] at this; norm_num at this; linarith only [this, t1]
  obtain ⟨fa, ea, ba⟩ := poly_ok m fma hA lA nA fs hs1 ht es
  obtain ⟨fb, eb, bb⟩ := poly_ok m fma hB lB nB fs hs1 ht es
  have sq4 : |val x ^ 2 - (1 / 8 : ℚ)| ≤ ((1 / 8 : ℚ) : ℝ) := by
    push_cast; exact abs_le.2 ⟨by linarith only [t0], by linarith only [t1]⟩
  have dA := (abs_pv_le sq4 _).trans ((Rat.cast_le (K := ℝ)).2 pA)
  have dB := (abs_pv_le sq4 _).trans ((Rat.cast_le (K := ℝ)).2 pB)
  rw [pv_psh, add_sub_cancel, pv_padd, pv_psmul, rl_pv hA, Rat.cast_neg, Rat.cast_one, neg_one_mul, ← sub_eq_add_neg] at dA
  rw [pv_psh, add_sub_cancel, pv_padd, pv_psmul, rl_pv hB, Rat.cast_neg, Rat.cast_one, neg_one_mul, ← sub_eq_add_neg] at dB
  push_cast at dA dB
  set l := Real.log (val x)
  have hl : 69 / 100 ≤ |l| := by rw [abs_of_neg (by linarith only [ll])]; linarith only [ll]
  have l105 : |l| ≤ 105 := by
    have a := Real.log_le_log (by positivity) h0
    rw [one_div, Real.log_inv, Real.log_pow] at a
    have b := Real.log_two_lt_d9
    rw [abs_of_neg (by linarith only [ll])]; push_cast at a; norm_num at b; linarith only [a, b]
  have M1 : |val (L) * val (farPM m fma A (mul64M m x x))| + |val (farPM m fma B (mul64M m x x))| ≤ 2 * |l| + 2 := by
    have a1 := abs_le_of_sub eL
    have a2 := abs_le_of_sub ea
    have a3 := abs_le_of_sub eb
    rw [abs_mul]
    have a4 := mul_le_mul a1 (a2.trans (add_le_add ba le_rfl)) (abs_nonneg _) (by positivity)
    norm_num at a3 a4 ⊢; linarith only [a3, a4, bb, hl]
  obtain ⟨fw, ew⟩ := ma_okM m fma fL fa fb M1 (by
    have : (300 : ℝ) ≤ 2 ^ 900 := by norm_num
    linarith only [l105, this])
  have hw := w_err ew eL ea eb ba hl dA dB
  set w := maM m fma (L) (farPM m fma A (mul64M m x x)) (farPM m fma B (mul64M m x x))
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · have e : smY m fma 0 A B L x = w := by simp only [smY, ite_true]; rfl
    rw [e]
    refine ⟨fw, ?_⟩
    simp only [ite_true, pv_psmul] at hw
    have a1 := y0_small hN
    have a2 := y0_low hN
    have a3 := abs_sub_le (val w) (l * (cQ * pv n0 (val x ^ 2)) + pv (yB0 cQ gQ) (val x ^ 2)) (yR 0 (val x))
    rw [abs_sub_comm (l * _ + _) (yR 0 _)] at a3
    change _ ≤ 1 / 2 ^ 46 * (|l| + 1) at a1
    change |l| / 2 ≤ _ at a2
    norm_num at hw a1 ⊢; linarith only [hw, a1, a2, a3, hl]
  · have e : smY m fma 1 A B L x = maM m fma x w (div64M m (ExecFloat.Binary.ofNatBits wC) x) := by
      simp only [smY, one_ne_zero, ite_false]; rfl
    rw [e]
    simp only [one_ne_zero, ite_false, pv_psmul] at hw
    have a1 := y1_small hN
    have a2 := y1_low hN
    change _ ≤ 1 / 2 ^ 46 * (|l| + 1) at a1
    obtain ⟨fc, vc⟩ := wC_ok
    have hc := hN.c
    -- the quotient
    have big : 1 / val x ≤ 2 ^ 149 := by
      refine (one_div_le_one_div_of_le (by positivity) h0).trans (le_of_eq (by rw [one_div_one_div]))
    have c1 : |(cQ : ℝ)| ≤ 1 := by norm_num [cQ]
    have qb : |val (ExecFloat.Binary.ofNatBits wC : Binary64) / val x| ≤ 1 / val x := by
      rw [vc, abs_div, abs_neg, abs_of_pos hx0]; exact div_le_div_of_nonneg_right c1 hx0.le
    obtain ⟨qf, qe⟩ := divM_err m fc fx hx0.ne' ((qb.trans big).trans (by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    change Fin64 (div64M m (ExecFloat.Binary.ofNatBits wC) x) at qf
    replace qe : |val (div64M m (ExecFloat.Binary.ofNatBits wC) x) - val (ExecFloat.Binary.ofNatBits wC : Binary64) / val x| ≤
        |val (ExecFloat.Binary.ofNatBits wC : Binary64) / val x| / 2 ^ 52 + 1 / 2 ^ 200 := by
      refine qe.trans ?_; rw [u_val]; norm_num at hη ⊢; linarith only [hη]
    set q := div64M m (ExecFloat.Binary.ofNatBits wC) x
    have xq : val x * (1 / val x) = 1 := mul_one_div_cancel hx0.ne'
    have q1 : |val x * val q + cQ| ≤ 1 / 2 ^ 51 := by
      have h2 : val x * val q + cQ = val x * (val q - val (ExecFloat.Binary.ofNatBits wC : Binary64) / val x) := by
        rw [vc]; field_simp; ring
      rw [h2, abs_mul, abs_of_pos hx0]
      have h3 := mul_le_mul_of_nonneg_left (qe.trans (add_le_add (div_le_div_of_nonneg_right qb (by positivity)) le_rfl)) hx0.le
      rw [mul_add, ← mul_div_assoc, xq] at h3
      norm_num at h3 ⊢; linarith only [h3, h1]
    have q2 : |val q| ≤ 2 * (1 / val x) := by
      have := abs_le_of_sub qe
      have t2 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
      have t3 : 2 ≤ 1 / val x := by rw [le_div_iff₀ hx0]; linarith only [h1]
      norm_num at this qb t2 ⊢; norm_num at t3; linarith only [this, qb, t2, t3]
    -- `x·|l| ≤ 1`
    have xl : val x * |l| ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx0) hx0.le
      rw [mul_sub, mul_inv_cancel₀ hx0.ne'] at h2
      rw [abs_of_neg (by linarith only [ll])]; linarith only [h2, hx0]
    have wb : |val w| ≤ 2 * |l| + 3 := by
      have h2 := rn_err (val w)
      have h3 := abs_le_of_sub ew
      have h4 := abs_add_le (val (L) * val (farPM m fma A (mul64M m x x))) (val (farPM m fma B (mul64M m x x)))
      norm_num [-abs_mul] at h3 M1 h4 ⊢; linarith only [h3, h4, M1, l105]
    have xw : val x * |val w| ≤ 4 := by
      have := mul_le_mul_of_nonneg_left wb hx0.le; linarith only [this, xl, h1]
    have M2 : |val x * val w| + |val q| ≤ 4 + 2 * (1 / val x) := by
      rw [abs_mul, abs_of_pos hx0]; exact add_le_add xw q2
    obtain ⟨fv, ev⟩ := ma_okM m fma fx fw qf M2 (by
      have : (4 : ℝ) + 2 * 2 ^ 149 ≤ 2 ^ 900 := by norm_num
      linarith only [big, this])
    refine ⟨fv, ?_⟩
    set v := maM m fma x w q
    -- everything times `x`
    have r1 : |val x * (val v - (val x * val w + val q))| ≤ 1 / 2 ^ 47 := by
      rw [abs_mul, abs_of_pos hx0]
      have h3 := mul_le_mul_of_nonneg_left ev hx0.le
      have h4 : val x * (1 / 2 ^ 50 * (4 + 2 * (1 / val x)) + 1 / 2 ^ 197) = 1 / 2 ^ 50 * (4 * val x + 2) + val x * (1 / 2 ^ 197) := by
        linear_combination (2 / 2 ^ 50) * xq
      rw [h4] at h3
      norm_num at h3 ⊢; linarith only [h3, h1]
    have r2 : |val x ^ 2 * (val w - (l * (cQ / 2 * pv n1 (val x ^ 2)) + pv (yB1 cQ gQ) (val x ^ 2)))| ≤ 1 / 2 ^ 32 := by
      rw [abs_mul, abs_of_nonneg t0]
      have h3 := mul_le_mul_of_nonneg_left hw t0
      have h4 : val x ^ 2 * |l| ≤ 1 / 2 := by
        have := mul_le_mul h1 xl (by positivity) (by norm_num); rw [sq, mul_assoc]; linarith only [this]
      norm_num at h3 ⊢; linarith only [h3, h4]
    have r3 : |val x * (val v - yR 1 (val x))| ≤ 1 / 2 ^ 31 := by
      rw [show val x * (val v - yR 1 (val x)) = val x * (val v - (val x * val w + val q)) +
        (val x ^ 2 * (val w - (l * (cQ / 2 * pv n1 (val x ^ 2)) + pv (yB1 cQ gQ) (val x ^ 2))) + ((val x * val q + cQ) +
          (2 / Real.pi - cQ))) - (val x * yR 1 (val x) + 2 / Real.pi - val x ^ 2 * (l * (cQ / 2 * pv n1 (val x ^ 2)) +
            pv (yB1 cQ gQ) (val x ^ 2))) by ring]
      refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add r1 ((abs_add_le _ _).trans (add_le_add r2
        ((abs_add_le _ _).trans (add_le_add q1 hc)))))) a1).trans ?_)
      norm_num; linarith only [l105]
    rw [abs_mul, abs_of_pos hx0] at r3
    refine le_of_mul_le_mul_left ?_ hx0
    norm_num at r3 ⊢; linarith only [r3, a2]

end Mathri.Special.BesselJ.F32
