/-
The rows of the tables of the binary32 `Y_0` and `Y_1` below `1/2`: `rowW` there, for `|x - c| ≤ 2^-t`, and the check of a row against
balls of the functions at its center (`rowChkL`, `rowL_ok`).
-/
module

public import Mathri.Special.BesselJ.RowLow
public import Mathri.Special.BesselJ.F32.Tab
public import Mathri.Special.F64.EstW
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR Mathri.F64 Mathri.Poly Mathri.Special.Ball Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.F64
  FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem grid_t {t : ℕ} (ht : t ≤ 20) : OnGrid ((1 : ℝ) / 2 ^ t) := by
  have := onGrid_of_int 1 (-t) (by norm_num) (by omega)
  rwa [Int.cast_one, one_mul, zpow_neg, zpow_natCast, ← one_div] at this

/-- One more square, of an `a` near `g`, both at most `α = 2^-t`. -/
private theorem sq_stepW (m : Mode) {t : ℕ} (ht : t ≤ 160) {a : Binary64} {g e : ℝ} (fa : Fin64 a) (ha : |val a| ≤ 1 / 2 ^ t)
    (hg : |g| ≤ 1 / 2 ^ t) (he : |val a - g| ≤ e * (1 / 2 ^ t)) :
    Fin64 (mul64M m a a) ∧ |val (mul64M m a a)| ≤ (1 / 2 ^ t) ^ 2 ∧
      |val (mul64M m a a) - g ^ 2| ≤ (2 * e + (1 / 2 ^ 52 + 1 / 2 ^ 200)) * (1 / 2 ^ t) ^ 2 := by
  have α0 : (0 : ℝ) < 1 / 2 ^ t := by positivity
  have α1 : (1 : ℝ) / 2 ^ t ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hα : (1 : ℝ) / 2 ^ 320 ≤ (1 / 2 ^ t) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have og : OnGrid ((1 / 2 ^ t : ℝ) ^ 2) := by
    have := onGrid_of_int 1 (-(t * 2 : ℕ)) (by norm_num) (by omega)
    rwa [Int.cast_one, one_mul, zpow_neg, zpow_natCast, ← one_div, pow_mul, ← one_div_pow] at this
  generalize (1 : ℝ) / 2 ^ t = α at *
  have h1 : |val a * val a| ≤ α ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul ha ha (abs_nonneg _) α0.le
  have α2 : α ^ 2 ≤ 1 := pow_le_one₀ α0.le α1
  obtain ⟨f, v⟩ := mulM_spec m fa fa ((h1.trans α2).trans (by norm_num))
  refine ⟨f, ?_, ?_⟩
  · rw [v, abs_le]
    obtain ⟨b1, b2⟩ := abs_le.1 h1
    exact roundAtM_between m (onGrid_neg og) og b1 b2
  · have r := roundAtM_err m (val a * val a)
    rw [← v, u_val] at r
    have hη : 2 * η ≤ 1 / 2 ^ 200 * α ^ 2 := by
      have := mul_le_mul_of_nonneg_left hα (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)
      refine le_trans ?_ this; norm_num [η]
    have h2 : |val a * val a - g ^ 2| ≤ 2 * e * α ^ 2 := by
      rw [show val a * val a - g ^ 2 = (val a - g) * (val a + g) by ring, abs_mul]
      have h3 : |val a + g| ≤ 2 * α := (abs_add_le _ _).trans (by linarith only [ha, hg])
      have := mul_le_mul he h3 (abs_nonneg _) ((abs_nonneg _).trans he)
      linarith only [this]
    have t := abs_sub_le (val (mul64M m a a)) (val a * val a) (g ^ 2)
    change |val (mul64M m a a) - _| ≤ _ at r
    linarith only [r, h1, h2, t, hη]

private theorem pw4_okW (m : Mode) {t : ℕ} (ht : t ≤ 20) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1 / 2 ^ t) :
    let z2 := mul64M m z z
    let z4 := mul64M m z2 z2
    ∀ j < 4, Fin64 (pw4 z z2 z4 (mul64M m z4 z4) j) ∧ |val (pw4 z z2 z4 (mul64M m z4 z4) j)| ≤ (1 / 2 ^ t) ^ 2 ^ j ∧
      |val (pw4 z z2 z4 (mul64M m z4 z4) j) - val z ^ 2 ^ j| ≤ (1 / 2 ^ t) ^ 2 ^ j / 2 ^ 49 := by
  intro z2 z4
  have e : ∀ t n : ℕ, ((1 : ℝ) / 2 ^ t) ^ n = 1 / 2 ^ (t * n) := fun t n => by rw [one_div_pow, ← pow_mul]
  have hp : ∀ n, |val z ^ n| ≤ 1 / 2 ^ (t * n) := fun n => by rw [abs_pow, ← e]; exact pow_le_pow_left₀ (abs_nonneg _) hz n
  obtain ⟨f1, a1, e1⟩ := sq_stepW m (by omega) (e := 0) fz hz hz (by rw [sub_self, abs_zero, zero_mul])
  rw [e] at a1 e1
  obtain ⟨f2, a2, e2⟩ := sq_stepW m (by omega) f1 a1 (hp 2) e1
  rw [e, show t * 2 * 2 = t * 4 by ring] at a2 e2
  rw [← pow_mul] at e2
  obtain ⟨f3, a3, e3⟩ := sq_stepW m (by omega) f2 a2 (hp 4) e2
  rw [e, show t * 4 * 2 = t * 8 by ring] at a3 e3
  rw [← pow_mul] at e3
  have fin : ∀ {u c : ℝ} {n : ℕ}, u ≤ c * (1 / 2 ^ n) → c ≤ 1 / 2 ^ 49 → u ≤ 1 / 2 ^ n / 2 ^ 49 := fun {u c n} h hc => by
    have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 1 / 2 ^ n)
    refine h.trans (this.trans (le_of_eq ?_)); ring
  intro j hj
  rw [e]
  rcases j with _ | _ | _ | _ | j
  · refine ⟨fz, by change |val z| ≤ _; simpa using hz, ?_⟩
    rw [show val z ^ 2 ^ 0 = val z by ring]
    change |val z - val z| ≤ _
    rw [sub_self, abs_zero]; positivity
  · exact ⟨f1, a1, fin e1 (by norm_num)⟩
  · exact ⟨f2, a2, fin e2 (by norm_num)⟩
  · exact ⟨f3, a3, fin e3 (by norm_num)⟩
  · omega

/-- **The rounding errors of a row** for `|x - c| ≤ 2^-t`. -/
theorem rowW_errW (m : Mode) (fma : Bool) {c f x : Binary64} {hs : List Binary64} (fc : Fin64 c) (ff : Fin64 f) (fx : Fin64 x)
    (fh : ∀ w ∈ hs, Fin64 w) (hl : hs.length = 11) {t : ℕ} (ht : t ≤ 20) (hF : absF hs ≤ 2 ^ 800) (hA : absR (1 / 2 ^ t) hs ≤ 2 ^ 20)
    (hf : |val f| ≤ 2 ^ 20) (hz : |val x - val c| ≤ 1 / 2 ^ t) :
    Fin64 (rowW m fma c f hs x) ∧ |val (rowW m fma c f hs x) - (val f + (val x - val c) * pvF hs (val x - val c))| ≤
      |val x - val c| * ((absR (1 / 2 ^ t) hs + 1) / 2 ^ 44) + |val f| / 2 ^ 51 + 1 / 2 ^ 190 := by
  have ρ0 : (0 : ℝ) < 1 / 2 ^ t := by positivity
  have ρ1 : (1 : ℝ) / 2 ^ t ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  obtain ⟨fz, vz⟩ := subM_spec m fx fc ((hz.trans ρ1).trans (by norm_num))
  have zt : |val (sub64M m x c)| ≤ 1 / 2 ^ t := by
    change |val (ExecFloat.Binary.sub x c m)| ≤ _
    rw [vz, abs_le]
    obtain ⟨b1, b2⟩ := abs_le.1 hz
    exact roundAtM_between m (onGrid_neg (grid_t ht)) (grid_t ht) b1 b2
  have ez := roundAtM_err m (val x - val c)
  rw [← vz, u_val] at ez
  change Fin64 (sub64M m x c) at fz
  change |val (sub64M m x c) - _| ≤ _ at ez
  have p4 := pw4_okW m ht fz zt
  obtain ⟨fH, ee⟩ := est_specW m fma ρ1 zt 4 (by norm_num) p4 hs fh (by rw [hl]; norm_num) hF
  have hP := abs_pvF_leW zt hs
  have hL := pvF_lipW zt hz hs
  rw [hl] at hL
  have A0 := absR_nonneg ρ0.le hs
  unfold rowW rowZ
  simp only at fH ee ⊢
  generalize val x - val c = h at *
  set z := sub64M m x c
  set H := est m fma (pw4 z (mul64M m z z) (mul64M m (mul64M m z z) (mul64M m z z))
    (mul64M m (mul64M m (mul64M m z z) (mul64M m z z)) (mul64M m (mul64M m z z) (mul64M m z z)))) 4 hs
  set A := absR (1 / 2 ^ t) hs
  have h0 := abs_nonneg h
  have hη : 2 * η ≤ 1 / 2 ^ 250 := by norm_num [η]
  have ez' : |val z - h| ≤ 1 / 2 ^ 52 * |h| + 1 / 2 ^ 250 := by norm_num at ez hη ⊢; linarith only [ez, hη]
  have hz' := abs_le_of_sub ez'
  have h1 := hz.trans ρ1
  have z1 := zt.trans ρ1
  have ee' : |val H - pvF hs (val z)| ≤ 4 * (1 / 2 ^ 48 * A) + 1 / 2 ^ 232 := ee.trans (add_le_add (by push_cast; exact le_rfl) (by norm_num))
  have H2 : |val H| ≤ A + 4 * (1 / 2 ^ 48 * A) + 1 / 2 ^ 232 := by
    have := abs_le_of_sub ee'; linarith only [this, hP]
  have t2 : |val z * val H - val z * pvF hs (val z)| ≤ |val z| * (4 * (1 / 2 ^ 48 * A) + 1 / 2 ^ 232) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left ee' (abs_nonneg _)
  have t3 : |val z * val H| ≤ |val z| * (A + 4 * (1 / 2 ^ 48 * A) + 1 / 2 ^ 232) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left H2 (abs_nonneg _)
  have big : |val z * val H| + |val f| ≤ 2 ^ 900 := by
    have : |val z * val H| ≤ 1 * 2 ^ 22 := by
      rw [abs_mul]; refine mul_le_mul z1 (H2.trans ?_) (abs_nonneg _) zero_le_one
      norm_num at hA ⊢; linarith only [hA, A0]
    have n4 : (1 : ℝ) * 2 ^ 22 + 2 ^ 20 ≤ 2 ^ 900 := by norm_num
    linarith only [this, hf, n4]
  obtain ⟨fv, ev⟩ := F64.ma_tight m fma fz fH ff big
  refine ⟨fv, ?_⟩
  have k1 : |(val z - h) * pvF hs (val z)| ≤ (1 / 2 ^ 52 * |h| + 1 / 2 ^ 250) * A := by
    rw [abs_mul]; exact mul_le_mul ez' hP (abs_nonneg _) (by positivity)
  have k2 : |h * (pvF hs (val z) - pvF hs h)| ≤ 11 * A * (1 / 2 ^ 52 * |h| + 1 / 2 ^ 250) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hz (abs_nonneg _)).trans (hL.trans ?_)
    push_cast
    exact mul_le_mul_of_nonneg_left ez' (by positivity)
  have k3 : ∀ {w : ℝ}, 0 ≤ w → |val z| * w ≤ (|h| + (1 / 2 ^ 52 * |h| + 1 / 2 ^ 250)) * w := fun hw => mul_le_mul_of_nonneg_right hz' hw
  have k4 := k3 (by positivity : 0 ≤ A)
  have k5 := k3 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 232)
  have t1 := abs_sub_le (val (maM m fma z H f)) (val z * val H + val f) (val f + h * pvF hs h)
  have t5 := abs_add_le (val z * val H - val z * pvF hs (val z)) ((val z - h) * pvF hs (val z) + h * (pvF hs (val z) - pvF hs h))
  have t6 := abs_add_le ((val z - h) * pvF hs (val z)) (h * (pvF hs (val z) - pvF hs h))
  rw [show val z * val H - val z * pvF hs (val z) + ((val z - h) * pvF hs (val z) + h * (pvF hs (val z) - pvF hs h)) =
    val z * val H + val f - (val f + h * pvF hs h) by ring] at t5
  have hA' := mul_nonneg h0 A0
  norm_num [-abs_mul] at k1 k2 k4 k5 t1 t2 t3 t5 t6 ev hA ⊢
  linarith only [k1, k2, k4, k5, t1, t2, t3, t5, t6, ev, hA, A0, h0, h1, hA', abs_nonneg (val f)]

/-! ## The check of a row -/

theorem absR_lw {K t : ℕ} : ∀ {ws : List ℕ} {P : List ℤ}, wordsOK K ws P = true → 2 ^ K * absR (1 / 2 ^ t) (fls ws) ≤ lw t P
  | [], [], _ => by simp [fls, absR, lw]
  | [], _ :: _, h => by simp [wordsOK] at h
  | _ :: _, [], h => by simp [wordsOK] at h
  | w :: ws, p :: ps, h => by
    simp only [wordsOK, Bool.and_eq_true] at h
    obtain ⟨f, v⟩ := of_decodes h.1
    have ih := absR_lw (t := t) h.2
    have hK : (0 : ℝ) < 2 ^ K := by positivity
    have v' : 2 ^ K * val (ExecFloat.Binary.ofNatBits w : Binary64) = p := by
      rw [v, Rat.mkRat_eq_div]; push_cast; field_simp
    have h1 : 2 ^ K * |val (ExecFloat.Binary.ofNatBits w : Binary64)| = p.natAbs := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← v', abs_mul, abs_of_pos hK]
    have h2 : (lw t ps : ℝ) / 2 ^ t ≤ (lw t ps / 2 ^ t : ℕ) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (Nat.lt_div_mul_add (a := lw t ps) (b := 2 ^ t) (by positivity)).le.trans (by rw [Nat.add_mul, one_mul])
    have h3 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 1 / 2 ^ t)
    simp only [fls, absR, List.map_cons, List.foldr_cons, lw] at ih h3 ⊢
    push_cast
    rw [mul_add, h1]
    rw [show (1 : ℝ) / 2 ^ t * (lw t ps) = lw t ps / 2 ^ t by ring] at h3
    linarith only [h2, h3]

/-- The row `i`, with the balls `F` of `f₀` and `f₁` at its center, for `x ≥ 1/M` and `|x - c| ≤ 2^-t`. -/
def rowChkL (K M t : ℕ) (o : Bool) (T : List (BitVec 64)) (i : ℕ) (F : B × B) (C : Cell) : Bool :=
  decodes (rwW T i 0) (mkRat C.a (2 ^ C.j)) && forceZ (wz K (rwW T i 1)) fun f => force ((rowC T i).map (wz K)) fun P =>
    wordsOK K [rwW T i 1] [f] && wordsOK K (rowC T i) P && decide (l1 P ≤ 2 ^ K * 2 ^ 200) && decide (lw t P ≤ 2 ^ K * 2 ^ 20) &&
    decide (f.natAbs ≤ 2 ^ K * 2 ^ 20) && decide (K ≤ 190) && decide (t ≤ 20) && cellL K M t o F.1 F.2 f P C

/-- **A row of the table below `1/2`.** -/
theorem rowL_ok (m : Mode) (fma : Bool) {T : List (BitVec 64)} {N i K M t : ℕ} (hT : 13 * N ≤ T.length) (hN : N ≤ 100) (hi : i < N)
    {r : BitVec 32} (hr : r.toNat = 13 * i) {o : Bool} {F : B × B} {C : Cell} (h : rowChkL K M t o T i F C = true)
    {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) (i0 : In K F.1 (f₀ (C.a / 2 ^ C.j))) (i1 : In K F.2 (f₁ (C.a / 2 ^ C.j)))
    {x : Binary64} (fx : Fin64 x) (h0 : (C.lo : ℝ) / 2 ^ C.g ≤ val x) (h1 : val x ≤ (C.hi : ℝ) / 2 ^ C.g) :
    Fin64 (rowV m fma T r x) ∧ |val (rowV m fma T r x) - fnR o f₀ f₁ (val x)| ≤ 1 / 2 ^ 26 * |fnR o f₀ f₁ (val x)| := by
  simp only [rowChkL, forceZ_eq, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc, ⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h4'⟩, h5⟩, h6⟩, ht⟩, h7⟩ := h
  set f := wz K (rwW T i 1)
  set P := (rowC T i).map (wz K)
  obtain ⟨fc, vc⟩ := of_decodes hc
  rw [mkRat_real, Int.cast_natCast] at vc
  obtain ⟨ff, vf⟩ := word_val h2
  obtain ⟨w1, w2, w3⟩ := wordsOK_spec h3
  obtain ⟨z1, key⟩ := cellL_spec h6 h7 hs i0 i1 h0 h1 (v := val (rowV m fma T r x))
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have sc : ∀ {u : ℝ} {n e : ℕ}, 2 ^ K * u ≤ n → n ≤ 2 ^ K * 2 ^ e → u ≤ 2 ^ e := fun {u n e} h hn => by
    refine le_of_mul_le_mul_left (h.trans ?_) hK; exact_mod_cast hn
  have wA := absR_lw (t := t) h3
  rw [rowV_eq m fma hT hN hi hr] at key ⊢
  have e := rowW_errW m fma fc ff fx w1 (by simp [fls, rowC]) ht
    ((sc w3.le h4).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) (sc wA h4')
    (sc (n := f.natAbs) (by rw [vf, abs_div, abs_of_pos hK, Nat.cast_natAbs, Int.cast_abs]; field_simp; exact le_rfl) h5) (by rw [vc]; exact z1)
  refine ⟨e.1, key ?_⟩
  have ep : ∀ h, pvF (fls (rowC T i)) h = ev P h / 2 ^ K := fun h => by rw [eq_div_iff hK.ne', mul_comm]; exact w2 h
  have ea : absR (1 / 2 ^ t) (fls (rowC T i)) ≤ lw t P / 2 ^ K := by rw [le_div_iff₀ hK, mul_comm]; exact wA
  have := e.2
  rw [vc, vf, ep] at this
  refine this.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add ea le_rfl) (by positivity))
    (abs_nonneg _)) le_rfl) le_rfl)

end Mathri.Special.BesselJ.F32
