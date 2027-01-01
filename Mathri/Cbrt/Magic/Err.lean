/-
The error of the magic-constant cube root core `mgCore`, in every rounding mode: with `x` a normal
binary64, `ψ` the fit of the polynomial, and `E` the error of Horner's scheme,
`|mgCore x - ∛x| ≤ (ψ + E + 8·2^-52)·|∛x|`.
-/
module

public import Mathri.Cbrt.Magic.Dec
public import Mathri.Cbrt.Magic.Mags
public import Mathri.Cbrt.Magic.Real
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Cbrt.Magic

open Mathri.F64 Mathri.Real Mathri.Real.Cheb Mathri.IR FloatLib.Floats

set_option exponentiation.threshold 4000

/-- A multiplication in the normal range rounds with a relative error. -/
theorem mulRel (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val a * val b|) (h2 : |val a * val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (mul64M m a b) ∧ ∃ e : ℝ, |e| ≤ 1 / 2 ^ 52 ∧
      val (mul64M m a b) = val a * val b * (1 + e) := by
  obtain ⟨f, v⟩ := mulM_spec m ha hb h2
  have hr := roundAtM_relErr m h1
  rw [← v] at hr
  have hz : val a * val b ≠ 0 := fun h => by
    rw [h, abs_zero] at h1; exact absurd h1 (not_le.2 (by positivity))
  refine ⟨f, (val (mul64M m a b) - val a * val b) / (val a * val b), ?_, ?_⟩
  · rw [abs_div, div_le_iff₀ (abs_pos.2 hz)]
    refine hr.trans (le_of_eq ?_)
    norm_num [u]
  · generalize val a * val b = z at hz
    field_simp; ring


private theorem eps_small : (1 : ℝ) / 2 ^ 52 ≤ 1 / 10 ^ 15 := by norm_num

/-- `u = (|x|·r)·(r·r)`: the value and the three relative errors. -/
theorem step_u (m : Mode) {AX R : Binary64} {a r : ℝ} (fA : Fin64 AX) (fR : Fin64 R)
    (hA : val AX = a) (hr : val R = r) (ha1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ a) (ha2 : a < 2 ^ (1024 : ℤ))
    (hr0 : 0 < r) (hU1 : 6663 / 10000 ≤ a * r ^ 3) (hU2 : a * r ^ 3 ≤ 7903 / 10000) :
    ∃ e1 e2 e3 : ℝ, |e1| ≤ 1 / 2 ^ 52 ∧ |e2| ≤ 1 / 2 ^ 52 ∧ |e3| ≤ 1 / 2 ^ 52 ∧
      Fin64 (mul64M m (mul64M m AX R) (mul64M m R R)) ∧
      val (mul64M m (mul64M m AX R) (mul64M m R R)) = a * r ^ 3 * ((1 + e1) * (1 + e2) *
          (1 + e3)) := by
  obtain ⟨g1, g2, g3, g4, -, -⟩ := mags ha1 ha2 hr0 hU1 hU2
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha1
  obtain ⟨f1, e1, he1, v1⟩ := mulRel m fA fR
    (by rw [hA, hr, abs_of_pos (by positivity)]; exact g1)
    (by rw [hA, hr, abs_of_pos (by positivity)]; exact g2)
  obtain ⟨f2, e2, he2, v2⟩ := mulRel m fR fR
    (by rw [hr, abs_of_pos (by positivity)]; exact g3)
    (by rw [hr, abs_of_pos (by positivity)]; exact g4)
  rw [hA, hr] at v1
  rw [hr] at v2
  have eps := eps_small
  have h1 := abs_le.1 he1
  have h2 := abs_le.1 he2
  have hprod : val (mul64M m AX R) * val (mul64M m R R) =
      a * r ^ 3 * ((1 + e1) * (1 + e2)) := by rw [v1, v2]; ring
  have hq : 0 < (1 + e1) * (1 + e2) := by
    have : 0 < 1 + e1 := by linarith only [h1.1, eps]
    have : 0 < 1 + e2 := by linarith only [h2.1, eps]
    positivity
  have hq1 : 1 / 2 ≤ (1 + e1) * (1 + e2) :=
    le_trans (by norm_num) (mul_le_mul (by linarith only [h1.1, eps] : 9 / 10 ≤ 1 + e1)
      (by linarith only [h2.1, eps] : 9 / 10 ≤ 1 + e2) (by norm_num) (by linarith only [h1.1, eps]))
  have hq2 : (1 + e1) * (1 + e2) ≤ 2 :=
    le_trans (mul_le_mul (by linarith only [h1.2, eps] : 1 + e1 ≤ 11 / 10)
      (by linarith only [h2.2, eps] : 1 + e2 ≤ 11 / 10) (by linarith only [h2.1, eps])
          (by norm_num))
      (by norm_num)
  have hq3 : 0 < a * r ^ 3 := by linarith only [hU1]
  obtain ⟨f3, e3, he3, v3⟩ := mulRel m f1 f2
    (by
      rw [hprod, abs_of_pos (by positivity)]
      refine le_trans (by norm_num) (?_ : (1 / 4 : ℝ) ≤ _)
      nlinarith only [hU1, hq1])
    (by
      rw [hprod, abs_of_pos (by positivity)]
      refine le_trans (?_ : _ ≤ (2 : ℝ)) (by norm_num)
      nlinarith only [hU2, hq2, hq])
  exact ⟨e1, e2, e3, he1, he2, he3, f3, by rw [v3, hprod]; ring⟩


private theorem mid_near : |(midQ : ℝ) - 7283 / 10000| ≤ 1 / 10 ^ 15 := by rw [abs_le]; norm_num [midQ]

/-- `u` is near `mid`. -/
theorem step_mid {v U θ : ℝ} (hU1 : 6663 / 10000 ≤ U) (hU2 : U ≤ 7903 / 10000)
    (hθ : |θ| ≤ 31 / 10 * (1 / 2 ^ 52)) (hv : v = U * (1 + θ)) : |v - midQ| ≤ 621 / 10000 := by
  have hmid' := abs_le.1 mid_near
  have hθ' := abs_le.1 hθ
  have hε : (31 / 10 : ℝ) * (1 / 2 ^ 52) ≤ 1 / 10 ^ 14 := by norm_num
  have hU0 : 0 ≤ U := by linarith only [hU1]
  have h1 := mul_le_mul_of_nonneg_left (by linarith only [hθ'.1, hε] : 1 - 1 / 10 ^ 14 ≤ 1 + θ) hU0
  have h2 := mul_le_mul_of_nonneg_left (by linarith only [hθ'.2, hε] : 1 + θ ≤ 1 + 1 / 10 ^ 14) hU0
  rw [hv, abs_le]
  constructor <;> linarith only [h1, h2, hU1, hU2, hmid'.1, hmid'.2]

/-- `d = u - mid` is exact (Sterbenz). -/
theorem step_d (m : Mode) {uc : Binary64} (fu : Fin64 uc) (h : |val uc - midQ| ≤ 621 / 10000) :
    Fin64 (sub64M m uc (f64w midW)) ∧ val (sub64M m uc (f64w midW)) = val uc - midQ := by
  obtain ⟨fm, vm⟩ := midW_spec
  have hmid' := abs_le.1 mid_near
  have h' := abs_le.1 h
  have hs : OnGrid (val uc - val (f64w midW)) := by
    have := sterbenz (onGrid_val fu) (onGrid_val fm) (by rw [vm]; linarith only [h'.2, hmid'.1])
      (by rw [vm]; linarith only [h'.1, hmid'.1])
    rw [← this]; exact onGrid_roundAt _
  have hr : |val uc - val (f64w midW)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vm]; exact h.trans (by norm_num)
  obtain ⟨f, v⟩ := subM_exact m fu fm hr hs
  exact ⟨f, by rw [v, vm]⟩


/-- `y = ((x·r)·r)·P`: the value and the three relative errors. -/
theorem step_y (m : Mode) {x R P : Binary64} {σ a r : ℝ} (fx : Fin64 x) (fR : Fin64 R)
    (fP : Fin64 P) (S : σ = 1 ∨ σ = -1) (hx : val x = σ * a) (hr : val R = r)
    (ha1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ a) (ha2 : a < 2 ^ (1024 : ℤ)) (hr0 : 0 < r)
    (hU1 : 6663 / 10000 ≤ a * r ^ 3) (hU2 : a * r ^ 3 ≤ 7903 / 10000)
    (hP1 : 1 / 2 ≤ val P) (hP2 : val P ≤ 108) :
    ∃ e4 e5 e6 : ℝ, |e4| ≤ 1 / 2 ^ 52 ∧ |e5| ≤ 1 / 2 ^ 52 ∧ |e6| ≤ 1 / 2 ^ 52 ∧
      Fin64 (mul64M m (mul64M m (mul64M m x R) R) P) ∧
      val (mul64M m (mul64M m (mul64M m x R) R) P) =
        σ * (a * (1 + e4) * r * (1 + e5)) * r * val P * (1 + e6) := by
  obtain ⟨g1, g2, -, -, g5, g6⟩ := mags ha1 ha2 hr0 hU1 hU2
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha1
  have hσ : |σ| = 1 := by rcases S with h | h <;> simp [h]
  have eps := eps_small
  obtain ⟨f4, e4, he4, v4⟩ := mulRel m fx fR
    (by rw [hx, hr]; simp only [abs_mul, hσ, one_mul, abs_of_pos ha0, abs_of_pos hr0]; exact g1)
    (by rw [hx, hr]; simp only [abs_mul, hσ, one_mul, abs_of_pos ha0, abs_of_pos hr0]; exact g2)
  have h4 := abs_le.1 he4
  have q4 : 0 < 1 + e4 := by linarith only [h4.1, eps]
  have hK : 0 < a * r ^ 2 := by positivity
  have hK2 : a * r * (1 + e4) * r = a * r ^ 2 * (1 + e4) := by ring
  obtain ⟨f5, e5, he5, v5⟩ := mulRel m f4 fR
    (by
      rw [v4, hx, hr, show σ * a * r * (1 + e4) * r = σ * (a * r ^ 2 * (1 + e4)) by ring, abs_mul,
          hσ,
        one_mul, abs_of_pos (by positivity)]
      exact le_trans (by norm_num : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1000 : ℤ) * (1 / 2))
        (mul_le_mul g5 (by linarith only [h4.1, eps]) (by norm_num) hK.le))
    (by
      rw [v4, hx, hr, show σ * a * r * (1 + e4) * r = σ * (a * r ^ 2 * (1 + e4)) by ring, abs_mul,
          hσ,
        one_mul, abs_of_pos (by positivity)]
      exact le_trans (mul_le_mul g6 (by linarith only [h4.2, eps] : 1 + e4 ≤ 2) q4.le
          (by positivity))
        (by norm_num))
  have h5 := abs_le.1 he5
  have q5 : 0 < 1 + e5 := by linarith only [h5.1, eps]
  have hy0 : val (mul64M m (mul64M m x R) R) =
      σ * (a * r ^ 2) * ((1 + e4) * (1 + e5)) := by rw [v5, v4, hx, hr]; ring
  have hq1 : 1 / 2 ≤ (1 + e4) * (1 + e5) :=
    le_trans (by norm_num) (mul_le_mul (by linarith only [h4.1, eps] : 9 / 10 ≤ 1 + e4)
      (by linarith only [h5.1, eps] : 9 / 10 ≤ 1 + e5) (by norm_num) (by linarith only [h4.1, eps]))
  have hq2 : (1 + e4) * (1 + e5) ≤ 2 :=
    le_trans (mul_le_mul (by linarith only [h4.2, eps] : 1 + e4 ≤ 11 / 10)
      (by linarith only [h5.2, eps] : 1 + e5 ≤ 11 / 10) (by linarith only [h5.1, eps])
          (by norm_num))
      (by norm_num)
  have hqq : 0 < (1 + e4) * (1 + e5) := by positivity
  have hP0 : 0 < val P := by linarith only [hP1]
  obtain ⟨f6, e6, he6, v6⟩ := mulRel m f5 fP
    (by
      rw [hy0]; simp only [abs_mul, hσ, one_mul, abs_of_pos hK, abs_of_pos hqq, abs_of_pos hP0]
      have : (2 : ℝ) ^ (-1000 : ℤ) * (1 / 2) * (1 / 2) ≤ a * r ^ 2 * ((1 + e4) *
          (1 + e5)) * val P := by
        have a1 := mul_le_mul g5 hq1 (by norm_num) hK.le
        have a2 := mul_le_mul a1 hP1 (by norm_num) (by positivity)
        linarith only [a2]
      exact le_trans (by norm_num) this)
    (by
      rw [hy0]; simp only [abs_mul, hσ, one_mul, abs_of_pos hK, abs_of_pos hqq, abs_of_pos hP0]
      have a1 := mul_le_mul g6 hq2 hqq.le (by positivity)
      have a2 := mul_le_mul a1 hP2 hP0.le (by positivity)
      exact le_trans a2 (by norm_num))
  refine ⟨e4, e5, e6, he4, he5, he6, f6, ?_⟩
  rw [v6, hy0, hx, hr] at *
  rw [hy0] at v6
  rw [v6]; ring


/-- **The error of the core with any polynomial** `F` of `u`, in every rounding mode: `F` near a `Q` of `u - mid` that
is near `u^(-2/3)`. -/
theorem core_errU (m : Mode) (F : Binary64 → Binary64) (Q : ℝ → ℝ) {ψ E : ℝ}
    (hfit : ∀ d : ℝ, |d| ≤ 621 / 10000 → |Q d * cbrt ((midQ : ℝ) + d) ^ 2 - 1| ≤ ψ)
    (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ 1 / 100)
    (hF : ∀ uc : Binary64, Fin64 uc → |val uc - midQ| ≤ 621 / 10000 →
      Fin64 (F uc) ∧ |val (F uc) - Q (val uc - midQ)| ≤ E ∧ |Q (val uc - midQ)| ≤ 107)
    (hE0 : 0 ≤ E) (hE : E ≤ 1 / 1000) {x : Binary64} (hx : Fin64 x)
    (h1 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52)
    (hv : val x = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) *
      wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)) :
    Fin64 (mul64M m (mul64M m (mul64M m x (mgR (mgIb x))) (mgR (mgIb x))) (F (mgU m (mgIb x)))) ∧
      |val (mul64M m (mul64M m (mul64M m x (mgR (mgIb x))) (mgR (mgIb x))) (F (mgU m (mgIb x)))) - cbrt (val x)| ≤ (ψ + E + 8 * (1 / 2 ^ 52)) * |cbrt (val x)| := by
  set ib := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hibd
  have hib63 : ib < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  have hbits : (mgIb x).toNat = ib := mgIb_toNat x
  have hRe : mgR (mgIb x) = ExecFloat.Binary.ofNatBits (magic - ib / 3) := by
    rw [mgR_eq _ (by rw [hbits]; exact hib63), hbits]
  obtain ⟨fA, fR, hr0, hU1, hU2⟩ := seed ib h1 h2
  have hax := val_ofNatBits_wordAbs ib h1 h2
  obtain ⟨hlo, hhi⟩ := wordAbs_bounds ib
  have hE1 : 1 ≤ ib / 2 ^ 52 := by omega
  have hE2 : ib / 2 ^ 52 ≤ 2046 := by omega
  have ha1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ wordAbs ib :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) hlo
  have ha2 : wordAbs ib < 2 ^ (1024 : ℤ) :=
    hhi.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hcore : mul64M m (mul64M m (mul64M m x (mgR (mgIb x))) (mgR (mgIb x))) (F (mgU m (mgIb x))) =
      mul64M m (mul64M m (mul64M m x (ExecFloat.Binary.ofNatBits (magic - ib / 3)))
        (ExecFloat.Binary.ofNatBits (magic - ib / 3)))
        (F (mul64M m (mul64M m (ExecFloat.Binary.ofNatBits ib)
          (ExecFloat.Binary.ofNatBits (magic - ib / 3))) (mul64M m (ExecFloat.Binary.ofNatBits
              (magic - ib / 3))
          (ExecFloat.Binary.ofNatBits (magic - ib / 3))))) := by
    unfold mgU
    rw [hRe, hbits]
  rw [hcore]
  generalize ExecFloat.Binary.ofNatBits (magic - ib / 3) = R at *
  generalize ExecFloat.Binary.ofNatBits ib = AX at *
  generalize wordAbs ib = a at *
  set σ : ℝ := if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1 with hσd
  have S : σ = 1 ∨ σ = -1 := by rw [hσd]; split_ifs <;> simp
  rw [hax] at hU1 hU2
  obtain ⟨e1, e2, e3, he1, he2, he3, fu, vu⟩ := step_u m fA fR hax rfl ha1 ha2 hr0 hU1 hU2
  have hθ := prod3 (by positivity) eps_small he1 he2 he3
  have hdle := step_mid (U := a * val R ^ 3)
    (θ := (1 + e1) * (1 + e2) * (1 + e3) - 1) hU1 hU2 hθ (vu.trans (by ring))
  obtain ⟨fP, hPerr, hB⟩ := hF _ fu hdle
  have hfit' := hfit _ hdle
  -- the bounds of the polynomial
  have hmu : (midQ : ℝ) + (val (mul64M m (mul64M m AX R) (mul64M m R R)) - midQ) =
      a * val R ^ 3 * ((1 + e1) * (1 + e2) * (1 + e3)) := by rw [vu]; ring
  generalize mul64M m (mul64M m AX R) (mul64M m R R) = uc at *
  generalize val uc - midQ = d at *
  have hUp : 0 < a * val R ^ 3 := by linarith only [hU1]
  have hpr : 0 < (1 + e1) * (1 + e2) * (1 + e3) := by
    have h := abs_le.1 hθ
    have := eps_small
    linarith only [h.1, this]
  have hcpos : 0 < cbrt (midQ + d) := cbrt_pos (by rw [hmu]; positivity)
  have hc3 : cbrt ((midQ : ℝ) + d) ^ 3 = midQ + d := cbrt_pow3 _
  have hlt1 : (midQ : ℝ) + d ≤ 8 / 10 := by
    rw [hmu]
    have h := abs_le.1 hθ
    have e := eps_small
    have : (1 + e1) * (1 + e2) * (1 + e3) ≤ 1 + 1 / 10 ^ 14 := by
      have : (31 / 10 : ℝ) * (1 / 2 ^ 52) ≤ 1 / 10 ^ 14 := by norm_num
      linarith only [h.2, this]
    have := mul_le_mul_of_nonneg_left this hUp.le
    linarith only [this, hU2]
  have hc1 : cbrt ((midQ : ℝ) + d) ^ 2 ≤ 1 := by
    set c := cbrt ((midQ : ℝ) + d)
    by_contra h
    push Not at h
    have : 1 < c := by nlinarith only [h, hcpos]
    nlinarith only [this, hc3, hlt1, hcpos, sq_nonneg c]
  have hPd : 99 / 100 ≤ Q d := by
    have h := (abs_le.1 hfit').1
    set c2 := cbrt ((midQ : ℝ) + d) ^ 2
    have hc2 : 0 < c2 := by positivity
    have hPpos : 0 < Q d := by
      by_contra hn
      push Not at hn
      have := mul_nonneg (neg_nonneg.2 hn) hc2.le
      linarith only [h, this, hψ]
    have := mul_le_mul_of_nonneg_left hc1 hPpos.le
    linarith only [h, this, hψ]
  have hP1 : 1 / 2 ≤ val (F uc) := by
    have := (abs_le.1 hPerr).1
    linarith only [this, hPd, hE]
  have hP2 : val (F uc) ≤ 108 := by
    have t1 := (abs_le.1 hPerr).2
    have t2 := (abs_le.1 hB).2
    linarith only [t1, t2, hE]
  obtain ⟨e4, e5, e6, he4, he5, he6, fy, vy⟩ :=
    step_y m hx fR fP S hv rfl ha1 ha2 hr0 hU1 hU2 hP1 hP2
  have key := final_real (σ := σ) (a := a) (r := val R) (ψ := ψ) (E := E) (ε := 1 / 2 ^ 52)
    (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
    (Pc := val (F uc)) (Pd := Q d) (y := _) (dc := d)
    (midR := midQ) S (lt_of_lt_of_le (by positivity) ha1) hr0 hU1 hU2 (by positivity) eps_small
    he1 he2 he3 he4 he5 he6 hmu hfit' hψ0 hψ hPerr hE0 hE vy
  have hap : 0 < a := lt_of_lt_of_le (by positivity) ha1
  refine ⟨fy, ?_⟩
  have hcx : |cbrt (val x)| = cbrt a := by
    rw [hv]
    rcases S with h | h <;> rw [h]
    · rw [one_mul, abs_of_pos (cbrt_pos hap)]
    · rw [show (-1 : ℝ) * a = -a by ring, cbrt_neg, abs_neg, abs_of_pos (cbrt_pos hap)]
  have hcs : cbrt (val x) = σ * cbrt a := by
    rw [hv]
    rcases S with h | h <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [show (-1 : ℝ) * a = -a by ring, cbrt_neg]; ring
  rw [hcx, hcs]
  exact key

/-- **The error of the core**, in every rounding mode. -/
theorem core_err (m : Mode) (fma : Bool) (ws : List ℕ) {ψ E : ℝ}
    (hfit : ∀ d : ℝ, |d| ≤ 621 / 10000 →
      |pv (qsOf ws) d * cbrt ((midQ : ℝ) + d) ^ 2 - 1| ≤ ψ)
    (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ 1 / 100)
    (hhorn : ∀ d : Binary64, Fin64 d → |val d| ≤ 621 / 10000 →
      Fin64 (hornM m fma d ws) ∧ |val (hornM m fma d ws) - pv (qsOf ws) (val d)| ≤ E ∧
        |pv (qsOf ws) (val d)| ≤ 107)
    (hE0 : 0 ≤ E) (hE : E ≤ 1 / 1000) {x : Binary64} (hx : Fin64 x)
    (h1 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52)
    (hv : val x = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) *
      wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)) :
    Fin64 (mgCore m fma ws x) ∧
      |val (mgCore m fma ws x) - cbrt (val x)| ≤ (ψ + E + 8 * (1 / 2 ^ 52)) * |cbrt (val x)| := by
  refine core_errU m (fun uc => hornM m fma (sub64M m uc (f64w midW)) ws) (pv (qsOf ws)) hfit hψ0 hψ
    (fun uc fu h => ?_) hE0 hE hx h1 h2 hv
  obtain ⟨fd, vd⟩ := step_d m fu h
  have := hhorn _ fd (by rwa [vd])
  rwa [vd] at this

end Mathri.Cbrt.Magic
