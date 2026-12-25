/-
Newton's step for `ρ ≈ 2^244/M` (`Mathri.Lgamma.newt`) as a word program (`gNewt`).
-/
module

public import Mathri.Lgamma.F64.CR.LinCell

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Newton's step -/

/-- `newt` on the limbs of `M` (2) and `ρ` (8). -/
def gNewt (c : ℕ × ℕ × ℕ) (M ρ : List ℕ) : Gen (List ℕ) := do
  let P ⇐ Gen.noted "Newton step for rho ~ 2^244/M: rho + rho*(2^244 - M*rho)/2^244" <|
    mulLimbs c.1 M ρ
  let T ⇐ constLimbs (2 ^ 244) 10
  let e ⇐ subLimbs c.1 c.2.1 T P
  let se ⇐ gAbs c (e.take 8)
  let d ⇐ Gen.noted "correction d = (rho >> 96)*|e| >> 148, with the sign of e" <|
    gMulShr c (ρ.drop 3) se.2 4 20 8
  let ds ⇐ gCneg c se.1 d
  gSAdd c ρ ds

private theorem newt_arith {M ρ : ℕ} (hM0 : 2 ^ 52 ≤ M) (hM : M < 2 ^ 53) (hρ : ρ < 2 ^ 200)
    (he : |(2 : ℤ) ^ 244 - (M * ρ : ℕ)| ≤ 2 ^ 200) :
    ∀ d : ℤ, d = (((ρ / 2 ^ 96 : ℕ) : ℤ) * (2 ^ 244 - (M * ρ : ℕ))).tdiv (2 ^ 148) →
      ρ < 2 ^ 193 ∨ 2 ^ 190 ≤ ρ →
      |d| ≤ 2 ^ 150 ∧ 0 ≤ (ρ : ℤ) + d ∧ |(2 : ℤ) ^ 244 - M * ((ρ : ℤ) + d)| ≤ 2 ^ 158 ∧
        (ρ : ℤ) + d < 2 ^ 193 := by
  intro d hd _
  set e : ℤ := 2 ^ 244 - (M * ρ : ℕ) with heq
  set h : ℕ := ρ / 2 ^ 96 with hh
  set θ : ℕ := ρ % 2 ^ 96 with hθ
  have hρh : (ρ : ℤ) = (h : ℤ) * 2 ^ 96 + θ := by
    have := Nat.div_add_mod ρ (2 ^ 96)
    rw [← hh, ← hθ] at this
    have e1 : ρ = h * 2 ^ 96 + θ := by omega
    exact_mod_cast e1
  set rr : ℤ := ((h : ℤ) * e).tmod (2 ^ 148) with hrr
  have hdm : rr + 2 ^ 148 * d = (h : ℤ) * e := by
    rw [hd, hrr]; exact Int.tmod_add_mul_tdiv _ _
  have hrrb : |rr| ≤ 2 ^ 148 := by
    have := Int.natAbs_tmod ((h : ℤ) * e) (2 ^ 148)
    have hlt : ((((h : ℤ) * e).tmod (2 ^ 148))).natAbs < 2 ^ 148 := by
      rw [this]; exact Nat.mod_lt _ (by positivity)
    rw [hrr, Int.abs_eq_natAbs]; exact_mod_cast hlt.le
  have hMe : (M : ℤ) * ρ = 2 ^ 244 - e := by rw [heq]; push_cast; ring
  have hM' : (M : ℤ) < 2 ^ 53 := by exact_mod_cast hM
  have hM0' : (2 : ℤ) ^ 52 ≤ M := by exact_mod_cast hM0
  have hθb : (θ : ℤ) < 2 ^ 96 := by
    have : θ < 2 ^ 96 := Nat.mod_lt _ (by positivity)
    exact_mod_cast this
  have hθ0 : (0 : ℤ) ≤ θ := Int.natCast_nonneg _
  have hMpos : (0 : ℤ) ≤ M := Int.natCast_nonneg _
  have key : 2 ^ 244 * (2 ^ 244 - M * ((ρ : ℤ) + d)) = e * e + M * e * θ + M * rr * 2 ^ 96 := by
    have heq' : e = 2 ^ 244 - (M : ℤ) * ρ := by rw [heq]; push_cast; rfl
    linear_combination (-(2 ^ 244) - e) * heq' + (e * M) * hρh + (-(M : ℤ) * 2 ^ 96) * hdm
  have t1 : |e * e| ≤ 2 ^ 400 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul he he (abs_nonneg _) (by positivity)) (le_of_eq (by norm_num))
  have t2 : |(M : ℤ) * e * θ| ≤ 2 ^ 349 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hMpos, abs_of_nonneg hθ0]
    exact le_trans (mul_le_mul (mul_le_mul hM'.le he (abs_nonneg _) (by positivity)) hθb.le hθ0
      (by positivity)) (le_of_eq (by norm_num))
  have t3 : |(M : ℤ) * rr * 2 ^ 96| ≤ 2 ^ 297 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hMpos, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ 96)]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hM'.le hrrb (abs_nonneg _)
      (by positivity)) (by positivity)) (le_of_eq (by norm_num))
  have he' : |(2 : ℤ) ^ 244 - M * ((ρ : ℤ) + d)| ≤ 2 ^ 158 := by
    have h1 : |2 ^ 244 * (2 ^ 244 - M * ((ρ : ℤ) + d))| ≤ 2 ^ 401 := by
      rw [key]
      refine le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
      exact le_trans (add_le_add (add_le_add t1 t2) t3) (by norm_num)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ 244),
      show (2 : ℤ) ^ 401 = 2 ^ 244 * 2 ^ 157 by rw [← pow_add]] at h1
    exact le_trans (le_of_mul_le_mul_left h1 (by positivity))
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hdb : |d| ≤ 2 ^ 150 := by
    have hhb : (h : ℤ) ≤ 2 ^ 104 := by
      have : h ≤ 2 ^ 104 := by
        rw [hh]; exact Nat.div_le_of_le_mul (le_trans hρ.le (by rw [← Nat.pow_add]))
      exact_mod_cast this
    have h1 : |(h : ℤ) * e| ≤ 2 ^ 304 := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg h)]
      exact le_trans (mul_le_mul hhb he (abs_nonneg _) (by positivity)) (le_of_eq (by norm_num))
    have h2 : |2 ^ 148 * d| ≤ 2 ^ 305 := by
      have : 2 ^ 148 * d = (h : ℤ) * e - rr := by rw [← hdm]; ring
      rw [this]
      exact le_trans (abs_sub _ _) (le_trans (add_le_add h1 hrrb) (by norm_num))
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ 148),
      show (2 : ℤ) ^ 305 = 2 ^ 148 * 2 ^ 157 by rw [← pow_add]] at h2
    have h3 : |d| ≤ 2 ^ 157 := le_of_mul_le_mul_left h2 (by positivity)
    -- sharper: `h < 2^104`, the bound of `e` through the product with `M`
    have h4 : (M : ℤ) * |d| ≤ 2 ^ 202 := by
      have e1 : (M : ℤ) * d = e - (2 ^ 244 - M * ((ρ : ℤ) + d)) := by rw [heq]; push_cast; ring
      have e2 : (M : ℤ) * |d| = |(M : ℤ) * d| := by rw [abs_mul, abs_of_nonneg hMpos]
      rw [e2, e1]
      exact le_trans (abs_sub _ _) (le_trans (add_le_add he he') (by norm_num))
    have h5 : (2 : ℤ) ^ 52 * |d| ≤ 2 ^ 52 * 2 ^ 150 := by
      refine le_trans (mul_le_mul_of_nonneg_right hM0' (abs_nonneg _)) (le_trans h4 ?_)
      rw [← pow_add]
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hρ0 : (2 : ℤ) ^ 190 ≤ ρ := by
    have h1 : (2 : ℤ) ^ 244 - 2 ^ 200 ≤ M * ρ := by
      have := (abs_le.1 he).2; rw [hMe]; omega
    have h2 : (M : ℤ) * ρ ≤ 2 ^ 53 * ρ := mul_le_mul_of_nonneg_right hM'.le (Int.natCast_nonneg _)
    have h3 := le_trans h1 h2
    omega
  refine ⟨hdb, ?_, he', ?_⟩
  · have := (abs_le.1 hdb).1; omega
  · have h1 : (M : ℤ) * ((ρ : ℤ) + d) ≤ 2 ^ 244 + 2 ^ 158 := by
      have := (abs_le.1 he').1; omega
    by_contra hc
    have h2 : (2 : ℤ) ^ 52 * 2 ^ 193 ≤ M * ((ρ : ℤ) + d) :=
      mul_le_mul hM0' (by omega) (by positivity) hMpos
    have h3 := le_trans h2 h1
    norm_num at h3

theorem gNewt_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {Ml ρl : List ℕ} {M ρ : ℕ} (hM0 : 2 ^ 52 ≤ M)
    (hM : M < 2 ^ 53) (hρ : ρ < 2 ^ 200) (he : |(2 : ℤ) ^ 244 - (M * ρ : ℕ)| ≤ 2 ^ 200) :
    Spec ρ₀ (gNewt c Ml ρl) (fun vs => Cst vs c ∧ LV vs Ml 2 M ∧ LV vs ρl 8 ρ)
      (fun o vs => LV vs o 8 (newt M ρ) ∧ newt M ρ < 2 ^ 193 ∧
        |(2 : ℤ) ^ 244 - (M * newt M ρ : ℕ)| ≤ 2 ^ 158) := by
  set e : ℤ := 2 ^ 244 - (M * ρ : ℕ) with heq
  set d : ℤ := (((ρ / 2 ^ 96 : ℕ) : ℤ) * e).tdiv (2 ^ 148) with hd
  have hρ190 : ρ < 2 ^ 193 ∨ 2 ^ 190 ≤ ρ := by omega
  obtain ⟨hdb, hpos, he', hlt⟩ := newt_arith hM0 hM hρ he d hd hρ190
  have hnewt : newt M ρ = ((ρ : ℤ) + d).toNat := rfl
  have hcast : ((newt M ρ : ℕ) : ℤ) = (ρ : ℤ) + d := by rw [hnewt]; exact Int.toNat_of_nonneg hpos
  have hnlt : newt M ρ < 2 ^ 193 := by
    have : ((newt M ρ : ℕ) : ℤ) < ((2 ^ 193 : ℕ) : ℤ) := by rw [hcast]; push_cast; exact hlt
    exact_mod_cast this
  have hne : |(2 : ℤ) ^ 244 - (M * newt M ρ : ℕ)| ≤ 2 ^ 158 := by
    rw [Nat.cast_mul, hcast]; exact he'
  have heb : |e| < 2 ^ 255 := lt_of_le_of_lt he (pow_lt_pow_right₀ (by norm_num) (by norm_num))
  have hea : e.natAbs ≤ 2 ^ 200 := by rw [Int.abs_eq_natAbs] at he; exact_mod_cast he
  have hMρ : M * ρ < 2 ^ 253 := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hM hρ)
    (by rw [← Nat.pow_add])
  unfold gNewt
  refine Spec.start fun vs0 ⟨hc, hMl, hρl⟩ => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (a := Ml) (b := ρl) (na := 2) (nb := 8) (va := M)
      (vb := ρ) (by norm_num))
    (fun vs hv => ⟨hc.mono hv, hMl.mono hv, hρl.mono hv⟩) fun P vs1 e1 hP => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 244) (n := 10)
      (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) (fun _ _ => trivial) fun T vs2 e2 hT => ?_
  refine Spec.gen_step (gSubL_spec ρ₀ (c := c) (x := T) (y := P) (n := 10))
    (fun vs hv => ⟨hc.mono (by ext_tac), hT.mono hv, (hP.mono (by ext_tac : Ext vs1 vs2)).mono hv⟩)
    fun eL vs3 e3 heL => ?_
  have h8 := LV.takeMod heL 8 (by norm_num)
  have h8' : SV vs3 (eL.take 8) e := by
    refine ⟨h8.eq ?_, heb⟩
    have h1 : M * ρ < 2 ^ 256 := lt_trans hMρ (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    rw [heq, show 32 * 10 = 320 by norm_num, show 32 * 8 = 256 by norm_num]
    unfold w256
    omega
  refine Spec.gen_step (gAbs_spec ρ₀ (c := c) (x := eL.take 8) (a := e))
    (fun vs hv => ⟨hc.mono (by ext_tac), h8'.mono hv⟩) fun se vs4 e4 ⟨s1, s2⟩ => ?_
  have hD := LV.dropDiv hρl 3
  have hhb : ρ / 2 ^ 96 ≤ 2 ^ 104 :=
    Nat.div_le_of_le_mul (le_trans hρ.le (by rw [← Nat.pow_add]))
  have hdn : d.natAbs = ρ / 2 ^ 96 * e.natAbs / 2 ^ 148 := by
    rw [hd, Int.natAbs_tdiv, Int.natAbs_mul, Int.natAbs_natCast]; rfl
  have hprod : ρ / 2 ^ 96 * e.natAbs ≤ 2 ^ 304 :=
    le_trans (Nat.mul_le_mul hhb hea) (by rw [← Nat.pow_add])
  have hq : ρ / 2 ^ 96 * e.natAbs / 2 ^ 148 < 2 ^ 255 := by
    refine lt_of_le_of_lt (b := 2 ^ 156) (Nat.div_le_of_le_mul (le_trans hprod
      (by rw [← Nat.pow_add]))) (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := ρl.drop 3) (b := se.2)
      (va := ρ / 2 ^ (32 * 3))
      (vb := e.natAbs) (na := 8 - 3) (nb := 8) (by norm_num) 4 (r := 20) (by norm_num) 8
      (lt_of_lt_of_le (b := 2 ^ 255) (by
        rw [show 32 * 3 = 96 by norm_num, show 32 * 4 + 20 = 148 by norm_num]; exact hq)
        (Nat.pow_le_pow_right (by norm_num) (by norm_num))))
    (fun vs hv => ⟨hc.mono (by ext_tac), hD.mono (by ext_tac), s2.mono hv⟩) fun dl vs5 e5 hdl => ?_
  have hdl' : LV vs5 dl 8 d.natAbs := hdl.eq (by
    rw [hdn, show 32 * 3 = 96 by norm_num, show 32 * 4 + 20 = 148 by norm_num])
  have hdsign : (if decide (e < 0) then -(d.natAbs : ℤ) else (d.natAbs : ℤ)) = d := by
    have hh0 : (0 : ℤ) ≤ ((ρ / 2 ^ 96 : ℕ) : ℤ) := Int.natCast_nonneg _
    by_cases h : e < 0
    · have : d ≤ 0 := by
        rw [hd]
        have h1 : ((ρ / 2 ^ 96 : ℕ) : ℤ) * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh0 h.le
        have h2 := Int.tdiv_nonneg (a := -(((ρ / 2 ^ 96 : ℕ) : ℤ) * e)) (b := 2 ^ 148) (by omega)
          (by positivity)
        rw [Int.neg_tdiv] at h2
        omega
      simp only [h, decide_true, ↓reduceIte]; omega
    · have : 0 ≤ d := by
        rw [hd]; exact Int.tdiv_nonneg (mul_nonneg hh0 (by omega)) (by positivity)
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hdq : d.natAbs < 2 ^ 255 := by rw [hdn]; exact hq
  refine Spec.gen_step (gCneg_mag_spec ρ₀ (c := c) (s := se.1) (b := decide (e < 0))
      (x := dl) (n := d.natAbs) hdq)
    (fun vs hv => ⟨hc.mono (by ext_tac), s1.mono (by ext_tac), hdl'.mono hv⟩)
    fun ds vs6 e6 hds => ?_
  have hds' : SV vs6 ds d := hds.eq hdsign
  have hρS : SV vs6 ρl (ρ : ℤ) :=
    SV.ofNat (hρl.mono (by ext_tac)) (lt_trans hρ (Nat.pow_lt_pow_right (by norm_num)
        (by norm_num)))
  have hsum : |(ρ : ℤ) + d| < 2 ^ 255 := by
    rw [abs_of_nonneg hpos]; exact lt_trans hlt (pow_lt_pow_right₀ (by norm_num) (by norm_num))
  refine Spec.last (gSAdd_spec ρ₀ (c := c) hsum)
    (fun vs hv => ⟨hc.mono (by ext_tac), hρS.mono hv, hds'.mono hv⟩)
    fun o vs _ h => ⟨(h.nat hpos).eq hnewt.symm, hnlt, hne⟩

end Mathri.Lgamma
