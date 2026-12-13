/-
What a passing `Mathri.Pi.F32.CR.trigPiOK` says about `cos(πt)` and `sin(πt)` (`trigPiOK_sound`):
the Taylor sums at `θ = N·2^-T` as in `Mathri.F32.trigOK_sound` (`trigT_bounds`), at both ends of
`πt ∈ [n·piLo, n·piHi]·2^-s`.
-/
module

public import Mathri.Pi.F32.CR.PiEnc
public import Mathri.F32.TrigEncReal
public import Mathri.Real.PiBounds
public import Mathri.F32.RotReal

@[expose] public section

namespace Mathri.Pi.F32.CR

open Finset Complex Mathri.F32

/-- A term of the sum: `θ^m/m! = ttermT T n m / tdenT T`, `m ≤ trigK`. -/
private theorem ttermT_div {T n m : ℕ} (hm : m ≤ trigK) :
    ((n : ℝ) / 2 ^ T) ^ m / m.factorial = (ttermT T n m : ℝ) / tdenT T := by
  have hd : m.factorial ∣ trigK.factorial := Nat.factorial_dvd_factorial hm
  unfold ttermT tdenT
  push_cast [Nat.cast_div hd (by positivity : (m.factorial : ℝ) ≠ 0)]
  have e : (2 : ℝ) ^ (T * trigK) = 2 ^ (T * (trigK - m)) * (2 ^ T) ^ m := by
    rw [← pow_mul, ← pow_add]; congr 1
    rw [← Nat.mul_add, Nat.sub_add_cancel hm]
  rw [e]
  have h1 : (0 : ℝ) < m.factorial := by positivity
  have h2 : (0 : ℝ) < trigK.factorial := by positivity
  rw [div_pow]
  field_simp

/-- The Taylor sum of `e^(iθ)`, `θ = n·2^-T`: its real part and imaginary part. -/
private theorem tsumT_re_im (T n : ℕ) :
    (∑ m ∈ range trigK, ((n : ℝ) / 2 ^ T * I : ℂ) ^ m / m.factorial).re =
        ((tpartT T n 0 : ℝ) - tpartT T n 2) / tdenT T ∧
      (∑ m ∈ range trigK, ((n : ℝ) / 2 ^ T * I : ℂ) ^ m / m.factorial).im =
        ((tpartT T n 1 : ℝ) - tpartT T n 3) / tdenT T := by
  have hterm : ∀ m ∈ range trigK, ((n : ℝ) / 2 ^ T * I : ℂ) ^ m / m.factorial =
      (((n : ℝ) / 2 ^ T) ^ m / m.factorial : ℝ) * I ^ m := by
    intro m _
    rw [mul_pow]; push_cast; ring
  rw [sum_congr rfl hterm, re_sum, im_sum]
  simp only [tpartT, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  constructor
  · rw [sub_div, sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm' : m ≤ trigK := (mem_range.1 hm).le
    rw [re_ofReal_mul, (I_pow_re_im m).1, ttermT_div hm']
    split_ifs <;> ring
  · rw [sub_div, sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm' : m ≤ trigK := (mem_range.1 hm).le
    rw [im_ofReal_mul, (I_pow_re_im m).2, ttermT_div hm']
    split_ifs <;> ring

/-- **The Taylor bounds** at `θ = N·2^-T`, as the comparisons of `trigPiOK` state them. -/
private theorem trigT_bounds {T N : ℕ} (P kp kn : ℕ) (h0 : 2 * N ≤ (trigK + 1) * 2 ^ T) :
    let θ : ℝ := N / 2 ^ T
    let S : ℝ := 2 ^ P * 2 ^ kn / 2 ^ kp
    let num := 2 ^ (P + kn)
    let den := tdenT T * 2 ^ kp
    (∀ lo : ℕ, lo * den + num * (tpartT T N 2 + 2 * N ^ trigK) ≤ num * tpartT T N 0 →
      (lo : ℝ) ≤ S * Real.cos θ) ∧
    (∀ hi : ℕ, num * (tpartT T N 0 + 2 * N ^ trigK) ≤ hi * den + num * tpartT T N 2 →
      S * Real.cos θ ≤ hi) ∧
    (∀ lo : ℕ, lo * den + num * (tpartT T N 3 + 2 * N ^ trigK) ≤ num * tpartT T N 1 →
      (lo : ℝ) ≤ S * Real.sin θ) ∧
    (∀ hi : ℕ, num * (tpartT T N 1 + 2 * N ^ trigK) ≤ hi * den + num * tpartT T N 3 →
      S * Real.sin θ ≤ hi) := by
  intro θ S num den
  set x : ℂ := (θ : ℂ) * I
  have hθ0 : 0 ≤ θ := by positivity
  have hx : ‖x‖ = θ := by simp [x, Complex.norm_real, abs_of_nonneg hθ0]
  have hb := Complex.exp_bound' (x := x) (n := trigK) (by
    rw [hx]
    have : ((2 * N : ℕ) : ℝ) ≤ ((trigK + 1) * 2 ^ T : ℕ) := by exact_mod_cast h0
    push_cast at this
    rw [div_le_iff₀ (by positivity)]; simp only [θ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    push_cast; linarith only [this])
  rw [hx] at hb
  set Sm := ∑ m ∈ range trigK, x ^ m / (m.factorial : ℂ)
  have hR : θ ^ trigK / trigK.factorial * 2 = ((2 * N ^ trigK : ℕ) : ℝ) / tdenT T := by
    have := ttermT_div (T := T) (n := N) (m := trigK) le_rfl
    unfold ttermT at this; simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, Nat.div_self
      (Nat.factorial_pos _)] at this
    push_cast at this ⊢
    simp only [θ]; rw [this]; ring
  rw [hR] at hb
  have hre := (tsumT_re_im T N).1
  have him := (tsumT_re_im T N).2
  have ex : x = ((N : ℝ) / 2 ^ T * I : ℂ) := by simp [x, θ]
  rw [← ex] at hre him
  have hc : |Real.cos θ - Sm.re| ≤ ((2 * N ^ trigK : ℕ) : ℝ) / tdenT T := by
    have : Real.cos θ = (Complex.exp x).re := by simp [x, Complex.exp_ofReal_mul_I_re]
    rw [this, ← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hb
  have hs : |Real.sin θ - Sm.im| ≤ ((2 * N ^ trigK : ℕ) : ℝ) / tdenT T := by
    have : Real.sin θ = (Complex.exp x).im := by simp [x, Complex.exp_ofReal_mul_I_im]
    rw [this, ← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hb
  rw [hre] at hc
  rw [him] at hs
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hD : (0 : ℝ) < tdenT T := by unfold tdenT; positivity
  simp only [num, den]
  generalize tpartT T N 0 = T0 at c1 c2 ⊢
  generalize tpartT T N 1 = T1 at s1 s2 ⊢
  generalize tpartT T N 2 = T2 at c1 c2 ⊢
  generalize tpartT T N 3 = T3 at s1 s2 ⊢
  generalize 2 * N ^ trigK = Rn at c1 c2 s1 s2 ⊢
  generalize tdenT T = D at c1 c2 s1 s2 hD ⊢
  have hs0 : 0 < S := by positivity
  have key : ∀ {lo : ℕ} {a b : ℕ}, lo * (D * 2 ^ kp) + 2 ^ (P + kn) * (b + Rn) ≤ 2 ^ (P + kn) * a →
      (lo : ℝ) ≤ S * (((a : ℝ) - b) / D - (Rn : ℝ) / D) := by
    intro lo a b hh
    have hh : (lo : ℝ) * (D * 2 ^ kp) + 2 ^ (P + kn) * (b + (Rn : ℝ)) ≤ 2 ^ (P + kn) * a := by
      exact_mod_cast hh
    have e : S * (((a : ℝ) - b) / D - (Rn : ℝ) / D) =
        2 ^ (P + kn) * (a - b - (Rn : ℝ)) / (D * 2 ^ kp) := by
      simp only [S]; rw [pow_add]; field_simp
    rw [e, le_div_iff₀ (by positivity)]; linarith only [hh]
  have key' : ∀ {hi : ℕ} {a b : ℕ}, 2 ^ (P + kn) * (a + Rn) ≤ hi * (D * 2 ^ kp) + 2 ^ (P + kn) * b →
      S * (((a : ℝ) - b) / D + (Rn : ℝ) / D) ≤ hi := by
    intro hi a b hh
    have hh : 2 ^ (P + kn) * ((a : ℝ) + (Rn : ℝ)) ≤ hi * (D * 2 ^ kp) + 2 ^ (P + kn) * b := by
      exact_mod_cast hh
    have e : S * (((a : ℝ) - b) / D + (Rn : ℝ) / D) =
        2 ^ (P + kn) * (a - b + (Rn : ℝ)) / (D * 2 ^ kp) := by
      simp only [S]; rw [pow_add]; field_simp
    rw [e, div_le_iff₀ (by positivity)]; linarith only [hh]
  refine ⟨fun lo hh => (key hh).trans ?_, fun hi hh => le_trans ?_ (key' hh),
    fun lo hh => (key hh).trans ?_, fun hi hh => le_trans ?_ (key' hh)⟩ <;>
    exact mul_le_mul_of_nonneg_left (by linarith only [c1, c2, s1, s2]) hs0.le

theorem piLo_eq : (Mathri.Real.piLo : ℝ) = piLoN / 2 ^ 230 := by
  unfold Mathri.Real.piLo piLoN; push_cast; ring

theorem piHi_eq : (Mathri.Real.piHi : ℝ) = piHiN / 2 ^ 230 := by
  unfold Mathri.Real.piHi piHiN; push_cast; ring

set_option maxRecDepth 8000 in
/-- **A passing `trigPiOK`**: `clo ≤ 2^P·cos(πt)·2^kn/2^kp ≤ chi` and the same for `sin`,
`t = n·2^-s`, with `πt ≤ π/2`. -/
theorem trigPiOK_sound {P s n kp kn clo chi slo shi : ℕ}
    (h : trigPiOK P s n kp kn clo chi slo shi = true) :
    let θ : ℝ := Real.pi * (n / 2 ^ s)
    let S : ℝ := 2 ^ P * 2 ^ kn / 2 ^ kp
    (clo : ℝ) ≤ S * Real.cos θ ∧ S * Real.cos θ ≤ chi ∧
      (slo : ℝ) ≤ S * Real.sin θ ∧ S * Real.sin θ ≤ shi ∧ θ ≤ Real.pi / 2 := by
  intro θ S
  simp only [trigPiOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have hL4 : piLoN < 4 * 2 ^ 230 := by unfold piLoN; norm_num
  have hrange : ∀ N, N ≤ n * piHiN → 2 * N ≤ (trigK + 1) * 2 ^ (s + 230) := by
    intro N hN
    have : 2 * N < 4 * 2 ^ (s + 230) := by
      rw [pow_add]
      calc 2 * N ≤ 2 * (n * piHiN) := by omega
        _ ≤ 2 ^ s * piLoN := h0
        _ < 2 ^ s * (4 * 2 ^ 230) := Nat.mul_lt_mul_of_pos_left hL4 (Nat.two_pow_pos _)
        _ = 4 * (2 ^ s * 2 ^ 230) := by ring
    unfold trigK; omega
  have hlh : n * piLoN ≤ n * piHiN := Nat.mul_le_mul_left _ (by unfold piLoN piHiN; norm_num)
  obtain ⟨l1, -, -, l4⟩ := trigT_bounds P kp kn (hrange _ le_rfl)
  obtain ⟨-, u2, u3, -⟩ := trigT_bounds P kp kn (hrange _ hlh)
  have l1 := l1 _ h1
  have l4 := l4 _ h4
  have u2 := u2 _ h2
  have u3 := u3 _ h3
  have hpl := Mathri.Real.piLo_lt
  have hph := Mathri.Real.lt_piHi
  rw [piLo_eq] at hpl
  rw [piHi_eq] at hph
  have ht : (0 : ℝ) ≤ n / 2 ^ s := by positivity
  have e : ∀ q : ℕ, ((n * q : ℕ) : ℝ) / 2 ^ (s + 230) = (q / 2 ^ 230) * (n / 2 ^ s) := by
    intro q; push_cast; rw [pow_add]; field_simp
  rw [e] at l1 l4 u2 u3
  have hθl : (piLoN / 2 ^ 230) * (n / 2 ^ s) ≤ θ := mul_le_mul_of_nonneg_right hpl.le ht
  have hθh : θ ≤ (piHiN / 2 ^ 230) * (n / 2 ^ s) := mul_le_mul_of_nonneg_right hph.le ht
  have hh2 : (piHiN / 2 ^ 230) * ((n : ℝ) / 2 ^ s) ≤ (piLoN / 2 ^ 230) / 2 := by
    have : ((2 * (n * piHiN) : ℕ) : ℝ) ≤ ((2 ^ s * piLoN : ℕ) : ℝ) := by exact_mod_cast h0
    push_cast at this
    rw [div_mul_div_comm, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [this, (by positivity : (0 : ℝ) < 2 ^ 230)]
  have hA0 : (0 : ℝ) < piLoN := by unfold piLoN; norm_num
  clear h0 h1 h2 h3 h4 hrange hlh hL4 e
  generalize (piLoN : ℝ) = A at *
  generalize (piHiN : ℝ) = B at *
  have hQ : (0 : ℝ) < 2 ^ 230 := by positivity
  generalize (2 : ℝ) ^ 230 = Q at *
  have hl0 : 0 ≤ (A / Q : ℝ) * (n / 2 ^ s) := by positivity
  have hθ2 : θ ≤ Real.pi / 2 := by linarith only [hθh, hh2, hpl]
  have hS : 0 ≤ S := by positivity
  have pi0 := Real.pi_pos
  refine ⟨l1.trans ?_, le_trans ?_ u2, u3.trans ?_, le_trans ?_ l4, hθ2⟩
  · exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (hl0.trans hθl)
      (by linarith only [hh2, hpl, pi0]) hθh) hS
  · exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi hl0
      (by linarith only [hθ2, pi0]) hθl) hS
  · exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [hl0, pi0]) hθ2 hθl) hS
  · exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [ht, pi0, mul_nonneg pi0.le ht]) (by linarith only [hh2, hpl]) hθh) hS

/-- `trigPiQ`: `q` encloses `cos` and `sin` at `π·n·2^-s`. -/
theorem trigPiQ_sound {P s n : ℕ} {q : Mathri.LaneGeo.RQ} (h : trigPiQ P s n q = true) :
    RotEnc P q (Real.pi * (n / 2 ^ s)) := by
  obtain ⟨a, b, c, d, -⟩ := trigPiOK_sound h
  simp only [pow_zero, mul_one, div_one] at a b c d
  exact ⟨a, b, c, d⟩

/-- **A passing `trigPiListOK`**: `cs[i]` encloses `cos` and `sin` at `2^i·π·n·2^-s`. -/
theorem trigPiListOK_sound {P s : ℕ} : ∀ {n : ℕ} {cs : List Mathri.LaneGeo.RQ},
    trigPiListOK P s n cs = true → ∀ i (h : i < cs.length),
      RotEnc P cs[i] (2 ^ i * (Real.pi * (n / 2 ^ s)))
  | _, [], _, i, h => absurd h (by simp)
  | n, c :: cs, hc, i, h => by
    simp only [trigPiListOK, Bool.and_eq_true] at hc
    cases i with
    | zero => simpa using trigPiQ_sound hc.1
    | succ i =>
      have := trigPiListOK_sound hc.2 i (by simpa using h)
      have e : (2 : ℝ) ^ i * (Real.pi * (((2 * n : ℕ) : ℝ) / 2 ^ s)) =
          2 ^ (i + 1) * (Real.pi * (n / 2 ^ s)) := by
        push_cast; ring
      simp only [List.getElem_cons_succ]
      rw [e] at this
      exact this

end Mathri.Pi.F32.CR
