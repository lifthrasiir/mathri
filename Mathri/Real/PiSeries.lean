/-
Polynomials against the Taylor series of `sin(πt)/t` and `cos(πt)` in `S = t²`, by integer arithmetic
in the kernel. The coefficients `±π^k/k!` are given as integers in units of `2^-M`, checked against
the enclosure of π (`tayOK`); the difference to another integer polynomial, on `S = (b + a·x)/512`,
`|x| ≤ 1`, is bounded by its coefficients in the Chebyshev basis (`onIv`, `Mathri.Poly.supLe`), with
no subdivision.
-/
module

public import Mathri.Real.PolyBound
public import Mathri.Real.PiBounds
public import Mathri.Real.SinTaylor
import Mathri.Real.CosTaylor
import Mathri.Sin.OddPolyApprox

@[expose] public section

namespace Mathri.Real.PiSeries

open Mathri.Poly Finset

/-! ## The series -/

/-- `σ·π^k/k! + S·(-σ·π^(k+2)/(k+2)! + …)`, `n` terms. -/
noncomputable def tay : ℤ → ℕ → ℕ → ℝ → ℝ
  | _, _, 0, _ => 0
  | σ, k, n + 1, S => σ * (Real.pi ^ k / (k.factorial : ℝ)) + S * tay (-σ) (k + 2) n S

/-- The coefficients as integers in units of `2^-M`: `±T` for the magnitudes `T` of `Ts`. -/
def sig : ℤ → List ℤ → List ℤ
  | _, [] => []
  | σ, T :: Ts => σ * T :: sig (-σ) Ts

/-- Each `T` is within 1 of `2^M·π^k/k!`. -/
def tayOK (M : ℕ) : ℕ → List ℤ → Bool
  | _, [] => true
  | k, T :: Ts => decide (((T - 1) * k.factorial : ℚ) ≤ 2 ^ M * piLo ^ k) &&
      decide ((2 ^ M * piHi ^ k : ℚ) ≤ (T + 1) * k.factorial) && tayOK M (k + 2) Ts

theorem tay_near {M : ℕ} : ∀ {Ts : List ℤ} {k : ℕ} {σ : ℤ}, tayOK M k Ts = true → (σ = 1 ∨ σ = -1) →
    ∀ {S : ℝ}, 0 ≤ S → S ≤ 1 / 2 → |2 ^ M * tay σ k Ts.length S - ev (sig σ Ts) S| ≤ 2
  | [], _, _, _, _, S, _, _ => by simp [tay, sig, ev]
  | T :: Ts, k, σ, h, hσ, S, h0, h1 => by
    simp only [tayOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hu⟩, ht⟩ := h
    have ih := tay_near ht (σ := -σ) (by rcases hσ with h | h <;> subst h <;> simp) h0 h1
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hl' : ((T : ℝ) - 1) * k.factorial ≤ 2 ^ M * (piLo : ℝ) ^ k := by exact_mod_cast hl
    have hu' : (2 : ℝ) ^ M * (piHi : ℝ) ^ k ≤ (T + 1) * k.factorial := by exact_mod_cast hu
    have p0 : (0 : ℝ) ≤ piLo := by unfold piLo; push_cast; positivity
    have pl := pow_le_pow_left₀ p0 piLo_lt.le k
    have pu := pow_le_pow_left₀ Real.pi_pos.le lt_piHi.le k
    have h2 : (0 : ℝ) < 2 ^ M := by positivity
    have e1 : |2 ^ M * (Real.pi ^ k / (k.factorial : ℝ)) - T| ≤ 1 := by
      rw [mul_div_assoc', abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hf]
        have := mul_le_mul_of_nonneg_left pl h2.le
        linarith only [this, hl']
      · rw [sub_le_iff_le_add, div_le_iff₀ hf]
        have := mul_le_mul_of_nonneg_left pu h2.le
        linarith only [this, hu']
    simp only [List.length_cons, tay, sig, ev]
    rw [show (2 : ℝ) ^ M * (σ * (Real.pi ^ k / (k.factorial : ℝ)) + S * tay (-σ) (k + 2) Ts.length S) -
        (((σ * T : ℤ) : ℝ) + S * ev (sig (-σ) Ts) S) =
        σ * (2 ^ M * (Real.pi ^ k / (k.factorial : ℝ)) - T) +
          S * (2 ^ M * tay (-σ) (k + 2) Ts.length S - ev (sig (-σ) Ts) S) by push_cast; ring]
    have hσ1 : |(σ : ℝ)| = 1 := by rcases hσ with h | h <;> subst h <;> simp
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hσ1, one_mul, abs_of_nonneg h0]
    have := mul_le_mul h1 ih (abs_nonneg _) (by norm_num)
    linarith only [e1, this]

theorem tay_eq_sum (σ : ℤ) (k n : ℕ) (S : ℝ) :
    tay σ k n S = ∑ i ∈ range n, σ * (-1) ^ i * Real.pi ^ (k + 2 * i) / ((k + 2 * i).factorial : ℝ) * S ^ i := by
  induction n generalizing σ k with
  | zero => simp [tay]
  | succ n ih =>
    rw [tay, ih, sum_range_succ', mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [show k + 2 + 2 * i = k + 2 * (i + 1) by ring]; push_cast; ring
    · simp; ring

private theorem quarter_pow {t : ℝ} (ht : |t| ≤ 1 / 2) (n : ℕ) : (t * t) ^ n ≤ (1 / 4 : ℝ) ^ n := by
  refine pow_le_pow_left₀ (mul_self_nonneg t) ?_ n
  rw [← abs_mul_abs_self t]
  have := mul_le_mul ht ht (abs_nonneg t) (by norm_num)
  linarith only [this]

/-- `sin(πt)` against `n + 1` terms of its series, for `|t| ≤ 1/2`. -/
theorem sin_tay (n : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |t * tay 1 1 (n + 1) (t * t) - Real.sin (Real.pi * t)| ≤
      |t| * (Real.pi ^ (2 * n + 3) * (1 / 4) ^ (n + 1) / ((2 * n + 3).factorial : ℝ)) := by
  have hT := abs_sin_sub_taylor_le (Real.pi * t) (2 * n + 2)
  rw [sum_range_succ, Mathri.Kernel.sin_taylor_odd] at hT
  have h0 : iteratedDeriv (2 * n + 2) Real.sin 0 = 0 := by
    rw [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    unfold FloatLib.Numerics.Enclosure.sinCoefficient; rw [ite_eq_left (by omega)]; simp
  rw [h0, zero_mul, zero_div, add_zero] at hT
  have hs : ∑ j ∈ range (n + 1),
      (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * (Real.pi * t) ^ (2 * j + 1) =
        t * tay 1 1 (n + 1) (t * t) := by
    rw [tay_eq_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show 1 + 2 * j = 2 * j + 1 by ring, show t * t = t ^ 2 by ring]; push_cast; ring
  rw [hs, abs_sub_comm] at hT
  refine hT.trans ?_
  have hf : (0 : ℝ) < ((2 * n + 3).factorial : ℝ) := by positivity
  rw [show 2 * n + 2 + 1 = 2 * n + 3 by ring, abs_mul, abs_of_pos Real.pi_pos,
    show (Real.pi * |t|) ^ (2 * n + 3) = |t| * (Real.pi ^ (2 * n + 3) * (|t| * |t|) ^ (n + 1)) by ring,
    abs_mul_abs_self, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (quarter_pow ht _) (by positivity)) hf.le) (abs_nonneg t)

/-- `cos(πt)` against `n + 1` terms of its series, for `|t| ≤ 1/2`. -/
theorem cos_tay (n : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |tay 1 0 (n + 1) (t * t) - Real.cos (Real.pi * t)| ≤
      Real.pi ^ (2 * n + 2) * (1 / 4) ^ (n + 1) / ((2 * n + 2).factorial : ℝ) := by
  have hT := abs_cos_sub_taylor_le (Real.pi * t) (2 * n + 1)
  rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring, cos_taylor_even] at hT
  have hs : ∑ j ∈ range (n + 1),
      (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * (Real.pi * t) ^ (2 * j) = tay 1 0 (n + 1) (t * t) := by
    rw [tay_eq_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [zero_add, show t * t = t ^ 2 by ring]; push_cast; ring
  rw [hs, abs_sub_comm] at hT
  refine hT.trans ?_
  have hf : (0 : ℝ) < ((2 * n + 2).factorial : ℝ) := by positivity
  rw [abs_mul, abs_of_pos Real.pi_pos,
    show (Real.pi * |t|) ^ (2 * n + 2) = Real.pi ^ (2 * n + 2) * (|t| * |t|) ^ (n + 1) by ring,
    abs_mul_abs_self]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (quarter_pow ht _) (by positivity)) hf.le

/-! ## On an interval -/

/-- `512^(n-1)·p((b + a·x)/512)`, for `n` coefficients. -/
def comp (b a : ℤ) : List ℤ → List ℤ
  | [] => []
  | d :: ds => force (comp b a ds) fun r => add [d * 512 ^ ds.length] (mulLin b a r)

theorem ev_comp (b a : ℤ) (x : ℝ) : ∀ p : List ℤ,
    512 * ev (comp b a p) x = 512 ^ p.length * ev p ((b + a * x) / 512)
  | [] => by simp [comp, ev]
  | d :: ds => by
    have ih := ev_comp b a x ds
    simp only [comp, force_eq, ev_add, ev_mulLin, ev, List.length_cons]
    push_cast
    rw [pow_succ]
    linear_combination (b + a * x) * ih

/-- `|p| ≤ E` on `[(b - a)/512, (b + a)/512]`. -/
def onIv (b a : ℤ) (p : List ℤ) (E : ℕ) : Bool :=
  force (comp b a p) (supLe · (E * 512 ^ (p.length - 1)))

theorem onIv_spec {b a : ℤ} {p : List ℤ} {E : ℕ} (hp : p ≠ []) (h : onIv b a p E = true) (ha : 0 < a) {S : ℝ}
    (h1 : ((b - a : ℤ) : ℝ) / 512 ≤ S) (h2 : S ≤ ((b + a : ℤ) : ℝ) / 512) : |ev p S| ≤ E := by
  unfold onIv at h; rw [force_eq] at h
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast at h1 h2
  have hx : |(512 * S - b) / a| ≤ 1 := by
    rw [abs_div, abs_of_pos ha', div_le_one ha', abs_le]
    constructor <;> linarith only [h1, h2]
  have h3 := supLe_spec h hx
  have h4 := ev_comp b a ((512 * S - b) / a) p
  rw [show ((b : ℝ) + a * ((512 * S - b) / a)) / 512 = S by field_simp; ring] at h4
  obtain ⟨n, hn⟩ : ∃ n, p.length = n + 1 := ⟨p.length - 1, by
    have := List.length_pos_iff.2 hp; omega⟩
  rw [hn, pow_succ] at h4
  rw [hn, Nat.add_sub_cancel] at h3
  have h5 : ev (comp b a p) ((512 * S - b) / a) = 512 ^ n * ev p S := by linarith only [h4]
  rw [h5, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 512 ^ n)] at h3
  push_cast at h3
  exact le_of_mul_le_mul_left (by linarith only [h3]) (by positivity : (0 : ℝ) < 512 ^ n)

/-- The difference of two integer polynomials. -/
def sub (p q : List ℤ) : List ℤ := add p (smul (-1) q)

theorem ev_sub (p q : List ℤ) (x : ℝ) : ev (sub p q) x = ev p x - ev q x := by
  rw [sub, ev_add, ev_smul]; push_cast; ring

/-- **A polynomial against the series**: `ev C` in units of `2^-M` is within `(E + 2)·2^-M` of
`tay`, from the check of the difference. -/
theorem fit {M k : ℕ} {C Ts : List ℤ} {b a : ℤ} {E : ℕ} (hT : tayOK M k Ts = true)
    (hD : onIv b a (sub C (sig 1 Ts)) E = true) (hp : sub C (sig 1 Ts) ≠ []) (ha : 0 < a) (hba : a ≤ b)
    (hb : b + a ≤ 256) {S : ℝ} (h1 : ((b - a : ℤ) : ℝ) / 512 ≤ S) (h2 : S ≤ ((b + a : ℤ) : ℝ) / 512) :
    |ev C S / 2 ^ M - tay 1 k Ts.length S| ≤ (E + 2) / 2 ^ M := by
  have h0 : 0 ≤ S := le_trans (div_nonneg (by exact_mod_cast sub_nonneg.2 hba) (by norm_num)) h1
  have h3 : S ≤ 1 / 2 := h2.trans (by
    have : ((b + a : ℤ) : ℝ) ≤ 256 := by exact_mod_cast hb
    linarith only [this])
  have e1 := onIv_spec hp hD ha h1 h2
  rw [ev_sub] at e1
  have e2 := tay_near hT (Or.inl rfl) h0 h3
  have h2M : (0 : ℝ) < 2 ^ M := by positivity
  rw [show ev C S / 2 ^ M - tay 1 k Ts.length S =
    ((ev C S - ev (sig 1 Ts) S) - (2 ^ M * tay 1 k Ts.length S - ev (sig 1 Ts) S)) / 2 ^ M by
      field_simp; ring, abs_div, abs_of_pos h2M]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add e1 e2)) h2M.le

/-- **A lower bound** `V`: the check of `p - (V + R)` within `R`. -/
theorem ge_of_onIv {b a : ℤ} {p : List ℤ} {V R : ℕ} (h : onIv b a (sub p [(V + R : ℕ)]) R = true)
    (hp : sub p [((V + R : ℕ) : ℤ)] ≠ []) (ha : 0 < a) {S : ℝ}
    (h1 : ((b - a : ℤ) : ℝ) / 512 ≤ S) (h2 : S ≤ ((b + a : ℤ) : ℝ) / 512) : (V : ℝ) ≤ ev p S := by
  have := (abs_le.1 (onIv_spec hp h ha h1 h2)).1
  rw [ev_sub] at this
  simp only [ev] at this
  push_cast at this
  linarith only [this]

/-- Four terms of `sin(πt)/t`, as the lower bound `sinL`. -/
theorem tay4 (S : ℝ) : tay 1 1 4 S = Real.pi * sinL (Real.pi ^ 2 * S) := by
  simp only [tay, sinL, Nat.factorial]; push_cast; ring

/-- **A relative fit** on a piece: `|ev C/2^M - tay| ≤ κ·π·sinL(π²S)`, from a bound `E` of the
difference and `V` of the series. -/
theorem fitRel {M : ℕ} {C Ts T4 : List ℤ} {b a : ℤ} {E V R : ℕ} {κ : ℝ} (hT : tayOK M 1 Ts = true)
    (hT4 : tayOK M 1 T4 = true) (h4 : T4.length = 4)
    (hD : onIv b a (sub C (sig 1 Ts)) E = true) (hV : onIv b a (sub (sig 1 T4) [(V + R : ℕ)]) R = true)
    (hp : sub C (sig 1 Ts) ≠ []) (hp4 : sub (sig 1 T4) [((V + R : ℕ) : ℤ)] ≠ []) (ha : 0 < a) (hba : a ≤ b)
    (hb : b + a ≤ 256) (hκ0 : 0 ≤ κ) (hκ : (E + 2 : ℝ) ≤ κ * (V - 2)) {S : ℝ}
    (h1 : ((b - a : ℤ) : ℝ) / 512 ≤ S) (h2 : S ≤ ((b + a : ℤ) : ℝ) / 512) :
    |ev C S / 2 ^ M - tay 1 1 Ts.length S| ≤ κ * (Real.pi * sinL (Real.pi ^ 2 * S)) := by
  refine (fit hT hD hp ha hba hb h1 h2).trans ?_
  have h0 : 0 ≤ S := le_trans (div_nonneg (by exact_mod_cast sub_nonneg.2 hba) (by norm_num)) h1
  have h3 : S ≤ 1 / 2 := h2.trans (by
    have : ((b + a : ℤ) : ℝ) ≤ 256 := by exact_mod_cast hb
    linarith only [this])
  have e1 := ge_of_onIv hV hp4 ha h1 h2
  have e2 := (abs_le.1 (tay_near hT4 (Or.inl rfl) h0 h3)).1
  rw [h4, tay4] at e2
  have h2M : (0 : ℝ) < 2 ^ M := by positivity
  rw [div_le_iff₀ h2M]
  have e3 : (V : ℝ) - 2 ≤ 2 ^ M * (Real.pi * sinL (Real.pi ^ 2 * S)) := by linarith only [e1, e2]
  have := mul_le_mul_of_nonneg_left e3 hκ0
  linarith only [this, hκ]

/-- **A quotient of polynomials against `tan`**: `P·cos - Q·sin` in the series, both in units of
`2^-M`, from the check of the integer polynomial. -/
theorem fit2 {M : ℕ} {P Q TS TC : List ℤ} {b a : ℤ} {E : ℕ} (hS : tayOK M 1 TS = true)
    (hC : tayOK M 0 TC = true) (hD : onIv b a (sub (mul P (sig 1 TC)) (mul Q (sig 1 TS))) E = true)
    (hp : sub (mul P (sig 1 TC)) (mul Q (sig 1 TS)) ≠ []) (ha : 0 < a) (hba : a ≤ b) (hb : b + a ≤ 256)
    {S : ℝ} (h1 : ((b - a : ℤ) : ℝ) / 512 ≤ S) (h2 : S ≤ ((b + a : ℤ) : ℝ) / 512)
    (hP : |ev P S / 2 ^ M| ≤ 8) (hQ : |ev Q S / 2 ^ M| ≤ 8) :
    |ev P S / 2 ^ M * tay 1 0 TC.length S - ev Q S / 2 ^ M * tay 1 1 TS.length S| ≤
      E / 2 ^ (2 * M) + 32 / 2 ^ M := by
  have h0 : 0 ≤ S := le_trans (div_nonneg (by exact_mod_cast sub_nonneg.2 hba) (by norm_num)) h1
  have h3 : S ≤ 1 / 2 := h2.trans (by
    have : ((b + a : ℤ) : ℝ) ≤ 256 := by exact_mod_cast hb
    linarith only [this])
  have e1 := onIv_spec hp hD ha h1 h2
  rw [ev_sub, ev_mul, ev_mul] at e1
  have eC := tay_near hC (Or.inl rfl) h0 h3
  have eS := tay_near hS (Or.inl rfl) h0 h3
  have h2M : (0 : ℝ) < 2 ^ M := by positivity
  set p := ev P S / 2 ^ M
  set q := ev Q S / 2 ^ M
  have hp' : ev P S = p * 2 ^ M := by simp only [p]; field_simp
  have hq' : ev Q S = q * 2 ^ M := by simp only [q]; field_simp
  rw [hp', hq'] at e1
  set C := tay 1 0 TC.length S
  set Z := tay 1 1 TS.length S
  have k1 : |p * (2 ^ M * C - ev (sig 1 TC) S)| ≤ 16 := by
    rw [abs_mul]; exact (mul_le_mul hP eC (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have k2 : |q * (2 ^ M * Z - ev (sig 1 TS) S)| ≤ 16 := by
    rw [abs_mul]; exact (mul_le_mul hQ eS (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have k3 : |(p * C - q * Z) * 2 ^ (2 * M)| ≤ E + 32 * 2 ^ M := by
    rw [show (p * C - q * Z) * 2 ^ (2 * M) =
      (p * 2 ^ M * ev (sig 1 TC) S - q * 2 ^ M * ev (sig 1 TS) S) +
        (p * (2 ^ M * C - ev (sig 1 TC) S) - q * (2 ^ M * Z - ev (sig 1 TS) S)) * 2 ^ M by
      rw [two_mul, pow_add]; ring]
    refine (abs_add_le _ _).trans (add_le_add e1 ?_)
    rw [abs_mul, abs_of_pos h2M]
    refine mul_le_mul_of_nonneg_right ?_ h2M.le
    have := abs_sub (p * (2 ^ M * C - ev (sig 1 TC) S)) (q * (2 ^ M * Z - ev (sig 1 TS) S))
    linarith only [this, k1, k2]
  have h22 : (0 : ℝ) < 2 ^ (2 * M) := by positivity
  rw [abs_mul, abs_of_pos h22] at k3
  rw [show (E : ℝ) / 2 ^ (2 * M) + 32 / 2 ^ M = (E + 32 * 2 ^ M) / 2 ^ (2 * M) by
    rw [two_mul, pow_add]; field_simp, le_div_iff₀ h22]
  exact k3

end Mathri.Real.PiSeries
