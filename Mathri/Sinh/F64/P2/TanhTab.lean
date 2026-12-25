/-
Proof of `mathri_tanh_p2_tab` (`Mathri.Sinh.F64.P2.TanhTabFn`), with no axiom. With `x = σ·(c + R)`
(`Mathri.Sinh.tqRed`), `T`, `A` the entries nearest to `tanh c` and `1 - tanh² c`, and in units of
`2^-53·T`:

* `T` costs 1;
* `(1 + P1·R²)·R/(1 + Q1·R²)` is within `67·2^-53·|R|` of `tanh R` for `|R| ≤ 1/64` and within
  `381·2^-53·|R|` for `|R| ≤ 1/32`, which only the rows above 2 reach, where `A ≤ 3/40`; with
  `A·c ≤ tanh c` and `|R| ≤ c/65` it costs less than `1.5`;
* the roundings of the correction cost less than `0.1`, and that of the sum 1.
-/
module

public import Mathri.Sinh.F64.P2.TanhTabFn
public import Mathri.Sinh.Spec
import FloatLib.Tactic.Interval
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Sinh.F64.CR.TanhQuickRed
import Mathri.Sinh.F64.P0.TanhQuick

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The unit of the errors. -/
local notation "e₅₃" => (1 / 9007199254740992 : ℝ)

/-! ## The table's roundings -/

/-- `T` is within half a unit of `T + Tl`, relatively. -/
def tqTlOK (T : List (BitVec 64)) : Bool := (List.range 192).all fun i =>
  match ExecFloat.Binary.toRat? (tqE T i 0), ExecFloat.Binary.toRat? (tqE T i 1) with
  | some a, some b => decide (|b| * 2 ^ 53 ≤ a)
  | _, _ => false

private theorem tqTl_spec {T : List (BitVec 64)} (h : tqTlOK T = true) {i : ℕ} (hi : i < 192) :
    |val (tqE T i 1)| ≤ e₅₃ * val (tqE T i 0) := by
  have h1 := List.all_eq_true.1 h i (List.mem_range.2 hi)
  split at h1
  · next a b ha hb =>
    have h2 := of_decide_eq_true h1
    have h3 : |(b : ℝ)| * 2 ^ 53 ≤ (a : ℝ) := by exact_mod_cast h2
    rw [show val (tqE T i 0) = (a : ℝ) from ExecFloat.Binary.toReal_of_toRat?_eq_some ha,
      show val (tqE T i 1) = (b : ℝ) from ExecFloat.Binary.toReal_of_toRat?_eq_some hb]
    norm_num at h3 ⊢; linarith only [h3]
  · exact absurd h1 (by simp)

/-! ## The rational approximation -/

private noncomputable def p1 : ℝ := 4803682744986021 / 72057594037927936
private noncomputable def q1 : ℝ := 7205720186910267 / 18014398509481984

private theorem t2_consts : (Fin64 (d64 wT2P) ∧ val (d64 wT2P) = p1) ∧
    (Fin64 (d64 wT2Q) ∧ val (d64 wT2Q) = q1) ∧ Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  have h1 := of_decodes (w := wT2P) (q := 4803682744986021 / 72057594037927936) (by decide +kernel)
  have h2 := of_decodes (w := wT2Q) (q := 7205720186910267 / 18014398509481984) (by decide +kernel)
  have h3 := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact ⟨⟨h1.1, by rw [h1.2]; unfold p1; norm_num⟩, ⟨h2.1, by rw [h2.2]; unfold q1; norm_num⟩, h3.1,
    by rw [h3.2]; norm_num⟩

/-- `(1 + p1·w)·C(w) - (1 + q1·w)·S(w)`, `C` and `S` the Taylor polynomials of `cosh R` and
`sinh R/R` in `w = R²` to degree 4. -/
private noncomputable def gP (w : ℝ) : ℝ :=
  w * ((p1 - q1 + 1 / 3) + w * ((p1 / 2 + 1 / 24 - q1 / 6 - 1 / 120) + w * ((p1 / 24 + 1 / 720 -
    q1 / 120 - 1 / 5040) + w * ((p1 / 720 + 1 / 40320 - q1 / 5040 - 1 / 362880) +
      w * (p1 / 40320 - q1 / 362880)))))

private theorem gP_a {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (1 / 1024)) : |gP w| ≤ 381 * e₅₃ := by
  unfold gP p1 q1
  interval (depth := 14) (precision := 128)

private theorem gP_b {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (1 / 4096)) : |gP w| ≤ 67 * e₅₃ := by
  unfold gP p1 q1
  interval (depth := 14) (precision := 128)

/-- `R·(1 + p1·R²)/(1 + q1·R²)` against `tanh R`. -/
private theorem t2_rat {R K : ℝ} (hR : |R| ≤ 1 / 32) (hK : |gP (R * R)| ≤ K) :
    |R * (1 + p1 * (R * R)) - (1 + q1 * (R * R)) * Real.tanh R| ≤ |R| * (K + e₅₃) := by
  have b1 := Real.exp_bound (x := R) (hR.trans (by norm_num)) (n := 10) (by norm_num)
  have b2 := Real.exp_bound (x := -R) (by rw [abs_neg]; exact hR.trans (by norm_num)) (n := 10)
    (by norm_num)
  rw [abs_neg] at b2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b1 b2
  have h9 : |R| ^ 10 ≤ |R| * (1 / 32) ^ 9 := by
    rw [show |R| ^ 10 = |R| * |R| ^ 9 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg R) hR 9) (abs_nonneg R)
  have hR0 := abs_nonneg R
  set C : ℝ := 1 + R ^ 2 / 2 + R ^ 4 / 24 + R ^ 6 / 720 + R ^ 8 / 40320 with hCd
  set S : ℝ := R + R ^ 3 / 6 + R ^ 5 / 120 + R ^ 7 / 5040 + R ^ 9 / 362880 with hSd
  obtain ⟨u1, u2⟩ := abs_le.1 b1
  obtain ⟨u3, u4⟩ := abs_le.1 b2
  have hC : |Real.cosh R - C| ≤ |R| * (e₅₃ / 100) := by
    rw [Real.cosh_eq, abs_le]; push_cast at u1 u2 u3 u4; norm_num at u1 u2 u3 u4 h9 ⊢
    constructor <;> linarith only [u1, u2, u3, u4, h9, hR0, hCd]
  have hS : |Real.sinh R - S| ≤ |R| * (e₅₃ / 100) := by
    rw [Real.sinh_eq, abs_le]; push_cast at u1 u2 u3 u4; norm_num at u1 u2 u3 u4 h9 ⊢
    constructor <;> linarith only [u1, u2, u3, u4, h9, hR0, hSd]
  have hw : |R * R| ≤ 1 / 1024 := (pm hR hR).trans (by norm_num)
  have kp : |p1| ≤ 1 := by unfold p1; norm_num [abs_le]
  have kq : |q1| ≤ 1 := by unfold q1; norm_num [abs_le]
  have n1 : |R * (1 + p1 * (R * R))| ≤ 2 := by
    have := pm hR ((abs_add_le 1 (p1 * (R * R))).trans (add_le_add abs_one.le (pm kp hw)))
    exact this.trans (by norm_num)
  have n2 : |1 + q1 * (R * R)| ≤ 2 :=
    ((abs_add_le 1 (q1 * (R * R))).trans (add_le_add abs_one.le (pm kq hw))).trans (by norm_num)
  have hc := Real.one_le_cosh R
  have hc0 := Real.cosh_pos R
  have e : (R * (1 + p1 * (R * R)) - (1 + q1 * (R * R)) * Real.tanh R) * Real.cosh R =
      R * gP (R * R) + R * (1 + p1 * (R * R)) * (Real.cosh R - C) -
        (1 + q1 * (R * R)) * (Real.sinh R - S) := by
    have : Real.tanh R * Real.cosh R = Real.sinh R := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp
    rw [sub_mul, mul_assoc (1 + q1 * (R * R)), this]
    unfold gP; ring
  have a1 := pm (le_refl |R|) hK
  have a2 := pm n1 hC
  have a3 := pm n2 hS
  have b3 := abs_sub (R * gP (R * R) + R * (1 + p1 * (R * R)) * (Real.cosh R - C))
    ((1 + q1 * (R * R)) * (Real.sinh R - S))
  have b4 := abs_add_le (R * gP (R * R)) (R * (1 + p1 * (R * R)) * (Real.cosh R - C))
  rw [← e, abs_mul, abs_of_pos hc0] at b3
  have b5 := le_mul_of_one_le_right
    (abs_nonneg (R * (1 + p1 * (R * R)) - (1 + q1 * (R * R)) * Real.tanh R)) hc
  norm_num [-abs_mul] at a1 a2 a3 ⊢; linarith only [a1, a2, a3, b3, b4, b5, hR0]

/-! ## The rows -/

/-- The addition theorem over the denominator `q`. -/
private theorem tanh_add_q {c R q : ℝ} (hq : q ≠ 0) :
    Real.tanh (c + R) = Real.tanh c + (1 - Real.tanh c ^ 2) * (q * Real.tanh R) /
      (q + Real.tanh c * (q * Real.tanh R)) := by
  have p1 := (Real.cosh_pos c).ne'
  have p2 := (Real.cosh_pos R).ne'
  have p3 := (Real.cosh_pos (c + R)).ne'
  have h1 : 1 + Real.tanh c * Real.tanh R = Real.cosh (c + R) / (Real.cosh c * Real.cosh R) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.cosh_add]; field_simp
  have h2 : 1 + Real.tanh c * Real.tanh R ≠ 0 := by
    rw [h1]; exact div_ne_zero p3 (mul_ne_zero p1 p2)
  have h3 : Real.tanh (c + R) = (Real.tanh c + Real.tanh R) / (1 + Real.tanh c * Real.tanh R) := by
    rw [h1, Real.tanh_eq_sinh_div_cosh (c + R), Real.sinh_add, Real.tanh_eq_sinh_div_cosh c,
      Real.tanh_eq_sinh_div_cosh R]
    field_simp
  have h4 : q + Real.tanh c * (q * Real.tanh R) = q * (1 + Real.tanh c * Real.tanh R) := by ring
  rw [h3, h4]
  field_simp
  ring

/-- `(1 - tanh² c)·c ≤ tanh c`, and above 2 the slope is below `3/40`. -/
private theorem slope {c : ℝ} (hc : 0 < c) : (1 - Real.tanh c ^ 2) * c ≤ Real.tanh c ∧
    0 < 1 - Real.tanh c ^ 2 ∧ 1 - Real.tanh c ^ 2 ≤ 1 ∧ 0 ≤ Real.tanh c ∧ Real.tanh c ≤ 1 ∧
      (2 ≤ c → 1 - Real.tanh c ^ 2 ≤ 74 / 1000) := by
  have h0 := Real.cosh_pos c
  have h1 := Real.one_le_cosh c
  have h2 : c ≤ Real.sinh c := Real.self_le_sinh_iff.2 hc.le
  have e : 1 - Real.tanh c ^ 2 = 1 / Real.cosh c ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_div_iff (by positivity), sub_mul,
      div_mul_cancel₀ _ (by positivity), Real.cosh_sq]
    ring
  have ht : Real.tanh c = Real.sinh c / Real.cosh c := Real.tanh_eq_sinh_div_cosh c
  have hs0 : 0 ≤ Real.sinh c := hc.le.trans h2
  refine ⟨?_, by rw [e]; positivity, ?_, by rw [ht]; positivity, ?_, fun h => ?_⟩
  · rw [e, ht, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) h0]
    have a1 := mul_le_mul_of_nonneg_right h2 h0.le
    have a2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hs0 h0.le)
    rw [show Real.sinh c * Real.cosh c ^ 2 = Real.sinh c * Real.cosh c * Real.cosh c by ring]
    linarith only [a1, a2]
  · linarith only [sq_nonneg (Real.tanh c)]
  · rw [ht, div_le_one h0]; exact (Real.sinh_lt_cosh c).le
  · have h3 : (737 / 200 : ℝ) ≤ Real.cosh c := by
      have e1 : (27182 / 10000 : ℝ) ^ 2 ≤ Real.exp c := by
        refine (pow_le_pow_left₀ (by norm_num)
          (show (27182 / 10000 : ℝ) ≤ Real.exp 1 by have := Real.exp_one_gt_d9; linarith only [this]) 2).trans ?_
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith only [h])
      have e2 := Real.exp_pos (-c)
      have e3 := Real.add_one_le_exp (-c)
      rw [Real.cosh_eq]
      have := Real.cosh_sq c
      norm_num at e1; linarith only [e1, e2]
    rw [e, div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by norm_num) h3 2
    norm_num at this ⊢; linarith only [this]

/-! ## The correction -/

/-- **The quotient**: `m/d` against `a·N/(q + t·N)`, `ν ≈ N`, `m ≈ A·ν`, `d ≈ q + T·ν`. -/
private theorem t2_quot {a A t T N ν m d q r K : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 32) (hK0 : 0 ≤ K) (hKr : r * K ≤ 12 * e₅₃) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hT : |T - t| ≤ 2 * e₅₃) (hAa : |A - a| ≤ 101 / 100 * e₅₃ * A + 1 / 2 ^ 100)
    (hN : |N| ≤ 101 / 100 * r) (hν : |ν - N| ≤ r * (K + 3 * e₅₃) + 1 / 2 ^ 150)
    (hq0 : 1 ≤ q) (hm : |m - A * ν| ≤ e₅₃ * |A * ν| + 1 / 2 ^ 200)
    (hd : |d - (q + T * ν)| ≤ 21 / 10 * e₅₃) :
    95 / 100 ≤ d ∧ |m / d - a * N / (q + t * N)| ≤ A * r * (107 / 100 * K + 24 * e₅₃) + 1 / 2 ^ 97 := by
  have hNs : |N| ≤ 1 / 31 := hN.trans (by linarith only [hr])
  have hE : |ν - N| ≤ 13 * e₅₃ := by
    refine hν.trans ?_
    norm_num at hKr ⊢; linarith only [hKr, hr]
  have hνs : |ν| ≤ 1 / 30 := by have := abs_le_of_sub hE; norm_num at this ⊢; linarith only [this, hNs]
  -- the denominators
  have htN : |t * N| ≤ 1 / 31 := (pm (abs_le.2 ⟨by linarith only [ht0], ht1⟩) hNs).trans (by norm_num)
  set D := q + t * N with hD
  have hD1 : 96 / 100 ≤ D := by linarith only [(abs_le.1 htN).1, hq0, hD]
  have ed : |d - D| ≤ 16 * e₅₃ := by
    have s : d - D = (d - (q + T * ν)) + ((T - t) * ν + t * (ν - N)) := by rw [hD]; ring
    have a1 := pm hT hνs
    have a2 := pm (abs_le.2 ⟨by linarith only [ht0], ht1⟩ : |t| ≤ 1) hE
    have b1 := abs_add_le (d - (q + T * ν)) ((T - t) * ν + t * (ν - N))
    have b2 := abs_add_le ((T - t) * ν) (t * (ν - N))
    rw [s]; norm_num [-abs_mul] at a1 a2 hd ⊢; linarith only [a1, a2, b1, b2, hd]
  have hd1 : 95 / 100 ≤ d := by
    have := (abs_le.1 ed).1; norm_num at this ⊢; linarith only [this, hD1]
  refine ⟨hd1, ?_⟩
  have hd0 : 0 < d := by linarith only [hd1]
  have hD0 : 0 < D := by linarith only [hD1]
  have hAr : 0 ≤ A * r := mul_nonneg hA0.le hr0
  have aA : |A| ≤ A := (abs_of_pos hA0).le
  -- the numerator
  have x1 : |A * (ν - N)| ≤ A * r * (K + 3 * e₅₃) + 1 / 2 ^ 150 := by
    have := pm aA hν
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_right hA1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 150)
    linarith only [this]
  have x2 : |A * N| ≤ 101 / 100 * (A * r) := (pm aA hN).trans (by linarith only [])
  have hAK : A * r * K ≤ 1 / 100 * e₅₃ * 1200 := by
    have h1 := mul_le_mul_of_nonneg_left hKr hA0.le
    have h2 := mul_le_mul_of_nonneg_right hA1 (by positivity : (0 : ℝ) ≤ 12 * e₅₃)
    norm_num at h1 h2 ⊢; linarith only [h1, h2]
  have em : |m - a * N| ≤ A * r * (K + 52 / 10 * e₅₃) + 1 / 2 ^ 99 := by
    have s : m - a * N = (m - A * ν) + (A * (ν - N) + (A - a) * N) := by ring
    have a1 := pm hAa hN
    have b1 := abs_add_le (m - A * ν) (A * (ν - N) + (A - a) * N)
    have b2 := abs_add_le (A * (ν - N)) ((A - a) * N)
    have b3 : |A * ν| ≤ |A * N| + |A * (ν - N)| := by
      rw [show A * ν = A * N + A * (ν - N) by ring]; exact abs_add_le _ _
    rw [s]
    have a1' : |(A - a) * N| ≤ 1021 / 1000 * e₅₃ * (A * r) + 1 / 2 ^ 100 := by
      refine a1.trans ?_
      have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
      norm_num at this ⊢; linarith only [this, hAr]
    have h3 : 0 ≤ A * r * K := mul_nonneg hAr hK0
    have h4 : A * r ≤ 1 := by
      have := mul_le_mul hA1 hr hr0 (by norm_num); linarith only [this]
    norm_num [-abs_mul] at x1 hm a1' hAK ⊢
    linarith only [x1, x2, hm, a1', b1, b2, b3, hAK, hAr, h3, h4]
  have haN : |a * N| ≤ 102 / 100 * (A * r) + 1 / 2 ^ 100 := by
    have s : a * N = A * N - (A - a) * N := by ring
    have a1 := pm hAa hN
    have b1 := abs_sub (A * N) ((A - a) * N)
    rw [s]
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
    norm_num [-abs_mul] at a1 this ⊢; linarith only [a1, b1, x2, this, hAr]
  -- together
  have e : m / d - a * N / D = ((m - a * N) + a * N / D * (D - d)) / d := by field_simp; ring
  rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  have y1 : |a * N / D| ≤ 107 / 100 * (A * r) + 1 / 2 ^ 99 := by
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    have := mul_le_mul_of_nonneg_left hD1
      (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 107 / 100) hAr)
        (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 99))
    norm_num [-abs_mul] at this haN ⊢; linarith only [this, haN, hAr]
  have y2 := pm y1 (show |D - d| ≤ 16 * e₅₃ by rw [abs_sub_comm]; exact ed)
  have b1 := abs_add_le (m - a * N) (a * N / D * (D - d))
  have h3 : 0 ≤ A * r * K := mul_nonneg hAr hK0
  have y3 := mul_le_mul_of_nonneg_left hd1
    (add_nonneg (mul_nonneg hAr (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 107 / 100) hK0)
      (by positivity : (0 : ℝ) ≤ 24 * e₅₃))) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 97))
  norm_num [-abs_mul] at em y2 y3 ⊢
  linarith only [em, y2, y3, b1, h3, hAr]

/-! ## The fast path -/

private theorem tqTabF_eq' {T : List (BitVec 64)} (hl : T.length = 1024) {x : Binary64} {i : ℕ}
    (hi : i < 192) (h : ((absW x >>> 47) - 0x7f60#64).toNat = i) (k : ℕ) (hk : k < 4) :
    tqTabF T x (BitVec.ofNat 64 k) = tqE T i k := by
  unfold tqTabF tqE
  generalize (absW x >>> 47) - 0x7f60#64 = b at h
  have : ((b <<< 2 + BitVec.ofNat 64 k).setWidth 32).toNat % T.length = 4 * i + k := by
    rw [hl, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, h, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  rw [this]

/-- `|gP|` over the rows, and `A·|R|` times it. -/
private theorem row_bound {i : ℕ} (hi : i < 192) {R A a T t c : ℝ} (hc : c = (tqM i : ℝ) / 1024)
    (hR : |R| ≤ 2 ^ (i / 32) / 1024) (hR32 : |R| ≤ 1 / 32) (hT0 : 1 / 20 ≤ T) (ht : t = Real.tanh c)
    (ha : a = 1 - t ^ 2) (hA0 : 0 < A) (hTt : |T - t| ≤ 101 / 100 * e₅₃ * T)
    (hAa : |A - a| ≤ 101 / 100 * e₅₃ * A + 1 / 2 ^ 100) :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 381 * e₅₃ ∧ |gP (R * R)| ≤ K ∧ |R| * (K + e₅₃) ≤ 12 * e₅₃ ∧
      A * |R| * (107 / 100 * (K + e₅₃) + 24 * e₅₃) ≤ 149 / 100 * e₅₃ * T ∧ A * |R| ≤ 1 / 64 * T := by
  have hM := tqM_ge i
  have hc0 : 0 < c := by
    have : (0 : ℝ) < 65 * 2 ^ (i / 32) := by positivity
    rw [hc]; linarith only [this, hM]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := slope hc0
  rw [← ht, ← ha] at s1 s2 s3
  rw [← ht] at s4 s5
  have hR0 := abs_nonneg R
  have hRc : |R| ≤ c / 65 := by rw [hc]; linarith only [hR, hM]
  have hc4 : c ≤ 4 := by
    have : tqM i ≤ 4096 := by
      unfold tqM
      have h1 : 2 ^ (i / 32) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (65 + 2 * (i % 32)) * 2 ^ (i / 32) ≤ 127 * 2 ^ 5 := Nat.mul_le_mul (by omega) h1
        _ ≤ 4096 := by norm_num
    have : (tqM i : ℝ) ≤ 4096 := by exact_mod_cast this
    rw [hc]; linarith only [this]
  obtain ⟨T1, T2⟩ := abs_le.1 hTt
  obtain ⟨A1, A2⟩ := abs_le.1 hAa
  have hA' : A ≤ 1000001 / 1000000 * a + 1 / 2 ^ 99 := by norm_num at A2 ⊢; linarith only [A2, hA0, s2]
  have hAR : A * |R| ≤ 10001 / 10000 * T / 65 := by
    have h1 := mul_le_mul_of_nonneg_left hRc hA0.le
    have h2 := mul_le_mul_of_nonneg_right hA' hc0.le
    norm_num at h2 T1 ⊢; linarith only [h1, h2, s1, T1, hT0, hc4, hc0]
  have hwR : R * R = |R| * |R| := (abs_mul_abs_self R).symm
  have hw0 : 0 ≤ R * R := mul_self_nonneg R
  rcases lt_or_ge i 160 with hi1 | hi1
  · have hR64 : |R| ≤ 1 / 64 := by
      refine hR.trans ?_
      have : (2 : ℝ) ^ (i / 32) ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [this]
    refine ⟨67 * e₅₃, by positivity, by norm_num, gP_b ⟨hw0, ?_⟩, ?_, ?_, by linarith only [hAR, hT0]⟩
    · rw [hwR]; have := mul_le_mul hR64 hR64 hR0 (by norm_num); linarith only [this]
    · norm_num; linarith only [hR64]
    · norm_num; linarith only [hAR, hT0]
  · have hp : i / 32 = 5 := by omega
    have hc2 : 2 ≤ c := by rw [hp] at hM; rw [hc]; linarith only [hM]
    have ha2 := s6 hc2
    rw [← ht, ← ha] at ha2
    have hA2 : A ≤ 75 / 1000 := by norm_num at hA'; linarith only [hA', ha2]
    have ht9 : 96 / 100 ≤ t := by
      have : (96 / 100 : ℝ) ^ 2 ≤ t ^ 2 := by rw [show t ^ 2 = 1 - a by rw [ha]; ring]; linarith only [ha2]
      exact le_of_sq_le_sq this s4
    have hT9 : 95 / 100 ≤ T := by norm_num at T2; linarith only [T2, ht9, T1, hT0]
    refine ⟨381 * e₅₃, by positivity, le_rfl, gP_a ⟨hw0, ?_⟩, ?_, ?_, by linarith only [hAR, hT0]⟩
    · rw [hwR]; have := mul_le_mul hR32 hR32 hR0 (by norm_num); linarith only [this]
    · norm_num; linarith only [hR32]
    · have := mul_le_mul hA2 hR32 hR0 (by norm_num)
      norm_num at this ⊢; linarith only [this, hT9]

/-- The sign on both sides. -/
private theorem t2_sgn {σ : ℝ} {x b : Binary64} (hb : Fin64 b)
    (hσ : σ = 1 ∧ ExecFloat.Binary.toNatBits x < 2 ^ 63 ∨
      σ = -1 ∧ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) :
    Fin64 (a64Sgn b x) ∧ val (a64Sgn b x) = σ * val b := by
  rw [sp64_sgn]
  rcases hσ with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp only [h, ite_true, one_mul]; exact ⟨hb, trivial⟩
  · simp only [h, ite_false]; exact ⟨neg_fin hb, by rw [val_neg hb]; ring⟩

/-- `RN(w·p + 1)` for `w = RN(r²)`. -/
private theorem t2_lin {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 1 / 32) {w : ℕ} {p : ℝ}
    (fp : Fin64 (d64 w)) (vp : val (d64 w) = p) (hp0 : 0 ≤ p) (hp : p ≤ 41 / 100) :
    Fin64 (ExecFloat.Binary.fma (r * r) (d64 w) (d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma (r * r) (d64 w) (d64 wOne64)) - (1 + p * (val r * val r))| ≤
        1002 / 1000 * e₅₃ ∧ 1 ≤ 1 + p * (val r * val r) ∧ 1 + p * (val r * val r) ≤ 1001 / 1000 := by
  obtain ⟨-, -, fo, vo⟩ := t2_consts
  have hrr : |val r * val r| ≤ 1 / 1024 := (pm hr hr).trans (by norm_num)
  have hrr0 := mul_self_nonneg (val r)
  have hpa : |val (d64 w)| ≤ 41 / 100 := by rw [vp, abs_of_nonneg hp0]; exact hp
  obtain ⟨f1, e1, a1⟩ := rn_mul fr fr hr hr (by norm_num)
  obtain ⟨f2, e2, -⟩ := rn_fma f1 fp fo a1 hpa (by rw [vo, abs_one]) (by norm_num)
  have e1' := weaken_η e1
  have e2' := weaken_η e2
  rw [vp, vo] at e2'
  set v := val (r * r)
  have h1 : 1 ≤ 1 + p * (val r * val r) := by linarith only [mul_nonneg hp0 hrr0]
  have h2 : 1 + p * (val r * val r) ≤ 1001 / 1000 := by
    have := mul_le_mul hp ((abs_le.1 hrr).2) hrr0 (by norm_num); linarith only [this]
  refine ⟨f2, ?_, h1, h2⟩
  have e3 := pm e1' (show |p| ≤ 41 / 100 by rw [abs_of_nonneg hp0]; exact hp)
  have s : v * p + 1 = (v - val r * val r) * p + (1 + p * (val r * val r)) := by ring
  have b1 := abs_add_le ((v - val r * val r) * p) (1 + p * (val r * val r))
  rw [← s, abs_of_nonneg (by linarith only [h1] : 0 ≤ 1 + p * (val r * val r))] at b1
  have b2 := abs_add_le (val (ExecFloat.Binary.fma (r * r) (d64 w) (d64 wOne64)) - (v * p + 1))
    ((v - val r * val r) * p)
  rw [show val (ExecFloat.Binary.fma (r * r) (d64 w) (d64 wOne64)) - (v * p + 1) +
    (v - val r * val r) * p = val (ExecFloat.Binary.fma (r * r) (d64 w) (d64 wOne64)) -
      (1 + p * (val r * val r)) by ring] at b2
  norm_num [-abs_mul] at e2' e3 hrr ⊢; linarith only [e2', e3, b1, b2, h2, hrr]

/-- **`tanh`** on the fast path. -/
theorem t2F_spec {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTl : tqTlOK T = true) {x : Binary64}
    (hx : Fin64 x) (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 4) :
    Fin64 (t2F T x) ∧ |val (t2F T x) - Real.tanh (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.tanh (val x)) := by
  obtain ⟨i, σ, hi, hidx, hσb, fr, hr, hrc, hxe⟩ := tqRed hx h1 h2
  obtain ⟨hlen, htab⟩ := tqTab_spec hT
  obtain ⟨fT, -, fA, -, t0, t1, tl, a0, a1, al, tT, tA⟩ := htab i hi
  have tl' := tqTl_spec hTl hi
  have hσ2 : σ * σ = 1 := by rcases hσb with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσb with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have s1 : ∀ a : ℝ, |σ * a| = |a| := fun a => by rw [abs_mul, hσa, one_mul]
  unfold t2F t2L t2N
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (2#64) = BitVec.ofNat 64 2 from rfl,
    tqTabF_eq' hlen hi hidx 0 (by norm_num), tqTabF_eq' hlen hi hidx 2 (by norm_num)]
  obtain ⟨fTs, vTs⟩ := t2_sgn fT hσb
  set T0 := tqE T i 0
  set A := tqE T i 2
  set Ts := a64Sgn T0 x
  set r := x - tqMid x
  set R : ℝ := σ * val r with hRd
  obtain ⟨t, htd⟩ : ∃ t, t = Real.tanh ((tqM i : ℝ) / 1024) := ⟨_, rfl⟩
  obtain ⟨a, had⟩ : ∃ a, a = 1 - t ^ 2 := ⟨_, rfl⟩
  rw [← htd] at tT tA
  rw [← had] at tA
  have hRa : |R| = |val r| := s1 _
  have t0' : 0 < val T0 := by linarith only [t0]
  have hTt : |val T0 - t| ≤ 101 / 100 * e₅₃ * val T0 := by
    have b := abs_sub (val T0 + val (tqE T i 1) - t) (val (tqE T i 1))
    rw [show val T0 + val (tqE T i 1) - t - val (tqE T i 1) = val T0 - t by ring] at b
    norm_num at tT tl' ⊢; linarith only [b, tT, tl', t0]
  have hAa : |val A - a| ≤ 101 / 100 * e₅₃ * val A + 1 / 2 ^ 100 := by
    have b := abs_sub (val A + val (tqE T i 3) - a) (val (tqE T i 3))
    rw [show val A + val (tqE T i 3) - a - val (tqE T i 3) = val A - a by ring] at b
    norm_num at tA al ⊢; linarith only [b, tA, al, a0]
  obtain ⟨K, hK0, hK9, hK, hRK, hAK, hAR⟩ := row_bound hi rfl (by rw [hRa]; exact hrc)
    (by rw [hRa]; exact hr) t0 htd had a0 hTt hAa
  -- the operations
  obtain ⟨⟨fp, vp⟩, ⟨fq, vq⟩, -, -⟩ := t2_consts
  have p0 : 0 ≤ p1 ∧ p1 ≤ 41 / 100 := by unfold p1; norm_num
  have q0 : 0 ≤ q1 ∧ q1 ≤ 41 / 100 := by unfold q1; norm_num
  obtain ⟨fP, eP, P1, P2⟩ := t2_lin fr hr fp vp p0.1 p0.2
  obtain ⟨fQ, eQ, Q1, Q2⟩ := t2_lin fr hr fq vq q0.1 q0.2
  set P := ExecFloat.Binary.fma (r * r) (d64 wT2P) (d64 wOne64)
  set Q := ExecFloat.Binary.fma (r * r) (d64 wT2Q) (d64 wOne64)
  have hrr : val r * val r = R * R := by
    rw [hRd, show σ * val r * (σ * val r) = σ * σ * (val r * val r) by ring, hσ2, one_mul]
  rw [hrr] at eP P1 P2 eQ Q1 Q2
  have bP : |val P| ≤ 1002 / 1000 := by
    have := abs_le_of_sub eP
    rw [abs_of_nonneg (a := 1 + p1 * (R * R)) (by linarith only [P1])] at this; norm_num at this ⊢; linarith only [this, P2]
  have bQ : |val Q| ≤ 1002 / 1000 := by
    have := abs_le_of_sub eQ
    rw [abs_of_nonneg (a := 1 + q1 * (R * R)) (by linarith only [Q1])] at this; norm_num at this ⊢; linarith only [this, Q2]
  obtain ⟨fn, en, an⟩ := rn_mul fr fP hr bP (by norm_num)
  set n := r * P
  have en' := weaken_η en
  have bA : |val A| ≤ 1 := by rw [abs_of_pos a0]; exact a1
  have bTs : |val Ts| ≤ 1 := by
    rw [vTs, s1, abs_of_pos t0']; exact t1.trans (by norm_num)
  obtain ⟨fm, em, am⟩ := rn_mul fA fn bA an (by norm_num)
  obtain ⟨fd, ed, -⟩ := rn_fma fTs fn fQ bTs an bQ (by norm_num)
  have em' := weaken_η em
  have ed' := weaken_η ed
  set m := A * n
  set d := ExecFloat.Binary.fma Ts n Q
  -- on the side of `|x|`
  set N : ℝ := R * (1 + p1 * (R * R)) with hNd
  set q : ℝ := 1 + q1 * (R * R) with hqd
  have hR0 := abs_nonneg R
  have hR32 : |R| ≤ 1 / 32 := by rw [hRa]; exact hr
  have hNb : |N| ≤ 1001 / 1000 * |R| := by
    have := pm (le_refl |R|) (show |1 + p1 * (R * R)| ≤ 1001 / 1000 by
      rw [abs_of_nonneg (by linarith only [P1])]; exact P2)
    linarith only [this]
  have hνN : |σ * val n - N| ≤ |R| * (204 / 100 * e₅₃) + 1 / 2 ^ 200 := by
    have s : σ * val n - N = σ * (val n - val r * val P) + R * (val P - (1 + p1 * (R * R))) := by
      rw [hNd, hRd]; ring
    have b1 := abs_add_le (σ * (val n - val r * val P)) (R * (val P - (1 + p1 * (R * R))))
    have b2 := pm (le_refl |R|) eP
    have b3 : |val r * val P| ≤ |R| * (1002 / 1000) := by rw [hRa]; exact pm le_rfl bP
    rw [s]; rw [s1] at b1
    norm_num [-abs_mul] at en' b2 ⊢; linarith only [en', b1, b2, b3, hR0]
  have hrat := t2_rat hR32 hK
  rw [← hNd, ← hqd] at hrat
  have hN' : |q * Real.tanh R| ≤ 101 / 100 * |R| := by
    have b1 := abs_sub N (N - q * Real.tanh R)
    rw [show N - (N - q * Real.tanh R) = q * Real.tanh R by ring] at b1
    have hK1 : K ≤ 1 / 10000 := hK9.trans (by norm_num)
    have := mul_le_mul_of_nonneg_left (show K + e₅₃ ≤ 1 / 1000 by norm_num; linarith only [hK1]) hR0
    norm_num [-abs_mul] at this hrat ⊢; linarith only [b1, hNb, hrat, this, hR0]
  have hν : |σ * val n - q * Real.tanh R| ≤ |R| * (K + e₅₃ + 3 * e₅₃) + 1 / 2 ^ 150 := by
    have b1 := abs_add_le (σ * val n - N) (N - q * Real.tanh R)
    rw [sub_add_sub_cancel] at b1
    norm_num at hνN hrat ⊢; linarith only [b1, hνN, hrat, hR0]
  have hνs : |val n| ≤ 1 / 31 := by
    have := abs_le_of_sub hνN
    rw [s1] at this; norm_num at this ⊢; linarith only [this, hNb, hR32]
  have hTn : val Ts * val n = val T0 * (σ * val n) := by rw [vTs]; ring
  have hdd : |val d - (q + val T0 * (σ * val n))| ≤ 21 / 10 * e₅₃ := by
    have b0 := pm bTs hνs
    have b1 := abs_add_le (val d - (val Ts * val n + val Q)) (val Q - q)
    rw [show val d - (val Ts * val n + val Q) + (val Q - q) = val d - (q + val Ts * val n) by ring] at b1
    have b2 := abs_add_le (val Ts * val n) (val Q)
    rw [← hTn]
    norm_num [-abs_mul] at ed' eQ b0 ⊢; linarith only [ed', eQ, b0, b1, b2, bQ]
  obtain ⟨-, -, -, k4, k5, -⟩ := slope (c := (tqM i : ℝ) / 1024) (by
    have : (0 : ℝ) < 65 * 2 ^ (i / 32) := by positivity
    linarith only [this, tqM_ge i])
  rw [← htd] at k4 k5
  obtain ⟨hd95, hquot⟩ := t2_quot (K := K + e₅₃) (m := σ * val m) a0 a1 hR0 hR32 (by positivity) hRK k4 k5
    (hTt.trans (by norm_num; linarith only [t1])) hAa hN' hν (by rw [hqd]; exact Q1)
    (by rw [show σ * val m - val A * (σ * val n) = σ * (val m - val A * val n) by ring,
          show val A * (σ * val n) = σ * (val A * val n) by ring, s1, s1]; exact em') hdd
  obtain ⟨fl, el, al'⟩ := rn_div fm fd am (by linarith only [hd95]) (by norm_num)
  have el' := weaken_η el
  set l := m / d
  -- the exact value
  have hY : Real.tanh (val x) = σ * Real.tanh ((tqM i : ℝ) / 1024 + R) := by
    have : val x = σ * ((tqM i : ℝ) / 1024 + R) := by
      rw [hxe, hRd, mul_add, ← mul_assoc, hσ2, one_mul]
    rw [this]
    rcases hσb with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]
  rw [tanh_add_q (show q ≠ 0 by rw [hqd]; linarith only [Q1]), ← htd, ← had] at hY
  set L := a * (q * Real.tanh R) / (q + t * (q * Real.tanh R))
  -- the correction and the sum
  have hLl : |σ * val l - L| ≤ 152 / 100 * e₅₃ * val T0 ∧ |L| ≤ 1 / 50 * val T0 := by
    have b1 := abs_add_le (σ * (val l - val m / val d)) (σ * (val m / val d) - L)
    rw [show σ * (val l - val m / val d) + (σ * (val m / val d) - L) = σ * val l - L by ring, s1] at b1
    have b2 : |val m / val d| ≤ 108 / 100 * (val A * |R|) + 1 / 2 ^ 150 := by
      have c1 := abs_le_of_sub em'
      have c2 := pm (abs_of_pos a0).le (show |val n| ≤ 1002 / 1000 * |R| + 1 / 2 ^ 190 by
        have := abs_le_of_sub hνN
        rw [s1] at this; norm_num at this ⊢; linarith only [this, hNb, hR0])
      have c3 := mul_le_mul_of_nonneg_right a1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 190)
      rw [abs_div, abs_of_pos (by linarith only [hd95] : 0 < val d), div_le_iff₀ (by linarith only [hd95])]
      have c4 := mul_nonneg a0.le hR0
      have c5 := mul_le_mul_of_nonneg_left hd95
        (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 108 / 100) c4) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 150))
      norm_num [-abs_mul] at c1 c2 c3 c5 ⊢; linarith only [c1, c2, c3, c4, c5]
    have b3 : |σ * (val m / val d)| = |val m / val d| := s1 _
    have b4 : σ * (val m / val d) = σ * val m / val d := by ring
    have b5 := abs_sub (σ * (val m / val d)) (σ * (val m / val d) - L)
    rw [sub_sub_cancel, b3] at b5
    rw [b4] at b1 b5
    norm_num [-abs_mul] at el' hquot hAK b2 ⊢
    constructor <;> linarith only [el', hquot, hAK, hAR, b1, b2, b5, t0]
  have bl : |val l| ≤ 1 := by
    have b1 := abs_le_of_sub hLl.1
    rw [s1] at b1; norm_num at b1 ⊢; linarith only [b1, hLl.2, t1]
  obtain ⟨fy, ey, -⟩ := rn_add fTs fl bTs bl (by norm_num)
  have ey' := weaken_η ey
  refine ⟨fy, ?_⟩
  set Y := Real.tanh (val x)
  have hV : |val Ts + val l - Y| ≤ 254 / 100 * e₅₃ * val T0 := by
    have s : val Ts + val l - Y = σ * ((val T0 - t) + (σ * val l - L)) - (σ * σ - 1) * val l := by
      rw [vTs, hY]; ring
    rw [s, hσ2, sub_self, zero_mul, sub_zero, s1]
    have b1 := abs_add_le (val T0 - t) (σ * val l - L)
    norm_num at hTt ⊢; linarith only [b1, hTt, hLl.1, t0]
  have hTY : val T0 ≤ 103 / 100 * |Y| := by
    have b1 : |Y| = |t + L| := by rw [hY, s1]
    have b2 := abs_sub_abs_le_abs_sub t (-L)
    rw [abs_neg, sub_neg_eq_add, ← b1, abs_of_nonneg k4] at b2
    have b3 := (abs_le.1 hTt).2
    norm_num at b3 ⊢; linarith only [b2, b3, hLl.2, t0]
  have b1 := abs_add_le (val (Ts + l) - (val Ts + val l)) (val Ts + val l - Y)
  rw [sub_add_sub_cancel] at b1
  have b2 := abs_le_of_sub hV
  have hu := ulp_ge Y
  rw [zpow_neg] at hu
  norm_num at ey' hV hu b2 ⊢
  linarith only [ey', hV, hu, b1, b2, hTY, t0]

/-! ## The whole function -/

/-- **`tanh_p2_tab` is within 4 ulp**, given a faithful slow path. -/
theorem tanhP2TabFn_spec {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTl : tqTlOK T = true)
    {slow : Fn1D} (hS : TanhSpec64 slow.run 0) (slowName name : String) :
    TanhSpec64 (tanhP2TabFn T slow slowName name).run 2 := by
  rw [funext (tanhP2TabFn_run T slow slowName name)]
  obtain ⟨hcr, hinf, hninf, hnan, h0⟩ := hS
  obtain ⟨wL, wH⟩ := wordAbs_tq
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16 ∨ 4 ≤ |val x|) →
      quickShellF wQuickLoT wQuickHiT (t2F T) slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · rcases quickShell_ge (lo := wQuickLoT) (by decide) (by decide) (by decide) wL wH
      (t2F T) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact t2F_spec hT hTl hx hxl hxa
    · rw [he]
      obtain ⟨f, e⟩ := hcr x hx
      refine ⟨f, e.trans ?_⟩
      have := (by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) * |Real.tanh (val x)|).trans (ulp_ge _)
      norm_num; linarith only [this]
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

end Mathri.Sinh
