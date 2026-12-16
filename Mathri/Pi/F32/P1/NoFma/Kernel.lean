/-
The FMA-free kernels of the binary32 `sinpi` and `cospi` in binary64 (`mathri_{sin,cos}pif_p1`
without FMA): on a reduced binary32 `|r| ≤ 1/4`, with `d = r` in binary64,

    sinDK:  rnd(d·P(d·d))          ≈ sin(πr), P(S) ≈ sin(π√S)/√S
    cosDK:  rnd(1 + s·Q(s)), s = d·d ≈ cos(πr), Q(S) ≈ (cos(π√S) - 1)/S

`P` and `1 + s·Q` by Horner's rule with a product and a sum per step (`pcHorner`, the CellPoly
kernel's), in round-to-nearest. The binary64 errors (`pcKE`, `pcHE`, about `2^-50`) are far below
the last rounding to binary32; `pqKerOK_dk` gives `PQKerOK` from inequalities in `S = r²` that an
instance checks with `interval`.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Kernel
public import Mathri.Pi.F32.PolySpec
public import Mathri.F64.Cvt
public import Mathri.IR
import Mathri.Sin.OddPolyApprox

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.Kernel FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  FloatLib.Numerics FloatLib.Numerics.Representations

set_option exponentiation.threshold 2000

/-- `1` in binary64. -/
def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3FF0000000000000

/-- `sin(πr)`: `r·P(r²)` in binary64, rounded to binary32. -/
def sinDK (c : Binary64) (cs : List Binary64) (r : Binary32) : Binary32 :=
  rndF (pcKer .nearest c cs (extF r))

/-- `cos(πr)`: `1 + s·Q(s)` with `s = r·r` in binary64, rounded to binary32. -/
def cosDK (c : Binary64) (cs : List Binary64) (r : Binary32) : Binary32 :=
  rndF (pcHorner .nearest (mul64M .nearest (extF r) (extF r)) one64 (c :: cs))

private theorem b1023 {x : ℝ} (h : x ≤ 1024) : x ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)

/-- `pcKer_spec` in round-to-nearest for a reduced argument of either sign. -/
theorem pcKer_abs {c : Binary64} {cs : List Binary64} (hc : PCCoeffs c cs) {r : Binary64}
    (hr : Fin64 r) (h1 : |val r| ≤ 1 / 2) :
    Fin64 (pcKer .nearest c cs r) ∧
      |val (pcKer .nearest c cs r) - val r * hornerR (val r ^ 2) (val c) (cs.map val)| ≤
        |val r| * pcKE (val r ^ 2) (val c) (cs.map val) + 2 * η := by
  obtain ⟨hcf, hc16, hcs⟩ := hc
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 100 := by norm_num
  have ha0 := abs_nonneg (val r)
  have hS0 : 0 ≤ val r ^ 2 := sq_nonneg _
  have hS1 : val r ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith
  have hrr : |val r * val r| ≤ 12 := by rw [abs_mul]; nlinarith
  obtain ⟨hsf, hse⟩ := mulM_err .nearest hr hr (b1023 (hrr.trans (by norm_num)))
  rw [← sq, abs_of_nonneg hS0] at hse
  have hes1 : pcES (val r ^ 2) ≤ 1 / 2 ^ 50 := by
    unfold pcES; rw [hu]
    have := mul_le_mul_of_nonneg_left hS1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    generalize 2 * η = H at hη ⊢
    linarith only [this, hη]
  have hes0 : 0 ≤ pcES (val r ^ 2) := by unfold pcES; positivity
  obtain ⟨hqf, hqe, hP, hE1⟩ := pcHorner_spec .nearest hsf (S := val r ^ 2)
    (es := pcES (val r ^ 2)) (by unfold pcES; exact hse) (by rw [abs_of_nonneg hS0]; exact hS1)
    hes0 hes1 c cs hcf hc16 hcs
  unfold pcKer pcKE
  generalize pcHorner .nearest (mul64M .nearest r r) c cs = q at hqf hqe
  generalize hornerR (val r ^ 2) (val c) (cs.map val) = P at hqe hP
  generalize pcHE (val r ^ 2) (pcES (val r ^ 2)) (val c) (cs.map val) = E at hqe hE1
  have hq : |val q| ≤ 23 := by
    have := abs_sub_abs_le_abs_sub (val q) P; linarith only [this, hqe, hP, hE1]
  have hrq : |val r * val q| ≤ |val r| * (|P| + E) := by
    rw [abs_mul]
    have := abs_sub_abs_le_abs_sub (val q) P
    exact mul_le_mul_of_nonneg_left (by linarith only [this, hqe]) ha0
  have hrq12 : |val r * val q| ≤ 12 := by
    rw [abs_mul]; nlinarith [abs_nonneg (val q)]
  obtain ⟨hyf, hye⟩ := mulM_err .nearest hr hqf (b1023 (hrq12.trans (by norm_num)))
  refine ⟨hyf, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left hrq (by positivity : (0 : ℝ) ≤ 2 * u)
  have h3 : |val r * val q - val r * P| ≤ |val r| * E := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hqe ha0
  have := abs_sub_le (val (ExecFloat.Binary.mul r q .nearest)) (val r * val q) (val r * P)
  generalize val (ExecFloat.Binary.mul r q .nearest) = y at this hye ⊢
  generalize 2 * u = U at h2 hye ⊢
  generalize 2 * η = H at hye ⊢
  linarith only [this, hye, h2, h3]

/-- The last rounding to binary32 of a binary64 `y` near a real `F`, with `|F| ≤ 1`. -/
private theorem rnd_near {y : Binary64} (hy : Fin64 y) {F D : ℝ} (hF : |F| ≤ 1)
    (hD : |val y - F| ≤ D) (hD1 : D ≤ 1) :
    F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - F| ≤ F32.u * |F| + (1 + F32.u) * D + F32.η := by
  have hyb : |val y| ≤ |F| + D := by
    have := abs_sub_abs_le_abs_sub (val y) F; linarith only [this, hD]
  obtain ⟨hf, hv⟩ := rnd_spec hy (by
    have : (2 : ℝ) ≤ 2 ^ (127 : ℤ) := by
      rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ (127 : ℕ) by norm_cast]; norm_num
    linarith only [hyb, hF, hD1, this])
  refine ⟨hf, ?_⟩
  rw [hv]
  have he := F32.round_err (val y)
  have h1 : F32.u * |val y| ≤ F32.u * (|F| + D) := mul_le_mul_of_nonneg_left hyb (by positivity)
  have := abs_sub_le (Model.roundAt F32.fmt (val y)) (val y) F
  generalize Model.roundAt F32.fmt (val y) = z at *
  generalize F32.u = U at *
  generalize F32.η = H at *
  linarith only [this, he, h1, hD]

theorem one64_spec : Fin64 one64 ∧ val one64 = 1 := by
  have h := of_decodes (w := 0x3FF0000000000000) (q := 1) (by decide +kernel)
  push_cast at h; exact h

/-- The arithmetic of `rel_last`, with `U = u` and `H = η` of binary32. -/
private theorem rel_arith {F x K L ε rlo U H : ℝ} (hU0 : 0 ≤ U) (hH0 : 0 ≤ H) (hF1 : |F| ≤ 1)
    (hK0 : 0 ≤ K) (hL : |x| * L ≤ |F|) (hεu : U ≤ ε) (hε1 : ε ≤ 1) (hrlo : 0 < rlo)
    (hn : (1 + U) * K + H / rlo ≤ (ε - U) * L) (hlo : rlo ≤ |x|) :
    |x| * K ≤ 1 ∧ U * |F| + (1 + U) * (|x| * K) + H ≤ ε * |F| := by
  have hx0 := abs_nonneg x
  have hηr : H ≤ |x| * (H / rlo) := by
    rw [mul_div_assoc', le_div_iff₀ hrlo]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hn hx0
  have h2 := mul_le_mul_of_nonneg_left hL (by linarith only [hεu] : (0 : ℝ) ≤ ε - U)
  have hηr0 : 0 ≤ H / rlo := by positivity
  have e1 : |x| * ((ε - U) * L) = (ε - U) * (|x| * L) := by ring
  have huK : 0 ≤ U * K := mul_nonneg hU0 hK0
  have h0 : |x| * K ≤ |x| * ((1 + U) * K + H / rlo) :=
    mul_le_mul_of_nonneg_left (by linarith only [huK, hηr0]) hx0
  have h3 : |x| * K ≤ (ε - U) * |F| := by linarith only [h0, h1, e1, h2]
  have h4 : (ε - U) * |F| ≤ (ε - U) * 1 := mul_le_mul_of_nonneg_left hF1 (by linarith only [hεu])
  refine ⟨by linarith only [h3, h4, hU0, hε1], ?_⟩
  have e2 : (1 + U) * (|x| * K) + |x| * (H / rlo) = |x| * ((1 + U) * K + H / rlo) := by ring
  linarith only [e2, h1, e1, h2, hηr]

/-- `|rnd(y) - F| ≤ ε·|F|` from `|y - F| ≤ |x|·K`, `|x|·L ≤ |F| ≤ 1` and
`(1 + u)·K + η/rlo ≤ (ε - u)·L`. -/
private theorem rel_last {y : Binary64} (hy : Fin64 y) {F x K L ε rlo : ℝ} (hF1 : |F| ≤ 1)
    (hD : |val y - F| ≤ |x| * K) (hK0 : 0 ≤ K) (hL : |x| * L ≤ |F|) (hεu : F32.u ≤ ε)
    (hε1 : ε ≤ 1) (hlo : rlo ≤ |x|) (hrlo : 0 < rlo)
    (hn : (1 + F32.u) * K + F32.η / rlo ≤ (ε - F32.u) * L) :
    F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - F| ≤ ε * |F| := by
  obtain ⟨hD1, hfin⟩ := rel_arith (by positivity) (by positivity) hF1 hK0 hL hεu hε1 hrlo hn hlo
  obtain ⟨hf, he⟩ := rnd_near hy hF1 hD hD1
  exact ⟨hf, he.trans hfin⟩

/-- **The relative error of `sinDK`**, from one inequality in `S = r²`. -/
theorem sinDK_rel {c d : Binary64} {ds : List Binary64} (hc : PCCoeffs c (d :: ds)) {N : ℕ}
    {εs : ℝ} (hεu : F32.u ≤ εs) (hε1 : εs ≤ 1)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      (1 + F32.u) * (pcKE S (val c) ((d :: ds).map val) + 2 * η / (1 / 549755813888) +
          (|val c - Real.pi| + |S * hornerR S (val d) (ds.map val) - piSinT N S| +
            Real.pi ^ (2 * N + 3) * (1 / 16) ^ (N + 1) / ((2 * N + 3).factorial : ℝ))) +
        F32.η / (1 / 549755813888) ≤
      (εs - F32.u) * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)))
    {r : Binary32} (hr : F32.Fin32 r) (hlo : (2 : ℝ) ^ (-39 : ℤ) ≤ |F32.val r|)
    (hhi : |F32.val r| ≤ 1 / 4) :
    F32.Fin32 (sinDK c (d :: ds) r) ∧
      |F32.val (sinDK c (d :: ds) r) - Real.sin (Real.pi * F32.val r)| ≤
        εs * |Real.sin (Real.pi * F32.val r)| := by
  rw [show (2 : ℝ) ^ (-39 : ℤ) = 1 / 549755813888 by norm_num] at hlo
  obtain ⟨hef, hev⟩ := ext_spec hr
  obtain ⟨hyf, hye⟩ := pcKer_abs hc hef (by rw [hev]; linarith only [hhi])
  rw [hev] at hye
  unfold sinDK
  generalize F32.val r = x at hlo hhi hye ⊢
  have hS : x ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 16) :=
    ⟨sq_nonneg _, by rw [← sq_abs]; nlinarith [abs_nonneg x]⟩
  have hn := hnum _ hS
  have ha := sinP_approx (val c) (val d) (ds.map val) N x hhi
  have hid : x * hornerR (x ^ 2) (val c) ((d :: ds).map val) =
      x * val c + x ^ 2 * x * hornerR (x ^ 2) (val d) (ds.map val) := by
    simp only [List.map_cons, hornerR]; ring
  rw [hid] at hye
  have hL := Mathri.Real.abs_sin_ge' (Real.pi * x)
  rw [abs_mul, abs_of_pos Real.pi_pos, mul_pow] at hL
  have hη64 : 2 * η ≤ |x| * (2 * η / (1 / 549755813888)) := by
    rw [mul_div_assoc', le_div_iff₀ (by norm_num)]
    have : (0 : ℝ) ≤ 2 * η := by positivity
    nlinarith
  have hK0 : 0 ≤ pcKE (x ^ 2) (val c) ((d :: ds).map val) := by
    unfold pcKE
    have := pcHE_nonneg (x ^ 2) (pcES (x ^ 2)) (by unfold pcES; positivity) (val c)
      ((d :: ds).map val)
    have : (0 : ℝ) ≤ u := by positivity
    positivity
  have hA0 : 0 ≤ |val c - Real.pi| +
      |x ^ 2 * hornerR (x ^ 2) (val d) (ds.map val) - piSinT N (x ^ 2)| +
      Real.pi ^ (2 * N + 3) * (1 / 16) ^ (N + 1) / ((2 * N + 3).factorial : ℝ) := by positivity
  have hη0 : 0 ≤ 2 * η / (1 / 549755813888) := by positivity
  generalize pcKE (x ^ 2) (val c) ((d :: ds).map val) = K at hye hn hK0
  generalize |val c - Real.pi| + |x ^ 2 * hornerR (x ^ 2) (val d) (ds.map val) - piSinT N (x ^ 2)| +
    Real.pi ^ (2 * N + 3) * (1 / 16) ^ (N + 1) / ((2 * N + 3).factorial : ℝ) = A at ha hn hA0
  generalize 2 * η / (1 / 549755813888) = E at hη64 hn hη0
  generalize x * val c + x ^ 2 * x * hornerR (x ^ 2) (val d) (ds.map val) = P at ha hye
  have hD : |val (pcKer .nearest c (d :: ds) (extF r)) - Real.sin (Real.pi * x)| ≤
      |x| * (K + E + A) := by
    have := abs_sub_le (val (pcKer .nearest c (d :: ds) (extF r))) P (Real.sin (Real.pi * x))
    linarith only [this, hye, ha, hη64]
  exact rel_last hyf (Real.abs_sin_le_one _) hD (by linarith only [hK0, hA0, hη0])
    (by linarith only [hL]) hεu hε1 hlo (by norm_num) hn

/-- **The errors of `cosDK`**, from two inequalities in `S = r²`. -/
theorem cosDK_err {c : Binary64} {cs : List Binary64} (hc : PCCoeffs c cs) {N : ℕ}
    {εc εa : ℝ} (hεu : F32.u ≤ εc) (hεa : εa ≤ 1)
    (hcr : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      (1 + F32.u) * (pcHE S (pcES S) 1 (val c :: cs.map val) +
          (|S * hornerR S (val c) (cs.map val) - piCosT N S| +
            Real.pi ^ (2 * N + 2) * (1 / 16) ^ (N + 1) / ((2 * N + 2).factorial : ℝ))) +
        F32.η ≤ (εc - F32.u) * (1 - Real.pi ^ 2 * S / 2))
    (hca : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      F32.u + (1 + F32.u) * (pcHE S (pcES S) 1 (val c :: cs.map val) +
          (|S * hornerR S (val c) (cs.map val) - piCosT N S| +
            Real.pi ^ (2 * N + 2) * (1 / 16) ^ (N + 1) / ((2 * N + 2).factorial : ℝ))) +
        F32.η ≤ εa)
    {r : Binary32} (hr : F32.Fin32 r) (hhi : |F32.val r| ≤ 1 / 4) :
    F32.Fin32 (cosDK c cs r) ∧
      |F32.val (cosDK c cs r) - Real.cos (Real.pi * F32.val r)| ≤
        εc * |Real.cos (Real.pi * F32.val r)| ∧
      |F32.val (cosDK c cs r) - Real.cos (Real.pi * F32.val r)| ≤ εa := by
  obtain ⟨hcf, hc16, hcs⟩ := hc
  obtain ⟨hef, hev⟩ := ext_spec hr
  obtain ⟨h1f, h1v⟩ := one64_spec
  have hS0 : 0 ≤ F32.val r ^ 2 := sq_nonneg _
  have hS1 : F32.val r ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (F32.val r)]
  have hrr : |val (extF r) * val (extF r)| ≤ 12 := by
    rw [hev, abs_mul]; nlinarith [abs_nonneg (F32.val r)]
  obtain ⟨hsf, hse⟩ := mulM_err .nearest hef hef (b1023 (hrr.trans (by norm_num)))
  rw [hev, ← sq, abs_of_nonneg hS0] at hse
  have hes1 : pcES (F32.val r ^ 2) ≤ 1 / 2 ^ 50 := by
    unfold pcES
    have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
    have hη : 2 * η ≤ 1 / 2 ^ 100 := by norm_num
    rw [hu]
    have := mul_le_mul_of_nonneg_left hS1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    generalize 2 * η = H at hη ⊢
    linarith only [this, hη]
  have hes0 : 0 ≤ pcES (F32.val r ^ 2) := by unfold pcES; positivity
  obtain ⟨hqf, hqe, -, -⟩ := pcHorner_spec .nearest hsf (S := F32.val r ^ 2)
    (es := pcES (F32.val r ^ 2)) (by unfold pcES; exact hse)
    (by rw [abs_of_nonneg hS0]; linarith only [hS1]) hes0 hes1 one64 (c :: cs) h1f
    (by rw [h1v]; norm_num) (by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hcf, hc16⟩
      · exact hcs e he)
  rw [List.map_cons, h1v] at hqe
  have ha := cosP_approx (val c) (cs.map val) N (F32.val r) hhi
  have hn1 := hcr _ ⟨hS0, hS1⟩
  have hn2 := hca _ ⟨hS0, hS1⟩
  obtain ⟨hl0, hl⟩ := cos_lb32 hhi
  have hc1 := Real.cos_le_one (Real.pi * F32.val r)
  unfold cosDK
  have hE0 := pcHE_nonneg (F32.val r ^ 2) (pcES (F32.val r ^ 2)) hes0 1 (val c :: cs.map val)
  have hA0 : 0 ≤ |F32.val r ^ 2 * hornerR (F32.val r ^ 2) (val c) (cs.map val) -
      piCosT N (F32.val r ^ 2)| +
      Real.pi ^ (2 * N + 2) * (1 / 16) ^ (N + 1) / ((2 * N + 2).factorial : ℝ) := by positivity
  generalize pcHorner .nearest (mul64M .nearest (extF r) (extF r)) one64 (c :: cs) = q at hqf hqe
  generalize pcHE (F32.val r ^ 2) (pcES (F32.val r ^ 2)) 1 (val c :: cs.map val) = E at hqe hn1 hn2 hE0
  generalize |F32.val r ^ 2 * hornerR (F32.val r ^ 2) (val c) (cs.map val) - piCosT N (F32.val r ^ 2)| +
      Real.pi ^ (2 * N + 2) * (1 / 16) ^ (N + 1) / ((2 * N + 2).factorial : ℝ) = A at ha hn1 hn2 hA0
  generalize hornerR (F32.val r ^ 2) 1 (val c :: cs.map val) = P at hqe ha
  generalize Real.cos (Real.pi * F32.val r) = cs' at ha hl hl0 hc1 ⊢
  generalize Real.pi ^ 2 * F32.val r ^ 2 / 2 = T at hn1 hl hl0
  have hD : |val q - cs'| ≤ E + A := by
    have := abs_sub_le (val q) P cs'; linarith only [this, hqe, ha]
  have hu0 : (0 : ℝ) ≤ F32.u := by positivity
  have hη0 : (0 : ℝ) ≤ F32.η := by positivity
  have hD1 : E + A ≤ 1 := by nlinarith
  have hc0 : 0 ≤ cs' := hl0.trans hl
  obtain ⟨hf, he⟩ := rnd_near hqf (by rw [abs_of_nonneg hc0]; exact hc1) hD hD1
  rw [abs_of_nonneg hc0] at he ⊢
  refine ⟨hf, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-! ## At `r = 0` the kernels are exact -/

/-- Horner at `s = 0` gives its constant term. -/
theorem pcHorner_zero {s : Binary64} (hs : Fin64 s) (h0 : val s = 0) :
    ∀ (c : Binary64) (cs : List Binary64), Fin64 c → |val c| ≤ 16 →
      (∀ d ∈ cs, Fin64 d ∧ |val d| ≤ 16) →
      Fin64 (pcHorner .nearest s c cs) ∧ val (pcHorner .nearest s c cs) = val c
  | c, [], hc, _, _ => ⟨hc, rfl⟩
  | c, d :: ds, hc, hc16, hcs => by
    obtain ⟨hd, hd16⟩ := hcs d (by simp)
    obtain ⟨hq, -⟩ := pcHorner_zero hs h0 d ds hd hd16 (fun e he => hcs e (by simp [he]))
    obtain ⟨hm, hmv⟩ := mulM_spec .nearest hs hq (by rw [h0, zero_mul, abs_zero]; positivity)
    rw [h0, zero_mul, roundAtM_of_onGrid .nearest onGrid_zero] at hmv
    obtain ⟨ha, hav⟩ := addM_spec .nearest hc hm (by
      rw [hmv, add_zero]; exact b1023 (by linarith only [hc16]))
    rw [hmv, add_zero, roundAtM_of_onGrid .nearest (onGrid_val hc)] at hav
    exact ⟨ha, hav⟩

private theorem rnd_exact {y : Binary64} (hy : Fin64 y) {v : ℝ} (hv : val y = v) (hv1 : |v| ≤ 1)
    (hg : F32.OnGrid v) : F32.Fin32 (rndF y) ∧ F32.val (rndF y) = v := by
  obtain ⟨hf, hr⟩ := rnd_spec hy (by
    rw [hv]; exact hv1.trans (by
      rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ (127 : ℕ) by norm_cast]; norm_num))
  exact ⟨hf, by rw [hr, hv]; exact F32.roundAt_of_onGrid hg⟩

theorem sinDK_zero {c : Binary64} {cs : List Binary64} (hc : PCCoeffs c cs) {r : Binary32}
    (hr : F32.Fin32 r) (h0 : F32.val r = 0) :
    F32.Fin32 (sinDK c cs r) ∧ F32.val (sinDK c cs r) = 0 := by
  obtain ⟨hcf, hc16, hcs⟩ := hc
  obtain ⟨hef, hev⟩ := ext_spec hr
  rw [h0] at hev
  obtain ⟨hs, hsv⟩ := mulM_spec .nearest hef hef (by rw [hev, zero_mul, abs_zero]; positivity)
  rw [hev, zero_mul, roundAtM_of_onGrid .nearest onGrid_zero] at hsv
  obtain ⟨hq, -⟩ := pcHorner_zero hs hsv c cs hcf hc16 hcs
  obtain ⟨hy, hyv⟩ := mulM_spec .nearest hef hq (by rw [hev, zero_mul, abs_zero]; positivity)
  rw [hev, zero_mul, roundAtM_of_onGrid .nearest onGrid_zero] at hyv
  exact rnd_exact hy hyv (by norm_num) ⟨0, 0, by simp, by norm_num, by norm_num⟩

theorem cosDK_zero {c : Binary64} {cs : List Binary64} (hc : PCCoeffs c cs) {r : Binary32}
    (hr : F32.Fin32 r) (h0 : F32.val r = 0) : F32.val (cosDK c cs r) = 1 := by
  obtain ⟨hcf, hc16, hcs⟩ := hc
  obtain ⟨hef, hev⟩ := ext_spec hr
  rw [h0] at hev
  obtain ⟨h1f, h1v⟩ := one64_spec
  obtain ⟨hs, hsv⟩ := mulM_spec .nearest hef hef (by rw [hev, zero_mul, abs_zero]; positivity)
  rw [hev, zero_mul, roundAtM_of_onGrid .nearest onGrid_zero] at hsv
  obtain ⟨hq, hqv⟩ := pcHorner_zero hs hsv one64 (c :: cs) h1f (by rw [h1v]; norm_num) (by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hcf, hc16⟩
    · exact hcs e he)
  rw [h1v] at hqv
  exact (rnd_exact hq hqv (by norm_num) ⟨1, 0, by simp, by norm_num, by norm_num⟩).2

/-! ## `PQKerOK` -/

/-- `sinDK` and `cosDK` meet `PQKerOK` given the three `interval` checks (`hsin`, `hcr`, `hca`). -/
theorem pqKerOK_dk {c d c' : Binary64} {ds cs' : List Binary64} (hc : PCCoeffs c (d :: ds))
    (hc' : PCCoeffs c' cs') {N M : ℕ} {εs εc εa : ℝ}
    (hεs : F32.u ≤ εs ∧ εs ≤ 2 ^ (-20 : ℤ)) (hεc : F32.u ≤ εc ∧ εc ≤ 2 ^ (-20 : ℤ))
    (hεa : 0 ≤ εa ∧ εa ≤ 1)
    (hsin : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      (1 + F32.u) * (pcKE S (val c) ((d :: ds).map val) + 2 * η / (1 / 549755813888) +
          (|val c - Real.pi| + |S * hornerR S (val d) (ds.map val) - piSinT N S| +
            Real.pi ^ (2 * N + 3) * (1 / 16) ^ (N + 1) / ((2 * N + 3).factorial : ℝ))) +
        F32.η / (1 / 549755813888) ≤
      (εs - F32.u) * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)))
    (hcr : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      (1 + F32.u) * (pcHE S (pcES S) 1 (val c' :: cs'.map val) +
          (|S * hornerR S (val c') (cs'.map val) - piCosT M S| +
            Real.pi ^ (2 * M + 2) * (1 / 16) ^ (M + 1) / ((2 * M + 2).factorial : ℝ))) +
        F32.η ≤ (εc - F32.u) * (1 - Real.pi ^ 2 * S / 2))
    (hca : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      F32.u + (1 + F32.u) * (pcHE S (pcES S) 1 (val c' :: cs'.map val) +
          (|S * hornerR S (val c') (cs'.map val) - piCosT M S| +
            Real.pi ^ (2 * M + 2) * (1 / 16) ^ (M + 1) / ((2 * M + 2).factorial : ℝ))) +
        F32.η ≤ εa) :
    PQKerOK (sinDK c (d :: ds)) (cosDK c' cs') εs εc εa := by
  have h20 : (2 : ℝ) ^ (-20 : ℤ) ≤ 1 := by norm_num
  have hu0 : (0 : ℝ) ≤ F32.u := by positivity
  exact ⟨fun r hr h0 => sinDK_zero hc hr h0,
    fun r hr hlo hhi => sinDK_rel hc hεs.1 (hεs.2.trans h20) hsin hr hlo hhi,
    fun r hr hhi => cosDK_err hc' hεc.1 hεa.2 hcr hca hr hhi,
    fun r hr h0 => cosDK_zero hc' hr h0, hu0.trans hεs.1, hεs.2, hu0.trans hεc.1, hεc.2, hεa.1⟩

/-! ## The MathriIR -/

/-- `pcHorner` in round-to-nearest on `s` (variable 0), from the coefficient words, lowest degree
first. -/
def hornerDIR {Γ : List Mathri.IR.Ty} : Nat → List Nat → Mathri.IR.Exp (.f64 :: Γ) .f64
  | c, [] => .f64 c
  | c, d :: ds => .add64 (.f64 c) (.mul64 (v# 0) (hornerDIR d ds))

theorem hornerDIR_eval (pool : Nat → Binary32) {Γ : List Mathri.IR.Ty} (s : Binary64)
    (ρ : Mathri.IR.Env Γ) : ∀ (c : Nat) (cs : List Nat),
    (hornerDIR c cs).evalP pool (.cons s ρ) =
      pcHorner .nearest s (ExecFloat.Binary.ofNatBits c) (cs.map ExecFloat.Binary.ofNatBits)
  | c, [] => rfl
  | c, d :: ds => by
    simp only [hornerDIR, Mathri.IR.Exp.evalP, Mathri.IR.Env.get, hornerDIR_eval pool s ρ d ds]
    rfl

end Mathri.Pi
