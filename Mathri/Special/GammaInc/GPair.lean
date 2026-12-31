/-
`1/√a` as a pair (`gPair`), `1 ≤ a ≤ 2^498`, from `1/a` rounded: the root, its error and that of the quotient.
-/
module

public import Mathri.Special.GammaInc.RootE
public import Mathri.Special.GammaInc.Pair
import Mathri.F64.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1/√a`, `s = √a` rounded. -/
def gPair (b : Bool) (a ia s : Binary64) : Binary64 × Binary64 :=
  (s * ia, resid b (s * ia) a s * ia + s * ia * (resid b s s a * ia * Mathri.IR.SL.word 4602678819172646912))

private theorem half_val' : Fin64 (Mathri.IR.SL.word 4602678819172646912) ∧ val (Mathri.IR.SL.word 4602678819172646912) = 1 / 2 := by
  have h := of_decodes (w := 4602678819172646912) (q := 1 / 2) (by decide +kernel)
  push_cast at h; exact h

/-- The reals: `r = √a`, everything in units of `1/r`, `r` or `1`. -/
private theorem gpair_real {r s h i e1 e2 m2 d m3 l : ℝ} (r0 : 0 < r) (hs : |s - r| ≤ 1001 / 1000 * (1 / 2 ^ 53) * r) (hi : |i * r ^ 2 - 1| ≤ 1001 / 1000 * (1 / 2 ^ 53))
    (hh : |h - s * i| ≤ 1001 / 1000 * (1 / 2 ^ 53) * (1 / r))
    (h1 : |e1 - (s - h * r ^ 2)| ≤ 1 / 2 ^ 104 * r) (h2 : |e2 - (r ^ 2 - s * s)| ≤ 1 / 2 ^ 104 * r ^ 2) (hm : |m2 - e1 * i| ≤ 1 / 2 ^ 103 * (1 / r))
    (hd : |d - e2 * i / 2| ≤ 1 / 2 ^ 103) (h3 : |m3 - h * d| ≤ 1 / 2 ^ 103 * (1 / r)) (hl : |l - (m2 + m3)| ≤ 1 / 2 ^ 102 * (1 / r)) :
    |h + l - 1 / r| ≤ 1 / 2 ^ 100 * (1 / r) := by
  -- scale to `r = 1`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s / r := ⟨_, rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι, ι = i * r ^ 2 := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = h * r := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = e1 / r := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = e2 / r ^ 2 := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = m2 * r := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = m3 * r := ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ : ∃ l', l' = l * r := ⟨_, rfl⟩
  have es : s = σ * r := by rw [hσ]; field_simp
  have ei : i = ι / r ^ 2 := by rw [hι]; field_simp
  have eh : h = χ / r := by rw [hχ]; field_simp
  have ea : e1 = α * r := by rw [hα]; field_simp
  have eb : e2 = β * r ^ 2 := by rw [hβ]; field_simp
  have em : m2 = μ / r := by rw [hμ]; field_simp
  have en : m3 = ν / r := by rw [hν]; field_simp
  have el : l = l' / r := by rw [hl']; field_simp
  have dv : ∀ {x c : ℝ}, |x / r| ≤ c * (1 / r) → |x| ≤ c := fun {x c} h => by
    rw [abs_div, abs_of_pos r0, mul_one_div, div_le_div_iff_of_pos_right r0] at h; exact h
  have ml : ∀ {x c R : ℝ}, 0 < R → |x * R| ≤ c * R → |x| ≤ c := fun {x c R} R0 h => by
    rw [abs_mul, abs_of_pos R0] at h; exact le_of_mul_le_mul_right h R0
  rw [← hι] at hi
  rw [es, show σ * r - r = (σ - 1) * r by ring] at hs
  have hs := ml r0 hs
  rw [eh, es, ei, show χ / r - σ * r * (ι / r ^ 2) = (χ - σ * ι) / r by field_simp] at hh
  have hh := dv hh
  rw [ea, es, eh, show α * r - (σ * r - χ / r * r ^ 2) = (α - (σ - χ)) * r by field_simp] at h1
  have h1 := ml r0 h1
  rw [eb, es, show β * r ^ 2 - (r ^ 2 - σ * r * (σ * r)) = (β - (1 - σ * σ)) * r ^ 2 by ring] at h2
  have h2 := ml (by positivity) h2
  rw [em, ea, ei, show μ / r - α * r * (ι / r ^ 2) = (μ - α * ι) / r by field_simp] at hm
  have hm := dv hm
  rw [eb, ei, show β * r ^ 2 * (ι / r ^ 2) / 2 = β * ι / 2 by field_simp] at hd
  rw [en, eh, show ν / r - χ / r * d = (ν - χ * d) / r by field_simp] at h3
  have h3 := dv h3
  rw [el, em, en, show l' / r - (μ / r + ν / r) = (l' - (μ + ν)) / r by field_simp] at hl
  have hl := dv hl
  rw [eh, el, show χ / r + l' / r - 1 / r = (χ + l' - 1) / r by field_simp, abs_div, abs_of_pos r0, mul_one_div, div_le_div_iff_of_pos_right r0]
  clear es ei eh ea eb em en el hσ hι hχ hα hβ hμ hν hl' dv ml
  -- small quantities
  obtain ⟨p, rfl⟩ : ∃ p, σ = 1 + p := ⟨σ - 1, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q, ι = 1 + q := ⟨ι - 1, by ring⟩
  rw [add_sub_cancel_left] at hs hi
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1001 / 1000 * (1 / 2 ^ 53) := ⟨_, rfl⟩
  rw [← hc] at hs hi hh
  have mm : ∀ {x y A B : ℝ}, |x| ≤ A → |y| ≤ B → |x * y| ≤ A * B := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have pq := abs_le.1 (mm hs hi)
  have pp := abs_le.1 (mm hs hs)
  have p' := abs_le.1 hs
  have q' := abs_le.1 hi
  have n1 : c * c ≤ 1003 / 1000 * (1 / 2 ^ 106) := by rw [hc]; norm_num
  have n2 : c ≤ 1001 / 1000 * (1 / 2 ^ 53) := hc.le
  have hh' := abs_le.1 hh
  -- `χ - 1`
  have X : |χ - 1| ≤ 4 * (1 / 2 ^ 53) := by
    rw [abs_le]; constructor <;> linarith only [hh'.1, hh'.2, pq.1, pq.2, p'.1, p'.2, q'.1, q'.2, n1, n2]
  have A : |α| ≤ 6 * (1 / 2 ^ 53) := by
    have := abs_le.1 h1; have x := abs_le.1 X
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, x.1, x.2, p'.1, p'.2, n2]
  have B : |β| ≤ 3 * (1 / 2 ^ 53) := by
    have := abs_le.1 h2
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, p'.1, p'.2, pp.1, pp.2, n1, n2]
  have aq := abs_le.1 (mm A hi)
  have bq := abs_le.1 (mm B hi)
  have D : |d| ≤ 2 * (1 / 2 ^ 53) := by
    have := abs_le.1 hd; have b := abs_le.1 B
    have n : 3 * (1 / 2 ^ 53) * c ≤ 1 / 2 ^ 100 := by rw [hc]; norm_num
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, b.1, b.2, bq.1, bq.2, n]
  have xd := abs_le.1 (mm X D)
  have n3 : 6 * (1 / 2 ^ 53) * c ≤ 61 / 10 * (1 / 2 ^ 106) := by rw [hc]; norm_num
  have n4 : 3 * (1 / 2 ^ 53) * c ≤ 31 / 10 * (1 / 2 ^ 106) := by rw [hc]; norm_num
  have n5 : (4 : ℝ) * (1 / 2 ^ 53) * (2 * (1 / 2 ^ 53)) = 8 * (1 / 2 ^ 106) := by norm_num
  have e1' := abs_le.1 h1; have e2' := abs_le.1 h2; have e3' := abs_le.1 hm; have e4' := abs_le.1 hd; have e5' := abs_le.1 h3; have e6' := abs_le.1 hl
  rw [abs_le]
  constructor <;>
    linarith only [e1'.1, e1'.2, e2'.1, e2'.2, e3'.1, e3'.2, e4'.1, e4'.2, e5'.1, e5'.2, e6'.1, e6'.2, xd.1, xd.2, aq.1, aq.2, bq.1, bq.2, pp.1, pp.2, n1, n3, n4, n5]

/-- **`1/√a`.** -/
theorem gPair_near (b : Bool) {a ia : Binary64} (fa : Fin64 a) (fi : Fin64 ia) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) :
    PNear (gPair b a ia (ExecFloat.Binary.sqrt a)).1 (gPair b a ia (ExecFloat.Binary.sqrt a)).2 (1 / Real.sqrt (val a)) (1 / 2 ^ 100 * (1 / Real.sqrt (val a))) := by
  obtain ⟨fh, vh⟩ := half_val'
  have a0 : 0 < val a := by linarith only [a1]
  have fs : Fin64 (ExecFloat.Binary.sqrt a) := sqrt_fin fa a0.le
  have es := sqrt_err fa a0.le
  have sq := Real.sq_sqrt a0.le
  have r1 : 1 ≤ Real.sqrt (val a) := Real.one_le_sqrt.2 a1
  have r2 : Real.sqrt (val a) ≤ 2 ^ 249 := Real.sqrt_le_iff.2 ⟨by positivity, a2.trans (le_of_eq (by rw [← pow_mul]))⟩
  have eu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
  rw [eu] at es
  rw [← sq] at hi
  unfold gPair
  generalize Mathri.IR.SL.word 4602678819172646912 = hf at *
  generalize ExecFloat.Binary.sqrt a = s at *
  set r := Real.sqrt (val a) with hr
  have r0 : 0 < r := by linarith only [r1]
  have ρ1 : 1 / 2 ^ 249 ≤ 1 / r := one_div_le_one_div_of_le r0 r2
  have ρ2 : 1 / r ≤ 1 := by rw [div_le_one r0]; exact r1
  have ρ0 : 0 < 1 / r := by positivity
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 600 * (1 / r) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left ρ1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 600))
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 600 * r := le_trans (by norm_num) (mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 600))
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 600 * r ^ 2 := le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_pow₀ r1 (n := 2)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 600))
  -- `s` and `ia`
  have hs : |val s - r| ≤ 1001 / 1000 * (1 / 2 ^ 53) * r := by linarith only [es, hη, t1, r0]
  have hi' : |val ia * r ^ 2 - 1| ≤ 1001 / 1000 * (1 / 2 ^ 53) := hi.trans (by norm_num)
  have s1 := abs_le.1 hs
  have i1 := abs_le.1 hi'
  have rr : 0 < r ^ 2 := by positivity
  have irr : 1 / r ^ 2 = 1 / r * (1 / r) := by field_simp
  have j1 : (1 - 1 / 2 ^ 50) * (1 / r ^ 2) ≤ val ia := by rw [mul_one_div, div_le_iff₀ rr]; linarith only [i1.1]
  have j2 : val ia ≤ (1 + 1 / 2 ^ 50) * (1 / r ^ 2) := by rw [mul_one_div, le_div_iff₀ rr]; linarith only [i1.2]
  have qq : 0 < 1 / r ^ 2 := by positivity
  have i0 : 0 < val ia := lt_of_lt_of_le (mul_pos (by norm_num) qq) j1
  have s0 : 0 < val s := by linarith only [s1.1, r0]
  have s2 : val s ≤ (1 + 1 / 2 ^ 50) * r := by linarith only [s1.2, r0]
  have s3 : (1 - 1 / 2 ^ 50) * r ≤ val s := by linarith only [s1.1, r0]
  have ir : 1 / r ^ 2 * r = 1 / r := by field_simp
  -- `s·ia`
  have p1 : val s * val ia ≤ (1 + 1 / 2 ^ 48) * (1 / r) := by
    refine (mul_le_mul s2 j2 i0.le (by positivity)).trans ?_
    rw [show (1 + 1 / 2 ^ 50) * r * ((1 + 1 / 2 ^ 50) * (1 / r ^ 2)) = (1 + 1 / 2 ^ 50) ^ 2 * (1 / r ^ 2 * r) by ring, ir]
    exact mul_le_mul_of_nonneg_right (by norm_num) ρ0.le
  have p2 : (1 - 1 / 2 ^ 48) * (1 / r) ≤ val s * val ia := by
    refine le_trans ?_ (mul_le_mul s3 j1 (mul_pos (by norm_num) qq).le s0.le)
    rw [show (1 - 1 / 2 ^ 50) * r * ((1 - 1 / 2 ^ 50) * (1 / r ^ 2)) = (1 - 1 / 2 ^ 50) ^ 2 * (1 / r ^ 2 * r) by ring, ir]
    exact mul_le_mul_of_nonneg_right (by norm_num) ρ0.le
  have p0 : 0 < val s * val ia := mul_pos s0 i0
  obtain ⟨g1, -, e1⟩ := op_mul fs fi (by rw [abs_of_pos p0]; exact p1.trans (le_trans (mul_le_mul_of_nonneg_left ρ2 (by norm_num)) (by norm_num)))
  rw [abs_of_pos p0] at e1
  generalize s * ia = h at *
  have hh : |val h - val s * val ia| ≤ 1001 / 1000 * (1 / 2 ^ 53) * (1 / r) := by linarith only [e1, p1, t0, ρ0]
  have h1 := abs_le.1 hh
  have h2 : val h ≤ (1 + 1 / 2 ^ 47) * (1 / r) := by linarith only [h1.2, p1, ρ0]
  have h3 : (1 - 1 / 2 ^ 47) * (1 / r) ≤ val h := by linarith only [h1.1, p2, ρ0]
  have ri : 1 / r * r ^ 2 = r := by field_simp
  have q1 := mul_le_mul_of_nonneg_right h2 rr.le
  have q2 := mul_le_mul_of_nonneg_right h3 rr.le
  rw [mul_assoc, ri] at q1 q2
  -- the residuals; the first is `s - h·a`, of size `r/2^51`
  have A1 : |val s - val h * val a| ≤ 3 * (1 / 2 ^ 53) * r := by
    rw [← sq]
    have z1 : |(val h - val s * val ia) * r ^ 2| ≤ 1001 / 1000 * (1 / 2 ^ 53) * r := by
      rw [abs_mul, abs_of_pos rr]; have := mul_le_mul_of_nonneg_right hh rr.le; rwa [mul_assoc, ri] at this
    have z2 : |val s * (val ia * r ^ 2 - 1)| ≤ 1002 / 1000 * (1 / 2 ^ 53) * r := by
      rw [abs_mul, abs_of_pos s0]; have := mul_le_mul s2 hi' (abs_nonneg _) (by positivity)
      have n := mul_le_mul_of_nonneg_right (by norm_num : (1 + 1 / 2 ^ 50) * (1001 / 1000 * (1 / 2 ^ 53)) ≤ (1002 : ℝ) / 1000 * (1 / 2 ^ 53)) r0.le
      linarith only [this, n]
    have := abs_sub (-((val h - val s * val ia) * r ^ 2)) (val s * (val ia * r ^ 2 - 1))
    rw [abs_neg, show -((val h - val s * val ia) * r ^ 2) - val s * (val ia * r ^ 2 - 1) = val s - val h * r ^ 2 by ring] at this
    linarith only [this, z1, z2, r0]
  obtain ⟨g2, v2⟩ := resid_round b g1 fa fs (le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left ρ1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 47))) h3)
    (h2.trans (le_trans (mul_le_mul_of_nonneg_left ρ2 (by norm_num)) (by norm_num))) (le_trans (by norm_num) a1) (a2.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
    (A1.trans (by linarith only [s3, r0]))
  have w2 := rerr (val s - val h * val a)
  rw [← v2] at w2
  have A2 : |val a - val s * val s| ≤ 3 * (1 / 2 ^ 53) * r ^ 2 := by
    rw [← sq, show r ^ 2 - val s * val s = -((val s - r) * (val s + r)) by ring, abs_neg, abs_mul, abs_of_pos (a := val s + r) (by linarith only [s0, r0])]
    refine (mul_le_mul hs (by linarith only [s2] : val s + r ≤ (2 + 1 / 2 ^ 50) * r) (by linarith only [s0, r0]) (by positivity)).trans ?_
    rw [show 1001 / 1000 * (1 / 2 ^ 53) * r * ((2 + 1 / 2 ^ 50) * r) = 1001 / 1000 * (1 / 2 ^ 53) * (2 + 1 / 2 ^ 50) * r ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) rr.le
  have s500 : val s ≤ 2 ^ 500 := s2.trans (le_trans (mul_le_mul_of_nonneg_left r2 (by norm_num)) (by norm_num))
  have s400 : 1 / 2 ^ 400 ≤ val s := le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left r1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 50))) s3
  obtain ⟨g3, v3⟩ := resid_round b fs fs fa s400 s500 s400 s500 (A2.trans (by rw [← sq]; exact mul_le_mul_of_nonneg_right (by norm_num) rr.le))
  have w3 := rerr (val a - val s * val s)
  rw [← v3] at w3
  generalize resid b h a s = x1 at *
  generalize resid b s s a = x2 at *
  rw [← sq] at A1 A2 w2 w3
  have w2' : |val x1 - (val s - val h * r ^ 2)| ≤ 1 / 2 ^ 104 * r := by linarith only [w2, A1, t1, r0]
  have w3' : |val x2 - (r ^ 2 - val s * val s)| ≤ 1 / 2 ^ 104 * r ^ 2 := by linarith only [w3, A2, t2, rr]
  have x1a : |val x1| ≤ 5 * (1 / 2 ^ 53) * r := by have := abs_le_of_sub w2'; linarith only [this, A1, r0]
  have x2a : |val x2| ≤ 4 * (1 / 2 ^ 53) * r ^ 2 := by have := abs_le_of_sub w3'; linarith only [this, A2, rr]
  -- the products
  have ia1 : |val ia| ≤ (1 + 1 / 2 ^ 50) * (1 / r ^ 2) := by rw [abs_of_pos i0]; exact j2
  have y1 : |val x1 * val ia| ≤ 6 * (1 / 2 ^ 53) * (1 / r) := by
    rw [abs_mul]; refine (mul_le_mul x1a ia1 (abs_nonneg _) (by positivity)).trans ?_
    rw [show 5 * (1 / 2 ^ 53) * r * ((1 + 1 / 2 ^ 50) * (1 / r ^ 2)) = 5 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 50) * (1 / r ^ 2 * r) by ring, ir]
    exact mul_le_mul_of_nonneg_right (by norm_num) ρ0.le
  have y2 : |val x2 * val ia| ≤ 5 * (1 / 2 ^ 53) := by
    rw [abs_mul]; refine (mul_le_mul x2a ia1 (abs_nonneg _) (by positivity)).trans ?_
    rw [show 4 * (1 / 2 ^ 53) * r ^ 2 * ((1 + 1 / 2 ^ 50) * (1 / r ^ 2)) = 4 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 50) * (r ^ 2 * (1 / r ^ 2)) by ring, mul_one_div_cancel rr.ne', mul_one]
    norm_num
  have big : ∀ {z c : ℝ}, z ≤ c * (1 / r) → 0 ≤ c → c ≤ 2 → z ≤ 2 ^ 1000 := fun h h0 h1 =>
    h.trans ((mul_le_mul h1 ρ2 ρ0.le zero_le_two).trans (by norm_num))
  obtain ⟨g4, -, e4⟩ := op_mul g2 fi (big y1 (by norm_num) (by norm_num))
  obtain ⟨g5, -, e5⟩ := op_mul g3 fi (y2.trans (by norm_num))
  generalize x1 * ia = m at *
  generalize x2 * ia = k at *
  have ka : |val k| ≤ 6 * (1 / 2 ^ 53) := by
    have := abs_le_of_sub e5
    have n : 5 * (1 / 2 ^ 53) + (1 / 2 ^ 53 * (5 * (1 / 2 ^ 53)) + 1 / 2 ^ 1000) ≤ (6 : ℝ) * (1 / 2 ^ 53) := by norm_num
    linarith only [this, y2, n]
  have y3 : |val k * val hf| ≤ 3 * (1 / 2 ^ 53) := by rw [vh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [ka]
  obtain ⟨g6, -, e6⟩ := op_mul g5 fh (y3.trans (by norm_num))
  generalize k * hf = d at *
  have da : |val d| ≤ 4 * (1 / 2 ^ 53) := by
    have := abs_le_of_sub e6
    have n : 3 * (1 / 2 ^ 53) + (1 / 2 ^ 53 * (3 * (1 / 2 ^ 53)) + 1 / 2 ^ 1000) ≤ (4 : ℝ) * (1 / 2 ^ 53) := by norm_num
    linarith only [this, y3, n]
  have h0 : 0 < val h := lt_of_lt_of_le (mul_pos (by norm_num) ρ0) h3
  have y4 : |val h * val d| ≤ 5 * (1 / 2 ^ 53) * (1 / r) := by
    rw [abs_mul, abs_of_pos h0]; refine (mul_le_mul h2 da (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1 + 1 / 2 ^ 47) * (1 / r) * (4 * (1 / 2 ^ 53)) = (1 + 1 / 2 ^ 47) * (4 * (1 / 2 ^ 53)) * (1 / r) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) ρ0.le
  obtain ⟨g7, -, e7⟩ := op_mul g1 g6 (big y4 (by norm_num) (by norm_num))
  generalize h * d = n at *
  have ma : |val m| ≤ 7 * (1 / 2 ^ 53) * (1 / r) := by have := abs_le_of_sub e4; linarith only [this, y1, t0, ρ0]
  have na : |val n| ≤ 6 * (1 / 2 ^ 53) * (1 / r) := by have := abs_le_of_sub e7; linarith only [this, y4, t0, ρ0]
  have y5 : |val m + val n| ≤ 13 * (1 / 2 ^ 53) * (1 / r) := (abs_add_le _ _).trans (by linarith only [ma, na])
  obtain ⟨g8, -, e8⟩ := op_add g4 g7 (big y5 (by norm_num) (by norm_num))
  have R := gpair_real r0 hs hi' hh w2' w3' (m2 := val m) (d := val d) (m3 := val n) (l := val (m + n)) (by linarith only [e4, y1, t0, ρ0])
    (by
      have := abs_add_le (val d - val k * val hf) ((val k - val x2 * val ia) * (1 / 2))
      rw [show val d - val k * val hf + (val k - val x2 * val ia) * (1 / 2) = val d - val x2 * val ia / 2 by rw [vh]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      have n : 1 / 2 ^ 53 * (3 * (1 / 2 ^ 53)) + 1 / 2 ^ 1000 + (1 / 2 ^ 53 * (5 * (1 / 2 ^ 53)) + 1 / 2 ^ 1000) * (1 / 2) ≤ (1 : ℝ) / 2 ^ 103 := by norm_num
      linarith only [this, e5, e6, y2, y3, n])
    (by linarith only [e7, y4, t0, ρ0]) (by linarith only [e8, y5, t0, ρ0])
  refine ⟨g1, g8, ?_, R⟩
  rw [abs_of_pos ρ0]; have := abs_le_of_sub e8; linarith only [this, y5, t0, ρ0]

end Mathri.Special.GammaInc
