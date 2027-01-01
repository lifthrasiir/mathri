/-
The rounding errors of the parts of `Mathri.Special.BesselJ.F32.farW`: `rho_err`, `sn_err`, `am_err`, and what the error of the
argument does to the sine near its zeros (`sin_rel`).
-/
module

public import Mathri.Special.BesselJ.F32.Far
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.ModeSqrt
import Mathri.Special.F64.MaTight
import Mathri.F64.TwoSum
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The rounding of a real in the mode `m`. -/
theorem rnM_err (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 200 := by
  have h := roundAtM_err m z
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
  rw [u_val] at h
  norm_num at h hη ⊢; linarith only [h, hη]

/-- The scheme on at most three powers. -/
theorem est_ok (m : Mode) (fma : Bool) {z : Binary64} {h : ℝ} (fz : Fin64 z) (hz : |val z| ≤ 1) (hh : |h| ≤ 1)
    (e : |val z - h| ≤ 1 / 2 ^ 51) {k : ℕ} (hk : k ≤ 3) {ws : List ℕ} (hl : ws.length ≤ 2 ^ k) (hf : ∀ c ∈ fls ws, Fin64 c)
    {A : ℝ} (hA : absF (fls ws) ≤ A) (hA' : A ≤ 2 ^ 20) :
    Fin64 (est m fma (pw3M m z) k (fls ws)) ∧
      |val (est m fma (pw3M m z) k (fls ws)) - pvF (fls ws) h| ≤ 4 / 2 ^ 48 * A + 1 / 2 ^ 990 := by
  have hl' : (fls ws).length ≤ 2 ^ k := by simpa [fls] using hl
  obtain ⟨f, g⟩ := est_spec m fma hz k (by omega) (fun j hj => pw3M_ok m fz hz hz (by rw [sub_self, abs_zero]; positivity) j (by omega))
    _ hf hl' (hA.trans (hA'.trans (by norm_num)))
  refine ⟨f, ?_⟩
  have h1 : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have h2 : (4 : ℝ) ^ k ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
  have A0 := absF_nonneg (fls ws)
  have h3 : (0 : ℝ) ≤ 1 / 2 ^ 48 * absF (fls ws) := mul_nonneg (by positivity) A0
  have h4 := mul_le_mul_of_nonneg_right h1 h3
  have h5 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 998)
  have h6 : (4 : ℝ) ^ 3 * (1 / 2 ^ 998) ≤ 1 / 2 ^ 990 := by norm_num
  have h7 : ((fls ws).length : ℝ) ≤ 8 := by
    have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast hl'.trans this
  have h8 := (F64.pvF_lip hz hh (fls ws)).trans (mul_le_mul (mul_le_mul_of_nonneg_right h7 A0) e (abs_nonneg _) (by positivity))
  have h9 := abs_sub_le (val (est m fma (pw3M m z) k (fls ws))) (pvF (fls ws) (val z)) (pvF (fls ws) h)
  linarith only [h4, h5, h6, hA, g, h8, h9]

/-- The same in round-to-nearest, for a closer `z`. -/
theorem est_ok_nearest (fma : Bool) {z : Binary64} {h : ℝ} (fz : Fin64 z) (hz : |val z| ≤ 1) (hh : |h| ≤ 1)
    (e : |val z - h| ≤ 1 / 2 ^ 52) {k : ℕ} (hk : k ≤ 3) {ws : List ℕ} (hl : ws.length ≤ 2 ^ k) (hf : ∀ c ∈ fls ws, Fin64 c)
    {A : ℝ} (hA : absF (fls ws) ≤ A) (hA' : A ≤ 2 ^ 20) :
    Fin64 (est .nearest fma (pw3 z) k (fls ws)) ∧
      |val (est .nearest fma (pw3 z) k (fls ws)) - pvF (fls ws) h| ≤ 3 / 2 ^ 48 * A + 1 / 2 ^ 990 := by
  obtain ⟨f, g⟩ := est_spec .nearest fma hh k (by omega) (fun j hj => pw3_ok fz hz hh e j (by omega)) _ hf (by simpa [fls] using hl)
    (hA.trans (hA'.trans (by norm_num)))
  refine ⟨f, g.trans ?_⟩
  have h1 : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have h2 : (4 : ℝ) ^ k ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
  have h3 : (0 : ℝ) ≤ 1 / 2 ^ 48 * absF (fls ws) := mul_nonneg (by positivity) (absF_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 h3
  have h5 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 998)
  have h6 : (4 : ℝ) ^ 3 * (1 / 2 ^ 998) ≤ 1 / 2 ^ 990 := by norm_num
  linarith only [h4, h5, h6, hA]

/-- `y ≈ 16·w`. -/
theorem sq_y (m : Mode) {y : Binary64} {w : ℝ} (fy : Fin64 y) (w0 : 0 ≤ w) (w1 : w ≤ 1 / 24) (hy : |val y - 16 * w| ≤ w * (42 / 2 ^ 53)) :
    Fin64 (mul64M m y y) ∧ |val (mul64M m y y)| ≤ 1 ∧ |(16 * w) ^ 2| ≤ 1 ∧ |val (mul64M m y y) - (16 * w) ^ 2| ≤ 1 / 2 ^ 51 := by
  have y1 : |val y| ≤ 67 / 100 := by
    have := abs_le_of_sub hy
    rw [abs_of_nonneg (by linarith only [w0] : (0 : ℝ) ≤ 16 * w)] at this; norm_num at this ⊢; linarith only [this, w1]
  have y2 : |val y * val y| ≤ 45 / 100 := by
    rw [abs_mul]; refine (mul_le_mul y1 y1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f, v⟩ := mulM_spec m fy fy (y2.trans (by norm_num))
  have r := rnM_err m (val y * val y)
  rw [← v] at r
  have h1 : |val y * val y - (16 * w) ^ 2| ≤ 27 / 20 * (w * (42 / 2 ^ 53)) := by
    rw [show val y * val y - (16 * w) ^ 2 = (val y + 16 * w) * (val y - 16 * w) by ring, abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) hy (abs_nonneg _) (by norm_num)
    rw [abs_of_nonneg (by linarith only [w0] : (0 : ℝ) ≤ 16 * w)]; linarith only [y1, w1]
  have h2 : |val (mul64M m y y) - (16 * w) ^ 2| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_le (val (mul64M m y y)) (val y * val y) ((16 * w) ^ 2)
    linarith only [r, h1, this, y2, w1]
  have h3 : |(16 * w) ^ 2| ≤ 49 / 100 := by
    rw [abs_pow, abs_of_nonneg (by linarith only [w0] : (0 : ℝ) ≤ 16 * w)]
    have := pow_le_pow_left₀ (by linarith only [w0] : (0 : ℝ) ≤ 16 * w) (by linarith only [w1] : 16 * w ≤ 2 / 3) 2
    norm_num at this ⊢; linarith only [this]
  refine ⟨f, ?_, h3.trans (by norm_num), h2⟩
  have := abs_le_of_sub h2
  linarith only [this, h3]

/-- The phase: half of `φ`. -/
theorem ph_err (m : Mode) (fma : Bool) {y : Binary64} {w : ℝ} (fy : Fin64 y) (w0 : 0 ≤ w) (w1 : w ≤ 1 / 24)
    (hy : |val y - 16 * w| ≤ w * (42 / 2 ^ 53)) {p : List ℕ} (hl : p.length ≤ 8) (hf : ∀ c ∈ fls p, Fin64 c)
    (hA : absF (fls p) ≤ 1 / 80) : Fin64 (mul64M m y (est m fma (pw3M m (mul64M m y y)) 3 (fls p))) ∧
      |val (mul64M m y (est m fma (pw3M m (mul64M m y y)) 3 (fls p))) - 16 * w * pvF (fls p) ((16 * w) ^ 2)| ≤ w * (29 / 2 ^ 53) + 1 / 2 ^ 195 ∧
      |16 * w * pvF (fls p) ((16 * w) ^ 2)| ≤ w / 5 := by
  obtain ⟨f2, h1, h2, h3⟩ := sq_y m fy w0 w1 hy
  obtain ⟨fe, ee⟩ := est_ok m fma f2 h1 h2 h3 le_rfl hl hf hA (by norm_num)
  have hP := (abs_pvF_le h2 (fls p)).trans hA
  set P := pvF (fls p) ((16 * w) ^ 2)
  set e := est m fma (pw3M m (mul64M m y y)) 3 (fls p)
  have y1 : |val y| ≤ w * (16 + 42 / 2 ^ 53) := by
    have := abs_le_of_sub hy
    rw [abs_of_nonneg (by linarith only [w0] : (0 : ℝ) ≤ 16 * w)] at this; linarith only [this]
  have n1 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 200 := by norm_num
  have ee' : |val e - P| ≤ 4 / 2 ^ 48 * (1 / 80) + 1 / 2 ^ 200 := ee.trans (add_le_add le_rfl n1)
  have e1 : |val e| ≤ 1 / 79 := by
    have := abs_le_of_sub ee'; norm_num at this ⊢; linarith only [this, hP]
  have m1 : |val y * val e| ≤ w * (16 + 42 / 2 ^ 53) * (1 / 79) := by
    rw [abs_mul]; exact mul_le_mul y1 e1 (abs_nonneg _) (by positivity)
  obtain ⟨f, v⟩ := mulM_spec m fy fe (m1.trans (by norm_num; linarith only [w1]))
  have r := rnM_err m (val y * val e)
  rw [← v] at r
  refine ⟨f, ?_, ?_⟩
  · have a1 : |(val y - 16 * w) * val e| ≤ w * (42 / 2 ^ 53) * (1 / 79) := by
      rw [abs_mul]; exact mul_le_mul hy e1 (abs_nonneg _) (by positivity)
    have a2 : |16 * w * (val e - P)| ≤ 16 * w * (4 / 2 ^ 48 * (1 / 80) + 1 / 2 ^ 200) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [w0] : (0 : ℝ) ≤ 16 * w)]
      exact mul_le_mul_of_nonneg_left ee' (by linarith only [w0])
    have a3 := abs_add_le ((val y - 16 * w) * val e) (16 * w * (val e - P))
    rw [show (val y - 16 * w) * val e + 16 * w * (val e - P) = val y * val e - 16 * w * P by ring] at a3
    have a4 := abs_sub_le (val (mul64M m y e)) (val y * val e) (16 * w * P)
    norm_num at r a1 a2 a3 a4 m1 ⊢; linarith only [r, a1, a2, a3, a4, m1, w0, w1]
  · rw [abs_mul, abs_of_nonneg (by linarith only [w0] : (0 : ℝ) ≤ 16 * w)]
    have := mul_le_mul_of_nonneg_left hP (by linarith only [w0] : (0 : ℝ) ≤ 16 * w)
    linarith only [this]

theorem wPi_spec : Fin64 (ExecFloat.Binary.ofNatBits wPi : Binary64) ∧
    |val (ExecFloat.Binary.ofNatBits wPi : Binary64) - Real.pi / 2 ^ 65| ≤ Real.pi / 2 ^ 65 / 2 ^ 54 := by
  obtain ⟨f, v⟩ := of_decodes (w := wPi) (q := 7074237752028440 / 2 ^ 116) (by decide +kernel)
  refine ⟨f, ?_⟩
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [v, abs_le]; push_cast
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]

/-- The reduced argument, `q = π·F/2^65`. -/
theorem rho_err (m : Mode) (fma : Bool) {y : Binary64} {w : ℝ} (fy : Fin64 y) (w0 : 0 ≤ w) (w1 : w ≤ 1 / 24)
    (hy : |val y - 16 * w| ≤ w * (42 / 2 ^ 53)) {p : List ℕ} (hl : p.length ≤ 8) (hf : ∀ c ∈ fls p, Fin64 c)
    (hA : absF (fls p) ≤ 1 / 80) {F : BitVec 64} {q : ℝ} (hq : q = Real.pi * (F.toInt / 2 ^ 65)) (hF : |(F.toInt : ℝ)| ≤ 2 ^ 63) :
    let ρ := q + 16 * w * pvF (fls p) ((16 * w) ^ 2)
    Fin64 (rhoV m fma p F y) ∧ |val (rhoV m fma p F y) - ρ| ≤ |ρ| / 2 ^ 50 + w * (33 / 2 ^ 53) + 1 / 2 ^ 190 ∧ |ρ| ≤ 797 / 1000 := by
  intro ρ
  obtain ⟨fc, ec, hP⟩ := ph_err m fma fy w0 w1 hy hl hf hA
  obtain ⟨fF, vF⟩ := cvt64M_spec m F
  obtain ⟨fπ, eπ⟩ := wPi_spec
  have eF := rnM_err m (F.toInt : ℝ)
  rw [← vF] at eF
  set P := 16 * w * pvF (fls p) ((16 * w) ^ 2)
  have π1 := Real.pi_lt_d2
  have π0 := Real.pi_pos
  have q1 : |q| ≤ 7854 / 10000 := by
    have h4 := Real.pi_lt_d4
    rw [hq, abs_mul, abs_div, abs_of_pos π0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 65)]
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hF (by positivity : (0 : ℝ) ≤ 2 ^ 65)) π0.le
    refine this.trans ?_; norm_num at h4 ⊢; linarith only [h4]
  have ρ1 : |ρ| ≤ 797 / 1000 := (abs_add_le _ _).trans (by linarith only [q1, hP, w1])
  -- the product
  set c := val (ExecFloat.Binary.ofNatBits wPi : Binary64)
  set f := val (cvt64M m F)
  have c1 : |c| ≤ 1 / 2 ^ 63 := by
    have := abs_le_of_sub eπ
    rw [abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2 ^ 65)] at this; norm_num at this π1 ⊢; linarith only [this, π1]
  have pr : |f * c - q| ≤ |q| * (3 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have a0 : |(F.toInt : ℝ)| * (Real.pi / 2 ^ 65) = |q| := by
      rw [hq, abs_mul, abs_div, abs_of_pos π0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 65)]; ring
    have a1 : |(f - F.toInt) * c| ≤ (|(F.toInt : ℝ)| / 2 ^ 52 + 1 / 2 ^ 200) * (Real.pi / 2 ^ 65 * (1 + 1 / 2 ^ 54)) := by
      rw [abs_mul]
      refine mul_le_mul eF ?_ (abs_nonneg _) (by positivity)
      have := abs_le_of_sub eπ
      rw [abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2 ^ 65)] at this; linarith only [this]
    have a2 : |(F.toInt : ℝ) * (c - Real.pi / 2 ^ 65)| ≤ |(F.toInt : ℝ)| * (Real.pi / 2 ^ 65 / 2 ^ 54) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left eπ (abs_nonneg _)
    have a3 := abs_add_le ((f - F.toInt) * c) ((F.toInt : ℝ) * (c - Real.pi / 2 ^ 65))
    rw [show (f - F.toInt) * c + (F.toInt : ℝ) * (c - Real.pi / 2 ^ 65) = f * c - q by rw [hq]; ring] at a3
    have a4 : (|(F.toInt : ℝ)| / 2 ^ 52 + 1 / 2 ^ 200) * (Real.pi / 2 ^ 65 * (1 + 1 / 2 ^ 54)) =
        |q| / 2 ^ 52 * (1 + 1 / 2 ^ 54) + 1 / 2 ^ 200 * (Real.pi / 2 ^ 65 * (1 + 1 / 2 ^ 54)) := by rw [← a0]; ring
    have a5 : |(F.toInt : ℝ)| * (Real.pi / 2 ^ 65 / 2 ^ 54) = |q| / 2 ^ 54 := by rw [← a0]; ring
    have q0 := abs_nonneg q
    rw [a4] at a1; rw [a5] at a2
    norm_num at a1 a2 a3 π1 ⊢; linarith only [a1, a2, a3, q0, π1]
  have q0 := abs_nonneg q
  have M : |f * c| + |val (mul64M m y (est m fma (pw3M m (mul64M m y y)) 3 (fls p)))| ≤ |q| * (1 + 3 / 2 ^ 53) + |P| + w * (29 / 2 ^ 53) + 1 / 2 ^ 194 := by
    have b1 := abs_le_of_sub pr
    have b2 := abs_le_of_sub ec
    norm_num at b1 b2 ⊢; linarith only [b1, b2]
  obtain ⟨fr, er⟩ := F64.ma_tight m fma fF fπ fc (M.trans (by
    norm_num; linarith only [q1, hP, w1]))
  refine ⟨fr, ?_, ρ1⟩
  have b3 : |q| ≤ |ρ| + |P| := by
    have := abs_sub ρ P; rwa [show ρ - P = q by simp only [ρ]; ring] at this
  have b4 := abs_sub_le (val (rhoV m fma p F y)) (f * c + val (mul64M m y (est m fma (pw3M m (mul64M m y y)) 3 (fls p)))) ρ
  have b5 := abs_add_le (f * c - q) (val (mul64M m y (est m fma (pw3M m (mul64M m y y)) 3 (fls p))) - P)
  rw [show f * c - q + (val (mul64M m y (est m fma (pw3M m (mul64M m y y)) 3 (fls p))) - P) =
    f * c + val (mul64M m y (est m fma (pw3M m (mul64M m y y)) 3 (fls p))) - ρ by simp only [ρ]; ring] at b5
  change |val (rhoV m fma p F y) - _| ≤ _ at er
  have ρ0 := abs_nonneg ρ
  have b6 := abs_le_of_sub pr
  have b7 := abs_le_of_sub ec
  norm_num [-abs_mul] at er b4 b5 b6 b7 pr ec ⊢
  linarith only [er, b3, b4, b5, b6, b7, pr, ec, hP, ρ0, w0]

/-- The sine. -/
theorem sn_err (m : Mode) (fma : Bool) {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 4 / 5) {s : List ℕ} (hl : s.length ≤ 8)
    (hf : ∀ c ∈ fls s, Fin64 c) (hA : absF (fls s) ≤ 4) : Fin64 (snV m fma s r) ∧
      |val (snV m fma s r) - val r * pvF (fls s) (val r ^ 2)| ≤ |val r| / 2 ^ 43 + 1 / 2 ^ 198 := by
  have h2 : |val r ^ 2| ≤ 16 / 25 := by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans (by norm_num)
  obtain ⟨f2, v2⟩ := mulM_spec m fr fr (by rw [← sq]; exact h2.trans (by norm_num))
  have e2 := rnM_err m (val r * val r)
  rw [← v2, ← sq] at e2
  have e3 : |val (mul64M m r r) - val r ^ 2| ≤ 1 / 2 ^ 51 := by linarith only [e2, h2]
  have e4 : |val (mul64M m r r)| ≤ 1 := by have := abs_le_of_sub e3; linarith only [this, h2]
  obtain ⟨fe, ee⟩ := est_ok m fma f2 e4 (h2.trans (by norm_num)) e3 le_rfl hl hf hA (by norm_num)
  have hP := (abs_pvF_le (h2.trans (by norm_num)) (fls s)).trans hA
  have n1 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 60 := by norm_num
  have ee' := ee.trans (add_le_add le_rfl n1)
  have e5 : |val (est m fma (pw3M m (mul64M m r r)) 3 (fls s))| ≤ 5 := by
    have := abs_le_of_sub ee'; norm_num at this ⊢; linarith only [this, hP]
  have m1 : |val r * val (est m fma (pw3M m (mul64M m r r)) 3 (fls s))| ≤ |val r| * 5 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e5 (abs_nonneg _)
  obtain ⟨f, v⟩ := mulM_spec m fr fe (m1.trans (by norm_num; linarith only [hr]))
  refine ⟨f, ?_⟩
  have r1 := rnM_err m (val r * val (est m fma (pw3M m (mul64M m r r)) 3 (fls s)))
  rw [← v] at r1
  change |val (snV m fma s r) - _| ≤ _ at r1
  have a1 : |val r * (val (est m fma (pw3M m (mul64M m r r)) 3 (fls s)) - pvF (fls s) (val r ^ 2))| ≤
      |val r| * (4 / 2 ^ 48 * 4 + 1 / 2 ^ 60) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ee' (abs_nonneg _)
  rw [mul_sub] at a1
  have a2 := abs_sub_le (val (snV m fma s r)) (val r * val (est m fma (pw3M m (mul64M m r r)) 3 (fls s))) (val r * pvF (fls s) (val r ^ 2))
  have := abs_nonneg (val r)
  norm_num at r1 a1 a2 m1 ⊢; linarith only [r1, a1, a2, m1, this]

/-- The amplitude, for `w ≥ 2^-130`. -/
theorem am_err (m : Mode) (fma : Bool) {y : Binary64} {w : ℝ} (fy : Fin64 y) (w0 : 1 / 2 ^ 130 ≤ w) (w1 : w ≤ 1 / 24)
    (hy : |val y - 16 * w| ≤ w * (42 / 2 ^ 53)) {b : List ℕ} (hl : b.length ≤ 4) (hf : ∀ c ∈ fls b, Fin64 c)
    (hA : absF (fls b) ≤ 1 / 2) : Fin64 (amV m fma b y) ∧
      |val (amV m fma b y) - √w * (4 * pvF (fls b) ((16 * w) ^ 2))| ≤ √w / 2 ^ 44 := by
  have w0' : 0 < w := lt_of_lt_of_le (by positivity) w0
  obtain ⟨f2, h1, h2, h3⟩ := sq_y m fy w0'.le w1 hy
  obtain ⟨fe, ee⟩ := est_ok m fma f2 h1 h2 h3 (k := 2) (by norm_num) hl hf hA (by norm_num)
  have hP := (abs_pvF_le h2 (fls b)).trans hA
  set P := pvF (fls b) ((16 * w) ^ 2)
  set e := est m fma (pw3M m (mul64M m y y)) 2 (fls b)
  have n1 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 60 := by norm_num
  have ee' := ee.trans (add_le_add le_rfl n1)
  have e1 : |val e| ≤ 1 := by have := abs_le_of_sub ee'; norm_num at this ⊢; linarith only [this, hP]
  have y0 : 0 < val y := by
    have := (abs_le.1 hy).1; norm_num at this ⊢; linarith only [this, w0']
  -- the root
  set R := √w
  have R0 : 0 < R := Real.sqrt_pos.2 w0'
  have Rs : R * R = w := Real.mul_self_sqrt w0'.le
  have R1 : 1 / 2 ^ 65 ≤ R := by
    rw [show (1 : ℝ) / 2 ^ 65 = √(1 / 2 ^ 130) by
      rw [show (1 : ℝ) / 2 ^ 130 = (1 / 2 ^ 65) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt w0
  have R2 : R ≤ 1 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (w1.trans (by norm_num))
  have s1 : |√(val y) - 4 * R| ≤ R * (42 / 2 ^ 53) := by
    have a := Real.sqrt_nonneg (val y)
    have b := Real.mul_self_sqrt y0.le
    have c : (√(val y) - 4 * R) * (√(val y) + 4 * R) = val y - 16 * w := by rw [← Rs]; linear_combination b
    have d := congrArg abs c
    rw [abs_mul, abs_of_pos (by linarith only [a, R0] : 0 < √(val y) + 4 * R)] at d
    have e : |√(val y) - 4 * R| * R ≤ R * (42 / 2 ^ 53) * R := by
      have k := mul_le_mul_of_nonneg_left (by linarith only [a, R0] : R ≤ √(val y) + 4 * R) (abs_nonneg (√(val y) - 4 * R))
      rw [d] at k; refine k.trans (hy.trans (le_of_eq ?_)); rw [← Rs]; ring
    exact le_of_mul_le_mul_right e R0
  have s2 : √(val y) ≤ 5 * R := by have := (abs_le.1 s1).2; norm_num at this ⊢; linarith only [this, R0]
  obtain ⟨s4, v4⟩ := sqrtM_spec m fy y0.le
  have s3 := rnM_err m √(val y)
  rw [← v4, abs_of_nonneg (Real.sqrt_nonneg (val y))] at s3
  change Fin64 (sqrt64M m y) at s4
  change |val (sqrt64M m y) - _| ≤ _ at s3
  set z := sqrt64M m y
  have n2 : (1 : ℝ) / 2 ^ 199 ≤ R / 2 ^ 134 := by
    rw [le_div_iff₀ (by positivity)]; refine le_trans (le_of_eq (by norm_num)) R1
  have s5 : |val z - 4 * R| ≤ R * (56 / 2 ^ 53) := by
    have := abs_sub_le (val z) (√(val y)) (4 * R)
    norm_num at s1 s3 this n2 ⊢; linarith only [s1, s2, s3, this, n2, R0]
  have s6 : |val z| ≤ 5 * R := by
    have := abs_le_of_sub s5; rw [abs_of_pos (by linarith only [R0] : 0 < 4 * R)] at this
    norm_num at this ⊢; linarith only [this, R0]
  have m1 : |val z * val e| ≤ 5 * R := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) e1).trans s6
  obtain ⟨f, v⟩ := mulM_spec m s4 fe (m1.trans (by norm_num; linarith only [R2]))
  refine ⟨f, ?_⟩
  have r1 := rnM_err m (val z * val e)
  rw [← v] at r1
  change |val (amV m fma b y) - _| ≤ _ at r1
  have a1 : |(val z - 4 * R) * val e| ≤ R * (56 / 2 ^ 53) * 1 := by
    rw [abs_mul]; exact mul_le_mul s5 e1 (abs_nonneg _) (by positivity)
  have a2 : |4 * R * (val e - P)| ≤ 4 * R * (4 / 2 ^ 48 * (1 / 2) + 1 / 2 ^ 60) := by
    rw [abs_mul, abs_of_pos (by linarith only [R0] : 0 < 4 * R)]; exact mul_le_mul_of_nonneg_left ee' (by linarith only [R0])
  have a3 := abs_add_le ((val z - 4 * R) * val e) (4 * R * (val e - P))
  rw [show (val z - 4 * R) * val e + 4 * R * (val e - P) = val z * val e - R * (4 * P) by ring] at a3
  have a4 := abs_sub_le (val (amV m fma b y)) (val z * val e) (R * (4 * P))
  norm_num at r1 a1 a2 a3 a4 m1 n2 ⊢; linarith only [r1, a1, a2, a3, a4, m1, n2, R0]

/-- The error `δ` of `r` in the sine, for `|r| ≥ d`: `δ ≤ R·d` but for a part relative to `|r|`. -/
theorem sin_rel {r r' d δ R : ℝ} (hr : |r| ≤ 8 / 5) (hd : d ≤ |r|) (he : |r' - r| ≤ δ + |r| / 2 ^ 50) (hδ : δ ≤ R * d)
    (R0 : 0 ≤ R) (hδ' : δ ≤ 1 / 2 ^ 49) (hR : R ≤ 1 / 2 ^ 24) :
    |Real.sin r' - Real.sin r| ≤ |Real.sin r| * (R + 1 / 2 ^ 38) ∧ |r| ≤ 2 * |Real.sin r| := by
  have h0 := abs_nonneg r
  have hl : |r| * (1 - r ^ 2 / 6) ≤ |Real.sin r| := by
    have h1 := Mathri.Real.abs_sin_sub_self_le r
    have h2 := abs_sub_abs_le_abs_sub r (Real.sin r)
    rw [abs_sub_comm r] at h2
    rw [pow_succ, sq_abs] at h1; linarith only [h1, h2]
  have hs : |Real.sin r' - Real.sin r| ≤ δ + |r| / 2 ^ 50 := by
    refine le_trans ?_ he
    have := Real.abs_sin_sub_sin_le r' r
    exact this
  have r2 : r ^ 2 ≤ 64 / 25 := by rw [← sq_abs]; exact (pow_le_pow_left₀ h0 hr 2).trans (by norm_num)
  have hl2 : |r| * (57 / 100) ≤ |Real.sin r| := by
    have := mul_le_mul_of_nonneg_left (by linarith only [r2] : (57 : ℝ) / 100 ≤ 1 - r ^ 2 / 6) h0; linarith only [this, hl]
  have s0 := abs_nonneg (Real.sin r)
  refine ⟨hs.trans ?_, by linarith only [hl2, h0]⟩
  rcases le_or_gt |r| (1 / 2 ^ 8) with h8 | h8
  · have a1 : r ^ 2 ≤ 1 / 2 ^ 16 := by rw [← sq_abs]; exact (pow_le_pow_left₀ h0 h8 2).trans (by norm_num)
    have a2 := mul_le_mul_of_nonneg_left (by linarith only [a1] : 1 - 1 / 2 ^ 16 / 6 ≤ 1 - r ^ 2 / 6) h0
    have a3 : |r| ≤ |Real.sin r| * (1 + 1 / 2 ^ 17) := by norm_num at a2 ⊢; linarith only [a2, hl, h0, s0]
    have a4 := hδ.trans (mul_le_mul_of_nonneg_left (hd.trans a3) R0)
    have a5 := mul_le_mul_of_nonneg_right hR s0
    norm_num at a3 a4 a5 ⊢; linarith only [a3, a4, a5, s0]
  · have a1 := mul_nonneg s0 R0
    norm_num at hl2 h8 hδ' ⊢; linarith only [hl2, h8, hδ', a1, h0]

end Mathri.Special.BesselJ.F32
