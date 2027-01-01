/-
`J_ν(x)` and `Y_ν(x)`, `ν ≤ 1`, `x ≥ 24` in binary32: `Mathri.Special.BesselJ.F32.farV` is within `3/2·2^-26` relatively (`far_spec`),
from what the kernel checks of its constants (`wOK`) and, for each interval of `x` (`rgOK`), of the asymptotic form and of the
distance of `x + φ(x)` from the zeros of the sine.
-/
module

public import Mathri.Special.BesselJ.F32.FarErr
public import Mathri.Special.BesselJ.Asym
public import Mathri.Special.BesselJ.Zeros
public import Mathri.Special.BesselJ.SinHalf
public import Mathri.Real.PiBounds
import Mathri.F64.Exact
import Mathri.F64.ModeDiv
import Mathri.F64.Err
import Mathri.F64.EndsZ
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR (Mode)
open Mathri.Poly Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The reals -/

/-- The errors of the amplitude `a` and of the sine `s'` in the product, in units of the amplitude `R = √w`. -/
theorem far_comb {V a s' s β κ R F E1 e2 : ℝ} (R0 : 0 < R) (κ0 : 3 / 4 ≤ κ) (β0 : |β - 1| ≤ 1 / 100)
    (ha : |a - R * (κ * β)| ≤ R / 2 ^ 43) (hs : |s' - s| ≤ |s| * (13 / 10 / 2 ^ 26 + 1 / 2 ^ 33)) (s0 : 1 / 2 ^ 41 ≤ |s|)
    (R1 : 1 / 2 ^ 65 ≤ R)
    (hV : |V - a * s'| ≤ |a * s'| / 2 ^ 52 + 1 / 2 ^ 200) (hF : |F - κ * R * (β * s)| ≤ κ * R * (E1 * |s| + e2 * |s|))
    (hE : E1 + e2 ≤ 1 / 2 ^ 29) : |V - F| ≤ 147 / 100 / 2 ^ 26 * |F| := by
  obtain ⟨b1, b2⟩ := abs_le.1 β0
  have s1 := abs_nonneg s
  set T := κ * R * |s| with hT
  have hRs : 0 ≤ R * |s| := by positivity
  have T0 : R * |s| * (3 / 4) ≤ T := by
    have := mul_le_mul_of_nonneg_right κ0 hRs; rw [hT]; linarith only [this]
  -- the sine
  have c1 : |R * (κ * β) * (s' - s)| ≤ T * (101 / 100) * (13 / 10 / 2 ^ 26 + 1 / 2 ^ 33) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos R0, abs_of_pos (by linarith only [κ0] : 0 < κ), abs_of_pos (by linarith only [b1] : 0 < β)]
    refine (mul_le_mul_of_nonneg_left hs (by have : 0 < β := by linarith only [b1]
                                             positivity)).trans ?_
    have := mul_le_mul_of_nonneg_right (by linarith only [b2] : β ≤ 101 / 100)
      (by positivity : 0 ≤ κ * R * |s| * (13 / 10 / 2 ^ 26 + 1 / 2 ^ 33))
    rw [hT]; linarith only [this]
  have s2 : |s'| ≤ |s| * (11 / 10) := by
    have := abs_le_of_sub hs; norm_num at this ⊢; linarith only [this, s1]
  have c2 : |(a - R * (κ * β)) * s'| ≤ T * (1 / 2 ^ 42) := by
    rw [abs_mul]
    refine (mul_le_mul ha s2 (abs_nonneg _) (by positivity)).trans ?_
    norm_num; linarith only [T0, hRs]
  have c3 : |a * s' - R * (κ * β) * s| ≤ T * (101 / 100) * (13 / 10 / 2 ^ 26 + 1 / 2 ^ 33) + T * (1 / 2 ^ 42) := by
    rw [show a * s' - R * (κ * β) * s = R * (κ * β) * (s' - s) + (a - R * (κ * β)) * s' by ring]
    exact (abs_add_le _ _).trans (add_le_add c1 c2)
  have t0 : 0 ≤ T := by positivity
  have c4 : |R * (κ * β) * s| ≤ T * (101 / 100) ∧ T * (99 / 100) ≤ |R * (κ * β) * s| := by
    have e : |R * (κ * β) * s| = T * β := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos R0, abs_of_pos (by linarith only [κ0] : 0 < κ), abs_of_pos (by linarith only [b1] : 0 < β),
        hT]; ring
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [b2]) t0, mul_le_mul_of_nonneg_left (by linarith only [b1]) t0⟩
  have c5 := abs_le_of_sub c3
  -- the tiny part
  have c6 : 1 / 2 ^ 200 ≤ T * (1 / 2 ^ 90) := by
    have := mul_le_mul R1 s0 (by positivity) R0.le
    norm_num at this ⊢; linarith only [this, T0]
  have c7 : |F - R * (κ * β) * s| ≤ T * (1 / 2 ^ 29) := by
    have := mul_le_mul_of_nonneg_left hE t0
    rw [show R * (κ * β) * s = κ * R * (β * s) by ring]
    refine hF.trans (le_trans (le_of_eq ?_) this); rw [hT]; ring
  have c8 := abs_sub_abs_le_abs_sub (R * (κ * β) * s) (R * (κ * β) * s - F)
  rw [show R * (κ * β) * s - (R * (κ * β) * s - F) = F by ring, abs_sub_comm _ F] at c8
  have c9 := abs_sub_le V (a * s') (R * (κ * β) * s)
  have c10 := abs_sub_le V (R * (κ * β) * s) F
  rw [abs_sub_comm (R * (κ * β) * s) F] at c10
  linarith only [c3, c4.1, c4.2, c5, c6, c7, c8, c9, c10, hV, t0]

/-! ## The constants -/

/-- The integers of `W` in units of `2^-K`, the coefficients `c`, `d` of `φ` and of the amplitude, `kz/2^64` near `√(2/π)`. -/
structure FarZ where
  K : ℕ
  P : List ℤ
  B : List ℤ
  S : List ℤ
  c : List ℤ
  d : List ℤ
  E : ℕ

/-- `c_i·2^(k + 8i)`. -/
def scal : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, c :: l => c * (2 ^ k : ℕ) :: scal (k + 8) l

theorem ev_scal : ∀ (k : ℕ) (l : List ℤ) (t : ℝ), ev (scal k l) t = 2 ^ k * ev l (256 * t)
  | _, [], t => by simp [scal, ev]
  | k, c :: l, t => by simp only [scal, ev, ev_scal (k + 8) l t, pow_add]; push_cast; ring

/-- `√(2/π)·2^64`. -/
def kz : ℕ := 14718372293494604904

def wOK (W : FarW) (Z : FarZ) : Bool :=
  wordsOK Z.K W.p Z.P && wordsOK Z.K W.b Z.B && wordsOK Z.K W.s Z.S && decide (W.p.length ≤ 8) && decide (W.b.length ≤ 4) &&
  decide (W.s.length ≤ 8) && decide (80 * l1 Z.P ≤ 2 ^ Z.K) && decide (2 * l1 Z.B ≤ 2 ^ Z.K) && decide (l1 Z.S ≤ 4 * 2 ^ Z.K) &&
  decide (scal 5 Z.P = Z.c) && snOK Z.K Z.S Z.E && decide (Z.E * 2 ^ 34 ≤ 355687428096000 * 2 ^ Z.K) &&
  decide (l1 (add (smul (2 ^ 64) (scal 2 Z.B)) (smul (-(kz : ℤ)) Z.d)) * 2 ^ 45 ≤ 2 ^ 64 * 2 ^ Z.K) &&
  decide ((Z.d.headD 0 - 2 ^ Z.K).natAbs * 200 ≤ 2 ^ Z.K) && decide (l1 Z.d.tail ≤ 2 ^ Z.K) && phOK Z.K Z.c

theorem kz_spec : |√(2 / Real.pi) - kz / 2 ^ 64| ≤ 1 / 2 ^ 60 ∧ 3 / 4 ≤ √(2 / Real.pi) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have p0 := Real.pi_pos
  have a1 : (kz : ℝ) / 2 ^ 64 - 1 / 2 ^ 60 ≤ √(2 / Real.pi) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ p0]
    refine (mul_le_mul_of_nonneg_left h2.le (sq_nonneg _)).trans ?_
    norm_num [kz]
  have a2 : √(2 / Real.pi) ≤ (kz : ℝ) / 2 ^ 64 + 1 / 2 ^ 60 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_le_iff₀ p0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1.le (sq_nonneg _))
    norm_num [kz]
  refine ⟨abs_le.2 ⟨by linarith only [a1], by linarith only [a2]⟩, le_trans ?_ a1⟩
  norm_num [kz]

/-- What `wOK` says of the amplitude, for `w ≤ 1/24`. -/
theorem amp_ok {K : ℕ} {B d : List ℤ} (h1 : l1 (add (smul (2 ^ 64) (scal 2 B)) (smul (-(kz : ℤ)) d)) * 2 ^ 45 ≤ 2 ^ 64 * 2 ^ K)
    (h2 : (d.headD 0 - 2 ^ K).natAbs * 200 ≤ 2 ^ K) (h3 : l1 d.tail ≤ 2 ^ K) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1 / 24) :
    |ev d (w ^ 2) / 2 ^ K - 1| ≤ 1 / 100 ∧
      |4 * (ev B ((16 * w) ^ 2) / 2 ^ K) - √(2 / Real.pi) * (ev d (w ^ 2) / 2 ^ K)| ≤ 1 / 2 ^ 44 := by
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have t0 : 0 ≤ w ^ 2 := sq_nonneg w
  have t1 : w ^ 2 ≤ 1 / 576 := (pow_le_pow_left₀ w0 w1 2).trans (by norm_num)
  have ht : |w ^ 2| ≤ 1 := by rw [abs_of_nonneg t0]; linarith only [t1]
  have a1 : |ev d (w ^ 2) / 2 ^ K - 1| ≤ 1 / 100 := by
    have e : ev d (w ^ 2) = (d.headD 0 : ℤ) + w ^ 2 * ev d.tail (w ^ 2) := by cases d <;> simp [ev]
    have b1 := (ev_le_l1 d.tail ht).trans (by exact_mod_cast h3 : (l1 d.tail : ℝ) ≤ 2 ^ K)
    have b2 : |w ^ 2 * ev d.tail (w ^ 2)| ≤ 1 / 576 * 2 ^ K := by
      rw [abs_mul, abs_of_nonneg t0]; exact mul_le_mul t1 b1 (abs_nonneg _) (by norm_num)
    have b3 : |((d.headD 0 : ℤ) : ℝ) - 2 ^ K| * 200 ≤ 2 ^ K := by
      have := (Nat.cast_le (α := ℝ)).2 h2
      rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs] at this; push_cast at this; exact this
    rw [div_sub_one hK.ne', abs_div, abs_of_pos hK, div_le_iff₀ hK, e]
    have := abs_add_le (((d.headD 0 : ℤ) : ℝ) - 2 ^ K) (w ^ 2 * ev d.tail (w ^ 2))
    rw [show ((d.headD 0 : ℤ) : ℝ) - 2 ^ K + w ^ 2 * ev d.tail (w ^ 2) = (d.headD 0 : ℤ) + w ^ 2 * ev d.tail (w ^ 2) - 2 ^ K by ring] at this
    linarith only [this, b2, b3, hK]
  refine ⟨a1, ?_⟩
  have b1 := ev_le_l1 (add (smul (2 ^ 64) (scal 2 B)) (smul (-(kz : ℤ)) d)) ht
  rw [ev_add, ev_smul, ev_smul, ev_scal, show 256 * w ^ 2 = (16 * w) ^ 2 by ring] at b1
  have b2 : (l1 (add (smul (2 ^ 64) (scal 2 B)) (smul (-(kz : ℤ)) d)) : ℝ) * 2 ^ 45 ≤ 2 ^ 64 * 2 ^ K := by exact_mod_cast h1
  have b3 : |4 * (ev B ((16 * w) ^ 2) / 2 ^ K) - kz / 2 ^ 64 * (ev d (w ^ 2) / 2 ^ K)| ≤ 1 / 2 ^ 45 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 64 * 2 ^ K)
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64 * 2 ^ K), ← abs_mul]
    refine le_trans (le_of_eq ?_) (b1.trans ?_)
    · congr 1; push_cast; field_simp; ring
    · rw [abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64 * 2 ^ K), mul_one_div, le_div_iff₀ (by positivity)]; exact b2
  have b4 : |(√(2 / Real.pi) - kz / 2 ^ 64) * (ev d (w ^ 2) / 2 ^ K)| ≤ 1 / 2 ^ 60 * (101 / 100) := by
    rw [abs_mul]
    refine mul_le_mul kz_spec.1 ?_ (abs_nonneg _) (by positivity)
    have := abs_le_of_sub a1; rw [abs_one] at this; linarith only [this]
  have b5 := abs_sub (4 * (ev B ((16 * w) ^ 2) / 2 ^ K) - kz / 2 ^ 64 * (ev d (w ^ 2) / 2 ^ K))
    ((√(2 / Real.pi) - kz / 2 ^ 64) * (ev d (w ^ 2) / 2 ^ K))
  rw [show 4 * (ev B ((16 * w) ^ 2) / 2 ^ K) - kz / 2 ^ 64 * (ev d (w ^ 2) / 2 ^ K) -
    (√(2 / Real.pi) - kz / 2 ^ 64) * (ev d (w ^ 2) / 2 ^ K) = 4 * (ev B ((16 * w) ^ 2) / 2 ^ K) - √(2 / Real.pi) * (ev d (w ^ 2) / 2 ^ K) by
      ring] at b5
  linarith only [b3, b4, b5]

/-! ## The angle -/

/-- The function: `J_ν` or `Y_ν`. -/
noncomputable def fR (y : Bool) (ν : ℕ) : ℝ → ℝ := if y then yR ν else jR ν

/-- The offset of the reduction, in units of `2^61`, and that of the zeros of the function, `(4k + o)·π/4`. -/
def offD (y : Bool) (ν : ℕ) : ℕ := if y then (if ν = 0 then 1 else 7) else 3 - 2 * ν
def offZ (y : Bool) (ν : ℕ) : ℕ := if y then 2 * ν + 1 else 2 * ν + 3

/-- `cos θ` or `sin θ`, `θ = t - (2ν + 1)·π/4`, by the reduced `r`; and `r` is the distance to a zero. -/
theorem ang {y : Bool} {ν : ℕ} (hν : ν ≤ 1) {t r : ℝ} {k : ℤ}
    (hr : r = t + Real.pi * ((offD y ν * 2 ^ 61 : ℕ) / 2 ^ 63) - Real.pi / 2 - k * Real.pi) :
    (if y then Real.sin (t - (2 * ν + 1) * Real.pi / 4) else Real.cos (t - (2 * ν + 1) * Real.pi / 4)) = (-1) ^ k * Real.sin r ∧
      ∃ m : ℤ, r = t - (4 * m + offZ y ν) * (Real.pi / 4) := by
  have hν' : ν = 0 ∨ ν = 1 := by omega
  rcases hν' with rfl | rfl <;> cases y <;>
    simp only [offD, offZ, Bool.false_eq_true, ite_true, ite_false, one_ne_zero] at hr ⊢ <;> norm_num at hr ⊢
  · refine ⟨?_, k - 1, by rw [hr]; push_cast; ring⟩
    rw [show t - Real.pi / 4 = r + k * Real.pi - Real.pi / 2 by rw [hr]; ring, Real.cos_sub_pi_div_two, Real.sin_add_int_mul_pi]
  · refine ⟨?_, k, by rw [hr]; ring⟩
    rw [show t - Real.pi / 4 = r + k * Real.pi by rw [hr]; ring, Real.sin_add_int_mul_pi]
  · refine ⟨?_, k - 1, by rw [hr]; push_cast; ring⟩
    rw [show t - 3 * Real.pi / 4 = r + k * Real.pi - Real.pi / 2 by rw [hr]; ring, Real.cos_sub_pi_div_two, Real.sin_add_int_mul_pi]
  · refine ⟨?_, k - 2, by rw [hr]; push_cast; ring⟩
    rw [show t - 3 * Real.pi / 4 = r + ((k - 2 : ℤ) : ℝ) * Real.pi by rw [hr]; push_cast; ring, Real.sin_add_int_mul_pi,
      zpow_sub₀ (by norm_num)]
    norm_num

/-! ## An interval -/

/-- The checks for `lo ≤ x ≤ hi`: the asymptotic form (`N` terms in `2^-S`, for `1/x ≤ 2h/2^s`) and the zeros (`H/2^Q` away, `l` the
blocks). -/
structure Rng where
  lo : ℕ
  hi : ℕ
  S : ℕ
  N : ℕ
  s : ℕ
  h : ℕ
  q : ℕ
  f : ℕ
  Ev : ℕ
  Eu : ℕ
  E1 : ℚ
  E2 : ℚ
  Q : ℕ
  H : ℕ

/-- All but the zeros. -/
def rgOK (Z : FarZ) (ν : ℕ) (R : Rng) : Bool :=
  asyOK R.S R.N Z.K Z.K ν Z.c Z.d R.s R.h R.q R.f R.Ev R.Eu R.E1 R.E2 && decide (24 ≤ R.lo) && decide (2 ^ R.s ≤ 2 * R.h * R.lo) &&
  decide (0 ≤ R.E1) && decide (0 ≤ R.E2) &&
  decide ((1585 / 1000 / 2 ^ 63 + 66 / (R.lo * 2 ^ 53) : ℚ) ≤ 13 / 10 / 2 ^ 26 * (R.H / 2 ^ R.Q)) &&
  decide ((1 / 2 ^ 39 : ℚ) ≤ R.H / 2 ^ R.Q) && decide (R.E1 + 2 * R.E2 / (R.H / 2 ^ R.Q) ≤ 1 / 2 ^ 29)

/-- The zeros of the function are at least `H/2^Q` away from every binary32 of the interval. -/
def Away (Z : FarZ) (y : Bool) (ν : ℕ) (R : Rng) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → (R.lo : ℝ) ≤ |F32.val x| → |F32.val x| ≤ R.hi → ∀ m : ℤ,
    (R.H : ℝ) / 2 ^ R.Q ≤
      |(|F32.val x| + ph Z.K Z.c |F32.val x|) - (4 * m + offZ y ν) * (Real.pi / 4)|

theorem ph_rows (b : ℕ) (h1 : 129 ≤ b) (h2 : b ≤ 254) : Mathri.Sin.phRowOK Mathri.Real.piLo Mathri.Real.piHi b = true := by
  have key : ∀ i < 126, Mathri.Sin.phRowOK Mathri.Real.piLo Mathri.Real.piHi (129 + i) = true := by decide +kernel
  have := key (b - 129) (by omega)
  rwa [show 129 + (b - 129) = b by omega] at this

/-- The exponent of `|x| ≥ 24`. -/
theorem exp_ge {x : Binary32} (hx : F32.Fin32 x) (h : 24 ≤ |F32.val x|) : 129 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 := by
  have h1 := (F32.word_cmp32 hx (c := 0x40800000) (by norm_num)).1
  have h2 : F32.wordAbs32 0x40800000 = 4 := by unfold F32.wordAbs32; norm_num
  have h3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000 := fun h' => by
    have := h1 h'; rw [h2] at this; linarith only [this, h]
  omega

/-- `y = 16/x`. -/
theorem y_ok (m : Mode) {a : Binary64} {X : ℝ} (fa : Fin64 a) (va : val a = X) (h0 : 24 ≤ X) (h1 : X ≤ 2 ^ 128) :
    Fin64 (div64M m (ExecFloat.Binary.ofNatBits 0x4030000000000000) a) ∧
      |val (div64M m (ExecFloat.Binary.ofNatBits 0x4030000000000000) a) - 16 * (1 / X)| ≤ 1 / X * (42 / 2 ^ 53) := by
  obtain ⟨f16, v16⟩ := of_decodes (w := 0x4030000000000000) (q := 16) (by decide +kernel)
  have X0 : 0 < X := by linarith only [h0]
  have w0 : 0 < 1 / X := by positivity
  have w1 : 1 / X ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) h0
  have e : val (ExecFloat.Binary.ofNatBits 0x4030000000000000 : Binary64) / val a = 16 * (1 / X) := by rw [v16, va]; push_cast; ring
  obtain ⟨f, v⟩ := divM_spec m f16 fa (by rw [va]; exact X0.ne') (by
    rw [e, abs_of_pos (by positivity)]; norm_num; norm_num at w1; linarith only [w1])
  refine ⟨f, ?_⟩
  have r := rnM_err m (val (ExecFloat.Binary.ofNatBits 0x4030000000000000 : Binary64) / val a)
  rw [← v, e, abs_of_pos (by positivity : 0 < 16 * (1 / X))] at r
  have w2 : 1 / 2 ^ 128 ≤ 1 / X := one_div_le_one_div_of_le X0 h1
  have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 128 * (1 / 2 ^ 53) := by norm_num
  have := mul_le_mul_of_nonneg_right w2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
  linarith only [r, this, ‹(1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 128 * (1 / 2 ^ 53)›]

/-- The sign by the top bit of `G`. -/
theorem sign_ok {v : Binary64} (fv : Fin64 v) (G : BitVec 64) {k : ℤ} (hk : k % 2 = ((G.toNat / 2 ^ 63 : ℕ) : ℤ)) :
    let u : Binary64 := ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) ^^^ (G &&& 0x8000000000000000#64)).toNat
    Fin64 u ∧ val u = (-1) ^ k * val v := by
  intro u
  have hz : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)).toNat = ExecFloat.Binary.toNatBits v := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel v).toNatBits_lt_two_pow
  have hv : (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)).toNat : Binary64) = v := by
    rw [hz]; exact ExecFloat.Binary.ofNatBits_toNatBits v
  have hG := G.isLt
  have hb : (G &&& 0x8000000000000000#64).toNat = G.toNat / 2 ^ 63 * 2 ^ 63 := by
    rw [show (0x8000000000000000#64) = BitVec.twoPow 64 63 from rfl, BitVec.and_twoPow, BitVec.getLsbD,
      Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : G.toNat / 2 ^ 63 = 1
    · simp only [h]; rfl
    · have : G.toNat / 2 ^ 63 = 0 := by omega
      simp only [this]; rfl
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · have h0 : G &&& 0x8000000000000000#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hb, show G.toNat / 2 ^ 63 = 0 by omega]; rfl)
    have : u = v := by simp only [u, h0, BitVec.xor_zero, hv]
    rw [this, (Int.even_iff.2 h).neg_one_zpow, one_mul]; exact ⟨fv, rfl⟩
  · have h0 : G &&& 0x8000000000000000#64 = 0x8000000000000000#64 :=
      BitVec.eq_of_toNat_eq (by rw [hb, show G.toNat / 2 ^ 63 = 1 by omega]; rfl)
    have := val_xor_sign (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) (by rw [hv]; exact fv)
    rw [hv] at this
    simp only [u, h0]
    rw [(Int.odd_iff.2 h).neg_one_zpow, neg_one_mul]; exact this

/-- The argument of the sine, its distance from the zeros at least `d`: what the program gives for the sine. -/
private theorem core_sin (md : Mode) (fma : Bool) {W : FarW} {Z : FarZ} (hW : wOK W Z = true) {y : Bool} {ν : ℕ}
    {R : Rng} (hR : rgOK Z ν R = true) {X : ℝ} (h0 : (R.lo : ℝ) ≤ X)
    {yy : Binary64} (fy : Fin64 yy) (ey : |val yy - 16 * (1 / X)| ≤ 1 / X * (42 / 2 ^ 53)) {G : BitVec 64} {k : ℤ}
    (ek : |(X + Real.pi * ((offD y ν * 2 ^ 61 : ℕ) / 2 ^ 63) - Real.pi / 2 - k * Real.pi) - Real.pi * ((redF G).toInt / 2 ^ 64)| ≤
      Real.pi * (129 / 256) / 2 ^ 63) {r : ℝ} (hr : r = X + ph Z.K Z.c X + Real.pi * ((offD y ν * 2 ^ 61 : ℕ) / 2 ^ 63) - Real.pi / 2 - k * Real.pi)
    (hd : (R.H : ℝ) / 2 ^ R.Q ≤ |r|) :
    Fin64 (snV md fma W.s (rhoV md fma W.p (redF G) yy)) ∧ (R.H : ℝ) / 2 ^ R.Q / 2 ≤ |Real.sin r| ∧ 1 / 2 ^ 41 ≤ |Real.sin r| ∧
      |val (snV md fma W.s (rhoV md fma W.p (redF G) yy)) - Real.sin r| ≤ |Real.sin r| * (13 / 10 / 2 ^ 26 + 1 / 2 ^ 33) := by
  simp only [wOK, Bool.and_eq_true, decide_eq_true_eq] at hW
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, -⟩, a3⟩, a4⟩, -⟩, a6⟩, a7⟩, -⟩, a9⟩, a10⟩, a11⟩, a12⟩, -⟩, -⟩, -⟩, -⟩ := hW
  simp only [rgOK, Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨⟨⟨⟨-, b2⟩, -⟩, -⟩, -⟩, b6⟩, b7⟩, -⟩ := hR
  have hlo : (24 : ℝ) ≤ R.lo := by exact_mod_cast b2
  have X24 := hlo.trans h0
  have X0 : 0 < X := by linarith only [X24]
  have hK : (0 : ℝ) < 2 ^ Z.K := by positivity
  set w := 1 / X with hw
  have w0 : 0 < w := by positivity
  have w1 : w ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) X24
  have wl : w ≤ 1 / R.lo := one_div_le_one_div_of_le (by linarith only [hlo]) h0
  obtain ⟨p1, p2, p3⟩ := wordsOK_spec a1
  obtain ⟨r1, r2, r3⟩ := wordsOK_spec a3
  have pA : absF (fls W.p) ≤ 1 / 80 := by
    have : (80 : ℝ) * l1 Z.P ≤ 2 ^ Z.K := by exact_mod_cast a7
    refine le_of_mul_le_mul_left ?_ hK; rw [p3]; linarith only [this]
  have sA : absF (fls W.s) ≤ 4 := by
    have : (l1 Z.S : ℝ) ≤ 4 * 2 ^ Z.K := by exact_mod_cast a9
    refine le_of_mul_le_mul_left ?_ hK; rw [r3]; linarith only [this]
  have hF : |((redF G).toInt : ℝ)| ≤ 2 ^ 63 := by
    have h := redF_toInt G
    have h2 : G.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
    have : |(redF G).toInt| ≤ 2 ^ 63 := by rw [h, abs_le]; constructor <;> omega
    exact_mod_cast this
  obtain ⟨fρ, eρ, hρ⟩ := rho_err md fma fy w0.le w1 ey a4 p1 pA (F := redF G) rfl hF
  set ρ := Real.pi * ((redF G).toInt / 2 ^ 65) + 16 * w * pvF (fls W.p) ((16 * w) ^ 2)
  set φ := ph Z.K Z.c X with hφ
  have eφ : φ = 2 * (16 * w * pvF (fls W.p) ((16 * w) ^ 2)) := by
    have : pvF (fls W.p) ((16 * w) ^ 2) = ev Z.P ((16 * w) ^ 2) / 2 ^ Z.K := by rw [← p2]; field_simp
    rw [hφ, ph, odd, ← a10, ev_scal, this, show 256 * (1 / X) ^ 2 = (16 * w) ^ 2 by rw [hw]; ring]; ring
  have e1 : |r - 2 * ρ| ≤ 1584 / 1000 / 2 ^ 63 := by
    rw [show r - 2 * ρ = (X + Real.pi * ((offD y ν * 2 ^ 61 : ℕ) / 2 ^ 63) - Real.pi / 2 - k * Real.pi) -
      Real.pi * ((redF G).toInt / 2 ^ 64) by simp only [ρ]; rw [hr, eφ]; ring]
    refine ek.trans ?_
    have := Real.pi_lt_d4
    norm_num at this ⊢; linarith only [this]
  set d : ℝ := (R.H : ℝ) / 2 ^ R.Q
  have b6' := (Rat.cast_le (K := ℝ)).2 b6
  have b7' := (Rat.cast_le (K := ℝ)).2 b7
  push_cast at b6' b7'
  change _ ≤ _ * d at b6'
  change _ ≤ d at b7'
  set rc := val (rhoV md fma W.p (redF G) yy)
  set δ : ℝ := 1585 / 1000 / 2 ^ 63 + w * (66 / 2 ^ 53)
  have hδ : δ ≤ 13 / 10 / 2 ^ 26 * d := by
    refine le_trans ?_ b6'
    have : w * (66 / 2 ^ 53) ≤ 66 / ((R.lo : ℝ) * 2 ^ 53) := by
      have := mul_le_mul_of_nonneg_right wl (by positivity : (0 : ℝ) ≤ 66 / 2 ^ 53)
      refine this.trans (le_of_eq ?_); rw [div_mul_div_comm, one_mul]
    simp only [δ]; norm_num at this ⊢; linarith only [this]
  have e2 : |2 * rc - r| ≤ δ + |r| / 2 ^ 50 := by
    have h2 : |ρ| ≤ |r| / 2 + 1584 / 1000 / 2 ^ 64 := by
      have := abs_sub_abs_le_abs_sub (2 * ρ) r
      rw [abs_sub_comm (2 * ρ) r, abs_mul, abs_two] at this; linarith only [this, e1]
    have h3 := abs_sub_le (2 * rc) (2 * ρ) r
    rw [← mul_sub, abs_mul, abs_two, abs_sub_comm (2 * ρ) r] at h3
    simp only [δ]; linarith only [h2, h3, e1, eρ]
  have r8 : |r| ≤ 8 / 5 := by
    have := abs_sub_abs_le_abs_sub r (2 * ρ)
    rw [abs_mul, abs_two] at this; norm_num at e1; linarith only [this, e1, hρ]
  obtain ⟨s1, s2⟩ := sin_rel r8 hd e2 hδ (by norm_num) (by simp only [δ]; norm_num; norm_num at w1; linarith only [w1]) (by norm_num)
  have rc1 : |rc| ≤ 4 / 5 := by
    have := abs_le_of_sub eρ
    have h3 : |ρ| / 2 ^ 50 ≤ 1 / 2 ^ 50 := div_le_div_of_nonneg_right (by linarith only [hρ]) (by positivity)
    norm_num at this h3 w1 ⊢; linarith only [this, h3, hρ, w1]
  -- the sine
  obtain ⟨fs, es⟩ := sn_err md fma fρ rc1 a6 r1 sA
  change |_ - rc * pvF _ (rc ^ 2)| ≤ |rc| / _ + _ at es
  have t1 := snOK_spec a11 rc1
  have r2' : pvF (fls W.s) (rc ^ 2) = ev Z.S (rc ^ 2) / 2 ^ Z.K := by rw [← r2]; field_simp
  rw [r2'] at es
  have hE : (Z.E : ℝ) / (355687428096000 * 2 ^ Z.K) ≤ 1 / 2 ^ 34 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast a12
  set s := Real.sin r
  have s3 : d / 2 ≤ |s| := by linarith only [hd, s2]
  have rcs : |rc| ≤ |s| * (11 / 10) := by
    have h3 := abs_sub_abs_le_abs_sub (2 * rc) r
    rw [abs_mul, abs_two] at h3
    have h4 := hδ.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
    norm_num at h4 e2 ⊢; linarith only [h3, h4, e2, s2, abs_nonneg s]
  have s41 : 1 / 2 ^ 41 ≤ |s| := by norm_num at b7' ⊢; linarith only [b7', s3]
  have es' : |val (snV md fma W.s (rhoV md fma W.p (redF G) yy)) - s| ≤ |s| * (13 / 10 / 2 ^ 26 + 1 / 2 ^ 33) := by
    have h3 := abs_sub_le (val (snV md fma W.s (rhoV md fma W.p (redF G) yy))) (rc * (ev Z.S (rc ^ 2) / 2 ^ Z.K)) (Real.sin (2 * rc))
    have h4 := abs_sub_le (val (snV md fma W.s (rhoV md fma W.p (redF G) yy))) (Real.sin (2 * rc)) s
    have h5 := mul_le_mul_of_nonneg_left (add_le_add hE (le_refl ((1 : ℝ) / 2 ^ 42))) (abs_nonneg rc)
    have h6 : (1 : ℝ) / 2 ^ 198 ≤ 1 / 2 ^ 41 * (1 / 2 ^ 60) := by norm_num
    norm_num at h3 h4 h5 h6 s1 s41 t1 es ⊢
    linarith only [h3, h4, h5, h6, s1, s41, t1, es, rcs, abs_nonneg s]
  exact ⟨fs, s3, s41, es'⟩

/-- The amplitude. -/
private theorem core_amp (md : Mode) (fma : Bool) {W : FarW} {Z : FarZ} (hW : wOK W Z = true)
    {X : ℝ} (X24 : 24 ≤ X) (X128 : X ≤ 2 ^ 130) {yy : Binary64} (fy : Fin64 yy) (ey : |val yy - 16 * (1 / X)| ≤ 1 / X * (42 / 2 ^ 53)) :
    Fin64 (amV md fma W.b yy) ∧ |ev Z.d ((1 / X) ^ 2) / 2 ^ Z.K - 1| ≤ 1 / 100 ∧
      |val (amV md fma W.b yy) - √(1 / X) * (√(2 / Real.pi) * (ev Z.d ((1 / X) ^ 2) / 2 ^ Z.K))| ≤ √(1 / X) / 2 ^ 43 := by
  simp only [wOK, Bool.and_eq_true, decide_eq_true_eq] at hW
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, a2⟩, -⟩, -⟩, a5⟩, -⟩, -⟩, a8⟩, -⟩, -⟩, -⟩, -⟩, a13⟩, a14⟩, a15⟩, -⟩ := hW
  have X0 : 0 < X := by linarith only [X24]
  have hK : (0 : ℝ) < 2 ^ Z.K := by positivity
  set w := 1 / X with hw
  have w0 : 0 < w := by positivity
  have w1 : w ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) X24
  have wm : 1 / 2 ^ 130 ≤ w := one_div_le_one_div_of_le X0 X128
  obtain ⟨q1, q2, q3⟩ := wordsOK_spec a2
  have bA : absF (fls W.b) ≤ 1 / 2 := by
    have : (2 : ℝ) * l1 Z.B ≤ 2 ^ Z.K := by exact_mod_cast a8
    refine le_of_mul_le_mul_left ?_ hK; rw [q3]; linarith only [this]
  obtain ⟨c1, c2⟩ := amp_ok a13 a14 a15 w0.le w1
  obtain ⟨fm, em⟩ := am_err md fma fy wm w1 ey a5 q1 bA
  have q2' : pvF (fls W.b) ((16 * w) ^ 2) = ev Z.B ((16 * w) ^ 2) / 2 ^ Z.K := by rw [← q2]; field_simp
  rw [q2'] at em
  set β := ev Z.d (w ^ 2) / 2 ^ Z.K
  set κ := √(2 / Real.pi)
  have R0 : 0 < √w := Real.sqrt_pos.2 w0
  have em' : |val (amV md fma W.b yy) - √w * (κ * β)| ≤ √w / 2 ^ 43 := by
    have h3 := abs_sub_le (val (amV md fma W.b yy)) (√w * (4 * (ev Z.B ((16 * w) ^ 2) / 2 ^ Z.K))) (√w * (κ * β))
    rw [← mul_sub, abs_mul, abs_of_pos R0] at h3
    have := mul_le_mul_of_nonneg_left c2 R0.le
    norm_num at h3 this em ⊢; linarith only [h3, this, em]
  exact ⟨fm, c1, em'⟩

/-- The function in terms of the sine `s`, up to the sign of the period. -/
private theorem core_fun {Z : FarZ} {y : Bool} {ν : ℕ} (hν : ν ≤ 1)
    {R : Rng} (hR : rgOK Z ν R = true) {X : ℝ} (h0 : (R.lo : ℝ) ≤ X) {k : ℤ} {s : ℝ}
    (g1 : (if y then Real.sin (X + ph Z.K Z.c X - (2 * ν + 1) * Real.pi / 4) else Real.cos (X + ph Z.K Z.c X - (2 * ν + 1) * Real.pi / 4)) =
      (-1) ^ k * s) (s3 : (R.H : ℝ) / 2 ^ R.Q / 2 ≤ |s|) :
    |(-1 : ℝ) ^ k * fR y ν X - √(2 / Real.pi) * √(1 / X) * (ev Z.d ((1 / X) ^ 2) / 2 ^ Z.K * s)| ≤
      √(2 / Real.pi) * √(1 / X) * (R.E1 * |s| + 2 * R.E2 / ((R.H : ℝ) / 2 ^ R.Q) * |s|) := by
  simp only [rgOK, Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, -⟩, b5⟩, -⟩, b7⟩, -⟩ := hR
  have hlo : (24 : ℝ) ≤ R.lo := by exact_mod_cast b2
  have X24 := hlo.trans h0
  have X0 : 0 < X := by linarith only [X24]
  set w := 1 / X with hw
  have w0 : 0 < w := by positivity
  have wl : w ≤ 1 / R.lo := one_div_le_one_div_of_le (by linarith only [hlo]) h0
  set d : ℝ := (R.H : ℝ) / 2 ^ R.Q
  have b7' := (Rat.cast_le (K := ℝ)).2 b7
  push_cast at b7'
  change _ ≤ d at b7'
  set β := ev Z.d (w ^ 2) / 2 ^ Z.K
  set κ := √(2 / Real.pi)
  have R0 : 0 < √w := Real.sqrt_pos.2 w0
  have hxh : 1 / X ≤ 2 * R.h / 2 ^ R.s := by
    refine wl.trans ?_
    rw [div_le_div_iff₀ (by linarith only [hlo]) (by positivity), one_mul]; exact_mod_cast b3
  obtain ⟨j1, j2⟩ := asyOK_spec b1 hν X0 hxh
  have hAm : √(2 / (Real.pi * X)) = κ * √w := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; rw [hw]; field_simp
  rw [hAm] at j1 j2
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) b7'
  have E20 : (0 : ℝ) ≤ R.E2 := by exact_mod_cast b5
  have hE2 : (R.E2 : ℝ) ≤ 2 * R.E2 / d * |s| := by
    have := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ 2 * (R.E2 : ℝ) / d)
    refine le_trans (le_of_eq ?_) this; field_simp
  have ksign : ∀ u : ℝ, |(-1 : ℝ) ^ k * u| = |u| := fun u => by rw [abs_mul, abs_neg_one_zpow, one_mul]
  have j3 : |fR y ν X - κ * √w * (β * ((-1) ^ k * s))| ≤ κ * √w * (R.E1 * |s| + 2 * R.E2 / d * |s|) := by
    have : |fR y ν X - κ * √w * (β * ((-1) ^ k * s))| ≤ κ * √w * (R.E1 * |s| + R.E2) := by
      cases y with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at g1
        rw [g1, ksign] at j1; exact j1
      | true =>
        simp only [ite_true] at g1
        rw [g1, ksign] at j2; exact j2
    refine this.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hE2) (by positivity))
  have kk : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by
    rw [← mul_zpow]; norm_num
  set F' := (-1 : ℝ) ^ k * fR y ν X with hF'
  have j4 : |F' - κ * √w * (β * s)| ≤ κ * √w * (R.E1 * |s| + 2 * R.E2 / d * |s|) := by
    rw [← ksign] at j3
    refine le_trans (le_of_eq ?_) j3
    congr 1; rw [hF']; linear_combination (κ * √w * β * s) * kk
  exact j4

/-- **The far path** from the word `G` of the reduction: `X` minus the zero of the leading term, modulo `π`, and the parity. -/
theorem far_core (md : Mode) (fma : Bool) {W : FarW} {Z : FarZ} (hW : wOK W Z = true) {y : Bool} {ν : ℕ} (hν : ν ≤ 1)
    {R : Rng} (hR : rgOK Z ν R = true) {X : ℝ} (h0 : (R.lo : ℝ) ≤ X) (X128 : X ≤ 2 ^ 130)
    (hA : ∀ m : ℤ, (R.H : ℝ) / 2 ^ R.Q ≤ |(X + ph Z.K Z.c X) - (4 * m + offZ y ν) * (Real.pi / 4)|)
    {yy : Binary64} (fy : Fin64 yy) (ey : |val yy - 16 * (1 / X)| ≤ 1 / X * (42 / 2 ^ 53)) {G : BitVec 64} {k : ℤ}
    (hk : k % 2 = ((G.toNat / 2 ^ 63 : ℕ) : ℤ))
    (ek : |(X + Real.pi * ((offD y ν * 2 ^ 61 : ℕ) / 2 ^ 63) - Real.pi / 2 - k * Real.pi) - Real.pi * ((redF G).toInt / 2 ^ 64)| ≤
      Real.pi * (129 / 256) / 2 ^ 63) :
    let v : Binary64 := ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (farW md fma W G yy))) ^^^ (G &&& 0x8000000000000000#64)).toNat
    Fin64 v ∧ |val v - fR y ν X| ≤ 147 / 100 / 2 ^ 26 * |fR y ν X| ∧ |fR y ν X| ≤ 1 := by
  have hR' := hR
  simp only [rgOK, Bool.and_eq_true, decide_eq_true_eq] at hR'
  obtain ⟨⟨⟨⟨⟨⟨⟨-, b2⟩, -⟩, b4⟩, b5⟩, -⟩, -⟩, b8⟩ := hR'
  have hlo : (24 : ℝ) ≤ R.lo := by exact_mod_cast b2
  have X24 := hlo.trans h0
  have X0 : 0 < X := by linarith only [X24]
  intro v
  set w := 1 / X with hw
  have w0 : 0 < w := by positivity
  have w1 : w ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) X24
  have wm : 1 / 2 ^ 130 ≤ w := one_div_le_one_div_of_le X0 X128
  set r := X + ph Z.K Z.c X + Real.pi * ((offD y ν * 2 ^ 61 : ℕ) / 2 ^ 63) - Real.pi / 2 - k * Real.pi with hr
  obtain ⟨g1, m, g2⟩ := ang (y := y) hν hr
  have hd : (R.H : ℝ) / 2 ^ R.Q ≤ |r| := by rw [g2]; exact hA m
  obtain ⟨fs, s3, s41, es'⟩ := core_sin md fma hW hR h0 fy ey ek hr hd
  obtain ⟨fm, c1, em'⟩ := core_amp md fma hW X24 X128 fy ey
  have j4 := core_fun hν hR h0 g1 s3
  have b8' := (Rat.cast_le (K := ℝ)).2 b8
  push_cast at b8'
  have E20 : (0 : ℝ) ≤ R.E2 := by exact_mod_cast b5
  rw [← hw] at c1 em' j4
  set s := Real.sin r
  set d : ℝ := (R.H : ℝ) / 2 ^ R.Q
  set β := ev Z.d (w ^ 2) / 2 ^ Z.K
  set κ := √(2 / Real.pi)
  have R0 : 0 < √w := Real.sqrt_pos.2 w0
  have ksign : ∀ u : ℝ, |(-1 : ℝ) ^ k * u| = |u| := fun u => by rw [abs_mul, abs_neg_one_zpow, one_mul]
  have kk : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by
    rw [← mul_zpow]; norm_num
  set F' := (-1 : ℝ) ^ k * fR y ν X with hF'
  -- the sizes
  have κ1 : κ ≤ 1 := by
    rw [show (1 : ℝ) = √1 by simp]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_one Real.pi_pos]; linarith only [Real.pi_gt_three]
  have κ0 := kz_spec.2
  have h4 : √w ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = √(1 / 16) by rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (w1.trans (by norm_num))
  have κR : κ * √w ≤ 1 / 4 := by
    have := mul_le_mul κ1 h4 R0.le zero_le_one; linarith only [this]
  have β1 : |β| ≤ 101 / 100 := by have := abs_le_of_sub c1; rw [abs_one] at this; linarith only [this]
  have s0 : |s| ≤ 1 := Real.abs_sin_le_one r
  have κR0 : 0 < κ * √w := mul_pos (by linarith only [κ0]) R0
  have b1 : |√w * (κ * β)| ≤ 1 / 4 * (101 / 100) := by
    rw [show √w * (κ * β) = κ * √w * β by ring, abs_mul, abs_of_pos κR0]
    exact mul_le_mul κR β1 (abs_nonneg _) (by norm_num)
  have am1 : |val (amV md fma W.b yy)| ≤ 1 := by
    have h3 := abs_le_of_sub em'
    norm_num at h3 b1 ⊢; linarith only [h3, h4, b1]
  have sn1 : |val (snV md fma W.s (rhoV md fma W.p (redF G) yy))| ≤ 2 := by
    have h3 := abs_le_of_sub es'
    norm_num at h3 ⊢; linarith only [h3, s0]
  obtain ⟨fV, vV⟩ := mulM_spec md fm fs (by rw [abs_mul]; exact (mul_le_mul am1 sn1 (abs_nonneg _) zero_le_one).trans (by norm_num))
  have eV := rnM_err md (val (amV md fma W.b yy) * val (snV md fma W.s (rhoV md fma W.p (redF G) yy)))
  rw [← vV] at eV
  have R1 : 1 / 2 ^ 65 ≤ √w := by
    rw [show (1 : ℝ) / 2 ^ 65 = √(1 / 2 ^ 130) by
      rw [show (1 : ℝ) / 2 ^ 130 = (1 / 2 ^ 65) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt wm
  have fin := far_comb R0 κ0 c1 em' es' s41 R1 eV j4 b8'
  obtain ⟨u1, u2⟩ := sign_ok fV G hk
  set V := val (mul64M md (amV md fma W.b yy) (snV md fma W.s (rhoV md fma W.p (redF G) yy)))
  change Fin64 v at u1
  change val v = (-1) ^ k * V at u2
  have back : ∀ u : ℝ, |u - fR y ν X| = |(-1) ^ k * u - F'| := fun u => by rw [hF', ← mul_sub, ksign]
  refine ⟨u1, ?_, ?_⟩
  · rw [back, u2, ← mul_assoc, kk, one_mul]
    refine fin.trans (le_of_eq ?_)
    rw [hF', ksign]
  · rw [← ksign]
    change |F'| ≤ 1
    have h3 := abs_le_of_sub j4
    have h5 : κ * √w * (R.E1 * |s| + 2 * R.E2 / d * |s|) ≤ 1 / 4 * (1 / 2 ^ 29 * 1) := by
      rw [← add_mul]
      have E10 : (0 : ℝ) ≤ R.E1 := by exact_mod_cast b4
      exact mul_le_mul κR (mul_le_mul b8' s0 (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)
    have h6 : |κ * √w * (β * s)| ≤ 1 / 4 * (101 / 100 * 1) := by
      rw [abs_mul, abs_of_pos κR0, abs_mul]
      exact mul_le_mul κR (mul_le_mul β1 s0 (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
    norm_num at h5; linarith only [h3, h5, h6]

/-- **The program for `x ≥ 24`.** -/
theorem far_spec (md : Mode) (fma : Bool) {W : FarW} {Z : FarZ} (hW : wOK W Z = true) {y : Bool} {ν : ℕ} (hν : ν ≤ 1)
    (hD : W.D.toNat = offD y ν * 2 ^ 61) {R : Rng} (hR : rgOK Z ν R = true) (hA : Away Z y ν R) {x : Binary32} (hx : F32.Fin32 x)
    {X : ℝ} (hX : X = |F32.val x|) (h0 : (R.lo : ℝ) ≤ X) (h1 : X ≤ R.hi) {a : Binary64} (fa : Fin64 a) (va : val a = X) :
    let v := farV md fma (Mathri.Sin.phHI Mathri.Real.piLo 129) (Mathri.Sin.phMID Mathri.Real.piLo 129) W
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) a
    Fin64 v ∧ |val v - fR y ν X| ≤ 3 / 2 / 2 ^ 26 * |fR y ν X| ∧ |fR y ν X| ≤ 1 := by
  have hR' := hR
  simp only [rgOK, Bool.and_eq_true, decide_eq_true_eq] at hR'
  have hlo : (24 : ℝ) ≤ R.lo := by exact_mod_cast hR'.1.1.1.1.1.1.2
  have X24 := hlo.trans h0
  have X128 : X ≤ 2 ^ 128 := by
    have := F32.abs_val_lt x hx
    rw [show (128 : ℤ) = ((128 : ℕ) : ℤ) from rfl, zpow_natCast, ← hX] at this; exact this.le
  obtain ⟨fy, ey⟩ := y_ok md fa va X24 X128
  obtain ⟨k, hk, ek⟩ := Mathri.Special.BesselJ.F32.red_spec Mathri.Real.piLo_lt Mathri.Real.lt_piHi ph_rows W.D x hx (exp_ge hx (hX ▸ X24))
    (by norm_num)
  rw [← hX, hD] at ek
  have fin := far_core md fma hW hν hR h0 (X128.trans (by norm_num)) (fun m => by
    have := hA x hx (hX ▸ h0) (hX ▸ h1) m; rwa [← hX] at this) fy ey hk ek
  exact ⟨fin.1, fin.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), fin.2.2⟩

end Mathri.Special.BesselJ.F32
