/-
The faithful `hypot` (`p0`) with FMA, the arguments in any order, on `|x|, |y| < 2^499` and
`2^-900 ≤ x² + y² < 2^1000` (`gateF`); elsewhere the program of `hypot_cr` without its fast path, cold.

    y2 = y·y, r = fma(x, x, y2), th = √r
    d  = (y² - y2) - (th² - r)            one FMA each
    w  = ofBits(0x5fd6ec85e0000000 - bits(r)/2)      the seed of `Mathri.Rsqrt.Seed` halved: 1/(2√r) to 4%
    th + d·w                              one FMA

`S - th² = (x² + y2 - r) + d` for `S = x² + y²`. The first part, the rounding of `r`, is left out: it moves
`h = √S` by at most `0.354` ulp. `d` moves it by at most `1.6` ulp, of which the slope `w` misses 4%. So
`th + d·w` is within `0.45` ulp of `h`, and rounds to within one (`Mathri.F64.faithful`).
-/
module

public import Mathri.Hypot.F64.Gate
import Mathri.Rsqrt.F64.CR.FastSpec
import Mathri.Rsqrt.F64.P43.Core
import Mathri.F64.Tight
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Rsqrt.F64 (fRange fRange_spec)

set_option exponentiation.threshold 2000

/-- `r = RN(x² + RN(y²))`. -/
def qR (x y : Binary64) : Binary64 := ExecFloat.Binary.fma x x (y * y)
/-- `th = RN(√r)`. -/
def qTh (x y : Binary64) : Binary64 := ExecFloat.Binary.sqrt (qR x y)
/-- `d = (y² - y2) - (th² - r)`. -/
def qD (x y : Binary64) : Binary64 :=
  ExecFloat.Binary.fma y y (-(y * y)) - ExecFloat.Binary.fma (qTh x y) (qTh x y) (-qR x y)
/-- The seed halved. -/
def qW (r : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (0x5fd6ec85e0000000#64 - (bits64 r >>> 1)).toNat
/-- The result. -/
def qK (x y : Binary64) : Binary64 := ExecFloat.Binary.fma (qD x y) (qW (qR x y)) (qTh x y)

/-- The kernel past the test of the arguments. -/
def p0QBodyIR : Exp [.f64, .f64] .f64 :=
  -- y2: [y2, y, x]
  .note (.rem "hypot within 1 ulp: r ~ x^2 + y^2, th = sqrt(r) and a correction.") <|
  .let_ "y2" (.mul64 (v# 0) (v# 0))
  -- r: [r, y2, y, x]
  (.let_ "r" (.fma64 (v# 2) (v# 2) (v# 0))
  (.note (.rem "Fast path for 2^-900 <= r < 2^1000 (one comparison of words).") <|
   .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word 0x07b0000000000000#64))
      (.word 0x76c0000000000000#64)) true)
    -- th: [th, r, y2, y, x]
    (.let_ "th" (.sqrt64 (v# 0))
    -- d: [d, th, r, y2, y, x]
    (.let_ "d" (.note (.rem "d ~ x^2 + y^2 - th^2; the result is th + d*w, w ~ 1/(2 sqrt r) by a bit trick.") <|
        .sub64 (.fma64 (v# 3) (v# 3) (.neg64 (v# 2))) (.fma64 (v# 0) (v# 0) (.neg64 (v# 1))))
      (.fma64 (v# 0) (.ofBits64 (.isub (.word 0x5fd6ec85e0000000#64) (.shr (.bits64 (v# 2)) 1)))
        (v# 1))))
    (crSlowCall false (v# 3) (v# 2))))

/-- The program. -/
def p0QFn (name : String) : Fn2D := ⟨name, gateBodyIR false p0QBodyIR⟩

private theorem p0QBody_eval (x y : Binary64) :
    p0QBodyIR.eval (.cons y (.cons x .nil)) =
      if fRange (qR x y) then qK x y else hypotCR false x y := by
  unfold Exp.eval p0QBodyIR
  simp only [Exp.evalP, Env.get, crSlowCall_eval, decide_eq_true_eq]
  rfl

theorem p0QFn_run (name : String) (x y : Binary64) :
    (p0QFn name).run x y = gateF (fun x y => fRange (qR x y)) qK (hypotCR false) x y := by
  have e : (p0QFn name).body = gateBodyIR false p0QBodyIR := rfl
  rw [Fn2D.run, e]
  exact gateBodyIR_eval false p0QBody_eval x y

/-! ## On reals -/

/-- **`th + d·w` near `h`**: `H` the ulp of `h`, `z = A + q`, everything in units of `h·H`. -/
private theorem p0_real {A B q r T d w h H : ℝ} (hH : 0 < H) (hh : 0 < h) (hS : h * h = A + B)
    (hq : |B - q| ≤ h * H) (hr : |A + q - r| ≤ 7072 / 10000 * (h * H))
    (hT2 : |r - T * T| ≤ 201 / 100 * (h * H)) (hd : |d - ((B - q) + (r - T * T))| ≤ 1 / 100 * (h * H))
    (hTh : |T - h| ≤ h / 1000) (hw : |w * (h + T) - 1| ≤ 4 / 100) :
    |T + d * w - h| ≤ H / 2 := by
  have hhH : 0 < h * H := mul_pos hh hH
  obtain ⟨t1, t2⟩ := abs_le.1 hTh
  have hV : 199 / 100 * h ≤ h + T := by linarith only [t1, hh]
  have hV0 : 0 < h + T := by linarith only [hV, hh]
  set D := (B - q) + (r - T * T)
  have hD : |D| ≤ 302 / 100 * (h * H) := (abs_add_le _ _).trans (by linarith only [hq, hT2, hhH])
  have e : (T + d * w - h) * (h + T) = -(A + q - r) + D * (w * (h + T) - 1) +
      (d - D) * (w * (h + T)) := by
    have : (T + d * w - h) * (h + T) = T * T - h * h + d * (w * (h + T)) := by ring
    rw [this, hS]; ring
  have hw2 : |w * (h + T)| ≤ 2 := by
    have := abs_le.1 hw
    rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have b1 := pm hD hw
  have b2 := pm hd hw2
  have key : |T + d * w - h| * (h + T) ≤ 86 / 100 * (h * H) := by
    rw [show |T + d * w - h| * (h + T) = |(T + d * w - h) * (h + T)| by
      rw [abs_mul, abs_of_pos hV0], e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    linarith only [hr, b1, b2, hhH]
  have k2 := mul_le_mul_of_nonneg_left hV (abs_nonneg (T + d * w - h))
  refine le_of_mul_le_mul_right ?_ hh
  linarith only [key, k2, hhH]

/-- `r` and `y2` against `S`, `H = 2^c` the ulp of `h = √S`: in units of `h·H`. -/
private theorem p0_sum {A B q r h : ℝ} {c : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 < h)
    (hS : h * h = A + B) (h1 : 2 ^ 52 * (2 : ℝ) ^ c ≤ h) (h2 : h < 2 ^ 53 * (2 : ℝ) ^ c)
    (hc2 : -510 ≤ c) (hq : q = Model.roundAt fmt B) (hr : r = Model.roundAt fmt (A + q)) :
    |B - q| ≤ h * 2 ^ c ∧ |A + q - r| ≤ 7072 / 10000 * (h * 2 ^ c) := by
  have hH := two_zpow_pos c
  have P : ∀ n : ℕ, (2 : ℝ) ^ (2 * c + n) = 2 ^ n * (2 ^ c * 2 ^ c) := fun n => by
    rw [zpow_add₀ (by norm_num), two_mul, zpow_add₀ (by norm_num), zpow_natCast]; ring
  have p106 := P 106
  have p105 := P 105
  have p52 := P 52
  have p51 := P 51
  set H : ℝ := 2 ^ c
  have hHH : 0 < H * H := mul_pos hH hH
  have hhH : 0 < h * H := mul_pos hh hH
  have a1 := mul_le_mul_of_nonneg_right h1 hH.le
  have s2 : A + B < 2 ^ 106 * (H * H) := by
    rw [← hS]
    have := mul_lt_mul'' h2 h2 hh.le hh.le
    linarith only [this]
  have s1 : 2 ^ 104 * (H * H) ≤ A + B := by
    rw [← hS]
    have := mul_le_mul h1 h1 (by positivity) hh.le
    linarith only [this]
  have hB2 : |B| ≤ 2 ^ (2 * c + (106 : ℕ)) := by
    rw [abs_of_nonneg hB, p106]; linarith only [s2, hA]
  have q1 := rn_half (2 * c + (106 : ℕ)) (by push_cast; omega) hB2
  rw [← hq, show 2 * c + ((106 : ℕ) : ℤ) - 54 = 2 * c + (52 : ℕ) by push_cast; ring, p52,
    abs_sub_comm] at q1
  have hq0 : 0 ≤ q := hq ▸ rn_ge onGrid_zero hB
  refine ⟨q1.trans (by linarith only [a1]), ?_⟩
  have q1' := abs_le.1 q1
  have hz0 : 0 ≤ A + q := add_nonneg hA hq0
  rw [abs_sub_comm, hr]
  -- below `2^105·H²`
  rcases le_or_gt (A + q) (2 ^ 105 * (H * H)) with hz | hz
  · have := rn_half (z := A + q) (2 * c + (105 : ℕ)) (by push_cast; omega)
      (by rw [abs_of_nonneg hz0, p105]; exact hz)
    rw [show 2 * c + ((105 : ℕ) : ℤ) - 54 = 2 * c + (51 : ℕ) by push_cast; ring, p51] at this
    linarith only [this, a1, hhH]
  -- above: an error of `2^52·H²`, and `h` above `√2·2^52·H`
  have big : |Model.roundAt fmt (A + q) - (A + q)| ≤ 2 ^ 52 * (H * H) := by
    rcases le_or_gt (A + q) (2 ^ 106 * (H * H)) with hz' | hz'
    · have := rn_half (z := A + q) (2 * c + (106 : ℕ)) (by push_cast; omega)
        (by rw [abs_of_nonneg hz0, p106]; exact hz')
      rwa [show 2 * c + ((106 : ℕ) : ℤ) - 54 = 2 * c + (52 : ℕ) by push_cast; ring, p52] at this
    · have g : OnGrid ((2 : ℝ) ^ (2 * c + (106 : ℕ))) :=
        ⟨1, 2 * c + (106 : ℕ), by norm_num, by norm_num, by push_cast; omega⟩
      have := round_nearest g (A + q)
      rw [p106] at this
      refine this.trans ?_
      rw [abs_le]; constructor <;> linarith only [hz', s2, q1'.1, q1'.2]
  refine big.trans ?_
  have h3 : (2 : ℝ) ^ 52 * H ≤ 7072 / 10000 * h := by
    by_contra hcc
    have hcc := not_le.1 hcc
    have := mul_lt_mul'' hcc hcc (by positivity) (by positivity)
    have e : 7072 / 10000 * h * (7072 / 10000 * h) = 7072 / 10000 * (7072 / 10000) * (h * h) := by ring
    rw [e, hS] at this
    linarith only [this, hz, q1'.1, q1'.2, hHH]
  have := mul_le_mul_of_nonneg_right h3 hH.le
  linarith only [this]

/-- One off the exponent field halves. -/
private theorem half_word {N : ℕ} (h1 : 2 * 2 ^ 52 ≤ N) (h2 : N < 2047 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits (N - 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits N : Binary64) =
        2 * val (ExecFloat.Binary.ofNatBits (N - 2 ^ 52) : Binary64) := by
  obtain ⟨E, hE⟩ : ∃ E, E = N / 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = N % 2 ^ 52 := ⟨_, rfl⟩
  have n1 : N = E * 2 ^ 52 + F := by omega
  have n2 : N - 2 ^ 52 = (E - 1) * 2 ^ 52 + F := by omega
  obtain ⟨-, v1⟩ := val_ofNatBits_normal false E F (by omega) (by omega) (by omega)
  obtain ⟨f2, v2⟩ := val_ofNatBits_normal false (E - 1) F (by omega) (by omega) (by omega)
  simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at v1 f2 v2
  rw [n2, n1, v1, v2]
  refine ⟨f2, ?_⟩
  rw [show ((E - 1 : ℕ) : ℤ) - 1075 = ((E : ℤ) - 1075) - 1 by omega, zpow_sub_one₀ (by norm_num)]
  ring

/-- The seed halved: `w·2√r` within 4% of `1`. -/
private theorem qW_spec {r : Binary64} (h : fRange r) :
    Fin64 (qW r) ∧ 0 < val (qW r) ∧ |val (qW r) * (2 * Real.sqrt (val r)) - 1| ≤ 39 / 1000 := by
  obtain ⟨fr, r1, r2⟩ := fRange_spec h
  have hr0 : 0 < val r := (two_zpow_pos _).trans_le r1
  obtain ⟨-, w2, w3⟩ := pos_word fr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans r1)
  have hE := (wordAbs_bounds (ExecFloat.Binary.toNatBits r))
  rw [← w3] at hE
  have hE1 : 23 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits r := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (r1.trans_lt hE.2)
    omega
  have hE2 : ExecFloat.Binary.toNatBits r < 0x7ff0000000000000 := by
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hE.1.trans r2)
    omega
  obtain ⟨-, s1, s2, s3⟩ := Mathri.Rsqrt.F64.P43.seed_vals _ hE1 hE2
  rw [← w3] at s1 s2
  have hW : qW r =
      ExecFloat.Binary.ofNatBits (0x5fe6ec85e0000000 - ExecFloat.Binary.toNatBits r / 2 - 2 ^ 52) := by
    refine congrArg ExecFloat.Binary.ofNatBits ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, bits64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (toNatBits_lt64 r), Nat.shiftRight_eq_div_pow,
      show (0x5fd6ec85e0000000#64).toNat = 0x5fd6ec85e0000000 from rfl]
    omega
  obtain ⟨f, v⟩ := half_word (N := 0x5fe6ec85e0000000 - ExecFloat.Binary.toNatBits r / 2) (by omega)
    (by omega)
  rw [← hW] at f v
  rw [v] at s1 s2 s3
  have hw0 : 0 < val (qW r) := by linarith only [s3]
  refine ⟨f, hw0, ?_⟩
  have ha0 : 0 < Real.sqrt (val r) := Real.sqrt_pos.2 hr0
  have haa : Real.sqrt (val r) * Real.sqrt (val r) = val r := Real.mul_self_sqrt hr0.le
  set a := Real.sqrt (val r)
  set t := val (qW r) * (2 * a) with ht
  have ht0 : 0 < t := mul_pos hw0 (by linarith only [ha0])
  have htt : t * t = val r * (2 * val (qW r)) ^ 2 := by rw [ht, ← haa]; ring
  rw [← htt] at s1 s2
  rw [abs_le]
  constructor
  · by_contra hc
    have hc : t < 961 / 1000 := by linarith only [not_le.1 hc]
    have := mul_lt_mul'' hc hc ht0.le ht0.le
    norm_num at this; linarith only [this, s1]
  · by_contra hc
    have hc : 1039 / 1000 < t := by linarith only [not_le.1 hc]
    have := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
    norm_num at this; linarith only [this, s2]

/-- The rounding of the root, on reals: `s = √r`, `T` its rounding, `H` the ulp of `h`. -/
private theorem p0_root {S r s T h H e : ℝ} (hH : 0 < H) (hh : 0 < h) (hhS : h * h = S) (hs0 : 0 ≤ s)
    (hs : s * s = r) (h1 : 2 ^ 52 * H ≤ h) (h2 : h < 2 ^ 53 * H) (hrS : |r - S| ≤ 171 / 100 * (h * H))
    (he : e ≤ 1 / 2 ^ 20 * H) (hT : |T - s| ≤ 1 / 2 ^ 53 * s + e) :
    |T - s| ≤ 1001 / 1000 * H ∧ |h - s| ≤ 171 / 100 * H ∧ |r - T * T| ≤ 201 / 100 * (h * H) := by
  have hhH : 0 < h * H := mul_pos hh hH
  have k1 : |h - s| ≤ 171 / 100 * H := by
    refine le_of_mul_le_mul_right ?_ hh
    have e1 : |h - s| * (h + s) = |r - S| := by
      rw [← hs, ← hhS, abs_sub_comm (s * s), show h * h - s * s = (h - s) * (h + s) by ring, abs_mul,
        abs_of_nonneg (by linarith only [hh, hs0] : 0 ≤ h + s)]
    have := mul_nonneg (abs_nonneg (h - s)) hs0
    linarith only [e1, this, hrS]
  have k1' := abs_le.1 k1
  have k2 : |T - s| ≤ 1001 / 1000 * H := by linarith only [hT, he, k1'.1, h2, hH]
  refine ⟨k2, k1, ?_⟩
  have k2' := abs_le.1 k2
  have e2 : r - T * T = -(T - s) * (s + T) := by rw [← hs]; ring
  have k3 : |s + T| ≤ 2001 / 1000 * h := by
    rw [abs_le]; constructor <;> linarith only [k1'.1, k1'.2, k2'.1, k2'.2, h1, hH, hs0, hh]
  rw [e2]
  have := pm (a := -(T - s)) (A := 1001 / 1000 * H) (by rwa [abs_neg]) k3
  linarith only [this, hhH]

/-- The roundings of `d`, on reals. -/
private theorem p0_d {a b g ρ d t e : ℝ} (ht : 0 < t) (he : e ≤ 1 / 1000 * t)
    (ha : |a| ≤ t) (hb : |b| ≤ 201 / 100 * t) (h1 : |g - a| ≤ 1 / 2 ^ 53 * |a| + e)
    (h2 : |ρ - -b| ≤ 1 / 2 ^ 53 * |-b| + e) (h3 : |d - (g - ρ)| ≤ 1 / 2 ^ 53 * |g - ρ| + e) :
    |d - (a + b)| ≤ 1 / 100 * t := by
  rw [abs_neg] at h2
  have b1 : |g - ρ| ≤ 4 * t := by
    have e1 : g - ρ = (g - a) + -(ρ - -b) + (a + b) := by ring
    rw [e1]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    have := abs_add_le a b
    linarith only [this, h1, h2, ha, hb, he, ht]
  have e2 : d - (a + b) = (d - (g - ρ)) + (g - a) + -(ρ - -b) := by ring
  rw [e2]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg]
  linarith only [h1, h2, h3, b1, ha, hb, he, ht]

/-- The operands of a finite `r`. -/
private theorem qR_fin {x y : Binary64} (fr : Fin64 (qR x y)) : Fin64 x ∧ Fin64 y ∧ Fin64 (y * y) := by
  have fr' := fr
  unfold qR Fin64 ExecFloat.Binary.isFinite at fr'
  rw [ExecFloat.Binary.toModel_fma] at fr'
  have h1 := Model.isFinite_of_isFinite_fma fmt_ieee fr'
  have h2 := h1.2.2
  rw [ExecFloat.Binary.toModel_hMul] at h2
  exact ⟨h1.1, (Model.isFinite_of_isFinite_mul fmt_ieee h2).1, h1.2.2⟩

/-- The size of the norm `h`, from that of the computed sum `r`. -/
private theorem p0_range {A B q r h : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : h = Real.sqrt (A + B))
    (vq : q = Model.roundAt fmt B) (vr : r = Model.roundAt fmt (A + q))
    (r1 : (2 : ℝ) ^ (-900 : ℤ) ≤ r) (r2 : r ≤ 2 ^ (1000 : ℤ)) :
    0 < h ∧ h * h = A + B ∧ (2 : ℝ) ^ (-451 : ℤ) ≤ h ∧ h ≤ 2 ^ (501 : ℤ) := by
  have hR0 : 0 < r := (two_zpow_pos _).trans_le r1
  have q0 : 0 ≤ q := vq ▸ rn_ge onGrid_zero hB
  have hη0 : 0 < η := two_zpow_pos _
  have hηr : η * 2 ^ 170 ≤ 2 ^ (-900 : ℤ) := by norm_num [η]
  -- `S` is of the size of `r`
  have e1 := roundAt_err (B)
  have e2 := roundAt_err (A + q)
  rw [← vq, abs_of_nonneg hB, u_val] at e1
  rw [← vr, abs_of_nonneg (add_nonneg hA q0), u_val] at e2
  have hS1 : r ≤ 2 * (A + B) := by
    have e1' := (abs_le.1 e1).2
    have e2' := (abs_le.1 e2).2
    generalize (2 : ℝ) ^ (-900 : ℤ) = q at r1 hηr
    generalize η = e at *
    linarith only [r1, hηr, e1', e2', hη0, hA, hB, hR0]
  have hS2 : A + B ≤ 2 * r := by
    have e1' := (abs_le.1 e1).1
    have e2' := (abs_le.1 e2).1
    generalize (2 : ℝ) ^ (-900 : ℤ) = q at r1 hηr
    generalize η = e at *
    linarith only [r1, hηr, e1', e2', hη0, hA, hB, hR0, q0]
  have hS0 : 0 < A + B := by linarith only [hS1, hR0]
  subst hq
  have hh : 0 < Real.sqrt (A + B) := Real.sqrt_pos.2 hS0
  have hhS : Real.sqrt (A + B) * Real.sqrt (A + B) = A + B :=
    Real.mul_self_sqrt hS0.le
  have h451 : (2 : ℝ) ^ (-451 : ℤ) ≤ Real.sqrt (A + B) := by
    refine Real.le_sqrt_of_sq_le ?_
    have e3 : ((2 : ℝ) ^ (-451 : ℤ)) ^ 2 = 1 / 4 * 2 ^ (-900 : ℤ) := by norm_num
    rw [e3]
    generalize (2 : ℝ) ^ (-900 : ℤ) = q at r1
    linarith only [r1, hS1, hR0]
  have h501 : Real.sqrt (A + B) ≤ 2 ^ (501 : ℤ) := by
    rw [Real.sqrt_le_left (two_zpow_pos _).le]
    have e3 : ((2 : ℝ) ^ (501 : ℤ)) ^ 2 = 4 * 2 ^ (1000 : ℤ) := by norm_num
    rw [e3]
    generalize (2 : ℝ) ^ (1000 : ℤ) = q at r2
    linarith only [r2, hS2, hR0]
  exact ⟨hh, hhS, h451, h501⟩

/-- The unit `2^c` of `h`, and what is small beside it. -/
private theorem p0_unitQ {h : ℝ} (hh : 0 < h) (h451 : (2 : ℝ) ^ (-451 : ℤ) ≤ h) (h501 : h ≤ 2 ^ (501 : ℤ)) :
    ∃ c : ℤ, -510 ≤ c ∧ ulp h = 2 ^ c ∧ 2 ^ 52 * (2 : ℝ) ^ c ≤ h ∧ h < 2 ^ 53 * (2 : ℝ) ^ c ∧
      η ≤ 1 / 2 ^ 20 * 2 ^ c ∧ η ≤ 1 / 1000 * (h * 2 ^ c) ∧ h * 2 ^ c * 100 ≤ 2 ^ (1023 : ℤ) := by
  -- the unit of `h`
  obtain ⟨c, -, hu, hlt, -⟩ := ulp_spec (h)
  rw [abs_of_pos hh] at hlt
  have hlo : (2 : ℝ) ^ (c + 52) ≤ h := by
    obtain ⟨E, E1, E2⟩ := exists_binade hh.ne'
    have hE : -1021 ≤ E + 1 := by
      rw [abs_of_pos hh] at E2
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h451.trans_lt E2)
      omega
    have := ulp_le_of_lt hh.ne' hE E2
    rw [hu] at this
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    rw [abs_of_pos hh] at E1
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans E1
  have hc : -510 ≤ c := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h451.trans_lt hlt)
    omega
  rw [zpow_add₀ (by norm_num), mul_comm, show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_cast] at hlo
  rw [zpow_add₀ (by norm_num), mul_comm, show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_cast] at hlt
  have hH := two_zpow_pos c
  have hηH : η ≤ 1 / 2 ^ 20 * 2 ^ c := by
    have a1 : (2 : ℝ) ^ (-510 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
    have a2 : η ≤ 1 / 2 ^ 20 * 2 ^ (-510 : ℤ) := by norm_num [η]
    exact a2.trans (mul_le_mul_of_nonneg_left a1 (by norm_num))
  have hηt : η ≤ 1 / 1000 * (h * 2 ^ c) := by
    have a1 : (2 : ℝ) ^ (-510 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
    have a2 := mul_le_mul h451 a1 (two_zpow_pos _).le hh.le
    have a3 : η ≤ 1 / 1000 * (2 ^ (-451 : ℤ) * 2 ^ (-510 : ℤ)) := by norm_num [η]
    exact a3.trans (mul_le_mul_of_nonneg_left a2 (by norm_num))
  have hbig : h * 2 ^ c ≤ 2 ^ (1002 : ℤ) := by
    have a1 : (2 : ℝ) ^ c ≤ h := by linarith only [hlo, hH]
    have := mul_le_mul h501 (a1.trans h501) hH.le (two_zpow_pos _).le
    refine this.trans (le_of_eq ?_)
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have hbig2 : (2 : ℝ) ^ (1002 : ℤ) * 100 ≤ 2 ^ (1023 : ℤ) := by norm_num
  exact ⟨c, hc, hu, hlo, hlt, hηH, hηt, (mul_le_mul_of_nonneg_right hbig (by norm_num)).trans hbig2⟩

/-- The operations of `d`. -/
private theorem qD_ops {x y : Binary64} {t : ℝ} (fy : Fin64 y) (f2 : Fin64 (y * y)) (fT : Fin64 (qTh x y))
    (fr : Fin64 (qR x y)) (hhH : 0 < t) (hηt : η ≤ 1 / 1000 * t) (hbig : t * 100 ≤ 2 ^ (1023 : ℤ))
    (k1 : |val y ^ 2 - val (y * y)| ≤ t)
    (t3 : |val (qR x y) - val (qTh x y) * val (qTh x y)| ≤ 201 / 100 * t) :
    Fin64 (qD x y) ∧ |val (qD x y) -
      ((val y ^ 2 - val (y * y)) + (val (qR x y) - val (qTh x y) * val (qTh x y)))| ≤ 1 / 100 * t := by
  have g1 : Fin64 (ExecFloat.Binary.fma y y (-(y * y))) := fma_fin fy fy (neg_fin f2) (by
    rw [val_neg f2, ← sub_eq_add_neg, ← sq]
    linarith only [k1, hbig, hhH])
  have g2 : Fin64 (ExecFloat.Binary.fma (qTh x y) (qTh x y) (-qR x y)) :=
    fma_fin fT fT (neg_fin fr) (by
      rw [val_neg fr, ← sub_eq_add_neg, abs_sub_comm]
      linarith only [t3, hbig, hhH])
  have u1 := roundAt_err (val y * val y + val (-(y * y)))
  have u2 := roundAt_err (val (qTh x y) * val (qTh x y) + val (-qR x y))
  rw [← fma_val g1, val_neg f2, u_val, ← sub_eq_add_neg, ← sq] at u1
  rw [← fma_val g2, val_neg fr, u_val, ← sub_eq_add_neg,
    show val (qTh x y) * val (qTh x y) - val (qR x y) =
      -(val (qR x y) - val (qTh x y) * val (qTh x y)) by ring] at u2
  have g3 : Fin64 (qD x y) := sub_fin g1 g2 (by
    have a1 := abs_le_of_sub u1
    have a2 := abs_le_of_sub u2
    rw [abs_neg] at a2
    refine (abs_sub _ _).trans ?_
    generalize η = e at *
    linarith only [a1, a2, k1, t3, hηt, hbig, hhH])
  have u3 := roundAt_err (val (ExecFloat.Binary.fma y y (-(y * y))) -
    val (ExecFloat.Binary.fma (qTh x y) (qTh x y) (-qR x y)))
  rw [← sub_val g3, u_val] at u3
  have hd := p0_d hhH hηt k1 t3 u1 u2 u3
  exact ⟨g3, hd⟩

/-- The slope `w` against `1/(h + T)`. -/
private theorem qW_near {h T w r H : ℝ} (w0 : 0 < w) (hw : |w * (2 * Real.sqrt r) - 1| ≤ 39 / 1000)
    (hlo : 2 ^ 52 * H ≤ h) (t1 : |T - Real.sqrt r| ≤ 1001 / 1000 * H)
    (t2 : |h - Real.sqrt r| ≤ 171 / 100 * H) : |w * (h + T) - 1| ≤ 4 / 100 := by
  have t1' := abs_le.1 t1
  have t2' := abs_le.1 t2
  have a1 : |h + T - 2 * Real.sqrt (r)| ≤
      1 / 2000 * (2 * Real.sqrt (r)) := by
    rw [abs_le]; constructor <;> linarith only [t1'.1, t1'.2, t2'.1, t2'.2, hlo]
  have a2 := mul_le_mul_of_nonneg_left a1 w0.le
  rw [← abs_of_pos w0, ← abs_mul, abs_of_pos w0] at a2
  have a3 := (abs_le.1 hw).2
  have e4 : w * (h + T) - 1 =
      w * (h + T - 2 * Real.sqrt (r)) +
        (w * (2 * Real.sqrt (r)) - 1) := by ring
  rw [e4]
  refine (abs_add_le _ _).trans ?_
  linarith only [a2, a3, hw]

/-- **The kernel** is faithful on the range. -/
theorem qK_spec {x y : Binary64} (hR : fRange (qR x y)) :
    Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y) ∧ Fin64 (qK x y) ∧
      |val (qK x y) - norm (val x) (val y)| ≤ 2 ^ (0 : ℤ) * ulp (norm (val x) (val y)) := by
  obtain ⟨fr, r1, r2⟩ := fRange_spec hR
  obtain ⟨fw, w0, hw⟩ := qW_spec hR
  obtain ⟨fx, fy, f2⟩ := qR_fin fr
  have hA : 0 ≤ val x ^ 2 := sq_nonneg _
  have hB : 0 ≤ val y ^ 2 := sq_nonneg _
  have vq : val (y * y) = Model.roundAt fmt (val y ^ 2) := by rw [mul_val f2, sq]
  have vr : val (qR x y) = Model.roundAt fmt (val x ^ 2 + val (y * y)) := by
    rw [qR, fma_val fr, sq]
  have hR0 : 0 < val (qR x y) := (two_zpow_pos _).trans_le r1
  have fT : Fin64 (qTh x y) := sqrt_fin fr hR0.le
  have vT : val (qTh x y) = Model.roundAt fmt (Real.sqrt (val (qR x y))) := sqrt_val fr hR0.le
  obtain ⟨hh, hhS, h451, h501⟩ := p0_range hA hB (h := norm (val x) (val y)) rfl vq vr r1 r2
  refine ⟨fx, fy, hh, ?_⟩
  generalize norm (val x) (val y) = h at *
  obtain ⟨c, hc, hu, hlo, hlt, hηH, hηt, hbig⟩ := p0_unitQ hh h451 h501
  obtain ⟨k1, k2⟩ := p0_sum hA hB hh hhS hlo hlt hc vq vr
  rw [hu, zpow_zero, one_mul]
  have hH := two_zpow_pos c
  have hhH := mul_pos hh hH
  have hs0 := Real.sqrt_nonneg (val (qR x y))
  have e8 := roundAt_err (Real.sqrt (val (qR x y)))
  rw [← vT, abs_of_nonneg hs0, u_val] at e8
  have hrS : |val (qR x y) - (val x ^ 2 + val y ^ 2)| ≤ 171 / 100 * (h * 2 ^ c) := by
    have e3 : val (qR x y) - (val x ^ 2 + val y ^ 2) =
        -(val x ^ 2 + val (y * y) - val (qR x y)) + -(val y ^ 2 - val (y * y)) := by ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg]
    linarith only [k1, k2, hhH]
  obtain ⟨t1, t2, t3⟩ := p0_root hH hh hhS hs0 (Real.mul_self_sqrt hR0.le) hlo hlt hrS hηH e8
  obtain ⟨g3, hd⟩ := qD_ops fy f2 fT fr hhH hηt hbig k1 t3
  have hTh : |val (qTh x y) - h| ≤ h / 1000 := by
    have := abs_sub_le (val (qTh x y)) (Real.sqrt (val (qR x y))) h
    rw [abs_sub_comm (Real.sqrt _) h] at this
    linarith only [this, t1, t2, hlo, hH]
  have key := p0_real hH hh hhS k1 k2 t3 hd hTh (qW_near w0 hw hlo t1 t2)
  have hsum : |val (qTh x y) + val (qD x y) * val (qW (qR x y))| ≤ 2 ^ (1023 : ℤ) := by
    have a1 := abs_le_of_sub key
    rw [abs_of_pos hh] at a1
    have : (2 : ℝ) ^ (501 : ℤ) * 2 ≤ 2 ^ (1023 : ℤ) := by norm_num
    generalize (2 : ℝ) ^ (501 : ℤ) = p at h501 this
    generalize (2 : ℝ) ^ (1023 : ℤ) = Q at this ⊢
    linarith only [a1, hlo, hH, h501, this]
  have fK : Fin64 (qK x y) := fma_fin g3 fw fT (by rw [add_comm]; exact hsum)
  refine ⟨fK, ?_⟩
  rw [qK, fma_val fK, ← hu]
  refine faithful ?_
  rw [hu, add_comm]; exact key

/-- **`mathri_hypot_p0` with FMA is faithful**, with no axiom. -/
theorem p0QFn_spec (name : String) : HypotSpec64 (p0QFn name).run 0 := by
  rw [show (p0QFn name).run = _ from funext₂ (p0QFn_run name)]
  exact gate_spec (fun x y h => qK_spec h) (hypotCR_p false le_rfl)

end Mathri.Hypot.F64
