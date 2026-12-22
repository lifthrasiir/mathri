/-
A checker of rounding errors for straight-line binary32 programs of products and FMAs, run by the
kernel on rational bounds (`AE.an`), and what a passing check says (`AE.an_sound`).

A node's abstraction `Ab` bounds its ideal value (the program in exact arithmetic on ideal
inputs) by `[lo, hi]`, the distance of the computed binary32 value from it by `e`, and may give a
power `2^g` of which the computed value is an integer multiple. An operation adds the errors of
its operands as an exact product would, then one rounding: none when the exact result of the
computed operands is an integer multiple of `2^g` below `2^(24+g)`, else at most `rb M` for a
result below `M` in magnitude (`rb_sound`: `u·M + η`, or `2^(k-25)` for `M ≤ 2^k`).

`finOK` checks the last addition `c + d` of two nodes against a real `F` within `A` of their
ideal sum: the result is within `2` ulp of `F` (`finOK_sound`), by half an ulp below a power of
two or, when the sum may round up to the power `2^(e+1)` above `F`, by `F ≤ 2^(e+1)`.

Nothing here is about `atan`; the module is a candidate for `Mathri.F32`.
-/
module

public import Mathri.F32.Ops
public import Mathri.F32.EFT
public import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Atan.P1

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Powers of two as rationals the kernel computes -/

/-- `2^k`. -/
def p2 (k : ℤ) : ℚ := if 0 ≤ k then ((2 ^ k.toNat : ℕ) : ℚ) else 1 / ((2 ^ (-k).toNat : ℕ) : ℚ)

theorem p2_eq (k : ℤ) : ((p2 k : ℚ) : ℝ) = (2 : ℝ) ^ k := by
  unfold p2
  split_ifs with h
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), one_div, ← zpow_neg, neg_neg]

/-! ## One rounding -/

/-- `2^(k-25)` for the least `k ≥ k₀` (within `n` steps) with `M ≤ 2^k`, else `u·M + η`. -/
def bk : ℕ → ℤ → ℚ → ℚ
  | 0, _, M => M / 2 ^ 24 + 1 / 2 ^ 150
  | n + 1, k, M => if M ≤ p2 k then p2 (k - 25) else bk n (k + 1) M

/-- About `log₂ x` for `x > 0`: `2^(lg x - 1) ≤ x < 2^(lg x + 1)`, a start for the searches. -/
def lg (x : ℚ) : ℤ := (x.num.natAbs.log2 : ℤ) - (x.den.log2 : ℤ)

/-- The rounding error of a result of magnitude at most `M`. -/
def rb (M : ℚ) : ℚ := min (M / 2 ^ 24 + 1 / 2 ^ 150) (bk 4 (max (lg M - 1) (-100)) M)

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics in
private theorem ulp_lt_pow_ne {v : ℝ} {e : ℤ} (he : -125 ≤ e) (hv : v ≠ 0) (h : |v| < 2 ^ e) :
    Mathri.F32.ulp v ≤ 2 ^ (e - 24) := by
  have hM := magnitude_le_of_abs_lt_bpow binaryRadix v e hv (by
    simpa [bpow, binaryRadix, Radix.toReal] using h)
  unfold Mathri.F32.ulp Model.ulpAt
  rw [ulp.of_ne_zero _ _ _ hv]
  unfold cexp Model.fexpOf fltExp
  simp only [bpow, binaryRadix, Radix.toReal, fmt_frac, fmt_minSub]
  push_cast
  simp only [binaryRadix] at hM
  exact zpow_le_zpow_right₀ (by norm_num) (max_le (by omega) (by omega))

/-- Below `2^e` in magnitude (`e ≥ -125`), half an ulp is at most `2^(e-25)` (as
`Mathri.Exp2.halfUlp_lt_pow`). -/
private theorem halfUlp_lt_pow {v : ℝ} {e : ℤ} (he : -125 ≤ e) (h : |v| < 2 ^ e) :
    Model.halfUlpAt fmt v ≤ u / 2 * 2 ^ e := by
  have hu : Mathri.F32.ulp v ≤ 2 ^ (e - 24) := by
    by_cases hv : v = 0
    · subst hv
      have h0 : (2 : ℝ) ^ (e - 1) ≠ 0 := by positivity
      have h1 : |(2 : ℝ) ^ (e - 1)| < 2 ^ e := by
        rw [abs_of_pos (by positivity), zpow_sub₀ (by norm_num), zpow_one]
        linarith only [show (0 : ℝ) < 2 ^ e by positivity]
      exact (Model.ulpAt_mono fmt (by rw [abs_zero]; exact abs_nonneg _ :
          |(0 : ℝ)| ≤ |(2 : ℝ) ^ (e - 1)|)).trans (ulp_lt_pow_ne he h0 h1)
    · exact ulp_lt_pow_ne he hv h
  unfold Model.halfUlpAt; unfold Mathri.F32.ulp at hu
  rw [show (2 : ℝ) ^ (e - 24) = 2 ^ (-24 : ℤ) * 2 ^ e by
    rw [← zpow_add₀ (by norm_num)]; ring_nf] at hu
  rw [show u = 2 ^ (-24 : ℤ) from rfl]
  exact (div_le_div_of_nonneg_right hu (by norm_num)).trans_eq (by ring)

/-- Below `2^k` (`k ≥ -125`), a rounding moves by at most `2^(k-25)`. -/
theorem rn_pow {v : ℝ} {k : ℤ} (hk : -125 ≤ k) (h : |v| ≤ 2 ^ k) :
    |Model.roundAt fmt v - v| ≤ 2 ^ (k - 25) := by
  rcases h.lt_or_eq with h | h
  · refine (Model.abs_roundAt_sub_le fmt v).trans ?_
    have := halfUlp_lt_pow hk h
    refine this.trans (le_of_eq ?_)
    rw [show u = 2 ^ (-24 : ℤ) from rfl, show (k - 25) = (-24 + k) - 1 by ring,
      zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num)]
    ring
  · have hg : OnGrid v := by
      rcases abs_choice v with e | e
      · rw [e] at h; rw [h]
        exact ⟨1, k, by simp, by norm_num, by omega⟩
      · have : v = -2 ^ k := by linarith only [e, h]
        rw [this]; exact ⟨-1, k, by simp, by norm_num, by omega⟩
    rw [roundAt_of_onGrid hg, sub_self, abs_zero]; positivity

private theorem rel_bound {v : ℝ} {M : ℚ} (h : |v| ≤ M) :
    |Model.roundAt fmt v - v| ≤ ((M / 2 ^ 24 + 1 / 2 ^ 150 : ℚ) : ℝ) := by
  refine (Model.abs_roundAt_sub_le fmt v).trans ((halfUlp_le v).trans ?_)
  push_cast
  rw [show u = 1 / 2 ^ 24 by norm_num [u], show η = 1 / 2 ^ 150 by norm_num [η]]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 24)
  linarith only [this]

private theorem bk_sound {v : ℝ} {M : ℚ} (h : |v| ≤ M) :
    ∀ (n : ℕ) (k : ℤ), -125 ≤ k → |Model.roundAt fmt v - v| ≤ (bk n k M : ℝ) := by
  intro n
  induction n with
  | zero => intro k _; exact rel_bound h
  | succ n ih =>
    intro k hk
    unfold bk
    split_ifs with hM
    · rw [p2_eq]
      have : |v| ≤ 2 ^ k := by
        rw [← p2_eq]; exact h.trans (by exact_mod_cast hM)
      exact rn_pow hk this
    · exact ih (k + 1) (by omega)

/-- **One rounding** of a real of magnitude at most `M`. -/
theorem rb_sound {v : ℝ} {M : ℚ} (h : |v| ≤ M) : |Model.roundAt fmt v - v| ≤ (rb M : ℝ) := by
  unfold rb
  rw [Rat.cast_min]
  exact le_min (rel_bound h) (bk_sound h 4 _ (by omega))

/-! ## Abstract values -/

/-- A node's bounds: ideal value in `[lo, hi]`, computed value within `e` of it, and an integer
multiple of `2^g` when `g` is given. -/
structure Ab where
  lo : ℚ
  hi : ℚ
  e : ℚ
  g : Option ℤ

/-- What the bounds say of a computed `x` and an ideal `X`. -/
def Ab.ok (A : Ab) (x : Binary32) (X : ℝ) : Prop :=
  Fin32 x ∧ (A.lo : ℝ) ≤ X ∧ X ≤ A.hi ∧ |val x - X| ≤ A.e ∧
    ∀ g, A.g = some g → ∃ n : ℤ, val x = n * 2 ^ g

/-- A bound of `|X|` for `X ∈ [lo, hi]`. -/
def Ab.mag (A : Ab) : ℚ := max |A.lo| |A.hi|

theorem Ab.abs_le {A : Ab} {x : Binary32} {X : ℝ} (h : A.ok x X) : |X| ≤ (A.mag : ℝ) := by
  unfold Ab.mag; push_cast
  exact abs_le_max_abs_abs h.2.1 h.2.2.1

theorem Ab.e_nonneg {A : Ab} {x : Binary32} {X : ℝ} (h : A.ok x X) : 0 ≤ (A.e : ℝ) :=
  (abs_nonneg _).trans h.2.2.2.1

/-- Down and up to a multiple of `2^-90`, to keep the rationals short. -/
def rdn (x : ℚ) : ℚ := (⌊x * 2 ^ 90⌋ : ℚ) / 2 ^ 90
def rup (x : ℚ) : ℚ := (⌈x * 2 ^ 90⌉ : ℚ) / 2 ^ 90

theorem rdn_le (x : ℚ) : rdn x ≤ x := by
  unfold rdn; rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _

theorem le_rup (x : ℚ) : x ≤ rup x := by
  unfold rup; rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _

/-- The rounding of an exact result with ideal value in `[lo, hi]` and within `X` of it. -/
def rndAb (lo hi X : ℚ) (g : Option ℤ) : Option Ab :=
  if max |lo| |hi| + X ≤ p2 127 then
    some (match g with
      | some g => if -149 ≤ g ∧ max |lo| |hi| + X ≤ p2 (24 + g) then ⟨rdn lo, rup hi, rup X, some g⟩
          else ⟨rdn lo, rup hi, rup (X + rb (max |lo| |hi| + X)), none⟩
      | none => ⟨rdn lo, rup hi, rup (X + rb (max |lo| |hi| + X)), none⟩)
  else none

theorem rndAb_ok {lo hi X : ℚ} {g : Option ℤ} {A : Ab} (h : rndAb lo hi X g = some A)
    {r : Binary32} {z Z : ℝ} (hlo : (lo : ℝ) ≤ Z) (hhi : Z ≤ hi) (hz : |z - Z| ≤ X)
    (hfin : |z| ≤ 2 ^ (127 : ℤ) → Fin32 r) (hval : Fin32 r → val r = Model.roundAt fmt z)
    (hg : ∀ g', g = some g' → ∃ n : ℤ, z = n * 2 ^ g') : A.ok r Z := by
  unfold rndAb at h
  split_ifs at h with hM
  have hZ : |Z| ≤ max |(lo : ℝ)| |(hi : ℝ)| := abs_le_max_abs_abs hlo hhi
  have hzM : |z| ≤ ((max |lo| |hi| + X : ℚ) : ℝ) := by
    push_cast
    have := abs_sub_abs_le_abs_sub z Z
    linarith only [this, hz, hZ]
  have hM' : ((max |lo| |hi| + X : ℚ) : ℝ) ≤ 2 ^ (127 : ℤ) := by
    rw [← p2_eq]; exact_mod_cast hM
  have fr := hfin (hzM.trans hM')
  have vr := hval fr
  have hround : |val r - Z| ≤ ((rup (X + rb (max |lo| |hi| + X)) : ℚ) : ℝ) := by
    refine le_trans ?_ (Rat.cast_le.2 (le_rup _))
    rw [vr]; push_cast
    have h1 := rb_sound hzM
    calc |Model.roundAt fmt z - Z| ≤ |Model.roundAt fmt z - z| + |z - Z| := abs_sub_le _ _ _
      _ ≤ _ := by linarith only [h1, hz]
  have hlo' : ((rdn lo : ℚ) : ℝ) ≤ Z := le_trans (by exact_mod_cast rdn_le lo) hlo
  have hhi' : Z ≤ ((rup hi : ℚ) : ℝ) := le_trans hhi (by exact_mod_cast le_rup hi)
  cases g with
  | none =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨fr, hlo', hhi', hround, fun _ h => by simp at h⟩
  | some g =>
    simp only [Option.some.injEq] at h
    split_ifs at h with hx
    · subst h
      obtain ⟨n, hn⟩ := hg g rfl
      have hg2 : (0 : ℝ) < 2 ^ g := by positivity
      have hnl : |(n : ℝ)| ≤ 2 ^ 24 := by
        have h2 : |z| ≤ 2 ^ (24 + g) := by
          refine le_trans hzM ?_
          rw [← p2_eq]; exact_mod_cast hx.2
        rw [hn, abs_mul, abs_of_pos hg2, zpow_add₀ (by norm_num)] at h2
        exact le_of_mul_le_mul_right (by simpa using h2) hg2
      have hgrid : OnGrid z := by
        rcases hnl.lt_or_eq with hl | he
        · exact ⟨n, g, hn, by exact_mod_cast hl, hx.1⟩
        · refine ⟨n / 2, g + 1, ?_, ?_, by omega⟩
          · have hn' : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) := by
              have : |n| = 2 ^ 24 := by exact_mod_cast he
              have h2 : n = 2 * (n / 2) := by
                rcases abs_choice n with e | e <;> omega
              exact_mod_cast h2
            rw [hn, hn', zpow_add₀ (by norm_num), zpow_one]; ring
          · have : |n| = 2 ^ 24 := by exact_mod_cast he
            have h2 : n = 2 ^ 24 ∨ n = -2 ^ 24 := by rcases abs_choice n with e | e <;> omega
            rcases h2 with rfl | rfl <;> decide
      have ex : val r = z := by rw [vr]; exact roundAt_of_onGrid hgrid
      have hX : |val r - Z| ≤ ((rup X : ℚ) : ℝ) := by
        rw [ex]; exact hz.trans (by exact_mod_cast le_rup X)
      refine ⟨fr, hlo', hhi', hX, fun g' h' => ?_⟩
      simp only [Option.some.injEq] at h'
      subst h'
      exact ⟨n, by rw [ex, hn]⟩
    · subst h
      exact ⟨fr, hlo', hhi', hround, fun _ h => by simp at h⟩

/-! ## Products and FMAs -/

/-- The least of the four products of the ends. -/
def mlo (A B : Ab) : ℚ := min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))
/-- The greatest. -/
def mhi (A B : Ab) : ℚ := max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))

private theorem mul_between {a b x y : ℝ} (hx : a ≤ x ∧ x ≤ b) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · have h1 := mul_le_mul_of_nonneg_right hx.1 hy
    have h2 := mul_le_mul_of_nonneg_right hx.2 hy
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  · have h1 := mul_le_mul_of_nonpos_right hx.1 hy
    have h2 := mul_le_mul_of_nonpos_right hx.2 hy
    exact ⟨(min_le_right _ _).trans h2, h1.trans (le_max_left _ _)⟩

private theorem mul_between' {c d x y : ℝ} (hy : c ≤ y ∧ y ≤ d) :
    min (x * c) (x * d) ≤ x * y ∧ x * y ≤ max (x * c) (x * d) := by
  rcases le_total 0 x with hx | hx
  · have h1 := mul_le_mul_of_nonneg_left hy.1 hx
    have h2 := mul_le_mul_of_nonneg_left hy.2 hx
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  · have h1 := mul_le_mul_of_nonpos_left hy.1 hx
    have h2 := mul_le_mul_of_nonpos_left hy.2 hx
    exact ⟨(min_le_right _ _).trans h2, h1.trans (le_max_left _ _)⟩

theorem mul_corners {A B : Ab} {X Y : ℝ} (hX : (A.lo : ℝ) ≤ X ∧ X ≤ A.hi)
    (hY : (B.lo : ℝ) ≤ Y ∧ Y ≤ B.hi) :
    ((mlo A B : ℚ) : ℝ) ≤ X * Y ∧ X * Y ≤ ((mhi A B : ℚ) : ℝ) := by
  unfold mlo mhi; push_cast
  obtain ⟨h1, h2⟩ := mul_between (y := Y) hX
  have hl := mul_between' (x := (A.lo : ℝ)) hY
  have hh := mul_between' (x := (A.hi : ℝ)) hY
  constructor
  · refine le_trans ?_ h1
    rcases min_choice ((A.lo : ℝ) * Y) ((A.hi : ℝ) * Y) with e | e <;> rw [e]
    · exact le_trans (min_le_left _ _) hl.1
    · exact le_trans (min_le_right _ _) hh.1
  · refine le_trans h2 ?_
    rcases max_choice ((A.lo : ℝ) * Y) ((A.hi : ℝ) * Y) with e | e <;> rw [e]
    · exact le_trans hl.2 (le_max_left _ _)
    · exact le_trans hh.2 (le_max_right _ _)

/-- The error of `a·b` against `A·B`. -/
def mErr (A B : Ab) : ℚ := A.mag * B.e + A.e * B.mag + A.e * B.e

private theorem mul_dev {a b A B ea eb MA MB : ℝ} (hA : |A| ≤ MA) (hB : |B| ≤ MB)
    (ha : |a - A| ≤ ea) (hb : |b - B| ≤ eb) :
    |a * b - A * B| ≤ MA * eb + ea * MB + ea * eb := by
  have e : a * b - A * B = A * (b - B) + (a - A) * B + (a - A) * (b - B) := by ring
  rw [e]
  have h0 := (abs_nonneg _).trans ha
  have h1 : |A * (b - B)| ≤ MA * eb := by
    rw [abs_mul]; exact mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA)
  have h2 : |(a - A) * B| ≤ ea * MB := by
    rw [abs_mul]; exact mul_le_mul ha hB (abs_nonneg _) h0
  have h3 : |(a - A) * (b - B)| ≤ ea * eb := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) h0
  calc _ ≤ |A * (b - B) + (a - A) * B| + |(a - A) * (b - B)| := abs_add_le _ _
    _ ≤ |A * (b - B)| + |(a - A) * B| + |(a - A) * (b - B)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith only [h1, h2, h3]

private theorem mul_grid {x y : ℝ} {g h : ℤ} (hx : ∃ n : ℤ, x = n * 2 ^ g)
    (hy : ∃ n : ℤ, y = n * 2 ^ h) : ∃ n : ℤ, x * y = n * 2 ^ (g + h) := by
  obtain ⟨n, rfl⟩ := hx; obtain ⟨m, rfl⟩ := hy
  exact ⟨n * m, by push_cast; rw [zpow_add₀ (by norm_num)]; ring⟩

private theorem add_grid {x y : ℝ} {g h : ℤ} (hx : ∃ n : ℤ, x = n * 2 ^ g)
    (hy : ∃ n : ℤ, y = n * 2 ^ h) : ∃ n : ℤ, x + y = n * 2 ^ (min g h) := by
  obtain ⟨n, rfl⟩ := hx; obtain ⟨m, rfl⟩ := hy
  refine ⟨n * 2 ^ (g - min g h).toNat + m * 2 ^ (h - min g h).toNat, ?_⟩
  push_cast
  rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega)]
  have e1 : (2 : ℝ) ^ g = 2 ^ (g - min g h) * 2 ^ (min g h) := by
    rw [← zpow_add₀ (by norm_num)]; ring_nf
  have e2 : (2 : ℝ) ^ h = 2 ^ (h - min g h) * 2 ^ (min g h) := by
    rw [← zpow_add₀ (by norm_num)]; ring_nf
  rw [e1, e2]; ring

/-- `a·b`. -/
def mulAb (A B : Ab) : Option Ab :=
  rndAb (mlo A B) (mhi A B) (mErr A B) (match A.g, B.g with
    | some g, some h => some (g + h)
    | _, _ => none)

/-- `fma(a, b, c)`. -/
def fmaAb (A B C : Ab) : Option Ab :=
  rndAb (mlo A B + C.lo) (mhi A B + C.hi) (mErr A B + C.e) (match A.g, B.g, C.g with
    | some g, some h, some k => some (min (g + h) k)
    | _, _, _ => none)

theorem mulAb_ok {A B R : Ab} (h : mulAb A B = some R) {a b : Binary32} {X Y : ℝ}
    (ha : A.ok a X) (hb : B.ok b Y) : R.ok (a * b) (X * Y) := by
  obtain ⟨l, u⟩ := mul_corners ⟨ha.2.1, ha.2.2.1⟩ ⟨hb.2.1, hb.2.2.1⟩
  refine rndAb_ok h l u ?_ (fun hr => mul_fin ha.1 hb.1 hr) mul_val ?_
  · unfold mErr; push_cast
    exact mul_dev (Ab.abs_le ha) (Ab.abs_le hb) ha.2.2.2.1 hb.2.2.2.1
  · intro g' hg'
    rcases hA : A.g with _ | g <;> rcases hB : B.g with _ | k <;> rw [hA, hB] at hg' <;>
      simp at hg'
    subst hg'
    exact mul_grid (ha.2.2.2.2 g hA) (hb.2.2.2.2 k hB)

theorem fmaAb_ok {A B C R : Ab} (h : fmaAb A B C = some R) {a b c : Binary32} {X Y Z : ℝ}
    (ha : A.ok a X) (hb : B.ok b Y) (hc : C.ok c Z) :
    R.ok (ExecFloat.Binary.fma a b c) (X * Y + Z) := by
  obtain ⟨l, u⟩ := mul_corners ⟨ha.2.1, ha.2.2.1⟩ ⟨hb.2.1, hb.2.2.1⟩
  refine rndAb_ok h (by push_cast; linarith only [l, hc.2.1])
    (by push_cast; linarith only [u, hc.2.2.1]) ?_
    (fun hr => fma_fin ha.1 hb.1 hc.1 hr) fma_val ?_
  · unfold mErr; push_cast
    have h1 := mul_dev (Ab.abs_le ha) (Ab.abs_le hb) ha.2.2.2.1 hb.2.2.2.1
    have h2 := hc.2.2.2.1
    calc _ = |(val a * val b - X * Y) + (val c - Z)| := by ring_nf
      _ ≤ |val a * val b - X * Y| + |val c - Z| := abs_add_le _ _
      _ ≤ _ := by linarith only [h1, h2]
  · intro g' hg'
    rcases hA : A.g with _ | g <;> rcases hB : B.g with _ | k <;> rcases hC : C.g with _ | m <;>
      rw [hA, hB, hC] at hg' <;> simp at hg'
    subst hg'
    exact add_grid (mul_grid (ha.2.2.2.2 g hA) (hb.2.2.2.2 k hB)) (hc.2.2.2.2 m hC)

/-- `a + b`: the sums of the programs without FMA. -/
def addAb (A B : Ab) : Option Ab :=
  rndAb (A.lo + B.lo) (A.hi + B.hi) (A.e + B.e) (match A.g, B.g with
    | some g, some h => some (min g h)
    | _, _ => none)

theorem addAb_ok {A B R : Ab} (h : addAb A B = some R) {a b : Binary32} {X Y : ℝ}
    (ha : A.ok a X) (hb : B.ok b Y) : R.ok (a + b) (X + Y) := by
  refine rndAb_ok h (by push_cast; linarith only [ha.2.1, hb.2.1])
    (by push_cast; linarith only [ha.2.2.1, hb.2.2.1]) (z := val a + val b) ?_
    (fun hr => add_fin ha.1 hb.1 hr) add_val ?_
  · push_cast
    calc |val a + val b - (X + Y)| = |(val a - X) + (val b - Y)| := by ring_nf
      _ ≤ |val a - X| + |val b - Y| := abs_add_le _ _
      _ ≤ _ := add_le_add ha.2.2.2.1 hb.2.2.2.1
  · intro g' hg'
    rcases hA : A.g with _ | g <;> rcases hB : B.g with _ | k <;> rw [hA, hB] at hg' <;>
      simp at hg'
    subst hg'
    exact add_grid (ha.2.2.2.2 g hA) (hb.2.2.2.2 k hB)

/-! ## Programs -/

/-- A straight-line program: inputs `var i`, binary32 constants (word, value, a power `2^g` of
which the value is an integer multiple), products, FMAs and sums. -/
inductive AE where
  | var (i : ℕ)
  | cst (w : ℕ) (q : ℚ) (g : ℤ)
  | mul (a b : AE)
  | fma (a b c : AE)
  | add (a b : AE)

/-- The program in binary32. -/
def AE.evF (σ : ℕ → Binary32) : AE → Binary32
  | .var i => σ i
  | .cst w _ _ => ExecFloat.Binary.ofNatBits w
  | .mul a b => a.evF σ * b.evF σ
  | .fma a b c => ExecFloat.Binary.fma (a.evF σ) (b.evF σ) (c.evF σ)
  | .add a b => a.evF σ + b.evF σ

/-- The program in exact arithmetic. -/
noncomputable def AE.evR (ρ : ℕ → ℝ) : AE → ℝ
  | .var i => ρ i
  | .cst _ q _ => q
  | .mul a b => a.evR ρ * b.evR ρ
  | .fma a b c => a.evR ρ * b.evR ρ + c.evR ρ
  | .add a b => a.evR ρ + b.evR ρ

/-- `q` is an integer multiple of `2^g`. -/
def isMul (q : ℚ) (g : ℤ) : Bool := (q * p2 (-g)).den == 1

theorem of_isMul {q : ℚ} {g : ℤ} (h : isMul q g = true) : ∃ n : ℤ, (q : ℝ) = n * 2 ^ g := by
  unfold isMul at h
  have hd : (q * p2 (-g)).den = 1 := by simpa using h
  refine ⟨(q * p2 (-g)).num, ?_⟩
  have e : ((q * p2 (-g)).num : ℚ) = q * p2 (-g) := Rat.intCast_num_of_den_eq_one hd
  have e' : (((q * p2 (-g)).num : ℤ) : ℝ) = (q : ℝ) * 2 ^ (-g) := by
    rw [← p2_eq]; exact_mod_cast e
  rw [e', mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]

/-- The checker: bounds of every node from bounds of the inputs `Γ`, or `none`. -/
def AE.an (Γ : List Ab) : AE → Option Ab
  | .var i => Γ[i]?
  | .cst w q g => if F32.decodes w q && isMul q g then some ⟨q, q, 0, some g⟩ else none
  | .mul a b => match a.an Γ, b.an Γ with
    | some A, some B => mulAb A B
    | _, _ => none
  | .fma a b c => match a.an Γ, b.an Γ, c.an Γ with
    | some A, some B, some C => fmaAb A B C
    | _, _, _ => none
  | .add a b => match a.an Γ, b.an Γ with
    | some A, some B => addAb A B
    | _, _ => none

/-- The inputs keep their bounds. -/
def EnvOK (Γ : List Ab) (σ : ℕ → Binary32) (ρ : ℕ → ℝ) : Prop :=
  ∀ (i : ℕ) (A : Ab), Γ[i]? = some A → A.ok (σ i) (ρ i)

/-- **The checker is sound.** -/
theorem AE.an_sound {Γ : List Ab} {σ : ℕ → Binary32} {ρ : ℕ → ℝ} (hΓ : EnvOK Γ σ ρ) :
    ∀ (e : AE) {A : Ab}, e.an Γ = some A → A.ok (e.evF σ) (e.evR ρ)
  | .var i, _, h => hΓ i _ h
  | .cst w q g, A, h => by
    unfold AE.an at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨fw, vw⟩ := F32.of_decodes hc.1
    refine ⟨fw, ?_, ?_, ?_, ?_⟩
    · simp [AE.evR]
    · simp [AE.evR]
    · simp [AE.evF, AE.evR, vw]
    · intro g' hg'
      simp only [Option.some.injEq] at hg'
      subst hg'
      simp only [AE.evF, vw]; exact of_isMul hc.2
  | .mul a b, R, h => by
    unfold AE.an at h
    split at h
    · rename_i A B ha hb
      exact mulAb_ok h (AE.an_sound hΓ a ha) (AE.an_sound hΓ b hb)
    · exact absurd h (by simp)
  | .fma a b c, R, h => by
    unfold AE.an at h
    split at h
    · rename_i A B C ha hb hc
      exact fmaAb_ok h (AE.an_sound hΓ a ha) (AE.an_sound hΓ b hb) (AE.an_sound hΓ c hc)
    · exact absurd h (by simp)
  | .add a b, R, h => by
    unfold AE.an at h
    split at h
    · rename_i A B ha hb
      exact addAb_ok h (AE.an_sound hΓ a ha) (AE.an_sound hΓ b hb)
    · exact absurd h (by simp)

/-! ## The last addition -/

/-- The largest `k ≥ k₀` (within `n` steps) with `2^k ≤ x`, or `k₀`. -/
def lowE : ℕ → ℤ → ℚ → ℤ
  | 0, k, _ => k
  | n + 1, k, x => if p2 (k + 1) ≤ x then lowE n (k + 1) x else k

/-- The check of `RN(c + d)` against a real within `A` of the ideal `C + D`. -/
def finOK (C D : Ab) (A : ℚ) : Bool :=
  let Flo := C.lo + D.lo - A
  let Fhi := C.hi + D.hi + A
  let E := C.e + D.e + A
  let e := lowE 4 (max (lg Flo - 2) (-100)) Flo
  let zM := max |C.lo + D.lo - (C.e + D.e)| |C.hi + D.hi + (C.e + D.e)|
  decide (p2 e ≤ Flo) && decide (zM ≤ 4) &&
    (decide (E + rb zM ≤ p2 (e - 22)) || decide (Fhi ≤ p2 (e + 1) ∧ E ≤ p2 (e - 23)))

private theorem lowE_ge : ∀ (n : ℕ) (k : ℤ) (x : ℚ), k ≤ lowE n k x
  | 0, k, x => le_refl k
  | n + 1, k, x => by
    unfold lowE; split_ifs
    · exact (by omega : k ≤ k + 1).trans (lowE_ge n (k + 1) x)
    · exact le_refl k

/-- **Within 2 ulp.** -/
theorem finOK_sound {C D : Ab} {A : ℚ} (h : finOK C D A = true) {c d : Binary32} {X Y F : ℝ}
    (hc : C.ok c X) (hd : D.ok d Y) (hF : |F - (X + Y)| ≤ A) :
    Fin32 (c + d) ∧ |val (c + d) - F| ≤ 2 ^ (1 : ℤ) * ulp F := by
  unfold finOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hz4⟩, hcase⟩ := h
  set e := lowE 4 (max (lg (C.lo + D.lo - A) - 2) (-100)) (C.lo + D.lo - A)
  have he : -100 ≤ e := le_trans (le_max_right _ _) (lowE_ge 4 _ _)
  have hlo' : (2 : ℝ) ^ e ≤ F := by
    rw [← p2_eq]
    have h1 : ((p2 e : ℚ) : ℝ) ≤ ((C.lo + D.lo - A : ℚ) : ℝ) := by exact_mod_cast hlo
    push_cast at h1
    have := (abs_le.1 hF).1
    linarith only [h1, this, hc.2.1, hd.2.1]
  have hulp : (2 : ℝ) ^ (e - 23) ≤ ulp F :=
    ulp_ge_pow (hlo'.trans (le_abs_self F))
  have hz : |val c + val d - F| ≤ ((C.e + D.e + A : ℚ) : ℝ) := by
    push_cast
    have e1 : val c + val d - F = (val c - X) + (val d - Y) - (F - (X + Y)) := by ring
    rw [e1]
    have := abs_sub (val c - X + (val d - Y)) (F - (X + Y))
    have := abs_add_le (val c - X) (val d - Y)
    linarith only [this, ‹|val c - X + (val d - Y) - (F - (X + Y))| ≤ _›, hc.2.2.2.1, hd.2.2.2.1,
      hF]
  set zM : ℚ := max |C.lo + D.lo - (C.e + D.e)| |C.hi + D.hi + (C.e + D.e)| with hzMd
  have hzM : |val c + val d| ≤ (zM : ℝ) := by
    rw [hzMd]; push_cast
    have a1 := abs_le.1 hc.2.2.2.1
    have a2 := abs_le.1 hd.2.2.2.1
    apply abs_le_max_abs_abs
    · linarith only [a1.1, a2.1, hc.2.1, hd.2.1]
    · linarith only [a1.2, a2.2, hc.2.2.1, hd.2.2.1]
  have hz4' : |val c + val d| ≤ 4 := hzM.trans (by exact_mod_cast hz4)
  have fr := add_fin hc.1 hd.1 (hz4'.trans (by norm_num))
  refine ⟨fr, ?_⟩
  rw [add_val fr]
  have htarget : (2 : ℝ) ^ (e - 22) ≤ 2 ^ (1 : ℤ) * ulp F := by
    rw [show e - 22 = 1 + (e - 23) by ring, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left hulp (by norm_num)
  refine le_trans ?_ htarget
  set z := val c + val d
  rcases hcase with h1 | ⟨h2, h3⟩
  · have hr := rb_sound hzM
    have h1' : ((C.e + D.e + A : ℚ) : ℝ) + (rb zM : ℝ) ≤ 2 ^ (e - 22) := by
      rw [← p2_eq]; exact_mod_cast h1
    calc |Model.roundAt fmt z - F| ≤ |Model.roundAt fmt z - z| + |z - F| := abs_sub_le _ _ _
      _ ≤ _ := by linarith only [hr, hz, h1']
  · have hFhi : F ≤ 2 ^ (e + 1) := by
      rw [← p2_eq]
      have : ((C.hi + D.hi + A : ℚ) : ℝ) ≤ ((p2 (e + 1) : ℚ) : ℝ) := by exact_mod_cast h2
      push_cast at this
      have := (abs_le.1 hF).2
      linarith only [this, ‹((C.hi : ℝ) + D.hi + A) ≤ _›, hc.2.2.1, hd.2.2.1]
    have hE : ((C.e + D.e + A : ℚ) : ℝ) ≤ 2 ^ (e - 23) := by rw [← p2_eq]; exact_mod_cast h3
    have hp : (2 : ℝ) ^ (e - 22) = 2 * 2 ^ (e - 23) := by
      rw [show e - 22 = 1 + (e - 23) by ring, zpow_add₀ (by norm_num)]; norm_num
    rcases le_or_gt z (2 ^ (e + 1)) with hz1 | hz1
    · -- below the power: half an ulp of `2^(e+1)`
      have hzpos : 0 ≤ z := by
        have := (abs_le.1 hz).1
        have : (2 : ℝ) ^ (e - 23) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith only [this, ‹-((C.e + D.e + A : ℚ) : ℝ) ≤ z - F›, hlo', hE]
      have hr := rn_pow (v := z) (k := e + 1) (by omega) (by rw [abs_of_nonneg hzpos]; exact hz1)
      have hq : (2 : ℝ) ^ (e + 1 - 25) = 2 ^ (e - 23) / 2 := by
        rw [show e + 1 - 25 = (e - 23) - 1 by ring, zpow_sub₀ (by norm_num), zpow_one]
      rw [hq] at hr
      calc |Model.roundAt fmt z - F| ≤ |Model.roundAt fmt z - z| + |z - F| := abs_sub_le _ _ _
        _ ≤ _ := by rw [hp]; linarith only [hr, hz, hE, two_zpow_pos (e - 23)]
    · -- above it: `2^(e+1)` is a grid point between `F` and `z`
      have hg : FloatLib.Floats.Formats.Flocq.GenericRepresentable FloatLib.Numerics.binaryRadix
          (Model.fexpOf fmt) ((2 : ℝ) ^ (e + 1)) :=
        (onGrid_iff _).2 ⟨1, e + 1, by simp, by norm_num, by omega⟩
      have hr := Model.abs_roundAt_sub_le_abs_sub fmt hg z
      have ea : |(2 : ℝ) ^ (e + 1) - z| = z - 2 ^ (e + 1) := by
        rw [abs_sub_comm, abs_of_pos (by linarith only [hz1])]
      rw [ea] at hr
      have hzF : z - F ≤ ((C.e + D.e + A : ℚ) : ℝ) := (abs_le.1 hz).2
      calc |Model.roundAt fmt z - F| ≤ |Model.roundAt fmt z - z| + |z - F| := abs_sub_le _ _ _
        _ ≤ _ := by
          rw [hp, abs_of_nonneg (by linarith only [hz1, hFhi] : (0 : ℝ) ≤ z - F)]
          linarith only [hr, hzF, hFhi, hE]

end Mathri.Atan.P1
