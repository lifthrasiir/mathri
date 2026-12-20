/-
The table of `2^(-j/256)`, `j < 256`, of the binary64 `erfc` kernel, and the layout of its cells:

* `expTabOK H L`: `th = H[j]` of 26 bits in `[1/2, 1]`, `|tl| ≤ 2^-26` with `L[j] = tl`, and
  `th + tl` within `2^-76` (relatively) of `2^(-j/256)`, checked by `256`-th powers (`expTab_spec`).
* `xCenter i`, `xRadius i`: the center and the radius of the cell `i`, the 16th part
  `[2^e(1 + k/16), 2^e(1 + (k + 1)/16))` of a binade, `16(e + 1023) + k = 0x3fdc + i`.
-/
module

public import Mathri.Erf.F32.Fn
public import Mathri.Erf.F32.Poly
public import Mathri.Exp2.F64.P0.Table

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats
open Mathri.Erf (dq isFinW erfTab)
open Mathri.Exp2 (truncQ)

set_option exponentiation.threshold 5000

/-- The center of the cell `i`. -/
def xCenter (i : ℕ) : ℚ :=
  (16 + (((0x3fdc + i) % 16 : ℕ) : ℚ) + 1 / 2) * 2 ^ ((0x3fdc + i) / 16) / 2 ^ 1027

/-- The radius of the cell `i`. -/
def xRadius (i : ℕ) : ℚ := 2 ^ ((0x3fdc + i) / 16) / 2 ^ 1028

/-- The checks of the table of `2^(-j/256)`. -/
def expTabOK (H L : List (BitVec 64)) : Bool :=
  H.length == 256 && L.length == 256 && (List.range 256).all fun j =>
    let h := erfTab H (BitVec.ofNat 32 j)
    let l := erfTab L (BitVec.ofNat 32 j)
    let q := truncQ (dq h + dq l) 90
    isFinW h && isFinW l && decide (h % 2 ^ 27 = 0) && decide (h < 2 ^ 64) &&
      decide (1 / 2 ≤ dq h) && decide (dq h ≤ 1) && decide (|dq l| ≤ 1 / 2 ^ 26) &&
      decide (2 ^ j * (q * (1 - 1 / 2 ^ 77)) ^ 256 ≤ 1) &&
      decide (1 ≤ 2 ^ j * ((q + 1 / 2 ^ 90) * (1 + 1 / 2 ^ 77)) ^ 256)

private theorem truncQ_bounds {x : ℚ} {k : ℕ} : truncQ x k ≤ x ∧ x ≤ truncQ x k + 1 / 2 ^ k := by
  have hd : (0 : ℤ) < x.den := Int.natCast_pos.mpr x.pos
  set q : ℤ := (x.num * (2 : ℤ) ^ k) / (x.den : ℤ)
  have h1 : q * (x.den : ℤ) ≤ x.num * (2 : ℤ) ^ k := Int.ediv_mul_le _ hd.ne'
  have h2 : x.num * (2 : ℤ) ^ k < (q + 1) * (x.den : ℤ) := by
    have := Int.emod_lt_of_pos (x.num * (2 : ℤ) ^ k) hd
    have hdiv := Int.mul_ediv_add_emod (x.num * (2 : ℤ) ^ k) (x.den : ℤ)
    linarith only [this, hdiv]
  have hdQ : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast hd
  have hkQ : (0 : ℚ) < 2 ^ k := by positivity
  have h1Q : (q : ℚ) * (x.den : ℚ) ≤ (x.num : ℚ) * 2 ^ k := by exact_mod_cast h1
  have h2Q : (x.num : ℚ) * 2 ^ k ≤ ((q : ℚ) + 1) * (x.den : ℚ) := by
    have : (x.num : ℚ) * 2 ^ k < ((q : ℚ) + 1) * (x.den : ℚ) := by exact_mod_cast h2
    linarith only [this]
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have ht : truncQ x k = (q : ℚ) / 2 ^ k := by unfold truncQ; rfl
  rw [ht]
  constructor
  · rw [hx, div_le_div_iff₀ hkQ hdQ]
    simpa only [Rat.num_div_den] using h1Q
  · rw [show (q : ℚ) / 2 ^ k + 1 / 2 ^ k = ((q : ℚ) + 1) / 2 ^ k by ring, hx,
      div_le_div_iff₀ hdQ hkQ]
    simpa only [Rat.num_div_den] using h2Q

/-- `a ≤ b` from `a^256 ≤ b^256`, `0 ≤ b`. -/
private theorem le_of_pow256 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 256 ≤ b ^ 256) : a ≤ b := by
  by_contra hc
  push Not at hc
  have := pow_lt_pow_left₀ hc hb (by norm_num : (256 : ℕ) ≠ 0)
  linarith only [this, h]

theorem expTab_spec {H L : List (BitVec 64)} (h : expTabOK H L = true) {j : ℕ} (hj : j < 256) :
    let th := f64w (erfTab H (BitVec.ofNat 32 j))
    let tl := f64w (erfTab L (BitVec.ofNat 32 j))
    Fin64 th ∧ Fin64 tl ∧ erfTab H (BitVec.ofNat 32 j) % 2 ^ 27 = 0 ∧
      erfTab H (BitVec.ofNat 32 j) < 2 ^ 64 ∧ 1 / 2 ≤ val th ∧ val th ≤ 1 ∧
      |val tl| ≤ 1 / 2 ^ 26 ∧
      |val th + val tl - (2 : ℝ) ^ (-(j : ℝ) / 256)| ≤ (2 : ℝ) ^ (-(j : ℝ) / 256) / 2 ^ 76 := by
  intro th tl
  unfold expTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨-, hj'⟩ := h
  have hj' := hj' j hj
  simp only [decide_eq_true_eq] at hj'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fh, fl⟩, h27⟩, h64⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hj'
  obtain ⟨fth, vth⟩ := of_decodes (Mathri.Erf.decodes_dq fh)
  obtain ⟨ftl, vtl⟩ := of_decodes (Mathri.Erf.decodes_dq fl)
  refine ⟨fth, ftl, h27, h64, ?_, ?_, ?_, ?_⟩
  · rw [vth]; have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  · rw [vth]; exact_mod_cast h2
  · rw [vtl, ← Rat.cast_abs]; have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this ⊢; exact this
  set H0 := erfTab H (BitVec.ofNat 32 j)
  set L0 := erfTab L (BitVec.ofNat 32 j)
  set q := truncQ (dq H0 + dq L0) 90
  obtain ⟨hq1, hq2⟩ := truncQ_bounds (x := dq H0 + dq L0) (k := 90)
  have hq1' : (q : ℝ) ≤ dq H0 + dq L0 := by exact_mod_cast hq1
  have hq2' : (dq H0 : ℝ) + dq L0 ≤ q + 1 / 2 ^ 90 := by
    have := (Rat.cast_le (K := ℝ)).2 hq2; push_cast at this; exact this
  have h1' : (1 / 2 : ℝ) ≤ dq H0 := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  have h3' := abs_le.1 (show |(dq L0 : ℝ)| ≤ 1 / 2 ^ 26 by
    have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this)
  have h4' : (2 : ℝ) ^ j * ((q : ℝ) * (1 - 1 / 2 ^ 77)) ^ 256 ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
  have h5' : (1 : ℝ) ≤ 2 ^ j * (((q : ℝ) + 1 / 2 ^ 90) * (1 + 1 / 2 ^ 77)) ^ 256 := by
    have := (Rat.cast_le (K := ℝ)).2 h5; push_cast at this; exact this
  -- `a = 2^(j/256)`, `a^256 = 2^j`; `t = 2^(-j/256) = 1/a`
  set a : ℝ := (2 : ℝ) ^ ((j : ℝ) / 256) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hp : a ^ 256 = 2 ^ j := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ht : (2 : ℝ) ^ (-(j : ℝ) / 256) = 1 / a := by
    rw [ha, neg_div, Real.rpow_neg (by norm_num), one_div]
  have hv0 : (1 / 4 : ℝ) ≤ dq H0 + dq L0 := by linarith only [h1', h3'.1]
  have hu : a * ((q : ℝ) * (1 - 1 / 2 ^ 77)) ≤ 1 := by
    refine le_of_pow256 zero_le_one ?_
    rw [mul_pow, hp, one_pow]; exact h4'
  have hd : 1 ≤ a * (((q : ℝ) + 1 / 2 ^ 90) * (1 + 1 / 2 ^ 77)) := by
    have hq0 : 0 ≤ (q : ℝ) + 1 / 2 ^ 90 := by linarith only [hq2', hv0]
    refine le_of_pow256 (by positivity) ?_
    rw [mul_pow, hp, one_pow]
    exact h5'
  rw [ht, vth, vtl]
  set v : ℝ := (dq H0 : ℝ) + dq L0 with hv
  -- so `w = a·v` is within `2^-76` of `1`
  set w := a * v with hw
  have hlo : w * (1 - 1 / 2 ^ 77 - 1 / 2 ^ 85) ≤ 1 := by
    have : v * (1 - 1 / 2 ^ 77 - 1 / 2 ^ 85) ≤ (q : ℝ) * (1 - 1 / 2 ^ 77) := by
      linarith only [hq1', hq2', hv0]
    have := mul_le_mul_of_nonneg_left this ha0.le
    rw [hw]; linarith only [this, hu]
  have hhi : 1 ≤ w * (1 + 1 / 2 ^ 77 + 1 / 2 ^ 85) := by
    have : ((q : ℝ) + 1 / 2 ^ 90) * (1 + 1 / 2 ^ 77) ≤ v * (1 + 1 / 2 ^ 77 + 1 / 2 ^ 85) := by
      linarith only [hq1', hv0]
    have := mul_le_mul_of_nonneg_left this ha0.le
    rw [hw]; linarith only [this, hd]
  have hw1 : |w - 1| ≤ 1 / 2 ^ 76 := by
    rw [abs_le]; constructor <;> linarith only [hlo, hhi]
  have e1 : v - 1 / a = 1 / a * (w - 1) := by rw [hw]; field_simp
  rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / a), div_eq_mul_one_div (1 / a)]
  exact mul_le_mul_of_nonneg_left hw1 (by positivity)

end Mathri.Erfc
