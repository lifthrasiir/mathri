/-
The operations of the reduction of the two-stage binary64 `atan2` and `atan2pi`, with FMA and
without, on wide operands (up to `2^600`, scaled by `i = 1/B`): `z2Nh`, `z2Nl` the numerator
`As - t·Bs`, `z2Dh`, `z2Dl` the denominator `t·A + B`, `z2Res` the remainder of the quotient.

Without FMA, `t` is a multiple of `2^-24` and the operands are split by clearing the low 27 bits of
their words (`Mathri.NoFma.hi`): the products by `t` are exact, so that `z2Nh` is `RN(As - t·Bs)`
with FMA and without; the rest is off by about `2^-25·2^-53`, relatively to the operands.
-/
module

public import Mathri.F64.Ops
public import Mathri.F64.Split
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats
open Mathri.NoFma (hi hi_spec IsMul)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `RN(As - t·Bs)`. -/
def z2Nh (t As Bs : Binary64) (fm : Bool := true) : Binary64 :=
  if fm then ExecFloat.Binary.fma (-t) Bs As else As - t * hi Bs 27 - t * (Bs - hi Bs 27)

/-- What `z2Nh` misses. -/
def z2Nl (t As Bs : Binary64) (fm : Bool := true) : Binary64 :=
  if fm then As - t * Bs - z2Nh t As Bs - ExecFloat.Binary.fma t Bs (-(t * Bs))
  else As - t * hi Bs 27 - z2Nh t As Bs false - t * (Bs - hi Bs 27)

def z2Dh (t A B : Binary64) (fm : Bool := true) : Binary64 :=
  if fm then ExecFloat.Binary.fma t A B else B + t * A

def z2Dl (t A B : Binary64) (fm : Bool := true) : Binary64 :=
  if fm then ExecFloat.Binary.fma t A (B - z2Dh t A B)
  else B - z2Dh t A B false + t * hi A 27 + t * (A - hi A 27)

/-- `n - z·d` without FMA, for a small remainder. -/
def z2Rem (z n d : Binary64) : Binary64 :=
  n - hi z 27 * hi d 27 - hi z 27 * (d - hi d 27) - (z - hi z 27) * d

/-- `n - z·d`, with FMA and without. -/
def z2Rem1 (fm : Bool) (z n d : Binary64) : Binary64 :=
  if fm then ExecFloat.Binary.fma (-z) d n else z2Rem z n d

/-- The remainder of `zh`. -/
def z2Res (zh nh nl dh dl : Binary64) (fm : Bool := true) : Binary64 :=
  if fm then ExecFloat.Binary.fma (-zh) dh nh + ExecFloat.Binary.fma (-zh) dl nl
  else z2Rem zh nh dh + (nl - zh * dl)

/-! ## Rounded operations on wide operands -/

section
variable {a b c : Binary64} {i : ℝ}

/-- `v` is `RN(z)`, up to scale. -/
def Rn (v z : ℝ) : Prop := |v - z| ≤ u * |z| + η

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 1000) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

theorem w_fma (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ 1000) : Fin64 (ExecFloat.Binary.fma a b c) ∧
      Rn (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c) := by
  have f := fma_fin ha hb hc (big h)
  exact ⟨f, by unfold Rn; rw [fma_val f]; exact roundAt_err _⟩

theorem w_mul (ha : Fin64 a) (hb : Fin64 b) (h : |val a * val b| ≤ 2 ^ 1000) :
    Fin64 (a * b) ∧ Rn (val (a * b)) (val a * val b) := by
  have f := mul_fin ha hb (big h)
  exact ⟨f, by unfold Rn; rw [mul_val f]; exact roundAt_err _⟩

theorem w_add (ha : Fin64 a) (hb : Fin64 b) (h : |val a + val b| ≤ 2 ^ 1000) :
    Fin64 (a + b) ∧ Rn (val (a + b)) (val a + val b) := by
  have f := add_fin ha hb (big h)
  exact ⟨f, by unfold Rn; rw [add_val f]; exact roundAt_err _⟩

theorem w_sub (ha : Fin64 a) (hb : Fin64 b) (h : |val a - val b| ≤ 2 ^ 1000) :
    Fin64 (a - b) ∧ Rn (val (a - b)) (val a - val b) := by
  have f := sub_fin ha hb (big h)
  exact ⟨f, by unfold Rn; rw [sub_val f]; exact roundAt_err _⟩

theorem w_div (ha : Fin64 a) (hb : Fin64 b) (h0 : val b ≠ 0) (h : |val a / val b| ≤ 2 ^ 1000) :
    Fin64 (a / b) ∧ Rn (val (a / b)) (val a / val b) := by
  have f := div_fin ha hb h0 (big h)
  exact ⟨f, by unfold Rn; rw [div_val hb f]; exact roundAt_err _⟩

/-- An exact product. -/
theorem w_mul_exact (ha : Fin64 a) (hb : Fin64 b) (h : |val a * val b| ≤ 2 ^ 1000)
    (hg : OnGrid (val a * val b)) : Fin64 (a * b) ∧ val (a * b) = val a * val b := by
  have f := mul_fin ha hb (big h)
  exact ⟨f, by rw [mul_val f]; exact roundAt_of_onGrid hg⟩

/-- An exact difference. -/
theorem w_sub_exact (ha : Fin64 a) (hb : Fin64 b) (h : |val a - val b| ≤ 2 ^ 1000)
    (hg : OnGrid (val a - val b)) : Fin64 (a - b) ∧ val (a - b) = val a - val b := by
  have f := sub_fin ha hb (big h)
  exact ⟨f, sub_exact f hg⟩

private theorem η_wide : η * 2 ^ 600 ≤ 1 / 2 ^ 400 := by
  rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by rw [zpow_neg]; norm_cast; rw [one_div],
    show (2 : ℝ) ^ 600 = 2 ^ (600 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem sc_aux {v z i e : ℝ} (h : |v - z| ≤ 1 / 9007199254740992 * |z| + e) (h0 : 0 ≤ i)
    (he : e * i ≤ 1 / 2 ^ 400) :
    |v * i - z * i| ≤ 1 / 9007199254740992 * |z * i| + 1 / 2 ^ 400 := by
  have k := mul_le_mul_of_nonneg_right h h0
  rw [← sub_mul, abs_mul, abs_mul, abs_of_nonneg h0]
  linarith only [k, he]

/-- Scaled by `i ≤ 2^600`. -/
theorem Rn.sc {v z : ℝ} (h : Rn v z) (h0 : 0 ≤ i) (h1 : i ≤ 2 ^ 600) :
    |v * i - z * i| ≤ 1 / 9007199254740992 * |z * i| + 1 / 2 ^ 400 := by
  unfold Rn at h
  rw [u_eq] at h
  exact sc_aux h h0 ((mul_le_mul_of_nonneg_left h1 (two_zpow_pos _).le).trans η_wide)

end

/-- A bound on a scaled value, on the value. -/
theorem unsc {v b i M : ℝ} (hb : 0 < b) (hib : i * b = 1) (hb1 : b ≤ 2 ^ 600)
    (hM : M ≤ 2 ^ 400) (h : |v * i| ≤ M) : |v| ≤ 2 ^ 1000 := by
  have e : |v| = |v * i| * b := by
    have h2 : v = v * i * b := by rw [mul_assoc, hib, mul_one]
    calc |v| = |v * i * b| := by rw [← h2]
      _ = _ := by rw [abs_mul, abs_of_pos hb]
  rw [e]
  calc |v * i| * b ≤ 2 ^ 400 * 2 ^ 600 := mul_le_mul (h.trans hM) hb1 hb.le (by positivity)
    _ = 2 ^ 1000 := by rw [← pow_add]

/-! ## Scaled operations -/

/-- The scale `i = 1/b`. -/
structure Sc (b i : ℝ) : Prop where
  b0 : 0 < b
  ib : i * b = 1
  i1 : i ≤ 2 ^ 600
  b1 : b ≤ 2 ^ 600

namespace Sc
variable {b i : ℝ} {x y : Binary64} {X Y : ℝ}

theorem i0 (S : Sc b i) : 0 < i := by
  by_contra h
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) S.b0.le
  linarith only [this, S.ib]

theorem sub (S : Sc b i) (fx : Fin64 x) (fy : Fin64 y) (ex : val x * i = X) (ey : val y * i = Y)
    (h : |X - Y| ≤ 2 ^ 60) : Fin64 (x - y) ∧
      |val (x - y) * i - (X - Y)| ≤ 1 / 9007199254740992 * |X - Y| + 1 / 2 ^ 400 := by
  have e : (val x - val y) * i = X - Y := by rw [sub_mul, ex, ey]
  obtain ⟨f, r⟩ := w_sub fx fy (unsc S.b0 S.ib S.b1 (M := 2 ^ 60)
    (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by rw [e]; exact h))
  have := r.sc S.i0.le S.i1
  rw [e] at this
  exact ⟨f, this⟩

theorem add (S : Sc b i) (fx : Fin64 x) (fy : Fin64 y) (ex : val x * i = X) (ey : val y * i = Y)
    (h : |X + Y| ≤ 2 ^ 60) : Fin64 (x + y) ∧
      |val (x + y) * i - (X + Y)| ≤ 1 / 9007199254740992 * |X + Y| + 1 / 2 ^ 400 := by
  have e : (val x + val y) * i = X + Y := by rw [add_mul, ex, ey]
  obtain ⟨f, r⟩ := w_add fx fy (unsc S.b0 S.ib S.b1 (M := 2 ^ 60)
    (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by rw [e]; exact h))
  have := r.sc S.i0.le S.i1
  rw [e] at this
  exact ⟨f, this⟩

/-- A product with an unscaled factor. -/
theorem mul (S : Sc b i) (fx : Fin64 x) (fy : Fin64 y) (ey : val y * i = Y)
    (h : |val x * Y| ≤ 2 ^ 60) : Fin64 (x * y) ∧
      |val (x * y) * i - val x * Y| ≤ 1 / 9007199254740992 * |val x * Y| + 1 / 2 ^ 400 := by
  have e : val x * val y * i = val x * Y := by rw [mul_assoc, ey]
  obtain ⟨f, r⟩ := w_mul fx fy (unsc S.b0 S.ib S.b1 (M := 2 ^ 60)
    (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by rw [e]; exact h))
  have := r.sc S.i0.le S.i1
  rw [e] at this
  exact ⟨f, this⟩

theorem sub_ex (S : Sc b i) (fx : Fin64 x) (fy : Fin64 y) (ex : val x * i = X) (ey : val y * i = Y)
    (h : |X - Y| ≤ 2 ^ 60) (hg : OnGrid (val x - val y)) :
    Fin64 (x - y) ∧ val (x - y) * i = X - Y := by
  obtain ⟨f, -⟩ := S.sub fx fy ex ey h
  exact ⟨f, by rw [sub_exact f hg, sub_mul, ex, ey]⟩

theorem mul_ex (S : Sc b i) (fx : Fin64 x) (fy : Fin64 y) (ey : val y * i = Y)
    (h : |val x * Y| ≤ 2 ^ 60) (hg : OnGrid (val x * val y)) :
    Fin64 (x * y) ∧ val (x * y) * i = val x * Y := by
  obtain ⟨f, -⟩ := S.mul fx fy ey h
  exact ⟨f, by rw [mul_exact f hg, mul_assoc, ey]⟩

end Sc

/-! ## The split -/

/-- The two parts of a normal `a` in the binade of `2^E`: multiples of `2^(E-26)` and `2^(E-52)`. -/
structure Split27 (a : Binary64) (E : ℤ) : Prop where
  E0 : -900 ≤ E
  lo : (2 : ℝ) ^ E ≤ |val a|
  hi : |val a| < (2 : ℝ) ^ (E + 1)
  fh : Fin64 (Mathri.NoFma.hi a 27)
  fl : Fin64 (a - Mathri.NoFma.hi a 27)
  vl : val (a - Mathri.NoFma.hi a 27) = val a - val (Mathri.NoFma.hi a 27)
  bl : |val a - val (Mathri.NoFma.hi a 27)| ≤ 1 / 2 ^ 25 * |val a|
  bh : |val (Mathri.NoFma.hi a 27)| ≤ |val a|
  mh : IsMul (E - 26) (val (Mathri.NoFma.hi a 27))
  ml : IsMul (E - 52) (val a - val (Mathri.NoFma.hi a 27))
  sh : ∃ M e : ℤ, val (Mathri.NoFma.hi a 27) = M * 2 ^ e ∧ |M| < 2 ^ 26 ∧ E - 27 ≤ e

theorem split27 {a : Binary64} (fa : Fin64 a) (h : 2 ^ (-900 : ℤ) ≤ |val a|)
    (h' : |val a| ≤ 2 ^ 1000) : ∃ E, Split27 a E := by
  have h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val a| :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h
  have ha0 : val a ≠ 0 := by
    intro h'; rw [h', abs_zero] at h; exact absurd h (not_le.2 (two_zpow_pos _))
  obtain ⟨E, E1, E2⟩ := exists_binade ha0
  have hE : -900 ≤ E := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt E2); omega
  obtain ⟨fh, ⟨M, e, hM, hMb, -⟩, hg, hl, hh⟩ := hi_spec fa (.inr h0) 27 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hl
  have ha := abs_nonneg (val a)
  have fl := sub_fin fa fh (big (show |val a - val (Mathri.NoFma.hi a 27)| ≤ 2 ^ 1000 by
    linarith only [hl, ha, h']))
  have h1 : (2 : ℝ) ^ (E - 1) ≤ |val (Mathri.NoFma.hi a 27)| := by
    have k := abs_sub_abs_le_abs_sub (val a) (val (Mathri.NoFma.hi a 27))
    rw [zpow_sub_one₀ (by norm_num)]
    linarith only [k, hl, E1, ha]
  have mh : IsMul (E - 26) (val (Mathri.NoFma.hi a 27)) :=
    Mathri.NoFma.isMul_split (n := 26) hM (by simpa using hMb) h1 (by push_cast; omega)
  have ma : IsMul (E - 52) (val a) := exists_int_of_le (onGrid_val fa) E E1
  refine ⟨E, hE, E1, E2, fh, fl, sub_exact fl hg, hl, hh, mh, ma.sub (mh.mono (by omega)), M, e, hM,
    by simpa using hMb, ?_⟩
  by_contra hc
  push Not at hc
  have hM' : |(M : ℝ)| < 2 ^ 26 := by rw [← Int.cast_abs]; exact_mod_cast (by simpa using hMb)
  have k : |val (Mathri.NoFma.hi a 27)| < 2 ^ (e + 26) := by
    rw [hM, abs_mul, abs_of_pos (two_zpow_pos e), zpow_add₀ (by norm_num), mul_comm]
    exact mul_lt_mul_of_pos_left (by simpa using hM') (two_zpow_pos e)
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_lt k)
  omega

namespace Split27
variable {a b t : Binary64} {E F : ℤ}

/-- **The products** by a multiple of `2^-24` are exact. -/
theorem mul_hi (h : Split27 a E) (ht : IsMul (-24) (val t)) (t1 : |val t| ≤ 1) :
    OnGrid (val t * val (Mathri.NoFma.hi a 27)) := by
  refine Mathri.NoFma.onGrid_isMul (K := -24 + (E - 26)) (B := |val a|) (by have := h.E0; omega)
    (ht.mul h.mh) ?_ (h.hi.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega)))
  rw [abs_mul]
  have := mul_le_mul t1 h.bh (abs_nonneg _) (by norm_num); linarith only [this]

theorem mul_lo (h : Split27 a E) (ht : IsMul (-24) (val t)) (t1 : |val t| ≤ 1) :
    OnGrid (val t * val (a - Mathri.NoFma.hi a 27)) := by
  rw [h.vl]
  refine Mathri.NoFma.onGrid_isMul (K := -24 + (E - 52)) (B := 1 / 2 ^ 25 * |val a|)
    (by have := h.E0; omega) (ht.mul h.ml) ?_ ?_
  · rw [abs_mul]
    have := mul_le_mul t1 h.bl (abs_nonneg _) (by norm_num); linarith only [this]
  · have k := h.hi
    rw [show -24 + (E - 52) + 53 = E + 1 + (-24) by ring, zpow_add₀ (by norm_num)]
    have hp := two_zpow_pos (E + 1)
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
    linarith only [k, hp]

/-- The product of two high parts is exact. -/
theorem mul_hh (h : Split27 a E) (g : Split27 b F) (hEF : -1000 ≤ E + F) :
    OnGrid (val (Mathri.NoFma.hi a 27) * val (Mathri.NoFma.hi b 27)) := by
  obtain ⟨M, e, h1, h2, h3⟩ := h.sh
  obtain ⟨N, f, g1, g2, g3⟩ := g.sh
  refine ⟨M * N, e + f, ?_, ?_, by omega⟩
  · rw [h1, g1, zpow_add₀ (by norm_num)]; push_cast; ring
  · rw [abs_mul]
    have := mul_lt_mul'' h2 g2 (abs_nonneg _) (abs_nonneg _)
    norm_num at this ⊢; omega

end Split27

theorem p900 : (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 := by
  rw [zpow_neg]; norm_cast; rw [one_div]

theorem p600 : (2 : ℝ) ^ (-600 : ℤ) = 1 / 2 ^ 600 := by
  rw [zpow_neg]; norm_cast; rw [one_div]

/-- A value over `b`, from its scaled value. -/
theorem of_sc {v b i M : ℝ} (S : Sc b i) (h : M ≤ |v * i|) : M * b ≤ |v| := by
  have e : |v| = |v * i| * b := by
    have h2 : v = v * i * b := by rw [mul_assoc, S.ib, mul_one]
    calc |v| = |v * i * b| := by rw [← h2]
      _ = _ := by rw [abs_mul, abs_of_pos S.b0]
  rw [e]; exact mul_le_mul_of_nonneg_right h S.b0.le

/-- Operands of ordinary size, for the split. -/
theorem sc_split {a : Binary64} {b i : ℝ} (S : Sc b i) (hb0 : 1 / 2 ^ 600 ≤ b)
    (fa : Fin64 a) (h1 : 1 / 2 ^ 200 ≤ |val a * i|) (h2 : |val a * i| ≤ 2 ^ 60) :
    ∃ E, Split27 a E := by
  refine split27 fa ?_ (unsc S.b0 S.ib S.b1 (pow_le_pow_right₀ (by norm_num) (by norm_num)) h2)
  rw [p900]
  refine le_trans ?_ (of_sc S h1)
  calc (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 600) := by
        rw [one_div_mul_one_div, ← pow_add]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    _ ≤ _ := mul_le_mul_of_nonneg_left hb0 (by positivity)

/-- The scaled parts of a split. -/
theorem sc_parts {a : Binary64} {b i : ℝ} {E : ℤ} (S : Sc b i) (h : Split27 a E) :
    val (a - Mathri.NoFma.hi a 27) * i = val a * i - val (Mathri.NoFma.hi a 27) * i ∧
      |val a * i - val (Mathri.NoFma.hi a 27) * i| ≤ 1 / 2 ^ 25 * |val a * i| := by
  refine ⟨by rw [h.vl, sub_mul], ?_⟩
  rw [← sub_mul, abs_mul, abs_mul, abs_of_pos S.i0]
  have := mul_le_mul_of_nonneg_right h.bl S.i0.le
  linarith only [this]

end Mathri.Atan2
