/-
The promises of the low-accuracy binary32 programs of `Mathri.Pi.F32.RowLow`: `lowFn` and `lowTFn` keep
the accuracy of their kernel (`LowOK`, `LowTOK`), given a slow path that keeps it too.
-/
module

public import Mathri.Pi.F32.RowLow
import Mathri.F32.EFT
import Mathri.F32.Cmp
import Mathri.F32.RoundUlp
import Mathri.F32.Decode
import Mathri.Pi.F32.Red
import Mathri.Pi.F32.Wide

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The kernel `k` of `sinpi`, rounded, is within `2^p` ulps. -/
def LowOK (k : BitVec 32 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {i : BitVec 32} {j : ℕ}, i.toNat = 8 * j → j < 128 → ∀ {r : Binary64}, Fin64 r → |val r| ≤ 1 / 2 ^ 7 →
    ∀ {v : ℝ}, v = Real.sin (Real.pi * (j / 64 + val r)) → 1 / 2 ^ 149 ≤ |v| →
      Acc32 (some p) (rndF (k i r)) v

/-- The kernel `k` of `tanpi`, rounded, is within `2^p` ulps. -/
def LowTOK (k : BitVec 32 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {i : BitVec 32} {j : ℕ}, i.toNat = 4 * j → j < 128 → ∀ {r : Binary64}, Fin64 r → |val r| ≤ 1 / 256 →
    ∀ {A v : ℝ}, A = Real.pi * (j / 128 + val r) → v = Real.tan A → 1 / 2 ^ 149 ≤ |Real.sin A| →
      1 / 2 ^ 149 ≤ |Real.cos A| → |v| ≤ 2 ^ 25 → 1 / 2 ^ 149 ≤ |v| → Acc32 (some p) (rndF (k i r)) v

/-- A binary64 within half an ulp of binary32, rounded, is a faithful binary32. -/
private theorem low_faithful {y : Binary64} {v : ℝ} (fy : Fin64 y) (e : |val y - v| ≤ F32.ulp v / 2)
    (hy : |val y| ≤ 2 ^ 26) : Acc32 (some 0) (rndF y) v := by
  obtain ⟨f, w⟩ := rnd_spec fy (hy.trans (by norm_num))
  refine ⟨f, ?_⟩
  change |F32.val (rndF y) - v| ≤ (2 : ℝ) ^ (0 : ℤ) * F32.ulp v
  rw [w, zpow_zero, one_mul]
  exact F32.faithful e

theorem k3_low : LowOK k3 0 := by
  intro i j hi hj r fr hr v hv hlo
  obtain ⟨g, e⟩ := k3_acc hi hj fr hr hv hlo
  have h1 : |v| ≤ 1 := hv ▸ Real.abs_sin_le_one _
  have hu : F32.ulp v ≤ 2 ^ (-21 : ℤ) := F32.ulp_le_of_le_four (fun h => by
    rw [h, abs_zero] at hlo; norm_num at hlo) (h1.trans (by norm_num))
  refine low_faithful g e ?_
  have a := abs_le_of_sub e
  norm_num at hu ⊢; linarith only [a, h1, hu]

theorem k0T_low : LowTOK k0T 0 := by
  intro i j hi hj r fr hr A v hA hv hs hc hhi hlo
  obtain ⟨g, e⟩ := k0T_acc hi hj fr hr hA hv hs hc hhi hlo
  refine low_faithful g (e.trans ?_) (by have a := abs_le_of_sub e; linarith only [a, hhi])
  have := F32.ulp_ge v
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at this
  linarith only [this, abs_nonneg v]

theorem k2_low : LowOK k2 11 := by
  intro i j hi hj r fr hr v hv hlo
  obtain ⟨g, e⟩ := k2_acc hi hj fr hr hv hlo
  exact low_acc (p := 11) g e (by norm_num) (by norm_num) (by norm_num)
    ((hv ▸ Real.abs_sin_le_one _ : |v| ≤ 1).trans (by norm_num))

theorem k1T_low : LowTOK k1T 10 := by
  intro i j hi hj r fr hr A v hA hv hs hc hhi hlo
  obtain ⟨g, e⟩ := k1T_acc hi hj fr hr hA hv hs hc hhi hlo
  exact low_acc (p := 10) g e (by norm_num) (by norm_num) (by norm_num) hhi

/-- **The fast path** of `sinpi` and `cospi`. -/
private theorem low_main {k : BitVec 32 → Binary64 → Binary64} {p : ℤ} (hk : LowOK k p) {fn : PiFn}
    {x : Binary32} (hx : F32.Fin32 x) (hb : |F32.val x| < if fn = .cos then 32768 else 65536)
    (hlo : 1 / 2 ^ 149 ≤ |rowV fn (F32.val x)|) :
    Acc32 (some p) (rndF (k (rowI fn x) (extF (rowR fn x)))) (rowV fn (F32.val x)) := by
  obtain ⟨K, j, rf, rv, rb, -, hi, hj, hjK⟩ := rowRed_spec hx hb
  obtain ⟨ef, ev⟩ := ext_spec rf
  refine hk hi hj ef (by rw [ev]; exact rb.trans (by norm_num)) ?_ hlo
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K + (if fn = .cos then 32 else 0) - 128 * t :=
    ⟨(K + (if fn = .cos then 32 else 0)) / 128, by omega⟩
  have hjr : (j : ℝ) = K + (if fn = .cos then 32 else 0 : ℤ) - 128 * t := by exact_mod_cast ht
  rw [ev, rv, rowV, hjr]
  rw [← Real.sin_sub_int_mul_two_pi (Real.pi * (F32.val x + if fn = .cos then 1 / 2 else 0)) t]
  congr 1
  split_ifs <;> push_cast <;> ring

/-- **`sinpi`.** -/
theorem lowFn_sin {e : Exp [.u32, .f64, .f32, .f32, .f32] .f64} {k : BitVec 32 → Binary64 → Binary64}
    (he : LowKer e k) {p : ℤ} (hk : LowOK k p) {g : Fn1} (hg : SinPiSpec32 g.run (some p))
    (cold name : String) : SinPiSpec32 (lowFn .sin e g cold name).run (some p) := by
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩ <;> rw [lowFn_run (by decide) he]
  · split_ifs with h1 h2
    · have hb := (row_lt_end hx).1 h1
      have hv := rowV_eq (fn := .sin) (by decide) (F32.val x)
      have := low_main hk hx hb (by rw [hv]; exact (wide_bounds (F32.onGrid_val hx)).1 hn)
      rwa [hv] at this
    · exact hg.1 x hx hn
    · exact hg.1 x hx hn
  · split_ifs with h1 h2
    · exfalso
      rw [row_lt_end hx] at h1
      obtain ⟨K, j, rf, rv, -, hK, -⟩ := rowRed_spec hx h1
      have e : K = n * 64 := by
        have a : |((n * 64 - K : ℤ) : ℝ)| ≤ 1 / 2 := by push_cast; rw [← hn]; exact hK
        have b : ((|n * 64 - K| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith only [a]
        have c : |n * 64 - K| < 1 := by exact_mod_cast b
        have := abs_lt.1 c; omega
      obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
      have h3 := h2.resolve_left (by decide)
      rw [F32.lt_iff zf (F32.abs_fin rf), zv, F32.val_abs rf, rv, hn, e] at h3
      push_cast at h3
      rw [show (n : ℝ) - n * 64 / 64 = 0 by ring, abs_zero] at h3
      exact lt_irrefl _ h3
    · exact hg.2.1 x hx n hn
    · exact hg.2.1 x hx n hn
  · rw [ite_eq_right (row_not_lt_end hx)]
    exact hg.2.2 x hx

/-- The kernel at the zeros of `cospi`, the rows 0 and 64 with `r = ±0`: `+0`. -/
def lowZeroOK (k : BitVec 32 → Binary64 → Binary64) : Bool :=
  [0, 2 ^ 63].all fun z => [0#32, 512#32].all fun i =>
    ExecFloat.Binary.toNatBits (rndF (k i (ExecFloat.Binary.ofNatBits z))) == 0

/-- **`cospi`.** -/
theorem lowFn_cos {e : Exp [.u32, .f64, .f32, .f32, .f32] .f64} {k : BitVec 32 → Binary64 → Binary64}
    (he : LowKer e k) {p : ℤ} (hk : LowOK k p) (hZ : lowZeroOK k = true) {g : Fn1}
    (hg : CosPiSpec32 g.run (some p)) (cold name : String) :
    CosPiSpec32 (lowFn .cos e g cold name).run (some p) := by
  simp only [lowZeroOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hZ
  obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hZ
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩ <;>
    rw [lowFn_run (by decide) he] <;> simp only [true_or, ite_true]
  · split_ifs with h1
    · have hb := (row_lt_end hx).1 h1
      have hv := rowV_eq (fn := .cos) (by decide) (F32.val x)
      have := low_main hk hx hb (by rw [hv]; exact (wide_bounds (F32.onGrid_val hx)).2.1 hn)
      rwa [hv] at this
    · exact hg.1 x hx hn
  · split_ifs with h1
    · rw [row_lt_end hx] at h1
      obtain ⟨K, j, rf, rv, -, hK, hi, hj, hjK⟩ := rowRed_spec hx h1
      have e : K = n * 64 + 32 := by
        have a : |((n * 64 + 32 - K : ℤ) : ℝ)| ≤ 1 / 2 := by
          push_cast
          rw [show (n : ℝ) * 64 + 32 - K = F32.val x * 64 - K by rw [hn]; ring]; exact hK
        have b : ((|n * 64 + 32 - K| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith only [a]
        have c : |n * 64 + 32 - K| < 1 := by exact_mod_cast b
        have := abs_lt.1 c; omega
      have hr0 : F32.val (rowR .cos x) = 0 := by rw [rv, hn, e]; push_cast; ring
      obtain ⟨ef, ev⟩ := ext_spec rf
      rw [hr0] at ev
      have hI : rowI .cos x = 0#32 ∨ rowI .cos x = 512#32 := by
        simp only [ite_true] at hjK
        have : (rowI .cos x).toNat = 0 ∨ (rowI .cos x).toNat = 512 := by omega
        rcases this with h | h
        · exact .inl (BitVec.eq_of_toNat_eq h)
        · exact .inr (BitVec.eq_of_toNat_eq h)
      rcases eq_zero_word ef ev with e | e <;> rcases hI with i | i <;> rw [e, i]
      exacts [z1, z2, z3, z4]
    · exact hg.2.1 x hx n hn
  · rw [ite_eq_right (row_not_lt_end hx)]
    exact hg.2.2 x hx

/-- **`tanpi`.** -/
theorem lowTFn_tan {e : Exp [.u32, .f64, .f32, .f32, .f32] .f64} {k : BitVec 32 → Binary64 → Binary64}
    (he : LowKer e k) {p : ℤ} (hk : LowTOK k p) {g : Fn1} (hg : TanPiSpec32 g.run (some p))
    (cold name : String) : TanPiSpec32 (lowTFn e g cold name).run (some p) := by
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩ <;>
    rw [lowTFn_run he]
  · split_ifs with h1 h2
    · obtain ⟨K, j, rf, rv, rb, -, hi, hj, hjK⟩ := trRed_spec hx ((tr_lt_end hx).1 h1)
      obtain ⟨ef, ev⟩ := ext_spec rf
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K - 128 * t := ⟨K / 128, by omega⟩
      have hjr : (j : ℝ) = K - 128 * t := by exact_mod_cast ht
      have eA : Real.pi * (j / 128 + val (extF (trR x))) = Real.pi * F32.val x - t * Real.pi := by
        rw [ev, rv, hjr]; ring
      have es : |Real.sin (Real.pi * F32.val x - t * Real.pi)| = |Real.sin (Real.pi * F32.val x)| := by
        rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      have ec : |Real.cos (Real.pi * F32.val x - t * Real.pi)| = |Real.cos (Real.pi * F32.val x)| := by
        rw [Real.cos_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      obtain ⟨b1, b2, b3⟩ := wide_bounds (F32.onGrid_val hx)
      obtain ⟨b4, b5⟩ := b3 hn
      exact hk hi hj ef (by rw [ev]; exact rb) eA.symm (Real.tan_sub_int_mul_pi _ _).symm
        (by rw [es]; exact b1 fun n h => hn (2 * n) (by rw [h]; push_cast; ring))
        (by rw [ec]; exact b2 fun n h => hn (2 * n + 1) (by rw [h]; push_cast; ring)) b5 b4
    · exact hg.1 x hx hn
    · exact hg.1 x hx hn
  · split_ifs with h1 h2
    · exact absurd h2 (tr_zero_of_half hx ((tr_lt_end hx).1 h1) (n := 2 * n) (by rw [hn]; push_cast; ring))
    · exact hg.2.1 x hx n hn
    · exact hg.2.1 x hx n hn
  · split_ifs with h1 h2
    · exact absurd h2 (tr_zero_of_half hx ((tr_lt_end hx).1 h1) (n := 2 * n + 1)
        (by rw [hn]; push_cast; ring))
    · exact hg.2.2.1 x hx n hn
    · exact hg.2.2.1 x hx n hn
  · rw [ite_eq_right (tr_not_lt_end hx)]
    exact hg.2.2.2 x hx

end Mathri.Pi
