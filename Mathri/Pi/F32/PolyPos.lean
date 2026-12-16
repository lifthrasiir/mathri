/-
The positive path `pqPos` of the binary32 `pN` `sinpi`, `cospi`, `tanpi` (`Mathri.Pi.F32.PolyFn`)
on `0 ≤ a < 2^24`: within `2^p` ulp off the special points, and the IEEE words at them.

What the kernels must give (`PQKerOK`), with `|r| ≤ 1/4`:

* `ks`: exactly `0` at `r = 0`, and `sin(πr)` within `εs` relative for `|r| ≥ 2^-39` (every
  nonzero `r` of the reduction at `a ≥ 2^-16` is);
* `kc`: exactly `1` at `r = 0`, and `cos(πr)` within `εc` relative and `εa` absolute.

Then (`PQBound`) `sinpi` and `cospi` are within `max(εs, εa)·2^24` ulp, as `cos(πr) ≥ 1/2` has an
ulp of at least `2^-24`; `tanpi` within `(εs + εc)·2^24 + 2` ulp, the division adding one rounding.
The path `a·PI` below `2^-16` is within `2` ulp of `sin(πa)` and `4` of `tan(πa)`.
-/
module

public import Mathri.Pi.F32.PolyFn
public import Mathri.Pi.F32.CR.TMD
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.Value
import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Pi

open Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

-- `nf`: with an FMA (`false`) or without (`true`); the reduction's values are the same
-- (`Mathri.Pi.pq_spec`).
variable {nf : Bool}

/-- What the program needs of its kernels. -/
structure PQKerOK (ks kc : Binary32 → Binary32) (εs εc εa : ℝ) : Prop where
  s0 : ∀ r : Binary32, Fin32 r → val r = 0 → Fin32 (ks r) ∧ val (ks r) = 0
  s : ∀ r : Binary32, Fin32 r → (2 : ℝ) ^ (-39 : ℤ) ≤ |val r| → |val r| ≤ 1 / 4 →
    Fin32 (ks r) ∧ |val (ks r) - Real.sin (Real.pi * val r)| ≤ εs * |Real.sin (Real.pi * val r)|
  c : ∀ r : Binary32, Fin32 r → |val r| ≤ 1 / 4 →
    Fin32 (kc r) ∧ |val (kc r) - Real.cos (Real.pi * val r)| ≤ εc * |Real.cos (Real.pi * val r)| ∧
      |val (kc r) - Real.cos (Real.pi * val r)| ≤ εa
  c0 : ∀ r : Binary32, Fin32 r → val r = 0 → val (kc r) = 1
  εs0 : 0 ≤ εs
  εs1 : εs ≤ 2 ^ (-20 : ℤ)
  εc0 : 0 ≤ εc
  εc1 : εc ≤ 2 ^ (-20 : ℤ)
  εa0 : 0 ≤ εa

/-- The accuracy `2^p` that the kernels' bounds give. -/
def PQBound (εs εc εa : ℝ) : PiFn → ℤ → Prop
  | .sin, p => εs * 2 ^ 24 ≤ 2 ^ p ∧ εa * 2 ^ 24 ≤ 2 ^ p ∧ (2 : ℝ) ≤ 2 ^ p
  | .cos, p => εs * 2 ^ 24 ≤ 2 ^ p ∧ εa * 2 ^ 24 ≤ 2 ^ p
  | .tan, p => (εs + εc) * 2 ^ 24 + 2 ≤ 2 ^ p ∧ (4 : ℝ) ≤ 2 ^ p

/-- `PI`, the binary32 `π`. -/
def wPI32 : Nat := 0x40490fdb

/-! ## Words and signs -/

private theorem zero_dec : Fin32 (ExecFloat.Binary.ofNatBits 0 : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits 0 : Binary32) = ((0 : ℚ) : ℝ) :=
        F32.of_decodes (by decide +kernel)

private theorem nzero_dec : Fin32 (ExecFloat.Binary.ofNatBits (2 ^ 31) : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits (2 ^ 31) : Binary32) = ((0 : ℚ) : ℝ) :=
        F32.of_decodes (by decide +kernel)

/-- A finite binary32 zero is the word `0` or `2^31`. -/
private theorem eq_zero_word32 {t : Binary32} (ht : Fin32 t) (h0 : val t = 0) :
    t = ExecFloat.Binary.ofNatBits 0 ∨ t = ExecFloat.Binary.ofNatBits (2 ^ 31) := by
  obtain ⟨zf, zv⟩ := zero_dec
  obtain ⟨nf, nv⟩ := nzero_dec
  push_cast at zv nv
  cases hs : (Configured.Family.toModel t).signBit
  · left
    apply Configured.Family.toModel_injective
    exact Model.eq_of_toReal_eq ht zf (h0.trans zv.symm) (fun _ => hs.trans (by decide +kernel))
  · right
    apply Configured.Family.toModel_injective
    exact Model.eq_of_toReal_eq ht nf (h0.trans nv.symm) (fun _ => hs.trans (by decide +kernel))

set_option maxRecDepth 8000 in
/-- `x + (+0)`: the same value, and `+0` at a zero. -/
private theorem add_zero_spec {x : Binary32} (hx : Fin32 x) (hx2 : |val x| ≤ 2) :
    Fin32 (x + ExecFloat.Binary.ofNatBits 0) ∧ val (x + ExecFloat.Binary.ofNatBits 0) = val x ∧
      (val x = 0 → ExecFloat.Binary.toNatBits (x + ExecFloat.Binary.ofNatBits 0) = 0) := by
  obtain ⟨zf, zv⟩ := zero_dec
  push_cast at zv
  have hf : Fin32 (x + ExecFloat.Binary.ofNatBits 0) := add_fin hx zf (by
    rw [zv, add_zero]; exact hx2.trans (by norm_num))
  refine ⟨hf, by rw [add_val hf, zv, add_zero, roundAt_of_onGrid (onGrid_val hx)], fun h0 => ?_⟩
  rcases eq_zero_word32 hx h0 with e | e <;> subst e <;> decide +kernel

private theorem mask30 (x : BitVec 32) : ((x <<< 30) &&& 0x80000000#32) =
    if x.toNat / 2 % 2 = 1 then 0x80000000#32 else 0#32 := by
  have e : x <<< 30 = BitVec.ofNat 32 (x <<< 30).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e, F32.sign_mask32 _ (BitVec.isLt _), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have := x.isLt
  split_ifs with h1 h2 h2 <;> first | rfl | (norm_num at h1 h2; omega)

private theorem sel_eq (q u v j : _) : pqSel q u v j =
    (if (q + j).toNat / 2 % 2 = 1 then -(if q.toNat % 2 = 0 then u else v)
      else (if q.toNat % 2 = 0 then u else v)) + ExecFloat.Binary.ofNatBits 0 := by
  unfold pqSel
  have h1 : ((q &&& 1#32).toNat < (1#32).toNat) = (q.toNat % 2 = 0) := by
    rw [BitVec.toNat_and]
    simp only [BitVec.toNat_ofNat]
    rw [show (1 : ℕ) % 2 ^ 32 = 1 by norm_num, Nat.and_one_is_mod]
    apply propext; omega
  simp only [h1, mask30]
  generalize (if q.toNat % 2 = 0 then u else v) = w
  have hd := F32.bits32_lt w
  split_ifs
  · exact congrArg (· + _) (F32.ofNatBits_xor_sign w)
  · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, ExecFloat.Binary.ofNatBits_toNatBits]

private theorem signed_spec (b : Prop) [Decidable b] {w : Binary32} (hw : Fin32 w) (hw2 : |val w| ≤ 2) :
    Fin32 ((if b then -w else w) + ExecFloat.Binary.ofNatBits 0) ∧
      val ((if b then -w else w) + ExecFloat.Binary.ofNatBits 0) = (if b then -val w else val w) ∧
      (val ((if b then -w else w) + ExecFloat.Binary.ofNatBits 0) = 0 →
        ExecFloat.Binary.toNatBits ((if b then -w else w) + ExecFloat.Binary.ofNatBits 0) = 0) := by
  have hw' : Fin32 (if b then -w else w) := by split_ifs; exacts [neg_fin hw, hw]
  have hv' : val (if b then -w else w) = if b then -val w else val w := by
    split_ifs; exacts [val_neg hw, rfl]
  obtain ⟨h1, h2, h3⟩ := add_zero_spec hw' (by rw [hv']; split_ifs <;> simpa using hw2)
  exact ⟨h1, h2.trans hv', fun h0 => h3 (h2 ▸ h0)⟩

private theorem sel_spec (q j : BitVec 32) (u v : Binary32) (hw : Fin32 (if q.toNat % 2 = 0 then u else v))
    (hw2 : |val (if q.toNat % 2 = 0 then u else v)| ≤ 2) :
    Fin32 (pqSel q u v j) ∧ val (pqSel q u v j) =
      (if (q + j).toNat / 2 % 2 = 1 then -val (if q.toNat % 2 = 0 then u else v)
        else val (if q.toNat % 2 = 0 then u else v)) ∧
      (val (pqSel q u v j) = 0 → ExecFloat.Binary.toNatBits (pqSel q u v j) = 0) := by
  rw [sel_eq]
  exact signed_spec _ hw hw2

/-! ## The reduced path -/

/-- **The quadrant identities**: `sin` and `cos` at `N/2 + r` from those at `r`, by `Q = N mod 4`. -/
private theorem quad (N : ℤ) (Q : ℕ) (hQ : (Q : ℤ) = N % 4) (r : ℝ) :
    Real.sin (Real.pi * (N / 2 + r)) =
      (if Q / 2 = 1 then -(if Q % 2 = 0 then Real.sin (Real.pi * r) else Real.cos (Real.pi * r))
        else (if Q % 2 = 0 then Real.sin (Real.pi * r) else Real.cos (Real.pi * r))) ∧
    Real.cos (Real.pi * (N / 2 + r)) =
      (if (Q + 1) % 4 / 2 = 1 then -(if Q % 2 = 0 then Real.cos (Real.pi * r) else Real.sin (Real.pi * r))
        else (if Q % 2 = 0 then Real.cos (Real.pi * r) else Real.sin (Real.pi * r))) := by
  have hN : N = 4 * (N / 4) + Q := by omega
  have hQ4 : Q < 4 := by omega
  have e : Real.pi * (N / 2 + r) = Real.pi * r + Q * (Real.pi / 2) + ((N / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    have : (N : ℝ) = 4 * ((N / 4 : ℤ) : ℝ) + (Q : ℝ) := by exact_mod_cast hN
    rw [this]; ring
  rw [e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  generalize Real.pi * r = x
  interval_cases Q
  · simp
  · simp [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  · simp only [Nat.cast_ofNat]
    rw [show x + 2 * (Real.pi / 2) = x + Real.pi by ring, Real.sin_add_pi, Real.cos_add_pi]
    simp
  · simp only [Nat.cast_ofNat]
    rw [show x + 3 * (Real.pi / 2) = (x + Real.pi) + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two, Real.sin_add_pi, Real.cos_add_pi]
    simp

/-- A nonzero `r = a - N/2` at `a ≥ 2^-16` is at least `2^-39`. -/
private theorem r_ge {a : Binary32} (ha : Fin32 a) (h16 : (2 : ℝ) ^ (-16 : ℤ) ≤ val a) {N : ℤ} {r : ℝ}
    (he : val a = N / 2 + r) (hr0 : r ≠ 0) : (2 : ℝ) ^ (-39 : ℤ) ≤ |r| := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val ha) (-16)
    (by rw [abs_of_pos (lt_of_lt_of_le (by positivity) h16)]; exact h16)
  refine ge_of_mul_pow (z := n - N * 2 ^ 38) ?_ hr0
  have e : r = val a - N / 2 := by linarith
  rw [e, hn]; push_cast; norm_num; ring

/-- The sine kernel off `0`. -/
private theorem ks_acc {ks kc : Binary32 → Binary32} {εs εc εa : ℝ} (hK : PQKerOK ks kc εs εc εa)
    {r : Binary32} (hr : Fin32 r) (h39 : (2 : ℝ) ^ (-39 : ℤ) ≤ |val r|) (h4 : |val r| ≤ 1 / 4) :
    Fin32 (ks r) ∧ |val (ks r)| ≤ 2 ∧
      |val (ks r) - Real.sin (Real.pi * val r)| ≤ εs * |Real.sin (Real.pi * val r)| ∧
      |val (ks r) - Real.sin (Real.pi * val r)| ≤ εs * 2 ^ 24 * ulp (Real.sin (Real.pi * val r)) := by
  obtain ⟨hf, he⟩ := hK.s r hr h39 h4
  have hS1 := Real.abs_sin_le_one (Real.pi * val r)
  have hε1 : εs ≤ 1 := hK.εs1.trans (by norm_num)
  have hp : εs * |Real.sin (Real.pi * val r)| ≤ εs := mul_le_of_le_one_right hK.εs0 hS1
  refine ⟨hf, ?_, he, he.trans ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (ks r)) (Real.sin (Real.pi * val r))
    linarith only [this, he, hp, hS1, hε1]
  · have hu := ulp_ge (Real.sin (Real.pi * val r))
    have := mul_le_mul_of_nonneg_left hu (by have := hK.εs0; positivity : (0 : ℝ) ≤ εs * 2 ^ 24)
    calc εs * |Real.sin (Real.pi * val r)| = εs * 2 ^ 24 * (2 ^ (-24 : ℤ) * |Real.sin (Real.pi * val r)|) := by
          rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; ring
      _ ≤ _ := this

/-- `cos(πr) ≥ 1/2` for `|r| ≤ 1/4`. -/
private theorem cos_half {r : ℝ} (h4 : |r| ≤ 1 / 4) : 1 / 2 ≤ Real.cos (Real.pi * r) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi * r)
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have h1 : |Real.pi * r| ≤ 0.79 := by
    rw [abs_mul, abs_of_pos hp0]
    nlinarith [abs_nonneg r]
  have h2 : (Real.pi * r) ^ 2 ≤ 0.79 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith

/-- The cosine kernel. -/
private theorem kc_acc {ks kc : Binary32 → Binary32} {εs εc εa : ℝ} (hK : PQKerOK ks kc εs εc εa)
    {r : Binary32} (hr : Fin32 r) (h4 : |val r| ≤ 1 / 4) :
    Fin32 (kc r) ∧ |val (kc r)| ≤ 2 ∧
      |val (kc r) - Real.cos (Real.pi * val r)| ≤ εc * |Real.cos (Real.pi * val r)| ∧
      |val (kc r) - Real.cos (Real.pi * val r)| ≤ εa * 2 ^ 24 * ulp (Real.cos (Real.pi * val r)) ∧
      1 / 2 ≤ |Real.cos (Real.pi * val r)| := by
  obtain ⟨hf, he, ha⟩ := hK.c r hr h4
  have hC1 := Real.abs_cos_le_one (Real.pi * val r)
  have hC2 : 1 / 2 ≤ |Real.cos (Real.pi * val r)| := (cos_half h4).trans (le_abs_self _)
  have hε1 : εc ≤ 1 := hK.εc1.trans (by norm_num)
  have hp : εc * |Real.cos (Real.pi * val r)| ≤ εc := mul_le_of_le_one_right hK.εc0 hC1
  refine ⟨hf, ?_, he, ha.trans ?_, hC2⟩
  · have := abs_sub_abs_le_abs_sub (val (kc r)) (Real.cos (Real.pi * val r))
    linarith only [this, he, hp, hC1, hε1]
  · have hu : (2 : ℝ) ^ ((-1 : ℤ) - 23) ≤ ulp (Real.cos (Real.pi * val r)) :=
      ulp_ge_pow (by rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; exact hC2)
    have := mul_le_mul_of_nonneg_left hu (by have := hK.εa0; positivity : (0 : ℝ) ≤ εa * 2 ^ 24)
    calc εa = εa * 2 ^ 24 * 2 ^ ((-1 : ℤ) - 23) := by norm_num; ring
      _ ≤ _ := this

/-- A signed value against the same sign of the exact value. -/
private theorem acc_sign {y : Binary32} (hy : Fin32 y) (b : Prop) [Decidable b] {x X B : ℝ} {p : ℤ}
    (hv : val y = if b then -x else x) (he : |x - X| ≤ B * ulp X) (hB : B ≤ 2 ^ p) :
    Acc32 (some p) y (if b then -X else X) := by
  refine ⟨hy, ?_⟩
  have h : |x - X| ≤ 2 ^ p * ulp X := he.trans (mul_le_mul_of_nonneg_right hB (Sin.ulp_nonneg32 _))
  rw [hv]
  split_ifs
  · rw [Sin.ulp_neg, show -x - -X = -(x - X) by ring, abs_neg]; exact h
  · exact h

/-- The same for a relative bound. -/
private theorem rel_sign (b : Prop) [Decidable b] {x X e : ℝ} (h : |x - X| ≤ e * |X|) :
    |(if b then -x else x) - (if b then -X else X)| ≤ e * |if b then -X else X| := by
  split_ifs
  · rw [show -x - -X = -(x - X) by ring, abs_neg, abs_neg]; exact h
  · exact h

private theorem bit1_add0 (q : BitVec 32) : ((q + 0#32).toNat / 2 % 2 = 1) = (q.toNat % 4 / 2 = 1) := by
  rw [BitVec.add_zero]; apply propext; omega

private theorem bit1_add1 (q : BitVec 32) : ((q + 1#32).toNat / 2 % 2 = 1) = ((q.toNat % 4 + 1) % 4 / 2 = 1) := by
  rw [BitVec.toNat_add]
  have := q.isLt
  simp only [BitVec.toNat_ofNat]
  apply propext; omega

/-- **`sinpi` on the reduced path.** -/
private theorem main_sin {ks kc : Binary32 → Binary32} {εs εc εa : ℝ} (hK : PQKerOK ks kc εs εc εa) {p : ℤ}
    (hb1 : εs * 2 ^ 24 ≤ 2 ^ p) (hb2 : εa * 2 ^ 24 ≤ 2 ^ p) {a : Binary32} (ha : Fin32 a)
    (h16 : (2 : ℝ) ^ (-16 : ℤ) ≤ val a) (h23 : val a < 2 ^ 23) (hns : ∀ n : ℤ, val a ≠ n) :
    Acc32 (some p) (pqMain nf ks kc .sin a) (Real.sin (Real.pi * val a)) := by
  obtain ⟨hrf, hr4, N, hav, hQ, -⟩ := pq_spec nf ha (le_trans (by positivity) h16) h23
  obtain ⟨hs, -⟩ := quad N _ hQ (val (pqR nf a))
  have hQ' := hQ
  rw [hav, hs]
  show Acc32 _ (pqSel (pqQ nf a) (ks (pqR nf a)) (kc (pqR nf a)) 0#32) _
  by_cases hE : (pqQ nf a).toNat % 2 = 0
  · have hr0 : val (pqR nf a) ≠ 0 := by
      intro h0
      obtain ⟨n, rfl⟩ : ∃ n, N = 2 * n := ⟨N / 2, by omega⟩
      exact hns n (by rw [hav, h0]; push_cast; ring)
    obtain ⟨kf, k2, -, ke⟩ := ks_acc hK hrf (r_ge ha h16 hav hr0) hr4
    obtain ⟨sf, sv, -⟩ := sel_spec (pqQ nf a) 0#32 (ks (pqR nf a)) (kc (pqR nf a)) (by rw [ite_eq_left hE]; exact kf)
      (by rw [ite_eq_left hE]; exact k2)
    rw [ite_eq_left hE] at sv
    simp only [bit1_add0] at sv
    rw [ite_eq_left (by omega : (pqQ nf a).toNat % 4 % 2 = 0)]
    exact acc_sign sf _ sv ke hb1
  · obtain ⟨kf, k2, -, ke, -⟩ := kc_acc hK hrf hr4
    obtain ⟨sf, sv, -⟩ := sel_spec (pqQ nf a) 0#32 (ks (pqR nf a)) (kc (pqR nf a)) (by rw [ite_eq_right hE]; exact kf)
      (by rw [ite_eq_right hE]; exact k2)
    rw [ite_eq_right hE] at sv
    simp only [bit1_add0] at sv
    rw [ite_eq_right (by omega : ¬ (pqQ nf a).toNat % 4 % 2 = 0)]
    exact acc_sign sf _ sv ke hb2

/-- **`cospi` on the reduced path.** -/
private theorem main_cos {ks kc : Binary32 → Binary32} {εs εc εa : ℝ} (hK : PQKerOK ks kc εs εc εa) {p : ℤ}
    (hb1 : εs * 2 ^ 24 ≤ 2 ^ p) (hb2 : εa * 2 ^ 24 ≤ 2 ^ p) {a : Binary32} (ha : Fin32 a)
    (h0 : 0 ≤ val a) (h23 : val a < 2 ^ 23) (hns : ∀ n : ℤ, val a ≠ n + 1 / 2) :
    Acc32 (some p) (pqMain nf ks kc .cos a) (Real.cos (Real.pi * val a)) := by
  obtain ⟨hrf, hr4, N, hav, hQ, hN0⟩ := pq_spec nf ha h0 h23
  obtain ⟨-, hc⟩ := quad N _ hQ (val (pqR nf a))
  rw [hav, hc]
  show Acc32 _ (pqSel (pqQ nf a) (kc (pqR nf a)) (ks (pqR nf a)) 1#32) _
  by_cases hE : (pqQ nf a).toNat % 2 = 0
  · obtain ⟨kf, k2, -, ke, -⟩ := kc_acc hK hrf hr4
    obtain ⟨sf, sv, -⟩ := sel_spec (pqQ nf a) 1#32 (kc (pqR nf a)) (ks (pqR nf a)) (by rw [ite_eq_left hE]; exact kf)
      (by rw [ite_eq_left hE]; exact k2)
    rw [ite_eq_left hE] at sv
    simp only [bit1_add1] at sv
    rw [ite_eq_left (by omega : (pqQ nf a).toNat % 4 % 2 = 0)]
    exact acc_sign sf _ sv ke hb2
  · have hr0 : val (pqR nf a) ≠ 0 := by
      intro h0
      obtain ⟨n, rfl⟩ : ∃ n, N = 2 * n + 1 := ⟨N / 2, by omega⟩
      exact hns n (by rw [hav, h0]; push_cast; ring)
    have h16 : (2 : ℝ) ^ (-16 : ℤ) ≤ val a := by
      by_contra h
      have := hN0 (by push Not at h; exact h.trans (by norm_num))
      subst this; simp at hQ; omega
    obtain ⟨kf, k2, -, ke⟩ := ks_acc hK hrf (r_ge ha h16 hav hr0) hr4
    obtain ⟨sf, sv, -⟩ := sel_spec (pqQ nf a) 1#32 (kc (pqR nf a)) (ks (pqR nf a)) (by rw [ite_eq_right hE]; exact kf)
      (by rw [ite_eq_right hE]; exact k2)
    rw [ite_eq_right hE] at sv
    simp only [bit1_add1] at sv
    rw [ite_eq_right (by omega : ¬ (pqQ nf a).toNat % 4 % 2 = 0)]
    exact acc_sign sf _ sv ke hb1

/-! ## The quotient of `tanpi` -/

private theorem div_fin32 {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (127 : ℤ)) : Fin32 (a / b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb ?_ (hr.trans big_le_posMax)
  cases hz : (ExecFloat.Binary.toModel b).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hb0

private theorem div_val32 {a b : Binary32} (hb : Fin32 b) (h : Fin32 (a / b)) :
    val (a / b) = Model.roundAt fmt (val a / val b) := by
  have h' : (Model.div (ExecFloat.Binary.toModel a) (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin32 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hDiv] at h
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_hDiv]
  exact Model.toReal_div_eq_roundAt _ _ fmt_ieee hb h'

/-- The quotient error, before the rounding: `|x1/x2 - Y1/Y2| ≤ (e1 + e2 + 2^-38)·|Y1/Y2|`. -/
private theorem quot_err {x1 x2 Y1 Y2 e1 e2 : ℝ} (h1 : |x1 - Y1| ≤ e1 * |Y1|) (h2 : |x2 - Y2| ≤ e2 * |Y2|)
    (he1' : e1 ≤ 2 ^ (-20 : ℤ)) (he2' : e2 ≤ 2 ^ (-20 : ℤ)) (hY2 : Y2 ≠ 0) :
    x2 ≠ 0 ∧ |x1 / x2 - Y1 / Y2| ≤ (e1 + e2) * |Y1 / Y2| + 2 ^ (-38 : ℤ) * |Y1 / Y2| := by
  rw [show (2 : ℝ) ^ (-20 : ℤ) = 1 / 2 ^ 20 by norm_num] at he1' he2'
  rw [show (2 : ℝ) ^ (-38 : ℤ) = 1 / 2 ^ 38 by norm_num]
  have hA2 : 0 < |Y2| := abs_pos.2 hY2
  have hx2 : (1 - e2) * |Y2| ≤ |x2| := by
    have := abs_sub_abs_le_abs_sub Y2 x2
    rw [abs_sub_comm] at this
    linarith only [this, h2]
  have hx20 : x2 ≠ 0 := by
    intro h; rw [h, abs_zero] at hx2
    have : 0 < (1 - e2) * |Y2| := mul_pos (by linarith only [he2']) hA2
    linarith only [this, hx2]
  refine ⟨hx20, ?_⟩
  set Z := Y1 / Y2
  set d := |x1 / x2 - Z|
  have hY1 : Y1 = Z * Y2 := by simp only [Z]; field_simp
  have hd0 : 0 ≤ d := abs_nonneg _
  have hA : 0 ≤ |Z| := abs_nonneg _
  have key : d * |x2| ≤ (e1 + e2) * |Z| * |Y2| := by
    have e : d * |x2| = |(x1 - Y1) - Z * (x2 - Y2)| := by
      simp only [d]; rw [← abs_mul]; congr 1; rw [hY1]; field_simp; ring
    rw [e]
    have hm : |Z * (x2 - Y2)| ≤ |Z| * (e2 * |Y2|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 hA
    have hY1' : |Y1| = |Z| * |Y2| := by rw [hY1, abs_mul]
    have := abs_sub (x1 - Y1) (Z * (x2 - Y2))
    rw [hY1'] at h1
    nlinarith only [this, hm, h1]
  have k2 : d * ((1 - e2) * |Y2|) ≤ d * |x2| := mul_le_mul_of_nonneg_left hx2 hd0
  have k3 : d * (1 - e2) ≤ (e1 + e2) * |Z| := by
    have : (d * (1 - e2)) * |Y2| ≤ ((e1 + e2) * |Z|) * |Y2| := by linarith only [k2, key]
    exact le_of_mul_le_mul_right this hA2
  have k4 : (e1 + e2) * |Z| ≤ (2 / 2 ^ 20) * |Z| := mul_le_mul_of_nonneg_right (by linarith only [he1', he2']) hA
  have k5 : e2 * d ≤ (1 / 2 ^ 20) * d := mul_le_mul_of_nonneg_right he2' hd0
  have k6 : d ≤ 2 * (2 / 2 ^ 20) * |Z| := by nlinarith only [k3, k4, k5, hd0]
  nlinarith only [k3, k5, k6]

/-- **The quotient**: within `(e1 + e2)·2^24 + 2` ulp. -/
private theorem quot_acc {y1 y2 : Binary32} (hf1 : Fin32 y1) (hf2 : Fin32 y2) {Y1 Y2 e1 e2 : ℝ}
    (h1 : |val y1 - Y1| ≤ e1 * |Y1|) (h2 : |val y2 - Y2| ≤ e2 * |Y2|)
    (he1 : 0 ≤ e1) (he1' : e1 ≤ 2 ^ (-20 : ℤ)) (he2 : 0 ≤ e2) (he2' : e2 ≤ 2 ^ (-20 : ℤ))
    (hY1 : Y1 ≠ 0) (hY1' : |Y1| ≤ 1) (hY2 : (2 : ℝ) ^ (-38 : ℤ) ≤ |Y2|) {p : ℤ}
    (hp : (e1 + e2) * 2 ^ 24 + 2 ≤ 2 ^ p) : Acc32 (some p) (y1 / y2) (Y1 / Y2) := by
  have hY20 : Y2 ≠ 0 := fun h => by rw [h, abs_zero] at hY2; exact absurd hY2 (not_le.2 (by positivity))
  obtain ⟨hx20, hd⟩ := quot_err h1 h2 he1' he2' hY20
  set Z := Y1 / Y2
  have hZ0 : Z ≠ 0 := div_ne_zero hY1 hY20
  have hA : |Z| ≤ 2 ^ 38 := by
    simp only [Z]; rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hY2)]
    calc |Y1| ≤ 1 := hY1'
      _ = 2 ^ 38 * 2 ^ (-38 : ℤ) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hY2 (by positivity)
  rw [show (2 : ℝ) ^ (-20 : ℤ) = 1 / 2 ^ 20 by norm_num] at he1' he2'
  rw [show (2 : ℝ) ^ (-38 : ℤ) = 1 / 2 ^ 38 by norm_num] at hd
  set E := e1 + e2
  have hE : E ≤ 2 / 2 ^ 20 := by simp only [E]; linarith only [he1', he2']
  have hE0 : 0 ≤ E := by simp only [E]; linarith only [he1, he2]
  set z := val y1 / val y2
  have hAa := abs_nonneg Z
  have hEA : E * |Z| ≤ (2 / 2 ^ 20) * |Z| := mul_le_mul_of_nonneg_right hE hAa
  have hz : |z| ≤ 2 * |Z| := by
    have := abs_sub_abs_le_abs_sub z Z
    linarith only [this, hd, hEA, hAa]
  have hf : Fin32 (y1 / y2) := div_fin32 hf1 hf2 hx20 (by
    rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 by norm_num]; linarith only [hz, hA])
  refine ⟨hf, ?_⟩
  have hr := round_err z
  rw [← div_val32 hf2 hf] at hr
  rw [u_eq, η_eq] at hr
  have hU1 := ulp_ge Z
  have hU2 := ulp_ge_min hZ0
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hU1
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at hU2
  set U := ulp Z
  have hU0 : 0 ≤ U := Sin.ulp_nonneg32 _
  have hEU : E * |Z| ≤ E * (2 ^ 24 * U) := mul_le_mul_of_nonneg_left (by linarith only [hU1]) hE0
  have hpU : (E * 2 ^ 24 + 2) * U ≤ 2 ^ p * U := mul_le_mul_of_nonneg_right hp hU0
  have hz2 : |z| ≤ |Z| + (2 / 2 ^ 20) * |Z| + 1 / 2 ^ 38 * |Z| := by
    have := abs_sub_abs_le_abs_sub z Z
    linarith only [this, hd, hEA]
  have := abs_sub_le (val (y1 / y2)) z Z
  linarith only [this, hr, hd, hz2, hEU, hpU, hU1, hU2, hAa]

private theorem abs_ite_neg (b : Prop) [Decidable b] (X : ℝ) : |if b then -X else X| = |X| := by
  split_ifs <;> simp

/-- **`tanpi` on the reduced path.** -/
private theorem main_tan {ks kc : Binary32 → Binary32} {εs εc εa : ℝ} (hK : PQKerOK ks kc εs εc εa) {p : ℤ}
    (hb : (εs + εc) * 2 ^ 24 + 2 ≤ 2 ^ p) {a : Binary32} (ha : Fin32 a)
    (h16 : (2 : ℝ) ^ (-16 : ℤ) ≤ val a) (h23 : val a < 2 ^ 23) (hns : ∀ n : ℤ, 2 * val a ≠ n) :
    Acc32 (some p) (pqMain nf ks kc .tan a) (Real.tan (Real.pi * val a)) := by
  obtain ⟨hrf, hr4, N, hav, hQ, -⟩ := pq_spec nf ha (le_trans (by positivity) h16) h23
  obtain ⟨hs, hc⟩ := quad N _ hQ (val (pqR nf a))
  have hr0 : val (pqR nf a) ≠ 0 := fun h0 => hns N (by rw [hav, h0]; ring)
  have h39 := r_ge ha h16 hav hr0
  obtain ⟨sf, s2, se, -⟩ := ks_acc hK hrf h39 hr4
  obtain ⟨cf, c2, ce, -, cge⟩ := kc_acc hK hrf hr4
  have hS : (2 : ℝ) ^ (-38 : ℤ) ≤ |Real.sin (Real.pi * val (pqR nf a))| := by
    have := sin_pi_ge (r := val (pqR nf a)) (by linarith only [hr4])
    calc (2 : ℝ) ^ (-38 : ℤ) = 2 * 2 ^ (-39 : ℤ) := by norm_num
      _ ≤ 2 * |val (pqR nf a)| := by linarith only [h39]
      _ ≤ _ := this
  have hS0 : Real.sin (Real.pi * val (pqR nf a)) ≠ 0 := fun h => by
    rw [h, abs_zero] at hS; exact absurd hS (not_le.2 (by positivity))
  have hC0 : Real.cos (Real.pi * val (pqR nf a)) ≠ 0 := fun h => by
    rw [h, abs_zero] at cge; norm_num at cge
  have hC38 : (2 : ℝ) ^ (-38 : ℤ) ≤ |Real.cos (Real.pi * val (pqR nf a))| :=
    le_trans (by norm_num) cge
  rw [Real.tan_eq_sin_div_cos, hav, hs, hc]
  show Acc32 _ (pqSel (pqQ nf a) (ks (pqR nf a)) (kc (pqR nf a)) 0#32 /
    pqSel (pqQ nf a) (kc (pqR nf a)) (ks (pqR nf a)) 1#32) _
  by_cases hE : (pqQ nf a).toNat % 2 = 0
  · obtain ⟨f1, v1, -⟩ := sel_spec (pqQ nf a) 0#32 (ks (pqR nf a)) (kc (pqR nf a)) (by rw [ite_eq_left hE]; exact sf)
      (by rw [ite_eq_left hE]; exact s2)
    obtain ⟨f2, v2, -⟩ := sel_spec (pqQ nf a) 1#32 (kc (pqR nf a)) (ks (pqR nf a)) (by rw [ite_eq_left hE]; exact cf)
      (by rw [ite_eq_left hE]; exact c2)
    rw [ite_eq_left hE] at v1 v2
    simp only [bit1_add0] at v1
    simp only [bit1_add1] at v2
    have hE' : (pqQ nf a).toNat % 4 % 2 = 0 := by omega
    simp only [ite_eq_left hE']
    refine quot_acc f1 f2 (by rw [v1]; exact rel_sign _ se) (by rw [v2]; exact rel_sign _ ce)
      hK.εs0 hK.εs1 hK.εc0 hK.εc1 ?_ ?_ ?_ hb
    · split_ifs <;> simp [hS0]
    · rw [abs_ite_neg]; exact Real.abs_sin_le_one _
    · rw [abs_ite_neg]; exact hC38
  · obtain ⟨f1, v1, -⟩ := sel_spec (pqQ nf a) 0#32 (ks (pqR nf a)) (kc (pqR nf a)) (by rw [ite_eq_right hE]; exact cf)
      (by rw [ite_eq_right hE]; exact c2)
    obtain ⟨f2, v2, -⟩ := sel_spec (pqQ nf a) 1#32 (kc (pqR nf a)) (ks (pqR nf a)) (by rw [ite_eq_right hE]; exact sf)
      (by rw [ite_eq_right hE]; exact s2)
    rw [ite_eq_right hE] at v1 v2
    simp only [bit1_add0] at v1
    simp only [bit1_add1] at v2
    have hE' : ¬ (pqQ nf a).toNat % 4 % 2 = 0 := by omega
    simp only [ite_eq_right hE']
    refine quot_acc f1 f2 (by rw [v1]; exact rel_sign _ ce) (by rw [v2]; exact rel_sign _ se)
      hK.εc0 hK.εc1 hK.εs0 hK.εs1 ?_ ?_ ?_ (by rw [add_comm εc]; exact hb)
    · split_ifs <;> simp [hC0]
    · rw [abs_ite_neg]; exact Real.abs_cos_le_one _
    · rw [abs_ite_neg]; exact hS

/-! ## `a·PI` below `2^-16` -/

private theorem pi_dec : Fin32 (ExecFloat.Binary.ofNatBits wPI32 : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits wPI32 : Binary32) = ((13176795 / 4194304 : ℚ) : ℝ) :=
  F32.of_decodes (by decide +kernel)

private theorem tiny_dec : Fin32 (ExecFloat.Binary.ofNatBits wTiny : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits wTiny : Binary32) = ((1 / 65536 : ℚ) : ℝ) :=
  F32.of_decodes (by decide +kernel)

/-- The positive path of the program in the form on `a` that the proofs take. -/
private theorem pqPos_eq {ks kc : Binary32 → Binary32} {wPI : Nat} {fn : PiFn} {ax : BitVec 32}
    {a : Binary32} (ha : Fin32 a) :
    pqPos nf ks kc wPI fn ax a = if a < c23 then pqLow nf ks kc wPI fn a else pqInt fn ax := by
  obtain ⟨c21f, c21v⟩ := c21_dec
  obtain ⟨c23f, c23v⟩ := c23_dec
  obtain ⟨tf, tv⟩ := tiny_dec
  push_cast at c21v c23v tv
  unfold pqPos
  by_cases h21 : a < c21
  · have h21' := (lt_iff ha c21f).1 h21
    rw [c21v] at h21'
    have h23 : a < c23 := (lt_iff ha c23f).2 (by rw [c23v]; linarith only [h21'])
    cases fn <;> simp only [pqLowA, pqLow, pqMain_eq, pqA, h21, h23, ↓reduceIte]
  · have h21' : ¬ val a < 2 ^ 21 := by rwa [lt_iff ha c21f, c21v] at h21
    have ht : ¬ a < ExecFloat.Binary.ofNatBits wTiny := by
      rw [lt_iff ha tf, tv]; norm_num at h21' ⊢; linarith only [h21']
    simp only [h21, ↓reduceIte]
    split_ifs
    · cases fn <;> simp only [pqLow, pqMain_eq, pqA, h21, ht, ↓reduceIte]
    · rfl

/-- **`a·PI`** for `0 < a < 2^-16`, against any `v` within `D·πa` of `πa`. -/
private theorem tiny_core {a : Binary32} (ha : Fin32 a) (hpos : 0 < val a) (h16 : val a < 2 ^ (-16 : ℤ))
    {v D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 2 ^ 28)
    (hv : |v - Real.pi * val a| ≤ D * (Real.pi * val a)) :
    Fin32 (a * ExecFloat.Binary.ofNatBits wPI32) ∧
      |val (a * ExecFloat.Binary.ofNatBits wPI32) - v| ≤ (1.968 + 2 ^ 24 * D) * ulp v := by
  obtain ⟨pf, pv⟩ := pi_dec
  push_cast at pv
  rw [show (2 : ℝ) ^ (-16 : ℤ) = 1 / 65536 by norm_num] at h16
  set A := val a with hAe
  set x := Real.pi * A
  have hπ1 := Real.pi_gt_d20
  have hπ2 := Real.pi_lt_d20
  have hA0 := hpos.le
  have hzx : A * (13176795 / 4194304) - x ≤ 7 / 80000000 * A := by
    have := mul_le_mul_of_nonneg_left (by linarith only [hπ1] : (13176795 / 4194304 : ℝ) - Real.pi ≤ 7 / 80000000) hA0
    simp only [x]; linarith only [this]
  have hzx0 : x ≤ A * (13176795 / 4194304) := by
    have := mul_le_mul_of_nonneg_right hπ2.le hA0
    simp only [x]; linarith only [this, hA0]
  have hx3 : 3.14159265 * A ≤ x := mul_le_mul_of_nonneg_right (by linarith only [hπ1]) hA0
  have hf : Fin32 (a * ExecFloat.Binary.ofNatBits wPI32) := mul_fin ha pf (by
    rw [pv, abs_of_nonneg (mul_nonneg hA0 (by norm_num))]
    calc A * (13176795 / 4194304) ≤ 1 := by linarith only [h16]
      _ ≤ _ := one_le_zpow₀ (by norm_num) (by norm_num))
  refine ⟨hf, ?_⟩
  have hr := mul_err hf
  rw [pv, u_eq, η_eq, ← hAe, abs_of_nonneg (mul_nonneg hA0 (by norm_num) : 0 ≤ A * (13176795 / 4194304 : ℝ))] at hr
  have hDx : D * x ≤ 1 / 2 ^ 28 * x := mul_le_mul_of_nonneg_right hD (by positivity)
  have hV : x - D * x ≤ |v| := by
    have := neg_abs_le (v - x)
    have := le_abs_self v
    linarith
  have hx0 : 0 < x := by positivity
  have hv0 : v ≠ 0 := by
    intro h; rw [h, abs_zero] at hV; linarith only [hV, hDx, hx0]
  have hxV : x ≤ |v| * (1 + 1 / 2 ^ 27) := by linarith only [hV, hDx, hx0]
  have hU1 := ulp_ge v
  have hU2 := ulp_ge_min hv0
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hU1
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at hU2
  set U := ulp v
  have hDV : D * x ≤ D * (|v| * (1 + 1 / 2 ^ 27)) := mul_le_mul_of_nonneg_left hxV hD0
  have hDV2 : D * |v| ≤ D * (2 ^ 24 * U) := mul_le_mul_of_nonneg_left (by linarith only [hU1]) hD0
  have hDU : D * U ≤ 1 / 2 ^ 28 * U := mul_le_mul_of_nonneg_right hD (Sin.ulp_nonneg32 _)
  have := abs_sub_le (val (a * ExecFloat.Binary.ofNatBits wPI32)) (A * (13176795 / 4194304)) v
  have h2 := abs_sub_le (A * (13176795 / 4194304)) x v
  rw [abs_of_nonneg (by linarith only [hzx0] : 0 ≤ A * (13176795 / 4194304) - x)] at h2
  rw [abs_sub_comm] at hv
  linarith only [this, h2, hr, hzx, hv, hDV, hDV2, hDU, hU1, hU2, hxV, hx3, hA0]

/-- `x = πa ≤ π·2^-16` has `x² ≤ 2.3·10^-9`. -/
private theorem tiny_sq {A : ℝ} (h0 : 0 ≤ A) (h16 : A < 2 ^ (-16 : ℤ)) :
    0 ≤ Real.pi * A ∧ (Real.pi * A) ^ 2 ≤ 23 / 10 ^ 10 := by
  rw [show (2 : ℝ) ^ (-16 : ℤ) = 1 / 65536 by norm_num] at h16
  have hx0 : 0 ≤ Real.pi * A := mul_nonneg Real.pi_pos.le h0
  have hx : Real.pi * A ≤ 3.1416 / 65536 := by
    have := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le h0
    linarith only [this, h16]
  refine ⟨hx0, (pow_le_pow_left₀ hx0 hx 2).trans (by norm_num)⟩

private theorem pq_tiny_sin {A : ℝ} (h0 : 0 ≤ A) (h16 : A < 2 ^ (-16 : ℤ)) :
    |Real.sin (Real.pi * A) - Real.pi * A| ≤ 1 / 2 ^ 31 * (Real.pi * A) := by
  obtain ⟨hx0, hx2⟩ := tiny_sq h0 h16
  have h := Mathri.Real.abs_sin_sub_self_le (Real.pi * A)
  rw [abs_of_nonneg hx0] at h
  have : (Real.pi * A) ^ 3 ≤ 23 / 10 ^ 10 * (Real.pi * A) := by
    rw [pow_succ, mul_comm, mul_comm _ (Real.pi * A)]; exact mul_le_mul_of_nonneg_left hx2 hx0
  linarith only [h, this, hx0]

private theorem pq_tiny_tan {A : ℝ} (h0 : 0 ≤ A) (h16 : A < 2 ^ (-16 : ℤ)) :
    |Real.tan (Real.pi * A) - Real.pi * A| ≤ 1 / 2 ^ 28 * (Real.pi * A) := by
  obtain ⟨hx0, hx2⟩ := tiny_sq h0 h16
  set x := Real.pi * A
  have hs := Mathri.Real.abs_sin_sub_self_le x
  rw [abs_of_nonneg hx0] at hs
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have hc2 := Real.cos_le_one x
  have hc0 : 0 < Real.cos x := by linarith only [hc1, hx2]
  have hx3 : x ^ 3 ≤ 23 / 10 ^ 10 * x := by
    rw [pow_succ, mul_comm, mul_comm _ x]; exact mul_le_mul_of_nonneg_left hx2 hx0
  have e : Real.tan x - x = (Real.sin x - x * Real.cos x) / Real.cos x := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  rw [e, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
  have h1 : x * (1 - Real.cos x) ≤ x * (x ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith only [hc1]) hx0
  have h2 : |Real.sin x - x * Real.cos x| ≤ |Real.sin x - x| + x * (1 - Real.cos x) := by
    have := abs_add_le (Real.sin x - x) (x * (1 - Real.cos x))
    rw [abs_of_nonneg (mul_nonneg hx0 (by linarith only [hc2]))] at this
    convert this using 2; ring
  have h3 : x * (x ^ 2 / 2) = x ^ 3 / 2 := by ring
  have h4 : 1 / 2 ^ 28 * x * (1 - 23 / 10 ^ 10 / 2) ≤ 1 / 2 ^ 28 * x * Real.cos x :=
    mul_le_mul_of_nonneg_left (by linarith only [hc1, hx2]) (by positivity)
  linarith only [hs, h1, h2, h3, h4, hx3, hx0]

/-! ## Integers and half-integers -/

/-- The parity bit of an integer word of `[2^23, 2^24)`. -/
private theorem int_bit {a : Binary32} (ha : Fin32 a) {n : ℤ} (hv : val a = n) (hlo : 2 ^ 23 ≤ n)
    (hhi : n < 2 ^ 24) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a) &&& 1#32) = if n % 2 = 0 then 0#32 else 1#32 := by
  have h := toNatBits_mod_two a ha n hv (by simpa using hlo) (by simpa using hhi)
  have hw := F32.bits32_lt a
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  simp only [BitVec.toNat_ofNat]
  rw [show (1 : ℕ) % 2 ^ 32 = 1 by norm_num, Nat.and_one_is_mod]
  split_ifs <;> simp <;> omega

/-- An integer of `[2^23, 2^24)`. -/
private theorem int_of_ge {a : Binary32} (ha : Fin32 a) (h23 : 2 ^ 23 ≤ val a) :
    ∃ n : ℤ, val a = n := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val ha) 23
    (by rw [abs_of_pos (by linarith)]; exact_mod_cast h23)
  exact ⟨n, by rw [hn]; norm_num⟩

private theorem cos_pi_odd (m : ℤ) : Real.cos (Real.pi * (2 * m + 1)) = -1 := by
  rw [show Real.pi * (2 * m + 1) = Real.pi * (2 * m) + Real.pi by ring, Real.cos_add_pi, cos_pi_even]

/-- `cospi` at an integer of `[2^23, 2^24)`: `±1` by the parity. -/
private theorem int_cos {a : Binary32} (ha : Fin32 a) (h23 : 2 ^ 23 ≤ val a) (h24 : val a < 2 ^ 24) :
    Fin32 (pqInt .cos (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a))) ∧
      val (pqInt .cos (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a))) =
        Real.cos (Real.pi * val a) := by
  obtain ⟨n, hn⟩ := int_of_ge ha h23
  have hlo : (2 : ℤ) ^ 23 ≤ n := by exact_mod_cast (hn ▸ h23 : (2 : ℝ) ^ 23 ≤ n)
  have hhi : n < (2 : ℤ) ^ 24 := by exact_mod_cast (hn ▸ h24 : (n : ℝ) < 2 ^ 24)
  have hb := int_bit ha hn hlo hhi
  have e : ∀ ax : BitVec 32, pqInt .cos ax =
      ExecFloat.Binary.ofNatBits ((0x3f800000#32 ^^^ ((ax &&& 1#32) <<< 31)).toNat) := fun _ => rfl
  rw [e, hb, hn]
  split_ifs with h
  · rw [show (0x3f800000#32 ^^^ (0#32 <<< 31)).toNat = 0x3f800000 by decide]
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    obtain ⟨f, v⟩ := one_decodes
    refine ⟨f, ?_⟩
    rw [v]; push_cast; rw [cos_pi_even]
  · rw [show (0x3f800000#32 ^^^ (1#32 <<< 31)).toNat = 0xbf800000 by decide]
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    obtain ⟨f, v⟩ : Fin32 (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) ∧
        val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) = ((-1 : ℚ) : ℝ) :=
      F32.of_decodes (by decide +kernel)
    refine ⟨f, ?_⟩
    rw [v]; push_cast; rw [cos_pi_odd]

/-- At `a = M/2`: `r = 0` and `q ≡ M (mod 4)`. -/
private theorem red_zero {a : Binary32} (ha : Fin32 a) (h0 : 0 ≤ val a) (h23 : val a < 2 ^ 23) {M : ℤ}
    (hM : 2 * val a = M) :
    Fin32 (pqR nf a) ∧ val (pqR nf a) = 0 ∧ (((pqQ nf a).toNat % 4 : ℕ) : ℤ) = M % 4 := by
  obtain ⟨hrf, hr4, N, hav, hQ, -⟩ := pq_spec nf ha h0 h23
  have h2r : 2 * val (pqR nf a) = ((M - N : ℤ) : ℝ) := by push_cast; rw [← hM, hav]; ring
  have hMN : M - N = 0 := by
    have h1 : |((M - N : ℤ) : ℝ)| ≤ 1 / 2 := by rw [← h2r, abs_mul]; norm_num; linarith only [hr4]
    have h2 : |M - N| < 1 := by
      have : |((M - N : ℤ) : ℝ)| < 1 := by linarith only [h1]
      exact_mod_cast this
    have := abs_lt.1 h2
    omega
  refine ⟨hrf, ?_, by rw [hQ]; congr 1; omega⟩
  rw [hMN] at h2r; push_cast at h2r; linarith only [h2r]

/-- The tiny branch at an integer: `a = +0`. -/
private theorem tiny_int {a : Binary32} (ha : Fin32 a) (hw31 : ExecFloat.Binary.toNatBits a < 2 ^ 31)
    {m : ℕ} (hm : val a = m) (ht : a < ExecFloat.Binary.ofNatBits wTiny) :
    m = 0 ∧ a = ExecFloat.Binary.ofNatBits 0 := by
  obtain ⟨tf, tv⟩ := tiny_dec
  have h := (lt_iff ha tf).1 ht
  rw [tv, hm] at h
  have hm0 : m = 0 := by
    have : (m : ℝ) < 1 := by push_cast at h; linarith only [h]
    exact_mod_cast (show m < 1 by exact_mod_cast this) |> Nat.lt_one_iff.1
  refine ⟨hm0, ?_⟩
  rcases eq_zero_word32 ha (by rw [hm, hm0]; simp) with e | e
  · exact e
  · rw [e] at hw31; exact absurd hw31 (by decide +kernel)

private theorem eq_of_val32 {x y : Binary32} (hv : val x = val y) (h0 : val y ≠ 0) : x = y := by
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, bits_eq_of_val hv h0,
    ExecFloat.Binary.ofNatBits_toNatBits]

private theorem eq_zero_of_bits {x : Binary32} (h : ExecFloat.Binary.toNatBits x = 0) :
    x = ExecFloat.Binary.ofNatBits 0 := by
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]

/-- A word of value `±1`. -/
private theorem eq_pm1 {y : Binary32} (b : Prop) [Decidable b] (hv : val y = if b then -1 else 1) :
    y = ExecFloat.Binary.ofNatBits (if b then 0xbf800000 else 0x3f800000) := by
  obtain ⟨-, v1⟩ := one_decodes
  obtain ⟨-, v2⟩ : Fin32 (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) = ((-1 : ℚ) : ℝ) :=
    F32.of_decodes (by decide +kernel)
  push_cast at v1 v2
  split_ifs at hv ⊢
  · exact eq_of_val32 (hv.trans v2.symm) (by rw [v2]; norm_num)
  · exact eq_of_val32 (hv.trans v1.symm) (by rw [v1]; norm_num)

private theorem lt_c23_of_half {a : Binary32} (ha : Fin32 a) {m : ℕ} (hm : val a = m + 1 / 2) :
    a < c23 := by
  obtain ⟨cf, cv⟩ := c23_dec
  push_cast at cv
  rw [lt_iff ha cf, cv]
  by_contra h
  obtain ⟨n, hn⟩ := int_of_ge ha (le_of_not_gt h)
  rw [hm] at hn
  have : (2 * n : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith only [hn]
  have : 2 * n = ((2 * m + 1 : ℕ) : ℤ) := by exact_mod_cast this
  omega

/-! ## The positive path -/

/-- **The positive path off the special points.** -/
theorem pqPos_acc {ks kc : Binary32 → Binary32} {εs εc εa : ℝ} (hK : PQKerOK ks kc εs εc εa)
    {fn : PiFn} {p : ℤ} (hb : PQBound εs εc εa fn p) {a : Binary32} (ha : Fin32 a)
    (h0 : 0 ≤ val a) (h24 : val a < 2 ^ 24)
    (hns : ¬ pifSpecial fn (val a)) :
    Acc32 (some p) (pqPos nf ks kc wPI32 fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a)
      (pifR fn (val a)) := by
  obtain ⟨cf, cv⟩ := c23_dec
  obtain ⟨tf, tv⟩ := tiny_dec
  push_cast at cv tv
  have hU0 := Sin.ulp_nonneg32
  rw [pqPos_eq ha]
  split_ifs with hc
  · have h23 : val a < 2 ^ 23 := by rw [← cv]; exact (lt_iff ha cf).1 hc
    have htiny : a < ExecFloat.Binary.ofNatBits wTiny ↔ val a < 2 ^ (-16 : ℤ) := by
      rw [lt_iff ha tf, tv]; norm_num
    cases fn with
    | sin =>
      obtain ⟨b1, b2, b3⟩ := hb
      have hns' : ∀ n : ℤ, val a ≠ n := fun n h => hns ⟨n, h⟩
      show Acc32 _ (if a < ExecFloat.Binary.ofNatBits wTiny then a * ExecFloat.Binary.ofNatBits wPI32
        else pqMain nf ks kc .sin a) (Real.sin (Real.pi * val a))
      split_ifs with ht
      · have ht' := htiny.1 ht
        have hpos : 0 < val a := lt_of_le_of_ne h0 (fun h => hns' 0 (by rw [← h]; simp))
        obtain ⟨hf, he⟩ := tiny_core ha hpos ht' (D := 1 / 2 ^ 31) (by norm_num) (by norm_num)
          (pq_tiny_sin h0 ht')
        exact ⟨hf, he.trans (mul_le_mul_of_nonneg_right (by linarith only [b3]) (hU0 _))⟩
      · exact main_sin hK b1 b2 ha (le_of_not_gt (fun h => ht (htiny.2 h))) h23 hns'
    | cos =>
      obtain ⟨b1, b2⟩ := hb
      exact main_cos hK b1 b2 ha h0 h23 (fun n h => hns ⟨n, h⟩)
    | tan =>
      obtain ⟨b1, b2⟩ := hb
      have hns' : ∀ n : ℤ, 2 * val a ≠ n := fun n h => hns ⟨n, h⟩
      show Acc32 _ (if a < ExecFloat.Binary.ofNatBits wTiny then a * ExecFloat.Binary.ofNatBits wPI32
        else pqMain nf ks kc .tan a) (Real.tan (Real.pi * val a))
      split_ifs with ht
      · have ht' := htiny.1 ht
        have hpos : 0 < val a := lt_of_le_of_ne h0 (fun h => hns' 0 (by rw [← h]; simp))
        obtain ⟨hf, he⟩ := tiny_core ha hpos ht' (D := 1 / 2 ^ 28) (by norm_num) (by norm_num)
          (pq_tiny_tan h0 ht')
        exact ⟨hf, he.trans (mul_le_mul_of_nonneg_right (by linarith only [b2]) (hU0 _))⟩
      · exact main_tan hK b1 ha (le_of_not_gt (fun h => ht (htiny.2 h))) h23 hns'
  · have h23 : 2 ^ 23 ≤ val a := by
      rw [← cv]; exact le_of_not_gt (fun h => hc ((lt_iff ha cf).2 h))
    obtain ⟨n, hn⟩ := int_of_ge ha h23
    cases fn with
    | sin => exact absurd ⟨n, hn⟩ hns
    | tan => exact absurd ⟨2 * n, by rw [hn]; push_cast; ring⟩ hns
    | cos =>
      obtain ⟨f, v⟩ := int_cos ha h23 h24
      refine ⟨f, ?_⟩
      show |_ - Real.cos (Real.pi * val a)| ≤ _
      rw [v, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (hU0 _)

set_option maxRecDepth 8000 in
/-- `sinpi` at an integer: `+0`. -/
theorem pqPos_sin_int {ks kc : Binary32 → Binary32} {εs εc εa : ℝ} (hK : PQKerOK ks kc εs εc εa)
    {a : Binary32} (ha : Fin32 a) (hw31 : ExecFloat.Binary.toNatBits a < 2 ^ 31)
    (h24 : val a < 2 ^ 24) {m : ℕ} (hm : val a = m) :
    ExecFloat.Binary.toNatBits
      (pqPos nf ks kc wPI32 .sin (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a) = 0 := by
  obtain ⟨cf, cv⟩ := c23_dec
  push_cast at cv
  have h0 : 0 ≤ val a := by rw [hm]; positivity
  rw [pqPos_eq ha]
  split_ifs with hc
  · have h23 : val a < 2 ^ 23 := by rw [← cv]; exact (lt_iff ha cf).1 hc
    show ExecFloat.Binary.toNatBits (if a < ExecFloat.Binary.ofNatBits wTiny then
      a * ExecFloat.Binary.ofNatBits wPI32 else pqMain nf ks kc .sin a) = 0
    split_ifs with ht
    · obtain ⟨-, rfl⟩ := tiny_int ha hw31 hm ht
      decide +kernel
    · obtain ⟨rf, r0, hQ⟩ := red_zero (nf := nf) ha h0 h23 (M := 2 * m) (by rw [hm]; push_cast; ring)
      obtain ⟨kf, kv⟩ := hK.s0 _ rf r0
      have hE : (pqQ nf a).toNat % 2 = 0 := by omega
      obtain ⟨-, sv, sw⟩ := sel_spec (pqQ nf a) 0#32 (ks (pqR nf a)) (kc (pqR nf a))
        (by rw [ite_eq_left hE]; exact kf) (by rw [ite_eq_left hE, kv]; norm_num)
      exact sw (by rw [sv, ite_eq_left hE, kv]; simp)
  · rfl

set_option maxRecDepth 8000 in
/-- `tanpi` at an integer `m`: `+0` or `-0` by the parity of `m`. -/
theorem pqPos_tan_int {ks kc : Binary32 → Binary32} {εs εc εa : ℝ} (hK : PQKerOK ks kc εs εc εa)
    {a : Binary32} (ha : Fin32 a) (hw31 : ExecFloat.Binary.toNatBits a < 2 ^ 31)
    (h24 : val a < 2 ^ 24) {m : ℕ} (hm : val a = m) :
    ExecFloat.Binary.toNatBits
      (pqPos nf ks kc wPI32 .tan (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a) =
        m % 2 * 2 ^ 31 := by
  obtain ⟨cf, cv⟩ := c23_dec
  push_cast at cv
  have h0 : 0 ≤ val a := by rw [hm]; positivity
  rw [pqPos_eq ha]
  split_ifs with hc
  · have h23 : val a < 2 ^ 23 := by rw [← cv]; exact (lt_iff ha cf).1 hc
    show ExecFloat.Binary.toNatBits (if a < ExecFloat.Binary.ofNatBits wTiny then
      a * ExecFloat.Binary.ofNatBits wPI32 else pqMain nf ks kc .tan a) = _
    split_ifs with ht
    · obtain ⟨rfl, rfl⟩ := tiny_int ha hw31 hm ht
      decide +kernel
    · obtain ⟨rf, r0, hQ⟩ := red_zero (nf := nf) ha h0 h23 (M := 2 * m) (by rw [hm]; push_cast; ring)
      obtain ⟨kf, kv⟩ := hK.s0 _ rf r0
      have kc1 := hK.c0 _ rf r0
      obtain ⟨cf', -⟩ := hK.c _ rf (by rw [r0]; norm_num)
      have hE : (pqQ nf a).toNat % 2 = 0 := by omega
      obtain ⟨-, sv, sw⟩ := sel_spec (pqQ nf a) 0#32 (ks (pqR nf a)) (kc (pqR nf a))
        (by rw [ite_eq_left hE]; exact kf) (by rw [ite_eq_left hE, kv]; norm_num)
      obtain ⟨-, cv', -⟩ := sel_spec (pqQ nf a) 1#32 (kc (pqR nf a)) (ks (pqR nf a))
        (by rw [ite_eq_left hE]; exact cf') (by rw [ite_eq_left hE, kc1]; norm_num)
      have hsp := eq_zero_of_bits (sw (by rw [sv, ite_eq_left hE, kv]; simp))
      rw [ite_eq_left hE, kc1] at cv'
      simp only [bit1_add1] at cv'
      have hb : ((pqQ nf a).toNat % 4 + 1) % 4 / 2 = 1 ↔ m % 2 = 1 := by omega
      have hcp := eq_pm1 _ cv'
      show ExecFloat.Binary.toNatBits (pqSel (pqQ nf a) (ks (pqR nf a)) (kc (pqR nf a)) 0#32 /
        pqSel (pqQ nf a) (kc (pqR nf a)) (ks (pqR nf a)) 1#32) = _
      rw [hsp, hcp]
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · rw [ite_eq_right (by rw [hb, h]; simp), h]; decide +kernel
      · rw [ite_eq_left (hb.2 h), h]; decide +kernel
  · have h23 : 2 ^ 23 ≤ val a := by
      rw [← cv]; exact le_of_not_gt (fun h => hc ((lt_iff ha cf).2 h))
    have hlo : (2 : ℤ) ^ 23 ≤ (m : ℤ) := by
      have : (2 : ℝ) ^ 23 ≤ (m : ℝ) := hm ▸ h23
      exact_mod_cast this
    have hhi : (m : ℤ) < 2 ^ 24 := by
      have : (m : ℝ) < 2 ^ 24 := hm ▸ h24
      exact_mod_cast this
    have hb := int_bit ha (n := m) (by rw [hm]; simp) hlo hhi
    show ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
      (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a) &&& 1#32) <<< 31).toNat) : Binary32) = _
    rw [hb]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [ite_eq_left (by omega), h]; decide +kernel
    · rw [ite_eq_right (by omega), h]; decide +kernel

set_option maxRecDepth 8000 in
/-- `cospi` at `m + 1/2`: `+0`. -/
theorem pqPos_cos_half {ks kc : Binary32 → Binary32} {εs εc εa : ℝ} (hK : PQKerOK ks kc εs εc εa)
    {a : Binary32} (ha : Fin32 a) {m : ℕ} (hm : val a = m + 1 / 2) :
    ExecFloat.Binary.toNatBits
      (pqPos nf ks kc wPI32 .cos (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a) = 0 := by
  obtain ⟨cf, cv⟩ := c23_dec
  push_cast at cv
  have h0 : 0 ≤ val a := by rw [hm]; positivity
  have hc := lt_c23_of_half ha hm
  have h23 : val a < 2 ^ 23 := by rw [← cv]; exact (lt_iff ha cf).1 hc
  rw [pqPos_eq ha]
  rw [ite_eq_left hc]
  show ExecFloat.Binary.toNatBits (pqSel (pqQ nf a) (kc (pqR nf a)) (ks (pqR nf a)) 1#32) = 0
  obtain ⟨rf, r0, hQ⟩ := red_zero (nf := nf) ha h0 h23 (M := 2 * m + 1) (by rw [hm]; push_cast; ring)
  obtain ⟨kf, kv⟩ := hK.s0 _ rf r0
  have hE : ¬ (pqQ nf a).toNat % 2 = 0 := by omega
  obtain ⟨-, sv, sw⟩ := sel_spec (pqQ nf a) 1#32 (kc (pqR nf a)) (ks (pqR nf a))
    (by rw [ite_eq_right hE]; exact kf) (by rw [ite_eq_right hE, kv]; norm_num)
  exact sw (by rw [sv, ite_eq_right hE, kv]; simp)

set_option maxRecDepth 8000 in
/-- `tanpi` at `m + 1/2`: `+∞` or `-∞` by the parity of `m`. -/
theorem pqPos_tan_half {ks kc : Binary32 → Binary32} {εs εc εa : ℝ} (hK : PQKerOK ks kc εs εc εa)
    {a : Binary32} (ha : Fin32 a) {m : ℕ} (hm : val a = m + 1 / 2) :
    ExecFloat.Binary.toNatBits
      (pqPos nf ks kc wPI32 .tan (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a) =
        0x7f800000 + m % 2 * 2 ^ 31 := by
  obtain ⟨cf, cv⟩ := c23_dec
  obtain ⟨tf, tv⟩ := tiny_dec
  push_cast at cv tv
  have h0 : 0 ≤ val a := by rw [hm]; positivity
  have hc := lt_c23_of_half ha hm
  have h23 : val a < 2 ^ 23 := by rw [← cv]; exact (lt_iff ha cf).1 hc
  have ht : ¬ a < ExecFloat.Binary.ofNatBits wTiny := by
    rw [lt_iff ha tf, tv, hm]; push Not
    have : (0 : ℝ) ≤ m := by positivity
    linarith only [this]
  rw [pqPos_eq ha]
  rw [ite_eq_left hc]
  show ExecFloat.Binary.toNatBits (if a < ExecFloat.Binary.ofNatBits wTiny then
      a * ExecFloat.Binary.ofNatBits wPI32 else pqMain nf ks kc .tan a) = _
  rw [ite_eq_right ht]
  show ExecFloat.Binary.toNatBits (pqSel (pqQ nf a) (ks (pqR nf a)) (kc (pqR nf a)) 0#32 /
    pqSel (pqQ nf a) (kc (pqR nf a)) (ks (pqR nf a)) 1#32) = _
  obtain ⟨rf, r0, hQ⟩ := red_zero (nf := nf) ha h0 h23 (M := 2 * m + 1) (by rw [hm]; push_cast; ring)
  obtain ⟨kf, kv⟩ := hK.s0 _ rf r0
  have kc1 := hK.c0 _ rf r0
  obtain ⟨cf', -⟩ := hK.c _ rf (by rw [r0]; norm_num)
  have hE : ¬ (pqQ nf a).toNat % 2 = 0 := by omega
  obtain ⟨-, sv, -⟩ := sel_spec (pqQ nf a) 0#32 (ks (pqR nf a)) (kc (pqR nf a))
    (by rw [ite_eq_right hE]; exact cf') (by rw [ite_eq_right hE, kc1]; norm_num)
  obtain ⟨-, cv', cw⟩ := sel_spec (pqQ nf a) 1#32 (kc (pqR nf a)) (ks (pqR nf a))
    (by rw [ite_eq_right hE]; exact kf) (by rw [ite_eq_right hE, kv]; norm_num)
  have hcp := eq_zero_of_bits (cw (by rw [cv', ite_eq_right hE, kv]; simp))
  rw [ite_eq_right hE, kc1] at sv
  simp only [bit1_add0] at sv
  have hb : (pqQ nf a).toNat % 4 / 2 = 1 ↔ m % 2 = 1 := by omega
  have hsp := eq_pm1 _ sv
  rw [hsp, hcp]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [ite_eq_right (by rw [hb, h]; simp), h]; decide +kernel
  · rw [ite_eq_left (hb.2 h), h]; decide +kernel

end Mathri.Pi
