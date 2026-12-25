/-
The error of the binary32 tier `p5` of the logarithms (`Mathri.Log.F32.PnFn`): within `2^5` ulp
(`ltFast_spec`, `ltFn_spec`), from an instance `LTInst`.

With `u = 2^-24`, for `k = 0` the bound is `21.9u` for the term left out of the series and `9u` for
the roundings: of the table, `w`, `a` and the result. For `k ≠ 0` the series' term is negligible.
-/
module

public import Mathri.Log.F32.PnFn
public import Mathri.Log2.P1.Poly
public import Mathri.F32.Decode
public import Mathri.Real.Exp2
import Mathri.Log.F32.PnReal
import Mathri.Log2.F32.P1.Core
import Mathri.Log2.F32.P1.Spec
import Mathri.Log2.P1.Err
import Mathri.F32.EFT
import Mathri.F32.Step
import Mathri.F32.Bits
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Log.LT

open Mathri.IR Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 hiding wordAbs32

set_option exponentiation.threshold 2000

/-! ## The error -/

/-- The obligations of an instance: the words decode, `C` is close to `log 2/L`, the tables, and the
polynomial `w·C0 + w²·C1` within `φ·|w|` of `log(1 + w)/L` on `|w| ≤ 1/510`. -/
structure LTInst (nf : Bool) (P : LTWords) (L : ℝ) (Llo Lhi c c0 c1 φ : ℚ) : Prop where
  hL : (Llo : ℝ) ≤ L ∧ L ≤ Lhi
  dec : (decodes P.wC c && decodes P.c0 c0 && decodes P.c1 c1) = true
  base : (decide (69 / 100 ≤ Llo) && decide (Lhi ≤ 24 / 10) && decide (0 ≤ c) && decide (c ≤ 1) &&
    lfNear Llo Lhi c (-Mathri.Real.ln2Hi) (-Mathri.Real.ln2Lo) (1 / 2 ^ 24) &&
    (!P.addA || decide (c0 = 1)) && decide (|c0| * Lhi ≤ 1001 / 1000) && decide (|c1| ≤ 1) &&
    decide (0 ≤ φ) && decide (φ * Lhi ≤ 219 / 10 / 2 ^ 24)) = true
  tab : ltTabOK nf Llo Lhi P.R P.T = true
  poly : ∀ w : ℝ, |w| ≤ 1 / 510 → |w * c0 + w * w * c1 - Real.log (1 + w) / L| ≤ φ * |w|

/-- The polynomial obligation of `LTInst` from one on `[-1/510, 1/510]` against the series to degree
`N`, within `ε`. -/
theorem ltPoly {L : ℝ} (hL : 69 / 100 ≤ L) {c0 c1 : ℚ} {N : ℕ} {ε φ : ℝ}
    (hob : ∀ w ∈ Set.Icc (-(1 / 510) : ℝ) (1 / 510),
      |hornR (subCoefs (([c0, c1] : List ℚ).map (fun q : ℚ => (q : ℝ))) (logCoefs L 0 N)) w| ≤ ε)
    (hφ : ε + (1 / 510) ^ N / (509 / 510 * (69 / 100)) ≤ φ) :
    ∀ w : ℝ, |w| ≤ 1 / 510 → |w * c0 + w * w * c1 - Real.log (1 + w) / L| ≤ φ * |w| := by
  intro w hw
  have hL0 : 0 < L := by linarith only [hL]
  have h := p1Approx hL0 hob (abs_le.1 hw) hw (by norm_num)
  simp only [List.map_cons, List.map_nil, hornR, mul_zero, add_zero] at h
  rw [show w * c0 + w * w * c1 = w * (c0 + w * c1) by ring]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg w))
  have : (1 / 510 : ℝ) ^ N / ((1 - 1 / 510) * L) ≤ (1 / 510) ^ N / (509 / 510 * (69 / 100)) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num; linarith only [hL])
  linarith only [this, hφ]

/-- At `x = 1` the fast path gives `+0`. -/
def ltOneOK (nf : Bool) (P : LTWords) : Bool :=
  ExecFloat.Binary.toNatBits (ltFast nf P (d32 wOne32)) == 0

/-- `a·b + c`: finite, one rounding or two. -/
private theorem ltMA_step (nf : Bool) {a b c : Binary32} (fa : Fin32 a) (fb : Fin32 b) (fc : Fin32 c)
    (h1 : |val a * val b| ≤ 400) (h2 : |val c| ≤ 400) :
    Fin32 (ltMA nf a b c) ∧ |val (ltMA nf a b c) - (val a * val b + val c)| ≤
      101 / 100 / 2 ^ 24 * (|val a * val b| + |val a * val b + val c|) + 4 * (1 / 2 ^ 150) := by
  have hs := abs_add_le (val a * val b) (val c)
  have n1 := abs_nonneg (val a * val b)
  have n2 := abs_nonneg (val a * val b + val c)
  cases nf
  · obtain ⟨f, e, -⟩ := fma_step32 fa fb fc (B := 800) (by linarith only [hs, h1, h2]) (by norm_num)
    refine ⟨f, e.trans ?_⟩
    linarith only [n1, n2]
  · have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 := by norm_num
    have fm := mul_fin fa fb (big32 (h1.trans (by norm_num)))
    have em := mul_err fm
    rw [uη32] at em
    have bm := abs_sub_abs_le_abs_sub (val (a * b)) (val a * val b)
    have hs2 := abs_add_le (val (a * b)) (val c)
    have f := add_fin fm fc (big32 (by linarith only [hs2, bm, em, h1, h2, hη]))
    have ea := round_err (val (a * b) + val c)
    rw [← add_val f, uη32] at ea
    refine ⟨f, ?_⟩
    have t := abs_sub_le (val (a * b + c)) (val (a * b) + val c) (val a * val b + val c)
    have e : val (a * b) + val c - (val a * val b + val c) = val (a * b) - val a * val b := by ring
    have t2 := abs_sub_abs_le_abs_sub (val (a * b) + val c) (val a * val b + val c)
    rw [e] at t t2
    change |val (a * b + c) - _| ≤ _
    linarith only [t, t2, ea, em, n1, n2, hη]

/-- `w`: finite, near `z·ρ - 1`. -/
private theorem ltW_step {nf : Bool} {zw j : ℕ} {rb : Binary32} {r ρ : ℝ} (hj : j < 256)
    (hz1 : wOffT + j * 2 ^ 15 ≤ zw) (hz2 : zw < wOffT + (j + 1) * 2 ^ 15) (fR : Fin32 rb) (vR : val rb = r)
    (hρ : ρ = if nf then 1 / (cT j : ℝ) else r) (hz7 : 7 / 10 ≤ Mathri.Log2.wordAbs32 zw)
    (hc7 : 7 / 10 ≤ (cT j : ℝ)) (hzc : |Mathri.Log2.wordAbs32 zw - cT j| ≤ 1 / 100)
    (hcr : |(cT j : ℝ) * r - 1| ≤ 1 / 2 ^ 24) (hwsb : |Mathri.Log2.wordAbs32 zw * ρ - 1| ≤ 1 / 511) :
    Fin32 (ltW nf (BitVec.ofNat 32 zw) rb) ∧
      |val (ltW nf (BitVec.ofNat 32 zw) rb) - (Mathri.Log2.wordAbs32 zw * ρ - 1)| ≤
        21 / 10 / 2 ^ 24 * |Mathri.Log2.wordAbs32 zw * ρ - 1| + 2 * (1 / 2 ^ 150) := by
  have hoff : wOffT = 1060323328 := rfl
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 150 := by norm_num
  obtain ⟨fZ, vZ⟩ := f32_word (a := zw) (by omega) (by omega)
  have hzg : OnGrid (wordAbs32 zw) := vZ ▸ onGrid_val fZ
  have hmid : wMidT j = wOffT + j * 2 ^ 15 + 2 ^ 14 := rfl
  obtain ⟨fc, vc⟩ := f32_word (a := wMidT j) (by omega) (by omega)
  have hcg : OnGrid (wordAbs32 (wMidT j)) := vc ▸ onGrid_val fc
  have hcT : wordAbs32 (wMidT j) = (cT j : ℝ) := by unfold cT; rw [← wordAbs32_eq]
  rw [hcT] at vc hcg
  set z := wordAbs32 zw
  set ws := z * ρ - 1 with hwsd
  have n1 := abs_nonneg ws
  have ez : (BitVec.ofNat 32 zw).toNat = zw := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold ltW
  simp only []
  rw [ez, lt_center hj hz1 hz2]
  cases nf
  · simp only [Bool.false_eq_true, ↓reduceIte] at hρ ⊢
    obtain ⟨fm1, vm1⟩ := F32.of_decodes (w := wMOne32) (q := -1) (by decide +kernel)
    push_cast at vm1
    have e : val (ExecFloat.Binary.ofNatBits zw : Binary32) *
        val rb + val (d32 wMOne32) = ws := by
      rw [vZ, vR, vm1, hwsd, hρ]; ring
    obtain ⟨f, e2, -⟩ := fma_step32 fZ fR fm1 (B := 1) (by rw [e]; linarith only [hwsb]) (by norm_num)
    rw [e] at e2
    exact ⟨f, by linarith only [e2, n1, hη0]⟩
  · simp only [↓reduceIte] at hρ ⊢
    have hc0' : (0 : ℝ) < cT j := by linarith only [hc7]
    have fd := sub_fin fZ fc (big32 (by rw [vZ, vc]; linarith only [hzc]))
    have vd := sub_exact fd (by
      rw [vZ, vc]
      exact lt_sub hzg hcg (by linarith only [hz7]) (by linarith only [hc7]) (by linarith only [hzc]))
    rw [vZ, vc] at vd
    have ews : z - cT j = ws * cT j := by rw [hwsd, hρ]; field_simp
    have epr : (z - cT j) * r - ws = ws * (cT j * r - 1) := by rw [ews]; ring
    have b1 : |(z - cT j) * r - ws| ≤ |ws| * (1 / 2 ^ 24) := by
      rw [epr, abs_mul]; exact mul_le_mul_of_nonneg_left hcr n1
    have b2 := abs_sub_abs_le_abs_sub ((z - cT j) * r) ws
    have f := mul_fin fd fR (big32 (by rw [vd, vR]; linarith only [b1, b2, hwsb]))
    have e2 := mul_err f
    rw [uη32, vd, vR] at e2
    refine ⟨f, ?_⟩
    have t1 := abs_sub_le (val ((ExecFloat.Binary.ofNatBits zw - ExecFloat.Binary.ofNatBits (wMidT j) :
      Binary32) * rb)) ((z - cT j) * r) ws
    linarith only [t1, e2, b1, b2, n1, hη0]

/-- `y`: finite, a product `p ≈ w²·C1` and one rounding of the sum. -/
private theorem ltY_step {nf : Bool} {w a cb : Binary32} {c1 : ℝ} (fw2 : Fin32 (w * w))
    (ew2 : |val (w * w) - val w * val w| ≤ 1 / 2 ^ 24 * (val w * val w) + 1 / 2 ^ 150)
    (hWb : val w * val w ≤ 1 / 1000) (fC1 : Fin32 cb) (vC1 : val cb = c1) (hc1b : |c1| ≤ 1)
    (fA : Fin32 a) (hab : |val a| ≤ 150) :
    Fin32 (ltMA nf (w * w) cb a) ∧ ∃ p : ℝ,
      |p - val w * val w * c1| ≤ 21 / 10 / 2 ^ 24 * (val w * val w) + 4 * (1 / 2 ^ 150) ∧
      |val (ltMA nf (w * w) cb a) - (p + val a)| ≤ 1 / 2 ^ 24 * |p + val a| + 1 / 2 ^ 150 := by
  have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 100 := by norm_num
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 150 := by norm_num
  have hW0 : 0 ≤ val w * val w := mul_self_nonneg _
  have hw2c : |val (w * w) * c1 - val w * val w * c1| ≤ 1 / 2 ^ 24 * (val w * val w) + 1 / 2 ^ 150 := by
    rw [← sub_mul, abs_mul]
    refine (mul_le_mul ew2 hc1b (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
  have hwwc : |val w * val w * c1| ≤ val w * val w := by
    rw [abs_mul, abs_of_nonneg hW0]; exact mul_le_of_le_one_right hW0 hc1b
  have hw2c' := abs_sub_abs_le_abs_sub (val (w * w) * c1) (val w * val w * c1)
  cases nf
  · obtain ⟨f, e, -⟩ := fma_step32 fw2 fC1 fA (B := 160) (by
      rw [vC1]
      have := abs_add_le (val (w * w) * c1) (val a)
      linarith only [this, hw2c, hw2c', hwwc, hWb, hab, hη]) (by norm_num)
    rw [vC1] at e
    exact ⟨f, val (w * w) * c1, by linarith only [hw2c, hW0, hη0], e⟩
  · have fm := mul_fin fw2 fC1 (big32 (by rw [vC1]; linarith only [hw2c, hw2c', hwwc, hWb, hη]))
    have em := mul_err fm
    rw [uη32, vC1] at em
    have a1 := abs_sub_abs_le_abs_sub (val (w * w * cb)) (val (w * w) * c1)
    have a2 := abs_add_le (val (w * w * cb)) (val a)
    have f := add_fin fm fA (big32 (by
      linarith only [a1, a2, em, hw2c, hw2c', hwwc, hWb, hab, hη]))
    have ea := round_err (val (w * w * cb) + val a)
    rw [← add_val f, uη32] at ea
    refine ⟨f, val (w * w * cb), ?_, ea⟩
    have t1 := abs_sub_le (val (w * w * cb)) (val (w * w) * c1) (val w * val w * c1)
    linarith only [t1, em, hw2c, hw2c', hwwc, hW0, hη0]

/-- `a`: finite, one rounding or two. -/
private theorem ltA_step {nf : Bool} {P : LTWords} {w s : Binary32} {c0 : ℚ} (fC0 : Fin32 (d32 P.c0))
    (vC0 : val (d32 P.c0) = c0) (hadd' : P.addA = true → c0 = 1) (fw : Fin32 w) (fs : Fin32 s)
    (hwb : |val w| ≤ 1 / 500) (hc03 : |(c0 : ℝ)| ≤ 3 / 2) (hsb : |val s| ≤ 140) :
    Fin32 (ltA nf P w s) ∧ |val (ltA nf P w s) - (val w * c0 + val s)| ≤
      101 / 100 / 2 ^ 24 * (|val w * c0| + |val w * c0 + val s|) + 4 * (1 / 2 ^ 150) := by
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 150 := by norm_num
  unfold ltA
  cases hA : P.addA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := ltMA_step nf fw fC0 fs (by
      rw [vC0, abs_mul]
      have := mul_le_mul hwb hc03 (abs_nonneg _) (by norm_num); linarith only [this])
      (by linarith only [hsb])
    rw [vC0] at this; exact this
  · simp only [↓reduceIte]
    have h1 : (c0 : ℝ) = 1 := by rw [hadd' hA]; norm_num
    rw [h1, mul_one]
    have n1 := abs_nonneg (val w)
    have n2 := abs_nonneg (val w + val s)
    have a1 := abs_add_le (val w) (val s)
    have f := add_fin fs fw (big32 (by rw [add_comm]; linarith only [a1, hsb, hwb]))
    have ea := round_err (val s + val w)
    rw [← add_val f, uη32, add_comm (val s)] at ea
    refine ⟨f, ?_⟩
    change |val (s + w) - _| ≤ _
    linarith only [ea, n1, n2, hη0]

/-- `0·C + T` is `T`. -/
private theorem ltS_zero {nf : Bool} {kf cb tb : Binary32} {t : ℝ} (hkf : Fin32 kf) (fC : Fin32 cb)
    (fT : Fin32 tb) (vT : val tb = t) (fz : val kf = 0) (fs : Fin32 (ltMA nf kf cb tb)) :
    val (ltMA nf kf cb tb) = t := by
  have g := roundAt_of_onGrid (onGrid_val fT)
  rw [vT] at g
  cases nf
  · have fs' : Fin32 (ExecFloat.Binary.fma kf (cb)
      tb) := fs
    change val (ExecFloat.Binary.fma kf (cb) _) = _
    rw [fma_val fs', fz, zero_mul, zero_add, vT]; exact g
  · have fm := mul_fin hkf fC (big32 (by rw [fz, zero_mul, abs_zero]; norm_num))
    have em : val (kf * cb) = 0 := by
      have e1 : val (kf * cb) = Model.roundAt fmt (val kf * val (cb)) := by
        rw [val, ExecFloat.Binary.toReal_mul_eq_roundAt fm]; rfl
      rw [e1, fz, zero_mul]; exact roundAt_of_onGrid onGrid_zero
    have fs' : Fin32 (kf * cb + tb) := fs
    change val (kf * cb + _) = _
    rw [add_val fs', em, zero_add, vT]; exact g

/-- A positive normal word of value `1` is that of `1`. -/
private theorem word_one {a : ℕ} (h1 : 2 ^ 23 ≤ a) (h2 : a < 0x7f800000)
    (h : Mathri.Log2.wordAbs32 a = 1) : a = wOne32 := by
  have o : wordAbs32 wOne32 = 1 := by unfold wordAbs32 wOne32; norm_num
  have i1 := f32_word h1 h2
  have i2 := f32_word (a := wOne32) (by unfold wOne32; norm_num) (by unfold wOne32; norm_num)
  have i3 := bits_eq_of_val (x := ExecFloat.Binary.ofNatBits a) (y := ExecFloat.Binary.ofNatBits wOne32)
    (by rw [i1.2, i2.2, h, o]) (by rw [i2.2, o]; norm_num)
  rwa [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 32; omega),
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by decide)] at i3

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **The fast path**: within `32` ulp of `log_b x` on every positive normal `x`. -/
theorem ltFast_spec {nf : Bool} {P : LTWords} {L : ℝ} {Llo Lhi c c0 c1 φ : ℚ}
    (hI : LTInst nf P L Llo Lhi c c0 c1 φ) (hone : ltOneOK nf P = true) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) :
    Fin32 (ltFast nf P x) ∧
      |val (ltFast nf P x) - Real.log (val x) / L| ≤ 32 * ulp (Real.log (val x) / L) := by
  by_cases hx1 : ExecFloat.Binary.toNatBits x = wOne32
  · have e : x = d32 wOne32 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits x, hx1]
    have h3 := beq_iff_eq.1 hone
    have v1 : val (d32 wOne32) = 1 := by
      have := (F32.of_decodes (w := wOne32) (q := 1) (by decide +kernel)).2; simpa using this
    rw [e, v1, Real.log_one, zero_div]
    generalize ltFast nf P (d32 wOne32) = y at h3
    have h4 : y = d32 0 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h3]
    obtain ⟨f, v⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [h4]
    refine ⟨f, ?_⟩
    rw [show val (d32 0) = 0 by rw [v]; norm_num, sub_zero, abs_zero]
    exact mul_nonneg (by norm_num) ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge 0))
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fC, vC⟩ := F32.of_decodes hdec.1.1
  obtain ⟨fC0, vC0⟩ := F32.of_decodes hdec.1.2
  obtain ⟨fC1, vC1⟩ := F32.of_decodes hdec.2
  have hb := hI.base
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hL1, hL2⟩, hC0⟩, hC1⟩, hcn⟩, hadd⟩, hc0b⟩, hc1b⟩, hφ0⟩, hφ1⟩ := hb
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  replace hL1 := (cast hL1).trans' (by push_cast; exact le_rfl) |>.trans hI.hL.1
  replace hL2 := hI.hL.2.trans (cast hL2)
  replace hC0 := cast hC0; replace hC1 := cast hC1; replace hc0b := cast hc0b
  replace hc1b := cast hc1b; replace hφ0 := cast hφ0; replace hφ1 := cast hφ1
  push_cast at hL2 hC0 hC1 hc0b hc1b hφ0 hφ1
  have hadd' : P.addA = true → c0 = 1 := fun hA => by
    rcases hadd with h | h
    · rw [hA] at h; exact absurd h (by decide)
    · exact h
  have hL0 : 0 < L := by linarith only [hL1]
  have hc0L : |(c0 : ℝ)| * L ≤ 1001 / 1000 :=
    (mul_le_mul_of_nonneg_left hI.hL.2 (abs_nonneg _)).trans hc0b
  have hc03 : |(c0 : ℝ)| ≤ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left hL1 (abs_nonneg (c0 : ℝ)); linarith only [this, hc0L]
  obtain ⟨m1, m2⟩ := Mathri.Real.ln2_mem
  have hcL := lfNear_spec hcn hI.hL (a := -Real.log 2)
    ⟨by push_cast; linarith only [m2], by push_cast; linarith only [m1]⟩
  push_cast at hcL
  rw [← sub_eq_add_neg] at hcL
  -- the reduction and the entry
  obtain ⟨-, hxv⟩ := f32_self h1 h2
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ :=
    lt_red_word (ExecFloat.Binary.toNatBits x) h1 h2
  rw [← hxv] at hzx
  obtain ⟨hRl, hTl, hT⟩ := ltTab_spec hI.tab
  obtain ⟨r, t, fR, vR, fT, vT, hE⟩ := hT j hj
  obtain ⟨ρ, hρ, zl7, zh141, hr0, htb, hrb, hcr, hc7, hln, hzr⟩ := ltEntry_spec hE hI.hL
  have hTab : ∀ T : List (BitVec 32), T.length = 256 →
      lq32Tab T ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAddT) >>> 15) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold lq32Tab; rw [hTl, hjj]
  unfold ltFast
  simp only []
  rw [hTab _ hRl, hTab _ hTl]
  -- `z`
  have hoff : wOffT = 1060323328 := rfl
  obtain ⟨fZ, vZ⟩ := f32_word (a := zw) (by omega) (by omega)
  have hzg : OnGrid (wordAbs32 zw) := vZ ▸ onGrid_val fZ
  have hzlo : (zLoT j : ℝ) ≤ wordAbs32 zw := by
    unfold zLoT; rw [← wordAbs32_eq]; exact wordAbs32_le hz1
  have hzhi : wordAbs32 zw ≤ (zHiT j : ℝ) := by
    unfold zHiT; rw [← wordAbs32_eq]; exact wordAbs32_le hz2.le
  have hzwB : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) -
      (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAddT) >>> 23) <<< 23) + 0x40000000#32 =
        BitVec.ofNat 32 zw := by
    apply BitVec.eq_of_toNat_eq
    rw [hzw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hzwB]
  set z := wordAbs32 zw
  obtain ⟨hwsb, hzc, hcase⟩ := hzr z hzlo hzhi
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz141 : z ≤ 141 / 100 := hzhi.trans zh141
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 100 := by norm_num
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 150 := by norm_num
  -- `w`
  set ws := z * ρ - 1 with hwsd
  obtain ⟨fw, ew⟩ := ltW_step (nf := nf) hj hz1 hz2 fR vR hρ hz7 hc7 hzc hcr hwsb
  set w := ltW nf (BitVec.ofNat 32 zw) (ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat)
  have hwb' : |val w| ≤ 1 / 510 := by
    have := abs_sub_abs_le_abs_sub (val w) ws
    linarith only [this, ew, hwsb, hη]
  have hwb : |val w| ≤ 1 / 500 := hwb'.trans (by norm_num)
  -- `kf`
  have hkf0 := lq32_kf hkk hq3
  rw [show cvtF (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAddT) >>> 23).setWidth 64) -
      d32 w128f = lm32Kf ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAddT) >>> 23) from
    (lm32Kf_eq' (by rw [hkk]; exact hq3)).symm] at hkf0
  obtain ⟨hkf, hkv0⟩ := hkf0
  set k : ℤ := (q : ℤ) - 128 with hkd
  have hkv : val (lm32Kf ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAddT) >>> 23)) = k := by
    rw [hkv0, hkd]; push_cast; ring
  have hkb : |(k : ℝ)| ≤ 128 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 128 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  set kf := lm32Kf ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAddT) >>> 23)
  -- `s`
  have hkc : |(k : ℝ) * c| ≤ 128 := by
    rw [abs_mul, abs_of_nonneg hC0]
    have := mul_le_mul hkb hC1 hC0 (by norm_num); linarith only [this]
  obtain ⟨fs, es⟩ := ltMA_step nf hkf fC fT (by rw [hkv, vC]; linarith only [hkc])
    (by rw [vT]; linarith only [htb])
  rw [hkv, vC, vT] at es
  set s := ltMA nf kf (d32 P.wC) (ExecFloat.Binary.ofNatBits (P.T.getD j 0).toNat)
  have hsb : |val s| ≤ 140 := by
    have a1 := abs_sub_abs_le_abs_sub (val s) ((k : ℝ) * c + t)
    have a2 := abs_add_le ((k : ℝ) * c) t
    linarith only [a1, a2, es, hkc, htb, hη]
  -- `w2`
  have hW0 : 0 ≤ val w * val w := mul_self_nonneg _
  have hWb : val w * val w ≤ 1 / 1000 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hwb hwb (abs_nonneg _) (by norm_num); linarith only [this]
  have fw2 := mul_fin fw fw (big32 (by rw [abs_of_nonneg hW0]; linarith only [hWb]))
  have ew2 := mul_err fw2
  rw [uη32, abs_of_nonneg hW0] at ew2
  -- `a`
  obtain ⟨fA, eA⟩ := ltA_step (nf := nf) fC0 vC0 hadd' fw fs hwb hc03 hsb
  set a := ltA nf P w s
  have hwc : |val w * c0| ≤ 1 := by
    rw [abs_mul]; have := mul_le_mul hwb hc03 (abs_nonneg _) (by norm_num); linarith only [this]
  have hab : |val a| ≤ 150 := by
    have a1 := abs_sub_abs_le_abs_sub (val a) (val w * c0 + val s)
    have a2 := abs_add_le (val w * c0) (val s)
    linarith only [a1, a2, eA, hwc, hsb, hη]
  -- `y`
  obtain ⟨fy, p, hp, hy⟩ := ltY_step (nf := nf) fw2 ew2 hWb fC1 vC1 hc1b fA hab
  refine ⟨fy, ?_⟩
  set y := ltMA nf (w * w) (d32 P.c1) a
  -- `log_b x`
  have hdecm := lq_decomp (L := L) hz0 hr0 (k := k) hzx
  rw [← hwsd] at hdecm
  set Y := Real.log (val x) / L with hYd
  have hYS : Y = (k * Real.log 2 - Real.log ρ) / L + Real.log (1 + ws) / L := by rw [hdecm]; ring
  have hP := hI.poly (val w) hwb'
  have hlY : L * |Y| = |Real.log (val x)| := by
    rw [hYd, abs_div, abs_of_pos hL0]; field_simp
  have hwlog := lt_abs_le_log (hwsb.trans (by norm_num))
  have hG0 := abs_nonneg Y
  have hφL : (φ : ℝ) * (L * |Y|) ≤ 219 / 10 / 2 ^ 24 * |Y| := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hI.hL.2 hG0) hφ0
    have h2 := mul_le_mul_of_nonneg_right hφ1 hG0
    linarith only [h1, h2]
  have hφ2 : (φ : ℝ) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (hL1.trans hI.hL.2) hφ0
    linarith only [h1, hφ1]
  -- `s` and `w` against `Y`, by the cases of `k`
  have hKEY : 1 / 2 ^ 26 ≤ L * |Y| ∧ |ws| ≤ 1013 / 1000 * (L * |Y|) ∧
      |val s - (k * Real.log 2 - Real.log ρ) / L| ≤ 35 / 10 / 2 ^ 24 * |Y| + 5 * (1 / 2 ^ 150) ∨
      1 / 2 ^ 26 ≤ L * |Y| ∧ |ws| ≤ 7 / 1000 * (L * |Y|) ∧
      |val s - (k * Real.log 2 - Real.log ρ) / L| ≤ 15 / 2 ^ 24 * |Y| + 5 * (1 / 2 ^ 150) := by
    by_cases hk0 : k = 0
    · left
      have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
      have hxz : val x = z := by rw [← hzx, hk0]; simp
      have hvs : val s = t := ltS_zero hkf fC fT vT (by rw [hkv, hk0']) fs
      have hbig : 1 / 2 ^ 26 ≤ L * |Y| ∧ |ws| ≤ 1013 / 1000 * (L * |Y|) := by
        rcases hcase with ⟨r1, -⟩ | ⟨h, h'⟩
        · have e1 : 1 + ws = val x := by rw [hwsd, hxz, r1]; ring
          rw [e1, ← hlY] at hwlog
          have hne : z ≠ 1 := fun hz => hx1 (word_one h1 h2 (by rw [← hxv, hxz, hz]))
          have hge := near1_grid32 hzg (by
            rw [show z - 1 = ws by rw [hwsd, r1]; ring]; linarith only [hwsb]) hne
          rw [show z - 1 = ws by rw [hwsd, r1]; ring] at hge
          exact ⟨by linarith only [hge, hwlog], by linarith only [hwlog, hge]⟩
        · rw [← hxz, ← hlY] at h h'
          exact ⟨by linarith only [h'], by linarith only [h, h']⟩
      obtain ⟨hY26, hw1⟩ := hbig
      refine ⟨hY26, hw1, ?_⟩
      rcases hcase with ⟨r1, t0⟩ | -
      · rw [hvs, hk0', t0, r1]; simp only [Rat.cast_zero, zero_mul, Real.log_one, sub_zero, zero_div,
          abs_zero]; positivity
      · rw [hk0', zero_mul, zero_sub] at hYS ⊢
        have := lt_s_zero hL0 hwsb hYS hw1 hln
        rw [hvs]; linarith only [this, hη0]
    · right
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have hG : 32 / 100 * |(k : ℝ)| ≤ L * |Y| := by
        rw [hlY, ← hzx, Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow, add_comm]
        have h := abs_sub_abs_le_abs_sub ((k : ℝ) * Real.log 2) (-Real.log z)
        rw [abs_neg, sub_neg_eq_add, abs_mul,
          abs_of_pos (by linarith only [Real.log_two_gt_d9] : (0 : ℝ) < Real.log 2)] at h
        have hlz := lt_log_z hz7 hz141
        have := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (abs_nonneg (k : ℝ))
        linarith only [h, hlz, this, hk1]
      have hY26 : 1 / 2 ^ 26 ≤ L * |Y| := by linarith only [hG, hk1]
      refine ⟨hY26, by linarith only [hwsb, hG, hk1], ?_⟩
      have hρl : |Real.log ρ| ≤ 36 / 100 := by
        have e2 : Real.log ρ = Real.log (1 + ws) - Real.log z := by
          rw [hwsd, show 1 + (z * ρ - 1) = z * ρ by ring, Real.log_mul hz0.ne' hr0.ne']; ring
        have a3 := log_one_add_sub (a := ws) (b := 0) (W := 1 / 511) hwsb (by simp) (by norm_num)
        rw [add_zero, Real.log_one, sub_zero, sub_zero, le_div_iff₀ (by norm_num)] at a3
        rw [e2]
        have := abs_sub (Real.log (1 + ws)) (Real.log z)
        linarith only [this, a3, hwsb, lt_log_z hz7 hz141]
      exact lt_s_far hL0 hη0 hk1 hC0 hG hcL hρl hln es
  -- the bound
  have hR := lt_total hL1 hL2 hYS ew hwb (hwsb.trans (by norm_num)) hc0L hc1b hp eA hy hP hφ0 hφL hφ2 hKEY
  have hul := ulp_ge Y
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hul
  linarith only [hR, hul]

/-- **The whole function**: within `2^5` ulp, given a faithful slow path. -/
theorem ltFn_spec {nf : Bool} {P : LTWords} {L : ℝ} {Llo Lhi c c0 c1 φ : ℚ}
    (hI : LTInst nf P L Llo Lhi c c0 c1 φ) (hone : ltOneOK nf P = true) {g : Fn1}
    (hg : (∀ x : Binary32, Fin32 x → 0 < val x → Fin32 (g.run x) ∧
      |val (g.run x) - Real.log (val x) / L| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds32 g.run) (name : String) :
    (∀ x : Binary32, Fin32 x → 0 < val x → Fin32 ((ltFn nf P g name).run x) ∧
      |val ((ltFn nf P g name).run x) - Real.log (val x) / L| ≤
        2 ^ (5 : ℤ) * ulp (Real.log (val x) / L)) ∧ Log2SpecEnds32 (ltFn nf P g name).run := by
  rw [show (ltFn nf P g name).run = ltF nf P g.run from funext (ltFn_run nf P g name)]
  obtain ⟨hs, hz, hneg, hnan, hinf, hninf⟩ := hg
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ 0 < val x) → ltF nf P g.run x = g.run x := by
    intro x hx
    unfold ltF
    rw [ite_eq_right_iff.2 (fun h => absurd (lq32_pos (lq32_cond h).1 (lq32_cond h).2) hx)]
  refine ⟨fun x hx hpos => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold ltF
    split_ifs with hc
    · rw [show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
      exact ltFast_spec hI hone (lq32_cond hc).1 (lq32_cond hc).2
    · obtain ⟨hf, hb⟩ := hs x hx hpos
      refine ⟨hf, hb.trans (mul_le_mul_of_nonneg_right (by norm_num) ?_)⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rw [hslow x (fun hc => by linarith only [hc.2, h])]; exact hz x hx h
  · rw [hslow x (fun hc => by linarith only [hc.2, h])]; exact hneg x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf32 (fun hc => absurd hc.1 (by decide))]; exact hninf

/-- `ltFn_spec` in base `e`. -/
theorem ltFn_log {nf : Bool} {P : LTWords} {Llo Lhi c c0 c1 φ : ℚ}
    (hI : LTInst nf P 1 Llo Lhi c c0 c1 φ) (hone : ltOneOK nf P = true) {g : Fn1}
    (hg : LogSpec32 g.run 0) (name : String) : LogSpec32 (ltFn nf P g name).run 5 := by
  unfold LogSpec32 at hg ⊢
  have h := ltFn_spec hI hone (g := g) (by simpa only [div_one] using hg) name
  simpa only [div_one] using h

end Mathri.Log.LT
