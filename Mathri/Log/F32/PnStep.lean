/-
The roundings of the binary32 tier `p5` of the logarithms (`Mathri.Log.F32.PnFn`), step by step, for its
error (`Mathri.Log.F32.PnKer`): with FMA in any rounding mode, without in round-to-nearest (`hm`). One rounding
in any mode is no worse than the two of a product and a sum to nearest, up to `1.01u` of the product.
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
import Mathri.F32.ModeErr

@[expose] public section

namespace Mathri.Log.LT

open Mathri.IR Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 hiding wordAbs32

set_option exponentiation.threshold 2000

/-- `a·b + c`: finite, one rounding or two. -/
theorem ltMA_step (m : IR.Mode) {nf : Bool} (hm : nf = true → m = .nearest) {a b c : Binary32} (fa : Fin32 a)
    (fb : Fin32 b) (fc : Fin32 c) (h1 : |val a * val b| ≤ 400) (h2 : |val c| ≤ 400) :
    Fin32 (ltMA m nf a b c) ∧ |val (ltMA m nf a b c) - (val a * val b + val c)| ≤
      101 / 100 / 2 ^ 24 * |val a * val b| + 2 / 2 ^ 24 * |val a * val b + val c| + 4 * (1 / 2 ^ 150) := by
  have hs := abs_add_le (val a * val b) (val c)
  have n1 := abs_nonneg (val a * val b)
  have n2 := abs_nonneg (val a * val b + val c)
  cases nf
  · obtain ⟨f, e, -⟩ := fmaM_step m fa fb fc (by linarith only [hs, h1, h2])
    refine ⟨f, e.trans ?_⟩
    linarith only [n1, n2]
  · obtain rfl := hm rfl
    have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 := by norm_num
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
theorem ltW_step (m : IR.Mode) {nf : Bool} (hm : nf = true → m = .nearest) {zw j : ℕ} {rb : Binary32} {r ρ : ℝ} (hj : j < 256)
    (hz1 : wOffT + j * 2 ^ 15 ≤ zw) (hz2 : zw < wOffT + (j + 1) * 2 ^ 15) (fR : Fin32 rb) (vR : val rb = r)
    (hρ : ρ = if nf then 1 / (cT j : ℝ) else r) (hz7 : 7 / 10 ≤ Mathri.Log2.wordAbs32 zw)
    (hc7 : 7 / 10 ≤ (cT j : ℝ)) (hzc : |Mathri.Log2.wordAbs32 zw - cT j| ≤ 1 / 100)
    (hcr : |(cT j : ℝ) * r - 1| ≤ 1 / 2 ^ 24) (hwsb : |Mathri.Log2.wordAbs32 zw * ρ - 1| ≤ 1 / 511) :
    Fin32 (ltW m nf (BitVec.ofNat 32 zw) rb) ∧
      |val (ltW m nf (BitVec.ofNat 32 zw) rb) - (Mathri.Log2.wordAbs32 zw * ρ - 1)| ≤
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
    obtain ⟨f, e2, -⟩ := fmaM_step m fZ fR fm1 (by rw [e]; linarith only [hwsb])
    rw [e] at e2
    exact ⟨f, by linarith only [e2, n1, hη0]⟩
  · obtain rfl := hm rfl
    have hops : ∀ a b c : Binary32, ExecFloat.Binary.mul (ExecFloat.Binary.sub a b .nearest) c .nearest =
        (a - b) * c := fun _ _ _ => rfl
    simp only [↓reduceIte, hops] at hρ ⊢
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
theorem ltY_step (m : IR.Mode) {nf : Bool} (hm : nf = true → m = .nearest) {w a cb : Binary32} {c1 : ℝ} (fw : Fin32 w)
    (hWb : val w * val w ≤ 1 / 1000) (fC1 : Fin32 cb) (vC1 : val cb = c1) (hc1b : |c1| ≤ 1)
    (fA : Fin32 a) (hab : |val a| ≤ 150) :
    Fin32 (ltMA m nf (ExecFloat.Binary.mul w w m) cb a) ∧ ∃ p : ℝ,
      |p - val w * val w * c1| ≤ 21 / 10 / 2 ^ 24 * (val w * val w) + 4 * (1 / 2 ^ 150) ∧
      |val (ltMA m nf (ExecFloat.Binary.mul w w m) cb a) - (p + val a)| ≤
        2 / 2 ^ 24 * |p + val a| + 2 * (1 / 2 ^ 150) := by
  have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 100 := by norm_num
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 150 := by norm_num
  have hW0 : 0 ≤ val w * val w := mul_self_nonneg _
  have hwwc : |val w * val w * c1| ≤ val w * val w := by
    rw [abs_mul, abs_of_nonneg hW0]; exact mul_le_of_le_one_right hW0 hc1b
  have hsc : ∀ {W ε : ℝ}, 0 ≤ ε → |W - val w * val w| ≤ ε → |W * c1 - val w * val w * c1| ≤ ε := by
    intro W ε h0 h
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul h hc1b (abs_nonneg _) h0).trans (by rw [mul_one])
  cases nf
  · obtain ⟨fw2, ew2, -⟩ := mulM_step m fw fw (by rw [abs_of_nonneg hW0]; linarith only [hWb])
    rw [abs_of_nonneg hW0] at ew2
    have hw2c := hsc (by positivity) ew2
    have hw2c' := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul w w m) * c1) (val w * val w * c1)
    obtain ⟨f, e, -⟩ := fmaM_step m fw2 fC1 fA (by
      rw [vC1]
      have := abs_add_le (val (ExecFloat.Binary.mul w w m) * c1) (val a)
      linarith only [this, hw2c, hw2c', hwwc, hWb, hab, hη])
    rw [vC1] at e
    exact ⟨f, val (ExecFloat.Binary.mul w w m) * c1, by linarith only [hw2c, hW0, hη0], e⟩
  · obtain rfl := hm rfl
    have fw2 := mul_fin fw fw (big32 (by rw [abs_of_nonneg hW0]; linarith only [hWb]))
    have ew2 := mul_err fw2
    rw [uη32, abs_of_nonneg hW0] at ew2
    have hw2c := hsc (by positivity) ew2
    have hw2c' := abs_sub_abs_le_abs_sub (val (w * w) * c1) (val w * val w * c1)
    have fm := mul_fin fw2 fC1 (big32 (by rw [vC1]; linarith only [hw2c, hw2c', hwwc, hWb, hη]))
    have em := mul_err fm
    rw [uη32, vC1] at em
    have a1 := abs_sub_abs_le_abs_sub (val (w * w * cb)) (val (w * w) * c1)
    have a2 := abs_add_le (val (w * w * cb)) (val a)
    have f := add_fin fm fA (big32 (by
      linarith only [a1, a2, em, hw2c, hw2c', hwwc, hWb, hab, hη]))
    have ea := round_err (val (w * w * cb) + val a)
    rw [← add_val f, uη32] at ea
    refine ⟨f, val (w * w * cb), ?_, ?_⟩
    · have t1 := abs_sub_le (val (w * w * cb)) (val (w * w) * c1) (val w * val w * c1)
      linarith only [t1, em, hw2c, hw2c', hwwc, hW0, hη0]
    · change |val (w * w * cb + a) - _| ≤ _
      linarith only [ea, abs_nonneg (val (w * w * cb) + val a), hη0]

/-- `a`: finite, one rounding or two. -/
theorem ltA_step (m : IR.Mode) {nf : Bool} (hm : nf = true → m = .nearest) {P : LTWords} {w s : Binary32} {c0 : ℚ}
    (fC0 : Fin32 (d32 P.c0))
    (vC0 : val (d32 P.c0) = c0) (hadd' : P.addA = true → c0 = 1) (fw : Fin32 w) (fs : Fin32 s)
    (hwb : |val w| ≤ 1 / 500) (hc03 : |(c0 : ℝ)| ≤ 3 / 2) (hsb : |val s| ≤ 140) :
    Fin32 (ltA m nf P w s) ∧ |val (ltA m nf P w s) - (val w * c0 + val s)| ≤
      101 / 100 / 2 ^ 24 * |val w * c0| + 2 / 2 ^ 24 * |val w * c0 + val s| + 4 * (1 / 2 ^ 150) := by
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 150 := by norm_num
  unfold ltA
  cases hA : P.addA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := ltMA_step m hm fw fC0 fs (by
      rw [vC0, abs_mul]
      have := mul_le_mul hwb hc03 (abs_nonneg _) (by norm_num); linarith only [this])
      (by linarith only [hsb])
    rw [vC0] at this; exact this
  · simp only [↓reduceIte]
    have h1 : (c0 : ℝ) = 1 := by rw [hadd' hA]; norm_num
    rw [h1, mul_one]
    have n1 := abs_nonneg (val w)
    have a1 := abs_add_le (val w) (val s)
    obtain ⟨f, ea, -⟩ := addM_step m fs fw (by rw [add_comm]; linarith only [a1, hsb, hwb])
    rw [add_comm (val s)] at ea
    exact ⟨f, by linarith only [ea, n1, hη0]⟩

/-- `0·C + T` is `T`. -/
theorem ltS_zero (m : IR.Mode) {nf : Bool} {kf cb tb : Binary32} {t : ℝ} (hkf : Fin32 kf) (fC : Fin32 cb)
    (fT : Fin32 tb) (vT : val tb = t) (ht : |t| ≤ 1) (fz : val kf = 0) :
    val (ltMA m nf kf cb tb) = t := by
  have g := onGrid_val fT
  rw [vT] at g
  cases nf
  · have h := (fmaM_step m hkf fC fT (by rw [fz, zero_mul, zero_add, vT]; linarith only [ht])).2.2
    rw [fz, zero_mul, zero_add, vT] at h
    exact h g
  · obtain ⟨fm, -, em⟩ := mulM_step m hkf fC (by rw [fz, zero_mul, abs_zero]; norm_num)
    rw [fz, zero_mul] at em
    have em := em onGrid_zero
    have h := (addM_step m fm fT (by rw [em, zero_add, vT]; linarith only [ht])).2.2
    rw [em, zero_add, vT] at h
    exact h g

/-- A positive normal word of value `1` is that of `1`. -/
theorem word_one {a : ℕ} (h1 : 2 ^ 23 ≤ a) (h2 : a < 0x7f800000)
    (h : Mathri.Log2.wordAbs32 a = 1) : a = wOne32 := by
  have o : wordAbs32 wOne32 = 1 := by unfold wordAbs32 wOne32; norm_num
  have i1 := f32_word h1 h2
  have i2 := f32_word (a := wOne32) (by unfold wOne32; norm_num) (by unfold wOne32; norm_num)
  have i3 := bits_eq_of_val (x := ExecFloat.Binary.ofNatBits a) (y := ExecFloat.Binary.ofNatBits wOne32)
    (by rw [i1.2, i2.2, h, o]) (by rw [i2.2, o]; norm_num)
  rwa [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 32; omega),
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by decide)] at i3

end Mathri.Log.LT
