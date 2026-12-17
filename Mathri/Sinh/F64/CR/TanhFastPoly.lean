/-
The polynomial fast path of the correctly rounded binary64 `tanh` on `2^-27 ≤ a < 1/8`: `p0`'s
Horner scheme (`Mathri.Sinh.thPolyF`) up to `h₃ ≈ P(s)`, `s = a²`, then the pair
`(a, l)`, `l = RN(a·RN(z·h₃))`, and Ziv's test (`Mathri.Sinh.thCR_ziv`).

`p0` bounds every step of Horner's scheme by `2^-51`; here the last step is followed closely:
`h₃` is within `0.43·2^-53` of `C₃ + s·H₅` (`|C₃| ≈ 1/3`, the earlier steps within `2^-51`),
`w = RN(z·h₃)` within `1.11·s·2^-53` of `s·P(s)`, `l` within `0.35·a·s·2^-53` of `a·w`, and
`a·(1 + s·P(s))` within `1.5·a·s·2^-53 + a^14/2^32` of `tanh a` (`Mathri.Sinh.tanh_poly_hb`), so
`a + l` is within `2.97·a·s·2^-53 ≤ 0.75·a·2^-57` of `tanh a` (`thCR_polyR`).
-/
module

public import Mathri.Sinh.F64.TanhPoly
public import Mathri.Sinh.F64.CR.FastFn
public import Mathri.Sinh.F64.CR.TanhZiv
import Mathri.Exp2.F64.CR.Fast
import Mathri.Real.Tanh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The polynomial fast path, on `a`, with the accurate path `acc` on the word of `a`. -/
def thPolyCRF (acc : BitVec 64 → Binary64) (a : Binary64) : Binary64 :=
  let z := a * a
  let h13 := ExecFloat.Binary.fma z (d64 wTC15) (d64 wTC13)
  let h11 := ExecFloat.Binary.fma z h13 (d64 wTC11)
  let h9 := ExecFloat.Binary.fma z h11 (d64 wTC9)
  let h7 := ExecFloat.Binary.fma z h9 (d64 wTC7)
  let h5 := ExecFloat.Binary.fma z h7 (d64 wTC5)
  let h3 := ExecFloat.Binary.fma z h5 (d64 wTC3)
  let l := a * (z * h3)
  zivEF id acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) a l (l * d64 wEM11)

/-- **The pair on reals**, from the last Horner step's bound: `h₃` within `0.46·2^-53` of
`C₃ + s·H₅`, `T` within `p0`'s bound of `a·(1 + s·(C₃ + s·H₅))`. Gives the `a·s`-scaled error
and two-sided bounds on `-l > 0`. -/
theorem thCR_polyR3 {a s z H5 h3 w l T : ℝ} (ha0 : 1 / 2 ^ 27 ≤ a) (ha1 : a < 1 / 8)
    (hs : s = a ^ 2) (hz : |z - s| ≤ 1 / 9007199254740992 * |s| + 1 / 2 ^ 200)
    (hH5 : |H5| ≤ 1 / 2)
    (d3 : |h3 - (-6004799503160661 / 2 ^ 54 + s * H5)| ≤ 46 / 100 / 2 ^ 53 + 1 / 2 ^ 199)
    (ew : |w - z * h3| ≤ 1 / 9007199254740992 * |z * h3| + 1 / 2 ^ 200)
    (el : |l - a * w| ≤ 1 / 9007199254740992 * |a * w| + 1 / 2 ^ 200)
    (hT : |T - a * (1 + s * (-6004799503160661 / 2 ^ 54 + s * H5))| ≤
      a * s * (3 / 2 ^ 54) + a ^ 14 / 2 ^ 32) :
    |a + l - T| ≤ 3 * (a * s) / 2 ^ 53 + 1 / 2 ^ 196 ∧
      32 / 100 * (a * s) ≤ -l ∧ -l ≤ 35 / 100 * (a * s) + 1 / 2 ^ 197 ∧
      1 / 2 ^ 28 ≤ T ∧ T ≤ 1 := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 / 64 := by rw [hs]; nlinarith only [ha, ha1]
  have hs_lo : 1 / 2 ^ 54 ≤ s := by
    rw [hs]; have : (1 / 2 ^ 27 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha0 2
    norm_num at this ⊢; linarith only [this]
  have has_lo : 1 / 2 ^ 81 ≤ a * s := by
    calc (1 : ℝ) / 2 ^ 81 = 1 / 2 ^ 27 * (1 / 2 ^ 54) := by norm_num
      _ ≤ a * s := mul_le_mul ha0 hs_lo (by norm_num) ha.le
  rw [abs_of_nonneg hs0] at hz
  obtain ⟨c3, hc3⟩ : ∃ c : ℝ, c = -6004799503160661 / 2 ^ 54 := ⟨_, rfl⟩
  rw [← hc3] at d3 hT
  have hc3' : |c3| ≤ 33334 / 100000 := by rw [hc3, abs_le]; constructor <;> norm_num
  have hc3_hi : c3 ≤ -(33333 / 100000) := by rw [hc3]; norm_num
  have k3 : |s * H5| ≤ s * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left hH5 hs0
  have bH3 : |c3 + s * H5| ≤ 33334 / 100000 + s / 2 := by
    have := abs_add_le c3 (s * H5); linarith only [this, hc3', k3]
  -- `w`
  obtain ⟨H3, hH3d⟩ : ∃ H, H = c3 + s * H5 := ⟨_, rfl⟩
  rw [← hH3d] at d3 bH3 hT
  have hH3_hi : H3 ≤ -(325 / 1000) := by
    have := (abs_le.1 k3).2; linarith only [hH3d, hc3_hi, this, hs1]
  have bh3 : |h3| ≤ 3413 / 10000 := by
    have := abs_le_of_sub d3; linarith only [this, bH3, hs1]
  have k4 : |(z - s) * h3| ≤ (s / 2 ^ 53 + 1 / 2 ^ 200) * (3413 / 10000) :=
    pm (by linarith only [hz]) bh3
  have k5 : |s * (h3 - H3)| ≤ s * (46 / 100 / 2 ^ 53 + 1 / 2 ^ 199) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left d3 hs0
  have bz : |z| ≤ s + s / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hz; rw [abs_of_nonneg hs0] at this; linarith only [this]
  have k6 : |z * h3| ≤ (s + s / 2 ^ 53 + 1 / 2 ^ 200) * (3413 / 10000) := pm bz bh3
  have d2 : z * h3 - s * H3 = (z - s) * h3 + s * (h3 - H3) := by ring
  have dw : |w - s * H3| ≤ 11430 / 10000 * (s / 2 ^ 53) + 1 / 2 ^ 198 := by
    have t1 := abs_sub_le w (z * h3) (s * H3)
    have t2 : |z * h3 - s * H3| ≤ (s / 2 ^ 53 + 1 / 2 ^ 200) * (3413 / 10000) +
        s * (46 / 100 / 2 ^ 53 + 1 / 2 ^ 199) := by
      rw [d2]; exact (abs_add_le _ _).trans (add_le_add k4 k5)
    have := abs_nonneg (z * h3)
    linarith only [t1, t2, ew, k6, hs0, hs1, this]
  have bsH : |s * H3| ≤ s * (3413 / 10000) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left (by linarith only [bH3, hs1]) hs0
  have bw : |w| ≤ s * (342 / 1000) + 1 / 2 ^ 198 := by
    have := abs_le_of_sub dw; linarith only [this, bsH, hs0]
  -- `l`
  have kaw : |a * w| ≤ a * (s * (342 / 1000) + 1 / 2 ^ 198) := by
    rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left bw ha.le
  have kw : |a * (w - s * H3)| ≤ a * (11430 / 10000 * (s / 2 ^ 53) + 1 / 2 ^ 198) := by
    rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left dw ha.le
  -- the sum
  have hsum : a + l - T = (l - a * w) + a * (w - s * H3) - (T - a * (1 + s * H3)) := by ring
  have has : a * s ≤ a * (1 / 64) := mul_le_mul_of_nonneg_left hs1 ha.le
  have has0 : 0 ≤ a * s := mul_nonneg ha.le hs0
  have ha11 : a ^ 11 ≤ 1 / 8 ^ 11 := by
    calc a ^ 11 ≤ (1 / 8) ^ 11 := pow_le_pow_left₀ ha.le ha1.le 11
      _ = 1 / 8 ^ 11 := by norm_num
  have ha14_as : a ^ 14 ≤ (a * s) * (1 / 8 ^ 11) := by
    rw [show a ^ 14 = (a * s) * a ^ 11 by rw [hs]; ring]
    exact mul_le_mul_of_nonneg_left ha11 has0
  have ha14 : a ^ 14 ≤ a * (1 / 8 ^ 13) := by
    have ha13 : a ^ 13 ≤ 1 / 8 ^ 13 := by
      calc a ^ 13 ≤ (1 / 8) ^ 13 := pow_le_pow_left₀ ha.le ha1.le 13
        _ = 1 / 8 ^ 13 := by norm_num
    rw [show a ^ 14 = a * a ^ 13 by ring]; exact mul_le_mul_of_nonneg_left ha13 ha.le
  have ha14' : 0 ≤ a ^ 14 := by positivity
  have hT' := abs_le.1 hT
  have hsH3 : |a * (s * H3)| ≤ a * (s * (3413 / 10000)) := by
    rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left bsH ha.le
  have hsH3' := abs_le.1 hsH3
  have hsH3_hi : a * (s * H3) ≤ -(325 / 1000) * (a * s) := by
    rw [show a * (s * H3) = (a * s) * H3 by ring]
    have := mul_le_mul_of_nonneg_left hH3_hi has0
    linarith only [this]
  have e1 : a * (1 + s * H3) = a + a * (s * H3) := by ring
  have e2 : a * (s * (3413 / 10000)) = 3413 / 10000 * (a * s) := by ring
  have e3' : a * (11430 / 10000 * (s / 2 ^ 53) + 1 / 2 ^ 198) =
      11430 / 10000 / 2 ^ 53 * (a * s) + a / 2 ^ 198 := by ring
  have e4 : a * (s * (342 / 1000) + 1 / 2 ^ 198) = 342 / 1000 * (a * s) + a / 2 ^ 198 := by ring
  rw [e1] at hT'
  rw [e2] at hsH3'
  rw [e3'] at kw
  rw [e4] at kaw
  have hTlo : a - a / 150 ≤ T := by linarith only [hT'.1, hsH3'.1, has, ha14, ha]
  have hThi : T ≤ a + a / 150 := by linarith only [hT'.2, hsH3'.2, has, ha14, ha]
  have bl : |l - a * w| ≤ 342 / 1000 / 2 ^ 53 * (a * s) + a / 2 ^ 250 + 1 / 2 ^ 200 := by
    have := abs_nonneg (a * w); linarith only [el, kaw, this, ha]
  have bl' := abs_le.1 bl
  have kw' := abs_le.1 kw
  have kaw' := abs_le.1 kaw
  refine ⟨?_, ?_, ?_, by linarith only [hTlo, ha0], by linarith only [hThi, ha1]⟩
  · rw [hsum]
    have t1 := abs_sub (l - a * w + a * (w - s * H3)) (T - a * (1 + s * H3))
    have t2 := abs_add_le (l - a * w) (a * (w - s * H3))
    linarith only [t1, t2, bl, kw, hT, has0, ha14_as, ha14', ha1, ha]
  · have hmul : a * (w - s * H3) = a * w - a * (s * H3) := by ring
    rw [hmul] at kw'
    linarith only [bl'.2, kw'.2, hsH3_hi, has_lo, ha1, ha]
  · linarith only [bl'.1, kaw'.1, has0, ha1, ha]

/-- **The pair on reals**: each hypothesis is one operation, `H₅` the exact Horner value after
`C₃`, `T` within `p0`'s bound of `a·(1 + s·(C₃ + s·H₅))`. -/
theorem thCR_polyR {a s z h5 H5 h3 w l T : ℝ} (ha0 : 1 / 2 ^ 27 ≤ a) (ha1 : a < 1 / 8)
    (hs : s = a ^ 2) (hz : |z - s| ≤ 1 / 9007199254740992 * |s| + 1 / 2 ^ 200)
    (hh5 : |h5 - H5| ≤ 1 / 2 ^ 51) (hH5 : |H5| ≤ 1 / 2)
    (e3 : |h3 - (z * h5 + -6004799503160661 / 2 ^ 54)| ≤
      1 / 9007199254740992 * |z * h5 + -6004799503160661 / 2 ^ 54| + 1 / 2 ^ 200)
    (ew : |w - z * h3| ≤ 1 / 9007199254740992 * |z * h3| + 1 / 2 ^ 200)
    (el : |l - a * w| ≤ 1 / 9007199254740992 * |a * w| + 1 / 2 ^ 200)
    (hT : |T - a * (1 + s * (-6004799503160661 / 2 ^ 54 + s * H5))| ≤
      a * s * (3 / 2 ^ 54) + a ^ 14 / 2 ^ 32) :
    |a + l - T| ≤ 3 * (a * s) / 2 ^ 53 + 1 / 2 ^ 196 ∧
      32 / 100 * (a * s) ≤ -l ∧ -l ≤ 35 / 100 * (a * s) + 1 / 2 ^ 197 ∧
      1 / 2 ^ 28 ≤ T ∧ T ≤ 1 := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 / 64 := by rw [hs]; nlinarith only [ha, ha1]
  rw [abs_of_nonneg hs0] at hz
  obtain ⟨c3, hc3⟩ : ∃ c : ℝ, c = -6004799503160661 / 2 ^ 54 := ⟨_, rfl⟩
  rw [← hc3] at e3 hT
  have hc3' : |c3| ≤ 33334 / 100000 := by rw [hc3, abs_le]; constructor <;> norm_num
  -- `h₃`
  have b5 : |h5| ≤ 1 := by have := abs_le_of_sub hh5; linarith only [this, hH5]
  have k1 : |(z - s) * h5| ≤ (s / 2 ^ 53 + 1 / 2 ^ 200) * 1 := pm (by linarith only [hz]) b5
  have k2 : |s * (h5 - H5)| ≤ s * (1 / 2 ^ 51) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left hh5 hs0
  have k3 : |s * H5| ≤ s * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left hH5 hs0
  have d1 : z * h5 + c3 - (c3 + s * H5) = (z - s) * h5 + s * (h5 - H5) := by ring
  have bz5 : |z * h5 + c3 - (c3 + s * H5)| ≤ s / 2 ^ 53 + s / 2 ^ 51 + 1 / 2 ^ 200 := by
    rw [d1]; have := abs_add_le ((z - s) * h5) (s * (h5 - H5)); linarith only [this, k1, k2]
  have bH3 : |c3 + s * H5| ≤ 33334 / 100000 + s / 2 := by
    have := abs_add_le c3 (s * H5); linarith only [this, hc3', k3]
  have bzc : |z * h5 + c3| ≤ 342 / 1000 := by
    have := abs_le_of_sub bz5; linarith only [this, bH3, hs1]
  have d3 : |h3 - (c3 + s * H5)| ≤ 4207 / 10000 / 2 ^ 53 + 1 / 2 ^ 199 := by
    have := abs_sub_le h3 (z * h5 + c3) (c3 + s * H5)
    have := abs_nonneg (z * h5 + c3)
    linarith only [‹|h3 - (c3 + s * H5)| ≤ _›, e3, bz5, bzc, hs1, this]
  rw [hc3] at d3
  exact thCR_polyR3 ha0 ha1 hs (by rw [abs_of_nonneg hs0]; exact hz) hH5
    (d3.trans (by norm_num)) ew el (by rw [← hc3]; exact hT)

/-- **Ziv's test on the polynomial pair** with width `e = RN(l·(-11·2^-53))`. -/
theorem thPolyZiv_ok {a l : Binary64} {s T : ℝ} (fa : Fin64 a) (fl : Fin64 l)
    (ha0 : 1 / 2 ^ 27 ≤ val a) (ha1 : val a < 1 / 8) (hs0 : 1 / 2 ^ 54 ≤ s) (hs1 : s ≤ 1 / 64)
    (h1 : |val a + val l - T| ≤ 3 * (val a * s) / 2 ^ 53 + 1 / 2 ^ 196)
    (h2 : 32 / 100 * (val a * s) ≤ -val l) (h3 : -val l ≤ 35 / 100 * (val a * s) + 1 / 2 ^ 197)
    (heq : val (a + (l - l * d64 wEM11)) = val (a + (l + l * d64 wEM11))) :
    Fin64 (a + (l - l * d64 wEM11)) ∧ val (a + (l - l * d64 wEM11)) = Model.roundAt fmt T := by
  have ha : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  have has_lo : 1 / 2 ^ 81 ≤ val a * s := by
    calc (1 : ℝ) / 2 ^ 81 = 1 / 2 ^ 27 * (1 / 2 ^ 54) := by norm_num
      _ ≤ val a * s := mul_le_mul ha0 hs0 (by norm_num) ha.le
  have has_hi : val a * s ≤ 1 / 512 := by
    calc val a * s ≤ 1 / 8 * (1 / 64) := mul_le_mul ha1.le hs1 (by linarith only [hs0]) (by norm_num)
      _ = 1 / 512 := by norm_num
  have hl_neg : val l < 0 := by linarith only [h2, has_lo]
  have hal : |val l| = -val l := abs_of_neg hl_neg
  have hal1 : |val l| ≤ 1 := by rw [hal]; linarith only [h3, has_hi]
  obtain ⟨fE, vE⟩ := wEM11_spec
  obtain ⟨fe, ee, -⟩ := rn_mul fl fE hal1 (show |val (d64 wEM11)| ≤ 1 by rw [vE]; norm_num)
    (by norm_num)
  have ee' := weaken_η ee
  rw [vE, show val l * -(11 / 2 ^ 53) = -val l * (11 / 2 ^ 53) by ring,
    abs_of_pos (by linarith only [hl_neg] : (0 : ℝ) < -val l * (11 / 2 ^ 53))] at ee'
  have he' := abs_le.1 ee'
  have he0 : 0 ≤ val (l * d64 wEM11) := by linarith only [he'.1, h2, has_lo]
  have he1 : val (l * d64 wEM11) ≤ 1 := by linarith only [he'.2, h3, has_hi]
  have hH : |val a| ≤ 2 ^ 41 := by rw [abs_of_pos ha]; linarith only [ha1]
  have hm : 3 * (val a * s) / 2 ^ 53 + 1 / 2 ^ 196 +
      (|val l| + val (l * d64 wEM11)) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val (l * d64 wEM11) := by
    rw [hal]; linarith only [he'.1, he'.2, h2, h3, has_lo]
  exact ziv_e fa fl fe h1 he0 he1 (hal1.trans (by norm_num)) hH hm heq

set_option maxRecDepth 10000 in
/-- **The polynomial fast path** on `2^-27 ≤ a < 1/8`: the accurate path, or `RN(tanh a)`. -/
theorem thPolyCR_spec {acc : BitVec 64 → Binary64} {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 8) :
    thPolyCRF acc a = acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) ∨
      (Fin64 (thPolyCRF acc a) ∧ val (thPolyCRF acc a) = Model.roundAt fmt (Real.tanh (val a))) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have aa : |val a| ≤ 1 / 8 := by rw [abs_of_pos ha0]; exact h1.le
  set s := val a ^ 2 with hsd
  have hs0 : 1 / 2 ^ 54 ≤ s := by
    have : (1 / 2 ^ 27 : ℝ) ^ 2 ≤ val a ^ 2 := pow_le_pow_left₀ (by norm_num) h0 2
    rw [hsd]; norm_num at this ⊢; linarith only [this]
  have hs1 : s ≤ 1 / 64 := by rw [hsd]; nlinarith only [ha0, h1]
  have hsp : 0 ≤ s := le_trans (by norm_num) hs0
  -- `z`
  obtain ⟨fz, ez, -⟩ := rn_mul fa fa aa aa (by norm_num)
  have ez' := weaken_η ez
  rw [← sq, ← hsd] at ez'
  have hz : |val (a * a) - s| ≤ s / 2 ^ 52 := by
    rw [abs_of_nonneg hsp] at ez'
    have := abs_le.1 ez'
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs0]
  have az : |val (a * a)| ≤ 1 := by
    have := abs_le.1 hz; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs1, hsp]
  obtain ⟨f3, v3⟩ := tc3
  obtain ⟨f5, v5⟩ := tc5
  obtain ⟨f7, v7⟩ := tc7
  obtain ⟨f9, v9⟩ := tc9
  obtain ⟨f11, v11⟩ := tc11
  obtain ⟨f13, v13⟩ := tc13
  obtain ⟨f15, v15⟩ := tc15
  have c3 : |val (d64 wTC3)| ≤ 34 / 100 := by
    rw [v3, abs_le]; constructor <;> norm_num
  have c5 : |val (d64 wTC5)| ≤ 34 / 100 := by
    rw [v5, abs_le]; constructor <;> norm_num
  have c7 : |val (d64 wTC7)| ≤ 34 / 100 := by
    rw [v7, abs_le]; constructor <;> norm_num
  have c9 : |val (d64 wTC9)| ≤ 34 / 100 := by
    rw [v9, abs_le]; constructor <;> norm_num
  have c11 : |val (d64 wTC11)| ≤ 34 / 100 := by
    rw [v11, abs_le]; constructor <;> norm_num
  have c13 : |val (d64 wTC13)| ≤ 34 / 100 := by
    rw [v13, abs_le]; constructor <;> norm_num
  have c15 : |val (d64 wTC15)| ≤ 34 / 100 := by
    rw [v15, abs_le]; constructor <;> norm_num
  have a1 : ∀ c : ℝ, |c| ≤ 34 / 100 → |c| ≤ 1 := fun c h => h.trans (by norm_num)
  have a15 : |val (d64 wTC15) - val (d64 wTC15)| ≤ 1 / 2 ^ 51 := by simp
  -- Horner
  simp only [thPolyCRF]
  obtain ⟨g13, e13, -⟩ := rn_fma fz f15 f13 az (a1 _ c15) (a1 _ c13) (by norm_num)
  obtain ⟨d13, b13, a13⟩ := th_step hz hsp hs1 a15 (c15.trans (by norm_num)) c13 (weaken_η e13)
  obtain ⟨g11, e11, -⟩ := rn_fma fz g13 f11 az a13 (a1 _ c11) (by norm_num)
  obtain ⟨d11, b11, a11⟩ := th_step hz hsp hs1 d13 b13 c11 (weaken_η e11)
  obtain ⟨g9, e9, -⟩ := rn_fma fz g11 f9 az a11 (a1 _ c9) (by norm_num)
  obtain ⟨d9, b9, a9⟩ := th_step hz hsp hs1 d11 b11 c9 (weaken_η e9)
  obtain ⟨g7, e7, -⟩ := rn_fma fz g9 f7 az a9 (a1 _ c7) (by norm_num)
  obtain ⟨d7, b7, a7⟩ := th_step hz hsp hs1 d9 b9 c7 (weaken_η e7)
  obtain ⟨g5, e5, -⟩ := rn_fma fz g7 f5 az a7 (a1 _ c5) (by norm_num)
  obtain ⟨d5, b5, a5⟩ := th_step hz hsp hs1 d7 b7 c5 (weaken_η e5)
  obtain ⟨g3, e3, -⟩ := rn_fma fz g5 f3 az a5 (a1 _ c3) (by norm_num)
  obtain ⟨-, -, a3⟩ := th_step hz hsp hs1 d5 b5 c3 (weaken_η e3)
  obtain ⟨gw, ew, aw⟩ := rn_mul fz g3 az a3 (by norm_num)
  obtain ⟨gl, el, -⟩ := rn_mul fa gw aa (B := 3) (by linarith only [aw]) (by norm_num)
  have e3' := weaken_η e3
  rw [v3] at e3'
  -- `tanh a` against the exact polynomial
  have hp : |val a * (1 + val a ^ 2 * thP (val a ^ 2))| ≤ 1 := by
    have hP := abs_le.1 (thP_small (sq_nonneg (val a)) (by rw [← hsd]; exact hs1))
    rw [abs_mul, abs_of_pos ha0]
    have : |1 + val a ^ 2 * thP (val a ^ 2)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hP.1, hP.2, hs1, hsp, hsd]
    nlinarith only [this, ha0, h1, abs_nonneg (1 + val a ^ 2 * thP (val a ^ 2))]
  have g := tanh_poly_hb thR ha0.le h1.le hp (by
      rw [show val a * expSd (val a ^ 2) - val a * (1 + val a ^ 2 * thP (val a ^ 2)) *
        expCs (val a ^ 2) = val a * (expSd (val a ^ 2) - (1 + val a ^ 2 * thP (val a ^ 2)) *
        expCs (val a ^ 2)) by ring, thR_eq]
      ring) thR_abs
  rw [← hsd] at g
  have hP : -6004799503160661 / 2 ^ 54 + s * (val (d64 wTC5) + s * (val (d64 wTC7) +
      s * (val (d64 wTC9) + s * (val (d64 wTC11) + s * (val (d64 wTC13) + s * val (d64 wTC15)))))) =
      thP s := by
    rw [v5, v7, v9, v11, v13, v15, thP]
  rw [← hP] at g
  push_cast at g
  have key := thCR_polyR h0 h1 hsd ez' d5 b5 e3' (weaken_η ew) (weaken_η el) g
  unfold zivEF
  simp only
  split_ifs with hb
  · exact Or.inl rfl
  right
  exact thPolyZiv_ok fa gl h0 h1 hs0 hs1 key.1 key.2.1 key.2.2.1 (by rw [eq_of_xor hb])

end Mathri.Sinh
