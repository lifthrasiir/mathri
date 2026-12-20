/-
The tiny arm of `mathri_asinpif_cr`, `0 < |x| < 2^-12` (`aspTiny_acc`):
`a·(RN(1/π) + (a·a)·RN(1/(6π)))` against `a/π + a³/(6π) ≤ asinpi a ≤ a/π + a³/(6π) + a⁵/(10π)`
(`Mathri.Real.arcsin_taylor3`), four roundings of normal binary64 values: within `5·2^-52`
(`aspTiny_real`).
-/
module

public import Mathri.Atanpi.F32.CR.AsinFn
public import Mathri.Atanpi.F32.CR.Ker
public import Mathri.Atanpi.Spec
import Mathri.Real.ArcsinTaylor
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.F32.Bits
import Mathri.F32.InMin
import Mathri.F32.Word
import Mathri.F64.Ops
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.CellPoly FloatLib.Floats _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `RN(1/(6π))` is within `2^-58` of `1/(6π)`. -/
theorem c3_word :
    Fin64 (f64w wAspC3) ∧ |val (f64w wAspC3) - 1 / π / 6| ≤ 1 / 2 ^ 58 := by
  obtain ⟨f, v⟩ := of_decodes (w := wAspC3) (q := 1911387046407553 / 2 ^ 55) (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [show f64w wAspC3 = ExecFloat.Binary.ofNatBits wAspC3 from rfl, v]
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hp : 0 < π := pi_pos
  rw [abs_le]
  push_cast
  constructor
  · rw [show (1911387046407553 / 2 ^ 55 : ℝ) - 1 / π / 6 = (1911387046407553 / 2 ^ 55 * π * 6 - 1) / (π * 6) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith only [h1, h2]
  · rw [show (1911387046407553 / 2 ^ 55 : ℝ) - 1 / π / 6 = (1911387046407553 / 2 ^ 55 * π * 6 - 1) / (π * 6) by
      field_simp]
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1, h2]

/-- The tiny arm in real numbers: `q ≈ a²`, `t ≈ q·c3`, `s ≈ c1 + t`, `y ≈ a·s`, each within
`2^-52` relative; `V` within the bounds of `asinpi a`. -/
theorem aspTiny_real {a q t s y c1 c3 ip V : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2 ^ 12)
    (hip0 : 318 / 1000 ≤ ip) (hip1 : ip ≤ 319 / 1000)
    (ep : |c1 - ip| ≤ 1 / 2 ^ 55) (e3 : |c3 - ip / 6| ≤ 1 / 2 ^ 58)
    (eq : |q - a ^ 2| ≤ 1 / 2 ^ 52 * a ^ 2) (et : |t - q * c3| ≤ 1 / 2 ^ 52 * (q * c3))
    (es : |s - (c1 + t)| ≤ 1 / 2 ^ 52 * (c1 + t)) (ey : |y - a * s| ≤ 1 / 2 ^ 52 * (a * s))
    (hV0 : a * ip + a ^ 3 * ip / 6 ≤ V) (hV1 : V ≤ a * ip + a ^ 3 * ip / 6 + a ^ 5 * ip / 10) :
    |y - V| ≤ 5 / 2 ^ 52 * V := by
  set b := a ^ 2 with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 / 2 ^ 24 := by
    have := mul_le_mul ha1 ha1 ha0.le (by norm_num)
    have e : (1 : ℝ) / 2 ^ 12 * (1 / 2 ^ 12) = 1 / 2 ^ 24 := by norm_num
    rw [hb, sq]; linarith only [this, e]
  have eq' := abs_le.1 eq
  have e3' := abs_le.1 e3
  have ep' := abs_le.1 ep
  have hq0 : b * (1 - 1 / 2 ^ 52) ≤ q := by linarith only [eq'.1]
  have hq1 : q ≤ b * (1 + 1 / 2 ^ 52) := by linarith only [eq'.2]
  have hc30 : 5 / 100 ≤ c3 := by linarith only [e3'.1, hip0]
  have hc31 : c3 ≤ 6 / 100 := by linarith only [e3'.2, hip1]
  -- `t` within `2^-54·b` of `b·ip/6`
  have hqc : q * c3 ≤ 7 / 100 * b := by
    have : q * c3 ≤ (b * (1 + 1 / 2 ^ 52)) * (6 / 100) :=
      mul_le_mul hq1 hc31 (by linarith only [hc30]) (by positivity)
    linarith only [this, hb0]
  have hqc0 : 0 ≤ q * c3 :=
    mul_nonneg (by linarith only [hq0, hb0, hb1]) (by linarith only [hc30])
  have f1 : |c3 * (q - b)| ≤ 6 / 100 * (1 / 2 ^ 52 * b) := by
    rw [abs_mul, abs_of_pos (by linarith only [hc30])]
    exact mul_le_mul hc31 eq (abs_nonneg _) (by norm_num)
  have f2 : |b * (c3 - ip / 6)| ≤ b * (1 / 2 ^ 58) := by
    rw [abs_mul, abs_of_pos hb0]; exact mul_le_mul_of_nonneg_left e3 hb0.le
  have et' : |t - q * c3| ≤ 1 / 2 ^ 52 * (7 / 100 * b) :=
    et.trans (mul_le_mul_of_nonneg_left hqc (by norm_num))
  have ht : |t - b * ip / 6| ≤ b / 2 ^ 54 := by
    have e : t - b * ip / 6 = (t - q * c3) + c3 * (q - b) + b * (c3 - ip / 6) := by ring
    rw [e]
    have g1 := abs_add_le ((t - q * c3) + c3 * (q - b)) (b * (c3 - ip / 6))
    have g2 := abs_add_le (t - q * c3) (c3 * (q - b))
    linarith only [et', f1, f2, hb0, g1, g2]
  have ht' := abs_le.1 ht
  -- `s` within `1.5·2^-52·σ` of `σ = ip·(1 + b/6)`
  set σ := ip + b * ip / 6 with hσ
  have hbip : b * ip ≤ 319 / 1000 * b := by
    have := mul_le_mul_of_nonneg_left hip1 hb0.le; linarith only [this]
  have hbip0 : 0 ≤ b * ip := mul_nonneg hb0.le (by linarith only [hip0])
  have hσ0 : 318 / 1000 ≤ σ := by linarith only [hip0, hbip0, hσ]
  have hct : c1 + t ≤ 33 / 100 := by linarith only [ep'.2, hip1, ht'.2, hbip, hb1]
  have hct0 : 0 ≤ c1 + t := by linarith only [ep'.1, hip0, ht'.1, hbip0, hb1]
  have es' := abs_le.1 es
  have hs : |s - σ| ≤ 3 / 2 * (1 / 2 ^ 52) * σ := by
    rw [abs_le]
    constructor <;> linarith only [es'.1, es'.2, ep'.1, ep'.2, ht'.1, ht'.2, hct, hct0, hb1, hσ0, hσ]
  have hs' := abs_le.1 hs
  have hs0 : 0 ≤ s := by linarith only [hs'.1, hσ0]
  -- `y` within `2.6·2^-52` of `a·σ`
  have ey' := abs_le.1 ey
  have hasσ : a * s ≤ a * σ * (1 + 3 / 2 / 2 ^ 52) := by
    have : s ≤ σ * (1 + 3 / 2 / 2 ^ 52) := by linarith only [hs'.2]
    calc a * s ≤ a * (σ * (1 + 3 / 2 / 2 ^ 52)) := mul_le_mul_of_nonneg_left this ha0.le
      _ = a * σ * (1 + 3 / 2 / 2 ^ 52) := by ring
  have has : |a * (s - σ)| ≤ a * (3 / 2 * (1 / 2 ^ 52) * σ) := by
    rw [abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left hs ha0.le
  have hy : |y - a * σ| ≤ 13 / 5 / 2 ^ 52 * (a * σ) := by
    have e : y - a * σ = (y - a * s) + a * (s - σ) := by ring
    rw [e]
    have haσ : 0 ≤ a * σ := by positivity
    refine (abs_add_le _ _).trans ?_
    have e2 : a * (3 / 2 * (1 / 2 ^ 52) * σ) = 3 / 2 / 2 ^ 52 * (a * σ) := by ring
    have e4 : 1 / 2 ^ 52 * (a * s) ≤ 1 / 2 ^ 52 * (a * σ * (1 + 3 / 2 / 2 ^ 52)) :=
      mul_le_mul_of_nonneg_left hasσ (by norm_num)
    linarith only [ey, has, e2, e4, haσ]
  -- `V` within `2^-48/10` of `a·σ`
  have haσ : a * σ = a * ip + a ^ 3 * ip / 6 := by rw [hσ, hb]; ring
  have h5 : a ^ 5 * ip / 10 ≤ 1 / 2 ^ 48 / 10 * (a * σ) := by
    have e5 : a ^ 5 * ip = (a * ip) * b ^ 2 := by rw [hb]; ring
    have hb2 : b ^ 2 ≤ 1 / 2 ^ 48 := by nlinarith only [hb0, hb1]
    have : (a * ip) * b ^ 2 ≤ (a * ip) * (1 / 2 ^ 48) :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    have hai : a * ip ≤ a * σ := by
      have h3 : 0 ≤ a ^ 3 * ip := by positivity
      rw [haσ]; linarith only [h3]
    linarith only [e5, this, hai]
  have hy' := abs_le.1 hy
  have hP : 0 ≤ a * σ := by positivity
  rw [abs_le]
  constructor <;> linarith only [hy'.1, hy'.2, hV0, hV1, haσ, h5, hP]

/-- One rounding of a positive, normal, finite `z` in the mode `m`: within `2^-52·z`. -/
private theorem op_rel (m : Mode) {r z : ℝ} (hz : 1 / 2 ^ 1022 ≤ z)
    (hr : r = Formats.BinaryInterchange.Model.roundAt fmt z m) : |r - z| ≤ 1 / 2 ^ 52 * z := by
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have h := roundAtM_relErr m (z := z) (by rw [abs_of_pos hz0]; norm_num at hz ⊢; exact hz)
  rw [← hr, abs_of_pos hz0, show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at h
  exact h

/-- `1/π` between `0.318` and `0.319`. -/
private theorem ip_bounds : 318 / 1000 ≤ 1 / π ∧ 1 / π ≤ 319 / 1000 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  constructor
  · rw [le_div_iff₀ pi_pos]; linarith only [h2]
  · rw [div_le_iff₀ pi_pos]; linarith only [h1]

/-- **The tiny arm**, `0 < |x| < 2^-12`. -/
theorem aspTiny_acc (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    Fin64 (aspTinyM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))) ∧
      |val (aspTinyM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))) -
        asinpiR (|F32.val x|)| ≤ 5 / 2 ^ 52 * asinpiR |F32.val x| := by
  obtain ⟨fX, vX⟩ := abs_word hx
  obtain ⟨fA, vA⟩ := extM_spec m fX
  rw [vX] at vA
  set a := |F32.val x| with had
  have ha149 : (2 : ℝ) ^ (-149 : ℤ) ≤ a := by
    have := F32.abs_ge_word hx (k := 1) (by norm_num) hw0
    simpa using this
  have ha149' : 1 / 2 ^ 149 ≤ a := by
    rw [show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]; exact ha149
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha149'
  have ha1 : a ≤ 1 / 2 ^ 12 := by
    have c := (F32.word_cmp32 hx (c := 0x39800000) (by norm_num)).1 hw1
    have cv : F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold F32.wordAbs32; norm_num
    rw [cv] at c; exact c.le
  obtain ⟨fp, ep⟩ := invPi_word
  obtain ⟨f3, e3⟩ := c3_word
  obtain ⟨ip0, ip1⟩ := ip_bounds
  set A := extM m (ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat)
  set c1 := val (f64w wAtpInvPi)
  set c3 := val (f64w wAspC3)
  have e3' := abs_le.1 e3
  have ep' := abs_le.1 ep
  have hc30 : 5 / 100 ≤ c3 := by linarith only [e3'.1, ip0]
  have hc31 : c3 ≤ 6 / 100 := by linarith only [e3'.2, ip1]
  -- q = a·a
  have ha2 : a * a ≤ 1 := by
    have := mul_le_mul ha1 ha1 ha0.le (by norm_num); linarith only [this]
  have ha2' : 1 / 2 ^ 298 ≤ a * a := by
    have := mul_le_mul ha149' ha149' (by norm_num) ha0.le
    have e : (1 : ℝ) / 2 ^ 149 * (1 / 2 ^ 149) = 1 / 2 ^ 298 := by norm_num
    linarith only [this, e]
  obtain ⟨fq, vq⟩ := mulM_spec m fA fA (by rw [vA, abs_of_pos (mul_pos ha0 ha0)]; exact ha2.trans (by norm_num))
  set Q := ExecFloat.Binary.mul A A m
  rw [vA] at vq
  have eq := op_rel m (le_trans (by norm_num) ha2') vq
  have eq' := abs_le.1 eq
  have hq0 : a * a / 2 ≤ val Q := by linarith only [eq'.1, ha2']
  have hq1 : val Q ≤ 2 := by linarith only [eq'.2, ha2]
  -- t = q·c3
  have hqc0 : 1 / 2 ^ 1022 ≤ val Q * c3 := by
    have : a * a / 2 * (5 / 100) ≤ val Q * c3 := mul_le_mul hq0 hc30 (by norm_num) (by linarith only [hq0, ha2'])
    linarith only [this, ha2']
  have hqc1 : val Q * c3 ≤ 1 / 2 := by
    have : val Q * c3 ≤ 2 * (6 / 100) := mul_le_mul hq1 hc31 (by linarith only [hc30]) (by norm_num)
    linarith only [this]
  obtain ⟨ft, vt⟩ := mulM_spec m fq f3 (by rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hqc0)]; exact hqc1.trans (by norm_num))
  set T := ExecFloat.Binary.mul Q (f64w wAspC3) m
  have et := op_rel m hqc0 vt
  have et' := abs_le.1 et
  -- s = c1 + t
  have hct0 : 3 / 10 ≤ c1 + val T := by linarith only [ep'.1, ip0, et'.1, hqc0]
  have hct1 : c1 + val T ≤ 1 := by linarith only [ep'.2, ip1, et'.2, hqc1]
  obtain ⟨fs, vs⟩ := addM_spec m fp ft (by rw [abs_of_pos (by linarith only [hct0])]; exact hct1.trans (by norm_num))
  set S := ExecFloat.Binary.add (f64w wAtpInvPi) T m
  have es := op_rel m (le_trans (by norm_num) hct0) vs
  have es' := abs_le.1 es
  -- y = a·s
  have hs0 : 1 / 4 ≤ val S := by linarith only [es'.1, hct0, hct1]
  have hs1 : val S ≤ 2 := by linarith only [es'.2, hct1]
  have has0 : 1 / 2 ^ 1022 ≤ a * val S := by
    have : 1 / 2 ^ 149 * (1 / 4) ≤ a * val S := mul_le_mul ha149' hs0 (by norm_num) ha0.le
    linarith only [this]
  have has1 : a * val S ≤ 1 := by
    have : a * val S ≤ 1 / 2 ^ 12 * 2 := mul_le_mul ha1 hs1 (by linarith only [hs0]) (by norm_num)
    linarith only [this]
  obtain ⟨fy, vy⟩ := mulM_spec m fA fs (by rw [vA, abs_of_pos (lt_of_lt_of_le (by norm_num) has0)]; exact has1.trans (by norm_num))
  rw [vA] at vy
  have ey := op_rel m has0 vy
  -- the arm
  have hdef : aspTinyM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)) =
      ExecFloat.Binary.mul A S m := rfl
  rw [hdef]
  refine ⟨fy, ?_⟩
  obtain ⟨v0, v1⟩ := Mathri.Real.arcsin_taylor3 ha0 (by norm_num at ha1 ⊢; exact ha1)
  have hV : asinpiR a = arcsin a * (1 / π) := by unfold asinpiR; ring
  have hip0 : 0 ≤ 1 / π := by positivity
  rw [hV]
  refine aspTiny_real ha0 ha1 ip0 ip1 ep e3
    (by rw [sq]; exact eq) et es ey ?_ ?_
  · have := mul_le_mul_of_nonneg_right v0 hip0; linarith only [this]
  · have := mul_le_mul_of_nonneg_right v1 hip0; linarith only [this]

end Mathri.Atanpi
