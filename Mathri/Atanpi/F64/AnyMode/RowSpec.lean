/-
**`asinpi` and `acospi` by `Mathri.Atanpi.F64.AnyMode.RowFn` are rounded in the mode or NaN** in the directed
modes, for `|x| < 1` (`asnRow_spec`, `acsRow_spec`): the rounding test (`zivM_spec`), the arms of the
reduction around the kernel (`rowKer_spec`), and the tiny arguments.
-/
module

public import Mathri.Atanpi.F64.AnyMode.RowFn
public import Mathri.Atanpi.F64.AnyMode.Cell
public import Mathri.Atanpi.Spec
public import Mathri.Promise.AltDir64
public import Mathri.Atan.F64.AnyMode.ArcSpec
import Mathri.Atanpi.F64.AnyMode.RowKer
import Mathri.Atanpi.F64.AnyMode.RowTinySpec
import Mathri.Atanpi.F64.AnyMode.QuickRed
import Mathri.Atanpi.F64.TnSpec
import Mathri.Atanpi.F64.ArcSpec
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.PnShell
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atan.F64.P0.SqRed
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Split
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The rounding test -/

/-- **The test** with a width of `15/16·2^-61·|mw|`: NaN, or `X` rounded in the mode. -/
theorem zivM_spec (m : Mode) {mw h l : Binary64} {X : ℝ} (fw : Fin64 mw) (fh : Fin64 h) (fl : Fin64 l)
    (w0 : 1 / 2 ^ 70 ≤ |val mw|) (w1 : |val mw| ≤ 2) (hX : |val h + val l - X| ≤ |val mw| * (78 / 100 / 2 ^ 61))
    (hl : |val l| ≤ |val mw| * (71 / 1000 / 2 ^ 8)) (X0 : 1 / 2 ^ 70 ≤ |X|) (X1 : |X| ≤ 2) :
    zivM m (d64 wRowE) mw h l = altNaN64 ∨ IsRound m X (zivM m (d64 wRowE) mw h l) := by
  obtain ⟨fE, vE⟩ : Fin64 (d64 wRowE) ∧ val (d64 wRowE) = 15 / 2 ^ 65 := by
    have a := of_decodes (w := wRowE) (q := 15 / 2 ^ 65) (by decide +kernel)
    exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
  have big : (64 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hh : |val h| ≤ 3 := by
    have h1 := abs_le_of_sub hX
    have h2 := abs_sub (val h + val l) (val l)
    rw [add_sub_cancel_right] at h2
    linarith only [h1, h2, hl, X1, w1]
  unfold zivM
  dsimp only
  generalize d64 wRowE = E at *
  -- one end
  have key : ∀ {F : Binary64} {f : ℝ}, Fin64 F → val F = f → |f| ≤ 15 / 2 ^ 65 →
      Fin64 (ExecFloat.Binary.add h (ExecFloat.Binary.fma mw F l m) m) ∧ ∃ d : ℝ,
        val (ExecFloat.Binary.add h (ExecFloat.Binary.fma mw F l m) m) = Model.roundAt fmt (val h + d) m ∧
        |d - (val mw * f + val l)| ≤ |val mw| * (145 / 1000 / 2 ^ 61) := by
    intro F f fF vF hf
    have a1 : |val mw * f| ≤ |val mw| * (15 / 2 ^ 65) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)
    have a2 := abs_add_le (val mw * f) (val l)
    obtain ⟨g, v⟩ := fmaM_val m fw fF fl (by rw [vF]; linarith only [a1, a2, hl, w1, big])
    have ev := am_weaken (roundAtM_err m (val mw * f + val l))
    rw [vF] at v
    rw [← v] at ev
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 70 * (1 / 2 ^ 100) := by norm_num
    have ev' : |val (ExecFloat.Binary.fma mw F l m) - (val mw * f + val l)| ≤
        |val mw| * (145 / 1000 / 2 ^ 61) := by linarith only [ev, a1, a2, hl, w0, t]
    have b := abs_le_of_sub ev'
    obtain ⟨g2, v2⟩ := addM_spec m fh g (by
      have := abs_add_le (val h) (val (ExecFloat.Binary.fma mw F l m))
      linarith only [this, b, a1, a2, hl, hh, w1, big])
    exact ⟨g2, _, v2, ev'⟩
  obtain ⟨f1, d1, v1, r1⟩ := key (neg_fin fE) (by rw [val_neg fE, vE])
    (by rw [abs_neg, abs_of_pos (by positivity)])
  obtain ⟨f2, d2, v2, r2⟩ := key fE vE (by rw [abs_of_pos (by positivity)])
  split_ifs with hc
  swap
  · exact .inl rfl
  right
  have heq : val (ExecFloat.Binary.add h (ExecFloat.Binary.fma mw (-E) l m) m) =
      val (ExecFloat.Binary.add h (ExecFloat.Binary.fma mw E l m) m) := by
    have h1 := congrArg BitVec.toNat hc
    rw [sp64_bits, sp64_bits] at h1
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.add h (ExecFloat.Binary.fma mw (-E) l m) m),
      h1, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [v1, v2] at heq
  have p70 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 70 := by
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p2 : (2 : ℝ) ≤ 2 ^ (900 : ℤ) := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ 900 by norm_num)
    rwa [zpow_one] at this
  refine isRound_mid f1 ?_ (p70.trans X0) (X1.trans p2)
  rw [v1]
  rw [abs_le] at r1 r2 hX
  have w2 : 0 < |val mw| := lt_of_lt_of_le (by positivity) w0
  rcases abs_cases (val mw) with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] at r1 r2 hX w2
  · exact (roundAtM_squeeze m (by linarith only [r1.2, hX.2, w2]) (by linarith only [r2.1, hX.1, w2]) heq).symm
  · rw [heq]
    exact (roundAtM_squeeze m (by linarith only [r2.2, hX.2, w2]) (by linarith only [r1.1, hX.1, w2])
      heq.symm).symm

/-! ## The arms -/

/-- What the tests need of the kernel's sum `h + l` near `X`, `mw` the width of the test over `15/16·2^-61`. -/
structure RowClose (h l mw : Binary64) (X : ℝ) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  fw : Fin64 mw
  w0 : 1 / 2 ^ 70 ≤ |val mw|
  w1 : |val mw| ≤ 2
  hX : |val h + val l - X| ≤ |val mw| * (78 / 100 / 2 ^ 61)
  hl : |val l| ≤ |val mw| * (71 / 1000 / 2 ^ 8)
  X0 : 1 / 2 ^ 70 ≤ |X|
  X1 : |X| ≤ 1
  wX : |val mw| ≤ 7 * |X|

theorem RowClose.ziv {h l mw : Binary64} {X : ℝ} (H : RowClose h l mw X) (m : Mode) :
    zivM m (d64 wRowE) mw h l = altNaN64 ∨ IsRound m X (zivM m (d64 wRowE) mw h l) :=
  zivM_spec m H.fw H.fh H.fl H.w0 H.w1 H.hX H.hl H.X0 (H.X1.trans (by norm_num))

private theorem mul_S {z c : ℝ} (hz : 0 < z) : c * z * arcS z = c * (Real.arcsin z / Real.pi) := by
  unfold arcS; field_simp

/-- **From the kernel to the test**, for the constants `C`, the multiplier `M` and the width `mw`. -/
private theorem row_close (m : Mode) {u v mm ml C mw : Binary64} {z M X : ℝ} (fu : Fin64 u) (fv : Fin64 v)
    (fm : Fin64 mm) (fml : Fin64 ml) (fC : Fin64 C) (z0 : 0 < z) (z1 : z ≤ 1 / 2)
    (hW : val u * val v = z * z) (hM1 : |M| ≤ 1)
    (hmm : |val mm + val ml - M| ≤ |M| / 2 ^ 92) (hml : |val ml| ≤ |M| * (1001 / 1000 / 2 ^ 52))
    (hex : val ml = 0 ∨ ∃ n : ℤ, val u * val v = n * 2 ^ (-54 : ℤ))
    (hC1 : |val C| ≤ 1) (hC2 : val C = 0 ∨ 1 / 2 ≤ |val C|) (hX : val C + M * arcS z = X)
    (X0 : 1 / 2 ^ 70 ≤ |X|) (X1 : |X| ≤ 1) (hMX : |M| ≤ 6 * |X|) (hCX : |val C| ≤ 3 * |X|)
    (fw : Fin64 mw) (w0 : 1 / 2 ^ 70 ≤ |val mw|) (w1 : |val mw| ≤ 2) (wM : |M| ≤ |val mw| * (1 + 1 / 2 ^ 50))
    (wX : |X| ≤ |val mw| * 2 ^ 28) (hw : mw = mm ∨ |val mw| ≤ 6 * |X|) :
    RowClose (rowKer m CR.RowData.T u v mm ml C).1 (rowKer m CR.RowData.T u v mm ml C).2 mw X := by
  obtain ⟨fh, fl, E, L⟩ := rowKer_spec m fu fv fm fml fC z0 z1 hW hM1 hmm hml hex hC1 hC2
    (by rw [hX]; exact X0) (by rw [hX]; exact hMX) (by rw [hX]; exact hCX)
  rw [hX] at E L
  have w2 : 0 < |val mw| := lt_of_lt_of_le (by positivity) w0
  refine ⟨fh, fl, fw, w0, w1, by linarith only [E, wM, wX, w2], by linarith only [L, wM, wX, w2], X0, X1, ?_⟩
  rcases hw with rfl | hw
  · have h1 := abs_add_le (val mw + val ml - M) (M - val ml)
    rw [show val mw + val ml - M + (M - val ml) = val mw by ring] at h1
    have h2 := abs_sub M (val ml)
    linarith only [h1, h2, hmm, hml, hMX, abs_nonneg X]
  · linarith only [hw, abs_nonneg X]

/-- The facts of `x` and `a = |x|` that the arms share, from `1/2` up. -/
private theorem hi_facts (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    Fin64 (qkOma m a) ∧ val (qkOma m a) * val (d64 wHalf64) = √((1 - val a) / 2) * √((1 - val a) / 2) ∧
      ∃ n : ℤ, val (qkOma m a) * val (d64 wHalf64) = n * 2 ^ (-54 : ℤ) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fh, vh⟩ := sq_half
  have g := sterbenz (onGrid_val f1) (onGrid_val fa) (by rw [v1]; linarith only [h0])
    (by rw [v1]; linarith only [h1])
  have g' : OnGrid (val (d64 wOne64) - val a) := by rw [← g]; exact onGrid_roundAt _
  have big : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f, v⟩ := subM_exact m f1 fa (by
    rw [v1, abs_of_pos (by linarith only [h1])]; linarith only [h0, big]) g'
  rw [v1] at v
  have vh' : val (d64 wHalf64) = 1 / 2 := vh
  obtain ⟨-, -, zz, -⟩ := arc_hi_z h0 h1
  refine ⟨f, ?_, ?_⟩
  · rw [zz]; exact congrArg₂ (· * ·) v vh'
  · obtain ⟨n, hn⟩ := (IsMul.one (K := -53) (by norm_num)).sub
      (isMul_half (onGrid_val fa) (by rw [abs_of_pos (by linarith only [h0])]; exact h0))
    refine ⟨n, (congrArg₂ (· * ·) v vh').trans ?_⟩
    rw [hn, show (2 : ℝ) ^ (-54 : ℤ) = 2 ^ (-53 : ℤ) * (1 / 2) by norm_num]; ring

/-- The root and its correction with the sign `σ`, as the kernel wants them. -/
private theorem hi_root (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    ∃ Z : ℝ, Z = 2 * √((1 - val a) / 2) ∧ 1 / 2 ^ 27 ≤ Z ∧ Z ≤ 1 ∧
      Fin64 (qkM m a) ∧ Fin64 (qkMl m a) ∧ Z ≤ |val (qkM m a)| * (1 + 1 / 2 ^ 50) ∧ |val (qkM m a)| ≤ 2 ∧
      |val (qkM m a) + val (qkMl m a) - Z| ≤ |Z| / 2 ^ 92 ∧
      |val (-qkM m a) + val (-qkMl m a) - -Z| ≤ |-Z| / 2 ^ 92 ∧
      |val (qkMl m a)| ≤ |Z| * (1001 / 1000 / 2 ^ 52) ∧ |val (-qkMl m a)| ≤ |-Z| * (1001 / 1000 / 2 ^ 52) ∧
      |val (-qkM m a)| = |val (qkM m a)| := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := qk_sqrt m fa h0 h1
  obtain ⟨z0, -, -, z2⟩ := arc_hi_z h0 h1
  rw [z2] at g3 g4 g5 g6
  have hZ : 0 < 2 * √((1 - val a) / 2) := by linarith only [z0]
  refine ⟨_, rfl, g5, g6, g1, g2, ?_, ?_, ?_, ?_, ?_, ?_, by rw [val_neg g1, abs_neg]⟩
  all_goals (generalize 2 * √((1 - val a) / 2) = Z at *)
  · have := abs_le.1 g3
    have k := abs_le.1 g4
    have := le_abs_self (val (qkM m a))
    linarith only [this, k.2, (abs_le.1 g3).1, hZ]
  · have h1 := abs_add_le (val (qkM m a) + val (qkMl m a) - Z) (Z - val (qkMl m a))
    rw [show val (qkM m a) + val (qkMl m a) - Z + (Z - val (qkMl m a)) = val (qkM m a) by ring] at h1
    have h2 := abs_sub Z (val (qkMl m a))
    rw [abs_of_pos hZ] at h2
    linarith only [h1, h2, g3, g4, g6, hZ]
  · rw [abs_of_pos hZ]; exact g3
  · rw [val_neg g1, val_neg g2, abs_neg, abs_of_pos hZ,
      show -val (qkM m a) + -val (qkMl m a) - -Z = -(val (qkM m a) + val (qkMl m a) - Z) by ring, abs_neg]
    exact g3
  · rw [abs_of_pos hZ]; exact g4
  · rw [val_neg g2, abs_neg, abs_neg, abs_of_pos hZ]; exact g4

/-- The value of `c ± 2·arcsin(z)/π` by its parts. -/
private theorem hi_val {C Z z : ℝ} (hz : 0 < z) (hZ : Z = 2 * z) :
    C + Z * arcS z = C + 2 * (Real.arcsin z / Real.pi) ∧
      C + -Z * arcS z = C - 2 * (Real.arcsin z / Real.pi) := by
  rw [hZ, mul_S hz, show -(2 * z) = -2 * z by ring, mul_S hz]
  exact ⟨rfl, by ring⟩

private theorem c_half : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have a := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨a.1, a.2.trans (by push_cast; ring)⟩

private theorem c_mhalf : Fin64 (d64 0xbfe0000000000000) ∧ val (d64 0xbfe0000000000000) = -(1 / 2) := by
  have a := of_decodes (w := 0xbfe0000000000000) (q := -(1 / 2)) (by decide +kernel)
  exact ⟨a.1, a.2.trans (by push_cast; ring)⟩

/-- `x·S(|x|)` is `arcsin(x)/π`. -/
private theorem lo_val {X A : ℝ} (hA : A = |X|) (h0 : 0 < A) :
    X * arcS A = Real.arcsin X / Real.pi ∧ -X * arcS A = -(Real.arcsin X / Real.pi) := by
  have k : X * arcS A = Real.arcsin X / Real.pi := by
    rcases abs_cases X with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hA
    · have := mul_S (c := 1) h0; rw [one_mul, one_mul] at this; rw [← hA]; exact this
    · have := mul_S (c := -1) h0
      rw [show X = -A by linarith only [hA], Real.arcsin_neg]
      rw [show -A = -1 * A by ring, this]; ring
  exact ⟨k, by rw [neg_mul, k]⟩

/-- `asinpi` above its tiny arguments. -/
theorem asn_arm (m : Mode) {a x : Binary64} (fa : Fin64 a) (hx : Fin64 x) (hxa : val a = |val x|)
    (a0 : 1 / 2 ^ 32 ≤ val a) (a1 : val a < 1) :
    RowClose (rowHL m CR.RowData.T cAsin a x).1 (rowHL m CR.RowData.T cAsin a x).2 (rowWd cAsin a (rowM m cAsin a x))
      (asinpiR (val x)) := by
  have hap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fh, vh⟩ := sq_half
  have hlt : decide (a < d64 wHalf64) = true ↔ val a < 1 / 2 := arc_lo_iff fa
  unfold rowWd rowHL rowM rowMl rowCc
  by_cases hlo : val a < 1 / 2
  · rw [hlt.2 hlo]
    simp only [cAsin, ↓reduceIte, Bool.false_eq_true]
    have t := arc_third hlo.le
    have t0 := arc_nonneg hap.le
    have tl := arc_le_arc hap.le a1.le
    obtain ⟨e, -⟩ := lo_val hxa hap
    have R : |asinpiR (val x)| = Real.arcsin (val a) / Real.pi := by
      unfold asinpiR
      rcases abs_cases (val x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hxa
      · rw [← hxa, abs_of_nonneg t0]
      · rw [show val x = -val a by linarith only [hxa], Real.arcsin_neg, neg_div, abs_neg, abs_of_nonneg t0]
    refine row_close m fa fa hx fz fz hap hlo.le rfl (M := val x) (by rw [← hxa]; exact a1.le)
      (by rw [vz, add_zero, sub_self, abs_zero]; positivity) (by rw [vz, abs_zero]; positivity) (.inl vz)
      (by rw [vz, abs_zero]; norm_num) (.inl vz) (by rw [vz, zero_add]; exact e)
      (by rw [R]; linarith only [tl, a0]) (by rw [R]; linarith only [t]) (by rw [R, ← hxa]; linarith only [tl, t0])
      (by rw [R, vz, abs_zero]; linarith only [t0]) hx (by rw [← hxa]; linarith only [a0])
      (by rw [← hxa]; linarith only [a1]) (by rw [← hxa]; linarith only [hap]) ?_ (.inl rfl)
    rw [R, ← hxa]
    have k := Real.mul_le_sin (Real.arcsin_nonneg.2 hap.le) (Real.arcsin_le_pi_div_two (val a))
    rw [Real.sin_arcsin (by linarith only [hap]) a1.le,
      show 2 / Real.pi * Real.arcsin (val a) = 2 * (Real.arcsin (val a) / Real.pi) by ring] at k
    linarith only [k, hap]
  have h12 := not_lt.1 hlo
  rw [Bool.eq_false_iff.2 fun h => hlo (hlt.1 h)]
  obtain ⟨fo, hW, hex⟩ := hi_facts m fa h12 a1
  obtain ⟨Z, hZ, l0, l1, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hi_root m fa h12 a1
  obtain ⟨z0, z1, -, -⟩ := arc_hi_z h12 a1
  have t := arc_third z1
  have t0 := arc_nonneg z0.le
  have aZ : |Z| = Z := abs_of_pos (lt_of_lt_of_le (by positivity) l0)
  have hneg : decide (x < d64 wZero64) = true ↔ val x < 0 := by
    rw [decide_eq_true_iff, lt_iff hx fz, vz]
  have ef : asinpiR (val a) = 1 / 2 - 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
    unfold asinpiR; rw [sq_halve h12 a1.le]; field_simp
  by_cases hs : val x < 0
  · rw [hneg.2 hs]
    simp only [cAsin, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
    have hxv : val x = -val a := by rw [abs_of_neg hs] at hxa; linarith only [hxa]
    have e : val (d64 0xbfe0000000000000) + Z * arcS √((1 - val a) / 2) = asinpiR (val x) := by
      rw [(hi_val z0 hZ).1, c_mhalf.2, hxv]
      have : asinpiR (-val a) = -asinpiR (val a) := by unfold asinpiR; rw [Real.arcsin_neg, neg_div]
      rw [this, ef]; ring
    have R : asinpiR (val x) ≤ -(1 / 6) ∧ -(1 / 2) ≤ asinpiR (val x) := by
      rw [← e, (hi_val z0 hZ).1, c_mhalf.2]; constructor <;> linarith only [t, t0]
    have R' : |asinpiR (val x)| = -asinpiR (val x) := abs_of_neg (by linarith only [R.1])
    exact row_close m fo fh g1 g2 c_mhalf.1 z0 z1 hW (M := Z) (by rw [aZ]; exact l1) g5 g7 (.inr hex)
      (by rw [c_mhalf.2]; norm_num [abs_of_pos]) (.inr (by rw [c_mhalf.2]; norm_num [abs_of_pos])) e
      (by rw [R']; linarith only [R.1]) (by rw [R']; linarith only [R.2]) (by rw [aZ, R']; linarith only [R.1, l1])
      (by rw [c_mhalf.2, abs_neg, abs_of_pos (by norm_num), R']; linarith only [R.1]) g1
      (by linarith only [g3, l0, g4]) g4 (by rw [aZ]; exact g3) (by rw [R']; linarith only [R.2, g3, l0, g4]) (.inl rfl)
  · rw [Bool.eq_false_iff.2 fun h => hs (hneg.1 h)]
    simp only [cAsin, Bool.false_eq_true, ↓reduceIte]
    have hxv : val x = val a := by rw [abs_of_nonneg (not_lt.1 hs)] at hxa; exact hxa.symm
    have e : val (d64 0x3fe0000000000000) + -Z * arcS √((1 - val a) / 2) = asinpiR (val x) := by
      rw [(hi_val z0 hZ).2, c_half.2, hxv, ef]
    have R : 1 / 6 ≤ asinpiR (val x) ∧ asinpiR (val x) ≤ 1 / 2 := by
      rw [hxv, ef]; constructor <;> linarith only [t, t0]
    have R' : |asinpiR (val x)| = asinpiR (val x) := abs_of_pos (by linarith only [R.1])
    exact row_close m fo fh (neg_fin g1) (neg_fin g2) c_half.1 z0 z1 hW (M := -Z) (by rw [abs_neg, aZ]; exact l1)
      g6 g8 (.inr hex) (by rw [c_half.2]; norm_num [abs_of_pos])
      (.inr (by rw [c_half.2]; norm_num [abs_of_pos])) e
      (by rw [R']; linarith only [R.1]) (by rw [R']; linarith only [R.2])
      (by rw [abs_neg, aZ, R']; linarith only [R.1, l1])
      (by rw [c_half.2, abs_of_pos (by norm_num), R']; linarith only [R.1]) (neg_fin g1)
      (by rw [g9]; linarith only [g3, l0, g4]) (by rw [g9]; exact g4) (by rw [abs_neg, aZ, g9]; exact g3)
      (by rw [R', g9]; linarith only [R.2, g3, l0, g4]) (.inl rfl)

/-- `acospi` above its tiny arguments. -/
theorem acs_arm (m : Mode) {a x : Binary64} (fa : Fin64 a) (hx : Fin64 x) (hxa : val a = |val x|)
    (a0 : 1 / 2 ^ 61 ≤ val a) (a1 : val a < 1) :
    RowClose (rowHL m CR.RowData.T cAcos a x).1 (rowHL m CR.RowData.T cAcos a x).2 (rowWd cAcos a (rowM m cAcos a x))
      (acospiR (val x)) := by
  have hap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fh, vh⟩ := sq_half
  obtain ⟨fo1, vo1⟩ := wOne64_spec
  have hlt : decide (a < d64 wHalf64) = true ↔ val a < 1 / 2 := arc_lo_iff fa
  have eA : acospiR (val x) = 1 / 2 - Real.arcsin (val x) / Real.pi := by
    unfold acospiR; rw [Real.arccos_eq_pi_div_two_sub_arcsin]; field_simp
  unfold rowWd rowHL rowM rowMl rowCc
  by_cases hlo : val a < 1 / 2
  · rw [hlt.2 hlo]
    simp only [cAcos, ↓reduceIte]
    have t := arc_third hlo.le
    have t0 := arc_nonneg hap.le
    obtain ⟨-, e⟩ := lo_val hxa hap
    have hb : |Real.arcsin (val x) / Real.pi| ≤ 1 / 6 := by
      rcases abs_cases (val x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hxa
      · rw [← hxa, abs_of_nonneg t0]; exact t
      · rw [show val x = -val a by linarith only [hxa], Real.arcsin_neg, neg_div, abs_neg, abs_of_nonneg t0]
        exact t
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    have R : 1 / 3 ≤ acospiR (val x) ∧ acospiR (val x) ≤ 2 / 3 := by
      rw [eA]; constructor <;> linarith only [b1, b2]
    have R' : |acospiR (val x)| = acospiR (val x) := abs_of_pos (by linarith only [R.1])
    have em : |val (-x)| = val a := by rw [val_neg hx, abs_neg, hxa]
    have vh' : val (d64 wHalf64) = 1 / 2 := vh
    exact row_close m fa fa (neg_fin hx) fz c_half.1 hap hlo.le rfl (M := val (-x)) (by rw [em]; exact a1.le)
      (by rw [vz, add_zero, sub_self, abs_zero]; positivity) (by rw [vz, abs_zero]; positivity) (.inl vz)
      (by rw [c_half.2]; norm_num [abs_of_pos]) (.inr (by rw [c_half.2]; norm_num [abs_of_pos]))
      (by rw [c_half.2, val_neg hx, e, eA]; ring)
      (by rw [R']; linarith only [R.1]) (by rw [R']; linarith only [R.2]) (by rw [em, R']; linarith only [R.1, a1])
      (by rw [c_half.2, abs_of_pos (by norm_num), R']; linarith only [R.1]) fh
      (by rw [vh', abs_of_pos (by norm_num)]; norm_num) (by rw [vh', abs_of_pos (by norm_num)]; norm_num)
      (by rw [em, vh', abs_of_pos (by norm_num)]; linarith only [hlo])
      (by rw [R', vh', abs_of_pos (by norm_num)]; linarith only [R.2])
      (.inr (by rw [R', vh', abs_of_pos (by norm_num)]; linarith only [R.1]))
  have h12 := not_lt.1 hlo
  rw [Bool.eq_false_iff.2 fun h => hlo (hlt.1 h)]
  obtain ⟨fo, hW, hex⟩ := hi_facts m fa h12 a1
  obtain ⟨Z, hZ, l0, l1, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hi_root m fa h12 a1
  obtain ⟨z0, z1, -, -⟩ := arc_hi_z h12 a1
  have t := arc_third z1
  have t0 := arc_nonneg z0.le
  have tl := arc_le_arc z0.le (by linarith only [z1])
  have aZ : |Z| = Z := abs_of_pos (lt_of_lt_of_le (by positivity) l0)
  have hneg : decide (x < d64 wZero64) = true ↔ val x < 0 := by
    rw [decide_eq_true_iff, lt_iff hx fz, vz]
  have hh := sq_halve h12 a1.le
  by_cases hs : val x < 0
  · rw [hneg.2 hs]
    simp only [cAcos, Bool.false_eq_true, ↓reduceIte]
    have hxv : val x = -val a := by rw [abs_of_neg hs] at hxa; linarith only [hxa]
    have e : val (d64 wOne64) + -Z * arcS √((1 - val a) / 2) = acospiR (val x) := by
      rw [(hi_val z0 hZ).2, vo1, eA, hxv, Real.arcsin_neg, hh]; field_simp; ring
    have R : 2 / 3 ≤ acospiR (val x) ∧ acospiR (val x) ≤ 1 := by
      rw [← e, (hi_val z0 hZ).2, vo1]; constructor <;> linarith only [t, t0]
    have R' : |acospiR (val x)| = acospiR (val x) := abs_of_pos (by linarith only [R.1])
    exact row_close m fo fh (neg_fin g1) (neg_fin g2) fo1 z0 z1 hW (M := -Z) (by rw [abs_neg, aZ]; exact l1)
      g6 g8 (.inr hex) (by rw [vo1, abs_one]) (.inr (by rw [vo1, abs_one]; norm_num)) e
      (by rw [R']; linarith only [R.1]) (by rw [R']; exact R.2)
      (by rw [abs_neg, aZ, R']; linarith only [R.1, l1]) (by rw [vo1, abs_one, R']; linarith only [R.1]) (neg_fin g1)
      (by rw [g9]; linarith only [g3, l0, g4]) (by rw [g9]; exact g4) (by rw [abs_neg, aZ, g9]; exact g3)
      (by rw [R', g9]; linarith only [R.2, g3, l0, g4]) (.inl rfl)
  · rw [Bool.eq_false_iff.2 fun h => hs (hneg.1 h)]
    simp only [cAcos, Bool.false_eq_true, ↓reduceIte]
    have hxv : val x = val a := by rw [abs_of_nonneg (not_lt.1 hs)] at hxa; exact hxa.symm
    have e : val (d64 wZero64) + Z * arcS √((1 - val a) / 2) = acospiR (val x) := by
      rw [(hi_val z0 hZ).1, vz, eA, hxv, hh]; field_simp; ring
    have e' : acospiR (val x) = 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      rw [← e, (hi_val z0 hZ).1, vz, zero_add]
    have lw : Z ≤ 3142 / 1000 * acospiR (val x) := by rw [e', hZ]; linarith only [tl]
    have R : 0 < acospiR (val x) ∧ acospiR (val x) ≤ 1 / 3 := by
      constructor
      · linarith only [lw, l0]
      · rw [e']; linarith only [t]
    have R' : |acospiR (val x)| = acospiR (val x) := abs_of_pos R.1
    exact row_close m fo fh g1 g2 fz z0 z1 hW (M := Z) (by rw [aZ]; exact l1) g5 g7 (.inr hex)
      (by rw [vz, abs_zero]; norm_num) (.inl vz) e (by rw [R']; linarith only [lw, l0])
      (by rw [R']; linarith only [R.2]) (by rw [aZ, R']; linarith only [lw, R.1])
      (by rw [vz, abs_zero, R']; linarith only [R.1]) g1
      (by linarith only [g3, l0, g4]) g4 (by rw [aZ]; exact g3) (by rw [R']; linarith only [R.2, g3, l0, g4]) (.inl rfl)

/-! ## The functions -/

private theorem word_low {x : Binary64} (hx : Fin64 x) {n : ℕ} (hn : 2 ^ 52 ≤ n)
    (lo : n ≤ (absW x).toNat) : wordAbs n ≤ |val x| := by
  rw [sp64_absW] at lo
  obtain ⟨-, k2, k3⟩ := word_cmp hx hn
  rcases lt_or_eq_of_le lo with c | c
  · exact (k3 c).le
  · exact (k2 c.symm).ge

/-- **`asinpi`**: NaN, or rounded in the mode, for `x ≠ 0`. -/
theorem asnRow_spec (name : String) {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x)
    (h0 : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 63) (h1 : |val x| < 1) :
    (asnRowFn name).runM m x = altNaN64 ∨ IsRound m (asinpiR (val x)) ((asnRowFn name).runM m x) := by
  rw [show (asnRowFn name).runM m x = _ from rowIR_evalM m _ _ _ _ _ x]
  split_ifs with h
  · rw [RowTiny.tinyIR_evalM]
    exact RowTiny.tiny_spec hm hx h0
  · have lo := word_low hx (by norm_num) (not_lt.1 h)
    obtain ⟨fa, -, va, hxa⟩ := sp64_abs hx (by
      have := not_lt.1 h; rw [sp64_absW] at this; exact le_trans (by norm_num) this)
    rw [← va] at hxa
    exact (asn_arm m fa hx hxa.symm (by
      rw [← hxa]; refine le_trans (le_of_eq ?_) lo; unfold wordAbs; norm_num) (by rw [← hxa]; exact h1)).ziv m

/-- Below `2^-61`, `1/2 - x` rounds like `acospi x`. -/
private theorem acs_near {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 61) :
    IsRound m (acospiR (val x)) (ExecFloat.Binary.sub (d64 wHalf64) x m) := by
  obtain ⟨fh, vh⟩ : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 := sq_half
  have big : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := abs_le.1 h
  obtain ⟨f, v⟩ := subM_spec m fh hx (by
    rw [vh, abs_of_pos (by linarith only [b2])]; linarith only [b1, big])
  rw [vh] at v
  have eA : acospiR (val x) = 1 / 2 - Real.arcsin (val x) / Real.pi := by
    unfold acospiR; rw [Real.arccos_eq_pi_div_two_sub_arcsin]; field_simp
  have p900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 4 := by
    rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p2 : (2 : ℝ) ≤ 2 ^ (900 : ℤ) := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ 900 by norm_num)
    rwa [zpow_one] at this
  -- `|arcsin x|/π` is between `0` and `|x|`, on the side of `x`
  have hs : |Real.arcsin (val x) / Real.pi| ≤ |val x| ∧
      (0 < val x → 0 < Real.arcsin (val x) / Real.pi) ∧ (val x < 0 → Real.arcsin (val x) / Real.pi < 0) := by
    refine ⟨?_, fun c => div_pos (Real.arcsin_pos.2 c) Real.pi_pos, fun c =>
      div_neg_of_neg_of_pos (Real.arcsin_lt_zero.2 c) Real.pi_pos⟩
    have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.arcsin t / Real.pi ≤ t := fun t t0 t1 => by
      have k := Real.mul_le_sin (Real.arcsin_nonneg.2 t0) (Real.arcsin_le_pi_div_two t)
      rw [Real.sin_arcsin (by linarith only [t0]) t1,
        show 2 / Real.pi * Real.arcsin t = 2 * (Real.arcsin t / Real.pi) by ring] at k
      linarith only [k, t0]
    rcases abs_cases (val x) with ⟨c, c0⟩ | ⟨c, c0⟩
    · rw [c, abs_of_nonneg (arc_nonneg c0)]
      exact key _ c0 (by rw [← c]; exact h.trans (by norm_num))
    · have k := key (-val x) (by linarith only [c0]) (by rw [← c]; exact h.trans (by norm_num))
      have n := arc_nonneg (z := -val x) (by linarith only [c0])
      rw [Real.arcsin_neg, neg_div] at k n
      rw [c, abs_of_nonpos (by linarith only [n])]
      exact k
  refine isRound_mid f ?_ (p900.trans ?_) (le_trans ?_ p2)
  swap
  · rw [eA]; have := abs_le.1 hs.1
    refine le_trans ?_ (le_abs_self _)
    linarith only [this.2, h, show (1 : ℝ) / 2 ^ 61 ≤ 1 / 4 by norm_num]
  swap
  · rw [eA]; have := abs_le.1 hs.1
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, h, show (1 : ℝ) / 2 ^ 61 ≤ 1 / 4 by norm_num]
  rw [v, eA]
  -- both are `1/2` moved by less than `2^-60` to the same side
  have side : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ b : Binary64, Fin64 b → val b = τ * (1 / 2 ^ 1074) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 ^ 60 →
        Model.roundAt fmt (1 / 2 + τ * δ) m = val (ExecFloat.Binary.add (d64 wHalf64) b m) := by
    intro τ hτ b fb vb δ d0 d1
    have k := iv_far hm fh fb (k := 2 ^ 53) (by rw [vh]; norm_num) (by rw [vh]; norm_num [abs_of_pos])
      (by rw [vh]; norm_num [abs_of_pos]) hτ vb d0 d1
    rw [vh] at k
    have r : |Model.roundAt fmt (1 / 2 + τ * δ) m| ≤ maxR := by
      have e := roundAtM_err m (1 / 2 + τ * δ)
      have t := abs_sub_abs_le_abs_sub (Model.roundAt fmt (1 / 2 + τ * δ) m) (1 / 2 + τ * δ)
      have u1 : 2 * u ≤ 1 := by unfold u; norm_num
      have e2 : 2 * η ≤ 1 := by unfold η; norm_num
      have a1 : |1 / 2 + τ * δ| ≤ 1 := by
        have d2 : δ ≤ 1 / 4 := d1.trans (by norm_num)
        rcases hτ with c | c <;> rw [c, abs_le] <;> constructor <;> linarith only [d0, d2]
      have m1 := mul_le_mul u1 a1 (abs_nonneg _) (by norm_num)
      have big : (8 : ℝ) ≤ maxR := by rw [maxR, posMax_eq]; norm_num
      linarith only [e, t, m1, e2, a1, big]
    unfold IsRound at k
    rw [ite_eq_left r] at k
    exact k.2.1.symm
  have c61 : (1 : ℝ) / 2 ^ 61 ≤ 1 / 2 ^ 60 := by norm_num
  rcases lt_trichotomy (val x) 0 with c | c | c
  · have B : Fin64 (d64 1) ∧ val (d64 1) = 1 * (1 / 2 ^ 1074) := by
      have a := of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
      exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
    have k0 := hs.2.2 c
    have k1 := hs.1
    rw [abs_of_neg k0, abs_of_neg c] at k1
    have r1 := side 1 (.inl rfl) _ B.1 B.2 (-val x) (by linarith only [c]) (by linarith only [b1, c61])
    have r2 := side 1 (.inl rfl) _ B.1 B.2 (-(Real.arcsin (val x) / Real.pi)) (by linarith only [k0])
      (by linarith only [k1, b1, c61])
    rw [one_mul, ← sub_eq_add_neg] at r1 r2
    rw [r1, r2]
  · rw [c, Real.arcsin_zero, zero_div]
  · have B : Fin64 (d64 0x8000000000000001) ∧ val (d64 0x8000000000000001) = -1 * (1 / 2 ^ 1074) := by
      have a := of_decodes (w := 0x8000000000000001) (q := -1 / 2 ^ 1074) (by decide +kernel)
      exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
    have k0 := hs.2.1 c
    have k1 := hs.1
    rw [abs_of_pos k0, abs_of_pos c] at k1
    have r1 := side (-1) (.inr rfl) _ B.1 B.2 (val x) c (by linarith only [b2, c61])
    have r2 := side (-1) (.inr rfl) _ B.1 B.2 (Real.arcsin (val x) / Real.pi) k0 (by linarith only [k1, b2, c61])
    rw [neg_one_mul, ← sub_eq_add_neg] at r1 r2
    rw [r1, r2]

/-- **`acospi`**: NaN, or rounded in the mode. -/
theorem acsRow_spec (name : String) {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) (h1 : |val x| < 1) :
    (acsRowFn name).runM m x = altNaN64 ∨ IsRound m (acospiR (val x)) ((acsRowFn name).runM m x) := by
  rw [show (acsRowFn name).runM m x = _ from rowIR_evalM m _ _ _ _ _ x]
  split_ifs with h
  · right
    have := (word_cmp hx (c := 0x3c20000000000000) (by norm_num)).1 (by rw [← sp64_absW]; exact h)
    exact acs_near hm hx (this.le.trans (by unfold wordAbs; norm_num))
  · have lo := word_low hx (by norm_num) (not_lt.1 h)
    obtain ⟨fa, -, va, hxa⟩ := sp64_abs hx (by
      have := not_lt.1 h; rw [sp64_absW] at this; exact le_trans (by norm_num) this)
    rw [← va] at hxa
    exact (acs_arm m fa hx hxa.symm (by
      rw [← hxa]; refine le_trans (le_of_eq ?_) lo; unfold wordAbs; norm_num) (by rw [← hxa]; exact h1)).ziv m

end Mathri.Atanpi.F64.AnyMode
