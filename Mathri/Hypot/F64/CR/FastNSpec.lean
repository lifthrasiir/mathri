/-
**`mathri_hypot_cr` with FMA is correctly rounded** (`nFastFn_spec`), with no axiom. Where the sum
of the squares is in the range and `lo = hi` (`CR/FastN.lean`), the result is `RN(h)` (`n_rn`):
either `h` lies between the exact values of `lo` and `hi`, or `d` is below `2^-82·S`, and `h` and
both sums round to `th`. Everywhere else the program is that of `Mathri.Hypot.F64.CR.Fn`.
-/
module

public import Mathri.Hypot.F64.CR.FastN
import Mathri.Hypot.F64.CR.FastNReal
import Mathri.Hypot.F64.CR.FastNErr
import Mathri.Hypot.F64.CR.Err
import Mathri.Rsqrt.F64.CR.FastSpec
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.Hypot Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Rsqrt.F64 (fRange fRange_spec rn_eq_of_near)

set_option exponentiation.threshold 2000

/-- `RN` of two reals that round alike, and of what lies between them. -/
private theorem rn_between {a b v : ℝ} (h : Model.roundAt fmt a = Model.roundAt fmt b)
    (hv : (a ≤ v ∧ v ≤ b) ∨ (b ≤ v ∧ v ≤ a)) : Model.roundAt fmt v = Model.roundAt fmt a := by
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact le_antisymm (h ▸ Model.roundAt_mono fmt h2) (Model.roundAt_mono fmt h1)
  · exact le_antisymm (Model.roundAt_mono fmt h2) (h ▸ Model.roundAt_mono fmt h1)

/-- **The rounding on reals**: `T = RN(√R)`, `h = √S`, `d` near `S - T²`, the slopes `y0`, `y1`. -/
private theorem rn_real {S R T s h d y0 y1 : ℝ} (hh : 0 < h) (hS : h ^ 2 = S) (hs0 : 0 < s)
    (hs : s * s = R) (hs1 : (2 : ℝ) ^ (-450 : ℤ) ≤ s) (hT : T = Model.roundAt fmt s)
    (hR : |R - S| ≤ 21 / 10 / 2 ^ 53 * S) (hd : |d - (S - T * T)| ≤ S / 2 ^ 100)
    (hy0 : 0 ≤ y0) (h0 : y0 * (2 * s) ≤ 1 - 7 / 1000000)
    (h1 : 1 + 7 / 1000000 ≤ y1 * (2 * s))
    (he : Model.roundAt fmt (T + d * y0) = Model.roundAt fmt (T + d * y1)) :
    Model.roundAt fmt h = Model.roundAt fmt (T + d * y0) := by
  have hsh := abs_le.1 (sqrt_close hh hS hs0.le (by rw [sq]; exact hs) hR)
  have hTs : |T - s| ≤ 1 / 2 ^ 53 * s + 1 / 2 ^ 100 * s := by
    have h3 := roundAt_err s
    rw [← hT, abs_of_pos hs0, u_val] at h3
    have h4 : η ≤ 1 / 2 ^ 100 * 2 ^ (-450 : ℤ) := by norm_num [η]
    have h5 := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 100)
    linarith only [h3, h4, h5]
  have hTs' := abs_le.1 hTs
  -- `V = T + h` near `2s`
  have hV0 : 0 < T + h := by linarith only [hTs'.1, hs0, hh]
  have v1 : T + h ≤ 2 * s * (1 + 1 / 2 ^ 40) := by linarith only [hTs'.2, hsh.1, hsh.2, hs0, hh]
  have v2 : 2 * s * (1 - 1 / 2 ^ 40) ≤ T + h := by linarith only [hTs'.1, hsh.1, hsh.2, hs0, hh]
  have hy1 : 0 ≤ y1 := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) (show 0 < 2 * s by linarith only [hs0])
    linarith only [this, h1]
  have p0 : y0 * (T + h) ≤ 1 - 6 / 1000000 := by
    have := mul_le_mul_of_nonneg_left v1 hy0
    have e : y0 * (2 * s * (1 + 1 / 2 ^ 40)) = y0 * (2 * s) * (1 + 1 / 2 ^ 40) := by ring
    linarith only [this, e, h0]
  have p1 : 1 + 6 / 1000000 ≤ y1 * (T + h) := by
    have := mul_le_mul_of_nonneg_left v2 hy1
    have e : y1 * (2 * s * (1 - 1 / 2 ^ 40)) = y1 * (2 * s) * (1 - 1 / 2 ^ 40) := by ring
    linarith only [this, e, h1]
  have hD : (T + h) * (h - T) = S - T * T := by rw [← hS]; ring
  have hS0 : 0 < S := by rw [← hS]; positivity
  rcases le_or_gt (S / 2 ^ 82) |d| with hc | hc
  · exact rn_between he (pick_near hV0 hD p0 p1 (hd.trans (by linarith only [hc])))
  -- `d` tiny: everything rounds to `T`
  have gT : OnGrid T := hT ▸ onGrid_roundAt s
  have hT0 : 0 < T := by linarith only [hTs'.1, hs0]
  obtain ⟨E, E1, E2⟩ := exists_binade hT0.ne'
  rw [abs_of_pos hT0] at E1 E2
  have hE : -1000 ≤ E := by
    have h3 : (2 : ℝ) ^ (-451 : ℤ) < 2 ^ (E + 1) := by
      have h4 : (2 : ℝ) ^ (-451 : ℤ) = 1 / 2 * 2 ^ (-450 : ℤ) := by norm_num
      rw [h4]
      generalize (2 : ℝ) ^ (-450 : ℤ) = q at hs1
      linarith only [hs1, hTs'.1, E2, hs0]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    omega
  have g1 : (2 : ℝ) ^ (E + 1) = 2 ^ 55 * 2 ^ (E - 54) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  rw [g1] at E2
  have hSh : S = h * h := by rw [← hS]; ring
  have hhT : h ≤ 2 * T := by linarith only [hTs'.1, hsh.1, hs0, hh]
  have hsT : h ≤ 2 * s := by linarith only [hsh.1, hh]
  -- a correction below `2^-79·h`
  have tiny : ∀ {z : ℝ}, |z| * h ≤ h * h / 2 ^ 79 → |z| < 2 ^ (E - 54) := fun {z} hz => by
    have h3 : |z| * h ≤ h / 2 ^ 79 * h := hz.trans (le_of_eq (by ring))
    have h4 := le_of_mul_le_mul_right h3 hh
    have := two_zpow_pos (E - 54)
    linarith only [h4, hhT, E2, this]
  have sm : ∀ {y : ℝ}, 0 ≤ y → y * (2 * s) ≤ 2 → |T + d * y - T| < 2 ^ (E - 54) := fun {y} a b => by
    apply tiny
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg a]
    have h3 : y * h ≤ 2 := (mul_le_mul_of_nonneg_left hsT a).trans b
    have h4 := mul_le_mul hc.le h3 (mul_nonneg a hh.le) (by positivity)
    rw [hSh] at h4
    linarith only [h4, mul_pos hh hh]
  have hhn : |h - T| < 2 ^ (E - 54) := by
    apply tiny
    have h3 : |h - T| * (T + h) ≤ S / 2 ^ 82 + S / 2 ^ 100 := by
      have h5 : |h - T| * (T + h) = |S - T * T| := by
        rw [← hD, abs_mul, abs_of_pos hV0, mul_comm]
      rw [h5]
      have h6 := abs_sub_abs_le_abs_sub (S - T * T) d
      rw [abs_sub_comm (S - T * T) d] at h6
      linarith only [h6, hd, hc]
    have h4 : |h - T| * h ≤ |h - T| * (T + h) :=
      mul_le_mul_of_nonneg_left (by linarith only [hT0]) (abs_nonneg _)
    rw [hSh] at h3
    have := mul_pos hh hh
    linarith only [h3, h4, this]
  rw [rn_eq_of_near hE gT E1 hhn, rn_eq_of_near hE gT E1 (sm hy0 (by linarith only [h0]))]

/-- `T = RN(s)` is in `[0, 2s]`. -/
private theorem th_bound {s T : ℝ} (hs0 : 0 < s) (hs1 : (2 : ℝ) ^ (-450 : ℤ) ≤ s)
    (hT : T = Model.roundAt fmt s) : 0 ≤ T ∧ T ≤ 2 * s := by
  have h3 := roundAt_err s
  rw [← hT, abs_of_pos hs0, u_val] at h3
  have h4 : η ≤ 1 / 2 ^ 100 * 2 ^ (-450 : ℤ) := by norm_num [η]
  have h5 := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 100)
  have h3' := abs_le.1 h3
  constructor <;> linarith only [h3'.1, h3'.2, h4, h5, hs0]

/-- `d` is at most `8s²`. -/
private theorem nd_bound {S T s d : ℝ} (hR : |s * s - S| ≤ 21 / 10 / 2 ^ 53 * S)
    (hd : |d - (S - T * T)| ≤ S / 2 ^ 100) (t0 : 0 ≤ T) (t1 : T ≤ 2 * s) : |d| ≤ 8 * s * s := by
  have h1 := mul_le_mul t1 t1 t0 (by linarith only [t0, t1])
  have h2 := mul_nonneg t0 t0
  have hR' := abs_le.1 hR
  have hd' := abs_le.1 hd
  rw [abs_le]
  constructor <;> linarith only [h1, h2, hR'.1, hR'.2, hd'.1, hd'.2]

/-- **The fast path**: where `lo = hi`, `lo` is `RN(√(x² + y²))`. -/
theorem n_rn {x y : Binary64} (h : fRange (nR x y)) (he : bits64 (nLo x y) = bits64 (nHi x y)) :
    Fin64 x ∧ Fin64 y ∧ Fin64 (nLo x y) ∧ 0 < norm (val x) (val y) ∧
      norm (val x) (val y) ≤ 2 ^ (502 : ℤ) ∧
      val (nLo x y) = Model.roundAt fmt (norm (val x) (val y)) := by
  obtain ⟨fr, r1, r2⟩ := fRange_spec h
  obtain ⟨fx, fy, -, -⟩ := n_fin h
  obtain ⟨fT, fd, vT, bR, bd⟩ := nD_spec h
  obtain ⟨g0, g1, y0, y1, y2, y3⟩ := nY_spec h
  have hR0 : 0 < val (nR x y) := (two_zpow_pos _).trans_le r1
  have bR' := abs_le.1 bR
  unfold norm
  have hS0 : 0 < val x ^ 2 + val y ^ 2 := by
    by_contra hc
    have : val x ^ 2 + val y ^ 2 = 0 :=
      le_antisymm (not_lt.1 hc) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [this] at bR'; linarith only [bR'.2, hR0]
  have hS1 : val x ^ 2 + val y ^ 2 ≤ 2 ^ (1004 : ℤ) := by
    have : (2 : ℝ) ^ (1004 : ℤ) = 16 * 2 ^ (1000 : ℤ) := by norm_num
    rw [this]; linarith only [bR'.1, r2, hS0]
  generalize val x ^ 2 + val y ^ 2 = S at *
  have hh : 0 < Real.sqrt S := Real.sqrt_pos.2 hS0
  have hhS : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0.le
  have hh1 : Real.sqrt S ≤ 2 ^ (502 : ℤ) := by
    rw [Real.sqrt_le_left (two_zpow_pos _).le, sq, ← zpow_add₀ (by norm_num)]; exact hS1
  generalize Real.sqrt S = hy at *
  have hs0 : 0 < Real.sqrt (val (nR x y)) := Real.sqrt_pos.2 hR0
  have hss : Real.sqrt (val (nR x y)) * Real.sqrt (val (nR x y)) = val (nR x y) :=
    Real.mul_self_sqrt hR0.le
  have hs1 : (2 : ℝ) ^ (-450 : ℤ) ≤ Real.sqrt (val (nR x y)) := by
    rw [Real.le_sqrt (two_zpow_pos _).le hR0.le, sq, ← zpow_add₀ (by norm_num)]; exact r1
  generalize Real.sqrt (val (nR x y)) = s at *
  -- `lo` and `hi` finite
  have fin2 : Fin64 (nLo x y) ∧ Fin64 (nHi x y) := by
    have hs2 : s ≤ 2 ^ (500 : ℤ) := by
      by_contra hc
      have h3 := mul_lt_mul'' (not_le.1 hc) (not_le.1 hc) (two_zpow_pos _).le (two_zpow_pos _).le
      rw [hss, ← zpow_add₀ (by norm_num)] at h3
      exact absurd h3 (not_lt.2 r2)
    obtain ⟨t0, t1⟩ := th_bound hs0 hs1 vT
    have hd := nd_bound (by rw [hss]; exact bR) bd t0 t1
    have key : ∀ {z : Binary64}, Fin64 z → 0 ≤ val z → val z * (2 * s) ≤ 2 →
        Fin64 (ExecFloat.Binary.fma (nD x y) z (nTh x y)) := fun {z} fz a b => fma_fin fd fz fT (by
      have h3 : |val (nD x y) * val z| ≤ 8 * s := by
        rw [abs_mul, abs_of_nonneg a]
        have h4 := mul_le_mul_of_nonneg_right hd a
        have h5 := mul_le_mul_of_nonneg_left b (by linarith only [hs0] : 0 ≤ 4 * s)
        linarith only [h4, h5]
      have h4 := abs_le.1 h3
      have h5 : (16 : ℝ) * 2 ^ (500 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
      generalize (2 : ℝ) ^ (500 : ℤ) = P at hs2 h5
      generalize (2 : ℝ) ^ (1023 : ℤ) = Q at h5 ⊢
      rw [abs_le]
      constructor <;> linarith only [h4.1, h4.2, t0, t1, hs2, h5, hs0])
    have hy1 : 0 ≤ val (nY (nR x y) * d64 wC) := by
      by_contra hc
      have := mul_neg_of_neg_of_pos (not_le.1 hc) (show 0 < 2 * s by linarith only [hs0])
      linarith only [this, y2]
    exact ⟨key g0 y0 (by linarith only [y1]), key g1 hy1 y3⟩
  obtain ⟨fl, fh⟩ := fin2
  have vl : val (nLo x y) = Model.roundAt fmt (val (nTh x y) + val (nD x y) * val (nY (nR x y))) := by
    rw [add_comm]; exact fma_val fl
  have vh : val (nHi x y) =
      Model.roundAt fmt (val (nTh x y) + val (nD x y) * val (nY (nR x y) * d64 wC)) := by
    rw [add_comm]; exact fma_val fh
  have hlh : nLo x y = nHi x y := by
    have := congrArg BitVec.toNat he
    rw [Mathri.Rsqrt.F64.word_toNat, Mathri.Rsqrt.F64.word_toNat] at this
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (nLo x y), this, ExecFloat.Binary.ofNatBits_toNatBits]
  refine ⟨fx, fy, fl, hh, hh1, ?_⟩
  rw [vl]
  refine (rn_real hh hhS hs0 hss hs1 vT bR bd y0 y1 y2 ?_).symm
  rw [← vl, ← vh, hlh]

/-- **The model is correctly rounded.** -/
theorem nCR_spec : HypotSpec64CR nCR := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hypotCR_spec false
  -- off the fast path the program is `hypotCR`
  have off : ∀ {x y : Binary64}, ¬ fRange (nR x y) → nCR x y = hypotCR false x y := fun h => by
    unfold nCR; rw [ite_eq_right h]
  have nan : ∀ {x : Binary64}, IsInf64 x → ¬ Fin64 x := by
    rintro x (h | h) <;> subst h <;> decide
  refine ⟨fun x y fx fy hl => ?_, fun x y fx fy hl => ?_, fun x y h => ?_, fun x y h h' => ?_,
    fun x y fx fy hx hy => ?_⟩
  · unfold nCR
    split_ifs with h he
    · obtain ⟨-, -, fl, -, -, hv⟩ := n_rn h he
      exact ⟨fl, hv⟩
    · exact c1 x y fx fy hl
    · exact c1 x y fx fy hl
  · unfold nCR
    split_ifs with h he
    · obtain ⟨-, -, -, -, hb, -⟩ := n_rn h he
      exfalso
      rw [ovf64_def] at hl
      have : (2 : ℝ) ^ (502 : ℤ) < 2 ^ 1024 - 2 ^ 970 := by norm_num
      linarith only [hl, hb, this]
    · exact c2 x y fx fy hl
    · exact c2 x y fx fy hl
  · rw [off fun hr => ?_]
    · exact c3 x y h
    · rcases h with h | h
      · exact nan h (n_fin hr).1
      · exact nan h (n_fin hr).2.1
  · rw [off fun hr => ?_]
    · exact c4 x y h h'
    · rcases h with h | h
      · exact sp64_nan_not_fin h (n_fin hr).1
      · exact sp64_nan_not_fin h (n_fin hr).2.1
  · rw [off fun hr => ?_]
    · exact c5 x y fx fy hx hy
    · obtain ⟨-, r1, -⟩ := fRange_spec hr
      obtain ⟨-, -, -, bR, -⟩ := nD_spec hr
      have bR' := abs_le.1 bR
      rw [hx, hy] at bR'
      have := two_zpow_pos (-900 : ℤ)
      linarith only [r1, this, bR'.2]

/-- **`mathri_hypot_cr` with FMA is correctly rounded.** -/
theorem nFastFn_spec : HypotSpec64CR nFastFn.run := by
  rw [show nFastFn.run = nCRg from funext₂ nFastFn_run]
  have both : ∀ {P : Binary64 → Prop} {x y : Binary64}, P (nCR x y) → P (hypotCR false x y) →
      P (nCRg x y) := fun h1 h2 => by unfold nCRg; split_ifs; exacts [h1, h2]
  obtain ⟨a1, a2, a3, a4, a5⟩ := nCR_spec
  obtain ⟨c1, c2, c3, c4, c5⟩ := hypotCR_spec false
  exact ⟨fun x y fx fy hl => both (P := fun z => Fin64 z ∧ val z = _) (a1 x y fx fy hl)
      (c1 x y fx fy hl),
    fun x y fx fy hl => both (P := (· = _)) (a2 x y fx fy hl) (c2 x y fx fy hl),
    fun x y h => both (P := (· = _)) (a3 x y h) (c3 x y h),
    fun x y h h' => both (P := fun z => ExecFloat.Binary.isNaN z = true) (a4 x y h h') (c4 x y h h'),
    fun x y fx fy hx hy => both (P := (· = _)) (a5 x y fx fy hx hy) (c5 x y fx fy hx hy)⟩

end Mathri.Hypot.F64
