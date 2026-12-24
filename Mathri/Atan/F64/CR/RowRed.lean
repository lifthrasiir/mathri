/-
The reductions of the two-stage binary64 `asin`, `acos`, `asinpi`, `acospi`.

* `rr_index`: for `W = u·v`, `0 ≤ W ≤ 1/4`, the word of `s0 = fma(u, v, 1.5·2^45)` ends in the index
  `j ≤ 32` of the row `j/128` nearest to `W`, and `1.5·2^45 - s0 = -j/128`;
* `rr_t`: `t = fma(u, v, -j/128)` is within `2^-61` of `T = W - j/128`, `|T| ≤ 2^-8`, and exact for
  `u = 1 - a`, `v = 1/2`, `a ≥ 1/2` (`rr_tB`);
* `rr_sqrt`: for `1/2 ≤ a < 1`, `q = 2·(1 - a)` exact, `m0 = RN(√q)` and
  `ml0 = RN(RN(q - m0²)·RN(m0·RN(0.5/q)))`: `m0 + ml0` is within `2^-100` of `√q`, relative.
-/
module

public import Mathri.Atan.F64.Kernel
public import Mathri.Atan.F64.P0.SqRed
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Split
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1.5·2^45`. -/
def wM45 : Nat := 0x42c8000000000000

theorem wM45_spec : Fin64 (d64 wM45) ∧ val (d64 wM45) = 52776558133248 := by
  have := of_decodes (w := wM45) (q := 52776558133248) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

/-- `RN(W + 1.5·2^45) = 1.5·2^45 + j/128`, `j` the integer nearest to `128·W`. -/
private theorem rr_round {W : ℝ} (h0 : 0 ≤ W) (h1 : W ≤ 1 / 4) :
    ∃ j : ℕ, j ≤ 32 ∧ Model.roundAt fmt (W + 52776558133248) = 52776558133248 + j / 128 ∧
      |W - j / 128| ≤ 1 / 2 ^ 8 := by
  set z := W + 52776558133248 with hz
  have g0 : OnGrid 52776558133248 := by exact_mod_cast onGrid_int 52776558133248 (by norm_num)
  have grid : ∀ n : ℤ, |n| < 2 ^ 53 → OnGrid ((n : ℝ) / 128) := fun n hn => by
    have := onGrid_of_int n (-7) hn (by norm_num)
    rwa [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num, ← div_eq_mul_one_div] at this
  have g1 : OnGrid (52776558133248 + 1 / 4) := by
    have := grid 6755399441055776 (by norm_num)
    rwa [show ((6755399441055776 : ℤ) : ℝ) / 128 = 52776558133248 + 1 / 4 by norm_num] at this
  have r0 : 52776558133248 ≤ Model.roundAt fmt z := rn_ge g0 (by linarith only [hz, h0])
  have r1 : Model.roundAt fmt z ≤ 52776558133248 + 1 / 4 := rn_le g1 (by linarith only [hz, h1])
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_roundAt z) 45 (by
    rw [abs_of_nonneg (by linarith only [r0])]
    exact le_trans (by norm_num) r0)
  rw [show (2 : ℝ) ^ (45 - 52 : ℤ) = 1 / 128 by norm_num] at hn
  have n0 : 6755399441055744 ≤ n := by
    have : (6755399441055744 : ℝ) ≤ n := by linarith only [hn, r0]
    exact_mod_cast this
  have n1 : n ≤ 6755399441055776 := by
    have : (n : ℝ) ≤ 6755399441055776 := by linarith only [hn, r1]
    exact_mod_cast this
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n = 6755399441055744 + j := ⟨(n - 6755399441055744).toNat, by omega⟩
  have hnj : (n : ℝ) = 6755399441055744 + j := by rw [hj]; push_cast; ring
  have e : Model.roundAt fmt z = 52776558133248 + j / 128 := by rw [hn, hnj]; ring
  refine ⟨j, by omega, e, ?_⟩
  have hr := abs_sub_round (128 * W)
  have hr' := abs_le.1 hr
  have m0 : -1 < round (128 * W) := by
    have : (-1 : ℝ) < round (128 * W) := by linarith only [hr'.2, h0]
    exact_mod_cast this
  have m1 : round (128 * W) < 33 := by
    have : (round (128 * W) : ℝ) < 33 := by linarith only [hr'.1, h1]
    exact_mod_cast this
  have hg := grid (6755399441055744 + round (128 * W)) (by rw [abs_lt]; constructor <;> omega)
  have hnear := round_nearest hg z
  push_cast at hnear
  rw [e, hz] at hnear
  rw [show (6755399441055744 + (round (128 * W) : ℝ)) / 128 - (W + 52776558133248) =
    -((128 * W - round (128 * W)) / 128) by ring, abs_neg, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 128)] at hnear
  rw [show (52776558133248 : ℝ) + j / 128 - (W + 52776558133248) = -(W - j / 128) by ring,
    abs_neg] at hnear
  linarith only [hnear, hr]

/-- The index word of the row. -/
def rkJ (s0 : Binary64) : BitVec 64 := (bits64 s0 &&& 63#64) <<< 3

/-- **The index**, from the shifted product. -/
theorem rr_index {u v : Binary64} (fu : Fin64 u) (fv : Fin64 v) (h0 : 0 ≤ val u * val v)
    (h1 : val u * val v ≤ 1 / 4) :
    ∃ j : ℕ, j ≤ 32 ∧ |val u * val v - j / 128| ≤ 1 / 2 ^ 8 ∧
      Fin64 (d64 wM45 - ExecFloat.Binary.fma u v (d64 wM45)) ∧
      val (d64 wM45 - ExecFloat.Binary.fma u v (d64 wM45)) = -(j / 128) ∧
      ∀ (T : List (BitVec 64)) (i : ℕ), T.length = 512 → i < 8 →
        a64Tab T (rkJ (ExecFloat.Binary.fma u v (d64 wM45)) + BitVec.ofNat 64 i) =
          d64 (T.getD (8 * j + i) 0).toNat := by
  obtain ⟨fM, vM⟩ := wM45_spec
  obtain ⟨j, hj, hr, hd⟩ := rr_round h0 h1
  have fs := fma_fin fu fv fM (by
    rw [vM, abs_of_nonneg (by linarith only [h0])]
    exact le_trans (by linarith only [h1]) (show (2 : ℝ) ^ 60 ≤ 2 ^ (1023 : ℤ) by norm_num))
  have vs := fma_val fs
  rw [vM, hr] at vs
  generalize ExecFloat.Binary.fma u v (d64 wM45) = s0 at *
  have hjr : (j : ℝ) ≤ 32 := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- the word
  have hw : ExecFloat.Binary.toNatBits s0 = wM45 + j := by
    have hp := pos_word fs (by
      rw [vs]
      refine le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ 0 by norm_num)) ?_
      rw [zpow_zero]; linarith only [hj0])
    have hv := val_word fs (by omega)
    rw [ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at hv
    have hc : wordAbs (wM45 + j) = 52776558133248 + j / 128 := by
      unfold wordAbs wM45
      rw [show (0x42c8000000000000 + j) / 2 ^ 52 = 1068 by omega,
        show (0x42c8000000000000 + j) % 2 ^ 52 = 2251799813685248 + j by omega]
      push_cast
      rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]
      ring
    rw [vs, ← hc] at hv
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits s0) (wM45 + j) with h | h | h
    · exact absurd hv (ne_of_gt (wordAbs_lt (by omega) h))
    · exact h
    · exact absurd hv (ne_of_lt (wordAbs_lt (by unfold wM45; omega) h))
  obtain ⟨fd, vd⟩ := sub_ex fM fs (by
    rw [vM, vs, show (52776558133248 : ℝ) - (52776558133248 + j / 128) = -(j / 128) by ring]
    have := onGrid_of_int (-(j : ℤ)) (-7) (by rw [abs_neg, Nat.abs_cast]; omega) (by norm_num)
    rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num] at this
    push_cast at this
    rwa [neg_mul, ← div_eq_mul_one_div] at this) (by
    rw [vM, vs, show (52776558133248 : ℝ) - (52776558133248 + j / 128) = -(j / 128) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    linarith only [hjr])
  refine ⟨j, hj, hd, fd, by rw [vd, vM, vs]; ring, fun T i hT hi => ?_⟩
  have hidx : ((rkJ s0 + BitVec.ofNat 64 i).setWidth 32).toNat % 512 = 8 * j + i := by
    have hb : (bits64 s0 &&& 63#64).toNat = j := by
      rw [BitVec.toNat_and, sp64_bits, hw, show (63#64).toNat = 2 ^ 6 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      unfold wM45; omega
    unfold rkJ
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, hb, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  unfold a64Tab
  rw [hT, hidx]

/-- **The reduced argument** below `1/2`. -/
theorem rr_t {u v z : Binary64} {j : ℕ} (fu : Fin64 u) (fv : Fin64 v) (fz : Fin64 z)
    (hz : val z = -(j / 128)) (hd : |val u * val v - j / 128| ≤ 1 / 2 ^ 8) :
    Fin64 (ExecFloat.Binary.fma u v z) ∧ |val (ExecFloat.Binary.fma u v z)| ≤ 1 / 2 ^ 8 ∧
      |val (ExecFloat.Binary.fma u v z) - (val u * val v - j / 128)| ≤ 1 / 2 ^ 61 + 1 / 2 ^ 190 := by
  have e : val u * val v + val z = val u * val v - j / 128 := by rw [hz]; ring
  have f := fma_fin fu fv fz (by rw [e]; exact hd.trans (by norm_num))
  have hv := fma_val f
  rw [e] at hv
  have g := onGrid_pow 8 (by norm_num)
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  refine ⟨f, ?_, ?_⟩
  · rw [hv, abs_le]; exact ⟨rn_ge (onGrid_neg g) d1, rn_le g d2⟩
  · rw [hv]; have := rn_err (val u * val v - j / 128); linarith only [this, hd]

/-- `1 - a` for `1/2 ≤ a < 1`: exact, a multiple of `2^-53`. -/
private theorem rr_oma {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    Fin64 (d64 wOne64 - a) ∧ val (d64 wOne64 - a) = 1 - val a ∧ IsMul (-53) (1 - val a) ∧
      1 / 2 ^ 53 ≤ 1 - val a := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fs, es⟩ := sub_sterb f1 fa (by rw [v1]; linarith only [h0])
    (by rw [v1]; linarith only [h1]) (by rw [v1]; norm_num)
  rw [v1] at es
  obtain ⟨-, -, h2⟩ := sq_wB fa h0 h1
  exact ⟨fs, es, (IsMul.one (by norm_num)).sub
    (isMul_half (onGrid_val fa) (by rw [abs_of_pos (by linarith only [h0])]; exact h0)),
    by linarith only [h2]⟩

/-- **The reduced argument** from `1/2` up: exact. -/
theorem rr_tB {a z : Binary64} {j : ℕ} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1)
    (fz : Fin64 z) (hz : val z = -(j / 128)) (hd : |(1 - val a) * (1 / 2) - j / 128| ≤ 1 / 2 ^ 8) :
    Fin64 (ExecFloat.Binary.fma (d64 wOne64 - a) (d64 wHalf64) z) ∧
      val (ExecFloat.Binary.fma (d64 wOne64 - a) (d64 wHalf64) z) =
        (1 - val a) * (1 / 2) - j / 128 := by
  obtain ⟨fs, es, m1, -⟩ := rr_oma fa h0 h1
  obtain ⟨fh, vh⟩ := sq_half
  have e : val (d64 wOne64 - a) * val (d64 wHalf64) + val z = (1 - val a) * (1 / 2) - j / 128 := by
    rw [es, vh, hz]; ring
  have f := fma_fin fs fh fz (by rw [e]; exact hd.trans (by norm_num))
  refine ⟨f, (fma_exact f ?_).trans e⟩
  rw [e]
  have mj : IsMul (-54) ((j : ℝ) / 128) := ⟨j * 2 ^ 47, by push_cast; norm_num; ring⟩
  have mw : IsMul (-54) ((1 - val a) * (1 / 2)) := by
    obtain ⟨n, hn⟩ := m1
    exact ⟨n, by rw [hn, show (2 : ℝ) ^ (-54 : ℤ) = 2 ^ (-53 : ℤ) * (1 / 2) by norm_num]; ring⟩
  exact onGrid_isMul (by norm_num) (mw.sub mj) hd (by norm_num)

/-- The correction of the square root, on real numbers: `e = m - M`, `K = 1/(2M)`. -/
private theorem rr_corr {M m d g k ml K : ℝ} (hM0 : 1 / 2 ^ 26 ≤ M) (hM1 : M ≤ 1)
    (hK : 2 * M * K = 1) (em : |m - M| ≤ M * (1 / 2 ^ 53 + 1 / 2 ^ 170))
    (ed : |d - (M * M - m * m)| ≤ 1 / 9007199254740992 * |M * M - m * m| + 1 / 2 ^ 200)
    (eg : |g - 2 * K * K| ≤ 2 * K * K / 2 ^ 53 + 1 / 2 ^ 200)
    (ek : |k - m * g| ≤ |m * g| / 2 ^ 53 + 1 / 2 ^ 200)
    (el : |ml - d * k| ≤ |d * k| / 2 ^ 53 + 1 / 2 ^ 200) :
    |m + ml - M| ≤ M / 2 ^ 100 ∧ |ml| ≤ M * (1001 / 1000 / 2 ^ 53) := by
  have hMp : 0 < M := lt_of_lt_of_le (by positivity) hM0
  have hKp : 0 < K := by
    by_contra h; push Not at h
    have := mul_nonneg hMp.le (neg_nonneg.2 h); linarith only [this, hK]
  have hKl : 1 / 2 ≤ K := by
    have := mul_le_mul_of_nonneg_right hM1 hKp.le; linarith only [this, hK]
  have hMMl : 1 / 2 ^ 52 ≤ M * M := le_trans (by norm_num) (mul_le_mul hM0 hM0 (by positivity) hMp.le)
  have hMa : |M| = M := abs_of_pos hMp
  have em2 : |m - M| ≤ M * (1 / 2 ^ 52) := by linarith only [em, hMp]
  have bm : |m| ≤ M * (1 + 1 / 2 ^ 52) := by have := abs_le_of_sub em2; linarith only [this, hMa]
  -- `M² - m² = -(m - M)·(2M + (m - M))`
  have b1 : |2 * M + (m - M)| ≤ M * (2 + 1 / 2 ^ 52) := by
    have := abs_add_le (2 * M) (m - M)
    rw [abs_mul, abs_two, hMa] at this; linarith only [this, em2]
  have a1 : |M * M - m * m| ≤ M * M * (20001 / 10000 / 2 ^ 53) := by
    rw [show M * M - m * m = -((m - M) * (2 * M + (m - M))) by ring, abs_neg]
    have := pm em b1; have h2 := mul_pos hMp hMp; linarith only [this, h2]
  have hd : |d - (M * M - m * m)| ≤ M * M * (21 / 10 / 2 ^ 106) := by linarith only [ed, a1, hMMl]
  -- `g`, `k`
  have hKK : 0 < K * K := mul_pos hKp hKp
  have hKKl : 1 / 4 ≤ K * K := by nlinarith only [hKl]
  have hg : |g - 2 * K * K| ≤ K * K * (201 / 100 / 2 ^ 53) := by linarith only [eg, hKKl]
  have hmg : |m * g - K| ≤ K * (22 / 10 / 2 ^ 53) := by
    have h1 := err_mul em hg (X := M) (Y := K * K * (2 + 1 / 2 ^ 50)) hMa.le (by
      have := abs_le_of_sub hg
      rw [abs_of_pos (show 0 < 2 * K * K by positivity)] at this; linarith only [this, hKK])
    rw [show M * (2 * K * K) = K by linear_combination K * hK] at h1
    have e1 : M * (1 / 2 ^ 53 + 1 / 2 ^ 170) * (K * K * (2 + 1 / 2 ^ 50)) =
        K * ((1 / 2 ^ 53 + 1 / 2 ^ 170) * (1 + 1 / 2 ^ 51)) := by
      linear_combination (1 / 2 ^ 53 + 1 / 2 ^ 170) * (1 + 1 / 2 ^ 51) * K * hK
    have e2 : M * (K * K * (201 / 100 / 2 ^ 53)) = K * (201 / 200 / 2 ^ 53) := by
      linear_combination (201 / 200 / 2 ^ 53) * K * hK
    rw [e1, e2] at h1
    linarith only [h1, hKp]
  have bmg : |m * g| ≤ K * (1 + 1 / 2 ^ 51) := by
    have := abs_le_of_sub hmg; rw [abs_of_pos hKp] at this; linarith only [this, hKp]
  have hk : |k - K| ≤ K * (33 / 10 / 2 ^ 53) := by
    rw [show k - K = (k - m * g) + (m * g - K) by ring]
    have := abs_add_le (k - m * g) (m * g - K)
    linarith only [this, ek, bmg, hmg, hKl]
  have bk : |k| ≤ K * (1 + 1 / 2 ^ 51) := by
    have := abs_le_of_sub hk; rw [abs_of_pos hKp] at this; linarith only [this, hKp]
  -- `d·k` against `(M² - m²)·K = -(m - M) - (m - M)²·K`
  have hMMK : M * M * K = M / 2 := by linear_combination M / 2 * hK
  have p1 := err_mul hd hk a1 bk
  have p2 : |d * k - (M * M - m * m) * K| ≤ M * (4 / 2 ^ 104) := by
    have e1 : M * M * (21 / 10 / 2 ^ 106) * (K * (1 + 1 / 2 ^ 51)) =
        M * (21 / 20 / 2 ^ 106 * (1 + 1 / 2 ^ 51)) := by
      linear_combination 21 / 10 / 2 ^ 106 * (1 + 1 / 2 ^ 51) * hMMK
    have e2 : M * M * (20001 / 10000 / 2 ^ 53) * (K * (33 / 10 / 2 ^ 53)) =
        M * (20001 / 20000 / 2 ^ 53 * (33 / 10 / 2 ^ 53)) := by
      linear_combination 20001 / 10000 / 2 ^ 53 * (33 / 10 / 2 ^ 53) * hMMK
    rw [e1, e2] at p1
    linarith only [p1, hMp]
  have p3 : |(m - M) * (m - M) * K| ≤ M * (1 / 2 ^ 104) := by
    have h1 := pm (pm em2 em2) (abs_of_pos hKp).le
    rw [show M * (1 / 2 ^ 52) * (M * (1 / 2 ^ 52)) * K = M * (1 / 2 ^ 105) by
      linear_combination 1 / 2 ^ 104 * hMMK] at h1
    linarith only [h1, hMp]
  have p4 : (M * M - m * m) * K = -(m - M) - (m - M) * (m - M) * K := by
    linear_combination -(m - M) * hK
  have p5 : |d * k + (m - M)| ≤ M * (5 / 2 ^ 104) := by
    rw [show d * k + (m - M) = (d * k - (M * M - m * m) * K) - (m - M) * (m - M) * K by
      rw [p4]; ring]
    have := abs_sub (d * k - (M * M - m * m) * K) ((m - M) * (m - M) * K)
    linarith only [this, p2, p3]
  have p6 : |d * k| ≤ M * (10001 / 10000 / 2 ^ 53) := by
    have h1 := abs_sub (d * k + (m - M)) (m - M)
    rw [add_sub_cancel_right] at h1; linarith only [h1, p5, em, hMp]
  constructor
  · rw [show m + ml - M = (ml - d * k) + (d * k + (m - M)) by ring]
    have := abs_add_le (ml - d * k) (d * k + (m - M))
    linarith only [this, el, p5, p6, hM0]
  · have := abs_le_of_sub el; linarith only [this, p6, hM0]

/-- `q = 2·(1 - a)`. -/
def rkQ (a : Binary64) : Binary64 := (d64 wOne64 - a) + (d64 wOne64 - a)

/-- `m0 = RN(√q)`. -/
def rkM (a : Binary64) : Binary64 := ExecFloat.Binary.sqrt (rkQ a)

/-- Its correction `ml0`. -/
def rkMl (a : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-rkM a) (rkM a) (rkQ a) * (rkM a * (d64 wHalf64 / rkQ a))

/-- **The square root** from `1/2` up, `q = (1 - a) + (1 - a)`. -/
theorem rr_sqrt {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    Fin64 (rkM a) ∧ Fin64 (rkMl a) ∧ |val (rkM a)| ≤ 1 ∧
      |val (rkM a) + val (rkMl a) - √(2 * (1 - val a))| ≤
        √(2 * (1 - val a)) / 2 ^ 100 + 1 / 2 ^ 190 ∧
      |val (rkMl a)| ≤ √(2 * (1 - val a)) * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190 := by
  obtain ⟨fs, es, -, hs0⟩ := rr_oma fa h0 h1
  obtain ⟨fh, vh⟩ := sq_half
  obtain ⟨fq, eq⟩ := add_ex fs fs (by
    rw [es, ← two_mul, ← es]; exact onGrid_two_mul (onGrid_val fs))
    (by rw [es, abs_of_pos (by linarith only [h1])]; linarith only [h0])
  rw [es, ← two_mul] at eq
  have hml : rkMl a = ExecFloat.Binary.fma (-rkM a) (rkM a) (rkQ a) *
    (rkM a * (d64 wHalf64 / rkQ a)) := rfl
  change Fin64 (rkQ a) at fq
  change val (rkQ a) = _ at eq
  set Q := 2 * (1 - val a) with hQ
  have hQ0 : 1 / 2 ^ 52 ≤ Q := by linarith only [hs0]
  have hQ1 : Q ≤ 1 := by linarith only [h0]
  have hQp : 0 < Q := by linarith only [hQ0]
  have fm : Fin64 (rkM a) := sqrt_fin fq (by rw [eq]; exact hQp.le)
  have vm : val (rkM a) = _ := sqrt_val fq (by rw [eq]; exact hQp.le)
  rw [hml]
  rw [eq] at vm
  set M := √Q with hM
  have hM0 : 0 < M := Real.sqrt_pos.2 hQp
  have hMM : M * M = Q := Real.mul_self_sqrt hQp.le
  have hM1 : M ≤ 1 := by rw [hM]; exact Real.sqrt_le_one.2 hQ1
  have hMl : 1 / 2 ^ 26 ≤ M := by
    rw [hM]; refine Real.le_sqrt_of_sq_le (le_trans (by norm_num) hQ0)
  have em := rn_err M
  rw [← vm, abs_of_pos hM0] at em
  have em' : |val (rkM a) - M| ≤ M * (1 / 2 ^ 53 + 1 / 2 ^ 170) := by linarith only [em, hMl]
  obtain ⟨m1, m2⟩ := abs_le.1 em'
  have hm0 : 0 < val (rkM a) := by linarith only [m1, hM0]
  have hm1 : val (rkM a) ≤ 1 := by
    rw [vm]; exact rn_le onGrid_one hM1
  have am : |val (rkM a)| ≤ 1 := by rw [abs_of_pos hm0]; exact hm1
  have aq : |val (rkQ a)| ≤ 1 := by rw [eq, abs_of_pos hQp]; exact hQ1
  -- `d = RN(q - m0²)`
  obtain ⟨fd, ed, bd⟩ := rn_fma (neg_fin fm) fm fq (A := 1) (by rw [val_neg fm, abs_neg]; exact am)
    am aq (by norm_num)
  rw [val_neg fm, eq, show -val (rkM a) * val (rkM a) + Q = Q - val (rkM a) * val (rkM a) by ring]
    at ed
  replace ed := weaken_η ed
  -- `g = RN(0.5/q)`
  have hdq : |val (d64 wHalf64) / val (rkQ a)| ≤ 2 ^ 64 := by
    rw [eq, vh, abs_of_pos (by positivity), div_le_iff₀ hQp]; linarith only [hQ0]
  obtain ⟨fg, vg⟩ := div_ok fh fq (by rw [eq]; exact hQp.ne') hdq
  have eg := rn_err (val (d64 wHalf64) / val (rkQ a))
  rw [← vg] at eg
  rw [show val (d64 wHalf64) / val (rkQ a) = 1 / 2 / Q by rw [eq, vh],
    abs_of_pos (show (0 : ℝ) < 1 / 2 / Q by positivity)] at eg hdq
  generalize d64 wHalf64 / rkQ a = g at *
  generalize ExecFloat.Binary.fma (-rkM a) (rkM a) (rkQ a) = d at *
  have bg : |val g| ≤ 2 ^ 55 := by
    have k1 : 1 / 2 / Q ≤ 2 ^ 51 := by rw [div_le_iff₀ hQp]; linarith only [hQ0]
    have k2 := abs_le_of_sub eg
    rw [abs_of_pos (show (0 : ℝ) < 1 / 2 / Q by positivity)] at k2
    linarith only [k1, k2]
  have bd' : |val d| ≤ 8 := bd.trans (by norm_num)
  have bmg : |val (rkM a) * val g| ≤ 1 * 2 ^ 55 := pm am bg
  obtain ⟨fk, vk⟩ := mul_ok fm fg (bmg.trans (by norm_num))
  have ek := rn_err (val (rkM a) * val g)
  rw [← vk] at ek
  have bk : |val (rkM a * g)| ≤ 2 ^ 56 := by
    have := abs_le_of_sub ek; linarith only [this, bmg]
  have bdk := pm bd' bk
  obtain ⟨fl, vl⟩ := mul_ok fd fk (bdk.trans (by norm_num))
  have el := rn_err (val d * val (rkM a * g))
  rw [← vl] at el
  have hK : 2 * M * (1 / (2 * M)) = 1 := by field_simp
  have hgK : 1 / 2 / Q = 2 * (1 / (2 * M)) * (1 / (2 * M)) := by rw [← hMM]; field_simp
  rw [hgK] at eg
  rw [← hMM] at ed
  obtain ⟨r1, r2⟩ := rr_corr hMl hM1 hK em' ed eg ek el
  exact ⟨fm, fl, am, by linarith only [r1], by linarith only [r2]⟩

end Mathri.Atan
