/-
The reflection path of the binary32 `lgamma` (docs/lgamma.md), for `x < -42.5`, every operation
rounding in the mode `m`:

    a = -z,  i = (a + 1.5·2^52) - 1.5·2^52     an integer next to a = |x|
    f = |a - i|,  g = 1 - f                    exact: f = k·2^-18, 1 ≤ k < 2^18
    P = Γ(f)·Γ(g)                              the kernel of `tgammaf` twice; = π/sin(πf) = π/|sin πx|
    result = log P - S(1 - z)                  Stirling's series at 1 - x ≥ 43.5

since `|Γ(x)|·Γ(1 - x) = π/|sin πx|`. `refl_err`: within `2^-47·|log |Γ(x)||` of `log |Γ(x)|`.
-/
module

public import Mathri.Lgamma.F32.Stir
public import Mathri.Lgamma.F32.Ker
import Mathri.Real.GammaBounds
import Mathri.Tgamma.F32.Err
import Mathri.Tgamma.F32.Red
import Mathri.F32.CellIn
import Mathri.F32.Grid
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Tgamma (TgWords PolyOK genM)

set_option exponentiation.threshold 2000

/-- The integer next to `a` (`1.5·2^52` added and subtracted). -/
noncomputable def reflI (m : Mode) (a : Binary64) : Binary64 :=
  sub64M m (add64M m a (f64w Tgamma.wSH)) (f64w Tgamma.wSH)

/-- `f = |a - i|`. -/
noncomputable def reflF (m : Mode) (a : Binary64) : Binary64 :=
  ExecFloat.Binary.abs (sub64M m a (reflI m a))

/-- **The reflection path**, on `z = (double)x`. -/
noncomputable def reflM (m : Mode) (W : CPWords) (TW : TgWords) (z : Binary64) : Binary64 :=
  let f := reflF m (-z)
  sub64M m (logM m W (mul64M m (genM m TW f) (genM m TW (sub64M m (f64w wLOne) f))))
    (stirM m W (sub64M m (f64w wLOne) z))

private theorem big (v : ℝ) (h : |v| ≤ 2 ^ 60) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)

/-! ## The reduction -/

/-- A binary32 below `-42.5` without a pole: `x = n·2^-18`, `-2^41 < n`, and `n` no multiple of
`2^18`. -/
private theorem x_int {x : Binary32} (hx : F32.Fin32 x) (hX : F32.val x < -85 / 2)
    (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    ∃ n : ℤ, F32.val x = n * 2 ^ (-18 : ℤ) ∧ -2 ^ 41 < n ∧ ∀ j : ℤ, n ≠ j * 2 ^ 18 := by
  have hX0 : F32.val x < 0 := by linarith only [hX]
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 5 (by
    rw [abs_of_neg hX0]; norm_num; linarith only [hX])
  rw [show (5 : ℤ) - 23 = -18 by norm_num] at hn
  have hnot : ∀ j : ℤ, F32.val x ≠ j := by
    intro j hj
    have hj0 : j < 0 := by
      have : (j : ℝ) < 0 := by rw [← hj]; exact hX0
      exact_mod_cast this
    have ht : (((-j).toNat : ℕ) : ℤ) = -j := Int.toNat_of_nonneg (by omega)
    have ht' : (((-j).toNat : ℕ) : ℝ) = -(j : ℝ) := by exact_mod_cast ht
    exact hreg (-j).toNat (by rw [hj, ht']; ring)
  have hmul : ∀ j : ℤ, n ≠ j * 2 ^ 18 := by
    intro j hj
    apply hnot j
    rw [hn, hj, show (2 : ℝ) ^ (-18 : ℤ) = 1 / 262144 by norm_num]; push_cast; ring
  refine ⟨n, hn, ?_, hmul⟩
  by_contra hle
  push Not at hle
  obtain ⟨j, hj⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 23 (by
    rw [abs_of_neg hX0, hn]
    have : (n : ℝ) ≤ -2 ^ 41 := by exact_mod_cast hle
    have h18 : (2 : ℝ) ^ (-18 : ℤ) = 1 / 2 ^ 18 := by norm_num
    rw [h18]; norm_num; nlinarith)
  exact hnot j (by rw [hj]; norm_num)

set_option maxHeartbeats 1000000 in
/-- **The reduction in any mode**: `f = k·2^-18`, `1 ≤ k < 2^18`, `g = 1 - f`, and
`|sin πx| = sin πf`. -/
theorem refl_red (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hX : F32.val x < -85 / 2)
    (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    ∃ k : ℤ, 1 ≤ k ∧ k < 2 ^ 18 ∧ Fin64 (reflF m (-extM m x)) ∧
      val (reflF m (-extM m x)) = k * 2 ^ (-18 : ℤ) ∧
      |Real.sin (Real.pi * F32.val x)| = Real.sin (Real.pi * (k * 2 ^ (-18 : ℤ))) := by
  obtain ⟨n, hn, hnlo, hnj⟩ := x_int hx hX hreg
  set X := F32.val x with hXd
  obtain ⟨hzf, hzv⟩ := extM_spec m hx
  rw [← hXd] at hzv
  set z := extM m x with hzd
  have haf : Fin64 (-z) := neg_fin hzf
  have hav : val (-z) = -X := by rw [val_neg hzf, hzv]
  obtain ⟨hSf, hSv⟩ := Tgamma.wSH_spec
  have h18 : (2 : ℝ) ^ (-18 : ℤ) = 1 / 262144 := by norm_num
  have hnhi : n < -85 * 2 ^ 17 := by
    have : (n : ℝ) < -85 * 2 ^ 17 := by rw [hn, h18] at hX; linarith only [hX]
    exact_mod_cast this
  set A := -X with hAd
  -- s = a + SH lies between SH + ⌊A⌋ and SH + ⌊A⌋ + 1
  set k0 : ℤ := ⌊A⌋ with hk0d
  have hk1 : (k0 : ℝ) ≤ A := Int.floor_le _
  have hk2 : A < k0 + 1 := Int.lt_floor_add_one _
  have hAn : A = ((-n : ℤ) : ℝ) * (1 / 262144) := by rw [hAd, hn, h18]; push_cast; ring
  have hAlo : 85 / 2 < A := by linarith only [hX, hAd]
  have hAhi : A < 2 ^ 23 := by
    rw [hAn]; have : ((-n : ℤ) : ℝ) < 2 ^ 41 := by exact_mod_cast (show -n < 2 ^ 41 by omega)
    linarith only [this]
  have hk0lo : 42 ≤ k0 := by
    have : (41 : ℝ) < k0 := by linarith only [hAlo, hk2]
    have : (41 : ℤ) < k0 := by exact_mod_cast this
    omega
  have hk0hi : k0 < 2 ^ 23 := by
    have : (k0 : ℝ) < 2 ^ 23 := by linarith only [hk1, hAhi]
    exact_mod_cast this
  have hg0 : OnGrid (6755399441055744 + (k0 : ℝ)) := by
    have := onGrid_int (6755399441055744 + k0) (by rw [abs_lt]; constructor <;> omega)
    push_cast at this; exact this
  have hg1 : OnGrid (6755399441055744 + ((k0 + 1 : ℤ) : ℝ)) := by
    have := onGrid_int (6755399441055744 + (k0 + 1)) (by rw [abs_lt]; constructor <;> omega)
    push_cast at this ⊢; exact this
  have hsum : |val (-z) + val (f64w Tgamma.wSH)| ≤ 2 ^ (1023 : ℤ) :=
    big _ (by rw [hav, hSv, abs_le]; constructor <;> linarith only [hAlo, hAhi, hAd])
  set s := add64M m (-z) (f64w Tgamma.wSH) with hsd
  have hsf : Fin64 s := (addM_spec m haf hSf hsum).1
  have hsv' : val s = Model.roundAt fmt (A + 6755399441055744) m := by
    have := (addM_spec m haf hSf hsum).2
    rw [hav, hSv] at this; exact this
  obtain ⟨hb0, hb1⟩ := roundAtM_between m hg0 hg1 (z := A + 6755399441055744)
    (by linarith only [hk1]) (by push_cast; linarith only [hk2])
  rw [← hsv'] at hb0 hb1
  have hk42 : (42 : ℝ) ≤ k0 := by exact_mod_cast hk0lo
  have hsbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val s| := by
    rw [abs_of_nonneg (by linarith only [hb0, hk42]),
      show (2 : ℝ) ^ (52 : ℤ) = 4503599627370496 by norm_num]
    linarith only [hb0, hk42]
  obtain ⟨i', hi'⟩ := exists_int_of_le (onGrid_val hsf) 52 hsbig
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hi'
  set i : ℤ := i' - 6755399441055744 with hid
  have hsi : val s = 6755399441055744 + i := by rw [hi', hid]; push_cast; ring
  have hik : k0 ≤ i ∧ i ≤ k0 + 1 := by
    rw [hsi] at hb0 hb1
    push_cast at hb1
    constructor
    · have : (k0 : ℝ) ≤ i := by linarith only [hb0]
      exact_mod_cast this
    · have : (i : ℝ) ≤ k0 + 1 := by linarith only [hb1]
      exact_mod_cast this
  -- i = s - SH, exact
  have hSS := subM_exact m hsf hSf (big _ (by
      rw [hsi, hSv, show (6755399441055744 : ℝ) + i - 6755399441055744 = i by ring, abs_le]
      have : (0 : ℝ) ≤ i := by exact_mod_cast (show (0 : ℤ) ≤ i by omega)
      have : (i : ℝ) ≤ 2 ^ 23 := by exact_mod_cast (show i ≤ 2 ^ 23 by omega)
      constructor <;> linarith))
    (by rw [hsi, hSv, show (6755399441055744 : ℝ) + i - 6755399441055744 = i by ring]
        exact onGrid_int i (by rw [abs_lt]; constructor <;> omega))
  have hif : Fin64 (reflI m (-z)) := hSS.1
  have hiv : val (reflI m (-z)) = i := by
    have := hSS.2; rw [hsi, hSv] at this; unfold reflI; rw [this]; ring
  clear hSS
  -- r = a - i, exact; `A` is no integer
  have hAi : A - i = ((-n - i * 2 ^ 18 : ℤ) : ℝ) * 2 ^ (-18 : ℤ) := by
    rw [hAn, h18]; push_cast; ring
  have hAne : (A : ℝ) ≠ k0 := by
    intro h
    apply hnj (-k0)
    have : ((-n : ℤ) : ℝ) = (k0 : ℝ) * 2 ^ 18 := by rw [← h, hAn]; ring
    have : -n = k0 * 2 ^ 18 := by exact_mod_cast this
    omega
  have hk1' : (k0 : ℝ) < A := lt_of_le_of_ne hk1 (Ne.symm hAne)
  have hdi : -1 < A - i ∧ A - i < 1 := by
    have : (k0 : ℝ) ≤ i := by exact_mod_cast hik.1
    have : (i : ℝ) ≤ k0 + 1 := by exact_mod_cast hik.2
    constructor <;> linarith
  set q : ℤ := -n - i * 2 ^ 18 with hqd
  have hq : -2 ^ 18 < q ∧ q < 2 ^ 18 := by
    rw [hAi, h18] at hdi
    constructor
    · have : (-2 ^ 18 : ℝ) < q := by linarith only [hdi.1]
      exact_mod_cast this
    · have : (q : ℝ) < 2 ^ 18 := by linarith only [hdi.2]
      exact_mod_cast this
  have hq0 : q ≠ 0 := by
    intro h
    apply hnj (-i)
    rw [hqd] at h; omega
  have hRR := subM_exact m haf hif (big _ (by
      rw [hav, hiv, abs_le]; constructor <;> linarith only [hdi, hAd]))
    (by rw [hav, hiv, hAi]
        exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
  rw [hav, hiv] at hRR
  obtain ⟨hrf, hrv⟩ := hRR
  have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
  have hq2 : |q| < 2 ^ 18 := abs_lt.2 hq
  refine ⟨|q|, hq1, hq2, abs_fin hrf, ?_, ?_⟩
  · unfold reflF; rw [val_abs hrf, hrv, hAi, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-18 : ℤ) by positivity)]
    push_cast; ring
  · -- sin(πx) = -(-1)^i sin(π(A - i))
    have hxs : Real.pi * X = -(Real.pi * (A - i) + i * Real.pi) := by rw [hAd]; ring
    rw [hxs, Real.sin_neg, abs_neg, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
    have hr : A - i = (q : ℝ) * 2 ^ (-18 : ℤ) := hAi
    rw [hr]
    have hqa : ((|q| : ℤ) : ℝ) = |(q : ℝ)| := by push_cast; rfl
    rw [hqa]
    have hp : 0 < Real.sin (Real.pi * (|(q : ℝ)| * 2 ^ (-18 : ℤ))) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < |(q : ℝ)| := abs_pos.2 (by exact_mod_cast hq0)
        positivity
      · have : |(q : ℝ)| < 2 ^ 18 := by
          have h1 : (-2 ^ 18 : ℝ) < q := by exact_mod_cast hq.1
          have h2 : (q : ℝ) < 2 ^ 18 := by exact_mod_cast hq.2
          exact abs_lt.2 ⟨h1, h2⟩
        rw [h18]
        have := Real.pi_pos
        nlinarith
    have hpe : Real.pi * ((q : ℝ) * 2 ^ (-18 : ℤ)) = Real.pi * (|(q : ℝ)| * 2 ^ (-18 : ℤ)) ∨
        Real.pi * ((q : ℝ) * 2 ^ (-18 : ℤ)) = -(Real.pi * (|(q : ℝ)| * 2 ^ (-18 : ℤ))) := by
      rcases le_or_gt 0 (q : ℝ) with h | h
      · left; rw [abs_of_nonneg h]
      · right; rw [abs_of_neg h]; ring
    rcases hpe with e | e <;> rw [e]
    · exact abs_of_pos hp
    · rw [Real.sin_neg, abs_neg]; exact abs_of_pos hp

/-! ## The error -/

/-- A binary64 `k·2^-18`, `1 ≤ k ≤ 2^18`, is the extension of a binary32 of that value. -/
theorem ext_of_grid (m : Mode) {v : Binary64} (hv : Fin64 v) {k : ℤ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2 ^ 18) (hval : val v = k * 2 ^ (-18 : ℤ)) :
    ∃ x : Binary32, F32.Fin32 x ∧ F32.val x = val v ∧ extM m x = v := by
  have h18 : (2 : ℝ) ^ (-18 : ℤ) = 1 / 262144 := by norm_num
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2' : (k : ℝ) ≤ 2 ^ 18 := by exact_mod_cast hk2
  have hpos : 0 < val v := by rw [hval, h18]; linarith only [hk1']
  have hle : |val v| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [abs_of_pos hpos, F32.posMax_eq, hval, h18]
    have : (k : ℝ) * (1 / 262144) ≤ 1 := by linarith only [hk2']
    exact this.trans (by norm_num)
  obtain ⟨hf, hx⟩ := F32.rndM_roundAt m hv hle
  have hg : F32.OnGrid (val v) :=
    ⟨k, -18, hval, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  rw [Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m] at hx
  refine ⟨rndM m v, hf, hx, ?_⟩
  obtain ⟨-, ev⟩ := extM_spec m hf
  generalize extM m (rndM m v) = e at ev ⊢
  have hv' : val e = val v := ev.trans hx
  have hv0 : val e ≠ 0 := by rw [hv']; exact hpos.ne'
  unfold val ExecFloat.Binary.toReal at hv' hv0
  have hm : ExecFloat.Binary.toModel e = ExecFloat.Binary.toModel v :=
    Model.eq_of_toReal_eq_of_nonzero hv' hv0
  have hb : ExecFloat.Binary.toNatBits e = ExecFloat.Binary.toNatBits v := by
    show (ExecFloat.Binary.toModel e).toNatBits = (ExecFloat.Binary.toModel v).toNatBits
    rw [hm]
  rw [← ExecFloat.Binary.ofNatBits_toNatBits e, hb, ExecFloat.Binary.ofNatBits_toNatBits]

/-- The product of the two kernels: within `2^-46·Q` of `Q = Γ(f)·Γ(1 - f)`. -/
private theorem prod_real {a a' b b' P : ℝ} (ha : 0 < a) (hb : 0 < b)
    (_hab : a * b ≤ 2 ^ 36) (hab3 : 3 ≤ a * b)
    (ha' : |a' - a| ≤ 1 / 2 ^ 48 * |a|) (hb' : |b' - b| ≤ 1 / 2 ^ 48 * |b|)
    (hP : |P - a' * b'| ≤ 1 / 2 ^ 52 * |a' * b'| + 1 / 2 ^ 1000) :
    |P - a * b| ≤ 1 / 2 ^ 46 * (a * b) := by
  have hr := Tgamma.rel_mul (by norm_num) ha' hb'
  rw [abs_of_pos (mul_pos ha hb)] at hr
  have hc : (1 + 1 / 2 ^ 48 : ℝ) * (1 + 1 / 2 ^ 48) - 1 ≤ 1 / 2 ^ 47 + 1 / 2 ^ 90 := by norm_num
  have hr' : |a' * b' - a * b| ≤ (1 / 2 ^ 47 + 1 / 2 ^ 90) * (a * b) :=
    hr.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have h1 := abs_sub_abs_le_abs_sub (a' * b') (a * b)
  rw [abs_of_pos (mul_pos ha hb)] at h1
  have hs : 1 / 2 ^ 52 * |a' * b'| ≤ 1 / 2 ^ 52 * ((1 + 1 / 2 ^ 46) * (a * b)) :=
    mul_le_mul_of_nonneg_left (by
      have := (mul_pos ha hb).le
      linarith only [h1, hr', this]) (by norm_num)
  have h2 := abs_sub_le P (a' * b') (a * b)
  have h3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (a * b) := by
    have := mul_le_mul_of_nonneg_left hab3 (show (0 : ℝ) ≤ 1 / 2 ^ 900 by norm_num)
    linarith only [this]
  have e : 1 / 2 ^ 46 * (a * b) = (1 / 2 ^ 47 + 1 / 2 ^ 90) * (a * b) +
      1 / 2 ^ 52 * ((1 + 1 / 2 ^ 46) * (a * b)) + 1 / 2 ^ 900 * (a * b) +
      (1 / 2 ^ 46 - 1 / 2 ^ 47 - 1 / 2 ^ 90 - 1 / 2 ^ 52 * (1 + 1 / 2 ^ 46) - 1 / 2 ^ 900) *
        (a * b) := by ring
  have hpos : 0 ≤ (1 / 2 ^ 46 - 1 / 2 ^ 47 - 1 / 2 ^ 90 - 1 / 2 ^ 52 * (1 + 1 / 2 ^ 46) -
      1 / 2 ^ 900 : ℝ) * (a * b) :=
    mul_nonneg (by norm_num) (mul_pos ha hb).le
  linarith only [h2, hr', hs, hP, h3, e, hpos]

/-- The final subtraction on reals. -/
private theorem refl_real {lQ G L1 S out l : ℝ} (hQ1 : lQ ≤ 26) (hG : 100 ≤ G)
    (hl : l = lQ - G) (hL1 : |L1 - lQ| ≤ 330 / 2 ^ 52) (hS : |S - G| ≤ 16 / 2 ^ 52 * G)
    (hout : |out - (L1 - S)| ≤ 1 / 2 ^ 52 * |L1 - S| + 1 / 2 ^ 1000) :
    |out - l| ≤ 32 / 2 ^ 52 * |l| := by
  have hl0 : l < 0 := by linarith only [hl, hQ1, hG]
  rw [abs_of_neg hl0]
  obtain ⟨a1, a2⟩ := abs_le.1 hL1
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  have hG' : 16 / 2 ^ 52 * G ≤ 1 / 2 ^ 40 * G := mul_le_mul_of_nonneg_right (by norm_num)
    (by linarith only [hG])
  have hLS : |L1 - S| ≤ (G - lQ) * (1 + 1 / 2 ^ 40) + 1 := by
    rw [abs_le]; constructor <;> linarith only [a1, a2, s1, s2, hG', hQ1, hG]
  have hm : 1 / 2 ^ 52 * |L1 - S| ≤ 1 / 2 ^ 52 * ((G - lQ) * (1 + 1 / 2 ^ 40) + 1) :=
    mul_le_mul_of_nonneg_left hLS (by norm_num)
  obtain ⟨o1, o2⟩ := abs_le.1 hout
  rw [abs_le]; constructor <;> linarith only [o1, o2, hm, a1, a2, s1, s2, hl, hQ1, hG]

/-- **The reflection path**: within `2^-47·|log |Γ(x)||` of `log |Γ(x)|`, for `x < -42.5`, where
`log |Γ(x)| ≤ -74`. -/
theorem refl_err' (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7)
    {TW : TgWords} {cs : List ℚ} {E : ℚ} (hQ : PolyOK TW cs E) {x : Binary32}
    (hx : F32.Fin32 x) (hX : F32.val x < -85 / 2) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    Fin64 (reflM m W TW (extM m x)) ∧
      |val (reflM m W TW (extM m x)) - lgam (F32.val x)| ≤ 32 / 2 ^ 52 * |lgam (F32.val x)| ∧
      |lgam (F32.val x)| ≤ 2 ^ 47 ∧ lgam (F32.val x) ≤ -74 := by
  have h2u : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
  have h2η : (2 : ℝ) * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have h18 : (2 : ℝ) ^ (-18 : ℤ) = 1 / 262144 := by norm_num
  obtain ⟨k, hk1, hk2, ff, fv, hsin⟩ := refl_red m hx hX hreg
  obtain ⟨n, hn, hnlo, -⟩ := x_int hx hX hreg
  set X := F32.val x with hXd
  set f := reflF m (-extM m x) with hfd
  set F := (k : ℝ) * 2 ^ (-18 : ℤ) with hFd
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2' : (k : ℝ) ≤ 2 ^ 18 - 1 := by exact_mod_cast (show k ≤ 2 ^ 18 - 1 by omega)
  have hF0 : 1 / 2 ^ 18 ≤ F := by rw [hFd, h18]; linarith only [hk1']
  have hF1 : F ≤ 1 - 1 / 2 ^ 18 := by rw [hFd, h18]; linarith only [hk2']
  obtain ⟨o1f, ov⟩ := wLOne_spec
  -- g = 1 - f, exact
  obtain ⟨gf, gv⟩ := subM_exact m o1f ff (big _ (by
      rw [ov, fv, abs_le]; constructor <;> linarith only [hF0, hF1]))
    (by rw [ov, fv, hFd]
        have := onGrid_of_int (2 ^ 18 - k) (-18) (by rw [abs_lt]; constructor <;> omega)
          (by norm_num)
        convert this using 1; push_cast; rw [h18]; ring)
  rw [ov, fv] at gv
  have gv' : val (sub64M m (f64w wLOne) f) = 1 - F := gv
  set g := sub64M m (f64w wLOne) f with hgd
  -- the binary32 of f and of g
  obtain ⟨xf, xff, xfv, xfe⟩ := ext_of_grid m ff hk1 (by omega) fv
  obtain ⟨xg, xgf, xgv, xge⟩ := ext_of_grid m gf (k := 2 ^ 18 - k) (by omega) (by omega)
    (by rw [gv', hFd, h18]; push_cast; ring)
  rw [fv] at xfv
  rw [gv'] at xgv
  -- the kernels
  have hreg' : ∀ {t : ℝ}, 0 < t → ∀ j : ℕ, t ≠ -(j : ℝ) := fun ht j hj => by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith only [ht, hj, this]
  have hF0' : 0 < F := lt_of_lt_of_le (by norm_num) hF0
  have hG0' : 0 < 1 - F := by linarith only [hF1]
  obtain ⟨kff, kfe⟩ := Tgamma.genM_err m TW hQ xff
    (by rw [xfv, abs_of_pos hF0']; exact hF0) (by rw [xfv]; linarith only [hF0'])
    (by rw [xfv]; linarith only [hF1]) (by rw [xfv]; exact hreg' hF0')
  obtain ⟨kgf, kge⟩ := Tgamma.genM_err m TW hQ xgf
    (by rw [xgv, abs_of_pos hG0']; linarith only [hF1]) (by rw [xgv]; linarith only [hG0'])
    (by rw [xgv]; linarith only [hF0]) (by rw [xgv]; exact hreg' hG0')
  rw [xfe, xfv, ite_eq_left ⟨by linarith only [hF0'], by linarith only [hF1]⟩] at kfe
  rw [xge, xgv, ite_eq_left ⟨by linarith only [hG0'], by linarith only [hF0]⟩] at kge
  rw [xfe] at kff
  rw [xge] at kgf
  -- Q = Γ(f)·Γ(1 - f)
  have gF := Real.Gamma_pos_of_pos hF0'
  have gG := Real.Gamma_pos_of_pos hG0'
  set Q := Real.Gamma F * Real.Gamma (1 - F) with hQd
  have hQr : Q = Real.pi / Real.sin (Real.pi * F) := Real.Gamma_mul_Gamma_one_sub F
  have hsp : 0 < Real.sin (Real.pi * F) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])
  have hQ3 : 3 ≤ Q := by
    rw [hQr, le_div_iff₀ hsp]
    have := Real.sin_le_one (Real.pi * F)
    have := Real.pi_gt_three
    nlinarith
  have hQ36 : Q ≤ 2 ^ 36 := by
    have a1 := Mathri.Real.gamma_le_inv hF0' (by linarith only [hF1])
    have a2 := Mathri.Real.gamma_le_inv hG0' (by linarith only [hF0'])
    have b1 : 1 / F ≤ 2 ^ 18 := by
      rw [div_le_iff₀ hF0']; have := mul_le_mul_of_nonneg_left hF0 (show (0 : ℝ) ≤ 2 ^ 18 by norm_num)
      linarith only [this]
    have b2 : 1 / (1 - F) ≤ 2 ^ 18 := by
      rw [div_le_iff₀ hG0']
      have : (1 : ℝ) / 2 ^ 18 ≤ 1 - F := by linarith only [hF1]
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 ^ 18 by norm_num)
      linarith only [this]
    have := mul_le_mul (a1.trans b1) (a2.trans b2) gG.le (by norm_num)
    linarith only [this]
  -- P
  set Gf := genM m TW f with hGfd
  set Gg := genM m TW g with hGgd
  have hGG : |val Gf * val Gg| ≤ 2 ^ (1023 : ℤ) := by
    have h1 := Tgamma.rel_mul (by norm_num) kfe kge
    rw [abs_of_pos (mul_pos gF gG)] at h1
    have h2 := abs_sub_abs_le_abs_sub (val Gf * val Gg) (Real.Gamma F * Real.Gamma (1 - F))
    rw [abs_of_pos (mul_pos gF gG)] at h2
    have hc : (1 + 1 / 2 ^ 48 : ℝ) * (1 + 1 / 2 ^ 48) - 1 ≤ 1 := by norm_num
    have := mul_le_mul_of_nonneg_right hc (mul_pos gF gG).le
    have : (2 : ℝ) ^ 37 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith
  obtain ⟨pf, pe⟩ := mulM_err m kff kgf hGG
  rw [h2u] at pe
  have pe' : |val (mul64M m Gf Gg) - val Gf * val Gg| ≤
      1 / 2 ^ 52 * |val Gf * val Gg| + 1 / 2 ^ 1000 := by linarith only [pe, h2η]
  set Pw := mul64M m Gf Gg with hPd
  have hPQ := prod_real gF gG hQ36 hQ3 kfe kge pe'
  -- log P
  obtain ⟨hP0, hlP⟩ := log_rel (lt_of_lt_of_le (by norm_num) hQ3) (by norm_num) (by norm_num) hPQ
  obtain ⟨q1, q2⟩ := abs_le.1 hPQ
  have hQe : 1 / 2 ^ 46 * Q ≤ 1 / 2 ^ 46 * 2 ^ 36 := mul_le_mul_of_nonneg_left hQ36 (by norm_num)
  have hQe' : 1 / 2 ^ 46 * Q ≤ Q / 2 := by linarith only [hQ3]
  obtain ⟨lf, lge⟩ := logM_err m hF hP pf (by linarith only [q1, hQe', hQ3])
    (by linarith only [q2, hQe, hQ36])
  have hlQ0 : 0 ≤ Real.log Q := Real.log_nonneg (by linarith only [hQ3])
  have hlQ1 : Real.log Q ≤ 26 := by
    have := Real.log_le_log (by linarith only [hQ3]) hQ36
    rw [Real.log_pow] at this
    have := Real.log_two_lt_d9
    push_cast at *
    linarith
  have hL1 : |val (logM m W Pw) - Real.log Q| ≤ 330 / 2 ^ 52 := by
    have hlP' : |Real.log (val Pw)| ≤ 27 := by
      obtain ⟨r1, r2⟩ := abs_le.1 hlP
      rw [abs_le]; constructor <;> linarith only [r1, r2, hlQ0, hlQ1]
    have := abs_sub_le (val (logM m W Pw)) (Real.log (val Pw)) (Real.log Q)
    have hc : (9 * |Real.log (val Pw)| + 16) / 2 ^ 52 ≤ (9 * 27 + 16) / 2 ^ 52 := by
      gcongr
    linarith only [this, lge, hc, hlP]
  -- S at y = 1 - x
  obtain ⟨zf, zv⟩ := extM_spec m hx
  rw [← hXd] at zv
  have hXlo : -2 ^ 23 < X := by
    rw [hn, h18]; have : (-2 ^ 41 : ℝ) < n := by exact_mod_cast hnlo
    linarith only [this]
  have hn0 : n < 0 := by
    have hX' := hX
    rw [hn, h18] at hX'
    have : (n : ℝ) < 0 := by linarith only [hX']
    exact_mod_cast this
  obtain ⟨yf, yv⟩ := subM_exact m o1f zf (big _ (by
      rw [ov, zv, abs_le]; constructor <;> linarith only [hX, hXlo]))
    (by rw [ov, zv, hn]
        have := onGrid_of_int (2 ^ 18 - n) (-18) (by rw [abs_lt]; constructor <;> omega)
          (by norm_num)
        convert this using 1; push_cast; rw [h18]; ring)
  rw [ov, zv] at yv
  obtain ⟨sf, se⟩ := stir_err m hF hP yf (by rw [yv]; linarith only [hX])
    (by rw [yv]; linarith only [hXlo])
  rw [yv] at se
  have hG100 : 100 ≤ Real.log (Real.Gamma (1 - X)) :=
    le_trans (by linarith only [hX]) (logGamma_ge (by linarith only [hX]))
  have hGsq := logGamma_le (y := 1 - X) (by linarith only [hX])
  -- the identity
  have hg1 : 0 < Real.Gamma (1 - X) := Real.Gamma_pos_of_pos (by linarith only [hX])
  have hid : lgam X = Real.log Q - Real.log (Real.Gamma (1 - X)) := by
    have hr := Real.Gamma_mul_Gamma_one_sub X
    have habs : |Real.Gamma X| * Real.Gamma (1 - X) = Q := by
      rw [← abs_of_pos hg1, ← abs_mul, hr, abs_div, abs_of_pos Real.pi_pos, hsin, hQr]
    have hgX : |Real.Gamma X| = Q / Real.Gamma (1 - X) := by
      rw [← habs]; field_simp
    unfold lgam
    rw [hgX, Real.log_div (by linarith only [hQ3]) hg1.ne']
  -- the subtraction
  set L1 := logM m W Pw with hL1d
  set S := stirM m W (sub64M m (f64w wLOne) (extM m x)) with hSd
  have h2 : (1 - X) ^ 2 ≤ 2 ^ 46 + 2 ^ 24 + 1 := by
    have := pow_le_pow_left₀ (by linarith only [hX] : (0 : ℝ) ≤ 1 - X)
      (show 1 - X ≤ 2 ^ 23 + 1 by linarith only [hXlo]) 2
    norm_num at this ⊢; linarith only [this]
  have hGb := hGsq.trans h2
  have hSG : |val S| ≤ 2 ^ 47 := by
    have h3 : 16 / 2 ^ 52 * Real.log (Real.Gamma (1 - X)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hGb (show (0 : ℝ) ≤ 16 / 2 ^ 52 by norm_num)
      linarith only [this]
    obtain ⟨t1, t2⟩ := abs_le.1 se
    rw [abs_le]; constructor <;> linarith only [t1, t2, h3, hGb, hG100]
  have hLS : |val L1 - val S| ≤ 2 ^ (1023 : ℤ) := by
    have : |val L1 - val S| ≤ |val L1| + |val S| := abs_sub _ _
    have hL1b : |val L1| ≤ 27 := by
      obtain ⟨r1, r2⟩ := abs_le.1 hL1
      rw [abs_le]; constructor <;> linarith only [r1, r2, hlQ0, hlQ1]
    have : (27 : ℝ) + 2 ^ 47 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith
  obtain ⟨of', oe⟩ := subM_err m lf sf hLS
  rw [h2u] at oe
  have hR : reflM m W TW (extM m x) = sub64M m L1 S := rfl
  rw [hR]
  refine ⟨of', refl_real hlQ1 hG100 hid hL1 se (by linarith only [oe, h2η]), ?_⟩
  refine ⟨?_, by rw [hid]; linarith only [hlQ1, hG100]⟩
  rw [hid, abs_le]
  constructor <;> linarith only [hlQ0, hlQ1, hGb, hG100]

/-- **The reflection path**: within `2^-47·|log |Γ(x)||` of `log |Γ(x)|`, for `x < -42.5`. -/
theorem refl_err (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7)
    {TW : TgWords} {cs : List ℚ} {E : ℚ} (hQ : PolyOK TW cs E) {x : Binary32}
    (hx : F32.Fin32 x) (hX : F32.val x < -85 / 2) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    Fin64 (reflM m W TW (extM m x)) ∧
      |val (reflM m W TW (extM m x)) - lgam (F32.val x)| ≤ 32 / 2 ^ 52 * |lgam (F32.val x)| ∧
      |lgam (F32.val x)| ≤ 2 ^ 47 :=
  let ⟨a, b, c, _⟩ := refl_err' m hF hP hQ hx hX hreg
  ⟨a, b, c⟩

end Mathri.Lgamma
