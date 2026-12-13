/-
The general case of `atan2f` in a rounding mode `m` (`Mathri.Atan2.a2fGenM`) on finite `x ≠ 0`,
`y ≠ 0`: the word of a binary32 within an ulp of `F` (`a2fGenM_cases`), `F = atan(|y|/|x|)` for
`x > 0` and `π - atan(|y|/|x|)` for `x < 0`.

`a = min(|x|, |y|)` and `b = max(|x|, |y|)` are exact, and `q0`, their quotient rounded in `m`, is
within `2^-52` of `Q = a/b`, relatively: `Q ≥ 2^-277` is far from the subnormals. Then

* the tiny branch (`x > 0`, `|y| ≤ |x|`, `q0 < 2^-12`): `Q < 2^-12`, where `Q - atan Q ≤ Q³/3` is
  below `0.7·2^-25·Q`; the binary64 below `q0` is within `2^-25` of `atan Q`;
* the clamp (`q0 < 2^-60`, never with `x > 0 ≥ |y| ≤ |x|`): `K = 0` and `r` is `π/2` or `π`
  exactly, within `2^-59` of `F`;
* otherwise `r` is the core or `π/2`, `π` less or plus it (`Mathri.Atan.outM_sub`, `outM_add`),
  within `2^-30` of `F`; for the core alone `Q ≥ 2^-13`.

Rounded on the words, a binary64 within `2^-25` of `F` is within an ulp (`F32.rndWF_faithful`).
-/
module

public import Mathri.Atan2.F32.AnyMode.Fn
public import Mathri.Atan2.F32.Kernel
import Mathri.Atan.F32.AnyMode.Kernel
import Mathri.F32.RndW
import Mathri.Atan.F32.AnyMode.Core
import Mathri.Atan2.F32.Tiny
import Mathri.F64.Err
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Atan2

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.F32 (wordOf)
open Mathri.Atan (AtWords AtInst atKM atKM_zero outKM outM_sub outM_add ofWM ofWM_spec wOne wPI2
  wPI wOne_spec wPI2_spec wPI_spec sign_nonneg sign_nonpos pos_ge big1023)

set_option maxRecDepth 20000

private theorem w2m12_spec : Fin64 (f64w w2m12) ∧ val (f64w w2m12) = 1 / 2 ^ 12 := by
  obtain ⟨f, v⟩ := of_decodes (w := w2m12) (q := 1 / 4096) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-! ## Real bounds -/

/-- On `[0, 2^-12]`, `atan a ≤ a ≤ atan a + 0.7·2^-25·a`. -/
private theorem tiny_atan_le {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 1 / 2 ^ 12) :
    Real.arctan a ≤ a ∧ a - Real.arctan a ≤ 7 / 10 / 2 ^ 25 * a := by
  refine ⟨Real.arctan_le_self h0, ?_⟩
  have ha1 : |a| < 1 := by rw [abs_of_nonneg h0]; linarith only [h]
  have hs := Mathri.Real.atan_series_err ha1 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs
  rw [abs_of_nonneg h0] at hs
  have ht : a ^ 2 ≤ 1 / 2 ^ 24 := by
    have := pow_le_pow_left₀ h0 h 2; norm_num at this ⊢; linarith only [this]
  have ht0 : 0 ≤ a ^ 2 := sq_nonneg a
  have h3 : a ^ 3 ≤ a * (1 / 2 ^ 24) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ht h0
  have h5 : a * (a ^ 2) ^ 2 / (1 - a ^ 2) ≤ a * (1 / 2 ^ 47) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [div_le_iff₀ (by linarith only [ht])]
    have : (a ^ 2) ^ 2 ≤ (1 / 2 ^ 24) ^ 2 := pow_le_pow_left₀ ht0 ht 2
    have h' : (1 / 2 ^ 47 : ℝ) * (1 - 1 / 2 ^ 24) ≤ 1 / 2 ^ 47 * (1 - a ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht]) (by norm_num)
    norm_num at this h' ⊢; linarith only [this, h']
  have hb := (abs_le.1 hs).1
  linarith only [hb, h3, h5, h0]

/-- `Q/2 ≤ atan Q ≤ π/4` on `[0, 1]`. -/
private theorem atan_bnds {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) :
    Q / 2 ≤ Real.arctan Q ∧ Real.arctan Q ≤ Real.pi / 4 := by
  constructor
  · refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan h0)
    have : Q ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    exact div_le_div_of_nonneg_left h0 (by positivity) (by linarith only [this])
  · rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone h1

/-- The tiny branch on real numbers: `p` the binary64 below `q`, `q` within `2^-52` of `Q`. -/
private theorem tiny_real {Q q p : ℝ} (hQ0 : 0 < Q) (hQ : Q < 1 / 2 ^ 12)
    (hq : |q - Q| ≤ Q / 2 ^ 52) (hp1 : q * (1 - 1 / 2 ^ 52) ≤ p) (hp2 : p ≤ q * (1 - 1 / 2 ^ 53)) :
    |p - Real.arctan Q| ≤ 2 ^ (-25 : ℤ) * |Real.arctan Q| := by
  obtain ⟨hA1, hA2⟩ := tiny_atan_le hQ0.le hQ.le
  have hA0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 hQ0.le
  rw [abs_of_nonneg hA0, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
  have hqa := abs_le.1 hq
  rw [abs_le]; constructor <;> nlinarith only [hqa.1, hqa.2, hp1, hp2, hA1, hA2, hQ0]

/-- The core alone for `Q ≥ 2^-13`: within `2^-30` of `atan Q`. -/
private theorem core_rel {K Q : ℝ} (hQ : 1 / 2 ^ 13 ≤ Q) (hQ1 : Q ≤ 1)
    (hK : |K - Real.arctan Q| ≤ Q / 2 ^ 45 + 1 / 2 ^ 47) :
    |K - Real.arctan Q| ≤ Real.arctan Q / 2 ^ 30 := by
  obtain ⟨hA, -⟩ := atan_bnds (le_trans (by norm_num) hQ) hQ1
  linarith only [hK, hA, hQ]

/-- A binary64 within `2^-30·F` of `F ∈ [0, 4]`, rounded on the words: within an ulp of `F`. -/
private theorem rndW_close {r : Binary64} {F : ℝ} (hr : Fin64 r) (hF0 : 0 ≤ F) (hF4 : F ≤ 4)
    (hb : |val r - F| ≤ F / 2 ^ 30) :
    F32.Fin32 (F32.rndWF r) ∧ |F32.val (F32.rndWF r) - F| ≤ F32.ulp F := by
  have hra := abs_le_of_sub hb
  rw [abs_of_nonneg hF0] at hra
  refine F32.rndWF_faithful hr ?_ ?_
  · rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]; linarith only [hra, hF4]
  · rw [abs_of_nonneg hF0, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    linarith only [hb, hF0]

/-! ## Rounding in a mode against powers of two -/

private theorem onGrid_pow (k : ℕ) (hk : k ≤ 1000) : OnGrid (1 / (2 : ℝ) ^ k) :=
  ⟨1, -(k : ℤ), by rw [zpow_neg, zpow_natCast]; ring, by norm_num, by omega⟩

private theorem rm_ge_pow (m : Mode) {Q : ℝ} (k : ℕ) (hk : k ≤ 1000) (h : 1 / 2 ^ k ≤ Q) :
    1 / (2 : ℝ) ^ k ≤ Model.roundAt fmt Q m :=
  calc 1 / (2 : ℝ) ^ k = Model.roundAt fmt (1 / 2 ^ k) m :=
        (roundAtM_of_onGrid m (onGrid_pow k hk)).symm
    _ ≤ Model.roundAt fmt Q m := Model.roundAt_mono fmt h m

/-! ## The quotient -/

/-- The quotient of positive binary32 values `a ≤ b` in the mode `m`: finite, the rounding of
`Q = a/b`, within `2^-52·Q` of it, in `[0, 1]`, and `Q ∈ [2^-277, 1]`. -/
private theorem quotM_spec (m : Mode) {a b : Binary64} (haf : Fin64 a) (hbf : Fin64 b)
    (hag : F32.OnGrid (val a)) (ha0 : 0 < val a) (hb1 : val b < 2 ^ (128 : ℤ))
    (hab : val a ≤ val b) :
    Fin64 (div64M m a b) ∧ val (div64M m a b) = Model.roundAt fmt (val a / val b) m ∧
      |val (div64M m a b) - val a / val b| ≤ val a / val b / 2 ^ 52 ∧
      0 ≤ val (div64M m a b) ∧ val (div64M m a b) ≤ 1 ∧
      1 / 2 ^ 277 ≤ val a / val b ∧ val a / val b ≤ 1 := by
  have hb0 : 0 < val b := lt_of_lt_of_le ha0 hab
  obtain ⟨-, -, -, -, hQlo, hQ1⟩ := quot_spec haf hbf hag ha0 hb0 hb1 hab
  have hQ0 : 0 < val a / val b := div_pos ha0 hb0
  have hr : |val a / val b| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_pos hQ0, big1023]; linarith only [hQ1, show (1 : ℝ) ≤ 2 ^ 1023 by norm_num]
  obtain ⟨hf, hv⟩ := divM_spec m haf hbf hb0.ne' hr
  have he := roundAtM_relErr m (z := val a / val b) (by
    rw [abs_of_pos hQ0]; refine le_trans ?_ hQlo; norm_num)
  have g1 : OnGrid (1 : ℝ) := ⟨1, 0, by simp, by norm_num, by norm_num⟩
  obtain ⟨l, h⟩ := roundAtM_between m onGrid_zero g1 hQ0.le hQ1
  refine ⟨hf, hv, ?_, by rw [hv]; exact l, by rw [hv]; exact h, hQlo, hQ1⟩
  rw [hv]
  refine he.trans (le_of_eq ?_)
  rw [abs_of_pos hQ0]; norm_num; ring

/-! ## The clamp -/

/-- `C ∓ K` with `K = 0` and `Q < 2^-60`, in the mode `m`, against `c₀ ∓ atan Q`. -/
private theorem clampM (m : Mode) {C k : Binary64} {c0 Q : ℝ} (hCf : Fin64 C)
    (hC : |val C - c0| ≤ c0 / 2 ^ 54) (hc0 : Real.pi / 2 ≤ c0) (hc1 : c0 ≤ Real.pi)
    (hkf : Fin64 k) (hk : val k = 0) (hQ0 : 0 ≤ Q) (hQ : Q < 1 / 2 ^ 60) :
    (Fin64 (sub64M m C k) ∧
      |val (sub64M m C k) - (c0 - Real.arctan Q)| ≤ (c0 - Real.arctan Q) / 2 ^ 30) ∧
    (Fin64 (add64M m C k) ∧
      |val (add64M m C k) - (c0 + Real.arctan Q)| ≤ (c0 + Real.arctan Q) / 2 ^ 30) := by
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  have hA0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 hQ0
  have hA1 : Real.arctan Q ≤ Q := Real.arctan_le_self hQ0
  have hCa := abs_le.1 hC
  have hCb : |val C| ≤ 8 := by rw [abs_le]; constructor <;> linarith only [hCa, hc0, hc1, hp3, hp4]
  have hg := onGrid_val hCf
  have h8 : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨sf, sv⟩ := subM_spec m hCf hkf (by rw [hk, sub_zero]; linarith only [hCb, h8])
  obtain ⟨af, av⟩ := addM_spec m hCf hkf (by rw [hk, add_zero]; linarith only [hCb, h8])
  rw [hk, sub_zero, roundAtM_of_onGrid m hg] at sv
  rw [hk, add_zero, roundAtM_of_onGrid m hg] at av
  refine ⟨⟨sf, ?_⟩, ⟨af, ?_⟩⟩
  · rw [sv, abs_le]; constructor <;> linarith only [hCa, hc0, hp3, hA0, hA1, hQ]
  · rw [av, abs_le]; constructor <;> linarith only [hCa, hc0, hp3, hA0, hA1, hQ]

/-! ## The general case on `a ≤ b` -/

/-- **The general case in the mode `m`, on `0 < a ≤ b`**: the word of a binary32 within an ulp of
`G = a2fG xpos inv (a/b)`. -/
private theorem a2fBodyM_cases (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ}
    (hI : AtInst W c1 c2 c3 d) {a b : Binary64} (haf : Fin64 a) (hbf : Fin64 b)
    (hag : F32.OnGrid (val a)) (ha0 : 0 < val a) (hb1 : val b < 2 ^ (128 : ℤ))
    (hab : val a ≤ val b) (xpos inv : Bool) :
    ∃ z : Binary32, F32.Fin32 z ∧
      |F32.val z - a2fG xpos inv (val a / val b)| ≤ F32.ulp (a2fG xpos inv (val a / val b)) ∧
      a2fBodyM m W a b xpos inv = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) := by
  obtain ⟨hqf, hqv, hqe, hq0, hq1, hQlo, hQ1⟩ := quotM_spec m haf hbf hag ha0 hb1 hab
  unfold a2fBodyM
  set Q := val a / val b with hQd
  set q0 := div64M m a b with hq0d
  have hQ0 : 0 < Q := lt_of_lt_of_le (by norm_num) hQlo
  obtain ⟨f12, v12⟩ := w2m12_spec
  obtain ⟨f60, v60⟩ := w2m60_spec
  obtain ⟨fOne, vOne⟩ := wOne_spec
  have hone : decide (f64w wOne < f64w w2m12) = false := by
    rw [decide_eq_false_iff_not, lt_iff fOne f12, vOne, v12]; norm_num
  by_cases ht : xpos = true ∧ inv = false ∧ val q0 < 1 / 2 ^ 12
  · -- the tiny branch
    obtain ⟨hx, hi, hlt⟩ := ht
    subst hx hi
    have hdec : decide (q0 < f64w w2m12) = true := by
      rw [decide_eq_true_iff, lt_iff hqf f12, v12]; exact hlt
    simp only [ite_true, Bool.false_eq_true, ite_false, hdec]
    have hQ12 : Q < 1 / 2 ^ 12 := by
      by_contra hc; push Not at hc
      have := rm_ge_pow m 12 (by norm_num) hc
      rw [← hqv] at this; linarith only [this, hlt]
    have hqlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ val q0 := by
      have := rm_ge_pow m 277 (by norm_num) hQlo
      rw [← hqv] at this; exact le_trans (by norm_num) this
    have hw : 1 ≤ ExecFloat.Binary.toNatBits q0 := by
      have := (word_pos hqf (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hqlo)).2.1
      omega
    rw [pred_word hw]
    obtain ⟨hpf, hp1, hp2⟩ := pred_spec hqf hqlo
    have hpb := tiny_real hQ0 hQ12 hqe hp1 hp2
    have hpa : |val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q0 - 1) : Binary64)| ≤
        16777215 * 2 ^ (104 : ℤ) := by
      have : 0 ≤ val q0 * (1 - 1 / 2 ^ 52) := mul_nonneg hq0 (by norm_num)
      rw [abs_of_nonneg (by linarith only [this, hp1]),
        show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]
      have : val q0 * (1 - 1 / 2 ^ 53) ≤ 1 := by nlinarith only [hq0, hq1]
      linarith only [hp2, this]
    obtain ⟨zf, ze⟩ := F32.rndWF_faithful hpf hpa hpb
    exact ⟨_, zf, by simpa only [a2fG, ite_true, Bool.false_eq_true, ite_false] using ze, rfl⟩
  · -- not tiny
    have hdec : decide ((if xpos then (if inv then f64w wOne else q0) else f64w wOne) <
        f64w w2m12) = false := by
      cases xpos <;> cases inv <;> simp only [ite_true, Bool.false_eq_true, ite_false, hone]
      rw [decide_eq_false_iff_not, lt_iff hqf f12, v12]
      exact fun h => ht ⟨rfl, rfl, h⟩
    simp only [hdec, Bool.false_eq_true, ite_false]
    have hp3 := Real.pi_gt_three
    have hp4 := Real.pi_lt_four
    obtain ⟨hA0', hA1'⟩ := atan_bnds hQ0.le hQ1
    have hA0 : 0 ≤ Real.arctan Q := le_trans (by linarith only [hQ0]) hA0'
    obtain ⟨fP2, vP2⟩ := wPI2_spec
    obtain ⟨fP, vP⟩ := wPI_spec
    suffices hr : Fin64 (a2fRM m W xpos inv (if decide (q0 < f64w w2m60) then f64w 0 else q0)) ∧
        |val (a2fRM m W xpos inv (if decide (q0 < f64w w2m60) then f64w 0 else q0)) -
          a2fG xpos inv Q| ≤ a2fG xpos inv Q / 2 ^ 30 by
      have hG : 0 ≤ a2fG xpos inv Q ∧ a2fG xpos inv Q ≤ 4 := by
        unfold a2fG
        split_ifs <;> constructor <;> linarith only [hA0, hA1', hp3, hp4]
      obtain ⟨zf, ze⟩ := rndW_close hr.1 hG.1 hG.2 hr.2
      exact ⟨_, zf, ze, rfl⟩
    by_cases hc : val q0 < 1 / 2 ^ 60
    · -- the clamp
      have hcd : decide (q0 < f64w w2m60) = true := by
        rw [decide_eq_true_iff, lt_iff hqf f60, v60]; exact hc
      simp only [hcd, ite_true]
      have hQ60 : Q < 1 / 2 ^ 60 := by
        by_contra h; push Not at h
        have := rm_ge_pow m 60 (by norm_num) h
        rw [← hqv] at this; linarith only [this, hc]
      obtain ⟨zf, zv⟩ := zero_spec
      obtain ⟨kf, kv⟩ := atKM_zero m hI zf zv
      have c2 := clampM m fP2 vP2 (le_refl _) (by linarith only [hp3]) kf kv hQ0.le hQ60
      have c1 := clampM m fP vP (by linarith only [hp3]) (le_refl _) kf kv hQ0.le hQ60
      cases xpos <;> cases inv
      · simp only [a2fRM, a2fG, Bool.false_eq_true, ite_false]; exact c1.1
      · simp only [a2fRM, a2fG, Bool.false_eq_true, ite_false, ite_true]; exact c2.2
      · exfalso; exact ht ⟨rfl, rfl, lt_trans hc (by norm_num)⟩
      · simp only [a2fRM, a2fG, ite_true]; exact c2.1
    · have hcd : decide (q0 < f64w w2m60) = false := by
        rw [decide_eq_false_iff_not, lt_iff hqf f60, v60]; exact hc
      simp only [hcd, Bool.false_eq_true, ite_false]
      have hq : |val q0 - Q| ≤ Q / 2 ^ 46 + 1 / 2 ^ 99 := by
        refine hqe.trans ?_; linarith only [hQ0]
      cases xpos <;> cases inv
      · simp only [a2fRM, a2fG, Bool.false_eq_true, ite_false]
        exact outM_sub m hI hqf hq0 hq1 hQ0.le hQ1 hq fP vP (by linarith only [hp4]) rfl
          (by linarith only [hA1', hp3]) (by linarith only [hA0, hp4])
      · simp only [a2fRM, a2fG, Bool.false_eq_true, ite_false, ite_true]
        exact outM_add m hI hqf hq0 hq1 hQ0.le hQ1 hq fP2 vP2 (by linarith only [hp4]) rfl
          (by linarith only [hA0, hp3]) (by linarith only [hA1', hp4])
      · simp only [a2fRM, a2fG, Bool.false_eq_true, ite_false, ite_true]
        have h12 : 1 / 2 ^ 12 ≤ val q0 := by
          by_contra h; push Not at h; exact ht ⟨rfl, rfl, h⟩
        have hQ13 : 1 / 2 ^ 13 ≤ Q := by
          have := (abs_le.1 hqe).2; linarith only [this, h12, hQ1]
        obtain ⟨kf, hK⟩ := outKM m hI hqf hq0 hq1 hQ0.le hq
        exact ⟨kf, core_rel hQ13 hQ1 hK⟩
      · simp only [a2fRM, a2fG, ite_true]
        exact outM_sub m hI hqf hq0 hq1 hQ0.le hQ1 hq fP2 vP2 (by linarith only [hp4]) rfl
          (by linarith only [hA1', hp3]) (by linarith only [hA0, hp4])

/-! ## On the words of `x`, `y` -/

/-- **The general case of `atan2f` in the mode `m`** on finite `x ≠ 0`, `y ≠ 0`: the word of a
binary32 within an ulp of `a2fF y x`. -/
theorem a2fGenM_cases (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hx0 : F32.val x ≠ 0)
    (hy0 : F32.val y ≠ 0) :
    ∃ z : Binary32, F32.Fin32 z ∧
      |F32.val z - a2fF (F32.val y) (F32.val x)| ≤ F32.ulp (a2fF (F32.val y) (F32.val x)) ∧
      a2fGenM m W (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) := by
  set ax := wordOf x &&& 0x7fffffff#32 with hax
  set ay := wordOf y &&& 0x7fffffff#32 with hay
  set inv := decide (ax.toNat < ay.toNat) with hinv
  set xpos := decide ((wordOf x).toNat < (0x80000000#32).toNat) with hxp
  obtain ⟨fX, vX, gX⟩ := ofWM_spec m hx
  obtain ⟨fY, vY, gY⟩ := ofWM_spec m hy
  have hX := abs_pos.2 hx0
  have hY := abs_pos.2 hy0
  have hX1 := F32.abs_val_lt x hx
  have hY1 := F32.abs_val_lt y hy
  have hxpos : xpos = true ↔ 0 < F32.val x := by
    rw [hxp, decide_eq_true_iff]; constructor
    · intro h; exact lt_of_le_of_ne (sign_nonneg h) (Ne.symm hx0)
    · intro h; by_contra hc; have := sign_nonpos hc; linarith only [this, h]
  have hwx : ax.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    Mathri.F32.word_abs_toNat _ (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hwy : ay.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31 :=
    Mathri.F32.word_abs_toNat _ (ExecFloat.Binary.toModel y).toNatBits_lt_two_pow
  set A := ofWM m (if inv then ax else ay) with hA
  set B := ofWM m (if inv then ay else ax) with hB
  have hfacts : Fin64 A ∧ Fin64 B ∧ F32.OnGrid (val A) ∧
      val A = (if inv then |F32.val x| else |F32.val y|) ∧
      val B = (if inv then |F32.val y| else |F32.val x|) ∧ val A ≤ val B := by
    cases hi : inv
    · have hle : ExecFloat.Binary.toNatBits y % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
        have : ¬ ax.toNat < ay.toNat := by simpa [hinv] using hi
        omega
      simp only [hA, hB, hi, Bool.false_eq_true, ite_false]
      exact ⟨fY, fX, gY, vY, vX, by rw [vY, vX]; exact abs_mono32 hy hx hle⟩
    · have hle : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 := by
        have : ax.toNat < ay.toNat := by simpa [hinv] using hi
        omega
      simp only [hA, hB, hi, ite_true]
      exact ⟨fX, fY, gX, vX, vY, by rw [vX, vY]; exact abs_mono32 hx hy hle⟩
  obtain ⟨fA, fB, gA, vA, vB, hAB⟩ := hfacts
  have hA0 : 0 < val A := by rw [vA]; split_ifs <;> assumption
  have hB1 : val B < 2 ^ (128 : ℤ) := by rw [vB]; split_ifs <;> assumption
  have hG := a2fG_eq hx0 hy0 xpos inv hxpos
  rw [← vA, ← vB] at hG
  obtain ⟨z, zf, ze, hz⟩ := a2fBodyM_cases m hI fA fB gA hA0 hB1 hAB xpos inv
  rw [hG] at ze
  exact ⟨z, zf, ze, hz⟩

end Mathri.Atan2
