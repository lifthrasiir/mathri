/-
The correctly rounded binary64 `tan`: NaN for NaN and infinities, `x` itself below `2^-27`
(`roundAt_tan_tiny64`), else a fast path, and the accurate path (`accCallT`) when the fast path's
result is not finite (its test failed). It meets `TanSpec64CR`.

The fast path is the faithful `tan`'s (`Mathri.Tan.tanFn`: the `sin` family's reductions, the pair
kernel at `k` and `k + 64`, their quotient `q + ql` within `2^-61·|tan x|`) with Ziv's test at
`2^-60` in place of the final rounding (`tanKerZ`). As for `cos`, the program is generic in the
fast path, so that `mathri_tan_cr_acc` has none.
-/
module

public import Mathri.Tan.F64.TableRot
public import Mathri.Tan.F64.Fn
public import Mathri.Tan.F64.CR.LinAcc
import Mathri.Sin.F64.CR.Fn
public import Mathri.Cos.F64.CR.Fn
import Mathri.Cos.F64.Lower

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Tiny inputs -/

/-- `roundAt y = x` for a grid point `0 < |x| < 2^-27` and `y` within `|x|³/2` of it. -/
private theorem roundAt_near_tiny64 {x y : ℝ} (hg : OnGrid x) (hx0 : x ≠ 0) (hx : |x| < 1 / 2 ^ 27)
    (hy : |y - x| ≤ |x| ^ 3 / 2) : Model.roundAt fmt y = x := by
  obtain ⟨E, hE1, hE2⟩ := exists_binade hx0
  have hax : 0 < |x| := abs_pos.2 hx0
  -- `RN(y)` is within `|x|³` of `x`
  have hd : |Model.roundAt fmt y - x| ≤ |x| ^ 3 := by
    have hr := round_nearest hg y
    have e : Model.roundAt fmt y - x = (Model.roundAt fmt y - y) + (y - x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm x] at hr
    linarith
  have hx2 : |x| ^ 2 < 1 / 2 ^ 54 := by
    have : |x| ^ 2 < (1 / 2 ^ 27) ^ 2 := pow_lt_pow_left₀ hx (abs_nonneg _) (by norm_num)
    linarith [show ((1 : ℝ) / 2 ^ 27) ^ 2 = 1 / 2 ^ 54 by norm_num]
  have hgE : (0 : ℝ) < 2 ^ E := by positivity
  have hE52 : (2 : ℝ) ^ (E - 52) = 2 ^ E / 2 ^ 52 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have hE1' : (2 : ℝ) ^ (E + 1) = 2 * 2 ^ E := by rw [zpow_add_one₀ (by norm_num)]; ring
  have h3 : |x| ^ 3 = |x| * |x| ^ 2 := by ring
  rcases eq_or_lt_of_le hE1 with heq | hgt
  · -- `|x| = 2^E`: the spacing below is `2^(E-53)`
    have hsmall : |x| ^ 3 < 2 ^ (E - 1 - 52) := by
      rw [show E - 1 - 52 = E - 53 by ring, zpow_sub₀ (by norm_num), heq, h3]
      have : |x| * |x| ^ 2 < |x| * (1 / 2 ^ 54) := mul_lt_mul_of_pos_left hx2 hax
      have e : |x| / (2 : ℝ) ^ (53 : ℤ) = |x| * (1 / 2 ^ 54) * 2 := by
        rw [show ((2 : ℝ) ^ (53 : ℤ)) = 2 ^ 53 by norm_num]; ring
      rw [e]; linarith
    have hE1m : (2 : ℝ) ^ (E - 1) = 2 ^ E / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
    apply grid_eq_of_close64 (onGrid_roundAt _) hg (E - 1)
    · have := abs_sub_abs_le_abs_sub x (Model.roundAt fmt y)
      rw [abs_sub_comm] at this
      have : (2 : ℝ) ^ (E - 1 - 52) ≤ 2 ^ E / 2 := by
        rw [← hE1m]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [hE1m]; linarith
    · rw [hE1m]; linarith
    · linarith
  · -- `|x| > 2^E`: then `|x| ≥ 2^E + 2^(E-52)` and `RN(y)` stays in the binade
    have hsmall : |x| ^ 3 < 2 ^ (E - 52) := by
      rw [hE52, h3]
      rw [hE1'] at hE2
      have : |x| * |x| ^ 2 < (2 * 2 ^ E) * (1 / 2 ^ 54) :=
        mul_lt_mul'' hE2 hx2 (abs_nonneg _) (by positivity)
      have e : (2 * (2 : ℝ) ^ E) * (1 / 2 ^ 54) ≤ 2 ^ E / 2 ^ 52 := by
        rw [div_eq_mul_one_div (2 ^ E)]; nlinarith
      linarith
    have hstep : (2 : ℝ) ^ E + 2 ^ (E - 52) ≤ |x| := by
      obtain ⟨n, hn⟩ := exists_int_of_le hg E hE1
      have hp : (0 : ℝ) < 2 ^ (E - 52) := by positivity
      have hE : (2 : ℝ) ^ E = (2 ^ 52 : ℤ) * 2 ^ (E - 52) := by
        rw [zpow_sub₀ (by norm_num)]; push_cast; field_simp; norm_num
      rw [hn, abs_mul, abs_of_pos hp] at hgt ⊢
      rw [hE] at hgt ⊢
      have hlt : ((2 ^ 52 : ℤ) : ℝ) < |(n : ℝ)| := lt_of_mul_lt_mul_right hgt hp.le
      have hlt' : (2 ^ 52 : ℤ) < |n| := by rw [← Int.cast_abs] at hlt; exact_mod_cast hlt
      have hle : ((2 ^ 52 + 1 : ℤ) : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast hlt'
      push_cast at hle ⊢
      nlinarith
    apply grid_eq_of_close64 (onGrid_roundAt _) hg E
    · have := abs_sub_abs_le_abs_sub x (Model.roundAt fmt y)
      rw [abs_sub_comm] at this
      linarith
    · exact hE1
    · linarith

/-- **Tiny inputs**: `RN(tan x) = x` for a grid point `0 < |x| < 2^-27`. -/
theorem roundAt_tan_tiny64 {x : ℝ} (hg : OnGrid x) (hx0 : x ≠ 0) (hx : |x| < 1 / 2 ^ 27) :
    Model.roundAt fmt (Real.tan x) = x := by
  refine roundAt_near_tiny64 hg hx0 hx ?_
  have := (tan_sub_le (hx.le.trans (by norm_num))).1
  have h3 := pow_nonneg (abs_nonneg x) 3
  linarith

/-! ## Ziv's test -/

/-- `5·2^-65 = 80·2^-69`, the test width of `tan_in` with FMA. -/
def wE80 : ℕ := 0x3c04000000000000

theorem wE80_val :
    Fin64 (ExecFloat.Binary.ofNatBits wE80 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wE80 : Binary64) = ((5 / 2 ^ 65 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

/-- `3·2^-69`, Ziv's test width with FMA. -/
def wE3 : ℕ := 0x3bb8000000000000

theorem wE3_val :
    Fin64 (ExecFloat.Binary.ofNatBits wE3 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wE3 : Binary64) = ((3 / 2 ^ 69 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

/-- `7·2^-65 = 112·2^-69`, Ziv's test width without FMA. -/
def wE112 : ℕ := 0x3c0c000000000000

theorem wE112_val :
    Fin64 (ExecFloat.Binary.ofNatBits wE112 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wE112 : Binary64) = ((7 / 2 ^ 65 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

/-! ## The kernel with its test -/

/-- Ziv's test on `q + ql` with width word `wE` (`Mathri.Sin.zivG`). -/
abbrev tanZivG (wE : ℕ) (q ql : Binary64) : Binary64 := zivG wE q ql

/-- Ziv's test on `q + ql` for FMA (`wE3 = 3·2^-69`). -/
def tanZiv (q ql : Binary64) : Binary64 := tanZivG wE3 q ql

/-- The quotient kernel with Ziv's test. -/
def tanKerZ (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 :=
  tanZiv (tanPair kp i rh rl).1 (tanPair kp i rh rl).2

/-- `2^-84` is a `t` the kernels take wherever `|sin x|` and `|cos x|` are at least `2^-61`. -/
theorem sc_of_lower {x : ℝ} (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    1 / 2 ^ 84 ≤ 1 / 2 ^ 22 * (|Real.sin x| * |Real.cos x|) := by
  have h : 1 ≤ |Real.sin x| + |Real.cos x| := by
    have h1 := Real.sin_sq_add_cos_sq x
    rw [← sq_abs (Real.sin x), ← sq_abs (Real.cos x)] at h1
    have h2 := mul_nonneg (abs_nonneg (Real.sin x)) (abs_nonneg (Real.cos x))
    by_contra hc
    push Not at hc
    have h3 := mul_self_lt_mul_self (add_nonneg (abs_nonneg (Real.sin x)) (abs_nonneg (Real.cos x))) hc
    linarith only [h1, h2, h3]
  rcases le_total |Real.cos x| (1 / 2) with hc | hc
  · have := mul_le_mul (show 1 / 2 ≤ |Real.sin x| by linarith only [h, hc]) hC (by norm_num) (abs_nonneg _)
    linarith only [this]
  · have := mul_le_mul hS hc (by norm_num) (abs_nonneg _)
    linarith only [this]

/-- **A correctly rounded `tan` kernel's promise**: on a reduction with `|rl| ≤ 2^-51·|rh| + t`, within
`2^-102·|r| + 2^-51·t`, for a `t` up to `2^-22·|sin x·cos x|`, a non-finite value (the test failed) or
`RN(tan x)`. -/
def TanKerCROK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x t : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → 0 ≤ t → t ≤ 1 / 2 ^ 76 →
    t ≤ 1 / 2 ^ 22 * (|Real.sin x| * |Real.cos x|) → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + t →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - (x - K * Real.pi / 128)| ≤ 1 / 2 ^ 102 * |x - K * Real.pi / 128| + 1 / 2 ^ 51 * t →
    1 / 2 ^ 61 ≤ |Real.sin x| → 1 / 2 ^ 61 ≤ |Real.cos x| →
    ¬ Fin64 (ker i rh rl) ∨ (Fin64 (ker i rh rl) ∧ val (ker i rh rl) = Model.roundAt fmt (Real.tan x))

/-- The promise at `t = 2^-84`, which a reduction with no larger absolute error meets on every input. -/
theorem TanKerCROK.of_abs {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : TanKerCROK ker)
    {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256)
    (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 84) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      1 / 2 ^ 102 * |x - K * Real.pi / 128| + 1 / 2 ^ 135)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    ¬ Fin64 (ker i rh rl) ∨ (Fin64 (ker i rh rl) ∧ val (ker i rh rl) = Model.roundAt fmt (Real.tan x)) :=
  hk hi frh frl hh (by norm_num) (by norm_num) (sc_of_lower hS hC) hl hrh0 hr
    (hred.trans (add_le_add le_rfl (by norm_num))) hS hC

set_option maxRecDepth 10000 in
/-- **Ziv's test on a quotient within `K·|tan x|`** with width `wE` is correctly rounded or not finite. -/
theorem tanZivG_ok {wE : ℕ} {h l : Binary64} {x K e : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (fE : Fin64 (ExecFloat.Binary.ofNatBits wE : Binary64))
    (vE : val (ExecFloat.Binary.ofNatBits wE : Binary64) = e)
    (hK0 : 0 ≤ K) (hK1 : K ≤ 1 / 2 ^ 60) (he0 : 0 < e) (he1 : e ≤ 1 / 2 ^ 58)
    (hKe : K * (1 + 1 / 2 ^ 10) + 1 / 2 ^ 48 / 2 ^ 52 + 1 / 2 ^ 100 ≤ e * (1 - 1 / 2 ^ 52))
    (hrel : |val h + val l - Real.tan x| ≤ K * |Real.tan x|)
    (hlr : |val l| ≤ 1 / 2 ^ 48 * |Real.tan x|)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    ¬ Fin64 (tanZivG wE h l) ∨ (Fin64 (tanZivG wE h l) ∧ val (tanZivG wE h l) = Model.roundAt fmt (Real.tan x)) := by
  have hT : |Real.tan x| ≤ 2 ^ 61 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
    have := Real.abs_sin_le_one x
    calc |Real.sin x| ≤ 1 := this
      _ = 2 ^ 61 * (1 / 2 ^ 61) := by norm_num
      _ ≤ 2 ^ 61 * |Real.cos x| := by gcongr
  have hTl : 1 / 2 ^ 61 ≤ |Real.tan x| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
    have := Real.abs_cos_le_one x
    nlinarith
  exact zivG_ok fh fl fE vE hK0 hK1 he0 he1 (by norm_num) (by norm_num) hKe hrel hlr hTl
    (hT.trans (by norm_num))

set_option maxRecDepth 10000 in
/-- **The quotient of the pair kernel on a tight reduction** is within `(2^-69 + 2^-96)·|tan x|`, with
`|ql| ≤ 2^-48·|tan x|`. -/
theorem tanPairT_spec {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64KerPTOK kp) {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x t : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2 ^ 76) (hts : t ≤ 1 / 2 ^ 22 * (|Real.sin x| * |Real.cos x|))
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + t) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      1 / 2 ^ 102 * |x - K * Real.pi / 128| + 1 / 2 ^ 51 * t)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    Fin64 (tanPair kp i rh rl).1 ∧ Fin64 (tanPair kp i rh rl).2 ∧
      |val (tanPair kp i rh rl).1 + val (tanPair kp i rh rl).2 - Real.tan x| ≤
        (2 * (1 / 2 ^ 70) + 1 / 2 ^ 96) * |Real.tan x| ∧
      |val (tanPair kp i rh rl).2| ≤ 1 / 2 ^ 48 * |Real.tan x| := by
  obtain ⟨fs1, fs2, es, ls⟩ := hk (X := x) (r := x - K * Real.pi / 128) hi frh frl hh ht0 ht1
    (hts.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
      (Real.abs_cos_le_one x)) (by norm_num))) hl hrh0 (by congr 1; ring) hr hred hS
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (x + Real.pi / 2)| := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨fc1, fc2, ec, lc⟩ := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128)
    (idx_add64 hi) frh frl hh ht0 ht1
    (by rw [Real.sin_add_pi_div_two]
        exact hts.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
          (Real.abs_sin_le_one x)) (by norm_num)))
    hl hrh0 (by congr 1; push_cast; ring) hr hred hS'
  rw [Real.sin_add_pi_div_two] at ec lc
  rw [Real.tan_eq_sin_div_cos]
  have w : ∀ v : ℝ, 1 / 2 ^ 19 * |v| ≤ 1 / 2 ^ 12 * |v| := fun v =>
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg v)
  exact tq_specG false (by norm_num) (by norm_num) fs1 fs2 fc1 fc2 hS (Real.abs_sin_le_one x) hC
    (Real.abs_cos_le_one x) es (ls.trans (w _)) ec (lc.trans (w _))

set_option maxRecDepth 10000 in
/-- **Ziv's test on a quotient within `(2^-69 + 2^-96)·|tan x|`** (`wE3`). -/
theorem tanZiv_ok {h l : Binary64} {x : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hrel : |val h + val l - Real.tan x| ≤ (2 * (1 / 2 ^ 70) + 1 / 2 ^ 96) * |Real.tan x|)
    (hlr : |val l| ≤ 1 / 2 ^ 48 * |Real.tan x|)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    ¬ Fin64 (tanZiv h l) ∨ (Fin64 (tanZiv h l) ∧ val (tanZiv h l) = Model.roundAt fmt (Real.tan x)) := by
  obtain ⟨fE, vE⟩ := wE3_val
  exact tanZivG_ok (e := 3 / 2 ^ 69) fh fl fE (by rw [vE]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hrel hlr hS hC

set_option maxRecDepth 10000 in
/-- **The kernel with its test is correctly rounded or not finite.** -/
theorem tanKerZ_ok {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64KerPTOK kp) : TanKerCROK (tanKerZ kp) := by
  intro i K rh rl x t hi frh frl hh ht0 ht1 hts hl hrh0 hr hred hS hC
  obtain ⟨fh, fl, hrel, hlr⟩ := tanPairT_spec hk hi frh frl hh ht0 ht1 hts hl hrh0 hr hred hS hC
  exact tanZiv_ok fh fl hrel hlr hS hC

/-! ## The fast path -/

/-- A fast path's promise: on a finite `x` with `|x| ≥ 2^-27`, a non-finite value or `RN(tan x)`. -/
def TanFastOK (F : Binary64 → Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
    ¬ Fin64 (F x) ∨ (Fin64 (F x) ∧ val (F x) = Model.roundAt fmt (Real.tan (val x)))

set_option maxRecDepth 10000 in
/-- **The fast path is correctly rounded or not finite**: the `sin` family's dispatch
(`c64FastG`) with a correctly rounded `tan` kernel. -/
private theorem tanFast_ok {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hcw : C64CWTOK cw) (hk : TanKerCROK ker) :
    TanFastOK (c64FastG cw ker) := by
  intro x hx hlo
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hS := sin_lower27 hx hlo
  have hC := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  unfold c64FastG
  rw [F64.word64_abs_toNat, c3, hux, c4]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52
  · -- Cody–Waite
    simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [e30] at hhi
    obtain ⟨K, t, hidx, frh, frl, hr, hh, ht0, ht1, hts, hl, hrh0, hred⟩ := hcw hx hlo hhi
    refine hk (K := K) ?_ frh frl hh ht0 ht1 hts hl hrh0 hr hred hS hC
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := toNatBits_lt64 (cw x).1
    omega
  -- Payne–Hanek, on `|x|`
  simp only [hc, ↓reduceIte]
  obtain ⟨hlo30, hpos, hneg⟩ := le_abs_of_word hx (T := 1053) (by norm_num) (by omega)
  rw [e30] at hlo30
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := d1PH_specT hx hlo30
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact hS
    · rw [Real.sin_neg, abs_neg]; exact hS
  have hC' : 1 / 2 ^ 61 ≤ |Real.cos (|val x|)| := by rwa [Real.cos_abs]
  have hres := hk.of_abs hidx frh frl hh hl hrh0 (x := |val x|) hr hred hS' hC'
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · simp only [hs, ↓reduceIte]
    rw [abs_of_nonneg (hpos hs)] at hres
    exact hres
  · simp only [hs, ↓reduceIte]
    have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
    rw [hn, Real.tan_neg] at hres
    have hfn : ∀ y : Binary64, Fin64 (-y) ↔ Fin64 y := fun y => by
      unfold Fin64; rw [ExecFloat.Binary.isFinite_neg]
    rcases hres with h | ⟨hf, he⟩
    · left; rwa [hfn]
    · right
      refine ⟨neg_fin hf, ?_⟩
      rw [val_neg hf, he, Model.roundAt_neg_nearest, neg_neg]

/-- Ziv's test as a program on `[ql, q]` for width word `wE`, inlined. -/
def tanZivGIR (wE : ℕ) : Exp [.f64, .f64] .f64 :=
  -- e: [e, ql, q]
  .note (.rem
      "Ziv's test: keep RN(q + (ql - e)), e = q*E, if it is RN(q + (ql + e)); else NaN.") <|
  .let_ "e" (.mul64 (v# 1) (.f64 wE))
  -- lb: [lb, e, ql, q]
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  -- ub: [ub, lb, e, ql, q]
  (.let_ "ub" (.add64 (v# 3)
      (.add64 (v# 2) (v# 1)))
    (.ite (.ult (.word (0x0#64)) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
      (.ofBits64 (.word (0x7ff8000000000000#64))) (v# 1))))

theorem tanZivGIR_eval (wE : ℕ) (q ql : Binary64) :
    (tanZivGIR wE).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ql (.cons q .nil)) =
      tanZivG wE q ql := by
  simp only [tanZivGIR, Exp.evalP, Env.get, tanZivG, zivG, decide_eq_true_eq]
  rfl

theorem tanZivGIR_eval' (wE : ℕ) (e : Env [.f64, .f64]) :
    (tanZivGIR wE).evalP (fun w => ExecFloat.Binary.ofNatBits w) e =
      tanZivG wE (e.get (.succ .zero)) (e.get .zero) := by
  cases e with
  | cons a e => cases e with
    | cons b e => cases e; exact tanZivGIR_eval wE b a

/-- Ziv's test as a program on `[ql, q]` (`wE3`), inlined. -/
def tanZivIR : Exp [.f64, .f64] .f64 := tanZivGIR wE3

theorem tanZivIR_eval' (e : Env [.f64, .f64]) :
    tanZivIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) e =
      tanZiv (e.get (.succ .zero)) (e.get .zero) :=
  tanZivGIR_eval' wE3 e

/-- The kernel with its test as a program, in the context `[rl, rh, i, …]`: shared `(sin, cos)`
pair and one-division quotient (`tanPairIR`), then Ziv's test (`wE3`). -/
def tanKerZIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .unpack (names := ["q", "ql"]) (tanPairIR ws)
    (.call (ps := [.f64, .f64]) "tan_cr_ziv" .hot tanZivIR
      (.tcons (v# 1) (.tcons (v# 0) .tnil)) (params := ["q", "ql"]))

set_option maxRecDepth 100000 in
theorem tanKerZIR_eval {ws : List (BitVec 64)} (hw : tabRot ws = true) :
    D1KerIR (tanKerZIR ws) (tanKerZ (c64FKP ws)) := by
  intro Γ i rh rl ρ
  simp only [tanKerZIR, Exp.evalP, tanPairIR_eval hw, Env.pushT, List.reverseAux]
  refine (tanZivIR_eval' _).trans ?_
  simp only [Env.get, tanKerZ]

/-! ## The program -/

/-- A fast path program on `[ax, ux, x]` computes `F`. -/
def TanFastIR (fast : Exp [.u64, .u64, .f64] .f64) (F : Binary64 → Binary64) : Prop :=
  ∀ x : Binary64, fast.evalP (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) = F x

/-- The fast path program for a kernel program: Cody–Waite below `2^30`, else Payne–Hanek. -/
def tanFastIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) :
    Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "Cody-Waite reduction below 2^30, Payne-Hanek above.") <|
  .ite (.ult (v# 0) (.word (0x41d0000000000000#64))) (d1CWIR kerIR) (d1PHIR kerIR)

theorem tanFastIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) :
    TanFastIR (tanFastIR kerIR) (c64FastG d1CWF ker) := by
  intro x
  unfold tanFastIR c64FastG
  simp only [Exp.evalP, Env.get, d1PHIR_eval hk, decide_eq_true_eq]
  rw [d1CWIR_eval hk]

/-- The whole program, for a fast path `fast` on `[ax, ux, x]` and an accurate path `acc` whose
context holds, on top, the word of `x`. -/
def tanCRIRG (fast : Exp [.u64, .u64, .f64] .f64) (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) :
    Exp [.f64] .f64 :=
  .note (.rem
      "Correctly rounded tan: fast path with a test, accurate path if it fails.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
      (.note (.rem "\nBelow 2^-27, x is tan x rounded to nearest.") <|
       .ite (.ult (v# 0) (.word (0x3e40000000000000#64)))
        (.flag .underflow (v# 2) (v# 2))
        (.note (.rem "\nThe fast path returns a non-finite value when its test fails.") <|
         .let_ "y" fast
          (.ite (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
              (.word (0x7ff0000000000000#64)))
            (v# 0)
            (.let_ "x1" (v# 2) acc))))
      (.note (.rem "\nNaN and infinities.") <|
       .flag .invalid (v# 2) (.ofBits64 (.word (0x7ff8000000000000#64))))))

/-- The function of a fast path and an accurate path. -/
def tanCRFnG (name : String) (fast : Exp [.u64, .u64, .f64] .f64)
    (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) : Fn1D :=
  ⟨name, tanCRIRG fast acc⟩

private theorem tanCRFnG_run {fast : Exp [.u64, .u64, .f64] .f64} {F : Binary64 → Binary64}
    (hf : TanFastIR fast F) (name : String) (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64)
    (x : Binary64) :
    (tanCRFnG name fast acc).run x =
      let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let ax := ux &&& 0x7fffffffffffffff#64
      if ax.toNat < (0x7ff0000000000000#64).toNat then
        if ax.toNat < (0x3e40000000000000#64).toNat then x
        else
          if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F x)) &&& 0x7fffffffffffffff#64).toNat <
              (0x7ff0000000000000#64).toNat then F x
          else acc.evalP (fun w => ExecFloat.Binary.ofNatBits w)
            (.cons ux (.cons (F x) (.cons ax (.cons ux (.cons x .nil)))))
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
  unfold tanCRFnG Fn1D.run Exp.eval tanCRIRG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hf]

set_option maxRecDepth 10000 in
/-- **The correctly rounded binary64 `tan`**, for a fast path that is correctly rounded or not
finite and an accurate path that is `RN(tan x)` on the word of `x`. -/
theorem tanCRFnG_spec {fast : Exp [.u64, .u64, .f64] .f64} {F : Binary64 → Binary64}
    (hf : TanFastIR fast F) (hF : TanFastOK F) {acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64}
    (hacc : ∀ (ρ : Env [.u64, .f64, .u64, .u64, .f64]) {x : Binary64},
      ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) → Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
        Fin64 (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) ∧
          val (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) =
            Model.roundAt fmt (Real.tan (val x)))
    (name : String) : TanSpec64CR (tanCRFnG name fast acc).run := by
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e40000000000000#64).toNat = 996 * 2 ^ 52 := rfl
  have e27 : (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    rw [tanCRFnG_run hf]
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    simp only
    rw [F64.word64_abs_toNat, c1, c2]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52
    · -- tiny: `RN(tan x) = x`
      simp only [ht, ↓reduceIte]
      refine ⟨hx, ?_⟩
      by_cases h0 : val x = 0
      · rw [h0, Real.tan_zero, Model.roundAt_zero]
      have := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
      rw [e27] at this
      exact (roundAt_tan_tiny64 (onGrid_val hx) h0 this).symm
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rw [e27] at hlo
    have hfast := hF hx hlo
    generalize F x = y at hfast ⊢
    rw [F64.word64_abs_toNat]
    by_cases hy : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 2047 * 2 ^ 52
    · simp only [hy, ↓reduceIte]
      have hyf : Fin64 y := (fin_iff_word64 y).2 (by have := toNatBits_lt64 y; omega)
      rcases hfast with h | h
      · exact absurd hyf h
      · exact h
    · simp only [hy, ↓reduceIte]
      exact hacc _ (word_cons_zero _ _) hx hlo
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    rw [tanCRFnG_run hf]
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    simp only
    rw [F64.word64_abs_toNat, c1]
    simp only [hf1, ↓reduceIte]
    decide
  · -- zeros
    rw [tanCRFnG_run hf]
    have hfw := (fin_iff_word64 x).1 hx
    have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52 := by
      by_contra hc
      have := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
      rw [h0, abs_zero] at this
      have : (0 : ℝ) < 2 ^ ((996 : ℕ) - 1023 : ℤ) := two_zpow_pos _
      linarith
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    simp only
    rw [F64.word64_abs_toNat, c1, c2]
    simp only [hf1, ht, ↓reduceIte]

set_option compiler.extract_closed false in
/-- The function, on the faithful family's table. -/
def tanCRFn (name : String) : Fn1D :=
  tanCRFnG name (tanFastIR (kerCall "tan_cr_kernel" (tanKerZIR Mathri.Sin.F64.TableData.T.ws))) (accCallT _)

/-- **The correctly rounded binary64 `tan` with its fast path** (axiom `Mathri.TMD.tan_tmd`). -/
theorem tanCRFn_spec (name : String) : TanSpec64CR (tanCRFn name).run :=
  tanCRFnG_spec (tanFastIR_eval (kerCall_eval _ (tanKerZIR_eval T_rot)))
    (tanFast_ok c64CWT_ok (tanKerZ_ok (c64FKPT_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)))
    (fun ρ _ hw hx hlo => accCallT_eval _ ρ hw hx hlo) name

/-! ## The accurate path alone -/

private theorem noFastT_ok : TanFastOK (fun _ => ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) :=
  fun _ _ => Or.inl (show ¬ Fin64 (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64)
    by decide)

set_option compiler.extract_closed false in
/-- The function with the accurate path only. -/
def tanAccFn (name : String) : Fn1D := tanCRFnG name noFastIR (accCallT _)

/-- **The correctly rounded binary64 `tan`** (accurate path only; axiom `Mathri.TMD.tan_tmd`). -/
theorem tanAccFn_spec (name : String) : TanSpec64CR (tanAccFn name).run :=
  tanCRFnG_spec (F := fun _ => ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)
    (fun _ => rfl) noFastT_ok (fun ρ _ hw hx hlo => accCallT_eval _ ρ hw hx hlo) name

end Mathri.Tan
