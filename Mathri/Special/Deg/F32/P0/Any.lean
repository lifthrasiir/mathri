/-
`mathri_{sin,cos,tan}df_p0_any` (`anyFn`): `sindf`, `cosdf` and `tandf` within an ulp in every
rounding mode, without FMA and with no axiom, which `mathri_{sin,cos,tan}df_p0` run outside
round-to-nearest. It is the reduction of `Mathri.Special.Deg.dgRed` in the caller's mode, where
`kf = r·RN(32/45) + C` may hold either neighbour of `r·32/45`: the numerator `32r - 45K` says which
(`|32r - 45K| > 22.5` moves `K` by one) and is then computed again. The value is the FMA-free kernel
of `sinf` in binary64 (`Mathri.Pi.pfValGM`), with no `-0`, rounded to binary32 on its words.
-/
module

public import Mathri.Special.Deg.F32.P0.Red
public import Mathri.Special.Deg.F32.Inst
public import Mathri.Special.Deg.Promise
public import Mathri.Pi.F32.P0.Fn
public import Mathri.Registry.Base
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.Pi.F32.Mod1.Words
import Mathri.Sin.F32.P0.AnyKer
import Mathri.Special.F32.AnyRnd

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Deg.F32.P0.Any

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Tan Mathri.Cos Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Deg Mathri.Special.Deg.F32.Inst Mathri.Sin.F32.CR.Gen

/-! ## The value -/

private theorem clean_spec {r : Binary64} (hr : Fin64 r) :
    Fin64 (pfClean r) ∧ val (pfClean r) = val r := by
  unfold pfClean
  split_ifs with h
  · have hb : ExecFloat.Binary.toNatBits r = 2 ^ 63 := by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mathri.F64.toNatBits_lt64 _)] at this
      exact this
    obtain ⟨-, e⟩ := Mathri.F64.zero_of_magword (x := r) (by rw [hb, Nat.mod_self])
    obtain ⟨f0, e0⟩ := Mathri.F64.zero_of_magword (show ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits 0 : Binary64) % 2 ^ 63 = 0 by decide)
    exact ⟨f0, by rw [e0, e]⟩
  · exact ⟨hr, rfl⟩

/-- A finite quotient rounds as any finite value. -/
private theorem rndInf_fin {q : Binary64} (hq : Fin64 q) : pfRndInf q = F32.rndWF q := by
  unfold pfRndInf
  rw [ite_eq_right]
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mathri.F64.toNatBits_lt64 _),
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
  have h2 := (Mathri.F64.fin_iff_word64 q).1 hq
  omega

/-- The bound of the value: within `6τ` of `f`, where `f` is at least `L` and `τL ≥ 2^-188`. -/
theorem val_spec (m : Mode) (fn : PiFn) {A τ L : ℝ} {K : ℤ} {i : BitVec 32} (τ0 : 1 / 2 ^ 46 ≤ τ)
    (τ1 : τ ≤ 1 / 2 ^ 30) (hτL : 1 / 2 ^ 188 ≤ τ * L)
    (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t)
    (htv : |val t - (128 * A - K)| ≤ 2 * u * |128 * A - K| + 1 / 2 ^ 200)
    (hT : |128 * A - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (hlow : L ≤ |pifR .sin A| ∨ fn = .cos)
    (hlowc : fn ≠ .sin → 1 / 2 ^ 25 ≤ |Real.cos (Real.pi * A)|)
    (htan : fn = .tan → L ≤ |Real.tan (Real.pi * A)|) :
    Fin64 (pfValGM m (KerImpl.plain.F m) W fn t i) ∧
      |val (pfValGM m (KerImpl.plain.F m) W fn t i) - pifR fn A| ≤ 6 * τ * |pifR fn A| := by
  obtain ⟨hP, ⟨hard, hW⟩, hencl, hoc, hos⟩ := (ok_p0 .sin).inst
  have harg : Real.pi * A * (128 / Real.pi) - K = 128 * A - K := by
    have := Real.pi_pos.ne'
    field_simp
  have hT' : |Real.pi * A * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20 := by rw [harg]; exact hT
  have htT : |val t - (Real.pi * A * (128 / Real.pi) - K)| ≤
      4 * u * |Real.pi * A * (128 / Real.pi) - K| + 1 / 2 ^ 200 := by
    rw [harg]; refine htv.trans ?_
    have h0 : (0 : ℝ) ≤ u := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [h0]) (abs_nonneg _)) le_rfl
  have hKR : KRoundOK (KerImpl.plain.F m) (1 / 2 ^ 189) := KerImpl.plain.round m
  obtain ⟨fs, es⟩ := anyKerM_spec hKR hP hW hencl hoc hos (x := Real.pi * A) hi ht
    (by norm_num) (by norm_num) hT' htT
  have hi' : (i + 64#32).toNat % 256 = ((K + 64) % 256).toNat := by
    rw [BitVec.toNat_add, show (64#32).toNat = 64 from rfl]
    have := i.isLt
    have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    have h2 := Int.emod_nonneg (K + 64) (by norm_num : (256 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (K + 64) (by norm_num : (0 : ℤ) < 256)
    omega
  have eT : (Real.pi * A + Real.pi / 2) * (128 / Real.pi) - ((K + 64 : ℤ) : ℝ) =
      Real.pi * A * (128 / Real.pi) - K := by
    have := Real.pi_pos.ne'
    push_cast; field_simp; ring
  obtain ⟨fc, ec⟩ := anyKerM_spec hKR hP hW hencl hoc hos (x := Real.pi * A + Real.pi / 2) hi' ht
    (δ := 1 / 2 ^ 200) (by norm_num) (by norm_num) (by rw [eT]; exact hT') (by rw [eT]; exact htT)
  rw [Real.sin_add_pi_div_two] at ec
  have tiny : 3 * (Real.pi / 128 * (1 / 2 ^ 200)) + 1 / 2 ^ 189 ≤ 1 / 2 ^ 188 := by
    linarith only [Real.pi_lt_four]
  -- the relative error of the kernel
  have τp : 0 < τ := lt_of_lt_of_le (by positivity) τ0
  have c46 : (200 : ℝ) / 2 ^ 54 ≤ τ := le_trans (by norm_num) τ0
  have rel : ∀ R v : ℝ, 1 / 2 ^ 188 ≤ τ * |R| →
      |v - R| ≤ 200 / 2 ^ 54 * |R| + 3 * (Real.pi / 128 * (1 / 2 ^ 200)) + 1 / 2 ^ 189 →
      |v - R| ≤ 2 * τ * |R| := fun R v hR hv => by
    have := mul_le_mul_of_nonneg_right c46 (abs_nonneg R)
    linarith only [hR, hv, tiny, this]
  have ofL : ∀ R : ℝ, L ≤ |R| → 1 / 2 ^ 188 ≤ τ * |R| := fun R h =>
    hτL.trans (mul_le_mul_of_nonneg_left h τp.le)
  have hC : 1 / 2 ^ 25 ≤ |Real.cos (Real.pi * A)| → _ := fun h =>
    rel _ _ (le_trans (by norm_num) (mul_le_mul τ0 h (by positivity) τp.le)) ec
  have six : ∀ R : ℝ, 2 * τ * |R| ≤ 6 * τ * |R| := fun R =>
    mul_le_mul_of_nonneg_right (by linarith only [τp]) (abs_nonneg _)
  cases fn with
  | sin =>
    have hS : L ≤ |Real.sin (Real.pi * A)| := hlow.resolve_right (by decide)
    obtain ⟨f, e⟩ := clean_spec fs
    refine ⟨f, ?_⟩
    change |val (pfClean _) - Real.sin (Real.pi * A)| ≤ 6 * τ * |Real.sin (Real.pi * A)|
    rw [e]
    exact (rel _ _ (ofL _ hS) es).trans (six _)
  | cos =>
    obtain ⟨f, e⟩ := clean_spec fc
    refine ⟨f, ?_⟩
    change |val (pfClean _) - Real.cos (Real.pi * A)| ≤ 6 * τ * |Real.cos (Real.pi * A)|
    rw [e]
    exact (hC (hlowc (by decide))).trans (six _)
  | tan =>
    have hS : L ≤ |Real.sin (Real.pi * A)| := hlow.resolve_right (by decide)
    have hC25 := hlowc (by decide)
    have hTL := htan rfl
    rw [Real.tan_eq_sin_div_cos] at hTL
    obtain ⟨sf, se⟩ := clean_spec fs
    obtain ⟨cf, ce⟩ := clean_spec fc
    change Fin64 (pfDiv64M m (pfClean _) (pfClean _)) ∧
      |val (pfDiv64M m (pfClean _) (pfClean _)) - Real.tan (Real.pi * A)| ≤
        6 * τ * |Real.tan (Real.pi * A)|
    rw [Real.tan_eq_sin_div_cos]
    have hs := rel _ _ (ofL _ hS) es
    have hc := hC hC25
    rw [← se] at hs
    rw [← ce] at hc
    set s := pfClean (kerAt (KerImpl.plain.F m) W t i)
    set c := pfClean (kerAt (KerImpl.plain.F m) W t (i + 64#32))
    set S := Real.sin (Real.pi * A)
    set C := Real.cos (Real.pi * A)
    have hC0 : 0 < |C| := lt_of_lt_of_le (by norm_num) hC25
    have hCne : C ≠ 0 := abs_pos.1 hC0
    have hS1 : |S| ≤ 1 := Real.abs_sin_le_one _
    have τ2 : 2 * τ ≤ 1 / 2 ^ 29 := le_trans (mul_le_mul_of_nonneg_left τ1 (by norm_num)) (by norm_num)
    have τC := mul_le_mul_of_nonneg_right τ2 (abs_nonneg C)
    have hc1 : (1 - 2 * τ) * |C| ≤ |val c| := by
      have := abs_sub_abs_le_abs_sub C (val c); rw [abs_sub_comm] at this
      linarith only [this, hc]
    have hc26 : 1 / 2 ^ 26 ≤ |val c| := by linarith only [hc1, hC25, τC]
    have hc0 : val c ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hc26)
    have hs2 : |val s| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (val s) S
      have τS := mul_le_mul τ2 hS1 (abs_nonneg _) (by norm_num)
      linarith only [this, hs, hS1, τS]
    have hQ : |val s / val c| ≤ 2 ^ 27 := by
      rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hc26)]
      linarith only [hs2, hc26]
    obtain ⟨fq, hq⟩ := divM_err m sf cf hc0 (big (hQ.trans (by norm_num)))
    refine ⟨fq, ?_⟩
    set T := S / C with hTd
    have hT0 := abs_nonneg T
    have hd : |val s / val c - T| ≤ 9 / 2 * τ * |T| := by
      have e : (val s / val c - T) * val c = (val s - S) - T * (val c - C) := by
        rw [hTd]; field_simp; ring
      have h1 : |val s / val c - T| * |val c| ≤ 4 * τ * |T| * |C| := by
        rw [← abs_mul, e]
        refine (abs_sub _ _).trans ?_
        have hST : |S| = |T| * |C| := by rw [hTd, abs_div]; field_simp
        have h2 := mul_le_mul_of_nonneg_left hc (abs_nonneg T)
        rw [← abs_mul] at h2
        rw [hST] at hs
        linarith only [hs, h2]
      have h3 : |val s / val c - T| * ((1 - 2 * τ) * |C|) ≤ 4 * τ * |T| * |C| :=
        (mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)).trans h1
      have h4 : |val s / val c - T| * (1 - 2 * τ) ≤ 4 * τ * |T| := by
        refine le_of_mul_le_mul_right ?_ hC0
        rw [mul_assoc]; exact h3
      have h5 : (8 : ℝ) / 9 ≤ 1 - 2 * τ := by linarith only [τ2]
      have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg (val s / val c - T))
      linarith only [h4, h6]
    have hsc : |val s / val c| ≤ |T| + |val s / val c - T| := by
      have := abs_sub_abs_le_abs_sub (val s / val c) T; linarith only [this]
    have htri := abs_add_le (val (pfDiv64M m s c) - val s / val c) (val s / val c - T)
    rw [show val (pfDiv64M m s c) - val s / val c + (val s / val c - T) = val (pfDiv64M m s c) - T
      by ring] at htri
    have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
    have hη : 2 * η ≤ τ * |T| := by
      refine le_trans ?_ (ofL _ hTL)
      unfold η
      rw [show (1 : ℝ) / 2 ^ 188 = 2 * 2 ^ (-189 : ℤ) by norm_num]
      exact mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by norm_num)
    rw [hu] at hq
    change |val (pfDiv64M m s c) - val s / val c| ≤ _ at hq
    have h7 := mul_le_mul_of_nonneg_left hsc (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h8 : (1 : ℝ) / 2 ^ 52 * |val s / val c - T| ≤ 1 / 4 * (τ * |T|) := by
      have := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      refine this.trans ?_
      have := mul_nonneg τp.le hT0
      linarith only [this]
    have h9 : (1 : ℝ) / 2 ^ 52 * |T| ≤ 1 / 4 * (τ * |T|) := by
      have := mul_le_mul_of_nonneg_right
        (show (1 : ℝ) / 2 ^ 52 ≤ 1 / 4 * τ from le_trans (by norm_num) (mul_le_mul_of_nonneg_left τ0
          (by norm_num))) hT0
      linarith only [this]
    have hτT := mul_nonneg τp.le hT0
    have h10 : |val (pfDiv64M m s c) - val s / val c| ≤ 3 / 2 * (τ * |T|) := by
      refine hq.trans ((add_le_add h7 hη).trans ?_)
      rw [mul_add]
      linarith only [h8, h9]
    have h11 : |val s / val c - T| ≤ 9 / 2 * (τ * |T|) := by rw [← mul_assoc]; exact hd
    refine htri.trans ?_
    rw [show 6 * τ * |T| = 3 / 2 * (τ * |T|) + 9 / 2 * (τ * |T|) by ring]
    exact add_le_add h10 h11

/-! ## The positive path -/

/-- Off the zeros and poles: within an ulp. -/
private theorem pos_acc (m : Mode) (fn : PiFn) {a : Binary32} (ha : F32.Fin32 a)
    (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 ≤ F32.val a) (h39 : F32.val a < 2 ^ 39)
    (hns : ¬ difSpecial fn (F32.val a)) :
    F32.Fin32 (posM m W fn a) ∧
      |F32.val (posM m W fn a) - pifR fn (F32.val a / 180)| ≤
        F32.ulp (pifR fn (F32.val a / 180)) := by
  obtain ⟨K, hidx, hft, htv, hT, -⟩ := red_spec m ha hw h0 h39
  have hg := F32.onGrid_val ha
  set X := F32.val a with hX
  have hns' : ¬ pifSpecial fn (X / 180) := fun h => hns ((difSpecial_iff fn X).1 h)
  have hsin : fn ≠ .cos → 1 / 2 ^ 156 ≤ |Real.sin (Real.pi * (X / 180))| := by
    intro hc
    by_cases h90 : ∃ n : ℤ, X = 90 * n
    · obtain ⟨n, hn⟩ := h90
      obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Int.even_or_odd n
      · cases fn with
        | sin => exact absurd ⟨k, by rw [hn, hk]; push_cast; ring⟩ hns
        | cos => exact absurd rfl hc
        | tan => exact absurd ⟨n, hn⟩ hns
      · have e : Real.pi * (X / 180) = Real.pi / 2 + k * Real.pi := by
          rw [hn, hk]; push_cast; ring
        rw [e, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one, abs_zpow, abs_neg, abs_one,
          one_zpow]
        norm_num
    · exact (sincos_deg_lower hg (fun n h => h90 ⟨n, h⟩)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hcos : fn ≠ .sin → 1 / 2 ^ 25 ≤ |Real.cos (Real.pi * (X / 180))| := by
    intro hs
    by_cases h90 : ∃ n : ℤ, X = 90 * n
    · obtain ⟨n, hn⟩ := h90
      obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Int.even_or_odd n
      · have e : Real.pi * (X / 180) = k * Real.pi := by rw [hn, hk]; push_cast; ring
        rw [e, Real.abs_cos_int_mul_pi]; norm_num
      · cases fn with
        | sin => exact absurd rfl hs
        | cos => exact absurd ⟨k, by rw [hn, hk]; push_cast; ring⟩ hns
        | tan => exact absurd ⟨n, hn⟩ hns
    · exact cos_deg_lower hg h0 (fun n h => h90 ⟨n, h⟩)
  have htan : fn = .tan → 1 / 2 ^ 156 ≤ |Real.tan (Real.pi * (X / 180))| := by
    intro h
    have h1 := hsin (by rw [h]; decide)
    have h2 := hcos (by rw [h]; decide)
    rw [Real.tan_eq_sin_div_cos, abs_div,
      le_div_iff₀ (lt_of_lt_of_le (by norm_num) h2)]
    have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (Real.pi * (X / 180)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 156)
    linarith only [this, h1]
  obtain ⟨vf, ve⟩ := val_spec m fn (τ := 1 / 2 ^ 31) (L := 1 / 2 ^ 156) (by norm_num) (by norm_num)
    (by norm_num) hidx hft htv hT
    (by
      by_cases hc : fn = .cos
      · exact .inr hc
      · exact .inl (hsin hc)) hcos htan
  set v := pfValGM m (KerImpl.plain.F m) W fn (tM m (rM m a)) (pfIdx (kfpM m (rM m a))) with hv
  have hF : |pifR fn (X / 180)| ≤ 2 ^ 126 := by
    refine le_trans ?_ (by norm_num : (2 : ℝ) ^ 25 ≤ 2 ^ 126)
    cases fn with
    | sin => exact (Real.abs_sin_le_one _).trans (by norm_num)
    | cos => exact (Real.abs_cos_le_one _).trans (by norm_num)
    | tan =>
      have hC := hcos (by decide)
      change |Real.tan (Real.pi * (X / 180))| ≤ _
      rw [Real.tan_eq_sin_div_cos, abs_div,
        div_le_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
      linarith only [Real.abs_sin_le_one (Real.pi * (X / 180)), hC]
  have e : posM m W fn a = F32.rndWF v := by
    unfold posM
    rw [← hv]
    cases fn with
    | sin => rfl
    | cos => rfl
    | tan => exact rndInf_fin vf
  rw [e]
  exact Mathri.Special.F32.rndW_faithful vf hF
    (ve.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))

/-- The values at `t = ±0`, in one mode. -/
def zeroOK (m : Mode) : Bool := [0, 2 ^ 63].all fun z => pfExact.all fun e =>
  ExecFloat.Binary.toNatBits (pfRndF e.1 (pfValGM m (KerImpl.plain.F m) W e.1
    (ExecFloat.Binary.ofNatBits z) (BitVec.ofNat 32 e.2.1))) == e.2.2

/-! By evaluation, a theorem for each mode: Lean checks them in parallel. -/

private theorem zero_n : zeroOK .nearest = true := by decide +kernel
private theorem zero_a : zeroOK .nearestAway = true := by decide +kernel
private theorem zero_z : zeroOK .towardZero = true := by decide +kernel
private theorem zero_u : zeroOK .up = true := by decide +kernel
private theorem zero_d : zeroOK .down = true := by decide +kernel
private theorem zero_w : zeroOK .away = true := by decide +kernel

private theorem zero_mode (m : Mode) : zeroOK m = true := by
  cases m
  exacts [zero_n, zero_a, zero_z, zero_u, zero_d, zero_w]

/-- **At a multiple `a = 45m`** the positive path gives the word that `pfExact` lists. -/
private theorem pos_grid (m : Mode) {fn : PiFn} {a : Binary32} (ha : F32.Fin32 a)
    (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 ≤ F32.val a) (h39 : F32.val a < 2 ^ 39)
    {k : ℤ} (hk : F32.val a = 45 * k) {w : ℕ} (hmem : (fn, (32 * k % 256).toNat, w) ∈ pfExact) :
    ExecFloat.Binary.toNatBits (posM m W fn a) = w := by
  obtain ⟨K, hidx, hft, -, hT, ht0⟩ := red_spec m ha hw h0 h39
  have e : 128 * (F32.val a / 180) = ((32 * k : ℤ) : ℝ) := by rw [hk]; push_cast; ring
  have hK : K = 32 * k := by
    rw [e, show ((32 * k : ℤ) : ℝ) - K = ((32 * k - K : ℤ) : ℝ) by push_cast; ring] at hT
    have h1 : ((|32 * k - K| : ℤ) : ℝ) < 1 := by
      rw [Int.cast_abs]; exact lt_of_le_of_lt hT (by norm_num)
    have h2 : |32 * k - K| < 1 := by exact_mod_cast h1
    have := abs_lt.1 h2
    omega
  subst hK
  have hv0 := ht0 e
  have h := ok_p0 fn
  have hmod : ∀ (t : Binary64) (i : BitVec 32), pfValGM m (KerImpl.plain.F m) W fn t i =
      pfValGM m (KerImpl.plain.F m) W fn t (BitVec.ofNat 32 (i.toNat % 256)) := by
    intro t i
    have h1 : (BitVec.ofNat 32 (i.toNat % 256)).toNat = i.toNat % 256 := by
      rw [BitVec.toNat_ofNat]; have := i.isLt; omega
    have h2 : (BitVec.ofNat 32 (i.toNat % 256) + 64#32).toNat % 256 = (i + 64#32).toNat % 256 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, h1]; have := i.isLt
      simp only [show (64#32).toNat = 64 from rfl]; omega
    cases fn <;> simp only [pfValGM, kerAt, h.sn, h.cs, h1, h2, Nat.mod_mod]
  unfold posM
  rw [hmod, hidx]
  have key : ∀ z ∈ [0, 2 ^ 63], ExecFloat.Binary.toNatBits (pfRndF fn (pfValGM m
      (KerImpl.plain.F m) W fn (ExecFloat.Binary.ofNatBits z)
      (BitVec.ofNat 32 (32 * k % 256).toNat))) = w := by
    intro z hz
    exact beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 (zero_mode m) z hz) (fn, _, w) hmem)
  rcases Mathri.Pi.eq_zero_word hft hv0 with e | e <;> rw [e]
  · exact key 0 (by simp)
  · exact key (2 ^ 63) (by simp)

/-! ## The promise -/

/-- A binary32 value that is not a NaN, through binary64 and back. -/
private theorem rnd_ext {y : Binary32} (h : F32.Fin32 y ∨
    ExecFloat.Binary.toNatBits y = 0x7f800000 ∨ ExecFloat.Binary.toNatBits y = 0xff800000) :
    rndF (extF y) = y := by
  rcases h with h | h | h
  · apply Configured.Family.toModel_injective
    change ExecFloat.Binary.toModel (rndF (extF y)) = ExecFloat.Binary.toModel y
    exact (ExecFloat.Binary.toModel_ofModel _).trans ((congrArg (Model.cast FloatFormat.binary64
      FloatFormat.binary32) (ExecFloat.Binary.toModel_ofModel _)).trans
      (Model.cast_cast_of_extends (by decide) (by decide) (by decide) .nearest .nearest h))
  all_goals
    rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h]
    apply Configured.Family.toModel_injective; decide +kernel

/-- Every value of the positive path comes back through binary64. -/
private theorem pos_ext (m : Mode) (fn : PiFn) {a : Binary32} (ha : F32.Fin32 a)
    (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 ≤ F32.val a) (h39 : F32.val a < 2 ^ 39) :
    rndF (extF (posM m W fn a)) = posM m W fn a := by
  refine rnd_ext ?_
  by_cases hs : difSpecial fn (F32.val a)
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, F32.val a = 45 * k := by
      cases fn with
      | sin => obtain ⟨n, h⟩ := hs; exact ⟨4 * n, by rw [h]; push_cast; ring⟩
      | cos => obtain ⟨n, h⟩ := hs; exact ⟨4 * n + 2, by rw [h]; push_cast; ring⟩
      | tan => obtain ⟨n, h⟩ := hs; exact ⟨2 * n, by rw [h]; push_cast; ring⟩
    have hj : (32 * k % 256).toNat = 0 ∨ (32 * k % 256).toNat = 64 ∨
        (32 * k % 256).toNat = 128 ∨ (32 * k % 256).toNat = 192 := by
      have : k % 2 = 0 := by
        cases fn with
        | sin =>
          obtain ⟨n, h⟩ := hs
          have : k = 4 * n := by
            have : (45 : ℝ) * k = 45 * (4 * n) := by rw [← hk, h]; ring
            exact_mod_cast mul_left_cancel₀ (by norm_num : (45 : ℝ) ≠ 0) this
          omega
        | cos =>
          obtain ⟨n, h⟩ := hs
          have : k = 4 * n + 2 := by
            have : (45 : ℝ) * k = 45 * (4 * n + 2) := by rw [← hk, h]; ring
            exact_mod_cast mul_left_cancel₀ (by norm_num : (45 : ℝ) ≠ 0) this
          omega
        | tan =>
          obtain ⟨n, h⟩ := hs
          have : k = 2 * n := by
            have : (45 : ℝ) * k = 45 * (2 * n) := by rw [← hk, h]; ring
            exact_mod_cast mul_left_cancel₀ (by norm_num : (45 : ℝ) ≠ 0) this
          omega
      omega
    have key : ∀ j, j = 0 ∨ j = 64 ∨ j = 128 ∨ j = 192 → ∃ w, (fn, j, w) ∈ pfExact ∧
        (w % 2 ^ 31 < 0x7f800000 ∧ w < 2 ^ 32 ∨ w = 0x7f800000 ∨ w = 0xff800000) := by
      intro j hj
      rcases hj with rfl | rfl | rfl | rfl <;> cases fn <;>
        first
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨0x3f800000, by decide, by decide⟩
        | exact ⟨0xbf800000, by decide, by decide⟩
        | exact ⟨0x80000000, by decide, by decide⟩
        | exact ⟨0x7f800000, by decide, by decide⟩
        | exact ⟨0xff800000, by decide, by decide⟩
    obtain ⟨w, hmem, hw'⟩ := key _ hj
    have := pos_grid m ha hw h0 h39 hk hmem
    rcases hw' with ⟨h1, h2⟩ | h | h
    · exact .inl (F32.fin_of_magword (by rw [this]; exact h1))
    · exact .inr (.inl (this.trans h))
    · exact .inr (.inr (this.trans h))
  · exact .inl (pos_acc m fn ha hw h0 h39 hs).1

/-- **The program keeps the faithful promise in every mode.** -/
theorem anyFn_spec (fn : PiFn) (m : Mode) : DegSpec32 fn ((anyFn fn).runM m) (some 0) := by
  set V : Binary32 → Binary64 := fun a => extF (posM m W fn a) with hV
  refine dgFG_spec (V := V) (ex := pfEx []) ⟨?_, ?_⟩ (fun x => ?_)
  · intro a ha hw h0 h39 hns
    change Acc32 (some 0) (rndF (extF (posM m W fn a))) _
    rw [pos_ext m fn ha hw h0.le h39]
    obtain ⟨f, e⟩ := pos_acc m fn ha hw h0.le h39 hns
    refine ⟨f, ?_⟩
    show _ ≤ (2 : ℝ) ^ (0 : ℤ) * _
    rw [zpow_zero, one_mul]; exact e
  · intro a ha hw h0 h39 k hk w hmem
    change ExecFloat.Binary.toNatBits (rndF (extF (posM m W fn a))) = w
    rw [pos_ext m fn ha hw h0 h39]
    exact pos_grid m ha hw h0 h39 hk hmem
  · rw [anyFn_runM]
    by_cases hx : F32.Fin32 x
    · rw [dgFG_fin V fn _ hx]
      have hb := dgB_spec hx
      have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat := by
        rw [F32.word_abs_toNat _ (F32.bits32_lt x), show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]
        have := (F32.fin_iff_word x).1 hx
        omega
      unfold anyF
      rw [ite_eq_left e]
      change pfSign fn _ (posM m W fn (dgB x)) = pfSign fn _ (rndF (extF (posM m W fn (dgB x))))
      rw [pos_ext m fn hb.fin hb.word hb.nonneg hb.lt]
    · have e : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat := by
        rw [F32.word_abs_toNat _ (F32.bits32_lt x), show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]
        have : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
          by_contra h; exact hx ((F32.fin_iff_word x).2 h)
        omega
      unfold anyF dgFG
      rw [ite_eq_right e, ite_eq_right e]

/-! ## The registrations -/

/-- `anyFn` as a `p0` program. -/
def certified (fn : PiFn) : CertifiedDeg32 where
  which := fn
  fn := anyFn fn
  p := some 0
  theorem_ := "Mathri.Special.Deg.F32.P0.Any.certified"
  sound := (funext (anyFn fn).runM_nearest : (anyFn fn).runM .nearest = (anyFn fn).run) ▸
    anyFn_spec fn .nearest

/-- `mathri_{sin,cos,tan}df_p0_any` keeps its promise in every mode. -/
def alt (fn : PiFn) : AnyMode32 where
  F := deg32 fn
  onRun f a := DegSpec32 fn f a.opt
  promise_iff _ _ := Iff.rfl
  impl := ofDeg32 (certified fn)
  anyMode := anyFn_spec fn
  theorem_ := "Mathri.Special.Deg.F32.P0.Any.anyFn_spec"

/-- `p` run outside round-to-nearest as `anyFn`. -/
theorem deg_alt_any (p : CertifiedDeg32) (hp : p.p = some 0) (m : Mode) :
    DegSpec32 p.which (p.fn.runAlt (anyFn p.which) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, hp]; exact anyFn_spec p.which m

/-- `p` with its alternative. -/
def altOf (p : CertifiedDeg32) (hp : p.p = some 0) : AltMode32 where
  F := deg32 p.which
  onRun f a := DegSpec32 p.which f a.opt
  promise_iff _ _ := Iff.rfl
  impl := ofDeg32 p
  alt := alt p.which
  anyMode m := by
    have := deg_alt_any p hp m
    change DegSpec32 p.which _ (Acc.ofOpt p.p).opt
    rw [Acc.opt_ofOpt]
    exact this
  theorem_ := "Mathri.Special.Deg.F32.P0.Any.deg_alt_any"

/-- Those of the FMA ladder and of the FMA-free one. -/
def altSin : AltMode32 := altOf sindf_p0 rfl
def altCos : AltMode32 := altOf cosdf_p0 rfl
def altTan : AltMode32 := altOf tandf_p0 rfl
def altSinNoFma : AltMode32 := altOf sindf_p0NoFma rfl
def altCosNoFma : AltMode32 := altOf cosdf_p0NoFma rfl
def altTanNoFma : AltMode32 := altOf tandf_p0NoFma rfl

end Mathri.Special.Deg.F32.P0.Any
