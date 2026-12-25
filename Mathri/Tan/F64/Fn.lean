/-
The faithful binary64 `tan`: `tan x = sin x / cos x`, both from the fast kernel of the correctly
rounded `sin` (`c64FKP`, a double-double within `37·2^-69` relative), the cosine at the table entry
`k + 64` as for `cos`, and their quotient as a double-double (`tanQ`), rounded once. As a Lean model
of the program (the `sin` family's dispatch, `d1SinG`, with the kernel `tanKer`):

    ux = bits(x); ax = ux & 0x7fff…
    ax not finite        → NaN
    |x| < 2^-26          → x                                        (`tan_tiny`)
    |x| < 2^30           → tanKer(k, rh, rl) of Cody–Waite
    otherwise            → ±tanKer(k, rh, rl) of Payne–Hanek on |x|  (`tan` is odd)

`|sin x| ≥ 2^-61` (`d1_sin_lower`) and `|cos x| ≥ 2^-61` (`d1_cos_lower`) bound the quotient's
error relative to `tan x`: `q + ql` is within `2^-61·|tan x|` (`tq_spec`), so `RN(q + ql)` is
within one ulp.
-/
module

public import Mathri.Tan.Quot
public import Mathri.Tan.Spec
import Mathri.Cos.F64.Fn
public import Mathri.Sin.F64.CR.FastKernelIR
public import Mathri.Tan.F64.TableRot
import Mathri.Cos.F64.Lower
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Tiny inputs -/

/-- `tan x` is within `(7/20)·|x|³` of `x`, and `cos x ≥ 1/2`, for `|x| ≤ 2^-12`. -/
theorem tan_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 12) :
    |Real.tan x - x| ≤ 7 / 20 * |x| ^ 3 ∧ 1 / 2 ≤ Real.cos x := by
  have ha := abs_nonneg x
  have h1 : |x| ≤ 1 := hx.trans (by norm_num)
  have hs := Real.sin_bound h1
  have hc := Real.cos_bound h1
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h2 : |x| ^ 2 ≤ 1 / 2 ^ 24 := by
    have := mul_le_mul hx hx ha (by positivity); nlinarith
  have h4 : |x| ^ 4 ≤ 1 / 2 ^ 12 * |x| ^ 3 := by
    have : |x| ^ 4 = |x| * |x| ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hx (by positivity)
  have h5 : |x| ^ 5 ≤ 1 / 2 ^ 24 * |x| ^ 3 := by
    have : |x| ^ 5 = |x| ^ 2 * |x| ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hc2 : 1 / 2 ≤ Real.cos x := by
    have := abs_le.1 hc
    have : |x| ^ 4 ≤ 1 := by nlinarith
    nlinarith
  refine ⟨?_, hc2⟩
  have hc0 : 0 < Real.cos x := by linarith
  -- `sin x - x·cos x = x³/3 + (sin error) - x·(cos error)`
  have e : Real.sin x - x * Real.cos x = x ^ 3 / 3 + (Real.sin x - (x - x ^ 3 / 6)) -
      x * (Real.cos x - (1 - x ^ 2 / 2)) := by ring
  have hn : |Real.sin x - x * Real.cos x| ≤ (1 / 3 + 1 / 2 ^ 15) * |x| ^ 3 := by
    rw [e]
    have a1 := abs_sub (x ^ 3 / 3 + (Real.sin x - (x - x ^ 3 / 6))) (x * (Real.cos x - (1 - x ^ 2 / 2)))
    have a2 := abs_add_le (x ^ 3 / 3) (Real.sin x - (x - x ^ 3 / 6))
    have a3 : |x ^ 3 / 3| = |x| ^ 3 / 3 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have a4 : |x * (Real.cos x - (1 - x ^ 2 / 2))| ≤ |x| * (|x| ^ 4 * (5 / 96)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc ha
    have a5 : |x| * (|x| ^ 4 * (5 / 96)) = 5 / 96 * |x| ^ 5 := by ring
    nlinarith
  have et : Real.tan x - x = (Real.sin x - x * Real.cos x) / Real.cos x := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  rw [et, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
  have : 0 ≤ |x| ^ 3 := by positivity
  have hcx : 1 - 1 / 2 ^ 24 ≤ Real.cos x := by
    have := abs_le.1 hc
    nlinarith
  nlinarith

/-- `x` is within one ulp of `tan x`, for `|x| < 2^-26`. -/
theorem tan_tiny {x : ℝ} (hx : |x| < 1 / 2 ^ 26) : |x - Real.tan x| ≤ ulp (Real.tan x) := by
  obtain ⟨ht, -⟩ := tan_sub_le (hx.le.trans (by norm_num))
  have ha := abs_nonneg x
  have h2 : |x| ^ 2 ≤ 1 / 2 ^ 52 := by
    have := mul_le_mul hx.le hx.le ha (by positivity); nlinarith
  have h3 : |x| ^ 3 ≤ 1 / 2 ^ 52 * |x| := by
    have : |x| ^ 3 = |x| ^ 2 * |x| := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h2 ha
  have hlo : |x| - 7 / 20 * |x| ^ 3 ≤ |Real.tan x| := by
    have := abs_sub_abs_le_abs_sub x (Real.tan x)
    rw [abs_sub_comm] at ht
    linarith
  have hu := ulp_ge (Real.tan x)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [abs_sub_comm]
  nlinarith

/-! ## The kernel -/

/-- **A `tan` kernel's promise**: at the index `i ≡ K (mod 256)`, from a reduction as precise as
the correctly rounded fast path asks (`C64CWOK`, `d1PH_spec`), a finite result within `2^p` ulps of
`tan x`, when `|sin x|` and `|cos x|` are at least `2^-61`. -/
def TanKerOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - (x - K * Real.pi / 128)| ≤ 1 / 2 ^ 102 * |x - K * Real.pi / 128| + 1 / 2 ^ 128 →
    1 / 2 ^ 61 ≤ |Real.sin x| → 1 / 2 ^ 61 ≤ |Real.cos x| →
    Fin64 (ker i rh rl) ∧ |val (ker i rh rl) - Real.tan x| ≤ 2 ^ p * ulp (Real.tan x)

/-- The quotient of a pair kernel at `i` and `i + 64`, before its final rounding. -/
def tanPair (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 × Binary64 :=
  tanQ (kp i rh rl).1 (kp i rh rl).2 (kp (i + 64#32) rh rl).1 (kp (i + 64#32) rh rl).2

set_option maxRecDepth 10000 in
/-- **The quotient of the pair kernel is within `75·2^-69·|tan x|`** with `|ql| ≤ 2^-48·|tan x|`. -/
theorem tanPair_spec {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64KerPOK kp) {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      1 / 2 ^ 102 * |x - K * Real.pi / 128| + 1 / 2 ^ 128)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    Fin64 (tanPair kp i rh rl).1 ∧ Fin64 (tanPair kp i rh rl).2 ∧
      |val (tanPair kp i rh rl).1 + val (tanPair kp i rh rl).2 - Real.tan x| ≤
        75 / 2 ^ 69 * |Real.tan x| ∧
      |val (tanPair kp i rh rl).2| ≤ 1 / 2 ^ 48 * |Real.tan x| := by
  obtain ⟨fs1, fs2, es, ls⟩ := hk (X := x) (r := x - K * Real.pi / 128) hi frh frl hh hl hrh0
    (by congr 1; ring) hr hred hS
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (x + Real.pi / 2)| := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨fc1, fc2, ec, lc⟩ := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128)
    (idx_add64 hi) frh frl hh hl hrh0 (by congr 1; push_cast; ring) hr hred hS'
  rw [Real.sin_add_pi_div_two] at ec lc
  rw [Real.tan_eq_sin_div_cos]
  exact tq_spec fs1 fs2 fc1 fc2 hS (Real.abs_sin_le_one x) hC (Real.abs_cos_le_one x) es ls ec lc

/-- The faithful kernel: `RN(q + ql)` using the low-latency quotient `tanQ0` (`q = sh / ch`
starts in parallel with `sl` and `cl`). -/
def tanKer (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 :=
  let s := kp i rh rl
  let c := kp (i + 64#32) rh rl
  let p := tanQ0 s.1 s.2 c.1 c.2
  p.1 + p.2

set_option maxRecDepth 10000 in
/-- **The faithful kernel is within one ulp.** -/
theorem tanKer_ok {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64KerPOK kp) : TanKerOK (tanKer kp) 0 := by
  intro i K rh rl x hi frh frl hh hl hrh0 hr hred hS hC
  obtain ⟨fs1, fs2, es, ls⟩ := hk (X := x) (r := x - K * Real.pi / 128) hi frh frl hh hl hrh0
    (by congr 1; ring) hr hred hS
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (x + Real.pi / 2)| := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨fc1, fc2, ec, lc⟩ := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128)
    (idx_add64 hi) frh frl hh hl hrh0 (by congr 1; push_cast; ring) hr hred hS'
  rw [Real.sin_add_pi_div_two] at ec lc
  obtain ⟨f1, f2, e⟩ := tq0_spec fs1 fs2 fc1 fc2 hS (Real.abs_sin_le_one x) hC (Real.abs_cos_le_one x) es ls ec lc
  rw [← Real.tan_eq_sin_div_cos] at e
  set p := tanQ0 (kp i rh rl).1 (kp i rh rl).2 (kp (i + 64#32) rh rl).1 (kp (i + 64#32) rh rl).2
  have hT : |Real.tan x| ≤ 2 ^ 61 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
    have := Real.abs_sin_le_one x
    calc |Real.sin x| ≤ 1 := this
      _ = 2 ^ 61 * (1 / 2 ^ 61) := by norm_num
      _ ≤ 2 ^ 61 * |Real.cos x| := by gcongr
  have hz : |val p.1 + val p.2| ≤ 2 ^ 62 := by
    have := abs_sub_abs_le_abs_sub (val p.1 + val p.2) (Real.tan x); nlinarith
  have fs : Fin64 (p.1 + p.2) := add_fin f1 f2 (hz.trans (by norm_num))
  unfold tanKer
  refine ⟨fs, ?_⟩
  rw [add_val fs, zpow_zero, one_mul]
  refine faithful (e.trans ?_)
  have := half_ulp64 (Real.tan x)
  have : 1 / 2 ^ 61 * |Real.tan x| ≤ 1 / 2 ^ 54 * |Real.tan x| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  linarith

/-! ## The dispatch -/

set_option maxRecDepth 10000 in
/-- **The model is a `tan` within `2^p` ulps** for every `tan` kernel within `2^p` ulps, from the
correctly rounded fast path's reductions. -/
theorem tanG_spec {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hcw : C64CWOK cw)
    (hk : TanKerOK ker p) (hp : 0 ≤ p) : TanSpec64 (d1SinG cw ker) p := by
  have hp1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have hax : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    intro x
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hux : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := fun x => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    unfold d1SinG
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    rw [hax, c1, c2, c3, hux, c4]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
    · -- tiny
      simp only [ht, ↓reduceIte]
      have := abs_lt_of_word hx (T := 997) (by norm_num) (by omega)
      rw [e26] at this
      have ht := tan_tiny this
      have hu : 0 ≤ ulp (Real.tan (val x)) := (abs_nonneg _).trans ht
      exact ⟨hx, ht.trans (le_mul_of_one_le_left hu hp1)⟩
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [e26] at hlo
    have hS := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
    have hC := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
    by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52
    · -- Cody–Waite
      simp only [hc, ↓reduceIte]
      have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
      rw [e30] at hhi
      obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := hcw hx (le_trans (by norm_num) hlo) hhi
      refine hk (K := K) ?_ frh frl hh hl hrh0 hr hred hS hC
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have := toNatBits_lt64 (cw x).1
      omega
    -- Payne–Hanek
    simp only [hc, ↓reduceIte]
    obtain ⟨hlo30, hpos, hneg⟩ := le_abs_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [e30] at hlo30
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := d1PH_spec hx hlo30
    have hS' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
      rcases abs_choice (val x) with h | h <;> rw [h]
      · exact hS
      · rw [Real.sin_neg, abs_neg]; exact hS
    have hC' : 1 / 2 ^ 61 ≤ |Real.cos (|val x|)| := by rwa [Real.cos_abs]
    obtain ⟨hf, he⟩ := hk hidx frh frl hh hl hrh0 (x := |val x|) hr hred hS' hC'
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · simp only [hs, ↓reduceIte]
      rw [abs_of_nonneg (hpos hs)] at he
      exact ⟨hf, he⟩
    · simp only [hs, ↓reduceIte]
      have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
      rw [hn, Real.tan_neg] at he
      refine ⟨neg_fin hf, ?_⟩
      rw [val_neg hf, ← ulp_neg, show -val (ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2) -
        Real.tan (val x) = -(val (ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2) -
          -Real.tan (val x)) by ring, abs_neg]
      exact he
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    unfold d1SinG
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1]
    simp only [hf1, ↓reduceIte]
    decide
  · -- zeros
    unfold d1SinG
    have hfw := (fin_iff_word64 x).1 hx
    have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 := by
      by_contra hc
      have := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
      rw [h0, abs_zero] at this
      have : (0 : ℝ) < 2 ^ ((997 : ℕ) - 1023 : ℤ) := two_zpow_pos _
      linarith
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1, c2]
    simp only [hf1, ht, ↓reduceIte]

/-! ## The program -/

/-- The table-dependent half of `c64FKS` in a context with
`[cl, ch, sl, sh, rr, st, pcs, n, ze, z, rl, rh, …]` on top. -/
def c64TabPartIR {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ)
      (.tup [.f64, .f64]) :=
  -- [cl(0), ch(1), sl(2), sh(3), rr(4), st(5), pcs(6), n(7), ze(8), z(9), rl(10), rh(11)]
  -- p: [p(0), cl(1), ch(2), sl(3), sh(4), rr(5), st(6), pcs(7), n(8), ze(9), z(10), rl(11), rh(12)]
  .note (.rem
      "\nsin(a + r) as double-double: table row (sh, sl, ch, cl) and terms in r.") <|
  .let_ "p" (.mul64 (v# 1) (v# 11))
  -- pe: [pe(0), p(1), cl(2), ch(3), sl(4), sh(5), rr(6), st(7), pcs(8), n(9), ze(10), z(11), rl(12), rh(13)]
  (.let_ "pe" (.fma64 (v# 2) (v# 12) (.neg64 (v# 0)))
  -- s0: [s0(0), pe(1), p(2), cl(3), ch(4), sl(5), sh(6), rr(7), st(8), pcs(9), n(10), ze(11), z(12), rl(13), rh(14)]
  (.let_ "s0" (.add64 (v# 5) (v# 1))
  -- se: [se(0), s0(1), pe(2), p(3), cl(4), ch(5), sl(6), sh(7), rr(8), st(9), pcs(10), n(11), ze(12), z(13), rl(14), rh(15)]
  (.let_ "se" (.add64 (.sub64 (v# 6) (v# 0)) (v# 2))
  -- hs: [hs(0), se(1), s0(2), pe(3), p(4), cl(5), ch(6), sl(7), sh(8), rr(9), st(10), pcs(11), n(12), ze(13), z(14), rl(15), rh(16)]
  (.let_ "hs" (.mul64 (.f64 wNH) (v# 7))
  -- w: [w(0), hs(1), se(2), s0(3), pe(4), p(5), cl(6), ch(7), sl(8), sh(9), rr(10), st(11), pcs(12), n(13), ze(14), z(15), rl(16), rh(17)]
  (.let_ "w" (.mul64 (v# 0) (v# 14))
  -- we: [we(0), w(1), hs(2), se(3), s0(4), pe(5), p(6), cl(7), ch(8), sl(9), sh(10), rr(11), st(12), pcs(13), n(14), ze(15), z(16), rl(17), rh(18)]
  (.let_ "we" (.fma64 (v# 1) (v# 15) (.neg64 (v# 0)))
  -- v: [v(0), we(1), w(2), hs(3), se(4), s0(5), pe(6), p(7), cl(8), ch(9), sl(10), sh(11), rr(12), st(13), pcs(14), n(15), ze(16), z(17), rl(18), rh(19)]
  (.let_ "v" (.mul64 (v# 8) (v# 14))
  -- ve: [ve(0), v(1), we(2), w(3), hs(4), se(5), s0(6), pe(7), p(8), cl(9), ch(10), sl(11), sh(12), rr(13), st(14), pcs(15), n(16), ze(17), z(18), rl(19), rh(20)]
  (.let_ "ve" (.fma64 (v# 9) (v# 15) (.neg64 (v# 0)))
  -- h1: [h1(0), ve(1), v(2), we(3), w(4), hs(5), se(6), s0(7), pe(8), p(9), cl(10), ch(11), sl(12), sh(13), rr(14), st(15), pcs(16), n(17), ze(18), z(19), rl(20), rh(21)]
  (.note (.rem
       "Leading terms sh + ch*rh - sh*z/2 + ch*n summed with their errors (Fast2Sum).") <|
   .let_ "h1" (.add64 (v# 6) (v# 3))
  -- l1: [l1(0), h1(1), ve(2), v(3), we(4), w(5), hs(6), se(7), s0(8), pe(9), p(10), cl(11), ch(12), sl(13), sh(14), rr(15), st(16), pcs(17), n(18), ze(19), z(20), rl(21), rh(22)]
  (.let_ "l1" (.add64 (.sub64 (v# 7) (v# 0)) (v# 4))
  -- h2: [h2(0), l1(1), h1(2), ve(3), v(4), we(5), w(6), hs(7), se(8), s0(9), pe(10), p(11), cl(12), ch(13), sl(14), sh(15), rr(16), st(17), pcs(18), n(19), ze(20), z(21), rl(22), rh(23)]
  (.let_ "h2" (.add64 (v# 1) (v# 3))
  -- l2: [l2(0), h2(1), l1(2), h1(3), ve(4), v(5), we(6), w(7), hs(8), se(9), s0(10), pe(11), p(12), cl(13), ch(14), sl(15), sh(16), rr(17), st(18), pcs(19), n(20), ze(21), z(22), rl(23), rh(24)]
  (.let_ "l2" (.add64 (.sub64 (v# 2) (v# 0)) (v# 4))
  -- tc:
  (.note (.rem "Tail: the higher cos and sin terms and the product errors.") <|
   .let_ "tc" (.fma64 (v# 16) (v# 19) (.fma64 (v# 8) (v# 21)
      (.fma64 (.neg64 (v# 16)) (v# 17) (.fma64 (.mul64 (.f64 wNH) (v# 15)) (v# 22) (v# 6)))))
  -- ts: [ts(0), tc(1), l2(2), h2(3), l1(4), h1(5), ve(6), v(7), we(8), w(9), hs(10), se(11), s0(12), pe(13), p(14), cl(15), ch(16), sl(17), sh(18), rr(19), st(20), pcs(21), n(22), ze(23), z(24), rl(25), rh(26)]
  (.let_ "ts" (.fma64 (v# 15) (v# 19) (.fma64 (v# 14) (v# 21) (v# 5)))
  -- t0: [t0(0), ts(1), tc(2), l2(3), h2(4), l1(5), ..., cl(16), ch(17), sl(18), sh(19), ..., rl(26), rh(27)]
  (.let_ "t0" (.add64 (.add64 (.add64 (v# 17) (v# 11)) (.fma64 (v# 15) (v# 26) (v# 13)))
      (.mul64 (v# 16) (v# 25)))
    (.tcons (v# 4) (.tcons (.add64 (.add64 (v# 5) (v# 3))
      (.add64 (v# 0) (.add64 (v# 2) (v# 1)))) .tnil)))))))))))))))))

/-- The shared `(sin, cos)` pair and one-division quotient `(q, ql)` (`tanPair (c64FKP ws)`) as a
program in the context `[rl, rh, i, …]`, for a table with `tabRot`. Computes all `r`-only
polynomials once, both table entries from the row of entry `i`, Fast2Sum renormalization of
`(sh, sl)` and `(ch, cl)`, and `tanQ`. -/
def tanPairIR (ws : List (BitVec 64)) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  -- [rl(0), rh(1), i(2)]
  -- z: [z(0), rl(1), rh(2), i(3)]
  .note (.rem
      "sin, cos of a + r (a = i*pi/128), then q + ql. First the terms in r only.") <|
  .let_ "z" (.mul64 (v# 1) (v# 1))
  -- ze: [ze(0), z(1), rl(2), rh(3), i(4)]
  (.let_ "ze" (.fma64 (v# 2) (v# 2) (.neg64 (v# 0)))
  -- m: [m(0), ze(1), z(2), rl(3), rh(4), i(5)]
  (.let_ "m" (.mul64 (v# 3) (v# 1))
  -- me: [me(0), m(1), ze(2), z(3), rl(4), rh(5), i(6)]
  (.let_ "me" (.fma64 (v# 4) (v# 2) (.neg64 (v# 0)))
  -- n: [n(0), me(1), m(2), ze(3), z(4), rl(5), rh(6), i(7)]
  (.let_ "n" (.mul64 (v# 1) (.f64 wS1))
  -- ne: [ne(0), n(1), me(2), m(3), ze(4), z(5), rl(6), rh(7), i(8)]
  (.let_ "ne" (.fma64 (v# 2) (.f64 wS1) (.neg64 (v# 0)))
  -- pcs: [pcs(0), ne(1), n(2), me(3), m(4), ze(5), z(6), rl(7), rh(8), i(9)]
  (.let_ "pcs" (.mul64 (.mul64 (v# 5) (v# 5))
      (.fma64 (v# 5) (.fma64 (v# 5) (.f64 wC4) (.f64 wC3)) (.f64 wC2)))
  -- st: [st(0), pcs(1), ne(2), n(3), me(4), m(5), ze(6), z(7), rl(8), rh(9), i(10)]
  (.let_ "st" (.add64 (.add64
      (.mul64 (v# 4) (.mul64 (v# 6) (.fma64 (v# 6) (.fma64 (v# 6) (.f64 wS4) (.f64 wS3)) (.f64 wS2))))
      (.fma64 (.add64 (v# 3) (.mul64 (v# 8) (v# 5))) (.f64 wS1) (.fma64 (v# 4) (.f64 wS1l) (v# 1))))
      (.mul64 (.mul64 (.f64 wNH) (v# 6)) (v# 7)))
  -- rr: [rr(0), st(1), pcs(2), ne(3), n(4), me(5), m(6), ze(7), z(8), rl(9), rh(10), i(11)]
  (.let_ "rr" (.mul64 (v# 9) (v# 8))
  -- Pack shared `[rr, st, pcs, n, ze, z, rl, rh]` cleanly by letting them sit beneath the table loads:
  -- Actually let's rebind `[rr, st, pcs, n, ze, z, rl, rh]` via a tiny let-block? No, even cleaner:
  -- sin pair at `i << 2`
  (.note (.rem "\nsin(a + r): the table row of i.") <|
   .let_ "idx" (.shl (v# 11) 2)
  -- [idx(0), rr(1), st(2), pcs(3), ne(4), n(5), me(6), m(7), ze(8), z(9), rl(10), rh(11), i(12)]
  (.unpack (names := ["sh", "sl"])
    (.let_ "rh" (v# 11) (.let_ "rl" (v# 11) (.let_ "z" (v# 11) (.let_ "ze" (v# 11) (.let_ "n" (v# 9)
    (.let_ "pcs" (v# 8) (.let_ "st" (v# 8) (.let_ "rr" (v# 8)
      (.let_ "sh" (.ofBits64 (.table "" ws (v# 8)))
      (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 9) (.word (1#32)))))
      (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 10) (.word (2#32)))))
      (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 11) (.word (3#32)))))
        c64TabPartIR))))))))))))
  -- [sl(0), sh(1), idx(2), rr(3), st(4), pcs(5), ne(6), n(7), me(8), m(9), ze(10), z(11), rl(12), rh(13), i(14)]
  -- cos pair: entry `i + 64` is `ch, cl, -sh, -sl` of entry `i` (`tabRot`), read from the row of
  -- entry `i` at `idx`; `idx2`, the index of entry `i + 64`, stays unread and is not printed
  (.note (.rem
       "\ncos(a + r): entry i + 64, read from row i as (ch, cl, -sh, -sl).") <|
   .let_ "idx2" (.shl (.iadd (v# 14) (.word 64#32)) 2)
  -- [idx2(0), sl(1), sh(2), idx(3), rr(4), st(5), pcs(6), ne(7), n(8), me(9), m(10), ze(11), z(12), rl(13), rh(14), i(15)]
  (.unpack (names := ["ch", "cl"])
    (.let_ "rh" (v# 14) (.let_ "rl" (v# 14) (.let_ "z" (v# 14) (.let_ "ze" (v# 14) (.let_ "n" (v# 12)
    (.let_ "pcs" (v# 11) (.let_ "st" (v# 11) (.let_ "rr" (v# 11)
      (.let_ "sh" (.ofBits64 (.table "" ws (.iadd (v# 11) (.word (2#32)))))
      (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 12) (.word (3#32)))))
      (.let_ "ch" (.ofBits64 (.xor (.table "" ws (v# 13)) (.word 0x8000000000000000#64)))
      (.let_ "cl" (.ofBits64
        (.xor (.table "" ws (.iadd (v# 14) (.word (1#32)))) (.word 0x8000000000000000#64)))
        c64TabPartIR))))))))))))
  -- [cl(0), ch(1), idx2(2), sl(3), sh(4), ...]
  -- Fast2Sum renormalization + 1-division quotient:
  -- sh': [sh'(0), cl(1), ch(2), idx2(3), sl(4), sh(5), ...]
  (.note (.rem
       "\nFast2Sum both, divide once: q = shp*inv, then correct by the remainder.") <|
   .let_ "shp" (.add64 (v# 4) (v# 3))
  -- sl': [sl'(0), sh'(1), cl(2), ch(3), idx2(4), sl(5), sh(6), ...]
  (.let_ "slp" (.add64 (.sub64 (v# 5) (v# 0)) (v# 4))
  -- ch': [ch'(0), sl'(1), sh'(2), cl(3), ch(4), ...]
  (.let_ "chp" (.add64 (v# 3) (v# 2))
  -- cl': [cl'(0), ch'(1), sl'(2), sh'(3), cl(4), ch(5), ...]
  (.let_ "clp" (.add64 (.sub64 (v# 4) (v# 0)) (v# 3))
  -- inv: [inv(0), cl'(1), ch'(2), sl'(3), sh'(4), ...]
  (.let_ "inv" (.div64 (.f64 wTanOne) (v# 1))
  -- q: [q(0), inv(1), cl'(2), ch'(3), sl'(4), sh'(5), ...]
  (.let_ "q" (.mul64 (v# 4) (v# 0))
  -- t: [t(0), q(1), inv(2), cl'(3), ch'(4), sl'(5), sh'(6), ...]
  (.let_ "t" (.fma64 (.neg64 (v# 0)) (v# 3) (v# 5))
  -- t2: [t2(0), t(1), q(2), inv(3), cl'(4), ch'(5), sl'(6), sh'(7), ...]
  (.let_ "t2" (.fma64 (.neg64 (v# 1)) (v# 3) (.add64 (v# 0) (v# 5)))
    (.tcons (v# 2) (.tcons (.mul64 (v# 0) (v# 3)) .tnil))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem tanPairIR_eval {ws : List (BitVec 64)} (hw : tabRot ws = true) {Γ : List Ty}
    (i : BitVec 32) (rh rl : Binary64) (ρ : Env Γ) :
    (tanPairIR ws (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons rl (.cons rh (.cons i ρ))) =
        ((tanPair (c64FKP ws) i rh rl).1, (tanPair (c64FKP ws) i rh rl).2, ()) := by
  obtain ⟨h0, h1, h2, h3⟩ := tabRot_get hw i
  simp only [tanPairIR, c64TabPartIR, Exp.evalP, Env.pushT, List.reverseAux, Env.get,
    tanPair, tanQ, c64FKP, c64FKS, h0, h1, h2, h3]

/-- The faithful kernel as a program, in the context `[rl, rh, i, …]`: shares the `r`-only
polynomials and starts `q = sh / ch` before `sl` and `cl` complete. -/
def tanKerIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem
      "sin, cos of a + r (a = i*pi/128), then the quotient. First the terms in r only.") <|
  .let_ "z" (.mul64 (v# 1) (v# 1))
  (.let_ "ze" (.fma64 (v# 2) (v# 2) (.neg64 (v# 0)))
  (.let_ "m" (.mul64 (v# 3) (v# 1))
  (.let_ "me" (.fma64 (v# 4) (v# 2) (.neg64 (v# 0)))
  (.let_ "n" (.mul64 (v# 1) (.f64 wS1))
  (.let_ "ne" (.fma64 (v# 2) (.f64 wS1) (.neg64 (v# 0)))
  (.let_ "pcs" (.mul64 (.mul64 (v# 5) (v# 5))
      (.fma64 (v# 5) (.fma64 (v# 5) (.f64 wC4) (.f64 wC3)) (.f64 wC2)))
  (.let_ "st" (.add64 (.add64
      (.mul64 (v# 4) (.mul64 (v# 6) (.fma64 (v# 6) (.fma64 (v# 6) (.f64 wS4) (.f64 wS3)) (.f64 wS2))))
      (.fma64 (.add64 (v# 3) (.mul64 (v# 8) (v# 5))) (.f64 wS1) (.fma64 (v# 4) (.f64 wS1l) (v# 1))))
      (.mul64 (.mul64 (.f64 wNH) (v# 6)) (v# 7)))
  (.let_ "rr" (.mul64 (v# 9) (v# 8))
  (.note (.rem "\nsin(a + r): the table row of i.") <|
   .let_ "idx" (.shl (v# 11) 2)
  (.unpack (names := ["sh", "sl"])
    (.let_ "rh" (v# 11) (.let_ "rl" (v# 11) (.let_ "z" (v# 11) (.let_ "ze" (v# 11) (.let_ "n" (v# 9)
    (.let_ "pcs" (v# 8) (.let_ "st" (v# 8) (.let_ "rr" (v# 8)
      (.let_ "sh" (.ofBits64 (.table "" ws (v# 8)))
      (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 9) (.word (1#32)))))
      (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 10) (.word (2#32)))))
      (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 11) (.word (3#32)))))
        c64TabPartIR))))))))))))
  (.note (.rem "\ncos(a + r) = sin(a + pi/2 + r): the table entry i + 64.") <|
   .let_ "idx2" (.shl (.iadd (v# 14) (.word 64#32)) 2)
  (.unpack (names := ["ch", "cl"])
    (.let_ "rh" (v# 14) (.let_ "rl" (v# 14) (.let_ "z" (v# 14) (.let_ "ze" (v# 14) (.let_ "n" (v# 12)
    (.let_ "pcs" (v# 11) (.let_ "st" (v# 11) (.let_ "rr" (v# 11)
      (.let_ "sh" (.ofBits64 (.table "" ws (v# 8)))
      (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 9) (.word (1#32)))))
      (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 10) (.word (2#32)))))
      (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 11) (.word (3#32)))))
        c64TabPartIR))))))))))))
  -- [cl(0), ch(1), idx2(2), sl(3), sh(4), ...]
  -- q: [q(0), cl(1), ch(2), idx2(3), sl(4), sh(5), ...]
  (.note (.rem
       "\nq = sh/ch starts early; add the remainder of q over ch + cl.") <|
   .let_ "q" (.div64 (v# 4) (v# 1))
  -- t: [t(0), q(1), cl(2), ch(3), idx2(4), sl(5), sh(6), ...]
  (.let_ "t" (.fma64 (.neg64 (v# 0)) (v# 2) (v# 5))
  -- t2: [t2(0), t(1), q(2), cl(3), ch(4), idx2(5), sl(6), sh(7), ...]
  (.let_ "t2" (.fma64 (.neg64 (v# 1)) (v# 2) (.add64 (v# 0) (v# 5)))
    (.add64 (v# 2) (.div64 (v# 0) (.add64 (v# 4) (v# 3)))))))))))))))))))

set_option maxRecDepth 100000 in
theorem tanKerIR_eval (ws : List (BitVec 64)) : D1KerIR (tanKerIR ws) (tanKer (c64FKP ws)) := by
  intro Γ i rh rl ρ
  simp only [tanKerIR, c64TabPartIR, Exp.evalP, Env.pushT, List.reverseAux, Env.get,
    tanKer, tanQ0, c64FKP, c64FKS]

/-- The faithful `tan` on a table: the `sin` family's program with the kernel `tanKerIR`, printed
once as the C function `tan_p0_kernel`. -/
def tanFn (name : String) (ws : List (BitVec 64)) : Fn1D :=
  d1Fn name (d1CWIR (kerCall "tan_p0_kernel" (tanKerIR ws))) (kerCall "tan_p0_kernel" (tanKerIR ws))

/-- **The faithful binary64 `tan`.** -/
theorem tanFn_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (name : String) :
    TanSpec64 (tanFn name T.ws).run 0 := by
  have hk : D1KerIR (kerCall "tan_p0_kernel" (tanKerIR T.ws)) (tanKer (c64FKP T.ws)) :=
    kerCall_eval _ (tanKerIR_eval T.ws)
  have e : (tanFn name T.ws).run = d1SinG d1CWF (tanKer (c64FKP T.ws)) :=
    funext (d1Fn_run (d1CWIR_eval hk) hk name)
  rw [e]
  exact tanG_spec c64CW_ok (tanKer_ok (c64FKP_ok hok hcr)) le_rfl

end Mathri.Tan
