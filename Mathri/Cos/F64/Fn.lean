/-
The binary64 `cos` of the faithful family, from the `sin` family's reductions and kernels:
`cos x = sin(x + π/2)`, and `x + π/2 = (K + 64)·π/128 + r` for the reduction `x = Kπ/128 + r`, so
each `sin` kernel run at the table entry `K + 64` is a `cos` kernel with the same promise
(`cosKer`). As a Lean model of the program:

    ux = bits(x); ax = ux & 0x7fff…
    ax not finite        → NaN
    |x| < 2^-27          → 1                                       (`d1_cos_tiny`)
    |x| < 2^30           → kernel(k + 64, rh, rl) of Cody–Waite
    otherwise            → kernel(k + 64, rh, rl) of Payne–Hanek on |x|   (`cos` is even)

`|cos x| ≥ 2^-61`, which the kernels ask, is `d1_cos_lower`. The program runs the `sin` family's
MathriIR parts (`Mathri.Sin.F64.FnIR`): its kernel calls pass `k + 64` (`kerCallAt`), and Payne–Hanek
reads `ax` in place of `ux`, so that it never negates.
-/
module

public import Mathri.Sin.F64.FnIR
import Mathri.Cos.F64.Lower
public import Mathri.Cos.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats

/-- The table index `i + 64` of a reduction to `K` is that of `K + 64`. -/
theorem idx_add64 {i : BitVec 32} {K : ℤ} (hi : (i.toNat : ℤ) % 256 = K % 256) :
    ((i + 64#32).toNat : ℤ) % 256 = (K + 64) % 256 := by
  rw [BitVec.toNat_add, show (64#32).toNat = 64 from rfl]
  have := i.isLt
  omega

/-- **A `sin` kernel at `K + 64` is a `cos` kernel**: the reduction `x = Kπ/128 + r` and
`|cos x| ≥ 2^-61` give `cos x` within the kernel's `2^p` ulps. -/
theorem cosKer {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε : ℝ}
    (hk : D1KerOK ker p ε) {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (hl : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤ ε * |x - K * Real.pi / 128| + 1 / 2 ^ 125)
    (hlow : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    Fin64 (ker (i + 64#32) rh rl) ∧
      |val (ker (i + 64#32) rh rl) - Real.cos x| ≤ 2 ^ p * ulp (Real.cos x) := by
  have h := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128) (idx_add64 hi) frh frl hh hl hrh0
    (by congr 1; push_cast; ring) hr hred (by rwa [Real.sin_add_pi_div_two])
  rwa [Real.sin_add_pi_div_two] at h

/-- `1` is faithful for `cos x`, `|x| < 2^-26`. -/
theorem d1_cos_tiny {x : ℝ} (hx : |x| < 1 / 2 ^ 26) : |1 - Real.cos x| ≤ ulp (Real.cos x) := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := Real.cos_le_one x
  have hx2 : x ^ 2 < 1 / 2 ^ 52 := by
    rw [← sq_abs]
    have := abs_nonneg x
    calc |x| ^ 2 < (1 / 2 ^ 26) ^ 2 := by gcongr
      _ = 1 / 2 ^ 52 := by norm_num
  have hu : (2 : ℝ) ^ ((-1 : ℤ) - 52) ≤ ulp (Real.cos x) :=
    ulp_ge_pow (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
  rw [abs_of_nonneg (by linarith)]
  norm_num at hu
  linarith

/-- The whole function, for a Cody–Waite reduction `cw` (`D1CWOK`) and a kernel `ker`
(`D1KerOK`), both of the `sin` family. -/
def d1CosG (cw : Binary64 → Binary64 × Binary64 × Binary64)
    (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x7ff0000000000000#64).toNat then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3e40000000000000#64).toNat then ExecFloat.Binary.ofNatBits wONE
    else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x41d0000000000000#64).toNat then
      ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cw x).1)).setWidth 32 + 64#32)
        (cw x).2.1 (cw x).2.2
    else ker ((d1PHR x).1 + 64#32) (d1PHR x).2.1 (d1PHR x).2.2
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

set_option maxRecDepth 10000 in
/-- **The model is a `cos` within `2^p` ulps** for every `sin` kernel within `2^p` ulps, from a
reduction at least as precise as the kernel asks. -/
private theorem d1CosG_spec {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε : ℝ} (hcw : D1CWOK cw ε)
    (hk : D1KerOK ker p ε) (hε : 1 / 2 ^ 62 ≤ ε) (hp : 0 ≤ p) : CosSpec64 (d1CosG cw ker) p := by
  have hp1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have hax : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    intro x
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e40000000000000#64).toNat = 996 * 2 ^ 52 := rfl
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have e27 : (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 := by norm_num
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    unfold d1CosG
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    rw [hax, c1, c2, c3]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52
    · -- tiny
      simp only [ht, ↓reduceIte]
      have := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
      rw [e27] at this
      have ht := d1_cos_tiny (this.trans (by norm_num))
      have hu : 0 ≤ ulp (Real.cos (val x)) := (abs_nonneg _).trans ht
      obtain ⟨f1, v1⟩ := d5_one
      rw [v1]; push_cast
      exact ⟨f1, ht.trans (le_mul_of_one_le_left hu hp1)⟩
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rw [e27] at hlo
    have hlow := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
    by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52
    · -- Cody–Waite
      simp only [hc, ↓reduceIte]
      have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
      rw [e30] at hhi
      obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := hcw hx hlo hhi
      refine cosKer hk (K := K) ?_ frh frl hh hl hrh0 hr hred hlow
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have := toNatBits_lt64 (cw x).1
      omega
    -- Payne–Hanek, on `|x|`
    simp only [hc, ↓reduceIte]
    have hlo30 := (le_abs_of_word hx (T := 1053) (by norm_num) (by omega)).1
    rw [e30] at hlo30
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := d1PH_spec hx hlo30
    replace hl : |val (d1PHR x).2.2| ≤ 1 / 2 ^ 50 * |val (d1PHR x).2.1| + 1 / 2 ^ 70 := by
      have := abs_nonneg (val (d1PHR x).2.1); linarith
    replace hred : |val (d1PHR x).2.1 + val (d1PHR x).2.2 - (|val x| - K * Real.pi / 128)| ≤
        ε * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 125 := by
      have := abs_nonneg (|val x| - K * Real.pi / 128)
      have := mul_le_mul_of_nonneg_right hε this
      linarith
    rw [← Real.cos_abs] at hlow ⊢
    exact cosKer hk hidx frh frl hh hl hrh0 hr hred hlow
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    unfold d1CosG
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1]
    simp only [hf1, ↓reduceIte]
    decide

/-! ## The program -/

/-- A kernel program as a call of the C function `name` on `i + off, rh, rl`: the `sin` kernel
`name` serves `cos` at `off = 64`, printed once for both. -/
def kerCallAt (name : String) (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (off : BitVec 32) : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 := fun {_} =>
  .call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) name .hot (kerIR (Γ := []))
    (.tcons (.iadd (v# 2) (.word off))
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

theorem kerCallAt_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (name : String) (off : BitVec 32)
    (h : D1KerIR kerIR ker) : D1KerIR (kerCallAt name kerIR off) (fun i => ker (i + off)) := by
  intro Γ i rh rl ρ
  simp only [kerCallAt, Exp.evalP, Env.get, Env.pushT]
  exact h (i + off) rh rl .nil

set_option maxRecDepth 100000 in
/-- Payne–Hanek with any word in place of `ux`: the sign test reads that word. -/
theorem d1PHIR_eval_ux {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (x : Binary64)
    (ux : BitVec 64) :
    (d1PHIR kerIR).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons ux (.cons x .nil))) =
      if ux.toNat < (0x8000000000000000#64).toNat then
        ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2
      else -ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2 := by
  simp only [d1PHIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hk]
  rfl

/-- The whole program, for a Cody–Waite program (with its kernel) and a kernel program: the `sin`
family's dispatch with `ax` in both word slots, and `1` below `2^-27`. -/
def d1CosIR (cwIR : Exp [.u64, .u64, .f64] .f64)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) : Exp [.f64] .f64 :=
  .note (.rem "cos is even; ax is the word of |x|") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.let_ "a" (v# 0)
    (.ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
      (.note (.rem
          "\nNaN and infinities give NaN; below 2^-27 the result is 1;\nCody-Waite reduction \
              below 2^30, else Payne-Hanek") <|
       .ite (.ult (v# 0) (.word (0x3e40000000000000#64))) (.f64 wONE)
        (.ite (.ult (v# 0) (.word (0x41d0000000000000#64))) cwIR (d1PHIR kerIR)))
      (.flag .invalid (v# 2) (.ofBits64 (.word (0x7ff8000000000000#64))))))

/-- The function of a Cody–Waite program and a kernel program. -/
def d1CosFn (name : String) (cwIR : Exp [.u64, .u64, .f64] .f64)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) : Fn1D :=
  ⟨name, d1CosIR cwIR kerIR⟩

private theorem d1CosFn_run {cwIR : Exp [.u64, .u64, .f64] .f64}
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {cw : Binary64 → Binary64 × Binary64 × Binary64} {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hc : D1CWIR cwIR cw (fun i => ker (i + 64#32))) (hk : D1KerIR kerIR (fun i => ker (i + 64#32)))
    (name : String) (x : Binary64) : (d1CosFn name cwIR kerIR).run x = d1CosG cw ker x := by
  unfold d1CosFn Fn1D.run Exp.eval d1CosIR
  simp only [Exp.evalP, Env.get, d1PHIR_eval_ux hk, decide_eq_true_eq]
  rw [hc]
  unfold d1CosG
  have hs : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat ≥
      (0x8000000000000000#64).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.not_le.2 (lt_of_le_of_lt Nat.and_le_right (by decide))
  simp only [not_le.1 hs, ↓reduceIte]

/-- **The program is a `cos` within `2^p` ulps** for a `sin` kernel within `2^p` ulps and a
reduction as precise as it asks. -/
theorem d1CosFn_spec {cwIR : Exp [.u64, .u64, .f64] .f64}
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {cw : Binary64 → Binary64 × Binary64 × Binary64} {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    {p : ℤ} {ε : ℝ} (hc : D1CWIR cwIR cw (fun i => ker (i + 64#32)))
    (hk : D1KerIR kerIR (fun i => ker (i + 64#32))) (hcw : D1CWOK cw ε) (hok : D1KerOK ker p ε)
    (hε : 1 / 2 ^ 62 ≤ ε) (hp : 0 ≤ p) (name : String) : CosSpec64 (d1CosFn name cwIR kerIR).run p := by
  have e : (d1CosFn name cwIR kerIR).run = d1CosG cw ker := funext (d1CosFn_run hc hk name)
  rw [e]; exact d1CosG_spec hcw hok hε hp

end Mathri.Cos
