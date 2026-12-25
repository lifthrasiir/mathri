/-
Single-shifter, signed-`x` fast path for binary64 `sinpi` and `cospi` (`p0`, `p2`, `p9`, `p26`,
`cr`, `in`, both with FMA and without FMA); `Mathri.Pi.F64.FastTan` reuses it for `tanpi`:

For `2^-60 ≤ |x| < 2^43` (`ax - 0x3c30000000000000 < 0x0670000000000000`, one branch):
  kf   = x + 1.5·2^45          (rounds x to the nearest multiple K/128, |K| ≤ 2^50)
  t128 = x - (kf - 1.5·2^45)   (exact, |t128| ≤ 1/256, 128·t128 is a multiple of 2^-105)
  i    = (uint32_t)bits(kf)    (i ≡ K mod 256 in two's complement)
  if |t128| == 0 ∧ (i & 63) == 0: exact table (with IEEE zero sign for sinpi integers)
  else:
    rh + rl ≈ t128·π = (128·t128)·(π/128)  (bit-for-bit equal to ppDD / ppnDD / ppn1DD on 128·t128)
    run the sin kernel directly at i (sinpi) or i + 64 (cospi) — no fabs, no final sign XOR!

Outside `[2^-60, 2^43)`, a `.cold` call delegates to the existing verified program.
-/
module

public import Mathri.Pi.F64.FastDD
public import Mathri.Pi.F64.FastRed
public import Mathri.Pi.F64.Fn
public import Mathri.Pi.F64.Red
public import Mathri.Pi.F64.Spec
public import Mathri.Pi.F64.CR.Fn
public import Mathri.Pi.F64.CR.Spec
public import Mathri.Pi.F64.CR.NoFma
public import Mathri.Pi.F64.NoFma
public import Mathri.Pi.F64.NoFma.Red
public import Mathri.Pi.F64.NoFma.Short
public import Mathri.Pi.F64.IN.Fn
public import Mathri.Pi.F64.IN.Spec
public import Mathri.Pi.F64.IN.NoFma
import Mathri.Real.PiBounds
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Cos Mathri.F64 Mathri.NoFma Mathri.TMD FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## MathriIR builders and soundness theorems -/

/-- Exact value IR in context `[i, t128, kf, ax, ux, x]`. -/
def ppExactValIR (cos : Bool) : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  if cos then
    .note (.rem "cospi at a multiple of 1/2: +-1 or 0 from a table.") <|
    .ofBits64 (.table "" (ppTab .cos) (.and (.shr (v# 0) 6) (.word 3#32)))
  else
    .note (.rem "sinpi at a multiple of 1/2: at an integer a zero with the sign of x (IEEE), at a") <|
    .note (.rem "half-integer +-1 from a table.") <|
    .ite (.eq (.and (v# 0) (.word 64#32)) (.word 0#32))
      (.ofBits64 (.and (v# 4) (.word 0x8000000000000000#64)))
      (.ofBits64 (.table "" (ppTab .sin) (.and (.shr (v# 0) 6) (.word 3#32))))

/-- Double-double IR on `t128` in `v# 1` and `i` in `v# 0`, passing `[rl, rh, i, ...]` to `k`. -/
def dd128FmaIR {Γ : List Ty} (k : Exp (.f64 :: .f64 :: .u32 :: .f64 :: Γ) .f64) :
    Exp (.u32 :: .f64 :: Γ) .f64 :=
  -- [rh, i, t128, …]
  .note (.rem "t*pi as a double-double rh + rl (rl by FMA).") <|
  .let_ "rh" (.mul64 (v# 1) (.f64 wPI)) <|
  -- [rl, rh, i, t128, …]
  .let_ "rl" (.fma64 (v# 2) (.f64 wPI2) (.fma64 (v# 2) (.f64 wPI) (.neg64 (v# 0)))) k

/-- NoFma double-double IR on `t128` in `v# 1` and `i` in `v# 0`, passing `[rl, rh, i, ...]` to `k`. -/
def dd128NfIR {Γ : List Ty}
    (k : Exp (.f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: .f64 :: Γ) .f64) :
    Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "t*pi as a double-double rh + rl without FMA: split both factors into high and low") <|
  .note (.rem "parts, so that the product of the high parts is exact.") <|
  .let_ "p" (.mul64 (hiIR (.f64 wPI) 27) (hiIR (v# 1) 26)) <|
  .let_ "l" (.add64 (.add64 (.mul64 (hiIR (.f64 wPI) 27) (.sub64 (v# 2) (hiIR (v# 2) 26)))
      (.mul64 (.sub64 (.f64 wPI) (hiIR (.f64 wPI) 27)) (v# 2))) (.mul64 (v# 2) (.f64 wPI2))) <|
  .let_ "i" (v# 2) <|
  .let_ "rh" (.add64 (v# 2) (v# 1)) <|
  .let_ "rl" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) k

/-- Short NoFma `rh = t128 * wPI, rl = -0` IR on `t128` in `v# 1` and `i` in `v# 0`. -/
def dd128ShortIR {Γ : List Ty} (k : Exp (.f64 :: .f64 :: .u32 :: .f64 :: Γ) .f64) :
    Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "Short reduction: t*pi as one product, the low part -0.") <|
  .let_ "rh" (.mul64 (v# 1) (.f64 wPI)) <|
  .let_ "rl" (.f64 wNZ) k

/-- Hot/cold wrapper for `sinpi` / `cospi` (`Fn1D`). -/
def fastPiIR (cos : Bool) (restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64)
    (slowName : String) (slowBody : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x]
  .note (.rem "For 2^-60 <= |x| < 2^43: x = K/128 + t128 with |t128| <= 1/256, computed exactly") <|
  .note (.rem "(i = K mod 2^32). The result: the kernel at entry i (sinpi) or i + 64 (cospi).") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  -- [ax, ux, x]
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (.isub (v# 0) (.word wLoPi)) (.word wSpanPi))
    (-- [kf, ax, ux, x]
     .let_ "kf" (.add64 (v# 2) (.f64 wC45)) <|
     -- [t128, kf, ax, ux, x]
     .let_ "t128" (.sub64 (v# 3) (.sub64 (v# 0) (.f64 wC45))) <|
     -- [i, t128, kf, ax, ux, x]
     .let_ "i" (.trunc (.bits64 (v# 1))) <|
     .ite (.ult (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
         (.zext (.and (v# 0) (.word 63#32)))) (.word 1#64))
       (.note (.rem "x is a multiple of 1/2: the result is exact.") (ppExactValIR cos))
       restIR)
    (.note (.rem "\nSmall, large or non-finite x: the general program.") <|
      .call (ps := [.f64]) (params := ["x"]) slowName .cold slowBody (.tcons (v# 2) .tnil))

/-- Hot/cold wrapper for `sinpi_in` / `cospi_in` (`Fn1DI`). -/
def fastPiInIR (cos : Bool) (restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64)
    (slowName : String) (slowBody : Exp [.f64] (.tup [.f64, .f64])) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "For 2^-60 <= |x| < 2^43: x = K/128 + t128 with |t128| <= 1/256, computed exactly") <|
  .note (.rem "(i = K mod 2^32). The kernel is taken at table entry i (sinpi) or i + 64 (cospi).") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (.isub (v# 0) (.word wLoPi)) (.word wSpanPi))
    (.let_ "kf" (.add64 (v# 2) (.f64 wC45)) <|
     .let_ "t128" (.sub64 (v# 3) (.sub64 (v# 0) (.f64 wC45))) <|
     .let_ "i" (.trunc (.bits64 (v# 1))) <|
     .ite (.ult (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
         (.zext (.and (v# 0) (.word 63#32)))) (.word 1#64))
       (.note (.rem "x is a multiple of 1/2: both ends are the exact value.") <|
         .let_ "y" (ppExactValIR cos) (.tcons (v# 0) (.tcons (v# 0) .tnil)))
       (.note (.rem "Otherwise the ends around the kernel value c (e: its bits).") <|
         .let_ "c" restIR (.let_ "e" (.bits64 (v# 0)) endsSIR)))
    (.note (.rem "\nSmall, large or non-finite x: the general program.") <|
      .call (ps := [.f64]) (params := ["x"]) slowName .cold slowBody (.tcons (v# 2) .tnil))

/-- Helper: `FastRest1` evaluates a rest in `[i, t128, kf, ax, ux, x]`. -/
def FastRestOK (restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64)
    (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64) : Prop :=
  ∀ (i : BitVec 32) (t128 kf : Binary64) (ax ux : BitVec 64) (x : Binary64),
    restIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t128 (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) = rest ux i t128

private theorem ppExactValIR_eval (cos : Bool) (i : BitVec 32) (t128 kf : Binary64) (ax ux : BitVec 64)
    (x : Binary64) :
    (ppExactValIR cos).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t128 (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) =
    ppExactVal cos ux i := by
  cases cos <;>
    simp only [ppExactValIR, ppExactVal, Exp.evalP, Env.get, decide_eq_true_eq,
      Bool.false_eq_true, ↓reduceIte, ppTab, List.length_cons, List.length_nil]

/-- Strip a leading `"mathri_"` so `.call` helper names don't trigger the printer's double-prefix check. -/
def slowTag (name sfx : String) : String :=
  (name.replace "mathri_" "") ++ sfx

private theorem fastPiIR_eval (cos : Bool) {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {rest : BitVec 64 → BitVec 32 → Binary64 → Binary64} (hr : FastRestOK restIR rest)
    (name slowName : String) (slowBody : Exp [.f64] .f64) (x : Binary64) :
    (Fn1D.mk name (fastPiIR cos restIR slowName slowBody)).run x =
      let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let ax := ux &&& 0x7fffffffffffffff#64
      if (ax - wLoPi).toNat < wSpanPi.toNat then
        let t128 := (ppRed45 x).1
        let i := ppIdx (ppRed45 x).2
        if ppExact t128 i then ppExactVal cos ux i else rest ux i t128
      else (Fn1D.mk name slowBody).run x := by
  unfold Fn1D.run Exp.eval fastPiIR
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  rw [hr, ppExactValIR_eval]
  rfl

private theorem fastPiInIR_eval (cos : Bool) {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {rest : BitVec 64 → BitVec 32 → Binary64 → Binary64} (hr : FastRestOK restIR rest)
    (name slowName : String) (slowBody : Exp [.f64] (.tup [.f64, .f64])) (x : Binary64) :
    (Fn1DI.mk name (fastPiInIR cos restIR slowName slowBody)).run x =
      let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let ax := ux &&& 0x7fffffffffffffff#64
      if (ax - wLoPi).toNat < wSpanPi.toNat then
        let t128 := (ppRed45 x).1
        let i := ppIdx (ppRed45 x).2
        if ppExact t128 i then (ppExactVal cos ux i, ppExactVal cos ux i)
        else endsSF (rest ux i t128) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rest ux i t128)))
      else (Fn1DI.mk name slowBody).run x := by
  unfold Fn1DI.run Exp.eval fastPiInIR
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq, endsSIR_eval]
  rw [hr, ppExactValIR_eval]
  by_cases h1 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2)
    · have h2' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x - (x + ExecFloat.Binary.ofNatBits wC45 - ExecFloat.Binary.ofNatBits wC45))) &&&
          0x7fffffffffffffff#64 |||
          (BitVec.setWidth 32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + ExecFloat.Binary.ofNatBits wC45))) &&& 63#32).setWidth 64).toNat <
          (1#64).toNat := h2
      simp only [h2, h2', ↓reduceIte]; rfl
    · have h2' : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x - (x + ExecFloat.Binary.ofNatBits wC45 - ExecFloat.Binary.ofNatBits wC45))) &&&
          0x7fffffffffffffff#64 |||
          (BitVec.setWidth 32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + ExecFloat.Binary.ofNatBits wC45))) &&& 63#32).setWidth 64).toNat <
          (1#64).toNat := h2
      simp only [h2, h2', ↓reduceIte]; rfl
  · simp only [h1, ↓reduceIte]; rfl

/-! ## Generic soundness for `p<p>`, `cr`, and `in` -/

private theorem ulp_nonneg64 (v : ℝ) : 0 ≤ ulp v :=
  le_trans (mul_nonneg (two_zpow_pos _).le (abs_nonneg v)) (ulp_ge v)

private theorem enclX_exact {r : Binary64} {v : ℝ} (hf : Fin64 r) (hv : val r = v) : EnclX r r v :=
  ⟨by rw [← hv]; exact encl_self hf, fun h => absurd rfl h,
    fun h _ h0 => by rw [← hv, h0] at h; exact absurd h (lt_irrefl 0),
    fun h _ h0 => by rw [← hv, h0] at h; exact absurd h (lt_irrefl 0)⟩

private theorem not_special_of_not_half (cos : Bool) {v : ℝ} (hn2 : ∀ n : ℤ, 2 * v ≠ n) :
    ¬ pifSpecial (ppFnOf cos) |v| := by
  cases cos
  · rintro ⟨n, hn⟩
    rcases abs_choice v with h | h
    · exact hn2 (2 * n) (by push_cast; linarith only [h, hn])
    · exact hn2 (-2 * n) (by push_cast; linarith only [h, hn])
  · rintro ⟨n, hn⟩
    rcases abs_choice v with h | h
    · exact hn2 (2 * n + 1) (by push_cast; linarith only [h, hn])
    · exact hn2 (-(2 * n + 1)) (by push_cast; linarith only [h, hn])

private theorem not_exactPt_of_not_half (cos : Bool) {v : ℝ} (hn2 : ∀ n : ℤ, 2 * v ≠ n) :
    ¬ pifExactPt (ppFnOf cos) |v| := by
  cases cos
  · rintro ⟨n, hn⟩
    rcases abs_choice v with h | h
    · exact hn2 n (by linarith only [h, hn])
    · exact hn2 (-n) (by push_cast; linarith only [h, hn])
  · rintro ⟨n, hn⟩
    rcases abs_choice v with h | h
    · exact hn2 n (by linarith only [h, hn])
    · exact hn2 (-n) (by push_cast; linarith only [h, hn])

/-- **Generic `p<p>` soundness** for fast `sinpi` / `cospi` (FMA, NoFma, or short NoFma). -/
theorem fastPiP_spec (cos : Bool) {p : ℤ} {ε : ℝ}
    {dd : Binary64 → Binary64 × Binary64}
    (hdd : ∀ {t128 : Binary64}, Fin64 t128 → |val t128| ≤ 1 / 256 →
      (∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) →
      Fin64 (dd t128).1 ∧ Fin64 (dd t128).2 ∧ |val (dd t128).1| ≤ 1 / 80 ∧
      |val (dd t128).2| ≤ 1 / 2 ^ 50 * |val (dd t128).1| + 1 / 2 ^ 70 ∧
      (val (dd t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (dd t128).1|) ∧
      |val (dd t128).1 + val (dd t128).2 - val t128 * Real.pi| ≤
        ε * |val t128 * Real.pi| + 1 / 2 ^ 125)
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerOK ker p ε)
    {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    (hr : FastRestOK restIR (fun _ i t128 => ker (if cos then i + 64#32 else i) (dd t128).1 (dd t128).2))
    (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run (some p)) (name slowName : String) :
    PiSpec64 (ppFnOf cos) (Fn1D.mk name (fastPiIR cos restIR slowName slow.body)).run (some p) := by
  have hev := fun x => fastPiIR_eval cos hr name slowName slow.body x
  have hslow_eq : (Fn1D.mk name slow.body).run = slow.run := rfl
  cases cos
  · -- `sinpi`
    refine ⟨fun x hx hni => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rw [hev x, hslow_eq]; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hfast hex
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        obtain ⟨hf, -⟩ := (ppExactVal_spec false hx ft vt hidx htb hex).1 rfl
        have ⟨f', v'⟩ := hf hni
        exact ⟨f', by rw [v', sub_self, abs_zero]; exact mul_nonneg (two_zpow_pos p).le (ulp_nonneg64 _)⟩
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
        set t128 := (ppRed45 x).1
        obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hdd ft htb hz
        have hX : Real.sin (Real.pi * val x) = Real.sin (K * Real.pi / 128 + val t128 * Real.pi) := by
          congr 1; rw [vt]; ring
        have hrb : |val t128 * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [htb, Real.pi_pos]
        have hlow := sin_pi_lower64_signed (onGrid_val hx) hlo hni
        exact hk hidx frh frl hh hl hrh0 hX hrb hred hlow
      · exact hslow.1 x hx hni
    · rw [hev x, hslow_eq]; dsimp only
      by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
      · simp only [hfast, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
          (ppExact45_iff ft vt hidx htb).2 ⟨2 * n, by push_cast; linarith only [hn]⟩
        simp only [hex, ↓reduceIte]
        exact ((ppExactVal_spec false hx ft vt hidx htb hex).1 rfl).2 n hn
      · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
    · rw [hev x, hslow_eq]; dsimp only
      have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat <
          wSpanPi.toNat := by
        have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
        have hlt := toNatBits_lt64 x
        rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
        omega
      simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2 x hnf
  · -- `cospi`
    refine ⟨fun x hx hnh => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rw [hev x, hslow_eq]; dsimp only
      simp only [↓reduceIte]
      split_ifs with hfast hex
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        obtain ⟨hf, -⟩ := (ppExactVal_spec true hx ft vt hidx htb hex).2 rfl
        have ⟨f', v'⟩ := hf hnh
        exact ⟨f', by rw [v', sub_self, abs_zero]; exact mul_nonneg (two_zpow_pos p).le (ulp_nonneg64 _)⟩
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
        set t128 := (ppRed45 x).1
        obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hdd ft htb hz
        have hX : Real.sin (Real.pi * val x + Real.pi / 2) =
            Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t128 * Real.pi) := by
          congr 1; rw [vt]; push_cast; ring
        have hrb : |val t128 * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [htb, Real.pi_pos]
        have hlow : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val x + Real.pi / 2)| := by
          rw [Real.sin_add_pi_div_two]; exact cos_pi_lower64_signed (onGrid_val hx) hnh
        have hres := hk (Mathri.Cos.idx_add64 hidx) frh frl hh hl hrh0 hX hrb hred hlow
        rwa [Real.sin_add_pi_div_two] at hres
      · exact hslow.1 x hx hnh
    · rw [hev x, hslow_eq]; dsimp only
      by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
      · simp only [hfast, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
          (ppExact45_iff ft vt hidx htb).2 ⟨2 * n + 1, by push_cast; linarith only [hn]⟩
        simp only [hex, ↓reduceIte]
        exact ((ppExactVal_spec true hx ft vt hidx htb hex).2 rfl).2 n hn
      · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
    · rw [hev x, hslow_eq]; dsimp only
      have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat <
          wSpanPi.toNat := by
        have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
        have hlt := toNatBits_lt64 x
        rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
        omega
      simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2 x hnf

/-- **The main path on any rest.** A rest that is correctly rounded away from the exact results (`2x`
an integer) gives, with the table of exact results and a correctly rounded `slow` outside
`2^-60 ≤ |x| < 2^43`, a correctly rounded function. -/
theorem fastPiRest_spec (cos : Bool)
    {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {rest : BitVec 64 → BitVec 32 → Binary64 → Binary64} (hr : FastRestOK restIR rest)
    (hrest : ∀ {x t128 : Binary64} {i : BitVec 32} {K : ℤ}, Fin64 x → (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| →
      |val x| < 2 ^ 43 → (∀ n : ℤ, 2 * val x ≠ n) → (i.toNat : ℤ) % 256 = K % 256 → Fin64 t128 →
      val t128 = val x - (K : ℝ) / 128 → |val t128| ≤ 1 / 256 →
      (∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) →
      Fin64 (rest (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) i t128) ∧
        val (rest (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) i t128) =
          Model.roundAt fmt (if cos then Real.cos (Real.pi * val x) else Real.sin (Real.pi * val x)))
    (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run none) (name slowName : String) :
    PiSpec64 (ppFnOf cos) (Fn1D.mk name (fastPiIR cos restIR slowName slow.body)).run none := by
  have hev := fun x => fastPiIR_eval cos hr name slowName slow.body x
  have hslow_eq : (Fn1D.mk name slow.body).run = slow.run := rfl
  cases cos
  · refine ⟨fun x hx hni => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rw [hev x, hslow_eq]; dsimp only
      split_ifs with hfast hex
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        obtain ⟨hf, -⟩ := (ppExactVal_spec false hx ft vt hidx htb hex).1 rfl
        have ⟨f', v'⟩ := hf hni
        exact ⟨f', by rw [← v', roundAt_of_onGrid (onGrid_val f')]⟩
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
        have hn2 : ∀ n : ℤ, 2 * val x ≠ n := fun n h => hex ((ppExact45_iff ft vt hidx htb).2 ⟨n, h⟩)
        have h := hrest hx hlo hhi hn2 hidx ft vt htb hz
        simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
      · exact hslow.1 x hx hni
    · rw [hev x, hslow_eq]; dsimp only
      by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
      · simp only [hfast, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
          (ppExact45_iff ft vt hidx htb).2 ⟨2 * n, by push_cast; linarith only [hn]⟩
        simp only [hex, ↓reduceIte]
        exact ((ppExactVal_spec false hx ft vt hidx htb hex).1 rfl).2 n hn
      · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
    · rw [hev x, hslow_eq]; dsimp only
      have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat <
          wSpanPi.toNat := by
        have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
        have hlt := toNatBits_lt64 x
        rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
        omega
      simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2 x hnf
  · refine ⟨fun x hx hnh => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rw [hev x, hslow_eq]; dsimp only
      split_ifs with hfast hex
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        obtain ⟨hf, -⟩ := (ppExactVal_spec true hx ft vt hidx htb hex).2 rfl
        have ⟨f', v'⟩ := hf hnh
        exact ⟨f', by rw [← v', roundAt_of_onGrid (onGrid_val f')]⟩
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
        have hn2 : ∀ n : ℤ, 2 * val x ≠ n := fun n h => hex ((ppExact45_iff ft vt hidx htb).2 ⟨n, h⟩)
        have h := hrest hx hlo hhi hn2 hidx ft vt htb hz
        simp only [↓reduceIte] at h; exact h
      · exact hslow.1 x hx hnh
    · rw [hev x, hslow_eq]; dsimp only
      by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
      · simp only [hfast, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
          (ppExact45_iff ft vt hidx htb).2 ⟨2 * n + 1, by push_cast; linarith only [hn]⟩
        simp only [hex, ↓reduceIte]
        exact ((ppExactVal_spec true hx ft vt hidx htb hex).2 rfl).2 n hn
      · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
    · rw [hev x, hslow_eq]; dsimp only
      have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat <
          wSpanPi.toNat := by
        have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
        have hlt := toNatBits_lt64 x
        rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
        omega
      simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2 x hnf

/-- **Generic `cr` soundness** for fast `sinpi_cr` / `cospi_cr` (FMA or NoFma). -/
theorem fastPiCR_spec (cos : Bool)
    {dd : Binary64 → Binary64 × Binary64} {lam ε δ : ℝ}
    (hdd : ∀ {t128 : Binary64}, Fin64 t128 → |val t128| ≤ 1 / 256 →
      (∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) →
      Fin64 (dd t128).1 ∧ Fin64 (dd t128).2 ∧ |val (dd t128).1| ≤ 1 / 80 ∧
      |val (dd t128).2| ≤ 1 / 2 ^ 51 * |val (dd t128).1| + lam ∧
      (val (dd t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (dd t128).1|) ∧
      |val (dd t128).1 + val (dd t128).2 - val t128 * Real.pi| ≤
        ε * |val t128 * Real.pi| + δ)
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hk : ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
      Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + lam →
      (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → Real.sin X = Real.sin (K * Real.pi / 128 + r) →
      |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) → |val rh + val rl - r| ≤ ε * |r| + δ →
      1 / 2 ^ 61 ≤ |Real.sin X| →
      ¬ Fin64 (ker i rh rl) ∨ (Fin64 (ker i rh rl) ∧ val (ker i rh rl) = Model.roundAt fmt (Real.sin X)))
    {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    (hr : FastRestOK restIR (fun ux i t128 =>
      let k := ker (if cos then i + 64#32 else i) (dd t128).1 (dd t128).2
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
          (0x7ff0000000000000#64).toNat then k else accF cos ux))
    (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run none) (name slowName : String) :
    PiSpec64 (ppFnOf cos) (Fn1D.mk name (fastPiIR cos restIR slowName slow.body)).run none := by
  have hfin_test : ∀ k : Binary64,
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
        (0x7ff0000000000000#64).toNat ↔ Fin64 k := by
    intro k; unfold Fin64
    rw [fin_iff_word64, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 k),
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
    have := toNatBits_lt64 k; omega
  refine fastPiRest_spec cos hr ?_ slow hslow name slowName
  intro x t128 i K hx hlo hhi hn2 hidx ft vt htb hz
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hdd ft htb hz
  have hrb : |val t128 * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [htb, Real.pi_pos]
  have hacc := accCallP_eval cos (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil) rfl hx
    (by rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact hlo)
    (hhi.trans (by norm_num)) (not_special_of_not_half cos hn2)
  cases cos
  · dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hkf
    · have hX : Real.sin (Real.pi * val x) = Real.sin (K * Real.pi / 128 + val t128 * Real.pi) := by
        congr 1; rw [vt]; ring
      have hlow := sin_pi_lower64_signed (onGrid_val hx) hlo
        (fun n h => hn2 (2 * n) (by push_cast; linarith only [h]))
      rcases hk hidx frh frl hh hl hrh0 hX hrb hred hlow with hnf | hok
      · exact absurd ((hfin_test _).1 hkf) hnf
      · exact hok
    · exact hacc
  · dsimp only
    simp only [↓reduceIte]
    split_ifs with hkf
    · have hX : Real.sin (Real.pi * val x + Real.pi / 2) =
          Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t128 * Real.pi) := by
        congr 1; rw [vt]; push_cast; ring
      have hlow : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val x + Real.pi / 2)| := by
        rw [Real.sin_add_pi_div_two]
        exact cos_pi_lower64_signed (onGrid_val hx)
          (fun n h => hn2 (2 * n + 1) (by push_cast; linarith only [h]))
      rcases hk (Mathri.Cos.idx_add64 hidx) frh frl hh hl hrh0 hX hrb hred hlow with hnf | hok
      · exact absurd ((hfin_test _).1 hkf) hnf
      · rwa [Real.sin_add_pi_div_two] at hok
    · exact hacc

/-- **Generic `in` soundness** for fast `sinpi_in` / `cospi_in` (FMA or NoFma). -/
theorem fastPiIn_spec (cos : Bool)
    {dd : Binary64 → Binary64 × Binary64} {ε δ : ℝ}
    (hdd : ∀ {t128 : Binary64}, Fin64 t128 → |val t128| ≤ 1 / 256 →
      (∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) →
      Fin64 (dd t128).1 ∧ Fin64 (dd t128).2 ∧ |val (dd t128).1| ≤ 1 / 80 ∧
      |val (dd t128).2| ≤ 1 / 2 ^ 51 * |val (dd t128).1| + 1 / 2 ^ 76 ∧
      (val (dd t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (dd t128).1|) ∧
      |val (dd t128).1 + val (dd t128).2 - val t128 * Real.pi| ≤
        ε * |val t128 * Real.pi| + δ)
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hk : ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
      Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
      (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → Real.sin X = Real.sin (K * Real.pi / 128 + r) →
      |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) → |val rh + val rl - r| ≤ ε * |r| + δ →
      1 / 2 ^ 61 ≤ |Real.sin X| →
      ¬ Fin64 (ker i rh rl) ∨ TruncOK (ker i rh rl) (Real.sin X))
    {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    (hr : FastRestOK restIR (fun ux i t128 =>
      let k := ker (if cos then i + 64#32 else i) (dd t128).1 (dd t128).2
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
          (0x7ff0000000000000#64).toNat then k else accZF cos ux))
    (slow : Fn1DI) (hslow : PiSpec64In (ppFnOf cos) slow.run) (name slowName : String) :
    PiSpec64In (ppFnOf cos) (Fn1DI.mk name (fastPiInIR cos restIR slowName slow.body)).run := by
  have hev := fun x => fastPiInIR_eval cos hr name slowName slow.body x
  have hslow_eq : (Fn1DI.mk name slow.body).run = slow.run := rfl
  have hfin_test : ∀ k : Binary64,
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
        (0x7ff0000000000000#64).toNat ↔ Fin64 k := by
    intro k; unfold Fin64
    rw [fin_iff_word64, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 k),
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
    have := toNatBits_lt64 k; omega
  cases cos
  · refine ⟨fun x hx hni => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rw [hev x, hslow_eq]; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hfast hex hkf
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        obtain ⟨hf, -⟩ := (ppExactVal_spec false hx ft vt hidx htb hex).1 rfl
        have ⟨f', v'⟩ := hf hni
        exact enclX_exact f' v'
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
        set t128 := (ppRed45 x).1
        obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hdd ft htb hz
        have hX : Real.sin (Real.pi * val x) = Real.sin (K * Real.pi / 128 + val t128 * Real.pi) := by
          congr 1; rw [vt]; ring
        have hrb : |val t128 * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [htb, Real.pi_pos]
        have hlow := sin_pi_lower64_signed (onGrid_val hx) hlo hni
        apply enclX_trunc
        rcases hk hidx frh frl hh hl hrh0 hX hrb hred hlow with hnf | hok
        · exact absurd ((hfin_test _).1 hkf) hnf
        · exact hok
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hn2 : ∀ n : ℤ, 2 * val x ≠ n := fun n h => hex ((ppExact45_iff ft vt hidx htb).2 ⟨n, h⟩)
        apply enclX_trunc
        exact accZCallP_eval false _ (.cons _ .nil) rfl hx
          (by rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact hlo)
          (hhi.trans (by norm_num)) (not_exactPt_of_not_half false hn2)
      · exact hslow.1 x hx hni
    · rw [hev x, hslow_eq]; dsimp only
      by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
      · simp only [hfast, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
          (ppExact45_iff ft vt hidx htb).2 ⟨2 * n, by push_cast; linarith only [hn]⟩
        simp only [hex, ↓reduceIte]
        have h := ((ppExactVal_spec false hx ft vt hidx htb hex).1 rfl).2 n hn
        exact ⟨h, h⟩
      · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
    · rw [hev x, hslow_eq]; dsimp only
      have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat <
          wSpanPi.toNat := by
        have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
        have hlt := toNatBits_lt64 x
        rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
        omega
      simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2 x hnf
  · refine ⟨fun x hx hnh => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rw [hev x, hslow_eq]; dsimp only
      simp only [↓reduceIte]
      split_ifs with hfast hex hkf
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        obtain ⟨hf, -⟩ := (ppExactVal_spec true hx ft vt hidx htb hex).2 rfl
        have ⟨f', v'⟩ := hf hnh
        exact enclX_exact f' v'
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
        set t128 := (ppRed45 x).1
        obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hdd ft htb hz
        have hX : Real.sin (Real.pi * val x + Real.pi / 2) =
            Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t128 * Real.pi) := by
          congr 1; rw [vt]; push_cast; ring
        have hrb : |val t128 * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [htb, Real.pi_pos]
        have hlow : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val x + Real.pi / 2)| := by
          rw [Real.sin_add_pi_div_two]; exact cos_pi_lower64_signed (onGrid_val hx) hnh
        apply enclX_trunc
        rcases hk (Mathri.Cos.idx_add64 hidx) frh frl hh hl hrh0 hX hrb hred hlow with hnf | hok
        · exact absurd ((hfin_test _).1 hkf) hnf
        · rwa [Real.sin_add_pi_div_two] at hok
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hn2 : ∀ n : ℤ, 2 * val x ≠ n := fun n h => hex ((ppExact45_iff ft vt hidx htb).2 ⟨n, h⟩)
        apply enclX_trunc
        exact accZCallP_eval true _ (.cons _ .nil) rfl hx
          (by rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact hlo)
          (hhi.trans (by norm_num)) (not_exactPt_of_not_half true hn2)
      · exact hslow.1 x hx hnh
    · rw [hev x, hslow_eq]; dsimp only
      by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
      · simp only [hfast, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
          (ppExact45_iff ft vt hidx htb).2 ⟨2 * n + 1, by push_cast; linarith only [hn]⟩
        simp only [hex, ↓reduceIte]
        have h := ((ppExactVal_spec true hx ft vt hidx htb hex).2 rfl).2 n hn
        exact ⟨h, h⟩
      · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
    · rw [hev x, hslow_eq]; dsimp only
      have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat <
          wSpanPi.toNat := by
        have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
        have hlt := toNatBits_lt64 x
        rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
        omega
      simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2 x hnf

/-! ## Concrete wrappers for `Inst.lean`, `NoFma/Inst.lean`, `IN/Inst.lean` -/

/-- `p<p>` FMA fast wrapper around a sin kernel (at `i` or `i + 64`). -/
def fastPiFmaFn (cos : Bool) (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastPiIR cos (dd128FmaIR kerIR) (slowTag name "_slow") slow.body⟩

/-- `p<p>` NoFma (double-double) fast wrapper around a sin kernel. -/
def fastPiNfFn (cos : Bool) (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastPiIR cos (dd128NfIR kerIR) (slowTag name "_nf_slow") slow.body⟩

/-- `p<p>` NoFma (short) fast wrapper around a sin kernel. -/
def fastPiShortFn (cos : Bool) (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastPiIR cos (dd128ShortIR kerIR) (slowTag name "_nfs_slow") slow.body⟩

/-- Abstract FMA CR/IN rest IR so `Exp.evalP` never unfolds `kerIR` or `accIR`. -/
def fastCRRestFmaIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (accIR : Exp [.u64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64) :
    Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  dd128FmaIR
    (.note (.rem "The kernel gives the value as far as it can decide it, or a non-finite one if it") <|
      .note (.rem "cannot decide the rounding: then the accurate path is taken.") <|
    .let_ "k" kerIR
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
        (v# 0)
        (.let_ "ux" (v# 7) accIR)))

/-- Abstract NoFma CR/IN rest IR so `Exp.evalP` never unfolds `kerIR` or `accIR`. -/
def fastCRRestNfIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (accIR : Exp [.u64, .f64, .f64, .f64, .u32, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64) :
    Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  dd128NfIR
    (.note (.rem "The kernel gives the value as far as it can decide it, or a non-finite one if it") <|
      .note (.rem "cannot decide the rounding: then the accurate path is taken.") <|
    .let_ "k" kerIR
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
        (v# 0)
        (.let_ "ux" (v# 10) accIR)))

theorem fastCRRestFma_ok {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker)
    {accIR : Exp [.u64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {acc : BitVec 64 → Binary64}
    (hacc : ∀ (w : BitVec 64) (ρ : Env [.f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64]),
      accIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = acc w) :
    FastRestOK (fastCRRestFmaIR kerIR accIR) (fun ux i t128 =>
      let k := ker i (ppDD128 t128).1 (ppDD128 t128).2
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
          (0x7ff0000000000000#64).toNat then k else acc ux) := by
  intro i t128 kf ax ux x
  simp only [fastCRRestFmaIR, dd128FmaIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hk, hacc]; rfl

theorem fastCRRestNf_ok {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker)
    {accIR : Exp [.u64, .f64, .f64, .f64, .u32, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {acc : BitVec 64 → Binary64}
    (hacc : ∀ (w : BitVec 64) (ρ : Env [.f64, .f64, .f64, .u32, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64]),
      accIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = acc w) :
    FastRestOK (fastCRRestNfIR kerIR accIR) (fun ux i t128 =>
      let k := ker i (ppnDD128 t128).1 (ppnDD128 t128).2
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
          (0x7ff0000000000000#64).toNat then k else acc ux) := by
  intro i t128 kf ax ux x
  simp only [fastCRRestNfIR, dd128NfIR, hiIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hk, hacc]; unfold ppnDD128 hi hiWord; rfl

/-- `cr` FMA fast wrapper. -/
def fastPiCRFmaFn (ws : List (BitVec 64)) (cos : Bool) (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastPiIR cos (fastCRRestFmaIR (crKerIR ws cos) (accCallP cos _)) (slowTag name "_slow") slow.body⟩

/-- `cr` NoFma fast wrapper. -/
def fastPiCRNfFn (ws : List (BitVec 64)) (cos : Bool) (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastPiIR cos (fastCRRestNfIR (nfcrKerIR ws cos) (accCallP cos _)) (slowTag name "_nf_slow") slow.body⟩

/-- `in` FMA fast wrapper. -/
def fastPiInFmaFn (ws : List (BitVec 64)) (cos : Bool) (slow : Fn1DI) (name : String) : Fn1DI :=
  ⟨name, fastPiInIR cos (fastCRRestFmaIR (inKerIR ws cos) (accZCallP cos _)) (slowTag name "_slow") slow.body⟩

/-- `in` NoFma fast wrapper. -/
def fastPiInNfFn (ws : List (BitVec 64)) (cos : Bool) (slow : Fn1DI) (name : String) : Fn1DI :=
  ⟨name, fastPiInIR cos (fastCRRestNfIR (inNfKerIR ws cos) (accZCallP cos _)) (slowTag name "_nf_slow") slow.body⟩

/-! ## Concrete soundness theorems -/

private theorem dd128_le {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppDD128 t128).1 ∧ Fin64 (ppDD128 t128).2 ∧ |val (ppDD128 t128).1| ≤ 1 / 80 ∧
      |val (ppDD128 t128).2| ≤ 1 / 2 ^ 50 * |val (ppDD128 t128).1| + 1 / 2 ^ 70 ∧
      (val (ppDD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppDD128 t128).1|) ∧
      |val (ppDD128 t128).1 + val (ppDD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 62 * |val t128 * Real.pi| + 1 / 2 ^ 125 := by
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ppDD128_spec ht hb hz
  refine ⟨f1, f2, h1, by linarith only [h2, abs_nonneg (val (ppDD128 t128).1)], h3,
    by linarith only [h4, abs_nonneg (val t128 * Real.pi)]⟩

private theorem dd128Nf_le {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppnDD128 t128).1 ∧ Fin64 (ppnDD128 t128).2 ∧ |val (ppnDD128 t128).1| ≤ 1 / 80 ∧
      |val (ppnDD128 t128).2| ≤ 1 / 2 ^ 50 * |val (ppnDD128 t128).1| + 1 / 2 ^ 70 ∧
      (val (ppnDD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppnDD128 t128).1|) ∧
      |val (ppnDD128 t128).1 + val (ppnDD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 62 * |val t128 * Real.pi| + 1 / 2 ^ 125 := by
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ppnDD128_spec ht hb hz
  refine ⟨f1, f2, h1, by linarith only [h2, abs_nonneg (val (ppnDD128 t128).1)], h3,
    by linarith only [h4, abs_nonneg (val t128 * Real.pi)]⟩

private theorem dd128Short_le {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppn1DD128 t128).1 ∧ Fin64 (ppn1DD128 t128).2 ∧ |val (ppn1DD128 t128).1| ≤ 1 / 80 ∧
      |val (ppn1DD128 t128).2| ≤ 1 / 2 ^ 50 * |val (ppn1DD128 t128).1| + 1 / 2 ^ 70 ∧
      (val (ppn1DD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppn1DD128 t128).1|) ∧
      |val (ppn1DD128 t128).1 + val (ppn1DD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 52 * |val t128 * Real.pi| + 1 / 2 ^ 125 := by
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ppn1DD128_spec ht hb hz
  refine ⟨f1, f2, h1, by linarith only [h2, abs_nonneg (val (ppn1DD128 t128).1)], h3,
    by linarith only [h4, abs_nonneg (val t128 * Real.pi)]⟩

theorem fastPiFmaFn_spec (cos : Bool) {p : ℤ} {ε : ℝ} (hε : 1 / 2 ^ 62 ≤ ε)
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hir : D1KerIR kerIR (fun i rh rl => ker (if cos then i + 64#32 else i) rh rl))
    (hk : D1KerOK ker p ε) (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run (some p))
    (name : String) :
    PiSpec64 (ppFnOf cos) (fastPiFmaFn cos kerIR slow name).run (some p) :=
  fastPiP_spec cos
    (fun {t128} ht hb hz => by
      obtain ⟨f1, f2, h1, h2, h3, h4⟩ := dd128_le ht hb hz
      exact ⟨f1, f2, h1, h2, h3, h4.trans (by nlinarith only [hε, abs_nonneg (val t128 * Real.pi)])⟩)
    hk (fun i t128 kf ax ux x => by
      simp only [dd128FmaIR, Exp.evalP, Env.get]; rw [hir]; rfl)
    slow hslow name (slowTag name "_slow")

theorem fastPiNfFn_spec (cos : Bool) {p : ℤ} {ε : ℝ} (hε : 1 / 2 ^ 62 ≤ ε)
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hir : D1KerIR kerIR (fun i rh rl => ker (if cos then i + 64#32 else i) rh rl))
    (hk : D1KerOK ker p ε) (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run (some p))
    (name : String) :
    PiSpec64 (ppFnOf cos) (fastPiNfFn cos kerIR slow name).run (some p) :=
  fastPiP_spec cos
    (fun {t128} ht hb hz => by
      obtain ⟨f1, f2, h1, h2, h3, h4⟩ := dd128Nf_le ht hb hz
      exact ⟨f1, f2, h1, h2, h3, h4.trans (by nlinarith only [hε, abs_nonneg (val t128 * Real.pi)])⟩)
    hk (fun i t128 kf ax ux x => by
      simp only [dd128NfIR, hiIR, Exp.evalP, Env.get]; rw [hir]
      unfold ppnDD128 hi hiWord; rfl)
    slow hslow name (slowTag name "_nf_slow")

theorem fastPiShortFn_spec (cos : Bool) {p : ℤ}
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hir : D1KerIR kerIR (fun i rh rl => ker (if cos then i + 64#32 else i) rh rl))
    (hk : D1KerOK ker p (1 / 2 ^ 52)) (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run (some p))
    (name : String) :
    PiSpec64 (ppFnOf cos) (fastPiShortFn cos kerIR slow name).run (some p) :=
  fastPiP_spec cos dd128Short_le hk
    (fun i t128 kf ax ux x => by
      simp only [dd128ShortIR, Exp.evalP, Env.get]; rw [hir]; rfl)
    slow hslow name (slowTag name "_nfs_slow")

private theorem crKerIR_eval' (ws : List (BitVec 64)) (cos : Bool) :
    D1KerIR (crKerIR ws cos) (fun i rh rl => c64FKer ws (if cos then i + 64#32 else i) rh rl) := by
  intro Γ i rh rl ρ; cases cos
  · exact kerCall_eval _ (c64FKerIR_eval ws) i rh rl ρ
  · simp only [crKerIR, ite_true, Exp.evalP, Env.get, Env.pushT]
    exact c64FKerIR_eval ws _ _ _ .nil

private theorem nfcrKerIR_eval' (ws : List (BitVec 64)) (cos : Bool) :
    D1KerIR (nfcrKerIR ws cos) (fun i rh rl => nfCRKer ws (if cos then i + 64#32 else i) rh rl) := by
  intro Γ i rh rl ρ; cases cos
  · exact kerCall_eval _ (nfCRKerIR_eval ws) i rh rl ρ
  · exact Mathri.Cos.kerCallAt_eval _ _ (nfCRKerIR_eval ws) i rh rl ρ

private theorem inKerIR_eval' (ws : List (BitVec 64)) (cos : Bool) :
    D1KerIR (inKerIR ws cos) (fun i rh rl => c64FKerZ ws (if cos then i + 64#32 else i) rh rl) := by
  intro Γ i rh rl ρ; cases cos
  · exact kerCall_eval _ (c64FKerZIR_eval ws) i rh rl ρ
  · simp only [inKerIR, ite_true, Exp.evalP, Env.get, Env.pushT]
    exact c64FKerZIR_eval ws _ _ _ .nil

private theorem inNfKerIR_eval' (ws : List (BitVec 64)) (cos : Bool) :
    D1KerIR (inNfKerIR ws cos) (fun i rh rl => nfKerZ ws (if cos then i + 64#32 else i) rh rl) := by
  intro Γ i rh rl ρ; cases cos
  · exact kerCall_eval _ (nfKerZIR_eval ws) i rh rl ρ
  · exact Mathri.Cos.kerCallAt_eval _ _ (nfKerZIR_eval ws) i rh rl ρ

theorem fastPiCRFmaFn_spec {ws : List (BitVec 64)} (hk : C64KerOK (c64FKer ws)) (cos : Bool)
    (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run none) (name : String) :
    PiSpec64 (ppFnOf cos) (fastPiCRFmaFn ws cos slow name).run none :=
  fastPiCR_spec cos ppDD128_specT hk.of_abs
    (fastCRRestFma_ok (crKerIR_eval' ws cos) (fun w ρ => accCallP_top cos _ w ρ))
    slow hslow name (slowTag name "_slow")

theorem fastPiCRNfFn_spec {ws : List (BitVec 64)} (hk : NfCRKerOK (nfCRKer ws)) (cos : Bool)
    (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run none) (name : String) :
    PiSpec64 (ppFnOf cos) (fastPiCRNfFn ws cos slow name).run none :=
  fastPiCR_spec cos
    (fun {t128} ht hb hz => by
      obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ppnDD128_spec ht hb hz
      exact ⟨f1, f2, h1, h2, h3, by linarith only [h4, abs_nonneg (val t128 * Real.pi)]⟩)
    hk
    (fastCRRestNf_ok (nfcrKerIR_eval' ws cos) (fun w ρ => accCallP_top cos _ w ρ))
    slow hslow name (slowTag name "_nf_slow")

theorem fastPiInFmaFn_spec {ws : List (BitVec 64)} (hk : C64KerZOK (c64FKerZ ws)) (cos : Bool)
    (slow : Fn1DI) (hslow : PiSpec64In (ppFnOf cos) slow.run) (name : String) :
    PiSpec64In (ppFnOf cos) (fastPiInFmaFn ws cos slow name).run :=
  fastPiIn_spec cos ppDD128_spec hk
    (fastCRRestFma_ok (inKerIR_eval' ws cos) (fun w ρ => accZCallP_top cos _ w ρ))
    slow hslow name (slowTag name "_slow")

theorem fastPiInNfFn_spec {ws : List (BitVec 64)} (hk : NfKerZOK (nfKerZ ws)) (cos : Bool)
    (slow : Fn1DI) (hslow : PiSpec64In (ppFnOf cos) slow.run) (name : String) :
    PiSpec64In (ppFnOf cos) (fastPiInNfFn ws cos slow name).run :=
  fastPiIn_spec cos
    (fun {t128} ht hb hz => by
      obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ppnDD128_spec ht hb hz
      exact ⟨f1, f2, h1, h2, h3, by linarith only [h4, abs_nonneg (val t128 * Real.pi)]⟩)
    hk
    (fastCRRestNf_ok (inNfKerIR_eval' ws cos) (fun w ρ => accZCallP_top cos _ w ρ))
    slow hslow name (slowTag name "_nf_slow")

end Mathri.Pi
