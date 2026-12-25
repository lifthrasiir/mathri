/-
The first stage of the correctly rounded binary64 `tan`: `q0 + rr·inv` rounded once, returned when

* the ends `RN(q0 + RN(w ∓ 1.25·2^-61·q0))`, `w = RN(rr·inv)`, agree (`tq_test`), and
* `|x|` is below about `2^37·|q0|`, and `|q0| < 2^9` (`tq_gate`): then the short reduction
  (`qkRed`) is precise relative to `|sin x·cos x|`.
-/
module

public import Mathri.Tan.F64.CR.QuickKernel
public import Mathri.Tan.F64.TableRot
import Mathri.Sin.F64.Core
import Mathri.Cos.F64.Lower
import Mathri.Cos.F64.Fn
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

theorem wtE_val : Fin64 (ExecFloat.Binary.ofNatBits wtE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wtE : Binary64) = 320 / 2 ^ 69 := by
  have := of_decodes (w := wtE) (q := 320 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

/-- **The rounding test of the quotient**: with it, `RN(rr·inv + q0)` is `RN(t)`. -/
theorem tq_test {q0 rr inv : Binary64} {t : ℝ} (fq : Fin64 q0) (fr : Fin64 rr) (fi : Fin64 inv)
    (hV : |val q0 + val rr * val inv - t| ≤ 292 / 2 ^ 69 * |t|)
    (hw : |val rr * val inv| ≤ 1 / 2 ^ 32 * |t|) (hlow : 1 / 2 ^ 70 ≤ |t|) (hhi : |t| ≤ 2 ^ 61)
    (htest : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (qkLo (ExecFloat.Binary.ofNatBits wtE) q0 (rr * inv))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (qkHi (ExecFloat.Binary.ofNatBits wtE) q0 (rr * inv)))) :
    Fin64 (ExecFloat.Binary.fma rr inv q0) ∧
      val (ExecFloat.Binary.fma rr inv q0) = Model.roundAt fmt t := by
  have ht0 := abs_nonneg t
  have fw : Fin64 (rr * inv) := mul_fin fr fi (fin_le (by linarith only [hw, hhi]))
  have ew : |val (rr * inv) - val rr * val inv| ≤
      1 / 9007199254740992 * |val rr * val inv| + 1 / 2 ^ 200 := by
    rw [mul_val fw]; exact weaken_η (roundAt_err _)
  have hwb : |val (rr * inv)| ≤ 1 / 4000 * |t| := by
    have := abs_le_of_sub ew; linarith only [this, hw, hlow]
  have h1 : |val q0 + val (rr * inv) - t| ≤ 293 / 2 ^ 69 * |t| := by
    rw [show val q0 + val (rr * inv) - t = (val q0 + val rr * val inv - t) +
      (val (rr * inv) - val rr * val inv) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [hV, ew, hw, hlow]
  obtain ⟨fE, vE⟩ := wtE_val
  have key := qk_ends fq fw fE vE (by norm_num) (B := 293 / 2 ^ 69) (by norm_num) (by norm_num) h1 hwb
    hlow hhi (by rw [qk_eq_of_bits htest])
  have fy : Fin64 (ExecFloat.Binary.fma rr inv q0) := fma_fin fr fi fq (fin_le (by
    have := abs_le_of_sub hV
    rw [add_comm]; linarith only [this, hhi]))
  refine ⟨fy, ?_⟩
  rw [fma_val fy, add_comm, key t h1, key]
  rw [show val q0 + val (rr * inv) - (val q0 + val rr * val inv) =
    val (rr * inv) - val rr * val inv by ring]
  linarith only [ew, hw, hlow]

/-- **The gate.** `q0` within `2^-9` of `tan X`: `|x| ≤ 2^38·|q0|`, `|q0| < 2^9` and `|x| < 2^30`
bound `|x|` by `1.54·2^39·|sin X·cos X|`. -/
theorem tq_gate {s c q0 x : ℝ} (hsc : |s| * |s| + |c| * |c| = 1)
    (hq : |s - q0 * c| ≤ 1 / 2 ^ 9 * |s|) (h1 : |x| ≤ 2 ^ 38 * |q0|) (h2 : |q0| ≤ 2 ^ 9)
    (h3 : |x| ≤ 2 ^ 30) : |x| ≤ 154 / 100 * 2 ^ 39 * (|s| * |c|) := by
  have hs0 := abs_nonneg s
  have hc0 := abs_nonneg c
  have hx0 := abs_nonneg x
  have hm0 := mul_nonneg hs0 hc0
  have a1 : |q0| * |c| ≤ (1 + 1 / 2 ^ 9) * |s| := by
    rw [← abs_mul]
    have := abs_sub_abs_le_abs_sub (q0 * c) s; rw [abs_sub_comm] at this
    linarith only [this, hq]
  have a2 : (1 - 1 / 2 ^ 9) * |s| ≤ |q0| * |c| := by
    rw [← abs_mul]
    have := abs_sub_abs_le_abs_sub s (q0 * c); linarith only [this, hq]
  rcases le_total |s| |c| with h | h
  · -- `|c| ≥ 0.7`
    have b1 : 1 / 2 ≤ |c| * |c| := by
      have := mul_le_mul h h hs0 hc0; linarith only [this, hsc]
    have b2 := mul_le_mul_of_nonneg_right h1 hc0
    have b3 : |x| * |c| ≤ 2 ^ 38 * (1 + 1 / 2 ^ 9) * |s| := by linarith only [b2, a1]
    have b4 := mul_le_mul_of_nonneg_right b3 hc0
    have b5 := mul_le_mul_of_nonneg_left b1 hx0
    linarith only [b4, b5, hm0]
  · have b0 : (1 - 1 / 2 ^ 9) * |s| ≤ 2 ^ 9 * |c| :=
      a2.trans (mul_le_mul_of_nonneg_right h2 hc0)
    have b1 := mul_le_mul_of_nonneg_right b0 hs0
    by_cases hc : 1 / 2 ≤ |c|
    · have := mul_le_mul (hc.trans h) hc (by norm_num) hs0
      linarith only [this, h3]
    · push Not at hc
      have b2 : |c| * |c| ≤ 1 / 2 * (1 / 2) := mul_le_mul hc.le hc.le hc0 (by norm_num)
      linarith only [b1, b2, hsc, h3]

/-- The quotient at the table's row `i mod 256`: `(q0, rr, inv)`. -/
def tqKer (ws : List (BitVec 64)) (i : BitVec 32) (rh rl r : Binary64) :
    Binary64 × Binary64 × Binary64 :=
  tqQ (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat) rh rl r

/-- The facts of a row that `TqIn` asks, `sin` and `cos` alike. -/
theorem tq_row {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {i : BitVec 32} {K : ℤ} (hi : (i.toNat : ℤ) % 256 = K % 256) :
    ∃ sh sl ch cl : Binary64, (∀ rh rl r, tqKer T.ws i rh rl r = tqQ sh sl ch cl rh rl r) ∧
      (Fin64 sh ∧ Fin64 sl ∧ Fin64 ch ∧ Fin64 cl) ∧
      SinOK (val sh) (val sl) (Real.sin (K * Real.pi / 128)) ∧
      SinOK (val ch) (val cl) (Real.cos (K * Real.pi / 128)) ∧
      |val sh + val sl - Real.sin (K * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |Real.sin (K * Real.pi / 128)| ∧
      |val ch + val cl - Real.cos (K * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |Real.cos (K * Real.pi / 128)| := by
  obtain ⟨sh, sl, ch, cl, ⟨w0, w1, w2, w3⟩, hf, hS, -, tS, -⟩ := qk_row hok hcr hi
  obtain ⟨sh', sl', _, _, ⟨u0, u1, -, -⟩, -, hS', -, tS', -⟩ :=
    qk_row hok hcr (Mathri.Cos.idx_add64 hi)
  obtain ⟨r0, r1, -, -⟩ := tabRot_get hw i
  rw [r0, w2] at u0; rw [r1, w3] at u1
  have e : Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128) = Real.cos (K * Real.pi / 128) := by
    rw [← Real.sin_add_pi_div_two]; congr 1; push_cast; ring
  rw [e, ← u0, ← u1] at hS' tS'
  exact ⟨sh, sl, ch, cl, fun _ _ _ => by rw [tqKer, w0, w1, w2, w3], hf, hS, hS', tS, tS'⟩

/-- `(q0, rr, inv)` of the first stage. -/
def tqHL (ws : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  tqKer ws ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkRed x).1)).setWidth 32)
    (qkRed x).2.1 (qkRed x).2.2.1 (qkRed x).2.2.2

/-- **The first stage's error where the gates pass**: `q0 + rr·inv` within `292·2^-69` of `tan x`, relatively. -/
theorem tq_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (hhi : |val x| < 2 ^ 30)
    (hg1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 <
      ExecFloat.Binary.toNatBits (tqHL T.ws x).1 % 2 ^ 63 + 37 * 2 ^ 52)
    (hg2 : ExecFloat.Binary.toNatBits (tqHL T.ws x).1 % 2 ^ 63 < 1032 * 2 ^ 52) :
    Fin64 (tqHL T.ws x).1 ∧ Fin64 (tqHL T.ws x).2.1 ∧ Fin64 (tqHL T.ws x).2.2 ∧
      |val (tqHL T.ws x).1 + val (tqHL T.ws x).2.1 * val (tqHL T.ws x).2.2 - Real.tan (val x)| ≤
        292 / 2 ^ 69 * |Real.tan (val x)| ∧
      |val (tqHL T.ws x).2.1 * val (tqHL T.ws x).2.2| ≤ 1 / 2 ^ 32 * |Real.tan (val x)| ∧
      1 / 2 ^ 70 ≤ |Real.tan (val x)| ∧ |Real.tan (val x)| ≤ 2 ^ 61 := by
  have hlo27 : 1 / 2 ^ 27 ≤ |val x| := le_trans (by norm_num) hlo
  obtain ⟨K, hidx, frh, frl, fr, hr, hh, hrh0, hρ1, hrr, hL, hred⟩ := qkRed_spec hx hlo27 hhi
  have hi : ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkRed x).1)).setWidth 32).toNat : ℕ) : ℤ)
      % 256 = K % 256 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := toNatBits_lt64 (qkRed x).1
    omega
  obtain ⟨sh, sl, ch, cl, hK, ⟨f0, f1, f2, f3⟩, hS, hC, tS, tC⟩ := tq_row hok hcr hw hi
  have hs0 := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
  have hc0 := Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have hsc : |Real.sin (val x)| * |Real.sin (val x)| + |Real.cos (val x)| * |Real.cos (val x)| = 1 := by
    rw [abs_mul_abs_self, abs_mul_abs_self]
    have := Real.sin_sq_add_cos_sq (val x); linarith only [this]
  have hm : 1 / 2 ^ 63 ≤ |Real.sin (val x)| * |Real.cos (val x)| := by
    rcases le_total |Real.sin (val x)| (1 / 2) with h | h
    · have hc : 1 / 2 ≤ |Real.cos (val x)| := by
        by_contra hc; push Not at hc
        have k1 := mul_le_mul h h (abs_nonneg _) (by norm_num)
        have k2 := mul_le_mul hc.le hc.le (abs_nonneg _) (by norm_num)
        linarith only [k1, k2, hsc]
      have := mul_le_mul hs0 hc (by norm_num) (abs_nonneg _)
      exact le_trans (by norm_num) this
    · have := mul_le_mul h hc0 (by norm_num) (abs_nonneg _)
      exact le_trans (by norm_num) this
  have e : ∀ y : ℝ, y = K * Real.pi / 128 + (y - K * Real.pi / 128) := fun y => by ring
  have H : TqIn sh sl ch cl (qkRed x).2.1 (qkRed x).2.2.1 (qkRed x).2.2.2 K (val x)
      (val x - K * Real.pi / 128) :=
    { fsh := f0, fsl := f1, fch := f2, fcl := f3, frh := frh, frl := frl, fr := fr, rowS := hS,
      rowC := hC, tS := tS, tC := tC, hh := hh, hrh0 := hrh0, hρ1 := hρ1,
      hl := by linarith only [hL, hhi], hr := hrr, hr0 := hr,
      hsX := congrArg Real.sin (e _), hcX := congrArg Real.cos (e _), hs0 := hs0, hc0 := hc0,
      hD := by linarith only [hred, hhi, hm] }
  obtain ⟨fq, frm, fi, hq, -, hstrong⟩ := tqQ_spec H
  unfold tqHL at *
  rw [hK] at *
  generalize tqQ sh sl ch cl (qkRed x).2.1 (qkRed x).2.2.1 (qkRed x).2.2.2 = q at *
  have g1 := qk_gate_word hx fq hlo27 hg1
  have g2 := abs_lt_of_word fq (T := 1032) (by norm_num)
    (by have := toNatBits_lt64 q.1; omega)
  rw [show (2 : ℝ) ^ ((1032 : ℕ) - 1023 : ℤ) = 2 ^ 9 by norm_num] at g2
  have hxm := tq_gate hsc hq g1 g2.le hhi.le
  obtain ⟨r1, r2⟩ := hstrong (by linarith only [hred, hxm, hm]) (by linarith only [hL, hxm, hm])
  have hcp : 0 < |Real.cos (val x)| := lt_of_lt_of_le (by norm_num) hc0
  rw [← Real.tan_eq_sin_div_cos] at r1 r2
  have ht : |Real.tan (val x)| * |Real.cos (val x)| = |Real.sin (val x)| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_mul_cancel₀ _ hcp.ne']
  have ht0 := abs_nonneg (Real.tan (val x))
  refine ⟨fq, frm, fi, r1, r2, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (val x)) ht0
    linarith only [this, ht, hs0]
  · have := mul_le_mul_of_nonneg_left hc0 ht0
    linarith only [this, ht, Real.abs_sin_le_one (val x)]

/-- **The first stage of `tan` is correct where its tests pass.** -/
theorem tq_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (hhi : |val x| < 2 ^ 30)
    (htest : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkLo (ExecFloat.Binary.ofNatBits wtE)
        (tqHL T.ws x).1 ((tqHL T.ws x).2.1 * (tqHL T.ws x).2.2))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkHi (ExecFloat.Binary.ofNatBits wtE)
        (tqHL T.ws x).1 ((tqHL T.ws x).2.1 * (tqHL T.ws x).2.2))))
    (hg1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 <
      ExecFloat.Binary.toNatBits (tqHL T.ws x).1 % 2 ^ 63 + 37 * 2 ^ 52)
    (hg2 : ExecFloat.Binary.toNatBits (tqHL T.ws x).1 % 2 ^ 63 < 1032 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.fma (tqHL T.ws x).2.1 (tqHL T.ws x).2.2 (tqHL T.ws x).1) ∧
      val (ExecFloat.Binary.fma (tqHL T.ws x).2.1 (tqHL T.ws x).2.2 (tqHL T.ws x).1) =
        Model.roundAt fmt (Real.tan (val x)) := by
  obtain ⟨fq, frm, fi, r1, r2, h1, h2⟩ := tq_near hok hcr hw hx hlo hhi hg1 hg2
  exact tq_test fq frm fi r1 r2 h1 h2 htest

end Mathri.Tan
