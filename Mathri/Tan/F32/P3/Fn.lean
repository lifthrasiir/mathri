/-
`mathri_tanf_p3`: binary32 `tan` in binary32 arithmetic with FMA, as the quotient of the `sin` and
`cos` of `mathri_sinf_p0` and `mathri_cosf_p0` on one shared reduction.

    if |x| < T:  return x                                         (T = 2^-12)
    Cody–Waite below M, Payne–Hanek above (those of `mathri_sinf_p0`): hi + lo, the quadrant word q
    z = hi·hi; s ≈ sin(hi + lo), c ≈ cos(hi + lo)                 (the kernel of `sinQKIR`)
    S = (qs even ? s : c), negated by bit 1 of qs                  (qs = q, with x's sign on PH)
    C = (qc even ? s : c), negated by bit 1 of qc                  (qc = q + 1, without sign on PH)
    return S / C

`S` is `mathri_sinf_p0(x)` and `C` is a faithful `cos x`: on Payne–Hanek `mathri_cosf_p0(x)`, on
Cody–Waite the kernel on `sin`'s reduction at the quadrant `k + 1` (`Mathri.Tan.cosQSF`). A
faithful value is within `2^-23` relative where `|sin x|, |cos x| ≥ 2^-61`
(`Mathri.Tan.f32_sincos_lower61`), and the quotient adds the error of the division: within
`(2^-23 + 2^-23)·2^24 + 2 = 6` ulp, so `p = 3`. Below `T`, `x` is `tan x` rounded to nearest.
-/
module

public import Mathri.Tan.F32.P3.CW
public import Mathri.Tan.Spec
import Mathri.Tan.F32.Lower
import Mathri.Tan.F32.Tiny
import Mathri.F32.Word
import Mathri.Promise

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics

/-! ## The program -/

/-- The kernel on `hi`, `lo` and the quadrant words `qs`, `qc` (variables 3, 2, 1, 0): `s` and `c`
as in `sinQKIR`, then the quotient of the kernel at `qs` by the kernel at `qc`. -/
def tanQKIR {Γ : List Ty} (wMH wONE sc : Nat) (scs : List Nat) (cc : Nat) (ccs : List Nat) :
    Exp (.u32 :: .u32 :: .f32 :: .f32 :: Γ) .f32 :=
  .note (.rem
      "\nKernel on hi + lo: s ~ sin(hi + lo) and c ~ cos(hi + lo), polynomials in z = hi^2.") <|
  .let_ "z" (.mul (v# 3) (v# 3))
  (.let_ "s" (.add (v# 4) (.fma (.mul (v# 4) (v# 0)) (hornerIR sc scs)
      (.fma (.mul (.f32 wMH) (v# 3)) (v# 0) (v# 3))))
  (.note (.rem
       "c = w + tail, w = 1 - z/2; the tail holds the rounding error of w and the -hi*lo term.") <|
   .let_ "c" (.let_ "w" (.fma (v# 1) (.f32 wMH) (.f32 wONE))
      (.add (v# 0) (.fma (.mul (v# 2) (v# 2)) (.let_ "z1" (v# 2) (hornerIR cc ccs))
        (.fma (.neg (v# 6)) (v# 5) (.fma (v# 2) (.f32 wMH) (.sub (.f32 wONE) (v# 0)))))))
  (.note (.rem
       "\nQuadrants qs, qc: bit 0 picks s or c, bit 1 is the sign. num / den = tan x.") <|
   .let_ "num" (.ite (.ult (.and (v# 4) (.word 1#32)) (.word 1#32)) (v# 1) (v# 0))
  (.let_ "den" (.ite (.ult (.and (v# 4) (.word 1#32)) (.word 1#32)) (v# 2) (v# 1))
    (.div (.ofBits (.xor (.bits (v# 1)) (.shl (.shr (v# 6) 1) 31)))
      (.ofBits (.xor (.bits (v# 0)) (.shl (.shr (v# 5) 1) 31))))))))

private theorem tanQKIR_eval {Γ : List Ty} (pool : Nat → Binary32) (wMH wONE sc : Nat) (scs : List Nat)
    (cc : Nat) (ccs : List Nat) (qc qs : BitVec 32) (lo hi : Binary32) (ρ : Env Γ) :
    (tanQKIR wMH wONE sc scs cc ccs).evalP pool (.cons qc (.cons qs (.cons lo (.cons hi ρ)))) =
      sinQK (pool wMH) (pool wONE) (pool sc) (scs.map pool) (pool cc) (ccs.map pool) hi lo qs /
        sinQK (pool wMH) (pool wONE) (pool sc) (scs.map pool) (pool cc) (ccs.map pool) hi lo qc := by
  simp only [tanQKIR, Exp.evalP, Env.get, hornerIR_eval, sinQK, flipBy, sinLoF, cosLoH, cosLoT]

/-- The Cody–Waite program as a function of its constants. -/
def tanQF (T IP SH NP1 P2 P3 MH ONE sc : Binary32) (scs : List Binary32) (cc : Binary32)
    (ccs : List Binary32) (x : Binary32) : Binary32 :=
  if decide (ExecFloat.Binary.abs x < T) = true then x else
    sinQK MH ONE sc scs cc ccs (redQ IP SH NP1 P2 P3 x).2.1 (redQ IP SH NP1 P2 P3 x).2.2
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (redQ IP SH NP1 P2 P3 x).1)) /
      cosQSF IP SH NP1 P2 P3 MH ONE sc scs cc ccs x

/-- The Cody–Waite program on `x` (variable 0): the reduction of `sinQIR`, then `tanQKIR` on
`hi`, `lo`, `q = bits(t)` and `q + 1`. -/
def tanQIR (wT wIP wSH wP1 wP2 wP3 wMH wONE sc : Nat) (scs : List Nat) (cc : Nat)
    (ccs : List Nat) : Exp [.f32] .f32 :=
  .note (.rem "Below T = 2^-12, x is tan x rounded to nearest.") <|
  .ite (.lt (.abs (v# 0)) (.f32 wT)) (.flag .underflow (v# 0) (v# 0))
    (.note (.rem
          "\nCody-Waite: j = round(x*2/pi), in the low bits of t = x*2/pi + 1.5*2^23.") <|
     .let_ "t" (.fma (v# 0) (.f32 wIP) (.f32 wSH))
    (.let_ "j" (.sub (v# 0) (.f32 wSH))
    (.note (.rem "hi + lo = x - j*pi/2, with pi/2 split into three parts.") <|
     .let_ "r1" (.fma (v# 0) (.f32 wP1) (v# 2))
    (.let_ "ph" (.mul (v# 1) (.f32 wP2))
    (.let_ "m" (.fma (v# 2) (.f32 wP3) (.fma (v# 2) (.f32 wP2) (.neg (v# 0))))
    (.let_ "hi" (.sub (v# 2) (v# 1))
    (.let_ "lo" (.sub (.sub (.sub (v# 3) (v# 0)) (v# 2)) (v# 1))
    (.note (.rem "The numerator takes quadrant j (sin), the denominator j + 1 (cos).") <|
     .let_ "qs" (.bits (v# 6))
    (.let_ "qc" (.iadd (v# 0) (.word 1#32))
      (tanQKIR wMH wONE sc scs cc ccs))))))))))

private theorem tanQIR_eval (pool : Nat → Binary32) (wT wIP wSH wP1 wP2 wP3 wMH wONE sc : Nat)
    (scs : List Nat) (cc : Nat) (ccs : List Nat) (x : Binary32) :
    (tanQIR wT wIP wSH wP1 wP2 wP3 wMH wONE sc scs cc ccs).evalP pool (.cons x .nil) =
      tanQF (pool wT) (pool wIP) (pool wSH) (pool wP1) (pool wP2) (pool wP3) (pool wMH)
        (pool wONE) (pool sc) (scs.map pool) (pool cc) (ccs.map pool) x := by
  simp only [tanQIR, Exp.evalP, Env.get, tanQKIR_eval, tanQF, cosQSF, redQ]

/-- The Payne–Hanek path on `x` (variable 0): that of `sinQPHIR`, with the quadrant words of
`sinQPHIR` (`(G >> 62) ^ (sign << 1)`) and of `cosQPHIR` (`(G >> 62) + 1`). -/
def tanQPHIR (HI MID : List (BitVec 64)) (wCh wCl wMH wONE sc : Nat) (scs : List Nat) (cc : Nat)
    (ccs : List Nat) : Exp [.f32] .f32 :=
  .note (.rem
      "\nPayne-Hanek, from a 96-bit table of 2/pi: G ~ |x|*(2/pi)*2^62 mod 2^64.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "G" (.isub (phGIR HI MID) (.word 0x2000000000000000#64))
  (.note (.rem
       "F = (G mod 2^62) - 2^61 is the signed fraction (|x|*2/pi - k)*2^62.") <|
   .let_ "F" (.isub (.and (v# 0) (.word 0x3fffffffffffffff#64)) (.word 0x2000000000000000#64))
  (.note (.rem "Split F exactly into three floats a + b + c (high, middle and low 13 bits).") <|
   .let_ "lw" (.and (v# 0) (.word 0x1fffffffff#64))
  (.let_ "a" (.cvt (.isub (v# 1) (v# 0)))
  (.let_ "b" (.cvt (.isub (v# 1) (.and (v# 2) (.word 0x1fff#64))))
  (.let_ "c" (.cvt (.and (v# 3) (.word 0x1fff#64)))
  (.note (.rem "Fast2Sum: s + l = a + b + c, up to the rounding of l.") <|
   .let_ "s" (.add (v# 2) (v# 1))
  (.let_ "l" (.add (.sub (v# 2) (.sub (v# 0) (v# 3))) (v# 1))
  (.note (.rem "hi + lo ~ (s + l)*(Ch + Cl), with Ch + Cl ~ pi*2^-63: the reduced argument.") <|
   .let_ "l0" (.fma (v# 1) (.f32 wCl) (.mul (v# 0) (.f32 wCh)))
  (.let_ "hi" (.fma (v# 2) (.f32 wCh) (v# 0))
  (.let_ "lo" (.add (.fma (v# 3) (.f32 wCh) (.neg (v# 0))) (v# 1))
  (.note (.rem
       "\nQuadrants: G >> 62, with the sign of x for sin; (G >> 62) + 1 for cos.") <|
   .let_ "qs" (.xor (.trunc (.shr (v# 10) 62)) (.shl (.shr (v# 11) 31) 1))
  (.let_ "qc" (.iadd (.trunc (.shr (v# 11) 62)) (.word 1#32))
    (tanQKIR wMH wONE sc scs cc ccs))))))))))))))

private theorem tanQPHIR_eval (pool : Nat → Binary32) (HI MID : List (BitVec 64))
    (wCh wCl wMH wONE sc : Nat) (scs : List Nat) (cc : Nat) (ccs : List Nat) (x : Binary32) :
    (tanQPHIR HI MID wCh wCl wMH wONE sc scs cc ccs).evalP pool (.cons x .nil) =
      sinQPF HI MID (pool wCh) (pool wCl) (pool wMH) (pool wONE) (pool sc) (scs.map pool)
          (pool cc) (ccs.map pool) x /
        cosQPF HI MID (pool wCh) (pool wCl) (pool wMH) (pool wONE) (pool sc) (scs.map pool)
          (pool cc) (ccs.map pool) x := by
  simp only [tanQPHIR, Exp.evalP, Env.get, phGIR_eval, tanQKIR_eval, sinQPF, cosQPF, phHiLo, phG4,
    phF4]
  rfl

/-- The whole program, on the constants of a `cos` instance of `mathri_sinf_p0`'s kernel. -/
def tanQFullIR (P : QParams) (R : QPHParams) : Exp [.f32] .f32 :=
  .note (.rem
      "tan x = sin/cos: Cody-Waite below the cutoff, else Payne-Hanek; NaN if not finite.") <|
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (.abs (v# 0)) (.f32 R.wM))
      (tanQIR P.wT P.wIP P.wSH P.wP1 P.wP2 P.wP3 P.wMH P.wONE P.sc P.scs P.cc P.ccs)
      (tanQPHIR (phHI P.lo R.bmin) (phMID P.lo R.bmin) R.wCh R.wCl P.wMH P.wONE P.sc P.scs P.cc
        P.ccs))
    (.flag .invalid (v# 0) (.ofBits (.word 0x7fc00000#32)))

/-- The function an instance names. -/
def tanQFullFn (P : QParams) (R : QPHParams) (name : String) : Fn1 :=
  ⟨name, tanQFullIR P R⟩

/-! ## The quotient -/

/-- `ulp v ≤ 2^-23·|v|` for a normal `v`. -/
private theorem ulp_le_rel {v : ℝ} (hv : (2 : ℝ) ^ (-126 : ℤ) ≤ |v|) : F32.ulp v ≤ 2 ^ (-23 : ℤ) * |v| := by
  have hv0 : v ≠ 0 := by
    intro h; rw [h, abs_zero] at hv; exact absurd hv (not_le.2 (by positivity))
  unfold F32.ulp Model.ulpAt
  rw [Formats.Flocq.ulp.of_ne_zero _ _ _ hv0]
  unfold cexp Model.fexpOf fltExp
  have hm := abs_lt_bpow_magnitude binaryRadix v
  have hm1 := bpow_magnitude_sub_one_le binaryRadix v hv0
  set M := magnitude binaryRadix v
  simp only [bpow, binaryRadix, Radix.toReal, fmt_frac, fmt_minSub] at hm hm1 ⊢
  push_cast at hm hm1 ⊢
  have hM : -126 < M := by
    have := hv.trans_lt hm
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  rw [max_eq_left (by omega), show M - 24 = -23 + (M - 1) by ring, zpow_add₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left hm1 (by positivity)

/-- The quotient error, before the rounding: `|x1/x2 - Y1/Y2| ≤ (e1 + e2 + 2^-38)·|Y1/Y2|`. -/
private theorem quot_err {x1 x2 Y1 Y2 e1 e2 : ℝ} (h1 : |x1 - Y1| ≤ e1 * |Y1|)
    (h2 : |x2 - Y2| ≤ e2 * |Y2|) (he1' : e1 ≤ 2 ^ (-20 : ℤ)) (he2' : e2 ≤ 2 ^ (-20 : ℤ))
    (hY2 : Y2 ≠ 0) :
    x2 ≠ 0 ∧ |x1 / x2 - Y1 / Y2| ≤ (e1 + e2) * |Y1 / Y2| + 2 ^ (-38 : ℤ) * |Y1 / Y2| := by
  rw [show (2 : ℝ) ^ (-20 : ℤ) = 1 / 2 ^ 20 by norm_num] at he1' he2'
  rw [show (2 : ℝ) ^ (-38 : ℤ) = 1 / 2 ^ 38 by norm_num]
  have hA2 : 0 < |Y2| := abs_pos.2 hY2
  have hx2 : (1 - e2) * |Y2| ≤ |x2| := by
    have := abs_sub_abs_le_abs_sub Y2 x2
    rw [abs_sub_comm] at this
    linarith only [this, h2]
  have hx20 : x2 ≠ 0 := by
    intro h; rw [h, abs_zero] at hx2
    have : 0 < (1 - e2) * |Y2| := mul_pos (by linarith only [he2']) hA2
    linarith only [this, hx2]
  refine ⟨hx20, ?_⟩
  set Z := Y1 / Y2
  set d := |x1 / x2 - Z|
  have hY1 : Y1 = Z * Y2 := by simp only [Z]; field_simp
  have hd0 : 0 ≤ d := abs_nonneg _
  have hA : 0 ≤ |Z| := abs_nonneg _
  have key : d * |x2| ≤ (e1 + e2) * |Z| * |Y2| := by
    have e : d * |x2| = |(x1 - Y1) - Z * (x2 - Y2)| := by
      simp only [d]; rw [← abs_mul]; congr 1; rw [hY1]; field_simp; ring
    rw [e]
    have hm : |Z * (x2 - Y2)| ≤ |Z| * (e2 * |Y2|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 hA
    have hY1' : |Y1| = |Z| * |Y2| := by rw [hY1, abs_mul]
    have := abs_sub (x1 - Y1) (Z * (x2 - Y2))
    rw [hY1'] at h1
    nlinarith only [this, hm, h1]
  have k2 : d * ((1 - e2) * |Y2|) ≤ d * |x2| := mul_le_mul_of_nonneg_left hx2 hd0
  have k3 : d * (1 - e2) ≤ (e1 + e2) * |Z| := by
    have : (d * (1 - e2)) * |Y2| ≤ ((e1 + e2) * |Z|) * |Y2| := by linarith only [k2, key]
    exact le_of_mul_le_mul_right this hA2
  have k4 : (e1 + e2) * |Z| ≤ (2 / 2 ^ 20) * |Z| :=
    mul_le_mul_of_nonneg_right (by linarith only [he1', he2']) hA
  have k5 : e2 * d ≤ (1 / 2 ^ 20) * d := mul_le_mul_of_nonneg_right he2' hd0
  have k6 : d ≤ 2 * (2 / 2 ^ 20) * |Z| := by nlinarith only [k3, k4, k5, hd0]
  nlinarith only [k3, k5, k6]

private theorem div_fin32 {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (127 : ℤ)) : Fin32 (a / b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb ?_
    (hr.trans big_le_posMax)
  cases hz : (ExecFloat.Binary.toModel b).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hb0

private theorem div_val32 {a b : Binary32} (hb : Fin32 b) (h : Fin32 (a / b)) :
    val (a / b) = Model.roundAt fmt (val a / val b) := by
  have h' : (Model.div (ExecFloat.Binary.toModel a)
      (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin32 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hDiv] at h
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_hDiv]
  exact Model.toReal_div_eq_roundAt _ _ fmt_ieee hb h'

/-- From faithful to relative, where `|v| ≥ 2^-61`. -/
private theorem rel_of_faithful {y v : ℝ} (h : |y - v| ≤ ulp v) (hv : 1 / 2 ^ 61 ≤ |v|) :
    |y - v| ≤ 2 ^ (-23 : ℤ) * |v| :=
  h.trans (ulp_le_rel (le_trans (by norm_num) hv))

/-- **The quotient of a faithful `sin` by a faithful `cos`** is within `2^3` ulp of `tan`, where
`|sin x|, |cos x| ≥ 2^-61`. -/
private theorem tan_quot {s c : Binary32} {x : ℝ} (hs : Fin32 s) (hc : Fin32 c)
    (hS : |val s - Real.sin x| ≤ ulp (Real.sin x)) (hC : |val c - Real.cos x| ≤ ulp (Real.cos x))
    (hsl : 1 / 2 ^ 61 ≤ |Real.sin x|) (hcl : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    Fin32 (s / c) ∧ |val (s / c) - Real.tan x| ≤ 2 ^ (3 : ℤ) * ulp (Real.tan x) := by
  have h1 := rel_of_faithful hS hsl
  have h2 := rel_of_faithful hC hcl
  have hY20 : Real.cos x ≠ 0 := fun h => by
    rw [h, abs_zero] at hcl; exact absurd hcl (not_le.2 (by positivity))
  obtain ⟨hx20, hd⟩ := quot_err h1 h2 (by norm_num) (by norm_num) hY20
  rw [Real.tan_eq_sin_div_cos]
  set Z := Real.sin x / Real.cos x
  have hc1 := Real.abs_cos_le_one x
  have hs1 := Real.abs_sin_le_one x
  have hZa : |Z| = |Real.sin x| / |Real.cos x| := abs_div _ _
  have hcpos : 0 < |Real.cos x| := lt_of_lt_of_le (by norm_num) hcl
  have hZlo : 1 / 2 ^ 61 ≤ |Z| := by
    rw [hZa, le_div_iff₀ hcpos]
    calc 1 / 2 ^ 61 * |Real.cos x| ≤ 1 / 2 ^ 61 * 1 :=
          mul_le_mul_of_nonneg_left hc1 (by norm_num)
      _ ≤ |Real.sin x| := by linarith
  have hZhi : |Z| ≤ 2 ^ 61 := by
    rw [hZa, div_le_iff₀ hcpos]
    calc |Real.sin x| ≤ 1 := hs1
      _ = 2 ^ 61 * (1 / 2 ^ 61) := by norm_num
      _ ≤ 2 ^ 61 * |Real.cos x| := mul_le_mul_of_nonneg_left hcl (by norm_num)
  rw [show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num,
    show (2 : ℝ) ^ (-38 : ℤ) = 1 / 2 ^ 38 by norm_num] at hd
  set z := val s / val c
  have hAa := abs_nonneg Z
  have hz : |z| ≤ 2 * |Z| := by
    have := abs_sub_abs_le_abs_sub z Z
    nlinarith only [this, hd, hAa]
  have hf : Fin32 (s / c) := div_fin32 hs hc hx20 (by
    rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 by norm_num]; linarith only [hz, hZhi])
  refine ⟨hf, ?_⟩
  have hr := round_err z
  rw [← div_val32 hc hf] at hr
  rw [u_eq, η_eq] at hr
  have hU1 := ulp_ge Z
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hU1
  set U := ulp Z
  have hz2 : |z| ≤ |Z| + (1 / 2 ^ 23 + 1 / 2 ^ 23) * |Z| + 1 / 2 ^ 38 * |Z| := by
    have := abs_sub_abs_le_abs_sub z Z
    linarith only [this, hd]
  have := abs_sub_le (val (s / c)) z Z
  rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  nlinarith only [this, hr, hd, hz2, hU1, hZlo, hAa]

/-! ## Correctness -/

/-- `mathri_sinf_p0`'s full program, one branch at a time. -/
private theorem sinFull_run (P : QParams) (R : QPHParams) (name : String) (x : Binary32) :
    (sinQFullFn P R name).run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat then
        (if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wM : Binary32) then
          (sinQFn P name).run x
        else sinQPF (phHI P.lo R.bmin) (phMID P.lo R.bmin) (ExecFloat.Binary.ofNatBits R.wCh)
          (ExecFloat.Binary.ofNatBits R.wCl) (ExecFloat.Binary.ofNatBits P.wMH)
          (ExecFloat.Binary.ofNatBits P.wONE) (ExecFloat.Binary.ofNatBits P.sc)
          (P.scs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
          (ExecFloat.Binary.ofNatBits P.cc)
          (P.ccs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x)
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
  unfold sinQFullFn Fn1.run Exp.eval sinQFullIR
  simp only [Exp.evalP, Env.get, sinQPHIR, phGIR_eval, sinQKIR_eval, sinQPF, phHiLo, phG4, phF4,
    decide_eq_true_eq]
  rfl

/-- `mathri_cosf_p0`'s full program, one branch at a time. -/
private theorem cosFull_run (P : QParams) (R : QPHParams) (name : String) (x : Binary32) :
    (cosQFullFn P R name).run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat then
        (if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wM : Binary32) then
          (cosQFn P name).run x
        else cosQPF (phHI P.lo R.bmin) (phMID P.lo R.bmin) (ExecFloat.Binary.ofNatBits R.wCh)
          (ExecFloat.Binary.ofNatBits R.wCl) (ExecFloat.Binary.ofNatBits P.wMH)
          (ExecFloat.Binary.ofNatBits P.wONE) (ExecFloat.Binary.ofNatBits P.sc)
          (P.scs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
          (ExecFloat.Binary.ofNatBits P.cc)
          (P.ccs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x)
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
  unfold cosQFullFn Fn1.run Exp.eval cosQFullIR
  simp only [Exp.evalP, Env.get, cosQPHIR, phGIR_eval, sinQKIR_eval, cosQPF, phHiLo, phG4, phF4,
    decide_eq_true_eq]
  rfl

/-- The program, one branch at a time. -/
private theorem tanFull_run (P : QParams) (R : QPHParams) (name : String) (x : Binary32) :
    (tanQFullFn P R name).run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat then
        (if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wM : Binary32) then
          tanQF (ExecFloat.Binary.ofNatBits P.wT) (ExecFloat.Binary.ofNatBits P.wIP)
            (ExecFloat.Binary.ofNatBits P.wSH) (ExecFloat.Binary.ofNatBits P.wP1)
            (ExecFloat.Binary.ofNatBits P.wP2) (ExecFloat.Binary.ofNatBits P.wP3)
            (ExecFloat.Binary.ofNatBits P.wMH) (ExecFloat.Binary.ofNatBits P.wONE)
            (ExecFloat.Binary.ofNatBits P.sc)
            (P.scs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
            (ExecFloat.Binary.ofNatBits P.cc)
            (P.ccs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x
        else sinQPF (phHI P.lo R.bmin) (phMID P.lo R.bmin) (ExecFloat.Binary.ofNatBits R.wCh)
            (ExecFloat.Binary.ofNatBits R.wCl) (ExecFloat.Binary.ofNatBits P.wMH)
            (ExecFloat.Binary.ofNatBits P.wONE) (ExecFloat.Binary.ofNatBits P.sc)
            (P.scs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
            (ExecFloat.Binary.ofNatBits P.cc)
            (P.ccs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x /
          cosQPF (phHI P.lo R.bmin) (phMID P.lo R.bmin) (ExecFloat.Binary.ofNatBits R.wCh)
            (ExecFloat.Binary.ofNatBits R.wCl) (ExecFloat.Binary.ofNatBits P.wMH)
            (ExecFloat.Binary.ofNatBits P.wONE) (ExecFloat.Binary.ofNatBits P.sc)
            (P.scs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
            (ExecFloat.Binary.ofNatBits P.cc)
            (P.ccs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x)
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
  unfold tanQFullFn Fn1.run Exp.eval tanQFullIR
  simp only [Exp.evalP, Env.get, tanQIR_eval, tanQPHIR_eval, decide_eq_true_eq]

/-- Below `2^-12`, `x` is `tan x` rounded to nearest, so within `2^3` ulp. -/
private theorem tiny_close {x : Binary32} (hx : Fin32 x) (h : |val x| < 1 / 4096) :
    |val x - Real.tan (val x)| ≤ 2 ^ (3 : ℤ) * ulp (Real.tan (val x)) := by
  by_cases h0 : val x = 0
  · rw [h0, Real.tan_zero, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (le_trans (by positivity) (ulp_ge 0))
  · have hr := roundAt_tan_tiny32 (onGrid_val hx) h0 h
    exact (F32.close_of_rn (y := x) ⟨hx, hr.symm⟩ (by norm_num)).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **`mathri_tanf_p3` is within `2^3` ulp of `tan`** on every finite input, from the specs of the
`sin` and `cos` it divides. -/
theorem tanQFullIR_spec (P : QParams) (R : QPHParams) (name nS nC : String)
    (hS : SinSpecFull (sinQFullFn P R nS).run 0) (hSC : SinSpec (sinQFn P nS).run P.M 0)
    (hC : CosSpecFull (cosQFullFn P R nC).run 0)
    (hCS : ∀ x : Binary32, Fin32 x → |val x| ≤ P.M →
      Fin32 (cosQSF (ExecFloat.Binary.ofNatBits P.wIP) (ExecFloat.Binary.ofNatBits P.wSH)
        (ExecFloat.Binary.ofNatBits P.wP1) (ExecFloat.Binary.ofNatBits P.wP2)
        (ExecFloat.Binary.ofNatBits P.wP3) (ExecFloat.Binary.ofNatBits P.wMH)
        (ExecFloat.Binary.ofNatBits P.wONE) (ExecFloat.Binary.ofNatBits P.sc)
        (P.scs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
        (ExecFloat.Binary.ofNatBits P.cc)
        (P.ccs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x) ∧
      |val (cosQSF (ExecFloat.Binary.ofNatBits P.wIP) (ExecFloat.Binary.ofNatBits P.wSH)
        (ExecFloat.Binary.ofNatBits P.wP1) (ExecFloat.Binary.ofNatBits P.wP2)
        (ExecFloat.Binary.ofNatBits P.wP3) (ExecFloat.Binary.ofNatBits P.wMH)
        (ExecFloat.Binary.ofNatBits P.wONE) (ExecFloat.Binary.ofNatBits P.sc)
        (P.scs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
        (ExecFloat.Binary.ofNatBits P.cc)
        (P.ccs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x) -
          Real.cos (val x)| ≤ ulp (Real.cos (val x)))
    (hdT : decodes P.wT P.tT = true) (hdM : decodes R.wM P.M = true)
    (hT26 : 1 / 2 ^ 26 ≤ P.tT) (hT12 : P.tT ≤ 1 / 4096) (hTM : P.tT ≤ P.M) :
    TanSpecFull (tanQFullFn P R name).run 3 := by
  obtain ⟨hTf, hTv⟩ := of_decodes hdT
  obtain ⟨hMf, hMv⟩ := of_decodes hdM
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have hT26r : (1 : ℝ) / 2 ^ 26 ≤ P.tT := by have := cq hT26; push_cast at this; exact this
  have hT12r : (P.tT : ℝ) ≤ 1 / 4096 := by have := cq hT12; push_cast at this; exact this
  have hTMr : (P.tT : ℝ) ≤ P.M := cq hTM
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  refine ⟨?_, ?_, ?_⟩
  · -- finite inputs
    intro x hx
    have hfw := (fin_iff_word x).1 hx
    have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    have hsr := sinFull_run P R nS x
    have hcr := cosFull_run P R nC x
    rw [word_abs_toNat _ (hw x), hinf] at hsr hcr
    rw [tanFull_run, word_abs_toNat _ (hw x), hinf]
    simp only [hlt, ite_true] at hsr hcr ⊢
    by_cases hc : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wM : Binary32)
    · simp only [hc, ite_true]
      have hxM : |val x| ≤ P.M := by
        rw [← hMv, ← val_abs hx]; exact ((lt_iff (abs_fin hx) hMf).1 hc).le
      unfold tanQF
      by_cases ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits P.wT : Binary32)
      · simp only [ht, decide_true, ite_true]
        refine ⟨hx, tiny_close hx ?_⟩
        have := (lt_iff (abs_fin hx) hTf).1 ht
        rw [val_abs hx, hTv] at this
        linarith
      simp only [ht, decide_false, Bool.false_eq_true, ite_false]
      have hge : (P.tT : ℝ) ≤ |val x| := by
        rw [← hTv, ← val_abs hx]
        exact not_lt.1 (fun h => ht ((lt_iff (abs_fin hx) hTf).2 h))
      obtain ⟨hsf, hsb⟩ := hSC x hx hxM
      have e := sinQIR_eval (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) P.wT P.wIP
        P.wSH P.wP1 P.wP2 P.wP3 P.wMH P.wONE P.sc P.scs P.cc P.ccs x
      have e' : (sinQFn P nS).run x = _ := e
      rw [e'] at hsf hsb
      unfold sinQF at hsf hsb
      simp only [ht, decide_false, Bool.false_eq_true, ite_false] at hsf hsb
      rw [zpow_zero, one_mul] at hsb
      obtain ⟨hcf, hcb⟩ := hCS x hx hxM
      obtain ⟨hsl, hcl, -⟩ := f32_sincos_lower61 hx (by linarith)
      exact tan_quot hsf hcf hsb hcb hsl hcl
    · simp only [hc, ite_false] at hsr hcr ⊢
      have hge : (P.M : ℝ) ≤ |val x| := by
        rw [← hMv, ← val_abs hx]
        exact not_lt.1 (fun h => hc ((lt_iff (abs_fin hx) hMf).2 h))
      obtain ⟨hsf, hsb⟩ := hS.1 x hx
      obtain ⟨hcf, hcb⟩ := hC.1 x hx
      rw [hsr] at hsf hsb
      rw [hcr] at hcf hcb
      rw [zpow_zero, one_mul] at hsb hcb
      obtain ⟨hsl, hcl, -⟩ := f32_sincos_lower61 hx (by linarith)
      exact tan_quot hsf hcf hsb hcb hsl hcl
  · -- NaN and infinities
    intro x hx
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    rw [tanFull_run, word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide
  · -- signed zeros
    intro x hx h0
    have hfw := (fin_iff_word x).1 hx
    have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    rw [tanFull_run, word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_true]
    have hTpos : (0 : ℝ) < P.tT := lt_of_lt_of_le (by norm_num) hT26r
    have hc : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wM : Binary32) := by
      rw [lt_iff (abs_fin hx) hMf, val_abs hx, h0, abs_zero, hMv]; linarith
    simp only [hc, ite_true]
    unfold tanQF
    have hT : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits P.wT : Binary32) := by
      rw [lt_iff (abs_fin hx) hTf, val_abs hx, h0, abs_zero, hTv]; exact hTpos
    simp only [hT, decide_true, ite_true]

end Mathri.Tan
