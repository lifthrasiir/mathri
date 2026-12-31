/-
`log x + c` in every rounding mode (`lnAddM`): `Mathri.Log1p.lnAddP` (the kernel of `log2_p0`,
the product by `LH + LL ≈ log 2`, `c` added to the low part) with every operation rounding in the
caller's mode `m` (`Mathri.Log2.l2mKerB`, `Mathri.Log.lnHeadM`), and the last sum replaced by the
correction `Mathri.F64.fixDD`:

    (h, l) = log2's kernel on x in the mode m
    rh = h·LH,  t = fma(h, LL, fma(h, LH, -rh)),  lo = fma(l, LH, t + c)
    y = rh + lo,  e = (rh - y) + lo,  result y + (e + e)

`lnAddM_spec`: in a directed mode, for finite `x ≥ 1` with `log x ≥ 2^-40` and a small `c`
(`|c| ≤ log x/2^10`), faithful against any `T` within `|T|/2^60` of `log x + c`: `h + l` is within
`1.24·2^-55·|log2 x|` of `log2 x` in a directed mode (`Mathri.Log2.l2mKerB_spec`), and the sum
within `(2^-54 - 2^-60)·|T|` of `T` (`lnAddM_real`).

`lnSumM_spec` allows a target within `|T|/2^56`. For p3 and above the quick version returns
`y` directly with an eight-ulp bound.
-/
module

public import Mathri.Log.F64.AnyMode.Fn
import Mathri.Log.F64.AnyMode.Err
import Mathri.Log.F64.Spec
import Mathri.Log2.F64.Spec
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model and the program -/

/-- Logarithms for p3 and weaker grades can round the sum directly. -/
def lnGrade (quick : Bool) : ℤ := if quick then 3 else 0

noncomputable def lnEnd (quick : Bool) (m : Mode) (h l : Binary64) : Binary64 :=
  if quick then ExecFloat.Binary.add h l m else fixDD m h l

theorem lnEnd_spec (quick : Bool) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h l : Binary64}
    (fh : Fin64 h) (fl : Fin64 l) (hh1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h|)
    (hh2 : |val h| ≤ 2 ^ (1000 : ℤ)) (hl : |val l| ≤ |val h| / 4) {v : ℝ}
    (hv : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v|) (hV : |val h + val l - v| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |v|) :
    Fin64 (lnEnd quick m h l) ∧ |val (lnEnd quick m h l) - v| ≤ 2 ^ lnGrade quick * ulp v := by
  cases quick
  · simpa only [lnEnd, lnGrade, Bool.false_eq_true, ↓reduceIte, zpow_zero, one_mul] using
      fixDD_faithful hm fh fl hh1 hh2 hl hv hV
  have big : |val h + val l| ≤ 2 ^ (1023 : ℤ) := by
    refine (abs_add_le _ _).trans ?_
    norm_num at hh2 ⊢
    linarith only [hh2, hl]
  obtain ⟨f, e⟩ := addM_err m fh fl big
  refine ⟨f, (abs_sub_le _ (val h + val l) v).trans ?_⟩
  have hsum : |val h + val l| ≤ |val h + val l - v| + |v| := by
    simpa only [sub_add_cancel] using abs_add_le (val h + val l - v) v
  have ul := ulp_ge v
  change |val (ExecFloat.Binary.add h l m) - _| + _ ≤ (2 : ℝ) ^ (3 : ℤ) * ulp v
  rw [u_eq] at e
  norm_num at hv ul e ⊢
  linarith only [hV, hsum, e, ul, hv]

/-- `log x + c` in the mode `m`, for a normal `x > 0`. -/
noncomputable def lnSumM (quick : Bool) (m : Mode) (W : L64Words) (x c : Binary64) : Binary64 :=
  let r := l2mKerB m (l2mBody m W) W x (d64 w1024)
  let q := lnHeadM m r.1
  lnEnd quick m q.1 (ExecFloat.Binary.fma r.2 (d64 wLnH) (ExecFloat.Binary.add q.2 c m) m)

noncomputable def lnAddM (m : Mode) (W : L64Words) (x c : Binary64) : Binary64 :=
  lnSumM false m W x c

/-- `lnSumM` on `[x, c, …]`. -/
def lnSumMIR (quick : Bool) (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [a, x, c, …]
  .note (.rem "log(x) + c for a normal x > 0 and a small c, in the current rounding mode.\nlog2's \
      kernel gives h + l ~= log2(x); a = 1024 is its exponent offset.") <|
  .let_ "a" (.f64 w1024)
  -- [x, a, x, c, …]
  (.let_ "x" (v# 1)
  -- [l, h, x, a, x, c, …]
  (.unpack (names := ["h", "l"]) (l64pKerIR W)
  -- rh: [rh, l, h, x, a, x, c, …]
  (.note (.rem "Times log 2 = LH + LL: rh + t + l*LH ~= log(x), t the low part of h*(LH + LL)") <|
  .let_ "rh" (.mul64 (v# 1) (.f64 wLnH))
  -- t: [t, rh, l, h, x, a, x, c, …]
  (.let_ "t" (.fma64 (v# 2) (.f64 wLnL) (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))))
  -- lo: [lo, t, rh, l, h, x, a, x, c, …]
  (.let_ "lo" (.fma64 (v# 2) (.f64 wLnH) (.add64 (v# 0) (v# 7)))
    (if quick then .add64 (v# 2) (v# 0) else
      -- y: [y, lo, t, rh, …]
      (.note (.rem "e = (rh - y) + lo is what rounding y = rh + lo lost; y + (e + e) is \
          the\ncorrection that keeps a directed rounding faithful") <|
      .let_ "y" (.add64 (v# 2) (v# 0))
      -- e: [e, y, lo, t, rh, …]
      (.let_ "e" (.add64 (.sub64 (v# 3) (v# 0)) (v# 1))
        (.add64 (v# 1) (.add64 (v# 0) (v# 0)))))))))))

def lnAddMIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  lnSumMIR false W

theorem lnSumMIR_evalM (quick : Bool) (W : L64Words) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x c : Binary64) (ρ : Env Γ) :
    (lnSumMIR quick W).evalM m pool (.cons x (.cons c ρ)) = lnSumM quick m W x c := by
  cases quick <;> simp only [lnSumMIR, lnSumM, lnEnd, Bool.false_eq_true, ↓reduceIte, lnHeadM, fixDD, Exp.evalM, l64pKerIR_evalM, Env.pushT,
    List.reverseAux, Env.get]

theorem lnAddMIR_evalM (W : L64Words) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x c : Binary64) (ρ : Env Γ) :
    (lnAddMIR W).evalM m pool (.cons x (.cons c ρ)) = lnAddM m W x c :=
  lnSumMIR_evalM false W m pool x c ρ

/-! ## The error on real numbers -/

/-- **The sum** `rh + d`, `d = RM(A + RM(t + c))`, against `T`, from `ln_sumGM`'s bounds on
`rh + A + t` against `ℓ` (the constants of `log2_p0`'s kernel in a directed mode). -/
theorem lnAddM_real {ℓ c T rh A t m d : ℝ}
    (s1 : |rh + A + t - ℓ| ≤ (11 / 10 * (9 / 2 ^ 58) + 1 / 2 ^ 80 +
      145 / 100 * (3 / 2 * (1 / 256) + 1 / 2 ^ 30) / 2 ^ 55 + 1 / 2 ^ 100) * |ℓ|)
    (s2 : |A| ≤ 101 / 100 * (3 / 2 * (1 / 256) + 1 / 2 ^ 30) * |ℓ|) (s3 : |t| ≤ 1 / 2 ^ 50 * |ℓ|)
    (hc : |c| ≤ |ℓ| / 2 ^ 10) (hℓ : 1 / 2 ^ 40 ≤ |ℓ|)
    (hm : |m - (t + c)| ≤ 1 / 2 ^ 52 * |t + c| + 1 / 2 ^ 1000)
    (hd : |d - (A + m)| ≤ 1 / 2 ^ 52 * |A + m| + 1 / 2 ^ 1000)
    (hT : |ℓ + c - T| ≤ |T| / 2 ^ 56) :
    |rh + d - T| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |T| ∧ |d| ≤ |rh| / 4 ∧ |ℓ| / 2 ≤ |rh| ∧
      |rh| ≤ 2 * |ℓ| ∧ |ℓ| / 2 ≤ |T| := by
  have htc := abs_add_le t c
  have bm : |m - (t + c)| ≤ 1 / 2 ^ 52 * (|t| + |c|) + 1 / 2 ^ 1000 := by
    have := mul_le_mul_of_nonneg_left htc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hm, this]
  have bAm : |A + m| ≤ |A| + (|t| + |c|) + (1 / 2 ^ 52 * (|t| + |c|) + 1 / 2 ^ 1000) := by
    have k1 := abs_add_le A m
    have k2 : |m| ≤ |t + c| + |m - (t + c)| := by
      have := abs_add_le (t + c) (m - (t + c)); rwa [add_sub_cancel] at this
    linarith only [k1, k2, htc, bm]
  have bd : |d - (A + m)| ≤
      1 / 2 ^ 52 * (|A| + (|t| + |c|) + (1 / 2 ^ 52 * (|t| + |c|) + 1 / 2 ^ 1000)) +
        1 / 2 ^ 1000 := by
    have := mul_le_mul_of_nonneg_left bAm (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hd, this]
  have e : rh + d - (ℓ + c) = (rh + A + t - ℓ) + (m - (t + c)) + (d - (A + m)) := by ring
  have h3 := abs_add_three (rh + A + t - ℓ) (m - (t + c)) (d - (A + m))
  rw [← e] at h3
  have hA0 := abs_nonneg A
  have ht0 := abs_nonneg t
  have hc0 := abs_nonneg c
  -- `|rh + d - (ℓ + c)| ≤ 1.3·2^-55·|ℓ|`
  have E1 : |rh + d - (ℓ + c)| ≤ 135 / 100 / 2 ^ 55 * |ℓ| := by
    linarith only [h3, s1, s2, s3, hc, hℓ, bm, bd, hA0, ht0, hc0]
  -- `|ℓ|` against `|T|`
  have k1 : |ℓ| ≤ |ℓ + c - T| + |T| + |c| := by
    have := abs_add_three (ℓ + c - T) T (-c)
    rw [abs_neg, show ℓ + c - T + T + -c = ℓ by ring] at this; exact this
  have hT0 := abs_nonneg T
  have hX : |ℓ| ≤ (1 + 1 / 2 ^ 9) * |T| := by linarith only [k1, hT, hc, hT0]
  have hY : |T| ≤ (1 + 1 / 2 ^ 9) * |ℓ| := by
    have := abs_add_three (T - (ℓ + c)) ℓ c
    rw [show T - (ℓ + c) + ℓ + c = T by ring, abs_sub_comm] at this
    linarith only [this, hT, hc, hX]
  have E2 : |rh + d - T| ≤ |rh + d - (ℓ + c)| + |ℓ + c - T| := by
    have := abs_add_le (rh + d - (ℓ + c)) (ℓ + c - T)
    rwa [show rh + d - (ℓ + c) + (ℓ + c - T) = rh + d - T by ring] at this
  have hd1 : |d| ≤ 1 / 100 * |ℓ| := by
    have := abs_sub_abs_le_abs_sub d (A + m)
    linarith only [this, bd, bAm, s2, s3, hc, hℓ, hA0, ht0, hc0]
  have hrh : |ℓ| - |rh| ≤ |rh + d - ℓ| + |d| := by
    have k1 := abs_sub_abs_le_abs_sub ℓ rh
    rw [show ℓ - rh = -(rh + d - ℓ) + d by ring] at k1
    have k2 := abs_add_le (-(rh + d - ℓ)) d
    rw [abs_neg] at k2
    linarith only [k1, k2]
  have hrh2 : |rh| - |ℓ| ≤ |rh + d - ℓ| + |d| := by
    have := abs_sub_abs_le_abs_sub rh ℓ
    rw [show rh - ℓ = (rh + d - ℓ) - d by ring] at this
    have := abs_sub (rh + d - ℓ) d
    linarith only [‹|rh| - |ℓ| ≤ |rh + d - ℓ - d|›, this]
  have E3 : |rh + d - ℓ| ≤ |rh + d - (ℓ + c)| + |c| := by
    have := abs_add_le (rh + d - (ℓ + c)) c
    rwa [show rh + d - (ℓ + c) + c = rh + d - ℓ by ring] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [E2, E1, hT, hX, hT0]
  · linarith only [hd1, hrh, hrh2, E3, E1, hc, hd1, hℓ]
  · linarith only [hrh, E3, E1, hc, hd1, hℓ]
  · linarith only [hrh2, E3, E1, hc, hd1, hℓ]
  · linarith only [hY, hX, hℓ]

/-! ## The binary64 result -/

private theorem two_eta' : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **`log x + c` in a directed mode**, within the selected grade against `T`, for finite `x ≥ 1` with
`log x ≥ 2^-40`, `|c| ≤ log x/2^10` and `T` within `|T|/2^56` of `log x + c`. -/
theorem lnSumM_spec (quick : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x c : Binary64} (fx : Fin64 x)
    (hx1 : 1 ≤ val x) (fc : Fin64 c) (hL : 1 / 2 ^ 40 ≤ Real.log (val x))
    (hc : |val c| ≤ Real.log (val x) / 2 ^ 10) {T : ℝ}
    (hT : |Real.log (val x) + val c - T| ≤ |T| / 2 ^ 56) :
    Fin64 (lnSumM quick m W x c) ∧ |val (lnSumM quick m W x c) - T| ≤ 2 ^ lnGrade quick * ulp T := by
  obtain ⟨fH, -, hLn, hLL, hLH1, hLH2⟩ := lnw64_spec
  obtain ⟨fa, va⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  have hpos : 0 < val x := lt_of_lt_of_le one_pos hx1
  obtain ⟨g1, g2, e1, e2, -⟩ := l2mKerB_spec m (by norm_num) (by norm_num) (l2mBody_ok m hI hP)
    hI.tab htab2 fx (le_trans (by norm_num) hx1) fa (A := 1024) (by rw [va]; norm_num)
    (Or.inl rfl)
  push_cast at e1 e2
  rw [show Real.logb 2 (val x) + 1024 - 1024 = Real.logb 2 (val x) by ring] at e1 e2
  set y := Real.logb 2 (val x) with hyd
  set h := (l2mKerB m (l2mBody m W) W x (d64 w1024)).1
  set l := (l2mKerB m (l2mBody m W) W x (d64 w1024)).2
  have hℓ : Real.log (val x) = y * Real.log 2 := Mathri.Real.log_eq_logb2 _
  have hy1 := abs_logb2_le64 fx hpos
  have hy0 : 0 ≤ y := Real.logb_nonneg (by norm_num) hx1
  have hl2 := Mathri.Real.log2_lt
  have hl1 := Mathri.Real.log2_gt
  have hy : 1 / 2 ^ 54 ≤ |y| := by
    rw [abs_of_nonneg hy0]
    by_contra hc'
    push Not at hc'
    have := mul_le_mul_of_nonneg_right hc'.le Mathri.Real.log2_pos.le
    rw [← hℓ] at this
    linarith only [this, hL, hl2]
  have hKy : (11 / 10 * (9 / 2 ^ 58) + 1 / 2 ^ 80) * |y| ≤ 1 / 2 ^ 50 * |y| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg y)
  have hH1 : |val h| ≤ 1100 := by
    have k1 := abs_sub (val h + val l - y) (val l - y)
    rw [show val h + val l - y - (val l - y) = val h by ring] at k1
    have k2 := abs_sub (val l) y
    have : (3 / 2 * (1 / 256) + 1 / 2 ^ 30) * |y| ≤ 1 / 128 * |y| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg y)
    linarith only [k1, k2, e1, e2, hy1, hKy, this, abs_nonneg y]
  have hH0 : 1 / 2 ^ 56 ≤ |val h| := by
    have k1 := abs_sub_abs_le_abs_sub y (val h)
    have k2 : |y - val h| ≤ |val h + val l - y| + |val l| := by
      have := abs_add_le (-(val h + val l - y)) (val l)
      rw [abs_neg, show -(val h + val l - y) + val l = y - val h by ring] at this; exact this
    have : (3 / 2 * (1 / 256) + 1 / 2 ^ 30) * |y| ≤ 1 / 128 * |y| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg y)
    linarith only [k1, k2, e1, e2, hy, hKy, this]
  obtain ⟨f1, f2, er, e1', he, et⟩ := lnHeadM_spec m g1 hH1 hH0
  have hLH : |val (d64 wLnH)| ≤ 7 / 10 := by
    rw [abs_le]; constructor <;> linarith only [hLH1, hLH2]
  obtain ⟨s1, s2, s3⟩ := ln_sumGM Mathri.Real.log2_gt (by norm_num) (by norm_num) (by norm_num) e1
    e2 hLn hLL hLH he er et hy (by positivity) two_eta'
  rw [← hℓ] at s1 s2 s3
  set ℓ := Real.log (val x)
  have hℓ0 : |ℓ| = ℓ := abs_of_pos (lt_of_lt_of_le (by norm_num) hL)
  have hℓ1 : ℓ ≤ 750 := by
    rw [hℓ]; nlinarith only [hy1, hl2, le_abs_self y, hy0]
  -- `m = RM(t + c)`
  set t := val (lnHeadM m h).2
  have htc : |t + val c| ≤ 1 := by
    have := abs_add_le t (val c)
    have : ℓ / 2 ^ 10 ≤ 3 / 4 := by linarith only [hℓ1]
    linarith only [‹|t + val c| ≤ _›, s3, hc, hℓ0, hℓ1, this]
  obtain ⟨fM, eM⟩ := addM_err m f2 fc (htc.trans (by norm_num))
  rw [show 2 * u = 1 / 2 ^ 52 by rw [u_eq]; norm_num] at eM
  set M := val (ExecFloat.Binary.add (lnHeadM m h).2 c m)
  -- `d = RM(l·LH + m)`
  have hAM : |val l * val (d64 wLnH) + M| ≤ 8 := by
    have k1 := abs_add_le (val l * val (d64 wLnH)) M
    have k2 : |M| ≤ |t + val c| + |M - (t + val c)| := by
      have := abs_add_le (t + val c) (M - (t + val c)); rwa [add_sub_cancel] at this
    have : (1 : ℝ) / 2 ^ 52 * |t + val c| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left htc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52); linarith
    have : (2 : ℝ) * η ≤ 1 := by norm_num
    have : 101 / 100 * (3 / 2 * (1 / 256) + 1 / 2 ^ 30) * |ℓ| ≤ 5 := by
      rw [hℓ0]; linarith only [hℓ1]
    linarith
  obtain ⟨fd, vd⟩ := fmaM_val m g2 fH fM (hAM.trans (by norm_num))
  have ed := roundAtM_err m (val l * val (d64 wLnH) + M)
  rw [← vd, show 2 * u = 1 / 2 ^ 52 by rw [u_eq]; norm_num] at ed
  have hT' := hT
  obtain ⟨r1, r2, r3, r4, r5⟩ := lnAddM_real s1 s2 s3 (by rw [hℓ0]; exact hc)
    (by rw [hℓ0]; exact hL) (eM.trans (by linarith only [two_eta']))
    (ed.trans (by linarith only [two_eta'])) hT'
  rw [hℓ0] at r3 r4 r5
  have hdef : lnSumM quick m W x c = lnEnd quick m (lnHeadM m h).1
      (ExecFloat.Binary.fma l (d64 wLnH) (ExecFloat.Binary.add (lnHeadM m h).2 c m) m) := rfl
  rw [hdef]
  have q1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 41 := by norm_num
  have q2 : (1500 : ℝ) ≤ 2 ^ (1000 : ℤ) := by norm_num
  exact lnEnd_spec quick hm f1 fd (le_trans q1 (by linarith only [hL, r3]))
    (le_trans r4 (by linarith only [hℓ1, q2])) r2 (le_trans q1 (by linarith only [hL, r5])) r1

/-- The tighter input condition for the double-double reductions. -/
theorem lnAddM_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x c : Binary64} (fx : Fin64 x)
    (hx1 : 1 ≤ val x) (fc : Fin64 c) (hL : 1 / 2 ^ 40 ≤ Real.log (val x))
    (hc : |val c| ≤ Real.log (val x) / 2 ^ 10) {T : ℝ}
    (hT : |Real.log (val x) + val c - T| ≤ |T| / 2 ^ 60) :
    Fin64 (lnAddM m W x c) ∧ |val (lnAddM m W x c) - T| ≤ ulp T := by
  simpa only [lnAddM, lnGrade, Bool.false_eq_true, ↓reduceIte, zpow_zero, one_mul] using
    lnSumM_spec false hI hP htab2 hm fx hx1 fc hL hc
      (hT.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)))

end Mathri.Asinh
