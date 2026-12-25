/-
`log x + c` on the kernel of the binary64 `log2_p0` (`Mathri.Log2.l64pKer`), the FMA kernel of
`mathri_log1p_p0`. As `Mathri.Asinh.lnAddF`, on `log2_p0`'s kernel in place of `cr`'s:

    (h, l) = log2_p0's kernel on x                within (1.1·2^-55 + 2^-80)·|log2 x|
    rh = h·LH,  t = fma(h, LL, fma(h, LH, -rh))
    rh + fma(l, LH, t + c)                         ≈ log x + c

`lnAddP_ok`: the result is `RN(v)` with `v` within `1.14·2^-55·|log x| + 1.01·2^-52·|c| + 2^-1000` of
`log x + c` (`Mathri.Asinh.LnAddSpec`, and `LnAddOK`). The kernel runs a degree-7 polynomial without the double-double steps of
`cr`'s, about 15 cycles shorter.
-/
module

public import Mathri.Log1p.F64.P0.Kernel
public import Mathri.Log2.F64.P0.Fn
import Mathri.Log.F64.Spec

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `log x + c` on `log2_p0`'s kernel, for a normal `x > 0`. -/
def lnAddP (W : L64Words) (x c : Binary64) : Binary64 :=
  let r := l64pKer W x (d64 w1024)
  let q := lnHead r.1
  q.1 + ExecFloat.Binary.fma r.2 (d64 wLnH) (q.2 + c)

/-- `lnAddP` on `[x, c, …]`. -/
def lnAddPIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [a, x, c, …]
  .note (.rem "log(x) + c: log2(x) = h + l from log2_p0's kernel, times log(2), plus c.")
  <| .let_ "a" (.f64 w1024)
  -- [x, a, x, c, …]
  (.let_ "x" (v# 1)
  -- [l, h, x, a, x, c, …]
  (.unpack (names := ["h", "l"]) (l64pKerIR W)
  -- [rh, l, h, x, a, x, c, …]
  (.note (.rem "(h + l) * log(2) = rh + (t + l*LH), with log(2) = LH + LL; then add c.")
  <| .let_ "rh" (.mul64 (v# 1) (.f64 wLnH))
  -- [t, rh, l, h, x, a, x, c, …]
  (.let_ "t" (.fma64 (v# 2) (.f64 wLnL) (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))))
  (.add64 (v# 1) (.fma64 (v# 2) (.f64 wLnH) (.add64 (v# 0) (v# 7))))))))

theorem lnAddPIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (x c : Binary64)
    (ρ : Env Γ) : (lnAddPIR W).evalP pool (.cons x (.cons c ρ)) = lnAddP W x c := by
  simp only [lnAddPIR, lnAddP, lnHead, Exp.evalP, l64pKerIR_eval, Env.pushT, List.reverseAux,
    Env.get]

/-- The sum of the head, the tail and `c`, on real numbers. -/
private theorem lnAddP_real {ℓ rh A t c m d E : ℝ}
    (hS : |rh + A + t - ℓ| ≤
      (11 / 10 * (1 / 2 ^ 55) + 1 / 2 ^ 80 + 145 / 100 * (3 / 2 * (1 / 256) + 1 / 2 ^ 30) / 2 ^ 55 +
        1 / 2 ^ 100) * |ℓ|)
    (hA : |A| ≤ 101 / 100 * (3 / 2 * (1 / 256) + 1 / 2 ^ 30) * |ℓ|) (ht : |t| ≤ 1 / 2 ^ 50 * |ℓ|)
    (hm : |m - (t + c)| ≤ 1 / 2 ^ 53 * |t + c| + E) (hd : |d - (A + m)| ≤ 1 / 2 ^ 53 * |A + m| + E)
    (hE : 0 ≤ E) :
    |rh + d - (ℓ + c)| ≤ 57 / 50 / 2 ^ 55 * |ℓ| + 101 / 100 / 2 ^ 52 * |c| + 3 * E := by
  have hl := abs_nonneg ℓ
  have hc := abs_nonneg c
  have htc := abs_add_le t c
  have bm : |m - (t + c)| ≤ 1 / 2 ^ 53 * (|t| + |c|) + E := by
    have := mul_le_mul_of_nonneg_left htc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hm, this]
  have bAm : |A + m| ≤ |A| + (|t| + |c|) + (1 / 2 ^ 53 * (|t| + |c|) + E) := by
    have k1 := abs_add_le A m
    have k2 : |m| ≤ |t + c| + |m - (t + c)| := by
      have := abs_add_le (t + c) (m - (t + c)); rwa [add_sub_cancel] at this
    linarith only [k1, k2, htc, bm]
  have bd : |d - (A + m)| ≤
      1 / 2 ^ 53 * (|A| + (|t| + |c|) + (1 / 2 ^ 53 * (|t| + |c|) + E)) + E := by
    have := mul_le_mul_of_nonneg_left bAm (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hd, this]
  have e : rh + d - (ℓ + c) = (rh + A + t - ℓ) + (m - (t + c)) + (d - (A + m)) := by ring
  rw [e]
  have h3 := abs_add_three (rh + A + t - ℓ) (m - (t + c)) (d - (A + m))
  have hA0 := abs_nonneg A
  have ht0 := abs_nonneg t
  linarith only [h3, hS, bm, bd, hA, ht, hl, hc, hE, hA0, ht0]

/-- **`log x + c` on `log2_p0`'s kernel** keeps `LnAddSpec`. -/
theorem lnAddP_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) : LnAddSpec (lnAddP W) :=
    fun {x c} hx hlo fc hc => by
  obtain ⟨fa, va⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  push_cast at va
  have k := l64KerB_spec (by norm_num) (by norm_num) (l64pBody_ok hI hP) hI.tab hx hlo fa (A := 1024)
    (by rw [va]; norm_num) (Or.inl rfl)
  rw [show Real.logb 2 (val x) + 1024 - ((1024 : ℤ) : ℝ) = Real.logb 2 (val x) by push_cast; ring]
    at k
  obtain ⟨g1, g2, k1, k2, k3⟩ := k
  have hy1 : |Real.logb 2 (val x)| ≤ 1074 := abs_logb2_le64 hx (lt_of_lt_of_le (by positivity) hlo)
  obtain ⟨fH, -⟩ := lnw64_spec
  have hη := η_tiny
  have hηp : (0 : ℝ) ≤ η := by positivity
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hlog : Real.log (val x) = Real.logb 2 (val x) * Real.log 2 := Mathri.Real.log_eq_logb2 _
  set h := (l64pKer W x (d64 w1024)).1
  set l := (l64pKer W x (d64 w1024)).2
  unfold lnAddP
  rcases k3 with hy0 | hy
  · -- `x = 1`: every value is `0`, and the sum is `c`
    rw [hy0, abs_zero, mul_zero] at k1 k2
    have l0 : val l = 0 := abs_nonpos_iff.1 k2
    have h0 : val h = 0 := abs_nonpos_iff.1 (by simpa [l0] using k1)
    obtain ⟨f1, v1, f2, v2⟩ := lnHead_zero g1 h0
    have fm : Fin64 ((lnHead h).2 + c) :=
      add_fin f2 fc (big1023 (by rw [v2, zero_add]; linarith only [hc]))
    have vm : val ((lnHead h).2 + c) = val c := by
      rw [add_val fm, v2, zero_add]; exact roundAt_of_onGrid (onGrid_val fc)
    have fd : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c)) :=
      fma_fin g2 fH fm (big1023 (by rw [l0, vm, zero_mul, zero_add]; linarith only [hc]))
    have vd : val (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c)) = val c := by
      rw [fma_val fd, l0, vm, zero_mul, zero_add]; exact roundAt_of_onGrid (onGrid_val fc)
    have fy := add_fin f1 fd (big1023 (by rw [v1, vd, zero_add]; linarith only [hc]))
    refine ⟨fy, val (lnHead h).1 + val (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c)),
      add_val fy, ?_⟩
    rw [v1, vd, hlog, hy0, zero_mul, zero_add, sub_self, abs_zero]
    positivity
  obtain ⟨f1, f2, s1, s2, s3⟩ := lnTailG (by norm_num) (by norm_num) (by norm_num) g1 k1 k2 hy hy1
  rw [← hlog] at s1 s2 s3
  set ℓ := Real.log (val x)
  have hℓ1 : |ℓ| ≤ 750 := by
    rw [hlog, abs_mul, abs_of_pos Mathri.Real.log2_pos]
    nlinarith only [hy1, Mathri.Real.log2_lt, abs_nonneg (Real.logb 2 (val x))]
  have hℓ0 := abs_nonneg ℓ
  set rh := val (lnHead h).1
  set A := val l * val (d64 wLnH)
  set t := val (lnHead h).2
  have bt : |t| ≤ 1 := by linarith only [s3, hℓ1, hℓ0]
  have bA : |A| ≤ 6 := by linarith only [s2, hℓ1, hℓ0]
  have fm : Fin64 ((lnHead h).2 + c) := add_fin f2 fc (big1023 (by
    have := abs_add_le t (val c); linarith only [this, bt, hc]))
  have em := roundAt_err (t + val c)
  rw [← add_val fm, hu] at em
  set m := val ((lnHead h).2 + c)
  have bm : |m| ≤ 3 := by
    have k1 := abs_sub_abs_le_abs_sub m (t + val c); have k2 := abs_add_le t (val c)
    linarith only [k1, k2, em, bt, hc, hη]
  have fd : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c)) :=
    fma_fin g2 fH fm (big1023 (by have := abs_add_le A m; linarith only [this, bA, bm]))
  have ed := roundAt_err (A + m)
  rw [← fma_val fd, hu] at ed
  set d := val (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c))
  have bd : |d| ≤ 10 := by
    have k1 := abs_sub_abs_le_abs_sub d (A + m); have k2 := abs_add_le A m
    linarith only [k1, k2, ed, bA, bm, hη]
  have brh : |rh| ≤ 760 := by
    have k1 := abs_add_le (rh + A + t - ℓ) (-(A + t) + ℓ)
    rw [show rh + A + t - ℓ + (-(A + t) + ℓ) = rh by ring] at k1
    have k2 := abs_add_le (-(A + t)) ℓ
    have k3 := abs_add_le A t
    rw [abs_neg] at k2
    linarith only [k1, k2, k3, s1, bt, bA, hℓ1, hℓ0]
  have fy := add_fin f1 fd (big1023 (by have := abs_add_le rh d; linarith only [this, brh, bd]))
  refine ⟨fy, rh + d, add_val fy, ?_⟩
  have := lnAddP_real s1 s2 s3 em ed hηp
  have e : 57 / 50 / 2 ^ 55 * |ℓ| = |ℓ| * (57 / 50) / 2 ^ 55 := by ring
  linarith only [this, hη, e]

/-- **`log x + c` on `log2_p0`'s kernel** keeps `LnAddOK`. -/
theorem lnAddP_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) : LnAddOK (lnAddP W) :=
  fun _ _ hx hlo _ fc hc => lnAddP_spec hI hP hx hlo fc hc

theorem lnAddPIR_ok (W : L64Words) : Mathri.Asinh.LnAddIRK (lnAddPIR W) (lnAddP W) :=
  fun pool _ x c ρ => lnAddPIR_eval W pool x c ρ

end Mathri.Log1p
