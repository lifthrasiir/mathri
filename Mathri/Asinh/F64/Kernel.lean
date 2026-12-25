/-
The logarithm of a double-double, the kernel of the binary64 `asinh` (and of `acosh` and `atanh`).

On a normal `x > 0` and a small `c`, `lnAddF` runs the kernel of the binary64 `log2_cr`
(`Mathri.Log2.l64Ker`, within `37·2^-69·|log2 x|` with `|l| ≤ 2^-12·|log2 x|`), multiplies it by
`LH + LL ≈ log 2` as `mathri_log` does (`Mathri.Log.lnHead`), and adds `c` to the low part:

    (h, l) = log2's kernel on x                  no scaling: x is normal
    rh = h·LH,  t = fma(h, LL, fma(h, LH, -rh))
    rh + fma(l, LH, t + c)                       ≈ log x + c

`lnDD K th tl = K th (tl/th)` is `log(th + tl)` for `th ≥ 1` and `|tl| ≤ 2^-48·th`, on any kernel
`K` of `LnAddSpec`: `lnAddF`, or `Mathri.Log1p.lnAddP` on `log2_p0`'s kernel.

* `lnAdd_spec`: the result is `RN(v)` with `v` within `|log x|/2^63 + 1.01·2^-52·|c| + 2^-1000`
  of `log x + c`;
* `LnAddSpec K`, which `lnAddF` keeps (`lnAddF_spec`): `RN(v)` with `v` within
  `1.14·2^-55·|log x| + 1.01·2^-52·|c| + 2^-1000` of `log x + c`;
* `lnDD_spec`: the result is `RN(v)` with `v` within `1.14·2^-55·log th + |tl/th|/2^46 + 2^-999` of
  `log(th + tl)`.

Both need FMA.
-/
module

public import Mathri.Asinh.F64.Err
public import Mathri.Log.F64.Spec
public import Mathri.Log2.F64.Kernel
import Mathri.Log2.F64.Spec
import Mathri.Log2.F64.Core

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `log x + c`, for a normal `x > 0`. -/
def lnAddF (W : L64Words) (x c : Binary64) : Binary64 :=
  let r := l64Ker W x (d64 w1024)
  let q := lnHead r.1
  q.1 + ExecFloat.Binary.fma r.2 (d64 wLnH) (q.2 + c)

/-- `log(th + tl)` on the kernel `K`, for `th ≥ 1` and `|tl| ≤ 2^-48·th`. -/
def lnDD (K : Binary64 → Binary64 → Binary64) (th tl : Binary64) : Binary64 := K th (tl / th)

/-! ## The programs -/

/-- `log x + c`, on `[x, c, …]`. -/
def lnAddIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [a, x, c, …]
  .note (.rem "log(X) + c for a normal X > 0 and a small c.\nlog2's kernel gives h + l ~= log2(X); \
      a = 1024 is its exponent offset.") <|
  .let_ "a" (.f64 w1024)
  -- [x, a, x, c, …]
  (.let_ "x" (v# 1)
  -- [l, h, x, a, x, c, …]
  (.unpack (names := ["h", "l"]) (l64KerIR W)
  -- [rh, l, h, x, a, x, c, …]
  (.note (.rem "Times log 2 = LH + LL: rh + t + l*LH, with t the low part of h*(LH + LL); c joins \
      t") <|
  .let_ "rh" (.mul64 (v# 1) (.f64 wLnH))
  -- [t, rh, l, h, x, a, x, c, …]
  (.let_ "t" (.fma64 (v# 2) (.f64 wLnL) (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))))
  (.add64 (v# 1) (.fma64 (v# 2) (.f64 wLnH) (.add64 (v# 0) (v# 7))))))))

/-- `log(th + tl)` on the kernel program `KIR`, on `[th, tl, …]`. -/
def lnDDIR (KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [c, th, tl, …], then [th, c, th, tl, …]
  .note (.rem "log(th + tl) ~= log(th) + tl/th") <|
  .let_ "c" (.div64 (v# 1) (v# 0)) (.let_ "th" (v# 1) KIR)

/-- A kernel program `KIR` that computes `K x c` on `[x, c, …]`. -/
def LnAddIRK (KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64)
    (K : Binary64 → Binary64 → Binary64) : Prop :=
  ∀ (pool : Nat → Binary32) {Γ : List Ty} (x c : Binary64) (ρ : Env Γ),
    (KIR (Γ := Γ)).evalP pool (.cons x (.cons c ρ)) = K x c

theorem lnAddIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (x c : Binary64)
    (ρ : Env Γ) : (lnAddIR W).evalP pool (.cons x (.cons c ρ)) = lnAddF W x c := by
  simp only [lnAddIR, lnAddF, lnHead, Exp.evalP, l64KerIR_eval, Env.pushT, List.reverseAux,
    Env.get]

theorem lnAddIR_ok (W : L64Words) : LnAddIRK (lnAddIR W) (lnAddF W) :=
  fun pool _ x c ρ => lnAddIR_eval W pool x c ρ

theorem lnDDIR_eval {KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIRK KIR K) (pool : Nat → Binary32)
    {Γ : List Ty} (th tl : Binary64) (ρ : Env Γ) :
    (lnDDIR KIR).evalP pool (.cons th (.cons tl ρ)) = lnDD K th tl := by
  simp only [lnDDIR, Exp.evalP, Env.get, lnDD]
  exact hK pool _ _ _

/-! ## The kernel of `log2` on a normal input -/

/-- `log2`'s kernel on a normal `x > 0`, with `a = 1024`. -/
theorem lnKer_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (hx : Fin64 x)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val x) :
    Fin64 (l64Ker W x (d64 w1024)).1 ∧ Fin64 (l64Ker W x (d64 w1024)).2 ∧
      |val (l64Ker W x (d64 w1024)).1 + val (l64Ker W x (d64 w1024)).2 - Real.logb 2 (val x)| ≤
        37 / 2 ^ 69 * |Real.logb 2 (val x)| ∧
      |val (l64Ker W x (d64 w1024)).2| ≤ 1 / 2 ^ 12 * |Real.logb 2 (val x)| ∧
      (Real.logb 2 (val x) = 0 ∨ 1 / 2 ^ 54 ≤ |Real.logb 2 (val x)|) := by
  obtain ⟨fa, va⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  push_cast at va
  rw [l64Ker_eqB]
  have k := l64KerB_spec (by norm_num) (by norm_num) (l64Body_ok hI) hI.tab hx hlo fa (A := 1024)
    (by rw [va]; norm_num) (Or.inl rfl)
  rw [show Real.logb 2 (val x) + 1024 - ((1024 : ℤ) : ℝ) = Real.logb 2 (val x) by push_cast; ring]
    at k
  obtain ⟨g1, g2, e1, e2, e3⟩ := k
  have hy := abs_nonneg (Real.logb 2 (val x))
  exact ⟨g1, g2, e1.trans (mul_le_mul_of_nonneg_right (by norm_num) hy),
    e2.trans (mul_le_mul_of_nonneg_right (by norm_num) hy), e3⟩

/-- A normal positive binary64 has `|log2 x| ≤ 1074`. -/
theorem abs_logb2_normal {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-1022 : ℤ) ≤ val x) :
    |Real.logb 2 (val x)| ≤ 1074 :=
  abs_logb2_le64 hx (lt_of_lt_of_le (by positivity) hlo)

/-! ## `log x + c` -/

/-- **`log x + c`** on a normal `x > 0` and `|c| ≤ 1`: `RN(v)`, `v` within
`|log x|/2^63 + 1.01·2^-52·|c| + 2^-1000` of `log x + c`. -/
theorem lnAdd_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x c : Binary64} (hx : Fin64 x)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val x) (fc : Fin64 c) (hc : |val c| ≤ 1) :
    Fin64 (lnAddF W x c) ∧ ∃ v : ℝ, val (lnAddF W x c) = Model.roundAt fmt v ∧
      |v - (Real.log (val x) + val c)| ≤
        |Real.log (val x)| / 2 ^ 63 + 101 / 100 / 2 ^ 52 * |val c| + 1 / 2 ^ 1000 := by
  obtain ⟨g1, g2, k1, k2, k3⟩ := lnKer_spec hI hx hlo
  have hy1 := abs_logb2_normal hx hlo
  obtain ⟨fH, -⟩ := lnw64_spec
  have hη := η_tiny
  have hηp : (0 : ℝ) ≤ η := by positivity
  have hu : u = 1 / 2 ^ 53 := by norm_num
  set h := (l64Ker W x (d64 w1024)).1
  set l := (l64Ker W x (d64 w1024)).2
  have hlog : Real.log (val x) = Real.logb 2 (val x) * Real.log 2 := Mathri.Real.log_eq_logb2 _
  unfold lnAddF
  rcases k3 with hy0 | hy
  · -- `x = 1`: every value is `0`, and the sum is `c`
    rw [hy0, abs_zero, mul_zero] at k1 k2
    have l0 : val l = 0 := abs_nonpos_iff.1 k2
    have h0 : val h = 0 := abs_nonpos_iff.1 (by simpa [l0] using k1)
    obtain ⟨f1, v1, f2, v2⟩ := lnHead_zero g1 h0
    have fm : Fin64 ((lnHead h).2 + c) := add_fin f2 fc (big1023 (by rw [v2, zero_add]; linarith only [hc]))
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
  obtain ⟨f1, f2, s1, s2, s3⟩ := lnTail g1 k1 k2 hy hy1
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
  have bA : |A| ≤ 1 := by linarith only [s2, hℓ1, hℓ0]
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
  have bd : |d| ≤ 5 := by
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
  have := lnAdd_real s1 s2 s3 em ed hηp
  linarith only [this, hη]

/-! ## Any kernel -/

/-- The bound of a kernel `K x c ≈ log x + c`, on a normal `x > 0` and `|c| ≤ 1`: `RN(v)`, `v`
within `1.14·2^-55·|log x| + 1.01·2^-52·|c| + 2^-1000` of `log x + c`. -/
def LnAddSpec (K : Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {x c : Binary64}, Fin64 x → 2 ^ (-1022 : ℤ) ≤ val x → Fin64 c → |val c| ≤ 1 →
    Fin64 (K x c) ∧ ∃ v : ℝ, val (K x c) = Model.roundAt fmt v ∧
      |v - (Real.log (val x) + val c)| ≤
        |Real.log (val x)| * (57 / 50) / 2 ^ 55 + 101 / 100 / 2 ^ 52 * |val c| + 1 / 2 ^ 1000

/-- `lnAddF` keeps `LnAddSpec`. -/
theorem lnAddF_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : LnAddSpec (lnAddF W) :=
  fun {x _} hx hlo fc hc => by
    obtain ⟨f, v, hv, e⟩ := lnAdd_spec hI hx hlo fc hc
    refine ⟨f, v, hv, e.trans ?_⟩
    have := abs_nonneg (Real.log (val x))
    linarith only [this]

/-! ## `log(th + tl)` -/

/-- **The logarithm of a double-double** `th + tl`, `th ≥ 1`, `|tl| ≤ 2^-48·th`: `RN(v)`, `v` within
`1.14·2^-55·log th + |tl/th|/2^46 + 2^-999` of `log(th + tl)`. -/
theorem lnDD_spec {K : Binary64 → Binary64 → Binary64} (hK : LnAddSpec K) {th tl : Binary64}
    (fth : Fin64 th) (fl : Fin64 tl) (h1 : 1 ≤ val th) (htl : |val tl| ≤ val th / 2 ^ 48) :
    Fin64 (lnDD K th tl) ∧ ∃ v : ℝ, val (lnDD K th tl) = Model.roundAt fmt v ∧
      |v - Real.log (val th + val tl)| ≤
        Real.log (val th) * (57 / 50) / 2 ^ 55 + |val tl / val th| / 2 ^ 46 + 1 / 2 ^ 999 := by
  have hth : 0 < val th := by linarith only [h1]
  have hε : |val tl / val th| ≤ 1 / 2 ^ 48 := by
    rw [abs_div, abs_of_pos hth, div_le_iff₀ hth]; linarith only [htl]
  have fc : Fin64 (tl / th) := div_fin fl fth hth.ne' (big1023 (by linarith only [hε]))
  have ec := roundAt_err (val tl / val th)
  rw [← div_val fth fc, show u = 1 / 2 ^ 53 by norm_num] at ec
  have bc : |val (tl / th)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (tl / th)) (val tl / val th)
    linarith only [this, ec, hε, η_tiny]
  obtain ⟨fy, v, hv, ev⟩ := hK fth (le_trans (by norm_num) h1) fc bc
  refine ⟨fy, v, hv, ?_⟩
  exact lnDD_real h1 htl rfl ec ev le_rfl (by norm_num)

end Mathri.Asinh
