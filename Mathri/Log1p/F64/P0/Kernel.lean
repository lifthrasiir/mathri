/-
The kernels `K x c ≈ log x + c` of the binary64 `log1p_p0` programs, with FMA
(`Mathri.Asinh.lnAddF`) or without (`lnAddD`), and the bound both keep (`LnAddOK`): on a normal
`x > 0` with `|log x| ≥ 2^-47` and `|c| ≤ 1`, the result is `RN(v)` with `v` within
`1.14·2^-55·|log x| + 1.01·2^-52·|c| + 2^-1000` of `log x + c`.

Without FMA, `lnAddD` runs log2's kernel with Dekker's products (`Mathri.Log2.l64dKer`), the
product by `log 2` as a head and a tail (`Mathri.Log.lnHeadD`), and adds `c` to the tail:

    (h, l) = l64dKer x,   (rh, d) = lnHeadD h l,   rh + (d + c)
-/
module

public import Mathri.Asinh.F64.Kernel
public import Mathri.Log2.F64.NoFma.Kernel
public import Mathri.Log.F64.NoFma.Core
import Mathri.Asinh.F64.CR.NoFma.Ziv

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.NoFma Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `log x + c` without FMA, for a normal `x > 0`. -/
noncomputable def lnAddD (W : L64Words) (x c : Binary64) : Binary64 :=
  let r := l64dKer W x (d64 w1024)
  let q := lnHeadD r.1 r.2
  q.1 + (q.2 + c)

/-- `log x + c`, with FMA or without (`nf`). -/
noncomputable def lnAddN (nf : Bool) (W : L64Words) (x c : Binary64) : Binary64 :=
  if nf then lnAddD W x c else lnAddF W x c

/-- `lnAddD` on `[x, c, …]`. -/
def lnAddDIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [a, x, c, …]
  .note (.rem "log(x) + c without FMA: log2(x) = h + l from log2's kernel, times log(2), plus c.")
  <| .let_ "a" (.f64 w1024)
  -- [x, a, x, c, …]
  (.let_ "x" (v# 1)
  -- [l, h, x, a, x, c, …]
  (.unpack (names := ["h", "l"]) (l64dKerIR W)
  -- [h1, l, h, x, a, x, c, …]
  (.note (.rem "(h + l) * log(2) as a head rh and a tail, with Dekker's split h = h1 + (h - h1).")
  <| .let_ "h1" (hiIR (v# 1) 27)
  -- [rh, h1, l, h, x, a, x, c, …]
  (.let_ "rh" (.mul64 (v# 0) (.f64 wLnHa))
  (.add64 (v# 0) (.add64 (.add64 (.mul64 (v# 2) (.f64 wLnH))
      (.add64 (.mul64 (v# 3) (.f64 wLnHb)) (.mul64 (.sub64 (v# 3) (v# 1)) (.f64 wLnHa))))
    (v# 7)))))))

/-- `lnAddN` on `[x, c, …]`. -/
def lnAddNIR (nf : Bool) (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  if nf then lnAddDIR W else lnAddIR W

theorem lnAddNIR_eval (nf : Bool) (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (x c : Binary64) (ρ : Env Γ) :
    (lnAddNIR nf W).evalP pool (.cons x (.cons c ρ)) = lnAddN nf W x c := by
  cases nf
  · exact lnAddIR_eval W pool x c ρ
  · simp only [lnAddNIR, lnAddN, ite_true, lnAddDIR, lnAddD, lnHeadD, hiIR, hi, hiWord,
      Exp.evalP, l64dKerIR_eval, Env.pushT, List.reverseAux, Env.get]

/-- The bound of a kernel `K x c ≈ log x + c`. -/
def LnAddOK (K : Binary64 → Binary64 → Binary64) : Prop :=
  ∀ x c : Binary64, Fin64 x → 2 ^ (-1022 : ℤ) ≤ val x → 1 / 2 ^ 47 ≤ |Real.log (val x)| →
    Fin64 c → |val c| ≤ 1 →
    Fin64 (K x c) ∧ ∃ v : ℝ, val (K x c) = Model.roundAt fmt v ∧
      |v - (Real.log (val x) + val c)| ≤
        |Real.log (val x)| * (57 / 50) / 2 ^ 55 + 101 / 100 / 2 ^ 52 * |val c| + 1 / 2 ^ 1000

section
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
  (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
include hI

/-- **With FMA** (`Mathri.Asinh.lnAdd_spec`). -/
theorem lnAddF_ok : LnAddOK (lnAddF W) := fun x _ hx hlo _ fc hc => by
  obtain ⟨f, v, hv, e⟩ := lnAdd_spec hI hx hlo fc hc
  refine ⟨f, v, hv, e.trans ?_⟩
  have := abs_nonneg (Real.log (val x))
  linarith only [this]

set_option maxRecDepth 8000 in
/-- **Without FMA.** -/
theorem lnAddD_ok : LnAddOK (lnAddD W) := fun x c hx hlo hL fc hc => by
  obtain ⟨g1, g2, k1, k2, -⟩ := lnKerD_spec hI hx hlo
  have hy1 := abs_logb2_normal hx hlo
  have hlog : Real.log (val x) = Real.logb 2 (val x) * Real.log 2 := Mathri.Real.log_eq_logb2 _
  have hΛ0 := Mathri.Real.log2_pos
  have hΛ1 := Mathri.Real.log2_lt
  have hΛ2 := Mathri.Real.log2_gt
  have hη := η_tiny
  have hu : u = 1 / 2 ^ 53 := by norm_num
  set y := Real.logb 2 (val x)
  set ℓ := Real.log (val x)
  have hya : |ℓ| = |y| * Real.log 2 := by rw [hlog, abs_mul, abs_of_pos hΛ0]
  have hy0 := abs_nonneg y
  have hy : 1 / 2 ^ 54 ≤ |y| := by nlinarith only [hya, hL, hΛ1, hy0]
  obtain ⟨f1, f2, s, d, b1⟩ := lnHeadD_spec g1 g2 k1 k2 hy hy1
  rw [← hlog] at s
  unfold lnAddD
  dsimp only
  set q := lnHeadD (l64dKer W x (d64 w1024)).1 (l64dKer W x (d64 w1024)).2
  have bq : |val q.2| ≤ 1 := by linarith only [d, hy1]
  have fm : Fin64 (q.2 + c) := add_fin f2 fc (big1023 (by
    have := abs_add_le (val q.2) (val c); linarith only [this, bq, hc]))
  have em := roundAt_err (val q.2 + val c)
  rw [← add_val fm, hu] at em
  set m := val (q.2 + c)
  have bm : |m| ≤ 3 := by
    have k1 := abs_sub_abs_le_abs_sub m (val q.2 + val c)
    have k2 := abs_add_le (val q.2) (val c)
    linarith only [k1, k2, em, bq, hc, hη]
  have fy : Fin64 (q.1 + (q.2 + c)) := add_fin f1 fm (big1023 (by
    have := abs_add_le (val q.1) m; linarith only [this, b1, bm]))
  refine ⟨fy, val q.1 + m, add_val fy, ?_⟩
  have e1 : |val q.1 + m - (ℓ + val c)| ≤
      |val q.1 + val q.2 - ℓ| + |m - (val q.2 + val c)| := by
    have := abs_add_le (val q.1 + val q.2 - ℓ) (m - (val q.2 + val c))
    rwa [show val q.1 + val q.2 - ℓ + (m - (val q.2 + val c)) = val q.1 + m - (ℓ + val c) by ring]
      at this
  have e2 : |val q.2 + val c| ≤ |val q.2| + |val c| := abs_add_le _ _
  have hℓ0 := abs_nonneg ℓ
  have hd : |val q.2| ≤ |ℓ| / 2 ^ 11 := by nlinarith only [d, hya, hΛ2, hy0]
  have hs : (37 / 2 ^ 69 + 1 / 2 ^ 12 / 2 ^ 51 + 1 / 2 ^ 65 : ℝ) * |ℓ| ≤ |ℓ| / 2 ^ 61 := by
    nlinarith only [hℓ0]
  have hc0 := abs_nonneg (val c)
  linarith only [e1, e2, s, hs, em, hd, hη, hℓ0, hc0]

end

end Mathri.Log1p
