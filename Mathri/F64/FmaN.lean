/-
Two exact operations of the double-double reductions with FMA, or without it (`nf`) on Dekker's
product (`Mathri.F64.dkP`), with the same values:

* `fmsN nf a b RN(ab)` is `ab - RN(ab)`, exactly (`fmsN_spec`);
* `resN nf q d n` is `RN(n - qd)` (`resN_spec`): with FMA in one rounding, without as
  `(n - RN(qd)) - (qd - RN(qd))`, where `n - RN(qd)` is exact for `qd` near `n` (Sterbenz) and
  `qd - RN(qd)` is Dekker's product, so that the last subtraction rounds `n - qd` itself;
* `fnmaN nf q d s` is `s - qd`: with FMA in one rounding, without in two (`fnmaN_spec`).
-/
module

public import Mathri.F64.TwoProd
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `ab - p` for `p = RN(ab)`: by FMA, or by Dekker's product (`nf`). -/
def fmsN (nf : Bool) (a b p : Binary64) : Binary64 :=
  if nf then dkP a b p else ExecFloat.Binary.fma a b (-p)

/-- `RN(n - qd)`: by FMA, or (`nf`) as `(n - RN(qd)) - (qd - RN(qd))`. -/
def resN (nf : Bool) (q d n : Binary64) : Binary64 :=
  if nf then (n - q * d) - dkP q d (q * d) else ExecFloat.Binary.fma (-q) d n

/-- `s - qd`: by FMA in one rounding, or (`nf`) in two. -/
def fnmaN (nf : Bool) (q d s : Binary64) : Binary64 :=
  if nf then s - q * d else ExecFloat.Binary.fma (-q) d s

/-- `fmsN` in a program. -/
def fmsNIR (nf : Bool) {Γ : List Ty} (a b p : Exp Γ .f64) : Exp Γ .f64 :=
  if nf then dkPCall a b p else .fma64 a b (.neg64 p)

/-- `resN` in a program. -/
def resNIR (nf : Bool) {Γ : List Ty} (q d n : Exp Γ .f64) : Exp Γ .f64 :=
  if nf then .sub64 (.sub64 n (.mul64 q d)) (dkPCall q d (.mul64 q d)) else .fma64 (.neg64 q) d n

/-- `fnmaN` in a program. -/
def fnmaNIR (nf : Bool) {Γ : List Ty} (q d s : Exp Γ .f64) : Exp Γ .f64 :=
  if nf then .sub64 s (.mul64 q d) else .fma64 (.neg64 q) d s

theorem fnmaNIR_eval (nf : Bool) {Γ : List Ty} (q d s : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) :
    (fnmaNIR nf q d s).evalP pool ρ = fnmaN nf (q.evalP pool ρ) (d.evalP pool ρ) (s.evalP pool ρ) := by
  cases nf <;> simp only [fnmaNIR, fnmaN, Bool.false_eq_true, ↓reduceIte, Exp.evalP]

theorem fmsNIR_eval (nf : Bool) {Γ : List Ty} (a b p : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) :
    (fmsNIR nf a b p).evalP pool ρ = fmsN nf (a.evalP pool ρ) (b.evalP pool ρ) (p.evalP pool ρ) := by
  cases nf <;> simp only [fmsNIR, fmsN, Bool.false_eq_true, ↓reduceIte, Exp.evalP, dkPCall_eval]

theorem resNIR_eval (nf : Bool) {Γ : List Ty} (q d n : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) :
    (resNIR nf q d n).evalP pool ρ = resN nf (q.evalP pool ρ) (d.evalP pool ρ) (n.evalP pool ρ) := by
  cases nf <;> simp only [resNIR, resN, Bool.false_eq_true, ↓reduceIte, Exp.evalP, dkPCall_eval]

private theorem fmsN_η : η ≤ 1 / 2 ^ 1000 := by
  show (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 1000; norm_num

private theorem fmsN_big {v : ℝ} (h : |v| ≤ 4 * 2 ^ (1000 : ℤ) + 1) : |v| ≤ 2 ^ (1023 : ℤ) := by
  have : (4 : ℝ) * 2 ^ (1000 : ℤ) + 1 ≤ 2 ^ (1023 : ℤ) := by norm_num
  linarith only [h, this]

set_option maxRecDepth 8000 in
/-- **`ab - RN(ab)`**, exactly, with FMA or without, for `2^-484 ≤ |a|, |b| ≤ 2^500` and
`|ab| ≤ 2^1000`. -/
theorem fmsN_spec (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 2 ^ (500 : ℤ))
    (hb0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|) (hb1 : |val b| ≤ 2 ^ (500 : ℤ))
    (hab : |val a * val b| ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (a * b) ∧ Fin64 (fmsN nf a b (a * b)) ∧
      val (fmsN nf a b (a * b)) = val a * val b - val (a * b) := by
  obtain ⟨fp, fd, vd⟩ := dkP_spec fa fb ha0 ha1 hb0 hb1 hab
  cases nf
  · simp only [fmsN, Bool.false_eq_true, ↓reduceIte]
    have e := roundAt_err (val a * val b)
    rw [← mul_val fp] at e
    have hu : u ≤ 1 := by norm_num [u]
    have hη := fmsN_η
    have hb : |val a * val b + val (-(a * b))| ≤ 2 ^ (1023 : ℤ) := by
      rw [val_neg fp, ← sub_eq_add_neg]
      apply fmsN_big
      have k := abs_sub (val a * val b) (val (a * b))
      have k2 := abs_sub_abs_le_abs_sub (val (a * b)) (val a * val b)
      have : u * |val a * val b| ≤ |val a * val b| :=
        mul_le_of_le_one_left (abs_nonneg _) hu
      have h1 : |val a * val b - val (a * b)| ≤ 3 * |val a * val b| + η := by
        linarith only [k, k2, e, ‹u * |val a * val b| ≤ |val a * val b|›]
      have h2 : η ≤ 1 := hη.trans (by norm_num)
      generalize (2 : ℝ) ^ (1000 : ℤ) = Z at hab ⊢
      have : 0 ≤ Z := (abs_nonneg _).trans hab
      linarith only [h1, h2, hab, this]
    have ff := fma_fin fa fb (neg_fin fp) hb
    refine ⟨fp, ff, ?_⟩
    rw [fma_exact ff (by rw [val_neg fp, ← sub_eq_add_neg, ← vd]; exact onGrid_val fd), val_neg fp]
    ring
  · exact ⟨fp, fd, vd⟩

set_option maxRecDepth 8000 in
/-- **`RN(n - qd)`**, with FMA or without, for `2^-484 ≤ |q|, |d| ≤ 2^500`, `|qd| ≤ 2^1000` and
`qd` within `n/4` of `n ≥ 2^-1000`. -/
theorem resN_spec (nf : Bool) {q d n : Binary64} (fq : Fin64 q) (fd : Fin64 d) (fn : Fin64 n)
    (hq0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val q|) (hq1 : |val q| ≤ 2 ^ (500 : ℤ))
    (hd0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val d|) (hd1 : |val d| ≤ 2 ^ (500 : ℤ))
    (hqd : |val q * val d| ≤ 2 ^ (1000 : ℤ)) (hn : 1 / 2 ^ 1000 ≤ val n)
    (hc : |val q * val d - val n| ≤ val n / 4) :
    Fin64 (resN nf q d n) ∧ val (resN nf q d n) = Model.roundAt fmt (val n - val q * val d) := by
  have hη := fmsN_η
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have hn1 : val n ≤ 2 ^ (1000 : ℤ) + 2 ^ (1000 : ℤ) / 3 := by
    have := (abs_le.1 hqd).2; linarith only [this, c1]
  have bS : |val n - val q * val d| ≤ 4 * 2 ^ (1000 : ℤ) + 1 := by
    rw [abs_sub_comm]; have : (0 : ℝ) ≤ 2 ^ (1000 : ℤ) := by positivity
    have : val n / 4 ≤ 2 ^ (1000 : ℤ) := by linarith only [hn1, this]
    linarith only [hc, this, ‹(0 : ℝ) ≤ 2 ^ (1000 : ℤ)›]
  cases nf
  · simp only [resN, Bool.false_eq_true, ↓reduceIte]
    have ff : Fin64 (ExecFloat.Binary.fma (-q) d n) := fma_fin (neg_fin fq) fd fn (by
      rw [val_neg fq, show -val q * val d + val n = val n - val q * val d by ring]
      exact fmsN_big bS)
    refine ⟨ff, ?_⟩
    rw [fma_val ff, val_neg fq, show -val q * val d + val n = val n - val q * val d by ring]
  · simp only [resN, ↓reduceIte]
    obtain ⟨fp, fl, vl⟩ := dkP_spec fq fd hq0 hq1 hd0 hd1 hqd
    have e := roundAt_err (val q * val d)
    rw [← mul_val fp, hu] at e
    set P := val (q * d)
    have hn0 : 0 < val n := lt_of_lt_of_le (by positivity) hn
    have bqd : |val q * val d| ≤ 2 * val n := by
      rw [abs_le]; constructor <;> linarith only [c1, c2, hn0]
    obtain ⟨e1, e2⟩ := abs_le.1 e
    have k1 : P ≤ 2 * val n := by
      have := mul_le_mul_of_nonneg_left bqd (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      have : η ≤ val n / 2 ^ 10 := by
        have : η ≤ 1 / 2 ^ 1000 / 2 ^ 10 := by show (2 : ℝ) ^ (-1075 : ℤ) ≤ _; norm_num
        linarith only [this, hn]
      linarith only [e2, c2, ‹1 / 2 ^ 53 * |val q * val d| ≤ 1 / 2 ^ 53 * (2 * val n)›, this, hn0]
    have k2 : val n ≤ 2 * P := by
      have := mul_le_mul_of_nonneg_left bqd (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      have : η ≤ val n / 2 ^ 10 := by
        have : η ≤ 1 / 2 ^ 1000 / 2 ^ 10 := by show (2 : ℝ) ^ (-1075 : ℤ) ≤ _; norm_num
        linarith only [this, hn]
      linarith only [e1, c1, ‹1 / 2 ^ 53 * |val q * val d| ≤ 1 / 2 ^ 53 * (2 * val n)›, this, hn0]
    have vs : Model.roundAt fmt (val n - P) = val n - P :=
      sterbenz (onGrid_val fn) (onGrid_val fp) k2 k1
    have fs : Fin64 (n - q * d) := sub_fin fn fp (by
      rw [abs_le]; constructor <;> nlinarith only [k1, k2, hn0, hn1])
    have vs' : val (n - q * d) = val n - P := by rw [sub_val fs, vs]
    have hx : val (n - q * d) - val (dkP q d (q * d)) = val n - val q * val d := by
      rw [vs', vl]; ring
    have ff : Fin64 (n - q * d - dkP q d (q * d)) := sub_fin fs fl (by rw [hx]; exact fmsN_big bS)
    exact ⟨ff, by rw [sub_val ff, hx]⟩

/-- **`s - qd`**, with FMA or without: `s - P` rounded once, for `P` the product, rounded without
FMA. -/
theorem fnmaN_spec (nf : Bool) {q d s : Binary64} (fq : Fin64 q) (fd : Fin64 d) (fs : Fin64 s)
    (hqd : |val q * val d| ≤ 2 ^ (1000 : ℤ)) (hs : |val s| ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (fnmaN nf q d s) ∧ ∃ P : ℝ, |P - val q * val d| ≤ u * |val q * val d| + η ∧
      |val (fnmaN nf q d s) - (val s - P)| ≤ u * |val s - P| + η := by
  have hη := fmsN_η
  have hu : u ≤ 1 := by norm_num [u]
  have h2 : η ≤ 1 := hη.trans (by norm_num)
  have hZ : (0 : ℝ) ≤ 2 ^ (1000 : ℤ) := by positivity
  cases nf
  · simp only [fnmaN, Bool.false_eq_true, ↓reduceIte]
    have ff : Fin64 (ExecFloat.Binary.fma (-q) d s) := fma_fin (neg_fin fq) fd fs (by
      rw [val_neg fq, show -val q * val d + val s = val s - val q * val d by ring]
      apply fmsN_big
      have := abs_sub (val s) (val q * val d)
      linarith only [this, hqd, hs, hZ])
    refine ⟨ff, val q * val d, by rw [sub_self, abs_zero]; positivity, ?_⟩
    rw [fma_val ff, val_neg fq, show -val q * val d + val s = val s - val q * val d by ring]
    exact roundAt_err _
  · simp only [fnmaN, ↓reduceIte]
    have fp : Fin64 (q * d) := mul_fin fq fd (by
      have : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [hqd, this])
    have e := roundAt_err (val q * val d)
    rw [← mul_val fp] at e
    have bP : |val (q * d)| ≤ 2 * 2 ^ (1000 : ℤ) + 1 := by
      have := abs_sub_abs_le_abs_sub (val (q * d)) (val q * val d)
      have : u * |val q * val d| ≤ |val q * val d| := mul_le_of_le_one_left (abs_nonneg _) hu
      linarith only [this, e, hqd, h2, ‹|val (q * d)| - |val q * val d| ≤ _›]
    have ff : Fin64 (s - q * d) := sub_fin fs fp (by
      apply fmsN_big
      have := abs_sub (val s) (val (q * d))
      linarith only [this, bP, hs, hZ])
    refine ⟨ff, val (q * d), e, ?_⟩
    rw [sub_val ff]; exact roundAt_err _

end Mathri.F64
