/-
Two exact operations of the double-double reductions with FMA, or without it (`nf`) on Dekker's
product (`Mathri.F64.dkP`), with the same values:

* `fmsN nf a b RN(ab)` is `ab - RN(ab)`, exactly (`fmsN_spec`);
* `resN nf q d n` is `RN(n - qd)` (`resN_spec`): with FMA in one rounding, without as
  `(n - RN(qd)) - (qd - RN(qd))`, where `n - RN(qd)` is exact for `qd` near `n` (Sterbenz) and
  `qd - RN(qd)` is Dekker's product, so that the last subtraction rounds `n - qd` itself;
* `fnmaN nf q d s` is `s - qd`: with FMA in one rounding, without in two (`fnmaN_spec`);
* `fmaN nf a b c` is `ab + c`: with FMA in one rounding, without in two (`fmaN_spec`).

Where the operands may be tiny, `fmsN_near` bounds Dekker's error by `2^-300`, and
`fmsN_exact0` admits zero operands.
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

/-- `ab + c`: by FMA in one rounding, or (`nf`) in two. -/
def fmaN (nf : Bool) (a b c : Binary64) : Binary64 :=
  if nf then a * b + c else ExecFloat.Binary.fma a b c

/-- `fmaN` in a program. -/
def fmaNIR (nf : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) : Exp Γ .f64 :=
  if nf then .add64 (.mul64 a b) c else .fma64 a b c

theorem fmaNIR_eval (nf : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) :
    (fmaNIR nf a b c).evalP pool ρ = fmaN nf (a.evalP pool ρ) (b.evalP pool ρ) (c.evalP pool ρ) := by
  cases nf <;> simp only [fmaNIR, fmaN, Bool.false_eq_true, ↓reduceIte, Exp.evalP]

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

/-- `u - v` is exact for `v` within `|u|/2` of `u` (Sterbenz, either sign). -/
private theorem sterbenz_near {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v) (h : |v - u| ≤ |u| / 2) :
    Model.roundAt fmt (u - v) = u - v := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases lt_trichotomy u 0 with hn | h0 | hp
  · rw [abs_of_neg hn] at h1 h2
    have := sterbenz (onGrid_neg hv) (onGrid_neg hu) (by linarith only [h1, h2, hn])
      (by linarith only [h1, h2, hn])
    rwa [show -v - -u = u - v by ring] at this
  · subst h0
    have hv0 : v = 0 := by rw [abs_zero] at h1 h2; linarith only [h1, h2]
    subst hv0
    rw [sub_zero]; exact roundAt_of_onGrid onGrid_zero
  · rw [abs_of_pos hp] at h1 h2
    exact sterbenz hu hv (by linarith only [h1, h2, hp]) (by linarith only [h1, h2, hp])

set_option maxRecDepth 8000 in
/-- **`RN(n - qd)`**, with FMA or without, for `2^-484 ≤ |q|, |d| ≤ 2^500`, `|qd| ≤ 2^1000` and
`qd` within `|n|/4` of `n`, `|n| ≥ 2^-1000`, of either sign. -/
theorem resN_specS (nf : Bool) {q d n : Binary64} (fq : Fin64 q) (fd : Fin64 d) (fn : Fin64 n)
    (hq0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val q|) (hq1 : |val q| ≤ 2 ^ (500 : ℤ))
    (hd0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val d|) (hd1 : |val d| ≤ 2 ^ (500 : ℤ))
    (hqd : |val q * val d| ≤ 2 ^ (1000 : ℤ)) (hn : 1 / 2 ^ 1000 ≤ |val n|)
    (hc : |val q * val d - val n| ≤ |val n| / 4) :
    Fin64 (resN nf q d n) ∧ val (resN nf q d n) = Model.roundAt fmt (val n - val q * val d) := by
  have hη := fmsN_η
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hn1 : |val n| ≤ 2 ^ (1000 : ℤ) + 2 ^ (1000 : ℤ) / 3 := by
    have := abs_sub_abs_le_abs_sub (val n) (val q * val d)
    rw [abs_sub_comm] at this
    linarith only [this, hqd, hc]
  have bS : |val n - val q * val d| ≤ 4 * 2 ^ (1000 : ℤ) + 1 := by
    rw [abs_sub_comm]; have : (0 : ℝ) ≤ 2 ^ (1000 : ℤ) := by positivity
    have : |val n| / 4 ≤ 2 ^ (1000 : ℤ) := by linarith only [hn1, this]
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
    have bqd : |val q * val d| ≤ 2 * |val n| := by
      have := abs_sub_abs_le_abs_sub (val q * val d) (val n)
      linarith only [this, hc, abs_nonneg (val n)]
    have hηn : η ≤ |val n| / 2 ^ 10 := by
      have : η ≤ 1 / 2 ^ 1000 / 2 ^ 10 := by show (2 : ℝ) ^ (-1075 : ℤ) ≤ _; norm_num
      linarith only [this, hn]
    have hPn : |P - val n| ≤ |val n| / 2 := by
      rw [show P - val n = (P - val q * val d) + (val q * val d - val n) by ring]
      refine (abs_add_le _ _).trans ?_
      have := mul_le_mul_of_nonneg_left bqd (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [e, hc, this, hηn, abs_nonneg (val n)]
    have vs : Model.roundAt fmt (val n - P) = val n - P :=
      sterbenz_near (onGrid_val fn) (onGrid_val fp) hPn
    have fs : Fin64 (n - q * d) := sub_fin fn fp (by
      rw [abs_sub_comm]
      have : (2 : ℝ) ^ (1000 : ℤ) + 2 ^ (1000 : ℤ) / 3 ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [hPn, hn1, this])
    have vs' : val (n - q * d) = val n - P := by rw [sub_val fs, vs]
    have hx : val (n - q * d) - val (dkP q d (q * d)) = val n - val q * val d := by
      rw [vs', vl]; ring
    have ff : Fin64 (n - q * d - dkP q d (q * d)) := sub_fin fs fl (by rw [hx]; exact fmsN_big bS)
    exact ⟨ff, by rw [sub_val ff, hx]⟩

/-- **`RN(n - qd)`**, with FMA or without, for `2^-484 ≤ |q|, |d| ≤ 2^500`, `|qd| ≤ 2^1000` and
`qd` within `n/4` of `n ≥ 2^-1000`. -/
theorem resN_spec (nf : Bool) {q d n : Binary64} (fq : Fin64 q) (fd : Fin64 d) (fn : Fin64 n)
    (hq0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val q|) (hq1 : |val q| ≤ 2 ^ (500 : ℤ))
    (hd0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val d|) (hd1 : |val d| ≤ 2 ^ (500 : ℤ))
    (hqd : |val q * val d| ≤ 2 ^ (1000 : ℤ)) (hn : 1 / 2 ^ 1000 ≤ val n)
    (hc : |val q * val d - val n| ≤ val n / 4) :
    Fin64 (resN nf q d n) ∧ val (resN nf q d n) = Model.roundAt fmt (val n - val q * val d) := by
  have hn0 : 0 < val n := lt_of_lt_of_le (by positivity) hn
  exact resN_specS nf fq fd fn hq0 hq1 hd0 hd1 hqd (by rwa [abs_of_pos hn0])
    (by rwa [abs_of_pos hn0])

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

/-- **`ab + c`**, with FMA or without: `P + c` rounded once, for `P` the product, rounded without
FMA. -/
theorem fmaN_spec (nf : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hab : |val a * val b| ≤ 2 ^ (1000 : ℤ)) (hc : |val c| ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (fmaN nf a b c) ∧ ∃ P : ℝ, |P - val a * val b| ≤ u * |val a * val b| + η ∧
      |val (fmaN nf a b c) - (P + val c)| ≤ u * |P + val c| + η := by
  have hη := fmsN_η
  have hu : u ≤ 1 := by norm_num [u]
  have h2 : η ≤ 1 := hη.trans (by norm_num)
  have hZ : (0 : ℝ) ≤ 2 ^ (1000 : ℤ) := by positivity
  cases nf
  · simp only [fmaN, Bool.false_eq_true, ↓reduceIte]
    have ff : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin fa fb fc (by
      apply fmsN_big
      have := abs_add_le (val a * val b) (val c)
      linarith only [this, hab, hc, hZ])
    refine ⟨ff, val a * val b, by rw [sub_self, abs_zero]; positivity, ?_⟩
    rw [fma_val ff]
    exact roundAt_err _
  · simp only [fmaN, ↓reduceIte]
    have fp : Fin64 (a * b) := mul_fin fa fb (by
      have : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [hab, this])
    have e := roundAt_err (val a * val b)
    rw [← mul_val fp] at e
    have bP : |val (a * b)| ≤ 2 * 2 ^ (1000 : ℤ) + 1 := by
      have := abs_sub_abs_le_abs_sub (val (a * b)) (val a * val b)
      have : u * |val a * val b| ≤ |val a * val b| := mul_le_of_le_one_left (abs_nonneg _) hu
      linarith only [this, e, hab, h2, ‹|val (a * b)| - |val a * val b| ≤ _›]
    have ff : Fin64 (a * b + c) := add_fin fp fc (by
      apply fmsN_big
      have := abs_add_le (val (a * b)) (val c)
      linarith only [this, bP, hc, hZ])
    refine ⟨ff, val (a * b), e, ?_⟩
    rw [add_val ff]; exact roundAt_err _

set_option maxRecDepth 8000 in
/-- **`ab - RN(ab)`** within `2^-300`, with FMA or without, for `|a|, |b| ≤ 2^64` and
`|ab| ≤ 2^11`, however small the operands: Dekker's product loses its exactness only where its
error terms underflow. -/
theorem fmsN_near (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha : |val a| ≤ 2 ^ (64 : ℤ)) (hb : |val b| ≤ 2 ^ (64 : ℤ)) (hab : |val a * val b| ≤ 2 ^ (11 : ℤ)) :
    Fin64 (a * b) ∧ Fin64 (fmsN nf a b (a * b)) ∧
      |val (fmsN nf a b (a * b)) - (val a * val b - val (a * b))| ≤
        u * |val a * val b - val (a * b)| + 1 / 2 ^ 300 := by
  obtain ⟨fp, fd, ed⟩ := dkP_near fa fb ha hb hab
  have hu0 : 0 ≤ u * |val a * val b - val (a * b)| := by positivity
  cases nf
  · simp only [fmsN, Bool.false_eq_true, ↓reduceIte]
    have hη : η ≤ 1 / 2 ^ 300 := fmsN_η.trans (by norm_num)
    have hη1 : η ≤ 1 := fmsN_η.trans (by norm_num)
    have hu : u ≤ 1 := by norm_num [u]
    have e := roundAt_err (val a * val b)
    rw [← mul_val fp] at e
    have h11 : (2 : ℝ) ^ (11 : ℤ) = 2048 := by norm_num
    rw [h11] at hab
    have bX : |val a * val b - val (a * b)| ≤ 8192 := by
      have : u * |val a * val b| ≤ |val a * val b| := mul_le_of_le_one_left (abs_nonneg _) hu
      have k := abs_sub (val a * val b) (val (a * b))
      have k2 := abs_sub_abs_le_abs_sub (val (a * b)) (val a * val b)
      linarith only [this, e, hab, hη1, k, k2]
    have ff : Fin64 (ExecFloat.Binary.fma a b (-(a * b))) := fma_fin fa fb (neg_fin fp) (by
      rw [val_neg fp, ← sub_eq_add_neg]
      have : (8192 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [bX, this])
    refine ⟨fp, ff, ?_⟩
    rw [fma_val ff, val_neg fp, ← sub_eq_add_neg]
    exact (roundAt_err _).trans (add_le_add le_rfl hη)
  · simp only [fmsN, ↓reduceIte]
    exact ⟨fp, fd, ed.trans (le_add_of_nonneg_left hu0)⟩

set_option maxRecDepth 8000 in
/-- **`ab - RN(ab)`**, exactly, with FMA or without, for `|a|, |b| ≤ 1` each zero or at least
`2^-484`. -/
theorem fmsN_exact0 (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : val a = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 1)
    (hb0 : val b = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|) (hb1 : |val b| ≤ 1) :
    Fin64 (a * b) ∧ Fin64 (fmsN nf a b (a * b)) ∧
      val (fmsN nf a b (a * b)) = val a * val b - val (a * b) := by
  have h1 : (1 : ℝ) ≤ 2 ^ (500 : ℤ) := by norm_num
  by_cases h0 : val a = 0 ∨ val b = 0
  · have h65 : (1 : ℝ) < 2 ^ (65 : ℤ) := by norm_num
    obtain ⟨fp, fd, vd, vp⟩ := dkP_zero fa fb (by linarith only [ha1, h65])
      (by linarith only [hb1, h65]) h0
    have X0 : val a * val b - val (a * b) = 0 := by
      rcases h0 with h | h <;> simp [h, vp]
    cases nf
    · simp only [fmsN, Bool.false_eq_true, ↓reduceIte]
      have ff : Fin64 (ExecFloat.Binary.fma a b (-(a * b))) := fma_fin fa fb (neg_fin fp) (by
        rw [val_neg fp, ← sub_eq_add_neg, X0, abs_zero]; positivity)
      refine ⟨fp, ff, ?_⟩
      rw [fma_exact ff (by rw [val_neg fp, ← sub_eq_add_neg, X0]; exact onGrid_zero), val_neg fp]
      ring
    · simp only [fmsN, ↓reduceIte]
      exact ⟨fp, fd, by rw [vd, X0]⟩
  · push Not at h0
    have hab : |val a * val b| ≤ 2 ^ (1000 : ℤ) := by
      rw [abs_mul]
      have : |val a| * |val b| ≤ 1 * 1 := mul_le_mul ha1 hb1 (abs_nonneg _) zero_le_one
      have h2 : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := by norm_num
      linarith only [this, h2]
    exact fmsN_spec nf fa fb (ha0.resolve_left h0.1) (ha1.trans h1) (hb0.resolve_left h0.2)
      (hb1.trans h1) hab

end Mathri.F64
