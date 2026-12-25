/-
The reductions of the binary64 `compoundn` for the kernels in plain binary64 (`Mathri.Pow.F64.LiteRed`), on
`X = RN(1 + x)`, around `1` on `r = x`, as `Mathri.Compoundn.F64.cnRed`:

* `cnL nf true`: elsewhere `r = RN(z·R - 1 + t1)`, `t1 = t·2^-k·R` for the exact `X + t = 1 + x`, so `1 + r` is
  `(1 + x)·2^-k·R` but for the rounding (`p12`);
* `cnL nf false`: elsewhere `r = z·R - 1`, without `t`, which `log2(1 + x) ≥ 1/400` leaves within `2^-43` (`p25`).

`nf`: without FMA, where `z·R - 1` stays exact.
-/
module

public import Mathri.Pow.F64.LiteRed
public import Mathri.Compoundn.F64.FsFns
import Mathri.F64.Err
import Mathri.Pow.F64.CR.SpecN
import Mathri.Real.Log2
import Mathri.Pow.F64.CR.DdRed

@[expose] public section

namespace Mathri.Compoundn.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (wAdd)
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow Mathri.Pow.F64 Mathri.Pow.F64.Fs Mathri.Pow.F64.Lite
open Mathri.Pow.F64.Dd (ddIn ddIn_spec ddTabOK ddTab4OK ddExpOK tabAt wM1 wK kOf)

set_option exponentiation.threshold 2000

/-- `r` from `X`, `t` and `x`; `full` adds `t1`. -/
def cnR (nf full : Bool) (T : List (BitVec 64)) (x X t : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)
  let u := ix + wAdd
  let i := ((u >>> 44) &&& 255#64) <<< 2
  let e := (u >>> 52) <<< 52
  let z : Binary64 := ExecFloat.Binary.ofNatBits (ix - e + 0x4000000000000000#64).toNat
  let r := spR nf (if u >>> 45 = wOne then x else z) (tabAt T i)
    (if u >>> 45 = wOne then d64 0 else d64 wM1)
  if full then r + (if u >>> 45 = wOne then d64 0 else t) * (ExecFloat.Binary.ofNatBits
    (T.getD ((i.setWidth 32).toNat % T.length) 0 - e + 0x4000000000000000#64).toNat : Binary64) else r

/-- `z'·R + c` on `[c, z', z, o, e, i, …]`. -/
def cnrIR (nf : Bool) (T : List (BitVec 64)) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: Γ) .f64 := match nf with
  | false => .fma64 (v# 1) (.ofBits64 (.table T (.trunc (v# 5)))) (v# 0)
  | true => .let_ (.ofBits64 (.table T (.trunc (v# 5)))) (spRIR true (.succ (.succ .zero)) .zero (v# 1))

theorem cnrIR_eval (nf : Bool) (T : List (BitVec 64)) {Γ : List Ty} (c z' z : Binary64) (o e i : BitVec 64)
    (ρ : Env Γ) : (cnrIR nf T).evalP P0 (.cons c (.cons z' (.cons z (.cons o (.cons e (.cons i ρ)))))) =
      spR nf z' (tabAt T i) c := by
  cases nf <;> rfl

/-- The program for `(y, r, s)` on `[n, x]`. -/
def cnLIR (nf full : Bool) (T : List (BitVec 64)) : Exp [.u64, .f64] (.tup [.f64, .f64, .f64]) :=
  .let_ (.cvt64 (v# 0))
  (.let_ (.add64 (.f64 w1) (v# 2))
  (.let_ (.sub64 (v# 0) (.f64 w1))
  (.let_ (.add64 (.sub64 (.f64 w1) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 4) (v# 0)))
  -- ix: [t, bb, X, y, n, x]; u: [ix, t, …]; i: [u, ix, t, …]; e: [i, u, ix, t, …]
  (.let_ (.bits64 (v# 2))
  (.let_ (.iadd (v# 0) (.word wAdd))
  (.let_ (.shl (.and (.shr (v# 0) 44) (.word 255#64)) 2)
  (.let_ (.shl (.shr (v# 1) 52) 52)
  -- o: [e, i, u, ix, t, bb, X, y, n, x]; z: [o, e, i, u, ix, t, bb, X, y, n, x]
  (.let_ (.shr (v# 2) 45)
  (.let_ (.ofBits64 (.iadd (.isub (v# 4) (v# 1)) (.word 0x4000000000000000#64)))
  -- z': [z, o, e, i, u, ix, t, bb, X, y, n, x]; c: [z', z, o, …]
  (.let_ (.ite (.eq (v# 1) (.word wOne)) (v# 11) (v# 0))
  (.let_ (.ite (.eq (v# 2) (.word wOne)) (.f64 0) (.f64 wM1))
  -- r: [c, z', z, o, e, i, u, ix, t, bb, X, y, n, x]
  (.let_ (cnrIR nf T)
  -- [r, c, z', z, o, e, i, u, ix, t, bb, X, y, n, x]
  (.tcons (v# 12) (.tcons (if full then .add64 (v# 0) (.mul64 (.ite (.eq (v# 4) (.word wOne)) (.f64 0) (v# 9))
      (.ofBits64 (.iadd (.isub (.table T (.trunc (v# 6))) (v# 5)) (.word 0x4000000000000000#64)))) else (v# 0))
    (.tcons (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.shr (v# 7) 52))) (.f64 wK))
      (.ofBits64 (.table T (.trunc (.iadd (v# 6) (.word 3#64)))))) .tnil)))))))))))))))

theorem cnLIR_eval (nf full : Bool) (T : List (BitVec 64)) (x : Binary64) (n : BitVec 64) :
    (cnLIR nf full T).evalP P0 (.cons n (.cons x .nil)) = (cvt64F n,
      cnR nf full T x (t2s (d64 w1) x).1 (t2s (d64 w1) x).2, sOf T (t2s (d64 w1) x).1, ()) := by
  cases full <;> simp only [cnLIR, cnrIR_eval, Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get, decide_eq_true_eq] <;> rfl

/-- `cnG` without its bound of `|n|`: these kernels leave room for the rounding of `n`. -/
def cnGL : Exp [.u64, .f64] .bool :=
  .eq (.or (.or
    (.ite (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x3cd0000000000000#64))
      (.word 0x3b40000000000000#64)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.bits64 (v# 1)) (.word 0xbff0000000000000#64)) (.word 0#64) (.word 1#64)))
    (.ite (.eq (v# 0) (.word 0#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

private theorem or3_zero {a b d : BitVec 64} (h1 : a = 0#64) (h2 : b = 0#64) (h3 : d = 0#64) :
    ((a ||| b) ||| d) = 0#64 := by rw [h1, h2, h3]; decide

theorem cnGL_dom {x : Binary64} {n : BitVec 64} (h : cnGL.evalP P0 (.cons n (.cons x .nil)) = true) :
    Fin64 x ∧ -1 + 1 / 2 ^ 53 ≤ val x ∧ 1 / 2 ^ 50 ≤ |val x| ∧ |val x| ≤ 2 ^ 898 ∧ n ≠ 0#64 := by
  obtain ⟨h12, h3⟩ := or_zero (of_decide_eq_true h)
  obtain ⟨h1, h2⟩ := or_zero h12
  have g : cnG.evalP P0 (.cons 1#64 (.cons x .nil)) = true := decide_eq_true (or4_zero h1 h2 (by
    change (if decide ((1#64 + 0x20000000000000#64).toNat < (0x40000000000001#64).toNat) then 0#64 else 1#64) = 0#64
    decide) (by change (if decide ((1#64 : BitVec 64) = 0#64) then 1#64 else 0#64) = 0#64; decide))
  obtain ⟨a, b, c, d, -⟩ := cnG_dom g
  refine ⟨a, b, c, d, fun e => ?_⟩
  rw [e] at h3; exact absurd h3 (by change ¬ (1#64 = 0#64); decide)

def cnL (nf full : Bool) (T : List (BitVec 64)) : LRed .u64 where
  g := cnGL
  red := cnLIR nf full T
  gF := rfl
  redF := by cases nf <;> cases full <;> rfl

/-! ## The correctness -/

private def cnRrow (nf full o : Bool) (x t r1 R Sc : Binary64) : Binary64 :=
  let r := if o then spR nf x R (d64 0) else r1
  if full then r + (if o then d64 0 else t) * Sc else r

private theorem cnR_eq (nf full : Bool) (T : List (BitVec 64)) (x X t : Binary64) :
    cnR nf full T x X t = cnRrow nf full (cnO X) x t (rOf nf T X) (cnT T X) (cnSc T X) := by
  unfold cnO cnT
  set u := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd
  unfold cnRrow cnSc
  by_cases h : u >>> 45 = wOne
  · simp only [h, decide_true, ↓reduceIte]
    unfold cnR
    simp only [show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd) >>> 45 = wOne from h, ↓reduceIte]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    unfold cnR
    simp only [show ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd) >>> 45 = wOne from h, ↓reduceIte]
    rfl

private theorem row_one (nf full : Bool) (x t r1 R Sc : Binary64) : cnRrow nf full true x t r1 R Sc =
    if full then spR nf x R (d64 0) + d64 0 * Sc else spR nf x R (d64 0) := by
  cases full <;> rfl

private theorem row_off (nf full : Bool) (x t r1 R Sc : Binary64) : cnRrow nf full false x t r1 R Sc =
    if full then r1 + t * Sc else r1 := by
  cases full <;> rfl

private theorem zero64 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- Around `1`, `r = x`. -/
private theorem one_val (nf : Bool) {full : Bool} {x R Sc : Binary64} (fx : Fin64 x) (fR : Fin64 R) (vR : val R = 1)
    (fS : Fin64 Sc) (xb : |val x| ≤ 28 / 10000) (xl : 1 / 2 ^ 50 ≤ |val x|) :
    ∀ r, r = (if full then spR nf x R (d64 0) + d64 0 * Sc else spR nf x R (d64 0)) →
      Fin64 r ∧ val r = val x := by
  have er : val x * val R + val (d64 0) = val x := by rw [vR, zero64.2]; ring
  obtain ⟨f1, v1⟩ := spR_val nf fx fR zero64.1 (N := 512) (C := 0) (le_trans (by norm_num) xl) (xb.trans (by norm_num))
    (by rw [vR]; norm_num) (by norm_num) (by rw [zero64.2, Int.cast_zero]) (.inl rfl) (by rw [er]; exact onGrid_val fx)
  rw [er] at v1
  intro r hr
  cases full
  · rw [hr]; exact ⟨f1, v1⟩
  · simp only [↓reduceIte] at hr
    have f2 : Fin64 (d64 0 * Sc) := mul_fin zero64.1 fS (by rw [zero64.2, zero_mul, abs_zero]; positivity)
    have v2 : val (d64 0 * Sc) = 0 := by
      rw [mul_val f2, zero64.2, zero_mul]; exact roundAt_of_onGrid onGrid_zero
    have f3 := add_fin f1 f2 (by rw [v1, v2, add_zero]; exact xb.trans (by norm_num))
    rw [hr]
    exact ⟨f3, by rw [add_val f3, v1, v2, add_zero]; exact roundAt_of_onGrid (onGrid_val fx)⟩

/-- `log2(1 + r)` for an `r` next to that of `(1 + w)(1 + τ)`. -/
private theorem log_near {r w τ δ : ℝ} (hw : |w| ≤ 3 / 1024) (hτ : |τ| ≤ 1 / 2 ^ 50)
    (hδ : |r - (w + τ * (1 + w))| ≤ δ) (h1 : δ ≤ 1 / 2 ^ 50) :
    |Real.logb 2 (1 + r) - (Real.logb 2 (1 + w) + Real.logb 2 (1 + τ))| ≤ 146 / 100 * δ := by
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  obtain ⟨t1, t2⟩ := abs_le.1 hτ
  have p1 : 0 < 1 + w := by linarith only [w1]
  have p2 : 0 < 1 + τ := by linarith only [t1, show (1 : ℝ) / 2 ^ 50 < 1 by norm_num]
  have p4 : 996 / 1000 ≤ (1 + w) * (1 + τ) := by
    refine le_trans ?_ (mul_le_mul (by linarith only [w1] : 9970 / 10000 ≤ 1 + w)
      (by linarith only [t1, show (1 : ℝ) / 2 ^ 50 ≤ 1 / 10000 by norm_num] : 9999 / 10000 ≤ 1 + τ)
      (by norm_num) p1.le)
    norm_num
  have p3 : 0 < (1 + w) * (1 + τ) := lt_of_lt_of_le (by norm_num) p4
  have e : 1 + r = (1 + w) * (1 + τ) * (1 + (r - (w + τ * (1 + w))) / ((1 + w) * (1 + τ))) := by
    field_simp; ring
  have b : |(r - (w + τ * (1 + w))) / ((1 + w) * (1 + τ))| ≤ 1005 / 1000 * δ := by
    rw [abs_div, abs_of_pos p3, div_le_iff₀ p3]
    have d0 := (abs_nonneg _).trans hδ
    have := mul_le_mul_of_nonneg_left p4 (by linarith only [d0] : 0 ≤ 1005 / 1000 * δ)
    linarith only [this, hδ, d0]
  have hs : |(r - (w + τ * (1 + w))) / ((1 + w) * (1 + τ))| ≤ 1 / 256 := b.trans (by linarith only [h1])
  have l := Mathri.Real.abs_logb2_one_add_le hs
  have p5 : 0 < 1 + (r - (w + τ * (1 + w))) / ((1 + w) * (1 + τ)) := by
    linarith only [(abs_le.1 hs).1]
  rw [e, Real.logb_mul p3.ne' p5.ne', Real.logb_mul p1.ne' p2.ne', add_sub_cancel_left]
  have d0 := (abs_nonneg _).trans hδ
  linarith only [l, b, d0]

/-- `InS` for `L` next to `L'`. -/
private theorem inS_near {e e' c c' δ L L' : ℝ} {r w s : Binary64} (H : InS e c L' w s)
    (hL' : 139 / 51200 ≤ |L'|) (bL : |L'| ≤ 1101) (hw : |val w| ≤ 29 / 10000) (fr : Fin64 r)
    (hr : |val r - val w| ≤ 1 / 2 ^ 50) (hL : |L - L'| ≤ 1 / 2 ^ 50) (he0 : 0 ≤ e)
    (hl : |Real.logb 2 (1 + val r) - Real.logb 2 (1 + val w) - (L - L')| ≤ δ)
    (hd : δ + 2 * e / 2 ^ 50 ≤ (e' - e) * (139 / 51200 - 1 / 2 ^ 50)) (hee : e ≤ e')
    (hc : c + δ + 2 / 2 ^ 100 ≤ c') : InS e' c' L r s := by
  have a1 := abs_sub_abs_le_abs_sub (val r) (val w)
  have a2 := abs_sub_abs_le_abs_sub L L'
  have a3 := abs_sub_abs_le_abs_sub L' L
  rw [abs_sub_comm L' L] at a3
  have t := abs_add_le (val s + Real.logb 2 (1 + val w) - L')
    (Real.logb 2 (1 + val r) - Real.logb 2 (1 + val w) - (L - L'))
  rw [show val s + Real.logb 2 (1 + val w) - L' + (Real.logb 2 (1 + val r) - Real.logb 2 (1 + val w) - (L - L')) =
    val s + Real.logb 2 (1 + val r) - L by ring] at t
  refine ⟨fr, H.fs, by linarith only [a1, hr, hw], by linarith only [a1, hr, hw, a3, hL', hL],
    by linarith only [a3, hL', hL], by linarith only [a2, hL, bL], ?_, by linarith only [t, H.err2, hl, a3, hL, hc]⟩
  have m1 := mul_le_mul_of_nonneg_left (by linarith only [a3, hL] : |L'| ≤ |L| + 1 / 2 ^ 50) he0
  have m2 := mul_le_mul_of_nonneg_left (by linarith only [a3, hL, hL'] : 139 / 51200 - 1 / 2 ^ 50 ≤ |L|)
    (sub_nonneg.2 hee)
  linarith only [t, H.err, hl, hd, m1, m2, he0]

/-- The error of the two reductions. -/
noncomputable def cnE (full : Bool) : ℝ := if full then 43 / 10 / 2 ^ 53 else 1 / 2 ^ 43

noncomputable def cnC (full : Bool) : ℝ := if full then 54 / 100 / 2 ^ 53 else 2 / 2 ^ 53

/-- Off the cells around `1`. -/
private theorem off_ok {full : Bool} {L L' τ : ℝ} {r1 t1 s : Binary64} (H : InS (26 / 10 / 2 ^ 53) (53 / 100 / 2 ^ 53) L' r1 s)
    (hL' : 139 / 51200 ≤ |L'|) (bL : |L'| ≤ 1101) (hw : |val r1| ≤ 29 / 10000)
    (hτ : |τ| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 90) (ft1 : Fin64 t1)
    (et1 : |val t1 - τ * (1 + val r1)| ≤ 1 / 2 ^ 105) (hL : L = L' + Real.logb 2 (1 + τ)) :
    InS (cnE full) (cnC full) L (if full then r1 + t1 else r1) s := by
  have lt := Mathri.Real.abs_logb2_one_add_le (hτ.trans (by norm_num))
  have eL : L - L' = Real.logb 2 (1 + τ) := by rw [hL]; ring
  have hL2 : |L - L'| ≤ 1 / 2 ^ 50 := by rw [eL]; linarith only [lt, hτ]
  have hw3 : |val r1| ≤ 3 / 1024 := hw.trans (by norm_num)
  have pw : |1 + val r1| ≤ 1003 / 1000 := by
    obtain ⟨a, b⟩ := abs_le.1 hw3; rw [abs_le]; constructor <;> linarith only [a, b]
  have b1 := pm hτ pw
  cases full
  · simp only [Bool.false_eq_true, ↓reduceIte, cnE, cnC]
    refine inS_near (δ := 1449 / 1000 * (1 / 2 ^ 53 + 1 / 2 ^ 90)) H hL' bL hw H.fr (by rw [sub_self, abs_zero]; positivity) hL2
      (by positivity) ?_ (by norm_num) (by norm_num) (by norm_num)
    rw [sub_self, zero_sub, abs_neg, eL]; linarith only [lt, hτ]
  · simp only [↓reduceIte, cnE, cnC]
    have b2 := abs_le_of_sub et1
    have b3 : |val t1| ≤ 1 / 2 ^ 52 := by linarith only [b1, b2]
    obtain ⟨f, e, -⟩ := rn_add H.fr ft1 hw b3 (by norm_num)
    have e := weaken_η e
    have b4 := abs_add_le (val r1) (val t1)
    have t := abs_add_le (val (r1 + t1) - (val r1 + val t1)) (val t1 - τ * (1 + val r1))
    rw [show val (r1 + t1) - (val r1 + val t1) + (val t1 - τ * (1 + val r1)) =
      val (r1 + t1) - (val r1 + τ * (1 + val r1)) by ring] at t
    have hδ : |val (r1 + t1) - (val r1 + τ * (1 + val r1))| ≤ 2901 / 1000000 / 2 ^ 53 := by
      linarith only [t, e, et1, b4, hw, b3]
    have ln := log_near hw3 (hτ.trans (by norm_num)) hδ (by norm_num)
    refine inS_near H hL' bL hw f ?_ hL2 (by positivity) ?_ ?_ (by norm_num) (by norm_num)
      (δ := 146 / 100 * (2901 / 1000000 / 2 ^ 53))
    · have t2 := abs_add_le (val (r1 + t1) - (val r1 + val t1)) (val t1)
      rw [show val (r1 + t1) - (val r1 + val t1) + val t1 = val (r1 + t1) - val r1 by ring] at t2
      linarith only [t2, e, b4, hw, b3]
    · rw [eL, sub_sub]; exact ln
    · norm_num

theorem cnR_ok {T : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true) (nf full : Bool)
    {x X t : Binary64} (fx : Fin64 x) (fX : Fin64 X) (ft : Fin64 t) (h1 : val X + val t = 1 + val x)
    (hX : 1 / 2 ^ 53 ≤ val X) (hX2 : val X ≤ 2 ^ 899) (ht : |val t| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * val X)
    (hx : 1 / 2 ^ 50 ≤ |val x|) :
    InS (cnE full) (cnC full) (Real.logb 2 (1 + val x)) (cnR nf full T x X t) (sOf T X) := by
  have X0 : 0 < val X := lt_of_lt_of_le (by positivity) hX
  have hXn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X :=
    le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -53)) (by norm_num)) hX
  obtain ⟨fS, h⟩ := cn_cells hT fX ft h1 hX hX2 ht
  rw [cnR_eq]
  rcases h with ⟨ho, fR, vR, s0, l0, xb⟩ | ⟨ho, s0, hτ, ft1, et1⟩
  · obtain ⟨fs, vs⟩ := sOf_zero hT h4 fX hXn s0 l0
    rw [ho, row_one]
    obtain ⟨fr, vr⟩ := one_val nf fx fR vR fS xb hx _ rfl
    have xb3 : |val x| ≤ 3 / 1024 := xb.trans (by norm_num)
    have lo := log_lower xb3
    have hi := Mathri.Real.abs_logb2_one_add_le (xb3.trans (by norm_num))
    refine ⟨fr, fs, by rw [vr]; exact xb3, by rw [vr]; linarith only [lo, abs_nonneg (val x)],
      by linarith only [lo, hx], by linarith only [hi, xb3], ?_, ?_⟩ <;>
      rw [vr, vs, zero_add, sub_self, abs_zero]
    · exact mul_nonneg (by unfold cnE; split <;> positivity) (abs_nonneg _)
    · exact add_nonneg (by positivity) (by unfold cnC; split <;> positivity)
  · rcases (ddIn_spec hT fX hXn).cs with ⟨z, -⟩ | ⟨-, -, b2, b3, b4, b5⟩
    · exact absurd z s0
    · have hne : Real.logb 2 (val X) ≠ 0 := fun h => by rw [h, abs_zero] at b5; norm_num at b5
      obtain ⟨H, r29⟩ := inS_of hT h4 fX hXn hne
      have hℓ := Mathri.Real.abs_logb2_one_add_le (r29.trans (by norm_num))
      have bL : |Real.logb 2 (val X)| ≤ 1101 := by
        have t := abs_sub (val (ddIn T X).2.1 + val (ddIn T X).2.2 + Real.logb 2 (1 + val (ddIn T X).1))
          (val (ddIn T X).2.1 + val (ddIn T X).2.2 + Real.logb 2 (1 + val (ddIn T X).1) - Real.logb 2 (val X))
        rw [sub_sub_cancel] at t
        have t1 := abs_add_le (val (ddIn T X).2.1 + val (ddIn T X).2.2) (Real.logb 2 (1 + val (ddIn T X).1))
        have t2 := abs_add_le (val (ddIn T X).2.1) (val (ddIn T X).2.2)
        linarith only [t, t1, t2, b2, b3, b4, hℓ, r29]
      rw [ho, row_off]
      obtain ⟨fr, vr⟩ := rOf_val nf hT fX hXn
      exact off_ok (H.congr fr vr) b5 bL (by rw [vr]; exact r29) hτ ft1 (by rw [vr]; exact et1) (log_split X0 h1 hτ)

theorem cnL_ok {T : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true) (nf full : Bool) {d : ℝ}
    (hd : 0 ≤ d) : (cnL nf full T).OK (cnE full) (cnC full) d (102 / 100 / 2 ^ 53)
      fun x n => n.toInt * Real.logb 2 (1 + val x) := by
  intro x n h
  obtain ⟨fx, x1, x2, x3, n0⟩ := cnGL_dom h
  obtain ⟨fy, ey, -, y2⟩ := cvt64_near n0
  obtain ⟨fX, ft, hs, X1, X2, ht⟩ := cn_sum fx x1 x3
  unfold cnL
  rw [cnLIR_eval]
  refine ⟨_, cnR_ok hT h4 nf full fx fX ft hs X1 X2 ht x2, fy, y2.trans (le_of_eq (by norm_cast)),
    (cvt_mul ey _).trans (le_add_of_nonneg_left hd), fun g => ?_⟩
  have g : |val (cvt64F n)| < 1536 := g
  have hn : |n.toInt| ≤ 2 ^ 53 := by
    have := abs_le_of_sub ey
    have : |(n.toInt : ℝ)| ≤ 2 ^ 53 := by linarith only [this, g]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  change |_ - val (cvt64F n) * _| ≤ d
  rw [(cvt64_small hn).2, sub_self, abs_zero]; exact hd

theorem cnL_KOK {T E : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true)
    (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {K : Tier} {p : ℤ} {nf full : Bool} {d : ℝ}
    (hd : 0 ≤ d) (hK : K.OK p (cnE full) (cnC full) d (102 / 100 / 2 ^ 53)) :
    CompoundnKOK cnGL ((cnL nf full T).run E K) p :=
  ⟨LRed.run_nf _ _ _ (hK.1 E), fun x n hg h => by
    have := LRed.run_spec (cnL_ok hT h4 nf full hd) hE hE' hK hg h
    rwa [cnRed_X (by linarith only [(cnGL_dom hg).2.1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity])] at this⟩

/-- The range of `cnGL` inside the wide guard. -/
theorem cnGL_of (x : Binary64) (n : BitVec 64) (h : cnW.evalP P0 (.cons n (.cons x .nil)) = true)
    (hx : cnA.evalP P0 (.cons n (.cons x .nil)) = true) : cnGL.evalP P0 (.cons n (.cons x .nil)) = true := by
  obtain ⟨h12, h3⟩ := or_zero (of_decide_eq_true h)
  obtain ⟨h1, h2⟩ := or_zero h12
  exact decide_eq_true (or3_zero (ite_eq_left hx) h2 h3)

end Mathri.Compoundn.F64
