/-
The kernel `LK` (`Mathri.Log.F32.CR.LK.Fn`) with FMA or without (`Mathri.Log.LK.lpMaM`), in any rounding mode:
`kerM false` is `lkKerM`. `w = z·P[j] - λ` cancels, so without FMA its error is `2^-51` instead of a rounding
of `w` itself, which is nothing against the bracket `2^-38`; the largest part is `E·(λ·log 2)`, near `2^10`,
whose product rounds by up to `2^-42`. Proved for both: `r ≤ λ·log v ≤ r + 2^-38` with `3/2^44` to spare
(`kerM_spec`).
-/
module

public import Mathri.Log.F32.CR.LK.Fn
public import Mathri.Log.F32.CR.LK.Err
public import Mathri.Log1p.F32.CR.LK.Ma
import Mathri.F64.Err
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats

section
variable (nf : Bool) (m : Mode) (W : Words)

/-- The polynomial `w + w²·(q0 + w·q1)`. -/
def kerPM (w : Binary64) : Binary64 := lpMaM nf m (mul64M m w w) (lpMaM nf m w (f64w W.q1) (f64w W.q0)) w

/-- **The kernel.** -/
def kerM (v : Binary64) : Binary64 :=
  add64M m (lpMaM nf m (cvt64M m (bits64 v >>> 52)) (f64w W.k) (tabAt W.tab (rowIx (bits64 v) ||| 1#32)))
    (kerPM nf m W (lpMaM nf m (sigF (bits64 v)) (tabAt W.tab (rowIx (bits64 v))) (f64w W.nlam)))

end

/-- The kernel at `v`. -/
def kerIR (nf : Bool) (W : Words) {Γ : List Ty} (v : Exp Γ .f64) : Exp Γ .f64 :=
  .let_ (.bits64 v)
  (.let_ (.and (.trunc (.shr (v# 0) 43)) (.word 510#32))
  (.let_ (lpMaIR nf
      (.ofBits64 (.or (.and (v# 1) (.word 0x000fffffffffffff#64)) (.word 0x3ff0000000000000#64)))
      (.ofBits64 (.table W.tab (v# 0))) (.f64 W.nlam))
    (.add64
      (lpMaIR nf (.cvt64 (.shr (v# 2) 52)) (.f64 W.k) (.ofBits64 (.table W.tab (.or (v# 1) (.word 1#32)))))
      (lpMaIR nf (.mul64 (v# 0) (v# 0)) (lpMaIR nf (v# 0) (.f64 W.q1) (.f64 W.q0)) (v# 0)))))

theorem kerIR_evalM (nf : Bool) (m : Mode) (W : Words) {Γ : List Ty} (v : Exp Γ .f64) (ρ : Env Γ) :
    (kerIR nf W v).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      kerM nf m W (v.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [kerIR, Exp.evalM, lpMaIR_evalM, Env.get]
  rfl

/-! ## The error -/

/-- `rm_lpMa` with bounds on the sum and on the product. -/
private theorem ma_le {r z p B A : ℝ} (h : |r - z| ≤ (|z| + 101 / 100 * |p|) / 2 ^ 52 + 5 * η)
    (hz : |z| ≤ B) (hp : |p| ≤ A) : |r - z| ≤ (B + 101 / 100 * A) / 2 ^ 52 + 1 / 2 ^ 190 := by
  have hη := η_le
  linarith only [h, hz, hp, hη]

private theorem mul_le' {r z B : ℝ} (h : |r - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B) :
    |r - z| ≤ B / 2 ^ 52 + 1 / 2 ^ 190 := by
  have hη := η_le
  rw [u_val] at h
  linarith only [h, hz, hη]

/-- `w = z·P - λ` against `λ·ω`, `ω = z·R - 1`. -/
private theorem ker_w (nf : Bool) (m : Mode) {Z P N : Binary64} {lam r : ℝ} (l1 : lam ≤ 3 / 2) (l0 : 0 < lam)
    (fZ : Fin64 Z) (z1 : 1 ≤ val Z) (z2 : val Z ≤ 2) (r0 : 0 < r) (r1 : r ≤ 1)
    (hω : |val Z * r - 1| ≤ 1 / 509)
    (fP : Fin64 P) (hP : |val P - lam * r| ≤ 1 / 2 ^ 52)
    (fN : Fin64 N) (hN : |val N + lam| ≤ 1 / 2 ^ 52) :
    Fin64 (lpMaM nf m Z P N) ∧ |val (lpMaM nf m Z P N) - lam * (val Z * r - 1)| ≤ 1 / 2 ^ 49 := by
  have hlr : lam * r ≤ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left r1 l0.le; linarith only [this, l1]
  have hlr0 : 0 < lam * r := mul_pos l0 r0
  have aZ : |val Z| ≤ 2 := abs_le.2 ⟨by linarith only [z1], z2⟩
  have aP : |val P| ≤ 2 := by
    rw [abs_le] at hP ⊢; constructor <;> linarith only [hP.1, hP.2, hlr, hlr0]
  have aN : |val N| ≤ 2 := by
    rw [abs_le] at hN ⊢; constructor <;> linarith only [hN.1, hN.2, l0, l1]
  obtain ⟨f, e⟩ := rm_lpMa nf m fZ fP fN aZ aP aN (by norm_num)
  refine ⟨f, ?_⟩
  have hd : |val Z * (val P - lam * r)| ≤ 2 * (1 / 2 ^ 52) := pm aZ hP
  have hl : |lam * (val Z * r - 1)| ≤ 3 / 2 * (1 / 509) :=
    pm (abs_le.2 ⟨by linarith only [l0], l1⟩) hω
  have ez : val Z * val P + val N - lam * (val Z * r - 1) =
      val Z * (val P - lam * r) + (val N + lam) := by ring
  have hz : |val Z * val P + val N - lam * (val Z * r - 1)| ≤ 3 / 2 ^ 52 := by
    rw [ez]; exact (abs_add_le _ _).trans (by linarith only [hd, hN])
  have hzb : |val Z * val P + val N| ≤ 1 / 100 := (abs_le_of_sub hz).trans (by linarith only [hl])
  have hp : |val Z * val P| ≤ 16 / 10 := by
    have t := abs_sub (val Z * val P + val N) (val N)
    rw [add_sub_cancel_right] at t
    have n : |val N| ≤ 3 / 2 + 1 / 2 ^ 52 := by
      rw [abs_le] at hN ⊢; constructor <;> linarith only [hN.1, hN.2, l0, l1]
    linarith only [t, hzb, n]
  have h1 := ma_le e hzb hp
  have t := abs_add_le (val (lpMaM nf m Z P N) - (val Z * val P + val N))
    (val Z * val P + val N - lam * (val Z * r - 1))
  rw [sub_add_sub_cancel] at t
  linarith only [t, h1, hz]

/-- The exact polynomial at `w`, `2^-49` away. -/
private theorem poly_near' {w lam o Q0 Q1 C2 C3 : ℝ} (l0 : 0 < lam) (l1 : lam ≤ 3 / 2)
    (ho : |o| ≤ 1 / 509) (hw : |w - lam * o| ≤ 1 / 2 ^ 49) (b0 : |Q0| ≤ 2) (b1 : |Q1| ≤ 3)
    (h0 : |lam * Q0 - C2| ≤ 1 / 2 ^ 50) (h1 : |lam ^ 2 * Q1 - C3| ≤ 1 / 2 ^ 50) :
    |w * w * (w * Q1 + Q0) + w - lam * (o + C2 * o ^ 2 + C3 * o ^ 3)| ≤ 6 / 2 ^ 50 := by
  -- `poly_near` at `λ·o`, and `w` against `λ·o`
  have k := poly_near (w := lam * o) l0 l1 ho (by rw [sub_self, abs_zero]; positivity) b0 b1 h0 h1
  have al : |lam| ≤ 3 / 2 := abs_le.2 ⟨by linarith only [l0], l1⟩
  have aW : |lam * o| ≤ 1 / 339 := (pm al ho).trans (by norm_num)
  have aw : |w| ≤ 1 / 338 := (abs_le_of_sub hw).trans (by linarith only [aW])
  set V := lam * o
  have e : w * w * (w * Q1 + Q0) + w - (V * V * (V * Q1 + Q0) + V) =
      (w - V) * (1 + Q0 * (w + V) + Q1 * (w * w + w * V + V * V)) := by ring
  have s1 : |w + V| ≤ 1 / 338 + 1 / 339 := (abs_add_le _ _).trans (add_le_add aw aW)
  have s2 : |w * w + w * V + V * V| ≤ 1 / 30000 := by
    have t1 := pm aw aw
    have t2 := pm aw aW
    have t3 := pm aW aW
    have t4 := abs_add_le (w * w + w * V) (V * V)
    have t5 := abs_add_le (w * w) (w * V)
    linarith only [t1, t2, t3, t4, t5]
  have f1 : |1 + Q0 * (w + V) + Q1 * (w * w + w * V + V * V)| ≤ 11 / 10 := by
    have t1 := pm b0 s1
    have t2 := pm b1 s2
    have t3 := abs_add_le (1 + Q0 * (w + V)) (Q1 * (w * w + w * V + V * V))
    have t4 := abs_add_le 1 (Q0 * (w + V))
    rw [abs_one] at t4
    linarith only [t1, t2, t3, t4]
  have g := pm hw f1
  rw [← e] at g
  have t := abs_add_le (w * w * (w * Q1 + Q0) + w - (V * V * (V * Q1 + Q0) + V))
    (V * V * (V * Q1 + Q0) + V - lam * (o + C2 * o ^ 2 + C3 * o ^ 3))
  rw [sub_add_sub_cancel] at t
  linarith only [t, g, k]

/-- The polynomial in any mode against `λ·log (1 + ω)`. -/
private theorem ker_poly (nf : Bool) (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {w : Binary64} {o : ℝ}
    (fw : Fin64 w) (ho : |o| ≤ 1 / 509) (hw : |val w - lam * o| ≤ 1 / 2 ^ 49) :
    Fin64 (kerPM nf m W w) ∧ |val (kerPM nf m W w) - lam * Real.log (1 + o)| ≤ 99 / 10 ^ 14 ∧
      |val (kerPM nf m W w)| ≤ 1 / 100 := by
  obtain ⟨l0, l1, -, -, ⟨f0, h0⟩, ⟨f1, h1⟩, -, -⟩ := h
  have lp : 0 < lam := by linarith only [l0]
  have al : |lam| ≤ 3 / 2 := abs_le.2 ⟨by linarith only [l0], l1⟩
  have b0 : |val (f64w W.q0)| ≤ 2 := by
    have : |lam * val (f64w W.q0)| ≤ 2 / 5 * 2 := by
      refine (abs_le_of_sub h0).trans ?_
      rw [abs_of_neg (by unfold cA; norm_num)]; unfold cA; norm_num
    rw [abs_mul, abs_of_pos lp] at this
    have k := mul_le_mul_of_nonneg_right l0 (abs_nonneg (val (f64w W.q0)))
    linarith only [this, k]
  have b1 : |val (f64w W.q1)| ≤ 3 := by
    have l2 : (2 / 5) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ (by norm_num) l0 2
    have : |lam ^ 2 * val (f64w W.q1)| ≤ (2 / 5) ^ 2 * 3 := by
      refine (abs_le_of_sub h1).trans ?_
      rw [abs_of_pos (by unfold cB; norm_num)]; unfold cB; norm_num
    rw [abs_mul, abs_of_pos (pow_pos lp 2)] at this
    have k := mul_le_mul_of_nonneg_right l2 (abs_nonneg (val (f64w W.q1)))
    linarith only [this, k]
  have aw : |val w| ≤ 1 / 338 := (abs_le_of_sub hw).trans (by linarith only [pm al ho])
  obtain ⟨fs, es, -⟩ := rm_mul m fw fw aw aw (by norm_num)
  obtain ⟨fq, eq⟩ := rm_lpMa nf m fw f1 f0 aw b1 b0 (by norm_num)
  have pw := pm aw aw
  have pq := pm aw b1
  have es' := mul_le' es pw
  have zq : |val w * val (f64w W.q1) + val (f64w W.q0)| ≤ 3 :=
    (abs_add_le _ _).trans (by linarith only [pq, b0])
  have eq' := ma_le eq zq pq
  set s := val (mul64M m w w)
  set q := val (lpMaM nf m w (f64w W.q1) (f64w W.q0))
  have as' : |s| ≤ 1 / 50000 := (abs_le_of_sub es').trans (by linarith only [pw])
  have aq : |q| ≤ 4 := (abs_le_of_sub eq').trans (by linarith only [zq])
  obtain ⟨fp, ep⟩ := rm_lpMa nf m fs fq fw as' aq aw (by norm_num)
  have psq := pm as' aq
  have zp : |s * q + val w| ≤ 1 / 200 := (abs_add_le _ _).trans (by linarith only [psq, aw])
  have ep' := ma_le ep zp psq
  have hsq : |s * q - val w * val w * (val w * val (f64w W.q1) + val (f64w W.q0))| ≤ 1 / 2 ^ 60 := by
    refine (err_mul es' eq' pw aq).trans ?_
    norm_num
  have hn := poly_near' lp l1 ho hw b0 b1 h0 h1
  have hc := pm al (cubic_err ho)
  rw [mul_sub] at hc
  refine ⟨fp, ?_, (abs_le_of_sub ep').trans (by linarith only [zp])⟩
  have hp : kerPM nf m W w = lpMaM nf m (mul64M m w w) (lpMaM nf m w (f64w W.q1) (f64w W.q0)) w := rfl
  rw [hp]
  rw [abs_le] at ep' hsq hn hc ⊢
  constructor <;> linarith only [ep'.1, ep'.2, hsq.1, hsq.2, hn.1, hn.2, hc.1, hc.2]

/-- `T = E·(λ·log 2) + L`. -/
private theorem ker_T (nf : Bool) (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {E : ℕ} (hE1 : 873 ≤ E)
    (hE2 : E ≤ 1151) {A L : Binary64} {r : ℝ} (fA : Fin64 A) (vA : val A = E)
    (fL : Fin64 L)
    (hL : |val L - (-(lam * Real.log r) - 1023 * (lam * Real.log 2) - 1 / 2 ^ 39)| ≤ 1 / 2 ^ 43)
    (hr : |lam * Real.log r| ≤ 2) :
    Fin64 (lpMaM nf m A (f64w W.k) L) ∧
      |val (lpMaM nf m A (f64w W.k) L) -
        (((E : ℝ) - 1023) * (lam * Real.log 2) - lam * Real.log r - 1 / 2 ^ 39)| ≤ 59 / 10 ^ 14 ∧
      |val (lpMaM nf m A (f64w W.k) L)| ≤ 170 := by
  obtain ⟨l0, l1, -, ⟨fk, hk⟩, -, -, -, -⟩ := h
  have hln := Mathri.Real.log2_lt
  have hln0 := Mathri.Real.log2_pos
  have hE1' : (873 : ℝ) ≤ E := by exact_mod_cast hE1
  have hE2' : (E : ℝ) ≤ 1151 := by exact_mod_cast hE2
  set c := lam * Real.log 2 with hc
  have c0 : 0 < c := mul_pos (by linarith only [l0]) hln0
  have c1 : c ≤ 104 / 100 := by
    have := mul_le_mul l1 hln.le hln0.le (by norm_num)
    linarith only [this, hc]
  have aA : |val A| ≤ 1151 := by rw [vA, abs_of_nonneg (by linarith only [hE1'])]; exact hE2'
  have aK : |val (f64w W.k)| ≤ 105 / 100 := (abs_le_of_sub hk).trans (by
    rw [abs_of_pos c0]; linarith only [c1])
  have aL : |val L| ≤ 1100 := by
    rw [abs_le] at hL hr ⊢
    constructor <;> linarith only [hL.1, hL.2, hr.1, hr.2, c0, c1]
  obtain ⟨f, e⟩ := rm_lpMa nf m fA fk fL aA aK aL (by norm_num)
  have d1 : |(E : ℝ) * (val (f64w W.k) - c)| ≤ 1151 * (1 / 2 ^ 53) := pm (vA ▸ aA) hk
  have e0 : val A * val (f64w W.k) + val L - (((E : ℝ) - 1023) * c - lam * Real.log r - 1 / 2 ^ 39) =
      (E : ℝ) * (val (f64w W.k) - c) + (val L - (-(lam * Real.log r) - 1023 * c - 1 / 2 ^ 39)) := by
    rw [vA]; ring
  have d2 : |val A * val (f64w W.k) + val L -
      (((E : ℝ) - 1023) * c - lam * Real.log r - 1 / 2 ^ 39)| ≤ 1151 * (1 / 2 ^ 53) + 1 / 2 ^ 43 := by
    rw [e0]; exact (abs_add_le _ _).trans (add_le_add d1 hL)
  have d3 : |((E : ℝ) - 1023) * c - lam * Real.log r - 1 / 2 ^ 39| ≤ 165 := by
    have t : |((E : ℝ) - 1023) * c| ≤ 150 * (104 / 100) :=
      pm (abs_le.2 ⟨by linarith only [hE1'], by linarith only [hE2']⟩)
        (abs_le.2 ⟨by linarith only [c0], c1⟩)
    rw [abs_le] at t hr ⊢
    constructor <;> linarith only [t.1, t.2, hr.1, hr.2]
  have d4 : |val A * val (f64w W.k) + val L| ≤ 166 := (abs_le_of_sub d2).trans (by linarith only [d3])
  have h1 := ma_le e d4 (pm aA aK)
  refine ⟨f, ?_, (abs_le_of_sub h1).trans (by linarith only [d4])⟩
  have t := abs_add_le (val (lpMaM nf m A (f64w W.k) L) - (val A * val (f64w W.k) + val L))
    (val A * val (f64w W.k) + val L - (((E : ℝ) - 1023) * c - lam * Real.log r - 1 / 2 ^ 39))
  rw [sub_add_sub_cancel] at t
  linarith only [t, h1, d2]

/-- **The kernel in any mode**: `r ≤ λ·log v ≤ r + 2^-38`, with `3·2^-44` to spare on both sides. -/
theorem kerM_spec (nf : Bool) (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {v : Binary64}
    (fv : Fin64 v) (h1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val v) (h2 : val v < (2 : ℝ) ^ (129 : ℤ)) :
    Fin64 (kerM nf m W v) ∧ |val (kerM nf m W v)| ≤ 180 ∧
      val (kerM nf m W v) + 3 / 2 ^ 44 ≤ lam * Real.log (val v) ∧
      lam * Real.log (val v) ≤ val (kerM nf m W v) + 1 / 2 ^ 38 - 3 / 2 ^ 44 := by
  obtain ⟨E, j, hE1, hE2, hj, kE, kj, kj1, fZ, z1, z2, zl, zh, hv⟩ := lk_word fv h1 h2
  obtain ⟨r, r0, r1, hω, fP, hP, fL, hL⟩ := h.row j hj
  have tP : tabAt W.tab (rowIx (bits64 v)) =
      ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j) 0).toNat := by
    unfold tabAt; rw [kj, h.len, Nat.mod_eq_of_lt (by omega)]
  have tL : tabAt W.tab (rowIx (bits64 v) ||| 1#32) =
      ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j + 1) 0).toNat := by
    unfold tabAt; rw [kj1, h.len, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨fA, vA⟩ := cvt64M_small m (a := bits64 v >>> 52) (by rw [kE]; omega)
  rw [kE] at vA
  unfold kerM
  rw [tP, tL]
  set Z := sigF (bits64 v)
  have hw0 := hω _ zl zh
  have lp : 0 < lam := by linarith only [h.lam0]
  obtain ⟨fw, ew⟩ := ker_w nf m h.lam1 lp fZ z1 z2 r0 r1 hw0 fP hP h.nlam.1 h.nlam.2
  obtain ⟨fp, ep, bp⟩ := ker_poly nf m h fw hw0 ew
  -- `log R`
  have hlr : |lam * Real.log r| ≤ 2 := by
    have hr2 : 249 / 500 ≤ r := by
      have a := (abs_le.1 hw0).1
      have b := mul_le_mul_of_nonneg_right z2 r0.le
      linarith only [a, b]
    obtain ⟨a, b⟩ := Mathri.Real.log_bounds r0
    have c : 1 / r ≤ 500 / 249 := by rw [div_le_div_iff₀ r0 (by norm_num)]; linarith only [hr2]
    have d : |Real.log r| ≤ 4 / 3 := by
      rw [abs_le]; constructor <;> linarith only [a, b, c, r1]
    exact (pm (abs_le.2 ⟨by linarith only [lp], h.lam1⟩) d).trans (by norm_num)
  obtain ⟨fT, eT, bT⟩ := ker_T nf m h hE1 hE2 fA vA fL hL hlr
  obtain ⟨f, e, -⟩ := rm_add m fT fp bT bp (by norm_num)
  have ds := (abs_add_le _ _).trans (add_le_add bT bp)
  have e' := mul_le' e (ds.trans (show (170 : ℝ) + 1 / 100 ≤ 171 by norm_num))
  -- the logarithm
  have hz0 : 0 < val Z := by linarith only [z1]
  have hlog : lam * Real.log (val v) = ((E : ℝ) - 1023) * (lam * Real.log 2) - lam * Real.log r +
      lam * Real.log (1 + (val Z * r - 1)) := by
    rw [hv, Real.log_mul (by positivity) hz0.ne', Real.log_zpow,
      show 1 + (val Z * r - 1) = val Z * r by ring, Real.log_mul hz0.ne' r0.ne']
    push_cast; ring
  refine ⟨f, (abs_le_of_sub e').trans (by linarith only [ds]), ?_, ?_⟩ <;>
  · rw [hlog]
    rw [abs_le] at e' eT ep
    linarith only [e'.1, e'.2, eT.1, eT.2, ep.1, ep.2]

end Mathri.Log.LK
