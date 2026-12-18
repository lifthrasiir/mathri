/-
The kernel of the binary64 `log2` (`l64Ker`) on floats: its body after the table reads, the
obligations of its data (`L64Inst`) and what a body must keep (`L64BodyOK`), with the exact steps
the proofs share.

A body (`l64BodyM`) is the same on both programs up to its middle part, which takes
`wh`, `zl`, `p1h`, `p1e`, `ul` and `t1` to `tl`:

* `zr + zl = z·R` (TwoProd) and `wh = zr - 1` (Sterbenz) are exact, so `w = wh + zl`;
* `p1h + p1e = C1h + uu` (Fast2Sum) and `uu + ul = C2h·wh` (TwoProd) are exact;
* the middle evaluates `q ≈ C3 + w·(C4 + …)`, `lo` and `tl`: with FMA (`l64MidF`, `Mathri.Log2.F64.MidF`)
  in `l64Body`, the kernel of every program with FMA, or with rounded products (`l64Mid0`,
  `Mathri.Log2.F64.Mid`) in `l64BodyP`, around any exact product error `P` (Dekker's without FMA);
* `h + e = s0 + th` (Fast2Sum, `l64_f2s`).

`L64MidOK` is what the middle must give: each step one rounding of the sum of
`Mathri.Log2.l64_err_real` (an FMA's product is exact, a step with no error). `Mathri.Log2.F64.Core`
takes any such body to `L64BodyOK` (`l64BodyM_ok`). At `z·R = 1` every rounding is exact, and
`(h, l) = (s0, Ll)`.
-/
module

public import Mathri.Log2.F64.Err
import Mathri.F64.Err
import Mathri.IR
public import Mathri.Log2.F64.Fn
import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations of an instance, with the values of the coefficient words. -/
structure L64Inst (W : L64Words) (c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ) : Prop where
  dec : (decodes W.wC1h c1h && decodes W.wC1l c1l && decodes W.wC2h c2h && decodes W.wC2l c2l &&
    decodes W.wC3 c3 && decodes W.wC4 c4 && decodes W.wC5 c5 && decodes W.wC6 c6 &&
    decodes W.wC7 c7 && decodes W.wC8 c8 && decodes W.wC9 c9) = true
  bnd : 1 ≤ c1h ∧ c1h ≤ 1443 / 1000 ∧ |c1l| ≤ 1 / 2 ^ 54 ∧ 1 / 2 ≤ |c2h| ∧ |c2h| ≤ 3 / 4 ∧
    |c2l| ≤ 1 / 2 ^ 54 ∧ |c3| ≤ 1 / 2 ∧ |c4| ≤ 1 / 2 ∧ |c5| ≤ 1 / 2 ∧ |c6| ≤ 1 / 2 ∧
    |c7| ≤ 1 / 2 ∧ |c8| ≤ 1 / 2 ∧ |c9| ≤ 1 / 2
  tab : l64TabOK W.R W.Lh W.Ll = true
  poly : l64PolyOK [c1h + c1l, c2h + c2l, c3, c4, c5, c6, c7, c8, c9] = true

/-- The middle of the body without FMA: `q` by Estrin's scheme, `lo` and `tl` with rounded
products. -/
def l64Mid0 (W : L64Words) (wh zl p1h p1e ul t1 : Binary64) : Binary64 :=
  let q := l64Q W wh
  let lo := (((p1e + ul) + d64 W.wC1l) + ((d64 W.wC2l * wh) + (d64 W.wC2h * zl))) +
    ((wh * (wh + (zl + zl))) * q)
  t1 + (((wh + zl) * lo) + (zl * p1h))

/-- The middle of the body with FMA: `q = fma(wh, S, C3)`, `lo` and `tl` with FMAs where their
products need no rounding. -/
def l64MidF (W : L64Words) (wh zl p1h p1e ul t1 : Binary64) : Binary64 :=
  let q := l64QF W wh
  let lo := ExecFloat.Binary.fma (wh * (wh + (zl + zl))) q
    (((p1e + ul) + d64 W.wC1l) + ExecFloat.Binary.fma (d64 W.wC2l) wh (d64 W.wC2h * zl))
  t1 + ExecFloat.Binary.fma (wh + zl) lo (zl * p1h)

/-- The kernel after the table reads, with `P a b p` for the error `ab - p` of a product
`p = RN(ab)` and `mid` for the middle. -/
def l64BodyM (P : Binary64 → Binary64 → Binary64 → Binary64)
    (mid : L64Words → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64)
    (W : L64Words) (z r s0 ll : Binary64) : Binary64 × Binary64 :=
  let zr := z * r
  let zl := P z r zr
  let wh := zr - d64 wOne64
  let uu := d64 W.wC2h * wh
  let ul := P (d64 W.wC2h) wh uu
  let p1h := d64 W.wC1h + uu
  let p1e := (d64 W.wC1h - p1h) + uu
  let th := wh * p1h
  let tl := mid W wh zl p1h p1e ul (P wh p1h th)
  let h := s0 + th
  let e := (s0 - h) + th
  (h, (e + tl) + ll)

/-- The body without FMA in its middle, around `P`. -/
def l64BodyP (P : Binary64 → Binary64 → Binary64 → Binary64) (W : L64Words) :
    Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64 :=
  l64BodyM P l64Mid0 W

/-- The body of the kernel with FMA (`l64Ker`). -/
def l64Body (W : L64Words) : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64 :=
  l64BodyM (fun a b p => ExecFloat.Binary.fma a b (-p)) l64MidF W

/-! ## Exact steps -/

set_option maxRecDepth 8000 in
/-- TwoProd: `fma(a, b, -RN(a·b))` is the error of the product. -/
theorem l64_twoProd {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (hab : |val a * val b| ≤ 4)
    (h0 : val a * val b = 0 ∨ (1 / 2 ^ 60 ≤ |val a| ∧ 1 / 2 ^ 60 ≤ |val b|)) :
    Fin64 (a * b) ∧ Fin64 (ExecFloat.Binary.fma a b (-(a * b))) ∧
      val (ExecFloat.Binary.fma a b (-(a * b))) = val a * val b - val (a * b) := by
  have hf : Fin64 (a * b) := mul_fin fa fb (hab.trans (by norm_num))
  have hv := mul_val hf
  have hn := val_neg hf
  have herr := weaken_η (roundAt_err (val a * val b))
  have hR : |val (a * b)| ≤ 9 := by
    rw [hv]
    have := abs_le_of_sub herr
    linarith only [hab, this]
  have hg : OnGrid (val a * val b + val (-(a * b))) := by
    rw [hn, hv, ← sub_eq_add_neg]
    rcases h0 with h0 | ⟨ha, hb⟩
    · rw [h0, roundAt_of_onGrid onGrid_zero, sub_zero]; exact onGrid_zero
    · have := mul_err_onGrid (onGrid_val fa) (onGrid_val fb) (Ea := -60) (Eb := -60)
        (by rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact ha)
        (by rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact hb) (by norm_num)
      have := onGrid_neg this
      rwa [neg_sub] at this
  have hff : Fin64 (ExecFloat.Binary.fma a b (-(a * b))) := fma_fin fa fb (neg_fin hf) (by
    rw [hn, ← sub_eq_add_neg]
    have := abs_sub (val a * val b) (val (a * b))
    have h13 : (13 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hab, hR, this])
  refine ⟨hf, hff, ?_⟩
  rw [fma_exact hff hg, hn]; ring

/-- What the kernel's proof needs of `P`: `P a b RN(ab) = ab - RN(ab)`, exactly, for factors
of at most `8` and a product of at most `4`, zero or with both factors at least `2^-60`. -/
def L64TP (P : Binary64 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {a b : Binary64}, Fin64 a → Fin64 b → |val a| ≤ 8 → |val b| ≤ 8 → |val a * val b| ≤ 4 →
    (val a * val b = 0 ∨ (1 / 2 ^ 60 ≤ |val a| ∧ 1 / 2 ^ 60 ≤ |val b|)) →
    Fin64 (a * b) ∧ Fin64 (P a b (a * b)) ∧ val (P a b (a * b)) = val a * val b - val (a * b)

theorem l64_fmaTP : L64TP (fun a b p => ExecFloat.Binary.fma a b (-p)) :=
  fun fa fb _ _ hab h0 => l64_twoProd fa fb hab h0

/-- Sterbenz near `1`: `v - 1` is exact, and nonzero only from `2^-53` up. -/
theorem l64_sub1 {v one : Binary64} (fv : Fin64 v) (fone : Fin64 one) (vone : val one = 1)
    (h1 : 1 / 2 ≤ val v) (h2 : val v ≤ 2) :
    Fin64 (v - one) ∧ val (v - one) = val v - 1 ∧ (val v - 1 = 0 ∨ 1 / 2 ^ 53 ≤ |val v - 1|) := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fv) (-1) (by
    rw [abs_of_pos (by linarith only [h1])]; norm_num; exact h1)
  rw [show (-1 : ℤ) - 52 = -53 by norm_num] at hn
  have hd : val v - 1 = ((n - 2 ^ 53 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
    rw [hn]; push_cast; ring_nf
  have hnb : |n - 2 ^ 53| ≤ 2 ^ 53 := by
    have hv1 : |val v - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
    rw [hd, abs_mul, abs_of_pos (two_zpow_pos _)] at hv1
    have : |((n - 2 ^ 53 : ℤ) : ℝ)| ≤ 2 ^ 53 := by
      have e : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
      rw [e] at hv1
      have := mul_le_mul_of_nonneg_right hv1 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      rwa [mul_assoc, one_div, inv_mul_cancel₀ (by norm_num), mul_one, one_mul] at this
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have hf : Fin64 (v - one) := sub_fin fv fone (by
    rw [vone]
    have : |val v - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
    exact this.trans (by norm_num))
  refine ⟨hf, ?_, ?_⟩
  · rw [sub_exact hf (by rw [vone, hd]; exact onGrid_of_int_le _ _ hnb (by norm_num)), vone]
  · rcases eq_or_ne (n - 2 ^ 53) 0 with h0 | h0
    · left; rw [hd, h0]; simp
    · right
      rw [hd, abs_mul, abs_of_pos (two_zpow_pos _), ← Int.cast_abs]
      have : (1 : ℝ) ≤ ((|n - 2 ^ 53| : ℤ) : ℝ) := by
        have := Int.one_le_abs h0; exact_mod_cast this
      have e : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
      rw [e]
      calc (1 : ℝ) / 2 ^ 53 = 1 * (1 / 2 ^ 53) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (by norm_num)

/-- Fast2Sum with `s` a multiple of `2^-42` below `2^11` and `|t| ≤ 1`. -/
theorem l64_f2s {s t : Binary64} (fs : Fin64 s) (ft : Fin64 t)
    (hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)) (hsb : |val s| ≤ 1100) (htb : |val t| ≤ 1)
    (ht : val t = 0 ∨ 1 / 2 ^ 100 ≤ |val t|) :
    Fin64 (s + t) ∧ Fin64 ((s - (s + t)) + t) ∧
      val (s + t) + val ((s - (s + t)) + t) = val s + val t := by
  have hst : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  have fh : Fin64 (s + t) := add_fin fs ft (hst.trans (by norm_num))
  have hv := add_val fh
  have herr := weaken_η (roundAt_err (val s + val t))
  have hsmall : |Model.roundAt fmt (val s + val t) - (val s + val t)| ≤ 1 := by
    linarith only [hst, herr]
  have hdb : |val s - val (s + t)| ≤ 2 := by
    rw [hv, show val s - Model.roundAt fmt (val s + val t) =
      -(Model.roundAt fmt (val s + val t) - (val s + val t)) - val t by ring]
    exact (abs_sub _ _).trans (by rw [abs_neg]; linarith only [htb, hsmall])
  have fd : Fin64 (s - (s + t)) := sub_fin fs fh (hdb.trans (by norm_num))
  have hgd : OnGrid (val s - val (s + t)) := by
    rw [hv]
    rcases ht with h0 | ht
    · rw [h0, add_zero, roundAt_of_onGrid (onGrid_val fs), sub_self]; exact onGrid_zero
    · have ht0 : -val t ≠ 0 := by
        intro h; rw [neg_eq_zero] at h; rw [h, abs_zero] at ht; norm_num at ht
      obtain ⟨E, hE1, hE2⟩ := exists_binade ht0
      rw [abs_neg] at hE1 hE2
      have hElo : -100 ≤ E := by
        by_contra hc
        have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have e : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
        rw [e] at this
        linarith only [ht, hE2, this]
      have hEhi : E ≤ 0 := by
        by_contra hc
        have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num at this; linarith only [htb, hE1, this]
      have := sub_round_onGrid2 (a := val s) (b := -val t) (-42) E hsg (onGrid_neg (onGrid_val ft))
        (by rwa [abs_neg]) (by rwa [abs_neg]) (by omega)
        (by
          rw [sub_neg_eq_add]
          refine hst.trans_lt ?_
          norm_num)
        (by omega)
      rwa [sub_neg_eq_add] at this
  have vd : val (s - (s + t)) = val s - val (s + t) := sub_exact fd hgd
  have heb : |val (s - (s + t)) + val t| ≤ 3 := by
    rw [vd]; exact (abs_add_le _ _).trans (by linarith only [htb, hdb])
  have fe : Fin64 ((s - (s + t)) + t) := add_fin fd ft (heb.trans (by norm_num))
  have ve : val ((s - (s + t)) + t) = val s - val (s + t) + val t := by
    rw [add_exact fe ?_, vd]
    rw [vd, hv, show val s - Model.roundAt fmt (val s + val t) + val t =
      val s + val t - Model.roundAt fmt (val s + val t) by ring]
    exact add_err_onGrid (onGrid_val fs) (onGrid_val ft)
  refine ⟨fh, fe, ?_⟩
  rw [ve]; ring

/-! ## Rounding steps -/

theorem re_of {x X : ℝ} (h : x = Model.roundAt fmt X) :
    |x - X| ≤ 1 / 9007199254740992 * |X| + 1 / 2 ^ 200 :=
  weaken_η (by rw [h]; exact roundAt_err _)

/-- A rounding of an exact grid value. -/
theorem cast_abs_le' {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ c := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

/-! ## Any body -/

/-- What the kernel's proof needs of a body `(z, R, s0, Ll) ↦ (h, l)`: `h + l` within
`c·|w| + …` of `s0 + Ll + log2 (z·R)`, `|l|` within `L·|w| + …`, with `w = z·R - 1`. -/
def L64BodyOK (body : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64)
    (c L : ℝ) : Prop :=
  ∀ {z r s0 ll : Binary64}, Fin64 z → Fin64 r → Fin64 s0 → Fin64 ll → 7 / 10 ≤ val z →
    val z ≤ 3 / 2 → 0 < val r → (∃ n : ℤ, val r = n / 2 ^ 28) → |val z * val r - 1| ≤ 1 / 256 →
    (∃ n : ℤ, val s0 = n * 2 ^ (-42 : ℤ)) → |val s0| ≤ 1100 → |val ll| ≤ 1 / 2 ^ 43 →
    Fin64 (body z r s0 ll).1 ∧ Fin64 (body z r s0 ll).2 ∧
      ∃ zl th : ℝ, |zl| ≤ 1 / 2 ^ 52 ∧ (val r = 1 → zl = 0) ∧
        |th| ≤ 29 / 20 * (|val z * val r - 1| + |zl|) + 1 / 2 ^ 200 ∧
        |val (body z r s0 ll).1 + val (body z r s0 ll).2 -
            (val s0 + val ll + Real.logb 2 (val z * val r))| ≤
          c * |val z * val r - 1| + |zl| / 2 ^ 48 + |val s0 + th| / 2 ^ 104 +
            |val ll| / 2 ^ 52 + 1 / 2 ^ 188 ∧
        |val (body z r s0 ll).2| ≤ |val s0 + th| / 2 ^ 52 + L * |val z * val r - 1| +
          7 * |zl| + 2 * |val ll| + 1 / 2 ^ 180 ∧
        (val z = 1 → val r = 1 →
          val (body z r s0 ll).1 = val s0 ∧ val (body z r s0 ll).2 = val ll)

/-- What the body's proof needs of its middle `mid`, with the values of the coefficients: on
`|wh| ≤ 1/255`, `|zl| ≤ 2^-52` and the other operands bounded, `tl` finite and below `2^30`, zero
when `wh`, `zl` and `t1` are, and each of its steps one rounding of the corresponding sum of
`l64_err_real` (`q` within `2^-53` of Horner's value). -/
def L64MidOK
    (mid : L64Words → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64)
    (W : L64Words) (C1l C2h C2l C3 C4 C5 C6 C7 C8 C9 : ℝ) : Prop :=
  ∀ {wh zl p1h p1e ul t1 : Binary64}, Fin64 wh → Fin64 zl → Fin64 p1h → Fin64 p1e → Fin64 ul →
    Fin64 t1 → |val wh| ≤ 1 / 255 → |val zl| ≤ 1 / 2 ^ 52 → |val p1h| ≤ 1447 / 1000 →
    |val p1e| ≤ 1 → |val ul| ≤ 1 → |val t1| ≤ 1 →
    Fin64 (mid W wh zl p1h p1e ul t1) ∧ |val (mid W wh zl p1h p1e ul t1)| ≤ 2 ^ 30 ∧
    (val wh = 0 → val zl = 0 → val t1 = 0 → val (mid W wh zl p1h p1e ul t1) = 0) ∧
    ∃ q g m1 b a1 a2 a3 a4 a5 a6 lo g2 m2 m3 s3 : ℝ,
      |q - hornR [C3, C4, C5, C6, C7, C8, C9] (val wh)| ≤ 1 / 2 ^ 53 ∧
      RE g (val wh + (val zl + val zl)) ∧ RE m1 (val wh * g) ∧ RE b (m1 * q) ∧
      RE a1 (val p1e + val ul) ∧ RE a2 (a1 + C1l) ∧ RE a3 (C2l * val wh) ∧
      RE a4 (C2h * val zl) ∧ RE a5 (a3 + a4) ∧ RE a6 (a2 + a5) ∧ RE lo (a6 + b) ∧
      RE g2 (val wh + val zl) ∧ RE m2 (g2 * lo) ∧ RE m3 (val zl * val p1h) ∧ RE s3 (m2 + m3) ∧
      RE (val (mid W wh zl p1h p1e ul t1)) (val t1 + s3)

/-- The kernel around a body, with the reduction and the table reads of `l64Ker`. -/
def l64KerB (body : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64)
    (W : L64Words) (x a : Binary64) : Binary64 × Binary64 :=
  body
    (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) -
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) + wAdd) >>> 52 <<< 52)) +
        0x4000000000000000#64).toNat)
    (l64Tab W.R ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45))
    ((cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) - a) +
      l64Tab W.Lh ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45))
    (l64Tab W.Ll ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45))

theorem l64Ker_eqB (W : L64Words) (x a : Binary64) : l64Ker W x a = l64KerB (l64Body W) W x a :=
  rfl

open Mathri.IR in
/-- The kernel's program around `tp` computes `l64KerB` around `l64BodyP P`, if `tp` computes `P`. -/
theorem l64KerIRP_eval (tp : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64)
    (P : Binary64 → Binary64 → Binary64 → Binary64) {pool : Nat → Binary32}
    (htp : ∀ {Γ : List Ty} (a b p : Exp Γ .f64) (ρ : Env Γ),
      (tp a b p).evalP pool ρ = P (a.evalP pool ρ) (b.evalP pool ρ) (p.evalP pool ρ))
    (W : L64Words) {Γ : List Ty} (x a : Binary64) (ρ : Env Γ) :
    (l64KerIRP tp W).evalP pool (.cons x (.cons a ρ)) =
      ((l64KerB (l64BodyP P W) W x a).1, (l64KerB (l64BodyP P W) W x a).2, ()) := by
  simp only [l64KerIRP, l64TabIR, Exp.evalP, Env.get, htp]
  rfl

end Mathri.Log2
