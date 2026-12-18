/-
The kernel of the binary64 `log2` (`l64Ker`) on floats. After the table reads, the kernel
is `l64Body` on `z`, `R`, `s0 = k + Lh` and `Ll` (`l64Ker_eq`). `l64Body_spec` takes it to the real
numbers of `Mathri.Log2.l64_err_real`:

* `zr + zl = z·R` (TwoProd by an FMA) and `wh = zr - 1` (Sterbenz) are exact, so `w = wh + zl`;
* `p1h + p1e = C1h + uu` (Fast2Sum) and `uu + ul = C2h·wh` (TwoProd) are exact;
* `q` is Horner's scheme within `2^-53` (`l64_horner`);
* `h + e = s0 + th` (Fast2Sum, `l64_f2s`): `s0` is a multiple of `2^-42` below `2^11`, so
  `s0 - RN(s0 + th)` is exact whatever `th` is (`Mathri.F64.sub_round_onGrid2`).

At `z·R = 1` every rounding is exact, and `(h, l) = (s0, Ll)`.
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

/-- The kernel after the table reads, with `P a b p` for the error `ab - p` of a product
`p = RN(ab)`. -/
def l64BodyP (P : Binary64 → Binary64 → Binary64 → Binary64) (W : L64Words) (z r s0 ll : Binary64) :
    Binary64 × Binary64 :=
  let zr := z * r
  let zl := P z r zr
  let wh := zr - d64 wOne64
  let uu := d64 W.wC2h * wh
  let ul := P (d64 W.wC2h) wh uu
  let p1h := d64 W.wC1h + uu
  let p1e := (d64 W.wC1h - p1h) + uu
  let q := l64Q W wh
  let lo := (((p1e + ul) + d64 W.wC1l) + ((d64 W.wC2l * wh) + (d64 W.wC2h * zl))) +
    ((wh * (wh + (zl + zl))) * q)
  let th := wh * p1h
  let tl := P wh p1h th + (((wh + zl) * lo) + (zl * p1h))
  let h := s0 + th
  let e := (s0 - h) + th
  (h, (e + tl) + ll)

/-- The kernel after the table reads: the errors of the products by FMA. -/
def l64Body (W : L64Words) : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64 :=
  l64BodyP (fun a b p => ExecFloat.Binary.fma a b (-p)) W

private theorem l64Ker_eq (W : L64Words) (x a : Binary64) :
    l64Ker W x a = l64Body W
      (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) -
        (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) + wAdd) >>> 52 <<< 52)) +
          0x4000000000000000#64).toNat)
      (l64Tab W.R ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45))
      ((cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) - a) +
        l64Tab W.Lh ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45))
      (l64Tab W.Ll ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45)) := rfl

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

private theorem l64_fmaTP : L64TP (fun a b p => ExecFloat.Binary.fma a b (-p)) :=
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

/-! ## Horner's scheme -/

private theorem l64_hstep_real {w c a A m s : ℝ} (hw : |w| ≤ 1 / 255) (hc : |c| ≤ 1 / 2)
    (hA : |A| ≤ 51 / 100) (ha : |a - A| ≤ 1 / 2 ^ 53) (em : RE m (w * a)) (es : RE s (c + m)) :
    |s - (c + w * A)| ≤ 1 / 2 ^ 53 ∧ |c + w * A| ≤ 51 / 100 := by
  have hab : |a| ≤ 52 / 100 := by have := abs_le_of_sub ha; linarith only [hA, this]
  have hwa : |w * a| ≤ 1 / 255 * (52 / 100) := pm hw hab
  obtain ⟨em', bm⟩ := fk_err em hwa
  have hcm : |c + m| ≤ 1 / 2 + (1 / 255 * (52 / 100) + 1 / 9007199254740992 * (1 / 255 * (52 / 100)) +
      1 / 2 ^ 200) := fk_abs_add hc bm
  obtain ⟨es', -⟩ := fk_err es hcm
  have hwA : |w * (a - A)| ≤ 1 / 255 * (1 / 2 ^ 53) := pm hw ha
  have hwA' : |w * A| ≤ 1 / 255 * (51 / 100) := pm hw hA
  constructor
  · have e : s - (c + w * A) = (s - (c + m)) + (m - w * a) + w * (a - A) := by ring
    rw [e]
    have := abs_add_le ((s - (c + m)) + (m - w * a)) (w * (a - A))
    have := abs_add_le (s - (c + m)) (m - w * a)
    linarith
  · have := fk_abs_add hc hwA'; linarith only [this]

private theorem l64_hstep {w c a : Binary64} {A : ℝ} (fw : Fin64 w) (fc : Fin64 c) (fa : Fin64 a)
    (hw : |val w| ≤ 1 / 255) (hc : |val c| ≤ 1 / 2) (hA : |A| ≤ 51 / 100)
    (ha : |val a - A| ≤ 1 / 2 ^ 53) :
    Fin64 (c + w * a) ∧ |val (c + w * a) - (val c + val w * A)| ≤ 1 / 2 ^ 53 ∧
      |val c + val w * A| ≤ 51 / 100 := by
  have hab : |val a| ≤ 52 / 100 := by have := abs_le_of_sub ha; linarith only [hA, this]
  obtain ⟨g1, e1, a1⟩ := rn_mul fw fa hw hab (by norm_num)
  obtain ⟨g2, e2, -⟩ := rn_add fc g1 hc a1 (by norm_num)
  exact ⟨g2, l64_hstep_real hw hc hA ha (weaken_η e1) (weaken_η e2)⟩

/-- **Estrin evaluation** of `q`, within `2^-53` of `hornR` at `wh`. -/
private theorem l64_horner {w c3 c4 c5 c6 c7 c8 c9 : Binary64} (fw : Fin64 w) (hw : |val w| ≤ 1 / 255)
    (f3 : Fin64 c3) (f4 : Fin64 c4) (f5 : Fin64 c5) (f6 : Fin64 c6) (f7 : Fin64 c7)
    (f8 : Fin64 c8) (f9 : Fin64 c9) (b3 : |val c3| ≤ 1 / 2) (b4 : |val c4| ≤ 1 / 2)
    (b5 : |val c5| ≤ 1 / 2) (b6 : |val c6| ≤ 1 / 2) (b7 : |val c7| ≤ 1 / 2) (b8 : |val c8| ≤ 1 / 2)
    (b9 : |val c9| ≤ 1 / 2) :
    let w2 := w * w
    let w4 := w2 * w2
    let q := c3 + (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)))
    Fin64 q ∧
      |val q - hornR [val c3, val c4, val c5, val c6, val c7, val c8, val c9] (val w)| ≤ 1 / 2 ^ 53 := by
  intro w2 w4 q
  have h1u : (1 : ℝ) / 9007199254740992 = 1 / 2 ^ 53 := by norm_num
  -- w2 = w * w
  obtain ⟨fw2, ew2, aw2⟩ := rn_mul fw fw hw hw (by norm_num)
  have ew2' : |val w2 - val w ^ 2| ≤ 1 / 2 ^ 68 := by
    have := weaken_η ew2; have h1 := pm hw hw; rw [sq]
    linarith only [this, h1, h1u]
  have hw2ex : |val w ^ 2| ≤ 1 / 65025 := by rw [sq]; have := pm hw hw; linarith only [this]
  have hw2a : |val w2| ≤ 1 / 64000 := by have := abs_le_of_sub ew2'; linarith only [this, hw2ex]
  -- w4 = w2 * w2
  obtain ⟨fw4, ew4, -⟩ := rn_mul fw2 fw2 hw2a hw2a (by norm_num)
  have ew4' : |val w4 - val w ^ 4| ≤ 1 / 2 ^ 81 := by
    have h1 := weaken_η ew4
    have h2 := pm hw2a hw2a
    have h3 : |val w2 * val w2 - val w ^ 4| ≤ 1 / 2 ^ 82 := by
      have eq1 : val w2 * val w2 - val w ^ 4 = (val w2 - val w ^ 2) * (val w2 + val w ^ 2) := by ring
      rw [eq1]
      have hs := abs_add_le (val w2) (val w ^ 2)
      have hp := pm ew2' (show |val w2 + val w ^ 2| ≤ 1 / 32000 by linarith only [hs, hw2a, hw2ex])
      linarith only [hp]
    have eq2 : val w4 - val w ^ 4 = (val w4 - val w2 * val w2) + (val w2 * val w2 - val w ^ 4) := by ring
    rw [eq2]; refine (abs_add_le _ _).trans ?_; linarith only [h1, h2, h3, h1u]
  have hw4ex : |val w ^ 4| ≤ 1 / 4000000000 := by
    have := pm hw2ex hw2ex; rw [show val w ^ 2 * val w ^ 2 = val w ^ 4 by ring] at this
    linarith only [this]
  have hw4a : |val w4| ≤ 1 / 3900000000 := by have := abs_le_of_sub ew4'; linarith only [this, hw4ex]
  -- t56 = c5 + w * c6
  obtain ⟨ft56, et56, at56⟩ := l64_hstep fw f5 f6 hw b5 (b6.trans (by norm_num)) (by simp)
  have ht56a : |val (c5 + w * c6)| ≤ 52 / 100 := by have := abs_le_of_sub et56; linarith only [this, at56]
  -- t78 = c7 + w * c8
  obtain ⟨ft78, et78, at78⟩ := l64_hstep fw f7 f8 hw b7 (b8.trans (by norm_num)) (by simp)
  have ht78a : |val (c7 + w * c8)| ≤ 52 / 100 := by have := abs_le_of_sub et78; linarith only [this, at78]
  -- m9 = w2 * c9, t79 = t78 + m9
  obtain ⟨fm9, em9, -⟩ := rn_mul fw2 f9 hw2a b9 (by norm_num)
  have em9' : |val (w2 * c9) - val w ^ 2 * val c9| ≤ 1 / 2 ^ 68 := by
    have h1 := weaken_η em9; have h2 := pm hw2a b9; have h3 := pm ew2' b9
    have eq1 : val (w2 * c9) - val w ^ 2 * val c9 =
        (val (w2 * c9) - val w2 * val c9) + (val w2 - val w ^ 2) * val c9 := by ring
    rw [eq1]; refine (abs_add_le _ _).trans ?_; linarith only [h1, h2, h3, h1u]
  have hm9a : |val (w2 * c9)| ≤ 1 / 120000 := by
    have := abs_le_of_sub em9'; have h2 := pm hw2ex b9; linarith only [this, h2]
  obtain ⟨ft79, et79, -⟩ := rn_add ft78 fm9 ht78a hm9a (by norm_num)
  have et79' : |val ((c7 + w * c8) + w2 * c9) - (val c7 + val w * val c8 + val w ^ 2 * val c9)| ≤ 2 / 2 ^ 53 := by
    have h1 := weaken_η et79; have h2 := abs_add_le (val (c7 + w * c8)) (val (w2 * c9))
    have eq1 : val ((c7 + w * c8) + w2 * c9) - (val c7 + val w * val c8 + val w ^ 2 * val c9) =
        (val ((c7 + w * c8) + w2 * c9) - (val (c7 + w * c8) + val (w2 * c9))) +
        (val (c7 + w * c8) - (val c7 + val w * val c8)) +
        (val (w2 * c9) - val w ^ 2 * val c9) := by ring
    rw [eq1]
    have ht1 := abs_add_le ((val ((c7 + w * c8) + w2 * c9) - (val (c7 + w * c8) + val (w2 * c9))) +
        (val (c7 + w * c8) - (val c7 + val w * val c8))) (val (w2 * c9) - val w ^ 2 * val c9)
    have ht2 := abs_add_le (val ((c7 + w * c8) + w2 * c9) - (val (c7 + w * c8) + val (w2 * c9)))
        (val (c7 + w * c8) - (val c7 + val w * val c8))
    linarith only [ht1, ht2, h1, h2, ht78a, hm9a, et78, em9', h1u]
  have ht79a : |val ((c7 + w * c8) + w2 * c9)| ≤ 53 / 100 := by
    have := abs_le_of_sub et79'
    have h1 := abs_add_le (val c7 + val w * val c8) (val w ^ 2 * val c9)
    have h2 := pm hw2ex b9
    linarith only [this, h1, at78, h2]
  -- m1 = w2 * t56
  obtain ⟨fm1, em1, -⟩ := rn_mul fw2 ft56 hw2a ht56a (by norm_num)
  have em1' : |val (w2 * (c5 + w * c6)) - val w ^ 2 * (val c5 + val w * val c6)| ≤ 1 / 2 ^ 66 := by
    have h1 := weaken_η em1; have h2 := pm hw2a ht56a; have h3 := pm ew2' ht56a; have h4 := pm hw2ex et56
    have eq1 : val (w2 * (c5 + w * c6)) - val w ^ 2 * (val c5 + val w * val c6) =
        (val (w2 * (c5 + w * c6)) - val w2 * val (c5 + w * c6)) +
        (val w2 - val w ^ 2) * val (c5 + w * c6) +
        val w ^ 2 * (val (c5 + w * c6) - (val c5 + val w * val c6)) := by ring
    rw [eq1]
    have ht1 := abs_add_le ((val (w2 * (c5 + w * c6)) - val w2 * val (c5 + w * c6)) +
        (val w2 - val w ^ 2) * val (c5 + w * c6)) (val w ^ 2 * (val (c5 + w * c6) - (val c5 + val w * val c6)))
    have ht2 := abs_add_le (val (w2 * (c5 + w * c6)) - val w2 * val (c5 + w * c6))
        ((val w2 - val w ^ 2) * val (c5 + w * c6))
    linarith only [ht1, ht2, h1, h2, h3, h4, h1u]
  have hm1a : |val (w2 * (c5 + w * c6))| ≤ 1 / 120000 := by
    have := abs_le_of_sub em1'; have h2 := pm hw2ex at56; linarith only [this, h2]
  -- m2 = w4 * t79
  obtain ⟨fm2, em2, -⟩ := rn_mul fw4 ft79 hw4a ht79a (by norm_num)
  have em2' : |val (w4 * ((c7 + w * c8) + w2 * c9)) -
      val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)| ≤ 1 / 2 ^ 79 := by
    have h1 := weaken_η em2; have h2 := pm hw4a ht79a; have h3 := pm ew4' ht79a; have h4 := pm hw4ex et79'
    have eq1 : val (w4 * ((c7 + w * c8) + w2 * c9)) -
        val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9) =
        (val (w4 * ((c7 + w * c8) + w2 * c9)) - val w4 * val ((c7 + w * c8) + w2 * c9)) +
        (val w4 - val w ^ 4) * val ((c7 + w * c8) + w2 * c9) +
        val w ^ 4 * (val ((c7 + w * c8) + w2 * c9) - (val c7 + val w * val c8 + val w ^ 2 * val c9)) := by ring
    rw [eq1]
    have ht1 := abs_add_le ((val (w4 * ((c7 + w * c8) + w2 * c9)) - val w4 * val ((c7 + w * c8) + w2 * c9)) +
        (val w4 - val w ^ 4) * val ((c7 + w * c8) + w2 * c9))
        (val w ^ 4 * (val ((c7 + w * c8) + w2 * c9) - (val c7 + val w * val c8 + val w ^ 2 * val c9)))
    have ht2 := abs_add_le (val (w4 * ((c7 + w * c8) + w2 * c9)) - val w4 * val ((c7 + w * c8) + w2 * c9))
        ((val w4 - val w ^ 4) * val ((c7 + w * c8) + w2 * c9))
    linarith only [ht1, ht2, h1, h2, h3, h4, h1u]
  have hm2a : |val (w4 * ((c7 + w * c8) + w2 * c9))| ≤ 1 / 7000000000 := by
    have := abs_le_of_sub em2'
    have h1 := abs_add_le (val c7 + val w * val c8) (val w ^ 2 * val c9)
    have h2 := pm hw2ex b9
    have h3 := pm hw4ex (show |val c7 + val w * val c8 + val w ^ 2 * val c9| ≤ 52 / 100 by linarith only [h1, at78, h2])
    linarith only [this, h3]
  -- s1 = m1 + m2
  obtain ⟨fs1, es1, -⟩ := rn_add fm1 fm2 hm1a hm2a (by norm_num)
  have es1' : |val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
      (val w ^ 2 * (val c5 + val w * val c6) +
        val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9))| ≤ 1 / 2 ^ 65 := by
    have h1 := weaken_η es1
    have h2 := abs_add_le (val (w2 * (c5 + w * c6))) (val (w4 * ((c7 + w * c8) + w2 * c9)))
    have eq1 : val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
        (val w ^ 2 * (val c5 + val w * val c6) +
          val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)) =
        (val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
          (val (w2 * (c5 + w * c6)) + val (w4 * ((c7 + w * c8) + w2 * c9)))) +
        (val (w2 * (c5 + w * c6)) - val w ^ 2 * (val c5 + val w * val c6)) +
        (val (w4 * ((c7 + w * c8) + w2 * c9)) -
          val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)) := by ring
    rw [eq1]
    have ht1 := abs_add_le ((val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
          (val (w2 * (c5 + w * c6)) + val (w4 * ((c7 + w * c8) + w2 * c9)))) +
        (val (w2 * (c5 + w * c6)) - val w ^ 2 * (val c5 + val w * val c6)))
        (val (w4 * ((c7 + w * c8) + w2 * c9)) -
          val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9))
    have ht2 := abs_add_le (val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
          (val (w2 * (c5 + w * c6)) + val (w4 * ((c7 + w * c8) + w2 * c9))))
        (val (w2 * (c5 + w * c6)) - val w ^ 2 * (val c5 + val w * val c6))
    linarith only [ht1, ht2, h1, h2, hm1a, hm2a, em1', em2', h1u]
  have hs1a : |val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))| ≤ 1 / 100000 := by
    have h1 := abs_le_of_sub (weaken_η es1)
    have h2 := abs_add_le (val (w2 * (c5 + w * c6))) (val (w4 * ((c7 + w * c8) + w2 * c9)))
    linarith only [h1, h2, hm1a, hm2a, h1u]
  -- t4 = w * c4, s2 = t4 + s1
  obtain ⟨ft4, et4, -⟩ := rn_mul fw f4 hw b4 (by norm_num)
  have et4' : |val (w * c4) - val w * val c4| ≤ 1 / 2 ^ 61 := by
    have h1 := weaken_η et4; have h2 := pm hw b4; linarith only [h1, h2, h1u]
  have ht4a : |val (w * c4)| ≤ 1 / 500 := by
    have := abs_le_of_sub et4'; have h2 := pm hw b4; linarith only [this, h2]
  obtain ⟨fs2, es2, -⟩ := rn_add ft4 fs1 ht4a hs1a (by norm_num)
  have es2' : |val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))) -
      (val w * val c4 + (val w ^ 2 * (val c5 + val w * val c6) +
        val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)))| ≤ 1 / 2 ^ 60 := by
    have h1 := weaken_η es2
    have h2 := abs_add_le (val (w * c4)) (val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)))
    have eq1 : val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))) -
        (val w * val c4 + (val w ^ 2 * (val c5 + val w * val c6) +
          val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9))) =
        (val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))) -
          (val (w * c4) + val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)))) +
        (val (w * c4) - val w * val c4) +
        (val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
          (val w ^ 2 * (val c5 + val w * val c6) +
            val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9))) := by ring
    rw [eq1]
    have ht1 := abs_add_le ((val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))) -
          (val (w * c4) + val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)))) +
        (val (w * c4) - val w * val c4))
        (val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
          (val w ^ 2 * (val c5 + val w * val c6) +
            val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)))
    have ht2 := abs_add_le (val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))) -
          (val (w * c4) + val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))))
        (val (w * c4) - val w * val c4)
    linarith only [ht1, ht2, h1, h2, ht4a, hs1a, et4', es1', h1u]
  have hs2a : |val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)))| ≤ 1 / 490 := by
    have h1 := abs_le_of_sub (weaken_η es2)
    have h2 := abs_add_le (val (w * c4)) (val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)))
    linarith only [h1, h2, ht4a, hs1a, h1u]
  -- q = c3 + s2
  obtain ⟨fq, eq_, -⟩ := rn_add f3 fs2 b3 hs2a (by norm_num)
  refine ⟨fq, ?_⟩
  have h1 := weaken_η eq_
  have h2 := abs_add_le (val c3) (val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))))
  have hhorn : hornR [val c3, val c4, val c5, val c6, val c7, val c8, val c9] (val w) =
      val c3 + (val w * val c4 + (val w ^ 2 * (val c5 + val w * val c6) +
        val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9))) := by
    simp only [hornR]; ring
  rw [hhorn]
  have eq1 : val q - (val c3 + (val w * val c4 + (val w ^ 2 * (val c5 + val w * val c6) +
        val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)))) =
      (val q - (val c3 + val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))))) +
      (val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))) -
        (val w * val c4 + (val w ^ 2 * (val c5 + val w * val c6) +
          val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)))) := by ring
  rw [eq1]; refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, b3, hs2a, es2', h1u]

/-! ## The body -/

private theorem re_add {a b : Binary64} (h : Fin64 (a + b)) :
    |val (a + b) - (val a + val b)| ≤ 1 / 9007199254740992 * |val a + val b| + 1 / 2 ^ 200 :=
  weaken_η (by rw [add_val h]; exact roundAt_err _)

private theorem re_mul {a b : Binary64} (h : Fin64 (a * b)) :
    |val (a * b) - val a * val b| ≤ 1 / 9007199254740992 * |val a * val b| + 1 / 2 ^ 200 :=
  weaken_η (by rw [mul_val h]; exact roundAt_err _)

theorem re_of {x X : ℝ} (h : x = Model.roundAt fmt X) :
    |x - X| ≤ 1 / 9007199254740992 * |X| + 1 / 2 ^ 200 :=
  weaken_η (by rw [h]; exact roundAt_err _)

/-- A rounding of an exact grid value. -/
private theorem rn_add_exact {a b : Binary64} (h : Fin64 (a + b)) {c : ℝ} (hc : val a + val b = c)
    (hg : OnGrid c) : val (a + b) = c := by rw [add_val h, hc, roundAt_of_onGrid hg]

private theorem rn_mul_exact {a b : Binary64} (h : Fin64 (a * b)) {c : ℝ} (hc : val a * val b = c)
    (hg : OnGrid c) : val (a * b) = c := by rw [mul_val h, hc, roundAt_of_onGrid hg]

theorem cast_abs_le' {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ c := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

set_option maxRecDepth 8000 in
/-- The low part `lo` of `P1`, on named steps. -/
private theorem l64Lo {wh zl q p1e ul c1l c2l c2h zz g m1 b a1 a2 a3 a4 a5 a6 lo : Binary64}
    (fwh : Fin64 wh) (fzl : Fin64 zl) (fq : Fin64 q) (fp1e : Fin64 p1e) (ful : Fin64 ul)
    (f1l : Fin64 c1l) (f2l : Fin64 c2l) (f2h : Fin64 c2h) (hwp1 : |val wh| ≤ 1)
    (hzl : |val zl| ≤ 1 / 2 ^ 52) (hqb : |val q| ≤ 1) (hp1eb : |val p1e| ≤ 1) (hulb : |val ul| ≤ 1)
    (b1l : |val c1l| ≤ 1 / 2 ^ 54) (b2l : |val c2l| ≤ 1 / 2 ^ 54) (b2h : |val c2h| ≤ 3 / 4)
    (dzz : zl + zl = zz) (dg : wh + zz = g) (dm1 : wh * g = m1) (db : m1 * q = b)
    (da1 : p1e + ul = a1) (da2 : a1 + c1l = a2) (da3 : c2l * wh = a3) (da4 : c2h * zl = a4)
    (da5 : a3 + a4 = a5) (da6 : a2 + a5 = a6) (dlo : a6 + b = lo) :
    Fin64 lo ∧ |val lo| ≤ 2 ^ 20 ∧ RE (val g) (val wh + (val zl + val zl)) ∧
      RE (val m1) (val wh * val g) ∧ RE (val b) (val m1 * val q) ∧ RE (val a1) (val p1e + val ul) ∧
      RE (val a2) (val a1 + val c1l) ∧ RE (val a3) (val c2l * val wh) ∧
      RE (val a4) (val c2h * val zl) ∧ RE (val a5) (val a3 + val a4) ∧
      RE (val a6) (val a2 + val a5) ∧ RE (val lo) (val a6 + val b) := by
  have hzl1 : |val zl| ≤ 1 := hzl.trans (by norm_num)
  have fzz : Fin64 (zl + zl) := add_fin fzl fzl
    ((abs_add_le _ _).trans (by linarith [show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num]))
  have vzz : val (zl + zl) = val zl + val zl := by
    refine add_exact fzz ?_
    obtain ⟨m, e, hm, hm1, he⟩ := onGrid_val fzl
    refine ⟨m, e + 1, ?_, hm1, by omega⟩
    rw [hm, zpow_add₀ (by norm_num)]; ring
  rw [dzz] at fzz vzz
  have hzzb : |val zz| ≤ 1 := by
    rw [vzz]; have := abs_add_le (val zl) (val zl); linarith only [this, hzl]
  obtain ⟨fg, -, ag⟩ := rn_add fwh fzz hwp1 hzzb (by norm_num)
  have eg := re_of (add_val fg)
  rw [vzz] at eg
  rw [dg] at fg ag eg
  obtain ⟨fm1, -, am1⟩ := rn_mul fwh fg hwp1 ag (by norm_num)
  have em1 := re_of (mul_val fm1)
  rw [dm1] at fm1 am1 em1
  obtain ⟨fb, -, ab⟩ := rn_mul fm1 fq am1 hqb (by norm_num)
  have eb := re_of (mul_val fb)
  rw [db] at fb ab eb
  obtain ⟨fa1, -, aa1⟩ := rn_add fp1e ful hp1eb hulb (by norm_num)
  have ea1 := re_of (add_val fa1)
  rw [da1] at fa1 aa1 ea1
  obtain ⟨fa2, -, aa2⟩ := rn_add fa1 f1l aa1 (b1l.trans (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1))
    (by norm_num)
  have ea2 := re_of (add_val fa2)
  rw [da2] at fa2 aa2 ea2
  obtain ⟨fa3, -, aa3⟩ := rn_mul f2l fwh (b2l.trans (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1))
    hwp1 (by norm_num)
  have ea3 := re_of (mul_val fa3)
  rw [da3] at fa3 aa3 ea3
  obtain ⟨fa4, -, aa4⟩ := rn_mul f2h fzl (b2h.trans (by norm_num : (3 : ℝ) / 4 ≤ 1))
    hzl1 (by norm_num)
  have ea4 := re_of (mul_val fa4)
  rw [da4] at fa4 aa4 ea4
  obtain ⟨fa5, -, aa5⟩ := rn_add fa3 fa4 aa3 aa4 (by norm_num)
  have ea5 := re_of (add_val fa5)
  rw [da5] at fa5 aa5 ea5
  obtain ⟨fa6, -, aa6⟩ := rn_add fa2 fa5 aa2 aa5 (by norm_num)
  have ea6 := re_of (add_val fa6)
  rw [da6] at fa6 aa6 ea6
  obtain ⟨flo, -, alo⟩ := rn_add fa6 fb aa6 ab (by norm_num)
  have elo := re_of (add_val flo)
  rw [dlo] at flo alo elo
  exact ⟨flo, alo.trans (by norm_num), eg, em1, eb, ea1, ea2, ea3, ea4, ea5, ea6, elo⟩

set_option maxRecDepth 8000 in
/-- The low part `tl` of `w·P1`, on named steps. -/
private theorem l64Tl {wh zl lo p1h t1 g2 m2 m3 s3 tl : Binary64} (fwh : Fin64 wh) (fzl : Fin64 zl)
    (flo : Fin64 lo) (fp1h : Fin64 p1h) (ft1 : Fin64 t1) (hwp1 : |val wh| ≤ 1)
    (hzl : |val zl| ≤ 1 / 2 ^ 52) (alo : |val lo| ≤ 2 ^ 20) (hp1b : |val p1h| ≤ 1447 / 1000)
    (ht1b : |val t1| ≤ 1) (dg2 : wh + zl = g2) (dm2 : g2 * lo = m2) (dm3 : zl * p1h = m3)
    (ds3 : m2 + m3 = s3) (dtl : t1 + s3 = tl) :
    Fin64 tl ∧ |val tl| ≤ 2 ^ 30 ∧ val g2 = Model.roundAt fmt (val wh + val zl) ∧
      val m2 = Model.roundAt fmt (val g2 * val lo) ∧ val m3 = Model.roundAt fmt (val zl * val p1h) ∧
      val s3 = Model.roundAt fmt (val m2 + val m3) ∧ val tl = Model.roundAt fmt (val t1 + val s3) := by
  have hzl1 : |val zl| ≤ 1 := hzl.trans (by norm_num)
  obtain ⟨fg2, -, ag2⟩ := rn_add fwh fzl hwp1 hzl1 (by norm_num)
  have vg2 := add_val fg2
  rw [dg2] at fg2 ag2 vg2
  obtain ⟨fm2, -, am2⟩ := rn_mul fg2 flo ag2 alo (by norm_num)
  have vm2 := mul_val fm2
  rw [dm2] at fm2 am2 vm2
  obtain ⟨fm3, -, am3⟩ := rn_mul fzl fp1h hzl1 (hp1b.trans (by norm_num : (1447 : ℝ) / 1000 ≤ 3 / 2))
    (by norm_num)
  have vm3 := mul_val fm3
  rw [dm3] at fm3 am3 vm3
  obtain ⟨fs3, -, as3⟩ := rn_add fm2 fm3 am2 am3 (by norm_num)
  have vs3 := add_val fs3
  rw [ds3] at fs3 as3 vs3
  obtain ⟨ftl, -, atl⟩ := rn_add ft1 fs3 ht1b as3 (by norm_num)
  have vtl := add_val ftl
  rw [dtl] at ftl atl vtl
  exact ⟨ftl, atl.trans (by norm_num), vg2, vm2, vm3, vs3, vtl⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- The body of the kernel on named steps. -/
private theorem l64Core {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {P : Binary64 → Binary64 → Binary64 → Binary64} (hP : L64TP P)
    {z r s0 ll zr zl wh uu ul p1h p1e q zz g m1 b a1 a2 a3 a4 a5 a6 lo th t1 g2 m2 m3 s3 tl h e f
      l : Binary64}
    (fz : Fin64 z) (fr : Fin64 r) (fs0 : Fin64 s0) (fll : Fin64 ll)
    (hz7 : 7 / 10 ≤ val z) (hz15 : val z ≤ 3 / 2) (hr0 : 0 < val r)
    (hnr : ∃ n : ℤ, val r = n / 2 ^ 28)
    (hwb : |val z * val r - 1| ≤ 1 / 256)
    (hsg : ∃ n : ℤ, val s0 = n * 2 ^ (-42 : ℤ)) (hsb : |val s0| ≤ 1100)
    (hll : |val ll| ≤ 1 / 2 ^ 43)
    (dzr : z * r = zr) (dzl : P z r zr = zl) (dwh : zr - d64 wOne64 = wh)
    (duu : d64 W.wC2h * wh = uu) (dul : P (d64 W.wC2h) wh uu = ul)
    (dp1h : d64 W.wC1h + uu = p1h) (dp1e : (d64 W.wC1h - p1h) + uu = p1e)
    (dq : l64Q W wh = q)
    (dzz : zl + zl = zz) (dg : wh + zz = g) (dm1 : wh * g = m1) (db : m1 * q = b)
    (da1 : p1e + ul = a1) (da2 : a1 + d64 W.wC1l = a2) (da3 : d64 W.wC2l * wh = a3)
    (da4 : d64 W.wC2h * zl = a4) (da5 : a3 + a4 = a5) (da6 : a2 + a5 = a6) (dlo : a6 + b = lo)
    (dth : wh * p1h = th) (dt1 : P wh p1h th = t1) (dg2 : wh + zl = g2)
    (dm2 : g2 * lo = m2) (dm3 : zl * p1h = m3) (ds3 : m2 + m3 = s3) (dtl : t1 + s3 = tl)
    (dh : s0 + th = h) (de : (s0 - h) + th = e) (df : e + tl = f) (dl : f + ll = l) :
    Fin64 h ∧ Fin64 l ∧
      ∃ zl th : ℝ, |zl| ≤ 1 / 2 ^ 52 ∧ (val r = 1 → zl = 0) ∧
        |th| ≤ 29 / 20 * (|val z * val r - 1| + |zl|) + 1 / 2 ^ 200 ∧
        |val h + val l - (val s0 + val ll + Real.logb 2 (val z * val r))| ≤
          25 * |val z * val r - 1| / 2 ^ 69 + |zl| / 2 ^ 48 + |val s0 + th| / 2 ^ 104 +
            |val ll| / 2 ^ 52 + 1 / 2 ^ 188 ∧
        |val l| ≤ |val s0 + th| / 2 ^ 52 + |val z * val r - 1| / 2 ^ 14 +
          7 * |zl| + 2 * |val ll| + 1 / 2 ^ 180 ∧
        (val z * val r = 1 → val h = val s0 ∧ val l = val ll) := by
  obtain ⟨hc1h0, hc1h, hc1l, hc2h0, hc2h, hc2l, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d1h, d1l⟩, d2h⟩, d2l⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩ := hdec
  obtain ⟨f1h, v1h⟩ := of_decodes d1h
  obtain ⟨f1l, v1l⟩ := of_decodes d1l
  obtain ⟨f2h, v2h⟩ := of_decodes d2h
  obtain ⟨f2l, v2l⟩ := of_decodes d2l
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  obtain ⟨f6, v6⟩ := of_decodes d6
  obtain ⟨f7, v7⟩ := of_decodes d7
  obtain ⟨f8, v8⟩ := of_decodes d8
  obtain ⟨f9, v9⟩ := of_decodes d9
  have r1h0 : (1 : ℝ) ≤ c1h := by exact_mod_cast hc1h0
  have r1h : (c1h : ℝ) ≤ 1443 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1h; push_cast at this; exact this
  have r1l := cast_abs_le' hc1l
  have r2h0 : (1 / 2 : ℝ) ≤ |(c2h : ℝ)| := by
    have := (Rat.cast_le (K := ℝ)).2 hc2h0; push_cast at this; exact this
  have r2h := cast_abs_le' hc2h
  have r2l := cast_abs_le' hc2l
  have r3 := cast_abs_le' hc3
  have r4 := cast_abs_le' hc4
  have r5 := cast_abs_le' hc5
  have r6 := cast_abs_le' hc6
  have r7 := cast_abs_le' hc7
  have r8 := cast_abs_le' hc8
  have r9 := cast_abs_le' hc9
  push_cast at r1l r2l r3 r4 r5 r6 r7 r8 r9 r2h
  have b1h : |val (d64 W.wC1h)| ≤ 1443 / 1000 := by
    rw [v1h, abs_of_pos (by linarith)]; exact r1h
  have b1l : |val (d64 W.wC1l)| ≤ 1 / 2 ^ 54 := by rw [v1l]; exact r1l
  have b2h : |val (d64 W.wC2h)| ≤ 3 / 4 := by rw [v2h]; exact r2h
  have b2l : |val (d64 W.wC2l)| ≤ 1 / 2 ^ 54 := by rw [v2l]; exact r2l
  have hη := η_le
  -- `zr + zl = z·R`
  obtain ⟨nr, hnr⟩ := hnr
  have hzr2 : |val z * val r| ≤ 2 := by
    have h := abs_le_of_sub hwb; rw [abs_one] at h; linarith only [h]
  have hr28 : 1 / 2 ^ 60 ≤ |val r| := by
    rw [abs_of_pos hr0, hnr]
    have : (0 : ℝ) < nr := by
      have := hr0; rw [hnr] at this
      exact (div_pos_iff_of_pos_right (by norm_num)).1 this
    have h1 : (1 : ℝ) ≤ nr := by
      have : (0 : ℤ) < nr := by exact_mod_cast this
      exact_mod_cast this
    rw [le_div_iff₀ (by norm_num)]
    linarith only [h1]
  have hz8 : |val z| ≤ 8 := by rw [abs_of_pos (by linarith only [hz7])]; linarith only [hz15]
  have hr8 : |val r| ≤ 8 := by
    have h1 := mul_le_mul_of_nonneg_left hz7 hr0.le
    have h2 := le_abs_self (val z * val r)
    rw [abs_of_pos hr0]; linarith only [h1, h2, hzr2]
  obtain ⟨fzr, fzl, vzl⟩ := hP fz fr hz8 hr8 (hzr2.trans (by norm_num))
    (Or.inr ⟨by rw [abs_of_pos (by linarith)]; linarith, hr28⟩)
  have vzr := mul_val fzr
  rw [dzr] at fzr fzl vzl vzr
  rw [dzl] at fzl vzl
  have ezr := re_of vzr
  have hzl : |val zl| ≤ 1 / 2 ^ 52 := by
    rw [vzl, abs_sub_comm]
    have h1 : |val z * val r| ≤ 257 / 256 := by
      have h := abs_le_of_sub hwb; rw [abs_one] at h; linarith only [h]
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ezr, this]
  -- `wh = zr - 1`
  obtain ⟨fone, vone⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at vone
  have hzrb : |val zr - 1| ≤ 1 / 256 + 1 / 2 ^ 52 := by
    have e : val zr - 1 = (val z * val r - 1) - val zl := by rw [vzl]; ring
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  obtain ⟨fwh, vwh, hwh0⟩ := l64_sub1 fzr fone vone (by linarith [(abs_le.1 hzrb).1])
    (by linarith [(abs_le.1 hzrb).2])
  rw [dwh] at fwh vwh
  rw [← vwh] at hwh0
  have hw : val wh + val zl = val z * val r - 1 := by rw [vwh, vzl]; ring
  have hwhb : |val wh| ≤ 1 / 255 := by rw [vwh]; linarith only [hzrb]
  have hwh60 : val wh = 0 ∨ 1 / 2 ^ 60 ≤ |val wh| := by
    rcases hwh0 with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans (by norm_num) h)
  have hwp1 : |val wh| ≤ 1 := hwhb.trans (by norm_num)
  have hzl1 : |val zl| ≤ 1 := hzl.trans (by norm_num)
  -- `uu + ul = C2h·wh`
  obtain ⟨fuu, ful, vul⟩ := hP f2h fwh (b2h.trans (by norm_num)) (hwp1.trans (by norm_num)) (by
      rw [abs_mul]
      exact (mul_le_mul b2h hwp1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
    (by
      rcases hwh60 with h | h
      · left; rw [h, mul_zero]
      · right; rw [v2h]; exact ⟨le_trans (by norm_num) r2h0, h⟩)
  have euu := re_of (mul_val fuu)
  rw [duu] at fuu ful vul euu
  rw [dul] at ful vul
  have hul : val uu + val ul = val (d64 W.wC2h) * val wh := by rw [vul]; ring
  have hCW : |val (d64 W.wC2h) * val wh| ≤ 3 / 4 * (1 / 255) := pm b2h hwhb
  obtain ⟨euu', buu⟩ := fk_err euu hCW
  have huub : |val uu| ≤ 3 / 1000 := by linarith only [buu]
  have hulb : |val ul| ≤ 1 := by
    rw [show val ul = -(val uu - val (d64 W.wC2h) * val wh) by linarith only [hul], abs_neg]
    linarith only [euu']
  -- `p1h + p1e = C1h + uu`
  have fp1h : Fin64 (d64 W.wC1h + uu) := add_fin f1h fuu
    ((abs_add_le _ _).trans (by linarith [show (2 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num]))
  have fd : Fin64 (d64 W.wC1h - (d64 W.wC1h + uu)) := sub_fin f1h fp1h (by
    have e := re_of (add_val fp1h)
    have h1 := abs_sub (val (d64 W.wC1h)) (val (d64 W.wC1h + uu))
    have h2 := abs_le_of_sub e
    have h3 := fk_abs_add b1h huub
    linarith only [h1, h2, h3, b1h, show (4 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have hc1pos : (0 : ℝ) < val (d64 W.wC1h) := by rw [v1h]; linarith only [r1h0]
  have vd := fk_f2s fp1h f1h fd (by rw [abs_of_pos hc1pos, v1h]; linarith only [huub, r1h0])
    (Or.inr (by rw [abs_of_pos hc1pos, v1h]; linarith only [r1h0]))
  have vp1h := add_val fp1h
  have hgp1e : OnGrid (val (d64 W.wC1h - (d64 W.wC1h + uu)) + val uu) := by
    rw [vd, vp1h, show val (d64 W.wC1h) - Model.roundAt fmt (val (d64 W.wC1h) + val uu) + val uu =
      val (d64 W.wC1h) + val uu - Model.roundAt fmt (val (d64 W.wC1h) + val uu) by ring]
    exact add_err_onGrid (onGrid_val f1h) (onGrid_val fuu)
  rw [dp1h] at fp1h fd vd vp1h hgp1e
  have ep1 := re_of vp1h
  have hp : |val (d64 W.wC1h) + val uu| ≤ 1443 / 1000 + 3 / 1000 := fk_abs_add b1h huub
  obtain ⟨ep1', bp1⟩ := fk_err ep1 hp
  have hp1b : |val p1h| ≤ 1447 / 1000 ∧ 1 / 2 ≤ |val p1h| := by
    refine ⟨by linarith only [bp1], ?_⟩
    have h1 := abs_sub_abs_le_abs_sub (val (d64 W.wC1h) + val uu) (val p1h)
    rw [abs_sub_comm] at h1
    have h2 := abs_sub_abs_le_abs_sub (val (d64 W.wC1h)) (-val uu)
    rw [sub_neg_eq_add, abs_neg, abs_of_pos hc1pos] at h2
    rw [v1h] at h2 h1 ep1'
    linarith only [h1, h2, ep1', huub, r1h0]
  have fp1e : Fin64 ((d64 W.wC1h - p1h) + uu) := add_fin fd fuu (by
    rw [vd]; refine (abs_add_le _ _).trans ?_
    have h1 := abs_sub (val (d64 W.wC1h)) (val p1h)
    linarith only [h1, b1h, hp1b.1, huub, show (4 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vp1e : val ((d64 W.wC1h - p1h) + uu) = val (d64 W.wC1h) + val uu - val p1h := by
    rw [add_exact fp1e hgp1e, vd]; ring
  rw [dp1e] at fp1e vp1e
  have hp1 : val p1h + val p1e = val (d64 W.wC1h) + val uu := by rw [vp1e]; ring
  have hp1eb : |val p1e| ≤ 1 := by
    rw [show val p1e = -(val p1h - (val (d64 W.wC1h) + val uu)) by rw [vp1e]; ring, abs_neg]
    linarith only [ep1']
  -- `q`
  obtain ⟨fq, eq⟩ := l64_horner fwh hwhb f3 f4 f5 f6 f7 f8 f9 (by rw [v3]; exact r3)
    (by rw [v4]; exact r4) (by rw [v5]; exact r5) (by rw [v6]; exact r6) (by rw [v7]; exact r7)
    (by rw [v8]; exact r8) (by rw [v9]; exact r9)
  change Fin64 (l64Q W wh) at fq
  change |val (l64Q W wh) - _| ≤ _ at eq
  rw [dq] at fq eq
  rw [v3, v4, v5, v6, v7, v8, v9] at eq
  have hCs : ∀ c ∈ [(c3 : ℝ), c4, c5, c6, c7, c8, c9], |c| ≤ 1 / 2 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h <;> rw [h]
    exacts [r3, r4, r5, r6, r7, r8, r9]
  have hqb : |val q| ≤ 1 := by
    have h1 := hornR_le (hwhb.trans (by norm_num)) _ hCs
    have h2 := abs_le_of_sub eq; linarith only [h1, h2]
  -- `lo`
  obtain ⟨flo, alo, eg, em1, eb, ea1, ea2, ea3, ea4, ea5, ea6, elo⟩ := l64Lo fwh fzl fq fp1e ful f1l
    f2l f2h hwp1 hzl hqb hp1eb hulb b1l b2l b2h dzz dg dm1 db da1 da2 da3 da4 da5 da6 dlo
  -- `th + t1 = wh·p1h`
  obtain ⟨fth, ft1, vt1⟩ := hP fwh fp1h (hwp1.trans (by norm_num)) (hp1b.1.trans (by norm_num)) (by
      rw [abs_mul]
      exact (mul_le_mul hwp1 hp1b.1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
    (by
      rcases hwh60 with h | h
      · left; rw [h, zero_mul]
      · right; exact ⟨h, le_trans (by norm_num) hp1b.2⟩)
  have vth := mul_val fth
  rw [dth] at fth ft1 vt1 vth
  rw [dt1] at ft1 vt1
  have eth := re_of vth
  have hwp : |val wh * val p1h| ≤ 1 / 255 * (1447 / 1000) := pm hwhb hp1b.1
  obtain ⟨eth', bth⟩ := fk_err eth hwp
  have hthb : |val th| ≤ 1 := by linarith only [bth]
  have hth60 : val th = 0 ∨ 1 / 2 ^ 60 ≤ |val th| := by
    rcases hwh0 with h | h
    · left; rw [vth, h, zero_mul, roundAt_of_onGrid onGrid_zero]
    · right
      have hp : 1 / 2 ^ 53 * (1 / 2) ≤ |val wh * val p1h| := by
        rw [abs_mul]; exact mul_le_mul h hp1b.2 (by norm_num) (abs_nonneg _)
      have h1 := abs_sub_abs_le_abs_sub (val wh * val p1h) (val th)
      rw [abs_sub_comm (val wh * val p1h)] at h1
      linarith only [hp, h1, eth']
  have ht1b : |val t1| ≤ 1 := by rw [vt1, abs_sub_comm]; linarith only [eth']
  -- `tl`
  obtain ⟨ftl, atl, vg2, vm2, vm3, vs3, vtl⟩ := l64Tl fwh fzl flo fp1h ft1 hwp1 hzl alo hp1b.1 ht1b
    dg2 dm2 dm3 ds3 dtl
  -- `h + e = s0 + th`
  obtain ⟨fh, fe, vhe⟩ := l64_f2s fs0 fth hsg hsb hthb (hth60.imp_right (le_trans (by norm_num)))
  have vh := add_val fh
  rw [dh] at fh fe vhe vh
  rw [de] at fe vhe
  have eh := re_of vh
  have hst : |val s0 + val th| ≤ 1101 := (abs_add_le _ _).trans (by linarith)
  obtain ⟨eh', -⟩ := fk_err eh hst
  have heb : |val e| ≤ 1 := by
    rw [show val e = -(val h - (val s0 + val th)) by linarith only [vhe], abs_neg]
    linarith only [eh']
  obtain ⟨ff, -, af⟩ := rn_add fe ftl heb atl (by norm_num)
  have vf := add_val ff
  rw [df] at ff af vf
  obtain ⟨fl, -, -⟩ := rn_add ff fll af (hll.trans (by norm_num : (1 : ℝ) / 2 ^ 43 ≤ 1))
    (by norm_num)
  have vl := add_val fl
  rw [dl] at fl vl
  refine ⟨fh, fl, val zl, val th, hzl, ?_, ?_, ?_⟩
  · -- `R = 1`: `z·R` is exact
    intro hr1
    rw [vzl, vzr, hr1, mul_one, roundAt_of_onGrid (onGrid_val fz), sub_self]
  · have hwhW : |val wh| ≤ |val z * val r - 1| + |val zl| := by
      rw [← hw]; have := abs_sub (val wh + val zl) (val zl)
      rwa [show val wh + val zl - val zl = val wh by ring] at this
    have hwp' : |val wh * val p1h| ≤ |val wh| * (1447 / 1000) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp1b.1 (abs_nonneg _)
    obtain ⟨-, b⟩ := fk_err eth hwp'
    have h0 := abs_nonneg (val wh)
    linarith only [hwhW, b, h0]
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · -- `z·R = 1`: every rounding is exact
    intro h1
    have g0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
    have vzr1 : val zr = 1 := by rw [vzr, h1]; exact roundAt_of_onGrid (by simpa using onGrid_int 1 (by norm_num))
    have vzl0 : val zl = 0 := by rw [vzl, h1, vzr1, sub_self]
    have vwh0 : val wh = 0 := by rw [vwh, vzr1, sub_self]
    have vth0 : val th = 0 := by rw [vth, vwh0, zero_mul, g0]
    have vh0 : val h = val s0 := by rw [vh, vth0, add_zero, roundAt_of_onGrid (onGrid_val fs0)]
    have ve0 : val e = 0 := by linarith only [vhe, vh0, vth0]
    have vg20 : val g2 = 0 := by rw [vg2, vwh0, vzl0, add_zero, g0]
    have vm20 : val m2 = 0 := by rw [vm2, vg20, zero_mul, g0]
    have vm30 : val m3 = 0 := by rw [vm3, vzl0, zero_mul, g0]
    have vs30 : val s3 = 0 := by rw [vs3, vm20, vm30, add_zero, g0]
    have vt10 : val t1 = 0 := by rw [vt1, vwh0, vth0, zero_mul, sub_zero]
    have vtl0 : val tl = 0 := by rw [vtl, vt10, vs30, add_zero, g0]
    have vf0 : val f = 0 := by rw [vf, ve0, vtl0, add_zero, g0]
    exact ⟨vh0, by rw [vl, vf0, zero_add, roundAt_of_onGrid (onGrid_val fll)]⟩
  all_goals
    have hA := l64Approx (cs := [c1h + c1l, c2h + c2l, c3, c4, c5, c6, c7, c8, c9]) rfl hI.poly
      (w := val wh + val zl) (by rw [hw]; exact hwb)
    simp only [List.map_cons, List.map_nil, Rat.cast_add] at hA
    rw [show 1 + (val wh + val zl) = val z * val r by rw [hw]; ring] at hA
    rw [v2h] at euu hul ea4
    rw [v1h] at ep1 hp1
    rw [v1l] at ea2
    rw [v2l] at ea3
    obtain ⟨E1, E2, -⟩ := l64_err_real (k := val s0) (lh := 0) (lam := val ll)
      (by rw [hw]; exact hwb) hzl hwhb (by rw [abs_of_pos (by linarith)]; exact r1h) r1l r2h r2l
      hCs euu hul ep1 hp1 eq eg em1 eb ea1 ea2 ea3 ea4 ea5 ea6 elo eth vt1 (re_of vg2)
      (re_of vm2) (re_of vm3) (re_of vs3) (re_of vtl) vhe eh (re_of vf) (re_of vl) (by ring) hA
    rw [hw] at E1 E2
    simp only [zero_add, sub_self, abs_zero] at E1
  · linarith only [E1]
  · linarith only [E2]

/-- **The body of the kernel**, on real numbers. -/
private theorem l64Body_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {P : Binary64 → Binary64 → Binary64 → Binary64} (hP : L64TP P)
    {z r s0 ll : Binary64} (fz : Fin64 z) (fr : Fin64 r) (fs0 : Fin64 s0) (fll : Fin64 ll)
    (hz7 : 7 / 10 ≤ val z) (hz15 : val z ≤ 3 / 2) (hr0 : 0 < val r) (hnr : ∃ n : ℤ, val r = n / 2 ^ 28)
    (hwb : |val z * val r - 1| ≤ 1 / 256)
    (hsg : ∃ n : ℤ, val s0 = n * 2 ^ (-42 : ℤ)) (hsb : |val s0| ≤ 1100)
    (hll : |val ll| ≤ 1 / 2 ^ 43) :
    Fin64 (l64BodyP P W z r s0 ll).1 ∧ Fin64 (l64BodyP P W z r s0 ll).2 ∧
      ∃ zl th : ℝ, |zl| ≤ 1 / 2 ^ 52 ∧ (val r = 1 → zl = 0) ∧
        |th| ≤ 29 / 20 * (|val z * val r - 1| + |zl|) + 1 / 2 ^ 200 ∧
        |val (l64BodyP P W z r s0 ll).1 + val (l64BodyP P W z r s0 ll).2 -
            (val s0 + val ll + Real.logb 2 (val z * val r))| ≤
          25 * |val z * val r - 1| / 2 ^ 69 + |zl| / 2 ^ 48 + |val s0 + th| / 2 ^ 104 +
            |val ll| / 2 ^ 52 + 1 / 2 ^ 188 ∧
        |val (l64BodyP P W z r s0 ll).2| ≤ |val s0 + th| / 2 ^ 52 + |val z * val r - 1| / 2 ^ 14 +
          7 * |zl| + 2 * |val ll| + 1 / 2 ^ 180 ∧
        (val z * val r = 1 →
          val (l64BodyP P W z r s0 ll).1 = val s0 ∧ val (l64BodyP P W z r s0 ll).2 = val ll) := by
  exact l64Core hI hP fz fr fs0 fll hz7 hz15 hr0 hnr hwb hsg hsb hll rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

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

/-- The body with any exact product error `P` keeps `L64BodyOK`. -/
theorem l64BodyP_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {P : Binary64 → Binary64 → Binary64 → Binary64} (hP : L64TP P) :
    L64BodyOK (l64BodyP P W) (25 / 2 ^ 69) (1 / 2 ^ 14) := by
  intro z r s0 ll fz fr fs0 fll hz7 hz15 hr0 hnr hwb hsg hsb hll
  obtain ⟨g1, g2, zl, th, a, b, c, E1, E2, d⟩ :=
    l64Body_spec hI hP fz fr fs0 fll hz7 hz15 hr0 hnr hwb hsg hsb hll
  refine ⟨g1, g2, zl, th, a, b, c, ?_, ?_, fun hz hr => d (by rw [hz, hr, mul_one])⟩
  · linarith only [E1]
  · linarith only [E2]

theorem l64Body_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) :
    L64BodyOK (l64Body W) (25 / 2 ^ 69) (1 / 2 ^ 14) := by
  unfold l64Body; exact l64BodyP_ok (P := fun a b p => ExecFloat.Binary.fma a b (-p)) hI l64_fmaTP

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
