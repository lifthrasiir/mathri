/-
The body of the binary64 `log2` program of every rounding mode: `log2_p0`'s
(`Mathri.Log2.l64pBody`) with every operation in the mode `m` (`l2mBody`).

    zr = z·R,  zl = fma(z, R, -zr),  wh = zr - 1          w = wh + zl = z·R - 1, exactly
    th = wh·C1h,  t1 = fma(wh, C1h, -th)                 th + t1 = wh·C1h, exactly
    q  = Estrin's scheme,  lo = fma(wh, C1l, zl·C1h) + (wh·(wh + (zl + zl)))·q
    h  = s0 + th,  e = (s0 - h) + th                     s0 - h exact, e rounded
    l  = ((e + t1) + lo) + Ll

The two TwoProds are exact in any mode (`Mathri.F64.twoProdM`), and so is `wh` (Sterbenz); the
first step of Fast2Sum is exact as `|th| ≤ |s0|` or `s0 = 0` (`Mathri.F64.f2s_first_onGrid`), but
`e` is now rounded. `l2mBody_ok`: `h + l` is within `9·2^-58·|w| + …` of `s0 + Ll + log2(z·R)`
(`Mathri.Log2.l2m_err`), the obligation `L2mBodyOK` of the kernel (`Mathri.Log2.l2mKer_spec`).
-/
module

public import Mathri.Log2.F64.P0.Kernel
public import Mathri.IR.Mode64
import Mathri.Log2.F64.AnyMode.Err
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The body in the mode `m`: `(h, l)`. -/
noncomputable def l2mBody (m : Mode) (W : L64Words) (z r s0 ll : Binary64) : Binary64 × Binary64 :=
  let zr := ExecFloat.Binary.mul z r m
  let zl := ExecFloat.Binary.fma z r (-zr) m
  let wh := ExecFloat.Binary.sub zr (d64 wOne64) m
  let th := ExecFloat.Binary.mul wh (d64 W.wC1h) m
  let t1 := ExecFloat.Binary.fma wh (d64 W.wC1h) (-th) m
  let w2 := ExecFloat.Binary.mul wh wh m
  let q := ExecFloat.Binary.fma w2
    (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma wh (d64 W.wC7) (d64 W.wC6) m)
      (ExecFloat.Binary.fma wh (d64 W.wC5) (d64 W.wC4) m) m)
    (ExecFloat.Binary.fma wh (d64 W.wC3) (d64 W.wC2h) m) m
  let lo := ExecFloat.Binary.add
    (ExecFloat.Binary.fma wh (d64 W.wC1l) (ExecFloat.Binary.mul zl (d64 W.wC1h) m) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.mul wh
      (ExecFloat.Binary.add wh (ExecFloat.Binary.add zl zl m) m) m) q m) m
  let h := ExecFloat.Binary.add s0 th m
  let e := ExecFloat.Binary.add (ExecFloat.Binary.sub s0 h m) th m
  (h, ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.add e t1 m) lo m) ll m)

/-- What the kernel's proof needs of a body in any mode: `L64BodyOK` with `s0 = 0` or
`|s0| ≥ 0.006`, and the larger terms of the rounding in a mode. -/
def L2mBodyOK (body : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64)
    (c L : ℝ) : Prop :=
  ∀ {z r s0 ll : Binary64}, Fin64 z → Fin64 r → Fin64 s0 → Fin64 ll → 7 / 10 ≤ val z →
    val z ≤ 3 / 2 → 0 < val r → (∃ n : ℤ, val r = n / 2 ^ 28) → |val z * val r - 1| ≤ 1 / 256 →
    (∃ n : ℤ, val s0 = n * 2 ^ (-42 : ℤ)) → |val s0| ≤ 1100 → |val ll| ≤ 1 / 2 ^ 43 →
    (val s0 = 0 ∨ 6 / 1000 ≤ |val s0|) →
    Fin64 (body z r s0 ll).1 ∧ Fin64 (body z r s0 ll).2 ∧
      ∃ zl th : ℝ, |zl| ≤ 1 / 2 ^ 51 ∧ (val r = 1 → zl = 0) ∧
        |th| ≤ 29 / 20 * (|val z * val r - 1| + |zl|) + 1 / 2 ^ 199 ∧
        |val (body z r s0 ll).1 + val (body z r s0 ll).2 -
            (val s0 + val ll + Real.logb 2 (val z * val r))| ≤
          c * |val z * val r - 1| + |zl| / 2 ^ 47 + |val s0 + th| / 2 ^ 101 +
            |val ll| / 2 ^ 51 + 1 / 2 ^ 185 ∧
        |val (body z r s0 ll).2| ≤ |val s0 + th| / 2 ^ 51 + L * |val z * val r - 1| +
          7 * |zl| + 2 * |val ll| + 1 / 2 ^ 180 ∧
        (val z = 1 → val r = 1 →
          val (body z r s0 ll).1 = val s0 ∧ val (body z r s0 ll).2 = val ll)

/-- The error of a rounding in any mode as `RD`. -/
private theorem rdM {x z : ℝ} (h : |x - z| ≤ 2 * u * |z| + 2 * η) : RD x z := by
  have := η_le; rw [u_eq] at h; unfold RD; linarith

/-- A rounding in the mode `m` as `RD`. -/
private theorem rd_of (m : Mode) {x X : ℝ} (h : x = Model.roundAt fmt X m) : RD x X := by
  rw [h]; exact rdM (roundAtM_err m X)

/-- Sterbenz near `1` in any mode: `v - 1` is exact, and nonzero only from `2^-53` up. -/
private theorem l2m_sub1 (m : Mode) {v one : Binary64} (fv : Fin64 v) (fone : Fin64 one)
    (vone : val one = 1) (h1 : 1 / 2 ≤ val v) (h2 : val v ≤ 2) :
    Fin64 (ExecFloat.Binary.sub v one m) ∧ val (ExecFloat.Binary.sub v one m) = val v - 1 ∧
      (val v - 1 = 0 ∨ 1 / 2 ^ 53 ≤ |val v - 1|) := by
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
  have hv1 : |val v - val one| ≤ 2 ^ (1023 : ℤ) := by
    rw [vone]
    have : |val v - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
    exact this.trans (by norm_num)
  obtain ⟨hf, hv⟩ := subM_exact m fv fone hv1
    (by rw [vone, hd]; exact onGrid_of_int_le _ _ hnb (by norm_num))
  refine ⟨hf, by rw [hv, vone], ?_⟩
  rcases eq_or_ne (n - 2 ^ 53) 0 with h0 | h0
  · left; rw [hd, h0]; simp
  · right
    rw [hd, abs_mul, abs_of_pos (two_zpow_pos _), ← Int.cast_abs]
    have : (1 : ℝ) ≤ ((|n - 2 ^ 53| : ℤ) : ℝ) := by
      have := Int.one_le_abs h0; exact_mod_cast this
    have e : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [e]
    calc (1 : ℝ) / 2 ^ 53 = 1 * (1 / 2 ^ 53) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by norm_num)

/-- The first step of Fast2Sum on `s0` and `th`, then `e`, in any mode. -/
private theorem l2m_f2s (m : Mode) {s t : Binary64} (fs : Fin64 s) (ft : Fin64 t)
    (hsb : |val s| ≤ 1100) (htb : |val t| ≤ 1)
    (hts : val s = 0 ∨ (|val t| ≤ |val s| ∧ 6 / 1000 ≤ |val s|)) :
    Fin64 (ExecFloat.Binary.add s t m) ∧
      val (ExecFloat.Binary.add s t m) = Model.roundAt fmt (val s + val t) m ∧
      Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.sub s (ExecFloat.Binary.add s t m) m) t m) ∧
      val (ExecFloat.Binary.add (ExecFloat.Binary.sub s (ExecFloat.Binary.add s t m) m) t m) =
        Model.roundAt fmt (val s + val t - val (ExecFloat.Binary.add s t m)) m := by
  have hbig : (2202 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hst : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  obtain ⟨fh, vh⟩ := addM_spec m fs ft (hst.trans (by linarith only [hbig]))
  set h := ExecFloat.Binary.add s t m
  have hhb : |val h| ≤ 1102 := by
    have he := roundAtM_err m (val s + val t)
    rw [← vh] at he
    have := abs_le_of_sub he
    have : 2 * u * |val s + val t| + 2 * η ≤ 1 := by
      have := η_le; rw [u_eq]; nlinarith [abs_nonneg (val s + val t)]
    linarith
  have hg : OnGrid (val s - val h) := by
    rcases hts with h0 | hts
    · rw [h0, zero_sub]; exact onGrid_neg (onGrid_val fh)
    · rw [vh]
      refine f2s_first_onGrid m (onGrid_val fs) (onGrid_val ft) hts.1 ?_
      exact le_trans (by norm_num) hts.2
  obtain ⟨fd, vd⟩ := subM_exact m fs fh (by
    have := abs_sub (val s) (val h); linarith only [this, hsb, hhb, hbig]) hg
  obtain ⟨fe, ve⟩ := addM_spec m fd ft (by
    rw [vd]; have := abs_add_le (val s - val h) (val t); have := abs_sub (val s) (val h)
    linarith only [this, ‹|val s - val h + val t| ≤ |val s - val h| + |val t|›, hsb, hhb, htb,
      hbig])
  refine ⟨fh, vh, fe, ?_⟩
  rw [ve, vd]; ring_nf

/-- An operation whose exact result is `0` gives `0` in any mode. -/
private theorem addM0 (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : val a + val b = 0) : val (ExecFloat.Binary.add a b m) = 0 := by
  obtain ⟨-, v⟩ := addM_exact m fa fb (by rw [h, abs_zero]; positivity) (by rw [h]; exact onGrid_zero)
  rw [v, h]

private theorem mulM0 (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : val a * val b = 0) : val (ExecFloat.Binary.mul a b m) = 0 := by
  obtain ⟨-, v⟩ := mulM_exact m fa fb (by rw [h, abs_zero]; positivity) (by rw [h]; exact onGrid_zero)
  rw [v, h]

private theorem fmaM0 (m : Mode) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h : val a * val b + val c = 0) : val (ExecFloat.Binary.fma a b c m) = 0 := by
  obtain ⟨-, v⟩ := fmaM_val m fa fb fc (by rw [h, abs_zero]; positivity)
  rw [v, h]; exact roundAtM_of_onGrid m onGrid_zero

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- The body on named steps. -/
private theorem l2mCore (m : Mode) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    {z r s0 ll : Binary64}
    (fz : Fin64 z) (fr : Fin64 r) (fs0 : Fin64 s0) (fll : Fin64 ll)
    (hz7 : 7 / 10 ≤ val z) (hr0 : 0 < val r) (hnr : ∃ n : ℤ, val r = n / 2 ^ 28)
    (hwb : |val z * val r - 1| ≤ 1 / 256) (hsb : |val s0| ≤ 1100)
    (hll : |val ll| ≤ 1 / 2 ^ 43) (hs6 : val s0 = 0 ∨ 6 / 1000 ≤ |val s0|) :
    Fin64 (l2mBody m W z r s0 ll).1 ∧ Fin64 (l2mBody m W z r s0 ll).2 ∧
      ∃ zl th : ℝ, |zl| ≤ 1 / 2 ^ 51 ∧ (val r = 1 → zl = 0) ∧
        |th| ≤ 29 / 20 * (|val z * val r - 1| + |zl|) + 1 / 2 ^ 199 ∧
        |val (l2mBody m W z r s0 ll).1 + val (l2mBody m W z r s0 ll).2 -
            (val s0 + val ll + Real.logb 2 (val z * val r))| ≤
          9 / 2 ^ 58 * |val z * val r - 1| + |zl| / 2 ^ 47 + |val s0 + th| / 2 ^ 101 +
            |val ll| / 2 ^ 51 + 1 / 2 ^ 185 ∧
        |val (l2mBody m W z r s0 ll).2| ≤ |val s0 + th| / 2 ^ 51 + 1 / 256 * |val z * val r - 1| +
          7 * |zl| + 2 * |val ll| + 1 / 2 ^ 180 ∧
        (val z * val r = 1 →
          val (l2mBody m W z r s0 ll).1 = val s0 ∧ val (l2mBody m W z r s0 ll).2 = val ll) := by
  obtain ⟨hc1h0, hc1h, hc1l, -, hc2h, -, hc3, hc4, hc5, hc6, hc7, -, -⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d1h, d1l⟩, d2h⟩, -⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, -⟩, -⟩ := hdec
  obtain ⟨f1h, v1h⟩ := F64.of_decodes d1h
  obtain ⟨f1l, v1l⟩ := F64.of_decodes d1l
  obtain ⟨f2h, v2h⟩ := F64.of_decodes d2h
  obtain ⟨f3, v3⟩ := F64.of_decodes d3
  obtain ⟨f4, v4⟩ := F64.of_decodes d4
  obtain ⟨f5, v5⟩ := F64.of_decodes d5
  obtain ⟨f6, v6⟩ := F64.of_decodes d6
  obtain ⟨f7, v7⟩ := F64.of_decodes d7
  have r1h0 : (1 : ℝ) ≤ c1h := by exact_mod_cast hc1h0
  have r1h : (c1h : ℝ) ≤ 1443 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1h; push_cast at this; exact this
  have r1l := cast_abs_le' hc1l
  have r2h := cast_abs_le' hc2h
  have r3 := cast_abs_le' hc3
  have r4 := cast_abs_le' hc4
  have r5 := cast_abs_le' hc5
  have r6 := cast_abs_le' hc6
  have r7 := cast_abs_le' hc7
  push_cast at r1l r2h r3 r4 r5 r6 r7
  have b1h : |val (d64 W.wC1h)| ≤ 1443 / 1000 := by
    rw [v1h, abs_of_pos (by linarith)]; exact r1h
  have b1l : |val (d64 W.wC1l)| ≤ 1 / 2 ^ 54 := by rw [v1l]; exact r1l
  have b2h : |val (d64 W.wC2h)| ≤ 3 / 4 := by rw [v2h]; exact r2h
  have b3 : |val (d64 W.wC3)| ≤ 1 / 2 := by rw [v3]; exact r3
  have b4 : |val (d64 W.wC4)| ≤ 1 / 2 := by rw [v4]; exact r4
  have b5 : |val (d64 W.wC5)| ≤ 1 / 2 := by rw [v5]; exact r5
  have b6 : |val (d64 W.wC6)| ≤ 1 / 2 := by rw [v6]; exact r6
  have b7 : |val (d64 W.wC7)| ≤ 1 / 2 := by rw [v7]; exact r7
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
  obtain ⟨fzr, fzl, vzl⟩ := twoProdM m fz fr (hzr2.trans (by norm_num))
    (Or.inr ⟨by rw [abs_of_pos (by linarith)]; linarith, hr28⟩)
  set zr := ExecFloat.Binary.mul z r m with hzrd
  set zl := ExecFloat.Binary.fma z r (-zr) m with hzld
  have vzr : val zr = Model.roundAt fmt (val z * val r) m :=
    (mulM_spec m fz fr (hzr2.trans (by norm_num))).2
  have ezr := rd_of m vzr
  have hzl : |val zl| ≤ 1 / 2 ^ 51 := by
    rw [vzl, abs_sub_comm]
    have h1 : |val z * val r| ≤ 257 / 256 := by
      have h := abs_le_of_sub hwb; rw [abs_one] at h; linarith only [h]
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ezr, this]
  -- `wh = zr - 1`
  obtain ⟨fone, vone⟩ := F64.of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at vone
  have hzrb : |val zr - 1| ≤ 1 / 256 + 1 / 2 ^ 51 := by
    have e : val zr - 1 = (val z * val r - 1) - val zl := by rw [vzl]; ring
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  obtain ⟨fwh, vwh, hwh0⟩ := l2m_sub1 m fzr fone vone (by linarith [(abs_le.1 hzrb).1])
    (by linarith [(abs_le.1 hzrb).2])
  set wh := ExecFloat.Binary.sub zr (d64 wOne64) m with hwhd
  rw [← vwh] at hwh0
  have hw : val wh + val zl = val z * val r - 1 := by rw [vwh, vzl]; ring
  have hwhb : |val wh| ≤ 1 / 255 := by rw [vwh]; linarith only [hzrb]
  have hwh60 : val wh = 0 ∨ 1 / 2 ^ 60 ≤ |val wh| := by
    rcases hwh0 with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans (by norm_num) h)
  have hwp1 : |val wh| ≤ 1 := hwhb.trans (by norm_num)
  have hzl1 : |val zl| ≤ 1 := hzl.trans (by norm_num)
  -- `th + t1 = wh·C1h`
  obtain ⟨fth, ft1, vt1⟩ := twoProdM m fwh f1h (by
      rw [abs_mul]
      exact (mul_le_mul hwp1 b1h (abs_nonneg _) (by norm_num)).trans (by norm_num))
    (by
      rcases hwh60 with h | h
      · left; rw [h, zero_mul]
      · right; refine ⟨h, ?_⟩; rw [v1h, abs_of_pos (by linarith)]; linarith)
  set th := ExecFloat.Binary.mul wh (d64 W.wC1h) m with hthd
  set t1 := ExecFloat.Binary.fma wh (d64 W.wC1h) (-th) m with ht1d
  have vth : val th = Model.roundAt fmt (val wh * val (d64 W.wC1h)) m :=
    (mulM_spec m fwh f1h (by
      rw [abs_mul]
      exact (mul_le_mul hwp1 b1h (abs_nonneg _) (by norm_num)).trans (by norm_num))).2
  have eth := rd_of m vth
  have hthb : |val th| ≤ 1 := by
    obtain ⟨-, b⟩ := rd_err eth (pm hwhb b1h); linarith only [b]
  -- Estrin's scheme
  obtain ⟨fw2, ew2, aw2⟩ := rm_mul m fwh fwh hwp1 hwp1 (by norm_num)
  obtain ⟨fa1, ea1, aa1⟩ := rm_fma m fwh f3 f2h hwp1 b3 b2h (by norm_num)
  obtain ⟨fa2, ea2, aa2⟩ := rm_fma m fwh f5 f4 hwp1 b5 b4 (by norm_num)
  obtain ⟨fa3, ea3, aa3⟩ := rm_fma m fwh f7 f6 hwp1 b7 b6 (by norm_num)
  obtain ⟨fbq, ebq, abq⟩ := rm_fma m fw2 fa3 fa2 aw2 aa3 aa2 (by norm_num)
  obtain ⟨fq, eq, -⟩ := rm_fma m fw2 fbq fa1 aw2 abq aa1 (by norm_num)
  obtain ⟨hqe, hqb⟩ := l2m_q hwhb b2h b3 b4 b5 b6 b7 (rdM ea1)
    (rdM ea2) (rdM ea3) (rdM ew2)
    (rdM ebq) (rdM eq)
  set q := ExecFloat.Binary.fma (ExecFloat.Binary.mul wh wh m)
    (ExecFloat.Binary.fma (ExecFloat.Binary.mul wh wh m)
      (ExecFloat.Binary.fma wh (d64 W.wC7) (d64 W.wC6) m)
      (ExecFloat.Binary.fma wh (d64 W.wC5) (d64 W.wC4) m) m)
    (ExecFloat.Binary.fma wh (d64 W.wC3) (d64 W.wC2h) m) m with hqd
  -- `lo`
  obtain ⟨fm, em, am⟩ := rm_mul m fzl f1h hzl1 b1h (by norm_num)
  obtain ⟨ff, ef, af⟩ := rm_fma m fwh f1l fm hwp1 b1l am (by norm_num)
  obtain ⟨fg, vg⟩ := addM_exact m fzl fzl
    ((abs_add_le _ _).trans (by linarith [show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num]))
    (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fzl))
  have hgb : |val (ExecFloat.Binary.add zl zl m)| ≤ 1 := by
    rw [vg]; have := abs_add_le (val zl) (val zl); linarith only [this, hzl]
  obtain ⟨fg2, eg2, ag2⟩ := rm_add m fwh fg hwp1 hgb (by norm_num)
  rw [vg] at eg2
  obtain ⟨fm1, em1, am1⟩ := rm_mul m fwh fg2 hwp1 ag2 (by norm_num)
  obtain ⟨fb, eb, ab⟩ := rm_mul m fm1 fq am1 hqb (by norm_num)
  obtain ⟨flo, elo, alo⟩ := rm_add m ff fb af ab (by norm_num)
  obtain ⟨hloe, hlob⟩ := l2m_lo hwhb hqb b1h b1l (rdM em) (rdM ef)
    (rdM eg2) (rdM em1) (rdM eb) (rdM elo)
  -- `h`, `e`
  have hts : val s0 = 0 ∨ (|val th| ≤ |val s0| ∧ 6 / 1000 ≤ |val s0|) := by
    rcases hs6 with h | h
    · exact Or.inl h
    · right
      obtain ⟨-, b⟩ := rd_err eth (pm hwhb b1h)
      exact ⟨by linarith only [b, h], h⟩
  obtain ⟨fh, vh, fe, ve⟩ := l2m_f2s m fs0 fth hsb hthb hts
  have eh := rd_of m vh
  have ee := rd_of m ve
  have heb : |val (ExecFloat.Binary.add (ExecFloat.Binary.sub s0
      (ExecFloat.Binary.add s0 th m) m) th m)| ≤ 1 := by
    obtain ⟨e', -⟩ := rd_err eh ((abs_add_le _ _).trans (add_le_add hsb hthb))
    obtain ⟨-, e2⟩ := rd_err ee (show |val s0 + val th - val (ExecFloat.Binary.add s0 th m)| ≤ 1 / 2 ^ 40 by
      rw [show val s0 + val th - val (ExecFloat.Binary.add s0 th m) =
        -(val (ExecFloat.Binary.add s0 th m) - (val s0 + val th)) by ring, abs_neg]
      linarith only [e'])
    linarith only [e2]
  have ht1b : |val t1| ≤ 1 := by
    rw [vt1, abs_sub_comm]; obtain ⟨e', -⟩ := rd_err eth (pm hwp1 b1h); linarith only [e']
  -- `l`
  obtain ⟨ff1, ef1, af1⟩ := rm_add m fe ft1 heb ht1b (by norm_num)
  obtain ⟨ff2, ef2, af2⟩ := rm_add m ff1 flo af1 alo (by norm_num)
  obtain ⟨fl, el, -⟩ := rm_add m ff2 fll af2 (hll.trans (by norm_num : (1 : ℝ) / 2 ^ 43 ≤ 1))
    (by norm_num)
  refine ⟨fh, fl, val zl, val th, hzl, ?_, ?_⟩
  · -- `R = 1`: `z·R` is exact
    intro hr1
    rw [vzl, vzr, hr1, mul_one, roundAtM_of_onGrid m (onGrid_val fz), sub_self]
  -- the polynomial against `log2`
  have hwr : |val wh + val zl| ≤ 1 / 256 := by rw [hw]; exact hwb
  have hA := l64Approx7 (cs := [c1h + c1l, c2h, c3, c4, c5, c6, c7]) rfl hP hwr
  simp only [List.map_cons, List.map_nil, hornR, Rat.cast_add, mul_zero, add_zero] at hA
  rw [← v1h, ← v1l, ← v2h, ← v3, ← v4, ← v5, ← v6, ← v7] at hA
  have hC : ∀ c ∈ [val (d64 W.wC3), val (d64 W.wC4), val (d64 W.wC5), val (d64 W.wC6),
      val (d64 W.wC7)], |c| ≤ 1 / 2 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h <;> rw [h]
    exacts [b3, b4, b5, b6, b7]
  have hR2 := hornR_le (hwr.trans (by norm_num)) _ hC
  have hRR := hornR_lip (hwhb.trans (by norm_num)) (hwr.trans (by norm_num)) _ hC
  simp only [hornR, mul_zero, add_zero] at hR2 hRR
  rw [show val wh - (val wh + val zl) = -val zl by ring, abs_neg] at hRR
  obtain ⟨E1, E2, E3⟩ := l2m_err hwhb hzl hwr b1h b1l b2h hR2 hRR hqe hloe hlob
    (by rw [vt1]; ring) eth eh ee (rdM ef1) (rdM ef2)
    (rdM el) hA le_rfl
  rw [hw, show 1 + (val z * val r - 1) = val z * val r by ring] at E1
  rw [hw] at E2 E3
  refine ⟨E3, E1, E2, ?_⟩
  -- `z·R = 1`: every rounding is exact
  intro h1
  have g0 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m onGrid_zero
  have vzr1 : val zr = 1 := by
    rw [vzr, h1]; exact roundAtM_of_onGrid m (by simpa using onGrid_int 1 (by norm_num))
  have vzl0 : val zl = 0 := by rw [vzl, h1, vzr1, sub_self]
  have vwh0 : val wh = 0 := by rw [vwh, vzr1, sub_self]
  have vth0 : val th = 0 := by rw [vth, vwh0, zero_mul, g0]
  have vh0 : val (ExecFloat.Binary.add s0 th m) = val s0 := by
    rw [vh, vth0, add_zero, roundAtM_of_onGrid m (onGrid_val fs0)]
  have ve0 : val (ExecFloat.Binary.add (ExecFloat.Binary.sub s0
      (ExecFloat.Binary.add s0 th m) m) th m) = 0 := by
    rw [ve, vh0, vth0, add_zero, sub_self, g0]
  have vt10 : val t1 = 0 := by rw [vt1, vwh0, vth0, zero_mul, sub_zero]
  have vm0 := mulM0 m fzl f1h (by rw [vzl0, zero_mul])
  have vf0 := fmaM0 m fwh f1l fm (by rw [vwh0, vm0]; ring)
  have vg20 := addM0 m fwh fg (by rw [vg, vwh0, vzl0]; ring)
  have vm10 := mulM0 m fwh fg2 (by rw [vwh0, zero_mul])
  have vb0 := mulM0 m fm1 fq (by rw [vm10, zero_mul])
  have vlo0 := addM0 m ff fb (by rw [vf0, vb0, add_zero])
  have vf10 := addM0 m fe ft1 (by rw [ve0, vt10, add_zero])
  have vf20 := addM0 m ff1 flo (by rw [vf10, vlo0, add_zero])
  refine ⟨vh0, ?_⟩
  obtain ⟨-, v⟩ := addM_spec m ff2 fll (by
    rw [vf20, zero_add]; exact (hll.trans (by norm_num)))
  show val (ExecFloat.Binary.add _ ll m) = val ll
  rw [v, vf20, zero_add, roundAtM_of_onGrid m (onGrid_val fll)]

/-- **The body in the mode `m`** meets the kernel's obligation, with `c = 9·2^-58` and
`L = 1/256`. -/
theorem l2mBody_ok (m : Mode) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    L2mBodyOK (l2mBody m W) (9 / 2 ^ 58) (1 / 256) := by
  intro z r s0 ll fz fr fs0 fll hz7 _ hr0 hnr hwb _ hsb hll hs6
  obtain ⟨g1, g2, zl, th, a, b, c, E1, E2, d⟩ :=
    l2mCore m hI hP fz fr fs0 fll hz7 hr0 hnr hwb hsb hll hs6
  exact ⟨g1, g2, zl, th, a, b, c, E1, E2, fun hz hr => d (by rw [hz, hr, mul_one])⟩

end Mathri.Log2
