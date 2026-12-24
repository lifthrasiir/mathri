/-
**The head of `rootn`'s FMA-free mid path** (`Mathri.Rootn.AccMidNF`): the double-double division
of `(Lh, Ll)` by `|n|` with the remainder given (`rt_divN`), and that remainder by `dkP`
(`rem_spec`). `resN_specS` needs `|qh| ≥ 2^-484`: `Lh` is zero at `x = 1` (`ddLog2N_zero`) and
`|Lh| ≥ 2^-60` elsewhere (`abs_logb2_ne_one`).
-/
module

public import Mathri.Log2.F64.Dd.NoFma
public import Mathri.Rootn.F64.CR.AccMidWord
import Mathri.Log2.F64.Dd.NoFma.Spec
import Mathri.Log2.F64.Dd.NoFma.Poly
import Mathri.Log2.F64.Dd.Red
import Mathri.F64.EFT
import Mathri.F64.EndsX
import Mathri.F64.Exact
import Mathri.F64.FmaN

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words l64Tab wAdd w1024 w1076 l2TabOKG DdWords ddLog2N ddLogSeriesN ddLogTailN
  ddQOK ddl_a_spec ddl_polyN ddl_red)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The double-double division of `(Lh, Ll)` by `N`: the two quotient words,
for any remainder `r = RN(Lh - q·N)`. -/
theorem rt_divN {Lh Ll nd : Binary64} (fh : Fin64 Lh) (fl : Fin64 Ll) (fn : Fin64 nd)
    {N : ℝ} (hn : val nd = N) (hN1 : 1 ≤ N) (hN2 : N ≤ 2 ^ 63) (hh : |val Lh| ≤ 2000)
    (hl : |val Ll| ≤ |val Lh| / 2 ^ 52) {r : Binary64} (fr : Fin64 r)
    (vr0 : val r = Model.roundAt fmt (val Lh - val (Lh / nd) * val nd)) :
    let q := Lh / nd
    let l := (r + Ll) / nd
    Fin64 q ∧ Fin64 l ∧ |val q - val Lh / N| ≤ u * |val Lh / N| + η ∧
      |val l| ≤ |val Lh / N| / 2 ^ 50 + 8 * η ∧
      |val q + val l - (val Lh + val Ll) / N| ≤ |val Lh / N| / 2 ^ 103 + 8 * η := by
  intro q l
  obtain ⟨E, hEq⟩ : ∃ E : ℝ, E = η := ⟨_, rfl⟩
  have rerr : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ u * |z| + E := fun z => by
    rw [hEq]; exact roundAt_err z
  have hη0 : (0 : ℝ) < η := two_zpow_pos _
  have hE0 : 0 < E := by rw [hEq]; exact hη0
  have hE1 : E ≤ 1 / 2 ^ 300 := by
    rw [hEq]; unfold η
    refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (-1075 : ℤ) ≤ -300 by norm_num)) ?_
    norm_num
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = u := ⟨_, rfl⟩
  have hu : U = 1 / 2 ^ 53 := by rw [hU]; unfold u; norm_num
  have rerr' : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ U * |z| + E := fun z => by
    rw [hU]; exact rerr z
  rw [← hEq, ← hU]
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 80 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have div1 : ∀ v : ℝ, |v / N| ≤ |v| := fun v => by
    rw [abs_div, abs_of_pos hN0]; exact div_le_self (abs_nonneg v) hN1
  set Z := val Lh / N with hZ
  have hLh : val Lh = Z * N := by rw [hZ]; field_simp
  have hZb : |Z| ≤ 2000 := (div1 _).trans hh
  have hnd0 : val nd ≠ 0 := by rw [hn]; exact hN0.ne'
  have fq : Fin64 q := div_fin fh fn hnd0 (big (by
    rw [hn]; exact hZb.trans (by norm_num)))
  have vq : val q = Model.roundAt fmt Z := by rw [div_val fn fq, hn]
  have eq1 : |val q - Z| ≤ U * |Z| + E := by rw [vq]; exact rerr' Z
  have hqb : |val q| ≤ 4000 := by
    have := abs_sub_abs_le_abs_sub (val q) Z
    have h1 := mul_le_mul_of_nonneg_left hZb (show 0 ≤ U by rw [hu]; positivity)
    have h2 : U * 2000 ≤ 1 := by rw [hu]; norm_num
    linarith only [this, eq1, h1, h2, hE1, hZb]
  have hR : val Lh - val q * val nd = (Z - val q) * N := by rw [hn, hLh]; ring
  have hR1 : |Z - val q| ≤ U * |Z| + E := by rw [abs_sub_comm]; exact eq1
  have vr : val r = Model.roundAt fmt ((Z - val q) * N) := by rw [vr0, hR]
  -- `e2`, the rounding of the remainder, per `N`
  have e2 : |val r / N - (Z - val q)| ≤ U * (U * |Z| + E) + E := by
    have h := rerr' ((Z - val q) * N)
    rw [← vr] at h
    have h' : |val r / N - (Z - val q)| = |val r - (Z - val q) * N| / N := by
      rw [← abs_of_pos hN0, ← abs_div, abs_of_pos hN0]
      congr 1; field_simp
    rw [h', div_le_iff₀ hN0]
    refine h.trans ?_
    rw [abs_mul (Z - val q), abs_of_pos hN0]
    have h1 := mul_le_mul_of_nonneg_right hR1 hN0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ U by rw [hu]; positivity)
    have h3 : E ≤ E * N := le_mul_of_one_le_right hE0.le hN1
    have e : (U * (U * |Z| + E) + E) * N = U * ((U * |Z| + E) * N) + E * N := by ring
    linarith only [h2, h3, e]
  have hLl : |val Ll / N| ≤ |Z| / 2 ^ 52 := by
    have e : |Z| = |val Lh| / N := by rw [hZ, abs_div, abs_of_pos hN0]
    rw [abs_div, abs_of_pos hN0, e, div_le_iff₀ hN0]
    refine hl.trans (le_of_eq ?_)
    field_simp
  set t := (val r + val Ll) / N with ht
  have et : t = val r / N + val Ll / N := by rw [ht, add_div]
  have htb : |t| ≤ 31 / 10 * U * |Z| + 4 * E := by
    have h1 := abs_add_le (val r / N) (val Ll / N)
    rw [← et] at h1
    have h2 := abs_sub_abs_le_abs_sub (val r / N) (Z - val q)
    have h3 : U * (U * |Z| + E) ≤ U * |Z| / 10 + E := by
      have h4 := mul_le_mul_of_nonneg_left (show U * |Z| + E ≤ |Z| / 10 + E by
        have := mul_le_mul_of_nonneg_right (show U ≤ 1 / 10 by rw [hu]; norm_num) (abs_nonneg Z)
        linarith only [this]) (show 0 ≤ U by rw [hu]; positivity)
      have h5 := mul_le_mul_of_nonneg_right (show U ≤ 1 by rw [hu]; norm_num) hE0.le
      linarith only [h4, h5]
    have hu2 : |Z| / 2 ^ 52 = 2 * U * |Z| := by rw [hu]; ring
    have h0 : 0 ≤ U * |Z| := mul_nonneg (by rw [hu]; positivity) (abs_nonneg Z)
    linarith only [h1, h2, h3, e2, hR1, hLl, hu2, h0, hE0]
  have htb1 : |t| ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hZb (show 0 ≤ 4 * U by rw [hu]; positivity)
    have h2 : 4 * U * 2000 ≤ 1 / 2 := by rw [hu]; norm_num
    linarith only [htb, h1, h2, hE1]
  have hrb : |val r + val Ll| ≤ 2 ^ 70 := by
    have e : val r + val Ll = t * N := by rw [ht]; field_simp
    rw [e, abs_mul, abs_of_pos hN0]
    exact (mul_le_mul htb1 hN2 hN0.le (by norm_num)).trans (by norm_num)
  have fs : Fin64 (r + Ll) := add_fin fr fl (big (hrb.trans (by norm_num)))
  have vs : val (r + Ll) = Model.roundAt fmt (val r + val Ll) := add_val fs
  have es : |val (r + Ll) / N - t| ≤ U * |t| + E := by
    have h := rerr' (val r + val Ll)
    rw [← vs] at h
    have h' : |val (r + Ll) / N - t| = |val (r + Ll) - (val r + val Ll)| / N := by
      rw [← abs_of_pos hN0, ← abs_div, abs_of_pos hN0]
      congr 1; rw [ht]; field_simp
    have e : |val r + val Ll| = |t| * N := by
      rw [ht, abs_div, abs_of_pos hN0]; field_simp
    rw [h', div_le_iff₀ hN0]
    refine h.trans ?_
    rw [e]
    have h3 : E ≤ E * N := le_mul_of_one_le_right hE0.le hN1
    have e' : (U * |t| + E) * N = U * (|t| * N) + E * N := by ring
    linarith only [h3, e']
  have hsb : |val (r + Ll) / N| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (r + Ll) / N) t
    have h1 := mul_le_mul_of_nonneg_left htb1 (show 0 ≤ U by rw [hu]; positivity)
    have h2 : U * 1 ≤ 1 / 2 := by rw [hu]; norm_num
    linarith only [this, es, h1, h2, htb1, hE1]
  have fl' : Fin64 l := div_fin fs fn hnd0 (big (by
    rw [hn]; exact hsb.trans (by norm_num)))
  have vl : val l = Model.roundAt fmt (val (r + Ll) / N) := by
    show val ((r + Ll) / nd) = _
    rw [div_val fn fl', hn]
  have el : |val l - val (r + Ll) / N| ≤ U * |val (r + Ll) / N| + E := by
    rw [vl]; exact rerr' _
  have hs : |val (r + Ll) / N| ≤ |t| * (1 + U) + E := by
    have := abs_sub_abs_le_abs_sub (val (r + Ll) / N) t
    have e : |t| * (1 + U) = |t| + U * |t| := by ring
    linarith only [this, es, e]
  have h0 : 0 ≤ U * |Z| := mul_nonneg (by rw [hu]; positivity) (abs_nonneg Z)
  have hut : U * |t| ≤ U * (31 / 10 * U * |Z| + 4 * E) :=
    mul_le_mul_of_nonneg_left htb (by rw [hu]; positivity)
  have hus : U * |val (r + Ll) / N| ≤ U * ((31 / 10 * U * |Z| + 4 * E) * (1 + U) + E) := by
    refine mul_le_mul_of_nonneg_left (hs.trans (add_le_add_left ?_ _)) (by rw [hu]; positivity)
    exact mul_le_mul_of_nonneg_right htb (by rw [hu]; positivity)
  have z0 := abs_nonneg Z
  refine ⟨fq, fl', eq1, ?_, ?_⟩
  · have h1 := abs_sub_abs_le_abs_sub (val l) (val (r + Ll) / N)
    have h2 : (31 / 10 * U * |Z| + 4 * E) * (1 + U) + E ≤ 5 * U * |Z| + 6 * E := by
      have h3 : U * |Z| * U ≤ U * |Z| / 4 := by
        have := mul_le_mul_of_nonneg_left (show U ≤ 1 / 4 by rw [hu]; norm_num) h0
        linarith only [this]
      have h4 := mul_le_mul_of_nonneg_left (show U ≤ 1 / 4 by rw [hu]; norm_num) hE0.le
      have e : (31 / 10 * U * |Z| + 4 * E) * (1 + U) =
          31 / 10 * (U * |Z|) + 31 / 10 * (U * |Z| * U) + 4 * E + 4 * (E * U) := by ring
      linarith only [h3, h4, e, h0, hE0]
    have h5 : U * |val (r + Ll) / N| ≤ U * (5 * U * |Z| + 6 * E + E) := by
      refine hus.trans (mul_le_mul_of_nonneg_left ?_ (by rw [hu]; positivity))
      linarith only [h2, hE0]
    have hs' := hs.trans (add_le_add_left (mul_le_mul_of_nonneg_right htb
      (show 0 ≤ 1 + U by rw [hu]; positivity)) E)
    rw [hu] at h5 hs' h2 el
    linarith only [h1, el, h5, hs', h2, hE0, z0]
  · have e : val q + val l - (val Lh + val Ll) / N =
        (val r / N - (Z - val q)) + (val (r + Ll) / N - t) + (val l - val (r + Ll) / N) := by
      rw [ht, add_div (val Lh), ← hZ, add_div (val r)]; ring
    rw [e]
    have h1 := abs_add_le (val r / N - (Z - val q) + (val (r + Ll) / N - t))
      (val l - val (r + Ll) / N)
    have h2 := abs_add_le (val r / N - (Z - val q)) (val (r + Ll) / N - t)
    have a1 := e2
    have a2 := es.trans (add_le_add_left hut E)
    have a3 := el.trans (add_le_add_left hus E)
    rw [hu] at a1 a2 a3
    linarith only [h1, h2, a1, a2, a3, hE0, z0]

/-! ## `ddLog2N` at `1` -/

private theorem z_mul {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : val a * val b = 0) :
    Fin64 (a * b) ∧ val (a * b) = 0 := by
  have f := mul_fin fa fb (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [mul_val f, h]; exact roundAt_of_onGrid onGrid_zero⟩

private theorem z_add {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : val a = 0)
    (hb : val b = 0) : Fin64 (a + b) ∧ val (a + b) = 0 := by
  have h : val a + val b = 0 := by rw [ha, hb, add_zero]
  have f := add_fin fa fb (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [add_val f, h]; exact roundAt_of_onGrid onGrid_zero⟩

private theorem z_sub {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : val a = 0)
    (hb : val b = 0) : Fin64 (a - b) ∧ val (a - b) = 0 := by
  have h : val a - val b = 0 := by rw [ha, hb, sub_zero]
  have f := sub_fin fa fb (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [sub_val f, h]; exact roundAt_of_onGrid onGrid_zero⟩

/-- **`ddLog2N`'s head is zero** where `log2` is: for `ah = 2^(a - 1024)`, `al = 0`. -/
theorem ddLog2N_zero {L : L64Words} {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {Q : DdWords} (hQ : ddQOK Q = true) {ah a : Binary64} (fah : Fin64 ah)
    (hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val ah) (ha : a = d64 w1024 ∨ a = d64 w1076)
    (hy : Real.logb 2 (val ah) + 1024 - val a = 0) :
    val (ddLog2N L Q ah (d64 0) a).1 = 0 := by
  obtain ⟨fa, A, hA, hA'⟩ := ddl_a_spec ha
  have hah : 0 < val ah := lt_of_lt_of_le (by positivity) hn
  obtain ⟨K, fz, fr, ft, ftl, fc1, fc2, hz1, hz2, -, -, -, hsc, hK, -, -, -, -, -, -, -, -,
    hcases⟩ := ddl_red htab fah hn fa hA hA'
  set kk := (word64 ah + wAdd) >>> 52 with hkk
  set iw := (word64 ah + wAdd) >>> 45 with hiw
  set z := ofW64 (word64 ah - (kk <<< 52) + 0x4000000000000000#64) with hz
  set r := l64Tab L.R iw with hr
  set t := (cvt64F kk - a) + l64Tab L.Lh iw with ht
  set tl := l64Tab L.Ll iw with htl
  set c1 := ofW64 ((0x5ff#64 - (kk >>> 1)) <<< 52) with hc1
  set c2 := ofW64 ((0x5ff#64 + (kk >>> 1) - kk) <<< 52) with hc2
  have hah2 : val ah = (2 : ℝ) ^ (A - 1024) := by
    have h : Real.logb 2 (val ah) = ((A - 1024 : ℤ) : ℝ) := by
      rw [hA] at hy; push_cast; linarith only [hy]
    have h' := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hah
    rw [h, Real.rpow_intCast] at h'
    exact h'.symm
  have hzK : val z = (2 : ℝ) ^ (-K) := by
    rw [← hsc, ← hK, hah2, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
    congr 1; ring
  have hK0 : K = 0 := by
    have h1 : -1 < -K := by
      refine (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ?_
      rw [← hzK]; exact lt_of_lt_of_le (by norm_num) hz1
    have h2 : -K < 1 := by
      refine (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ?_
      rw [← hzK]; exact lt_of_le_of_lt hz2 (by norm_num)
    omega
  have vz : val z = 1 := by rw [hzK, hK0, neg_zero, zpow_zero]
  obtain ⟨-, vr, vt, vtl⟩ : K = 0 ∧ val r = 1 ∧ val t = 0 ∧ val tl = 0 := by
    rcases hcases with h | ⟨-, h, -⟩ | h
    · exact h
    · rw [vz, sub_self, abs_zero] at h; norm_num at h
    · exact absurd hK0 h
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  have f0' : Fin64 (d64 0) := f0
  have v0' : val (d64 0) = 0 := v0.trans (by norm_num)
  obtain ⟨f1, v1⟩ := Mathri.F64.wOne64_spec
  have f1' : Fin64 (d64 wOne64) := f1
  have v1' : val (d64 wOne64) = 1 := v1
  have hzb : (2 : ℝ) ^ (-484 : ℤ) ≤ |val z| ∧ |val z| ≤ 2 ^ (500 : ℤ) := by
    rw [vz, abs_one]; constructor <;> norm_num
  have hrb : (2 : ℝ) ^ (-484 : ℤ) ≤ |val r| ∧ |val r| ≤ 2 ^ (500 : ℤ) := by
    rw [vr, abs_one]; constructor <;> norm_num
  obtain ⟨fzr, fzl0, vzl0⟩ := dkP_spec fz fr hzb.1 hzb.2 hrb.1 hrb.2
    (by rw [vz, vr, mul_one, abs_one]; norm_num)
  have vzr : val (z * r) = 1 := by
    rw [mul_val fzr, vz, vr, mul_one, ← v1']; exact roundAt_of_onGrid (onGrid_val f1')
  have vzl0' : val (dkP z r (z * r)) = 0 := by rw [vzl0, vzr, vz, vr]; ring
  have hwh : val (z * r) - val (d64 wOne64) = 0 := by rw [vzr, v1', sub_self]
  have fwh : Fin64 (z * r - d64 wOne64) := sub_fin fzr f1' (by rw [hwh, abs_zero]; positivity)
  have vwh : val (z * r - d64 wOne64) = 0 := by
    rw [sub_val fwh, hwh]; exact roundAt_of_onGrid onGrid_zero
  obtain ⟨g1, w1⟩ := z_mul f0' fc1 (by rw [v0', zero_mul])
  obtain ⟨g2, w2⟩ := z_mul g1 fc2 (by rw [w1, zero_mul])
  obtain ⟨g3, w3⟩ := z_mul g2 fr (by rw [w2, zero_mul])
  obtain ⟨g4, w4⟩ := z_add g3 fzl0 w3 vzl0'
  obtain ⟨fzh, vzh⟩ := z_add fwh g4 vwh w4
  obtain ⟨g5, w5⟩ := z_sub fzh fwh vzh vwh
  obtain ⟨fzt, vzt⟩ := z_sub g4 g5 w4 w5
  set zh := z * r - d64 wOne64 + (d64 0 * c1 * c2 * r + dkP z r (z * r)) with hzh
  set zt := d64 0 * c1 * c2 * r + dkP z r (z * r) - (zh - (z * r - d64 wOne64)) with hzt
  obtain ⟨fs1, fs2, hs0, hs1, -, -, fq, -⟩ :=
    ddl_polyN hQ fzh (by rw [vzh, abs_zero]; positivity)
  set s := ddLogSeriesN Q zh (ddLogTailN Q zh) with hs
  have hs1b : |val s.1| < 2 ^ (65 : ℤ) := by
    rw [abs_of_nonneg (le_trans (by norm_num) hs0)]
    exact lt_of_le_of_lt hs1 (by norm_num)
  obtain ⟨fph, fpl, vpl, vph⟩ := dkP_zero fzh fs1 (by rw [vzh, abs_zero]; positivity) hs1b
    (Or.inl vzh)
  obtain ⟨g6, w6⟩ := z_mul fzh fs2 (by rw [vzh, zero_mul])
  obtain ⟨g7, w7⟩ := z_add g6 fpl w6 vpl
  have hden : val (d64 wOne64 + zh) = 1 := by
    have fd : Fin64 (d64 wOne64 + zh) := add_fin f1' fzh (by rw [v1', vzh]; norm_num)
    rw [add_val fd, v1', vzh, add_zero, ← v1']; exact roundAt_of_onGrid (onGrid_val f1')
  have fden : Fin64 (d64 wOne64 + zh) := add_fin f1' fzh (by rw [v1', vzh]; norm_num)
  have g8 : Fin64 (zt / (d64 wOne64 + zh)) := div_fin fzt fden (by rw [hden]; norm_num)
    (by rw [vzt, zero_div, abs_zero]; positivity)
  have w8 : val (zt / (d64 wOne64 + zh)) = 0 := by
    rw [div_val fden g8, vzt, zero_div]; exact roundAt_of_onGrid onGrid_zero
  obtain ⟨g9, w9⟩ := z_mul g8 fq (by rw [w8, zero_mul])
  obtain ⟨g10, w10⟩ := z_add g9 g7 w9 w7
  obtain ⟨g11, w11⟩ := z_add ft fph vt vph
  obtain ⟨g12, w12⟩ := z_sub g11 ft w11 vt
  obtain ⟨g13, w13⟩ := z_sub g11 g12 w11 w12
  obtain ⟨g14, w14⟩ := z_sub ft g13 vt w13
  obtain ⟨g15, w15⟩ := z_sub fph g12 vph w12
  obtain ⟨g16, w16⟩ := z_add g14 g15 w14 w15
  obtain ⟨g17, w17⟩ := z_add ftl g10 vtl w10
  obtain ⟨g18, w18⟩ := z_add g16 g17 w16 w17
  obtain ⟨-, w19⟩ := z_add g11 g18 w11 w18
  exact w19

/-- A binary64 `x > 0` other than `1` has `|log2 x| ≥ 2^-53`. -/
theorem abs_logb2_ne_one {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (h1 : val x ≠ 1) : 1 / 2 ^ 53 ≤ |Real.logb 2 (val x)| := by
  have hlog : 1 / 2 ^ 53 ≤ |Real.log (val x)| := by
    rcases grid_near_one (onGrid_val hx) h1 with h | h
    · rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num] at h
      have h2 := Real.one_sub_inv_le_log_of_pos hpos
      have h3 : (val x)⁻¹ ≤ 1 - 1 / 2 ^ 53 := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 53 by norm_num)
        exact le_trans (by norm_num) this
      exact le_trans (by linarith only [h2, h3]) (le_abs_self _)
    · rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h
      have h2 := Real.log_le_sub_one_of_pos hpos
      exact le_trans (by linarith only [h, h2]) (neg_le_abs _)
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith only [this]
  rw [Real.logb, abs_div, abs_of_pos l0, le_div_iff₀ l0]
  exact (mul_le_of_le_one_right (by positivity) l1).trans hlog

/-- The remainder `(Lh - RN(qh·nd)) - dkP(…)` is `RN(Lh - qh·nd)`, for `Lh` zero or not tiny. -/
theorem rem_spec {Lh nd : Binary64} (fh : Fin64 Lh) (fn : Fin64 nd) {N : ℝ}
    (hn : val nd = N) (hN1 : 1 ≤ N) (hN2 : N ≤ 2 ^ 63) (hh : |val Lh| ≤ 2000)
    (hl : val Lh = 0 ∨ 1 / 2 ^ 60 ≤ |val Lh|) :
    let q := Lh / nd
    Fin64 ((Lh - q * nd) - dkP q nd (q * nd)) ∧
      val ((Lh - q * nd) - dkP q nd (q * nd)) =
        Model.roundAt fmt (val Lh - val q * val nd) := by
  intro q
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
  have hnd0 : val nd ≠ 0 := by rw [hn]; exact hN0.ne'
  have hZb : |val Lh / N| ≤ 2000 := by
    rw [abs_div, abs_of_pos hN0]
    exact (div_le_self (abs_nonneg _) hN1).trans hh
  have big : (2000 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have fq : Fin64 q := div_fin fh fn hnd0 (by rw [hn]; exact hZb.trans big)
  have vq : val q = Model.roundAt fmt (val Lh / N) := by rw [div_val fn fq, hn]
  have hηs : η ≤ 1 / 2 ^ 300 := by
    show (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 300; norm_num
  rcases hl with h0 | h0
  · have vq0 : val q = 0 := by
      rw [vq, h0, zero_div]; exact roundAt_of_onGrid onGrid_zero
    have hnb : |val nd| < 2 ^ (65 : ℤ) := by
      rw [hn, abs_of_pos hN0]; exact lt_of_le_of_lt hN2 (by norm_num)
    obtain ⟨fp, fd, vd, vp⟩ := dkP_zero fq fn (by rw [vq0, abs_zero]; positivity) hnb
      (Or.inl vq0)
    obtain ⟨f1, v1⟩ := z_sub fh fp h0 vp
    obtain ⟨f2, v2⟩ := z_sub f1 fd v1 vd
    refine ⟨f2, ?_⟩
    rw [v2, h0, vq0, zero_mul, sub_zero]; exact (roundAt_of_onGrid onGrid_zero).symm
  · have hZlo : 1 / 2 ^ 123 ≤ |val Lh / N| := by
      rw [abs_div, abs_of_pos hN0, le_div_iff₀ hN0]
      refine le_trans ?_ h0
      exact (mul_le_mul_of_nonneg_left hN2 (by positivity)).trans (by norm_num)
    have r := roundAt_err (val Lh / N)
    rw [← vq, show u = 1 / 2 ^ 53 by unfold u; norm_num] at r
    have hqlo : 1 / 2 ^ 124 ≤ |val q| := by
      have h2 := abs_sub_abs_le_abs_sub (val Lh / N) (val q)
      rw [abs_sub_comm] at h2
      linarith only [r, h2, hZlo, hηs]
    have hqhi : |val q| ≤ 4096 := by
      have h2 := abs_sub_abs_le_abs_sub (val q) (val Lh / N)
      linarith only [r, h2, hZb, hηs]
    have hc : |val q * val nd - val Lh| ≤ |val Lh| / 4 := by
      have e : val q * val nd - val Lh = (val q - val Lh / N) * N := by
        rw [hn]; field_simp
      have eZ : |val Lh / N| * N = |val Lh| := by
        rw [abs_div, abs_of_pos hN0, div_mul_cancel₀ _ hN0.ne']
      rw [e, abs_mul, abs_of_pos hN0]
      refine (mul_le_mul_of_nonneg_right r hN0.le).trans ?_
      have hηN : η * N ≤ 1 / 2 ^ 200 :=
        (mul_le_mul hηs hN2 hN0.le (by positivity)).trans (by norm_num)
      have e2 : (1 / 2 ^ 53 * |val Lh / N| + η) * N =
          1 / 2 ^ 53 * (|val Lh / N| * N) + η * N := by ring
      rw [e2, eZ]
      linarith only [hηN, h0]
    have h124 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 124 := by norm_num
    have hnd1 : |val nd| = N := by rw [hn, abs_of_pos hN0]
    have h500 : (2 : ℝ) ^ 63 ≤ 2 ^ (500 : ℤ) := by norm_num
    have h := resN_specS true fq fn fh (h124.trans hqlo) (hqhi.trans (by norm_num))
      (by rw [hnd1]; exact le_trans (by norm_num : (2 : ℝ) ^ (-484 : ℤ) ≤ 1) hN1)
      (by rw [hnd1]; exact hN2.trans h500) (by
        rw [abs_mul, hnd1]
        exact (mul_le_mul hqhi hN2 hN0.le (by norm_num)).trans (by norm_num))
      (le_trans (by norm_num) h0) hc
    exact h

end Mathri.Rootn
