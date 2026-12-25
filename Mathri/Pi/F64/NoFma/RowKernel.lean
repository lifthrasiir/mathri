/-
The kernel of the binary64 `sinpi` and `cospi` (`Mathri.Pi.F64.RowKernel`) without FMA, on the same rows
`S + S' ≈ sin a`, `P + P' ≈ π·cos a`:

    s = t·t
    c = s·(s·C2 + C1) + C0;  d = s·(s·D2 + D1) + D0
    u = hi(P)·hi(t)                                      exact
    u' = hi(P)·(t - hi(t)) + (P - hi(P))·t               P·t - u, to 2^-73
    h = S + u;  h' = (S - h) + u                         exact
    l = s·((P·t)·d + S·c) + ((h' + S') + (P'·t + u'))

`hi` clears the low 27 bits of the word of `P` and 26 of that of `t`. `h + l` is within `109·2^-69` of
`sin(a + πt)` (`rowKerN_ok`).
-/
module

public import Mathri.Pi.F64.RowFn
public import Mathri.Pi.F64.RowReal
public import Mathri.F64.Split
public import Mathri.F64.FmaN
import Mathri.Pi.F64.NoFma.RowKerReal
import Mathri.F64.Near
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Sin.F64.NoFma.Kernel

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.Real Mathri.IR Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-! ## The program -/

/-- The two polynomials of `s = t²`: `(c, d)`. -/
def rowPolyN (s : Binary64) : Binary64 × Binary64 :=
  (s * (s * d64 wkC2 + d64 wkC1) + d64 wkC0, s * (s * d64 wkD2 + d64 wkD1) + d64 wkD0)

/-- One row on the polynomials: `(h, l)`. -/
def rowSideN (sh sl ph pl t s c d : Binary64) : Binary64 × Binary64 :=
  let a := hi ph 27
  let b := hi t 26
  let u := a * b
  let u' := a * (t - b) + (ph - a) * t
  let h := sh + u
  let h' := (sh - h) + u
  (h, s * ((ph * t) * d + sh * c) + ((h' + sl) + (pl * t + u')))

/-- The kernel at the table's row `i mod 256`. -/
def rowKerN (W : List (BitVec 64)) (i : BitVec 32) (t : Binary64) : Binary64 × Binary64 :=
  rowSideN (rowW W i 0#32) (rowW W i 1#32) (rowW W i 2#32) (rowW W i 3#32) t (t * t)
    (rowPolyN (t * t)).1 (rowPolyN (t * t)).2

/-! ## Its error -/

theorem rowPolyN_spec {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 256) :
    Fin64 (rowPolyN (t * t)).1 ∧ Fin64 (rowPolyN (t * t)).2 ∧
      |(val t * val t) * val (rowPolyN (t * t)).1 - (Real.cos (val t * Real.pi) - 1)| ≤
        77 / 10 * (1 / 9007199254740992) * (val t * val t) ∧
      |val t * Real.pi * (val t * val t) * val (rowPolyN (t * t)).2 -
          (Real.sin (val t * Real.pi) - val t * Real.pi)| ≤
        46 / 10 * (1 / 9007199254740992) * (|val t * Real.pi| * (val t * val t)) ∧
      |val (rowPolyN (t * t)).1| ≤ 494 / 100 ∧ |val (rowPolyN (t * t)).2| ≤ 16462 / 10000 := by
  have hX1 : |val t * val t| ≤ 1 / 65536 := by
    rw [abs_mul]; exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ns : Near (t * t) (val t * val t) (1 / 2 ^ 69) :=
    Near.mul (1 / 256) (1 / 256) (-15) ⟨ft, (by simp : |val t - val t| ≤ 0)⟩ ⟨ft, (by simp : |val t - val t| ≤ 0)⟩ ht ht
      (by norm_num) (by norm_num) (by norm_num)
  have C0 := Near.of_val (of_decodes (w := wkC0) (q := kC0) (by decide +kernel))
  have C1 := Near.of_val (of_decodes (w := wkC1) (q := kC1) (by decide +kernel))
  have C2 := Near.of_val (of_decodes (w := wkC2) (q := kC2) (by decide +kernel))
  have D0 := Near.of_val (of_decodes (w := wkD0) (q := kD0) (by decide +kernel))
  have D1 := Near.of_val (of_decodes (w := wkD1) (q := kD1) (by decide +kernel))
  have D2 := Near.of_val (of_decodes (w := wkD2) (q := kD2) (by decide +kernel))
  have b0 : |(kC0 : ℝ)| ≤ 494 / 100 := by unfold kC0; push_cast; norm_num [abs_le]
  have b1 : |(kC1 : ℝ)| ≤ 407 / 100 := by unfold kC1; push_cast; norm_num [abs_le]
  have b2 : |(kC2 : ℝ)| ≤ 134 / 100 := by unfold kC2; push_cast; norm_num [abs_le]
  have a0 : |(kD0 : ℝ)| ≤ 165 / 100 := by unfold kD0; push_cast; norm_num [abs_le]
  have a1 : |(kD1 : ℝ)| ≤ 82 / 100 := by unfold kD1; push_cast; norm_num [abs_le]
  have a2 : |(kD2 : ℝ)| ≤ 20 / 100 := by unfold kD2; push_cast; norm_num [abs_le]
  have sum : ∀ {a b c A B C : ℝ}, |a| ≤ A → |b| ≤ B → |c| ≤ C → |a * b + c| ≤ A * B + C :=
    fun h1 h2 h3 => (abs_add_le _ _).trans (add_le_add (pm h1 h2) h3)
  have m1 := sum hX1 b2 b1
  have n1 := Near.fmaN true (1 / 65536) (134 / 100) (408 / 100) (-15) 3 ns C2 C1 hX1 b2
    (m1.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (e := 5 / 2 ^ 53) (by norm_num)
  have m2 := sum hX1 (m1.trans (by norm_num : _ ≤ (408 / 100 : ℝ))) b0
  have n2 := Near.fmaN true (1 / 65536) (408 / 100) (495 / 100) (-13) 3 ns n1 C0 hX1
    (m1.trans (by norm_num)) (m2.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (e := 41 / 10 * (1 / 9007199254740992)) (by norm_num)
  have k1 := sum hX1 a2 a1
  have o1 := Near.fmaN true (1 / 65536) (20 / 100) (83 / 100) (-15) 0 ns D2 D1 hX1 a2
    (k1.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (e := 1 / 2 ^ 53) (by norm_num)
  have k2 := sum hX1 (k1.trans (by norm_num : _ ≤ (83 / 100 : ℝ))) a0
  have o2 := Near.fmaN true (1 / 65536) (83 / 100) (166 / 100) (-15) 1 ns o1 D0 hX1
    (k1.trans (by norm_num)) (k2.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (e := 11 / 10 * (1 / 9007199254740992)) (by norm_num)
  exact ⟨n2.1, o2.1, rowPoly_real rfl ht n2.2 o2.2⟩

/-- `nf_prod4` where the first factor may be a zero. -/
private theorem prod_split {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : val a = 0 ∨ 1 / 256 ≤ |val a|) (ha1 : |val a| ≤ 4) (hb0 : val b = 0 ∨ 1 / 2 ^ 200 ≤ |val b|)
    (hb1 : |val b| ≤ 1) :
    Fin64 (hi a 27 * hi b 26) ∧ Fin64 (hi a 27 * (b - hi b 26) + (a - hi a 27) * b) ∧
      |val a * val b - val (hi a 27 * hi b 26)| ≤ 1 / 2 ^ 23 * |val a * val b| ∧
      |val (hi a 27 * (b - hi b 26) + (a - hi a 27) * b) -
        (val a * val b - val (hi a 27 * hi b 26))| ≤ 1 / 2 ^ 73 * |val a * val b| + 1 / 2 ^ 190 := by
  rw [abs_mul (val a)]
  rcases ha0 with h0 | h0
  · have z : ∀ v : ℝ, v = 0 → |v| ≤ 2 ^ (1023 : ℤ) := fun v h => by rw [h, abs_zero]; positivity
    obtain ⟨g1, -, -, -, v1⟩ := hi_spec fa (Or.inl h0) 27 ⟨by norm_num, by norm_num⟩
    obtain ⟨g2, -, -, -, v2⟩ := hi_spec fb (hb0.elim Or.inl fun h => Or.inr (by
      refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -200)).trans ?_
      rw [show (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 by norm_num]; exact h)) 26 ⟨by norm_num, by norm_num⟩
    have e1 : val (hi a 27) = 0 := abs_nonpos_iff.1 (by rwa [h0, abs_zero] at v1)
    generalize hi a 27 = A at *
    generalize hi b 26 = C at *
    have f1 : Fin64 (A * C) := mul_fin g1 g2 (z _ (by rw [e1, zero_mul]))
    have w1 : val (A * C) = 0 := by rw [mul_val f1, e1, zero_mul, Model.roundAt_zero]
    have f2 : Fin64 (b - C) := sub_fin fb g2 (fin_le (by
      have := abs_sub (val b) (val C); linarith only [this, v2, hb1]))
    have f3 : Fin64 (A * (b - C)) := mul_fin g1 f2 (z _ (by rw [e1, zero_mul]))
    have w3 : val (A * (b - C)) = 0 := by rw [mul_val f3, e1, zero_mul, Model.roundAt_zero]
    have f4 : Fin64 (a - A) := sub_fin fa g1 (z _ (by rw [h0, e1, sub_zero]))
    have w4 : val (a - A) = 0 := by rw [sub_val f4, h0, e1, sub_zero, Model.roundAt_zero]
    have f5 : Fin64 ((a - A) * b) := mul_fin f4 fb (z _ (by rw [w4, zero_mul]))
    have w5 : val ((a - A) * b) = 0 := by rw [mul_val f5, w4, zero_mul, Model.roundAt_zero]
    have f6 : Fin64 (A * (b - C) + (a - A) * b) := add_fin f3 f5 (z _ (by rw [w3, w5, add_zero]))
    have w6 : val (A * (b - C) + (a - A) * b) = 0 := by rw [add_val f6, w3, w5, add_zero, Model.roundAt_zero]
    refine ⟨f1, f6, ?_, ?_⟩ <;> rw [w1, h0] <;> try rw [w6]
    · norm_num
    · norm_num
  · exact nf_prod4 fa fb (le_trans (by norm_num) h0) ha1 hb0 (hb1.trans (by norm_num))

/-- **The kernel at a row**, for `v = sin(Kπ/128 + πt)`. -/
theorem rowKerN_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) {i : BitVec 32} {K : ℤ} {t : Binary64} {v : ℝ}
    (hi' : (i.toNat : ℤ) % 256 = K % 256) (ft : Fin64 t) (ht : |val t| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ)) (hv : v = Real.sin (K * Real.pi / 128 + val t * Real.pi))
    (hlow : 1 / 2 ^ 61 ≤ |v|) :
    Fin64 (rowKerN W i t).1 ∧ Fin64 (rowKerN W i t).2 ∧
      |val (rowKerN W i t).1 + val (rowKerN W i t).2 - v| ≤ 109 / 2 ^ 69 * |v| ∧
      |val (rowKerN W i t).2| ≤ 1 / 2 ^ 12 * |v| := by
  have ht0 : val t = 0 ∨ 1 / 2 ^ 200 ≤ |val t| := by
    obtain ⟨z, hz⟩ := hz
    by_cases h : z = 0
    · left; rw [h, Int.cast_zero, zero_mul] at hz; linarith only [hz]
    · right
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      have h2 : |val t| = |(z : ℝ)| * (1 / 2 ^ 112) := by
        rw [show val t = z * (1 / 2 ^ 112) by
          rw [show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num] at hz; linarith only [hz],
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 112)]
      rw [h2]; linarith only [h1]
  obtain ⟨⟨f0, f1, f2, f3⟩, ⟨hSH, hSL, hsh0, -⟩, tS, hph0, hph, hpl, tP⟩ := row_spec hok hcr hW hi'
  have hpl : |val (rowW W i 3#32)| ≤ 1 / 2 ^ 51 := hpl.trans (by norm_num)
  obtain ⟨fc, fd, kc, kd, bc, bd⟩ := rowPolyN_spec ft ht
  unfold rowKerN
  generalize rowW W i 0#32 = sh at *
  generalize rowW W i 1#32 = sl at *
  generalize rowW W i 2#32 = ph at *
  generalize rowW W i 3#32 = pl at *
  generalize (rowPolyN (t * t)).1 = c at *
  generalize (rowPolyN (t * t)).2 = d at *
  dsimp only [rowSideN]
  have bt : |val t| ≤ 1 := ht.trans (by norm_num)
  have bsl : |val sl| ≤ 1 := by linarith only [hSL, hSH]
  have bpl : |val pl| ≤ 1 := hpl.trans (by norm_num)
  have bc' : |val c| ≤ 5 := bc.trans (by norm_num)
  have bd' : |val d| ≤ 2 := bd.trans (by norm_num)
  have hpt : |val ph * val t| ≤ 1 / 79 := by
    have h1 := pm (le_of_eq (abs_of_pos Real.pi_pos)) (Real.abs_cos_le_one (K * Real.pi / 128))
    have h2 := abs_le_of_sub tP
    have h3 : |val ph| ≤ |val ph + val pl| + |val pl| := by
      have := abs_sub (val ph + val pl) (val pl); rwa [add_sub_cancel_right] at this
    exact (pm (B := 1 / 256) (by linarith only [h1, h2, h3, hpl, Real.pi_lt_d4] : |val ph| ≤ 32 / 10) ht).trans
      (by norm_num)
  obtain ⟨fu, fu', ep, eu'⟩ := prod_split f2 ft hph0 hph ht0 bt
  -- the exact product is a zero or not small
  have hu0 : val (hi ph 27 * hi t 26) = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |val (hi ph 27 * hi t 26)| := by
    have a := abs_sub_abs_le_abs_sub (val ph * val t) (val (hi ph 27 * hi t 26))
    rcases hph0 with h | h
    · left; rw [h, zero_mul, abs_zero, mul_zero, zero_sub, abs_neg] at ep; exact abs_nonpos_iff.1 ep
    rcases ht0 with h' | h'
    · left; rw [h', mul_zero, abs_zero, mul_zero, zero_sub, abs_neg] at ep; exact abs_nonpos_iff.1 ep
    · right
      have h2 : (1 / 256 : ℝ) * (1 / 2 ^ 200) ≤ |val ph * val t| := by
        rw [abs_mul]; exact mul_le_mul h h' (by norm_num) (abs_nonneg _)
      refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -210)).trans ?_
      rw [show (2 : ℝ) ^ (-210 : ℤ) = 1 / 2 ^ 210 by norm_num]
      linarith only [a, ep, h2]
  have husm : |val (hi ph 27 * hi t 26)| < 1 / 64 := by
    have a := abs_sub (val ph * val t) (val ph * val t - val (hi ph 27 * hi t 26))
    rw [sub_sub_cancel] at a
    linarith only [a, ep, hpt]
  have bu : |val (hi ph 27 * hi t 26)| ≤ 1 := by linarith only [husm]
  have bu' : |val (hi ph 27 * (t - hi t 26) + (ph - hi ph 27) * t)| ≤ 1 := by
    have := abs_le_of_sub eu'; linarith only [this, ep, hpt]
  generalize hi ph 27 * hi t 26 = u at *
  generalize hi ph 27 * (t - hi t 26) + (ph - hi ph 27) * t = u' at *
  obtain ⟨fs, es, bs⟩ := rn_mul ft ft bt bt (by norm_num)
  obtain ⟨fq, eq, bq⟩ := rn_mul f2 ft hph bt (by norm_num)
  obtain ⟨fh, eh, bh⟩ := rn_add f0 fu hSH bu (by norm_num)
  obtain ⟨fk, -, bk⟩ := rn_sub f0 fh hSH bh (by norm_num)
  obtain ⟨fh', -, bh'⟩ := rn_add fk fu bk bu (by norm_num)
  have hse := nf_f2s f0 fu fh fk fh' hsh0 hu0 husm
  obtain ⟨fg1, eg1, bg1⟩ := rn_mul fq fd bq bd' (by norm_num)
  obtain ⟨fg2, eg2, bg2⟩ := rn_mul f0 fc hSH bc' (by norm_num)
  obtain ⟨ff, ef, bf⟩ := rn_add fg1 fg2 bg1 bg2 (by norm_num)
  obtain ⟨fsf, esf, bsf⟩ := rn_mul fs ff bs bf (by norm_num)
  obtain ⟨g1, e1, b1⟩ := rn_add fh' f1 bh' bsl (by norm_num)
  obtain ⟨gp, epl, bp⟩ := rn_mul f3 ft bpl bt (by norm_num)
  obtain ⟨g2, e2, b2⟩ := rn_add gp fu' bp bu' (by norm_num)
  obtain ⟨gm, em, bm⟩ := rn_add g1 g2 b1 b2 (by norm_num)
  obtain ⟨gl, el, -⟩ := rn_add fsf gm bsf bm (by norm_num)
  obtain ⟨r1, r2⟩ := rowKerN_real rfl rfl rfl ht (Real.abs_sin_le_one (K * Real.pi / 128))
    (Real.abs_cos_le_one (K * Real.pi / 128)) hSL tS hpl tP (weaken_η es) kc kd bc bd ep eu' (weaken_η eq)
    (weaken_η eh) hse (weaken_η eg1) (weaken_η eg2) (weaken_η ef) (weaken_η esf) (weaken_η e1)
    (weaken_η epl) (weaken_η e2) (weaken_η em) (weaken_η el)
  have hr : |val t * Real.pi| ≤ Real.pi / 256 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right ht Real.pi_pos.le; linarith only [this]
  have hX : val t * val t = (val t * Real.pi / Real.pi) * (val t * Real.pi / Real.pi) := by
    rw [mul_div_cancel_right₀ _ Real.pi_ne_zero]
  exact ⟨fh, gl, rowKerN_rel hX hr hv hlow r1 r2⟩

theorem rowKerN_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) : RowOK (rowKerN W) (rowB true) :=
  fun hi ft ht hz hv hlow => by
    obtain ⟨f1, f2, e1, e2⟩ := rowKerN_spec hok hcr hW hi ft ht hz hv hlow
    exact ⟨f1, f2, e1, e2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

/-! ## The term -/

/-- The kernel, in the context `[t, i]`: `(h, l)`. -/
def rowKerNIR (W : List (BitVec 64)) : Exp [.f64, .u32] (.tup [.f64, .f64]) :=
  .note (.rem "The row of i: sh + sl = sin(i*pi/128) and ph + pl = pi*cos(i*pi/128).") <|
  .let_ "j" (.shl (v# 1) 2) <|
  .let_ "sh" (.ofBits64 (.table "" W (v# 0))) <|
  .let_ "sl" (.ofBits64 (.table "" W (.iadd (v# 1) (.word 1#32)))) <|
  .let_ "ph" (.ofBits64 (.table "" W (.iadd (v# 2) (.word 2#32)))) <|
  .let_ "pl" (.ofBits64 (.table "" W (.iadd (v# 3) (.word 3#32)))) <|
  .note (.rem "\ns = t^2; c and d: cos(pi*t) = 1 + s*c and sin(pi*t) = pi*t*(1 + s*d).") <|
  .let_ "s" (.mul64 (v# 5) (v# 5)) <|
  -- c: [c, s, pl, ph, sl, sh, j, t, i]
  .let_ "c" (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.f64 wkC2)) (.f64 wkC1))) (.f64 wkC0)) <|
  .let_ "d" (.add64 (.mul64 (v# 1) (.add64 (.mul64 (v# 1) (.f64 wkD2)) (.f64 wkD1))) (.f64 wkD0)) <|
  -- a: [a, d, c, s, pl, ph, sl, sh, j, t, i]
  .note (.rem "\nh + l = sh + sl + (ph + pl)*t + s*(...). a and b are the high parts of ph and t, so") <|
  .note (.rem "that a*b is exact; u + up = ph*t and h + hp = sh + u, and the rest goes to l.") <|
  .let_ "a" (hiIR (v# 4) 27) <|
  .let_ "b" (hiIR (v# 9) 26) <|
  -- u: [u, b, a, d, c, s, pl, ph, sl, sh, j, t, i]
  .let_ "u" (.mul64 (v# 1) (v# 0)) <|
  .let_ "up" (.add64 (.mul64 (v# 2) (.sub64 (v# 11) (v# 1))) (.mul64 (.sub64 (v# 7) (v# 2)) (v# 11))) <|
  -- h: [h, u', u, b, a, d, c, s, pl, ph, sl, sh, j, t, i]
  .let_ "h" (.add64 (v# 10) (v# 1)) <|
  -- h': [h', h, u', u, b, a, d, c, s, pl, ph, sl, sh, j, t, i]
  .let_ "hp" (.add64 (.sub64 (v# 11) (v# 0)) (v# 2)) <|
  .tcons (v# 1) (.tcons (.add64
    (.mul64 (v# 8) (.add64 (.mul64 (.mul64 (v# 10) (v# 14)) (v# 6)) (.mul64 (v# 12) (v# 7))))
    (.add64 (.add64 (v# 0) (v# 11)) (.add64 (.mul64 (v# 9) (v# 14)) (v# 2)))) .tnil)

theorem rowKerNIR_eval (W : List (BitVec 64)) : RowIR (rowKerNIR W) (rowKerN W) := fun i t => by
  simp only [rowKerNIR, hiIR, Exp.evalP, Env.get, rowKerN, rowSideN, rowPolyN, rowW, BitVec.add_zero]
  rfl

end Mathri.Pi
