/-
The reduction of the binary64 `asinh` (`Mathri.Asinh.F64.Red`) against `a + √(1 + a²)`, for
`2^-26 ≤ a ≤ 2^25`, from the real lemmas of `Mathri.Asinh.F64.RedErr`:

* `sumOne_spec`: `sh + sl = 1 + p` exactly, `sh = RN(1 + p)`;
* `asinhR_spec`: `r = RN(√sh)` within `q/2^50` of `q = √(1 + a²)`, at least `1` and `a`, and
  `r + rl` within `q/2^99` of `q`;
* `asinhT_spec`: `th + tl` within `t/2^98` of `t = a + q`, `th ≥ 1`, `|tl| ≤ th/2^48`, and
  even `|tl| ≤ 13/4·2^-53·th` (`asinhT_tl`).
-/
module

public import Mathri.Asinh.F64.Red
import Mathri.Asinh.F64.RedErr
import Mathri.F64.FastSum
import Mathri.F64.EFT
import Mathri.F64.FmaN

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem w1_spec : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at v; exact ⟨f, v⟩

theorem big_fin {v : ℝ} (h : |v| ≤ 2 ^ 60) : |v| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

/-- A rounded value is at most `2|X| + 1` in magnitude. -/
theorem rn_abs {x X E : ℝ} (h : |x - X| ≤ 1 / 2 ^ 53 * |X| + E) (hE : E ≤ 1) : |x| ≤ 2 * |X| + 1 := by
  have h1 := abs_sub_abs_le_abs_sub x X; have h2 := abs_nonneg X; linarith only [h, hE, h1, h2]

theorem rn_one_le {x : ℝ} (h : 1 ≤ x) : 1 ≤ Model.roundAt fmt x := by
  have := Model.roundAt_mono fmt h
  rwa [roundAt_of_onGrid (by simpa using onGrid_int 1 (by norm_num))] at this

theorem rn_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ Model.roundAt fmt x := by
  have := Model.roundAt_mono fmt h
  rwa [roundAt_of_onGrid onGrid_zero] at this

/-- **`1 + p`** as `sh + sl`. -/
private theorem sumOne_spec {p : Binary64} (fp : Fin64 p) (hp0 : 0 ≤ val p) (hp1 : val p ≤ 2 ^ 59) :
    Fin64 (sumOne p).1 ∧ Fin64 (sumOne p).2 ∧ val (sumOne p).1 = Model.roundAt fmt (1 + val p) ∧
      val (sumOne p).1 + val (sumOne p).2 = 1 + val p := by
  obtain ⟨f1, v1⟩ := w1_spec
  have key : ∀ {bg sm : Binary64}, Fin64 bg → Fin64 sm → val bg + val sm = 1 + val p →
      0 ≤ val sm → val sm ≤ val bg → val bg ≤ 2 ^ 59 →
      Fin64 (bg + sm) ∧ Fin64 (sm - ((bg + sm) - bg)) ∧
        val (bg + sm) = Model.roundAt fmt (1 + val p) ∧
        val (bg + sm) + val (sm - ((bg + sm) - bg)) = 1 + val p := by
    intro bg sm fb fs hsum h0 hle hb
    have fsh : Fin64 (bg + sm) := add_fin fb fs (big_fin (by
      rw [hsum, abs_of_nonneg (by linarith only [hp0])]; linarith only [hp1]))
    obtain ⟨g, vg⟩ := f2s fb fs fsh (add_val fsh) h0 (Or.inl hle) (hb.trans (by norm_num))
      ((hle.trans hb).trans (by norm_num))
    refine ⟨fsh, g, by rw [add_val fsh, hsum], ?_⟩
    rw [vg]; linarith only [hsum]
  unfold sumOne
  by_cases hc : p < d64 wOne64
  · simp only [hc, ↓reduceIte]
    have h1 := (lt_iff fp f1).1 hc
    rw [v1] at h1
    exact key f1 fp (by rw [v1]) hp0 (by rw [v1]; exact h1.le) (by rw [v1]; norm_num)
  · simp only [hc, ↓reduceIte]
    have h1 : 1 ≤ val p := by
      by_contra h; push Not at h; exact hc ((lt_iff fp f1).2 (by rw [v1]; exact h))
    exact key fp f1 (by rw [v1]; ring) (by rw [v1]; norm_num) (by rw [v1]; exact h1) hp1

set_option maxRecDepth 8000 in
/-- **`√(1 + a²)`** as `r + rl`. -/
private theorem asinhR_spec (nf : Bool) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a)
    (ha1 : val a ≤ 2 ^ 25) :
    Fin64 (asinhR nf a).1 ∧ Fin64 (asinhR nf a).2 ∧ 1 ≤ val (asinhR nf a).1 ∧ val a ≤ val (asinhR nf a).1 ∧
      |val (asinhR nf a).1 - √(1 + val a ^ 2)| ≤ √(1 + val a ^ 2) / 2 ^ 50 ∧
      |val (asinhR nf a).1 + val (asinhR nf a).2 - √(1 + val a ^ 2)| ≤ √(1 + val a ^ 2) / 2 ^ 99 ∧
      |val (asinhR nf a).2| ≤ 6 * √(1 + val a ^ 2) / 2 ^ 52 ∧
      |val (asinhR nf a).1 - √(1 + val a ^ 2)| ≤ 2005 / 1000 * √(1 + val a ^ 2) / 2 ^ 53 := by
  set A := val a with hAd
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) ha0
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  have hη1 : η ≤ 1 := by norm_num
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hA2 : A ^ 2 ≤ 2 ^ 50 := by
    have := pow_le_pow_left₀ hA.le ha1 2; rw [← pow_mul] at this; exact this
  have hA2' : 1 / 2 ^ 52 ≤ A ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) ha0 2; rw [div_pow, ← pow_mul] at this
    norm_num at this ⊢; exact this
  -- `a2h`, `a2l`
  have fP : Fin64 (a * a) := mul_fin fa fa (big_fin (by
    rw [← sq, abs_of_nonneg (sq_nonneg A)]; linarith only [hA2]))
  have vP := mul_val fP
  have eP := roundAt_err (A * A)
  rw [← vP, hu, ← sq] at eP
  set P := val (a * a) with hPd
  have hP0 : 0 ≤ P := by rw [vP]; exact rn_nonneg (mul_self_nonneg A)
  have bP : |P| ≤ 2 ^ 52 := by
    have := rn_abs eP hη1; rw [abs_of_nonneg (sq_nonneg A)] at this; linarith only [this, hA2]
  have hA26 : (2 : ℝ) ^ (-484 : ℤ) ≤ |A| := by
    rw [abs_of_pos hA]; exact le_trans (by norm_num) ha0
  have hA25 : |A| ≤ 2 ^ (500 : ℤ) := by rw [abs_of_pos hA]; exact ha1.trans (by norm_num)
  obtain ⟨-, fQ, vQ⟩ := fmsN_spec nf fa fa hA26 hA25 hA26 hA25 (by
    rw [← sq, abs_of_nonneg (sq_nonneg A)]; exact hA2.trans (by norm_num))
  set Q := val (fmsN nf a a (a * a))
  have hPQ : P + Q = A ^ 2 := by rw [vQ]; ring
  -- `sh`, `sl`
  obtain ⟨fsh, fsl, vsh, hsum⟩ := sumOne_spec fP hP0 (by linarith only [bP, le_abs_self P])
  set S1 := val (sumOne (a * a)).1
  set S2 := val (sumOne (a * a)).2
  have eS1 := roundAt_err (1 + P)
  rw [← vsh, hu] at eS1
  obtain ⟨hs0, hS1a⟩ := red_s hA2 eP eS1 hη
  have hS1 : 1 ≤ S1 := by rw [vsh]; exact rn_one_le (by linarith only [hP0])
  -- `r`
  have fr : Fin64 (ExecFloat.Binary.sqrt (sumOne (a * a)).1) := sqrt_fin fsh (by linarith only [hS1])
  have vr := sqrt_val fsh (by linarith only [hS1])
  have eR := roundAt_err (√S1)
  rw [← vr, hu] at eR
  set R := val (ExecFloat.Binary.sqrt (sumOne (a * a)).1)
  set q := √(1 + A ^ 2) with hqd
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by linarith only [sq_nonneg A])
  have hqS : q ^ 2 = 1 + A ^ 2 := Real.sq_sqrt (by positivity)
  have hqA : q ≤ 1 + A := by nlinarith only [hqS, hq1, hA]
  obtain ⟨hRq, h13⟩ := red_r hq1 hqS (Real.sqrt_nonneg S1) (Real.sq_sqrt (by linarith only [hS1]))
    (by rw [← hqS] at hs0 ⊢; exact hs0) eR hη
  have hR1 : 1 ≤ R := by rw [vr]; exact rn_one_le (Real.one_le_sqrt.2 hS1)
  have hRA : A ≤ R := by
    rw [vr]
    have := Model.roundAt_mono fmt ((Real.le_sqrt' hA).2 (show A ^ 2 ≤ S1 by linarith only [hS1a]))
    rwa [roundAt_of_onGrid (onGrid_val fa)] at this
  obtain ⟨r1, r2⟩ := abs_le.1 hRq
  -- `e`, `n`, `E2`
  have hR26 : |R| ≤ 2 ^ 26 := by
    rw [abs_of_nonneg (by linarith only [hR1])]; linarith only [r2, hqA, ha1]
  obtain ⟨fe, ve⟩ := resN_spec nf fr fr fsh
    (by rw [abs_of_nonneg (by linarith only [hR1])]; exact le_trans (by norm_num) hR1)
    (hR26.trans (by norm_num))
    (by rw [abs_of_nonneg (by linarith only [hR1])]; exact le_trans (by norm_num) hR1)
    (hR26.trans (by norm_num))
    (by rw [abs_mul]; nlinarith only [hR26, abs_nonneg R])
    (le_trans (by norm_num) hS1)
    (by rw [abs_sub_comm, ← sq]; linarith only [h13, hA2, hS1, hs0, le_abs_self (S1 - (1 + A ^ 2)),
      neg_abs_le (S1 - (1 + A ^ 2))])
  have ee := roundAt_err (S1 - R ^ 2)
  rw [show S1 - R ^ 2 = S1 - R * R by ring, ← ve, hu, show S1 - R * R = S1 - R ^ 2 by ring] at ee
  have hSQ : |S2 + Q| ≤ 1 := by
    rw [show S2 + Q = -(S1 - (1 + A ^ 2)) by linarith only [hsum, hPQ], abs_neg]
    linarith only [hs0, hA2]
  have fn : Fin64 ((sumOne (a * a)).2 + fmsN nf a a (a * a)) :=
    add_fin fsl fQ (big_fin (by linarith only [hSQ]))
  have en := roundAt_err (S2 + Q)
  rw [← add_val fn, hu] at en
  have be : |val (resN nf (ExecFloat.Binary.sqrt (sumOne (a * a)).1) (ExecFloat.Binary.sqrt (sumOne (a * a)).1)
      (sumOne (a * a)).1)| ≤ 2 ^ 3 := by
    have := rn_abs ee hη1; linarith only [this, h13, hA2]
  have bn := rn_abs en hη1
  have fE2 := add_fin fe fn (big_fin (by
    have := abs_add_le (val (resN nf (ExecFloat.Binary.sqrt (sumOne (a * a)).1) (ExecFloat.Binary.sqrt (sumOne (a * a)).1)
      (sumOne (a * a)).1))
      (val ((sumOne (a * a)).2 + fmsN nf a a (a * a)))
    linarith only [this, be, bn, hSQ]))
  have eE2 := roundAt_err (val (resN nf (ExecFloat.Binary.sqrt (sumOne (a * a)).1) (ExecFloat.Binary.sqrt (sumOne (a * a)).1)
      (sumOne (a * a)).1) +
      val ((sumOne (a * a)).2 + fmsN nf a a (a * a)))
  rw [← add_val fE2, hu] at eE2
  -- `r + r` and `rl`
  have fd := add_fin fr fr (big_fin (by
    rw [abs_of_nonneg (by linarith only [hR1])]; linarith only [r2, hqA, ha1]))
  have vd : val (ExecFloat.Binary.sqrt (sumOne (a * a)).1 + ExecFloat.Binary.sqrt (sumOne (a * a)).1)
      = R + R := by
    rw [add_exact fd (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fr))]
  have bE2 := rn_abs eE2 hη1
  have frl : Fin64 (asinhR nf a).2 := by
    refine div_fin fE2 fd (by rw [vd]; linarith only [hR1]) (big_fin ?_)
    rw [vd, abs_div, abs_of_pos (by linarith only [hR1] : (0 : ℝ) < R + R),
      div_le_iff₀ (by linarith only [hR1])]
    have := abs_add_le (val (resN nf (ExecFloat.Binary.sqrt (sumOne (a * a)).1) (ExecFloat.Binary.sqrt (sumOne (a * a)).1)
      (sumOne (a * a)).1))
      (val ((sumOne (a * a)).2 + fmsN nf a a (a * a)))
    nlinarith only [this, be, bn, hSQ, bE2, hR1]
  have vrl : val (asinhR nf a).2 = Model.roundAt fmt (val (resN nf (ExecFloat.Binary.sqrt (sumOne (a * a)).1) (ExecFloat.Binary.sqrt (sumOne (a * a)).1)
      (sumOne (a * a)).1 + ((sumOne (a * a)).2 + fmsN nf a a (a * a))) /
      (R + R)) := by
    rw [← vd]; exact div_val fd frl
  have erl := roundAt_err (val (resN nf (ExecFloat.Binary.sqrt (sumOne (a * a)).1) (ExecFloat.Binary.sqrt (sumOne (a * a)).1)
      (sumOne (a * a)).1 +
      ((sumOne (a * a)).2 + fmsN nf a a (a * a))) / (R + R))
  rw [← vrl, hu] at erl
  obtain ⟨k1, k2⟩ := red_rl hq1 hqS (by linarith only [hsum, hPQ]) (by rw [← hqS] at hs0 ⊢; exact hs0)
    hRq h13 ee en eE2 erl hη
  have kn := red_newton (by linarith only [hq1]) hRq
  have hs2 : |S1 - q ^ 2| ≤ 2002 / 1000 * q ^ 2 / 2 ^ 53 := by
    rw [hqS]
    rw [abs_of_nonneg (sq_nonneg A)] at eP
    rw [abs_of_nonneg (by linarith only [hP0] : (0 : ℝ) ≤ 1 + P)] at eS1
    obtain ⟨p1, p2⟩ := abs_le.1 eP
    obtain ⟨s1, s2⟩ := abs_le.1 eS1
    rw [abs_le]; constructor <;> linarith only [p1, p2, s1, s2, hη, sq_nonneg A]
  refine ⟨fr, frl, hR1, hRA, hRq, ?_, k2, red_tight (by linarith only [hq1]) rfl (Real.sqrt_nonneg S1)
    (Real.sq_sqrt (by linarith only [hS1])) hs2 eR hη⟩
  show |R + val (asinhR nf a).2 - q| ≤ q / 2 ^ 99
  have := abs_add_le (R + (q ^ 2 - R ^ 2) / (2 * R) - q) (val (asinhR nf a).2 - (q ^ 2 - R ^ 2) / (2 * R))
  rw [show R + (q ^ 2 - R ^ 2) / (2 * R) - q + (val (asinhR nf a).2 - (q ^ 2 - R ^ 2) / (2 * R)) =
    R + val (asinhR nf a).2 - q by ring] at this
  linarith only [this, kn, k1]

set_option maxRecDepth 8000 in
/-- **`a + √(1 + a²)`** as `th + tl`. -/
theorem asinhT_spec (nf : Bool) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a)
    (ha1 : val a ≤ 2 ^ 25) :
    Fin64 (asinhT nf a).1 ∧ Fin64 (asinhT nf a).2 ∧ 1 ≤ val (asinhT nf a).1 ∧ val (asinhT nf a).1 ≤ 2 ^ 27 ∧
      |val (asinhT nf a).2| ≤ val (asinhT nf a).1 / 2 ^ 48 ∧
      |val (asinhT nf a).1 + val (asinhT nf a).2 - (val a + √(1 + val a ^ 2))| ≤
        (val a + √(1 + val a ^ 2)) / 2 ^ 98 := by
  obtain ⟨fr, frl, hR1, hRA, hRq, hnew, hrl, -⟩ := asinhR_spec nf fa ha0 ha1
  set A := val a with hAd
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) ha0
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  have hη0 : (0 : ℝ) ≤ η := by positivity
  set q := √(1 + A ^ 2) with hqd
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by linarith only [sq_nonneg A])
  have hqS : q ^ 2 = 1 + A ^ 2 := Real.sq_sqrt (by positivity)
  have hqA : q ≤ 1 + A := by nlinarith only [hqS, hq1, hA]
  set R := val (asinhR nf a).1
  obtain ⟨r1, r2⟩ := abs_le.1 hRq
  have fth : Fin64 ((asinhR nf a).1 + a) := add_fin fr fa (big_fin (by
    rw [abs_of_nonneg (by linarith only [hR1, hA])]; linarith only [r2, hqA, ha1]))
  have vth := add_val fth
  obtain ⟨ft0, vt0⟩ := f2s fr fa fth vth hA.le (Or.inl hRA) (by linarith only [r2, hqA, ha1])
    (by linarith only [ha1])
  have eth := roundAt_err (R + A)
  rw [← vth, hu] at eth
  have bt0 : |val (a - ((asinhR nf a).1 + a - (asinhR nf a).1))| ≤ 1 := by
    rw [vt0, show R + A - val ((asinhR nf a).1 + a) = -(val ((asinhR nf a).1 + a) - (R + A)) by ring,
      abs_neg]
    rw [abs_of_nonneg (by linarith only [hR1, hA] : (0 : ℝ) ≤ R + A)] at eth
    linarith only [eth, r2, hqA, ha1, hη]
  have ftl : Fin64 (asinhT nf a).2 := add_fin ft0 frl (big_fin (by
    have := abs_add_le (val (a - ((asinhR nf a).1 + a - (asinhR nf a).1))) (val (asinhR nf a).2)
    linarith only [this, bt0, hrl, hqA, ha1]))
  have etl := roundAt_err (val (a - ((asinhR nf a).1 + a - (asinhR nf a).1)) + val (asinhR nf a).2)
  rw [← add_val ftl, hu] at etl
  obtain ⟨t1, t2⟩ := red_t hA.le hq1 hRq hnew hrl (by rw [vt0]; ring) eth etl hη
  have hth1 : 1 ≤ val (asinhT nf a).1 := by
    show 1 ≤ val ((asinhR nf a).1 + a)
    rw [vth]; exact rn_one_le (by linarith only [hR1, hA])
  refine ⟨fth, ftl, hth1, ?_, t2, t1⟩
  show val ((asinhR nf a).1 + a) ≤ 2 ^ 27
  rw [abs_of_nonneg (by linarith only [hR1, hA] : (0 : ℝ) ≤ R + A)] at eth
  have := (abs_le.1 eth).2
  linarith only [this, r2, hqA, ha1, hη]

/-- **The tail** of `asinhT` is at most `13/4` half units of its head. -/
theorem asinhT_tl (nf : Bool) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a ≤ 2 ^ 25) :
    |val (asinhT nf a).2| ≤ 13 / 4 / 2 ^ 53 * val (asinhT nf a).1 := by
  obtain ⟨fr, frl, hR1, hRA, -, hnew, -, hRt⟩ := asinhR_spec nf fa ha0 ha1
  obtain ⟨fth, ftl, -⟩ := asinhT_spec nf fa ha0 ha1
  have hA : 0 ≤ val a := le_trans (by norm_num) ha0
  have hq1 : 1 ≤ √(1 + val a ^ 2) := Real.one_le_sqrt.2 (by linarith only [sq_nonneg (val a)])
  have hqA : √(1 + val a ^ 2) ≤ 1 + val a := by
    rw [Real.sqrt_le_left (by linarith only [hA])]; nlinarith only [hA]
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hR2 := (abs_le.1 hRt).2
  replace fth : Fin64 ((asinhR nf a).1 + a) := fth
  have vth := add_val fth
  obtain ⟨ft0, vt0⟩ := f2s fr fa fth vth hA (Or.inl hRA) (by linarith only [hR2, hqA, ha1])
    (by linarith only [ha1])
  have eth := roundAt_err (val (asinhR nf a).1 + val a)
  rw [← vth, hu] at eth
  have etl := roundAt_err (val (a - ((asinhR nf a).1 + a - (asinhR nf a).1)) + val (asinhR nf a).2)
  rw [← add_val ftl, hu] at etl
  exact red_tl hA (by linarith only [hq1]) hRt hnew vt0 eth etl (by norm_num)

end Mathri.Asinh
