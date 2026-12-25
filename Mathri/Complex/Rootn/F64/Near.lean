/-
The steps of the binary64 complex `n`-th root, each with its error: the scaled modulus (`hyp_rel`),
its real root (`rootn_rel`), the argument (`angle_rel`), and the two last products (`polar_close`,
`tiny_close`).
-/
module

public import Mathri.Complex.Rootn.F64.Real
public import Mathri.Complex.Rootn.Err
public import Mathri.Complex.Sinh.F64.Last
public import Mathri.Complex.Sqrt.Sign
public import Mathri.Rootn.Spec
public import Mathri.Atan2.Spec
public import Mathri.Hypot.Spec
import Mathri.Complex.Log.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathri.F64.Exact
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Complex.Rootn

open FloatLib.Floats Mathri.IR FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val zero64 OnGrid)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-! ## Scaling -/

/-- Multiplication by a power of two keeps the grid, above `2^E`. -/
theorem grid_scale {v : ℝ} (h : OnGrid v) {E k : ℤ} (hE : (2 : ℝ) ^ E ≤ |v|) (hk : -1022 ≤ E + k) :
    OnGrid (v * 2 ^ k) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  refine ⟨m, e + k, by rw [mul_assoc, ← zpow_add₀ (by norm_num)], hm, ?_⟩
  by_contra hc
  have h1 : |(m : ℝ) * 2 ^ e| < 2 ^ (53 + e) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e), zpow_add₀ (by norm_num)]
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast hm
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hE.trans_lt h1)
  omega

theorem grid_up {v : ℝ} (h : OnGrid v) {k : ℤ} (hk : 0 ≤ k) : OnGrid (v * 2 ^ k) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  exact ⟨m, e + k, by rw [mul_assoc, ← zpow_add₀ (by norm_num)], hm, by omega⟩

/-- A coordinate times the scale: exact, or subnormal. -/
theorem scale_err {X c : Binary64} {k : ℤ} (fX : Fin64 X) (hc : Fin64 c ∧ val c = 2 ^ k)
    (hk : 0 ≤ k ∨ k = -600) (hb : |val X * 2 ^ k| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (X * c) ∧ |val (X * c) - val X * 2 ^ k| ≤ 2 ^ (-1074 : ℤ) := by
  have f := F64.mul_fin fX hc.1 (by rw [hc.2]; exact hb)
  refine ⟨f, ?_⟩
  by_cases h : 0 ≤ k ∨ (2 : ℝ) ^ (-422 : ℤ) ≤ |val X|
  · have g : OnGrid (val X * 2 ^ k) := by
      rcases h with h | h
      · exact grid_up (F64.onGrid_val fX) h
      · rcases hk with hk | hk
        · exact grid_up (F64.onGrid_val fX) hk
        · exact grid_scale (F64.onGrid_val fX) h (by omega)
    rw [F64.mul_exact f (by rw [hc.2]; exact g), hc.2, sub_self, abs_zero]; positivity
  · obtain ⟨h1, h2⟩ := not_or.1 h
    obtain rfl := hk.resolve_left h1
    rw [F64.mul_val f, hc.2]
    refine (F64.round_err _).trans ?_
    have h3 : |val X * 2 ^ (-600 : ℤ)| ≤ 2 ^ (-422 : ℤ) * 2 ^ (-600 : ℤ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-600 : ℤ))]
      exact mul_le_mul_of_nonneg_right (not_le.1 h2).le (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ F64.u by unfold F64.u; positivity)
    refine (add_le_add_left h4 _).trans ?_
    unfold F64.u F64.η
    norm_num

/-! ## The modulus -/

theorem norm_lip (a b c d : ℝ) :
    |Hypot.norm a b - Hypot.norm c d| ≤ |a - c| + |b - d| := by
  rw [← norm_eq, ← norm_eq]
  refine (abs_norm_sub_norm_le _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_))
  simp

/-- The modulus of the scaled argument. -/
theorem hyp_rel {f : Binary64 → Binary64 → Binary64} (hf : Hypot.HypotSpec64CR f)
    {X Y c : Binary64} {k : ℤ} (fX : Fin64 X) (fY : Fin64 Y) (hc : Fin64 c ∧ val c = 2 ^ k)
    (hk : 0 ≤ k ∨ k = -600) (h1 : 1 / 2 ^ 474 ≤ Hypot.norm (val X) (val Y) * 2 ^ k)
    (h2 : Hypot.norm (val X) (val Y) * 2 ^ k ≤ 2 ^ 425) :
    Rel (f (X * c) (Y * c)) (Hypot.norm (val X) (val Y) * 2 ^ k) (uu + 2 ^ (-200 : ℤ)) := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have e : Hypot.norm (val X * 2 ^ k) (val Y * 2 ^ k) = Hypot.norm (val X) (val Y) * 2 ^ k := by
    rw [mul_comm (val X), mul_comm (val Y), norm_scale hp.le, mul_comm]
  have b1 := abs_le_norm (val X * 2 ^ k) (val Y * 2 ^ k)
  have b2 := abs_le_norm' (val X * 2 ^ k) (val Y * 2 ^ k)
  rw [e] at b1 b2
  have b0 : (2 : ℝ) ^ 425 ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨f1, x1⟩ := scale_err fX hc hk (b1.trans (h2.trans b0))
  obtain ⟨f2, x2⟩ := scale_err fY hc hk (b2.trans (h2.trans b0))
  have hl := norm_lip (val (X * c)) (val (Y * c)) (val X * 2 ^ k) (val Y * 2 ^ k)
  rw [e] at hl
  generalize Hypot.norm (val X) (val Y) * 2 ^ k = S at *
  have hS : 0 < S := lt_of_lt_of_le (by positivity) h1
  have hl' : |Hypot.norm (val (X * c)) (val (Y * c)) - S| ≤ 2 ^ (-300 : ℤ) * |S| := by
    have a : (2 : ℝ) ^ (-1074 : ℤ) + 2 ^ (-1074 : ℤ) ≤ 2 ^ (-300 : ℤ) * (1 / 2 ^ 474) := by norm_num
    have b := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ (-300 : ℤ))
    rw [abs_of_pos hS]
    exact hl.trans ((add_le_add x1 x2).trans (a.trans b))
  have hu : Hypot.norm (val (X * c)) (val (Y * c)) ≤ 2 * S := by
    have := (abs_le.1 hl').2
    rw [abs_of_pos hS] at this
    have b : (2 : ℝ) ^ (-300 : ℤ) * S ≤ 1 * S := mul_le_mul_of_nonneg_right (by norm_num) hS.le
    generalize (2 : ℝ) ^ (-300 : ℤ) * S = q at this b
    linarith only [this, b]
  have hlo : S / 2 ≤ Hypot.norm (val (X * c)) (val (Y * c)) := by
    have := (abs_le.1 hl').1
    rw [abs_of_pos hS] at this
    have b : (2 : ℝ) ^ (-300 : ℤ) * S ≤ 1 / 2 * S := mul_le_mul_of_nonneg_right (by norm_num) hS.le
    generalize (2 : ℝ) ^ (-300 : ℤ) * S = q at this b
    linarith only [this, b]
  have ho : Hypot.norm (val (X * c)) (val (Y * c)) < F64.ovf64 := by
    refine (hu.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_lt ?_
    rw [F64.ovf64_def]; norm_num
  refine rel_trans (.of_rn (hf.1 _ _ f1 f2 ho) (.inr ?_)) hl' (by positivity) (by norm_num [uu])
  rw [abs_of_nonneg (norm_nonneg' _ _)]
  refine le_trans ?_ hlo
  have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 474 / 2 := by norm_num
  exact this.trans (div_le_div_of_nonneg_right h1 (by norm_num))

theorem ulp_rel {v : ℝ} (hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) : F64.ulp v ≤ 2 * uu * |v| := by
  have h0 : v ≠ 0 := by
    rintro rfl; rw [abs_zero] at hv; exact absurd hv (not_le.2 (by positivity))
  obtain ⟨E, h1, h2⟩ := F64.exists_binade h0
  have hE : -1022 < E + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hv.trans_lt h2)
  refine (F64.ulp_le_of_lt h0 (by omega) h2).trans ?_
  rw [show E + 1 - 53 = 1 + -53 + E by ring, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_one]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The real `n`-th root of an approximate argument. -/
theorem rootn_rel {g : Binary64 → BitVec 64 → Binary64} {p : ℤ} (hg : _root_.Mathri.Rootn.RootnSpec64 g p)
    (hp : p ≤ 0) {a : Binary64} {v k l : ℝ} (ha : Rel a v k) (hk0 : 0 ≤ k) (hk : k ≤ 1 / 4)
    (h1 : 1 / 2 ^ 600 ≤ v) (h2 : v ≤ 2 ^ 600) {n : BitVec 64} (hn : n.toInt ≠ 0)
    (hl : 2 * uu + (k + 2 * k * k) + 2 * uu * (k + 2 * k * k) ≤ l) :
    Rel (g a n) (v ^ ((1 : ℝ) / n.toInt)) l := by
  have hv : 0 < v := lt_of_lt_of_le (by positivity) h1
  obtain ⟨a0, hr⟩ := rpow_pert (inv_int_range hn) hv hk0 hk ha.2
  have hd : _root_.Mathri.Rootn.RootnDom64 a n :=
    ⟨ha.1, a0.ne', by rintro rfl; exact hn (by decide), .inl a0⟩
  have hc := (hg.1 a n hd).mono hp
  have e : _root_.Mathri.Rootn.rootR (val a) n.toInt = val a ^ ((1 : ℝ) / n.toInt) := by
    unfold _root_.Mathri.Rootn.rootR; rw [ite_eq_right (not_lt.2 a0.le)]
  rw [e] at hc
  have h3 := (abs_le.1 ha.2).1
  have h4 := (abs_le.1 ha.2).2
  rw [abs_of_pos hv] at h3 h4
  have h5 := mul_le_mul_of_nonneg_right hk hv.le
  obtain ⟨r1, r2⟩ := rpow_range (M := 2 ^ 601) (inv_int_range hn) (by norm_num)
    (show 1 / 2 ^ 601 ≤ val a by
      rw [show (601 : ℕ) = 600 + 1 by norm_num, pow_succ, ← div_div]
      linarith only [h1, h3, h5])
    (show val a ≤ 2 ^ 601 by
      rw [show (601 : ℕ) = 600 + 1 by norm_num, pow_succ]
      linarith only [h2, h4, h5, hv])
  have rp := Real.rpow_pos_of_pos a0 ((1 : ℝ) / n.toInt)
  generalize val a ^ ((1 : ℝ) / n.toInt) = r at *
  have hu := ulp_rel (v := r) (by
    rw [abs_of_pos rp]; exact le_trans (by norm_num) r1)
  rcases hc with ⟨c1, c2⟩ | ⟨-, c2⟩
  · rw [zpow_zero, one_mul] at c2
    exact rel_trans ⟨c1, c2.trans hu⟩ hr (by positivity) hl
  · exfalso
    rw [zpow_zero, one_mul] at c2
    have h6 : 2 * uu * |r| ≤ 1 * |r| := mul_le_mul_of_nonneg_right (by norm_num [uu]) (abs_nonneg r)
    rw [abs_of_pos rp] at c2 hu h6
    have h7 : (2 : ℝ) ^ 601 + 2 ^ 601 ≤ F64.max64 := by rw [F64.max64_def]; norm_num
    linarith only [c2, hu, h6, h7, r2]

/-! ## The argument -/

private theorem word_rel {w : ℕ} {q : ℚ} {θ : ℝ} (hw : F64.decodes w q = true) (h3 : 0 < θ)
    (hq : |(q : ℝ) - θ| ≤ uu * θ) : Rel (ExecFloat.Binary.ofNatBits w) θ uu := by
  obtain ⟨f, v⟩ := F64.of_decodes hw
  exact ⟨f, by rw [v, abs_of_pos h3]; exact hq⟩

set_option maxRecDepth 100000 in
private theorem pi_words : Rel (ExecFloat.Binary.ofNatBits Atan2.a2w64.pi) Real.pi uu ∧
    Rel (ExecFloat.Binary.ofNatBits Atan2.a2w64.pi2) (Real.pi / 2) uu := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor
  · refine word_rel (q := 884279719003555 / 281474976710656) (by decide +kernel) Real.pi_pos ?_
    rw [uu_eq, abs_le]; norm_num at h1 h2 ⊢; constructor <;> linarith only [h1, h2]
  · refine word_rel (q := 884279719003555 / 562949953421312) (by decide +kernel)
      (by linarith only [Real.pi_pos]) ?_
    rw [uu_eq, abs_le]; norm_num at h1 h2 ⊢; constructor <;> linarith only [h1, h2]

/-- `atan2` of a clear-signed ordinate that is not tiny beside the abscissa. -/
theorem angle_rel {f : Binary64 → Binary64 → Binary64} (hf : Atan2.Atan2Spec64CR f) {A B : Binary64}
    (fA : Fin64 A) (pA : Pz A) (h0 : 0 ≤ val A) (fB : Fin64 B) (hz : ¬ (val A = 0 ∧ val B = 0))
    (hr : val A ≠ 0 → |val B| ≤ 2 ^ 451 * val A ∨ val B ≤ 0) :
    Rel (f A B) (Complex.arg ⟨val B, val A⟩) uu ∧ Rg 453 (Complex.arg ⟨val B, val A⟩) := by
  have nB := F64.not_nan_of_fin fB
  obtain ⟨-, e1, e2, -, -⟩ := hf.2
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have k1 : (1 : ℝ) / 2 ^ 453 ≤ 1 := by norm_num
  have k4 : (4 : ℝ) ≤ 2 ^ 453 := by norm_num
  have hd : ¬ decide (Atan2.a2w64.sgn ≤ ExecFloat.Binary.toNatBits A) = true :=
    fun h' => absurd (of_decide_eq_true h') (not_le.2 pA)
  by_cases y0 : val A = 0
  · have h : f A B = if decide (Atan2.a2w64.sgn ≤ ExecFloat.Binary.toNatBits B) = true then
          ExecFloat.Binary.ofNatBits (if decide (Atan2.a2w64.sgn ≤
            ExecFloat.Binary.toNatBits A) = true then Atan2.a2w64.pi + Atan2.a2w64.sgn
              else Atan2.a2w64.pi) else A := e1 _ _ fA y0 nB
    have x0 : val B ≠ 0 := fun h' => hz ⟨y0, h'⟩
    obtain ⟨s1, s2, -, -⟩ := F64.val_word_sign _ fB
    rw [y0]
    rcases lt_or_gt_of_ne x0 with hlt | hgt
    · have hn : Atan2.a2w64.sgn ≤ ExecFloat.Binary.toNatBits B := by
        by_contra hc; exact absurd (s1 (not_le.1 hc)) (not_le.2 hlt)
      rw [Complex.arg_eq_pi_iff.2 ⟨hlt, rfl⟩, h, ite_eq_left (decide_eq_true hn), ite_eq_right hd]
      refine ⟨pi_words.1, .inr ?_⟩
      rw [abs_of_pos Real.pi_pos]
      exact ⟨k1.trans (by linarith only [p3]), p4.trans k4⟩
    · have hn : ¬ decide (Atan2.a2w64.sgn ≤ ExecFloat.Binary.toNatBits B) = true :=
        fun h' => absurd (s2 (of_decide_eq_true h')) (not_le.2 hgt)
      rw [Complex.arg_eq_zero_iff.2 ⟨hgt.le, rfl⟩, h, ite_eq_right hn]
      exact ⟨⟨fA, by rw [y0]; simp⟩, .inl rfl⟩
  · have hA : 0 < val A := lt_of_le_of_ne h0 (Ne.symm y0)
    by_cases x0 : val B = 0
    · have h : f A B = ExecFloat.Binary.ofNatBits (if decide (Atan2.a2w64.sgn ≤
            ExecFloat.Binary.toNatBits A) = true then Atan2.a2w64.pi2 + Atan2.a2w64.sgn
              else Atan2.a2w64.pi2) := e2 _ _ fA y0 fB x0
      rw [Complex.arg_eq_pi_div_two_iff.2 ⟨x0, hA⟩, h, ite_eq_right hd]
      refine ⟨pi_words.2, .inr ?_⟩
      rw [abs_of_pos (by linarith only [p3])]
      exact ⟨k1.trans (by linarith only [p3]), le_trans (by linarith only [p4, p3]) k4⟩
    · have lo : 1 / 2 ^ 453 ≤ |atan2R (val A) (val B)| := by
        rcases hr y0 with h | h
        · refine le_trans (by norm_num) (Log.atan2R_lower (m := 1 / 2 ^ 451) y0 x0 (by positivity)
            (by norm_num) ?_)
          rw [abs_of_pos hA, one_div, inv_mul_le_iff₀ (by positivity)]; exact h
        · have hB : val B < 0 := lt_of_le_of_ne h x0
          have : Real.pi / 2 ≤ Complex.arg ⟨val B, val A⟩ := by
            refine not_lt.1 fun h' => ?_
            rcases Complex.arg_lt_pi_div_two_iff.1 h' with h' | h' | h'
            · exact absurd h' (not_lt.2 h)
            · exact absurd h' (not_lt.2 h0)
            · exact x0 (congrArg Complex.re h')
          rw [← Log.arg_eq_atan2R x0]
          exact (k1.trans (by linarith only [p3, this])).trans (le_abs_self _)
      rw [Log.arg_eq_atan2R x0]
      refine ⟨.of_rn (hf.1 A B fA fB y0 x0) (.inr (le_trans (by norm_num) lo)), .inr ⟨lo, ?_⟩⟩
      rw [← Log.arg_eq_atan2R x0]
      exact (Complex.abs_arg_le_pi _).trans (p4.trans k4)

/-! ## The last products -/

/-- What the factors of both ways are. -/
structure Facs (r1 r2 N : Binary64) (R1 R2 ν : ℝ) : Prop where
  h1 : Rel r1 R1 (3 * uu + 2 ^ (-90 : ℤ))
  h2 : Rel r2 R2 (2 * uu + 2 ^ (-90 : ℤ))
  hN : Rel N ν uu
  g1 : 1 / 2 ^ 474 ≤ R1 ∧ R1 ≤ 2 ^ 474
  p2 : 0 < R2
  ν1 : 1 ≤ ν
  ν2 : ν ≤ 2 ^ 64

/-- A result: near its value, and exactly zero where that is. -/
structure Res (w : Binary64) (v : ℝ) : Prop where
  close : F64.Close64 w v 4
  zero : v = 0 → Fin64 w ∧ val w = 0

theorem res_mul {a b : Binary64} {x y j k : ℝ} (ha : Rel a x j) (hb : Rel b y k) (hy : y ≠ 0)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hjk : j + k + j * k ≤ 1 / 4)
    (hp : (j + k + j * k + uu * (1 + (j + k + j * k))) * 2 ^ (53 : ℤ) + 1 / 2 ≤ 2 ^ (4 : ℤ)) :
    Res (a * b) (x * y) := by
  refine ⟨close_mul ha hb hj hk hjk hp, fun h => ?_⟩
  have hx := (mul_eq_zero.1 h).resolve_right hy
  have h0 : val a = 0 := by have := ha.2; rw [hx] at this; simpa using this
  have f := F64.mul_fin ha.1 hb.1 (by rw [h0, zero_mul, abs_zero]; positivity)
  exact ⟨f, by rw [F64.mul_val f, h0, zero_mul, F64.roundAt_of_onGrid F64.onGrid_zero]⟩

/-- **By the cosine and the sine.** -/
theorem polar_close {fs fc : Binary64 → Binary64} (hs : Sin.SinSpec64CR fs)
    (hc : Cos.CosSpec64CR fc) {r1 r2 N T : Binary64} {R1 R2 ν β : ℝ} (F : Facs r1 r2 N R1 R2 ν)
    (hT : Rel T β uu) (gT : Rg 453 β) (hβ : 0 ≤ β) (hp : β / ν ≤ Real.pi / 3) :
    Res (r1 * fc (T / N) * r2) (R1 * Real.cos (β / ν) * R2) ∧
      Res (r1 * fs (T / N) * r2) (R1 * Real.sin (β / ν) * R2) := by
  have hν0 : 0 < ν := by linarith only [F.ν1]
  have hR1 : 0 < R1 := lt_of_lt_of_le (by positivity) F.g1.1
  have gν : Rg 64 ν := .inr (by
    rw [abs_of_pos hν0]; exact ⟨le_trans (by norm_num) F.ν1, F.ν2⟩)
  have g := gT.div gν
  have h1 : Rel (T / N) (β / ν) (3 * uu + 2 ^ (-90 : ℤ)) :=
    hT.div F.hN hν0.ne' (by norm_num [uu]) (by norm_num [uu]) (g.nml (by norm_num))
      (by norm_num [uu])
  have hφ : 0 ≤ β / ν := div_nonneg hβ hν0.le
  generalize β / ν = φ at *
  have h2 := h1.2
  rw [abs_of_nonneg hφ] at h2
  obtain ⟨c1, c2⟩ := cos_pert' (by positivity) (by norm_num [uu]) hφ hp h2
  have s1 := sin_pert (by positivity) hφ hp h2
  have s2 := sin_ge_half hφ hp
  have C : Rel (fc (T / N)) (Real.cos φ) (13 / 2 * uu) :=
    rel_trans (rel_cos hc h1.1) c1 (by positivity) (by norm_num [uu])
  have S : Rel (fs (T / N)) (Real.sin φ) (71 / 10 * uu) :=
    rel_trans (rel_sin hs h1.1) s1 (by positivity) (by norm_num [uu])
  have gR : Rg 474 R1 := .inr (by rw [abs_of_pos hR1]; exact F.g1)
  have gC : Rg 1 (Real.cos φ) := .inr (by
    rw [abs_of_nonneg (by linarith only [c2])]
    exact ⟨by linarith only [c2], (Real.cos_le_one _).trans (by norm_num)⟩)
  have gS : Rg 518 (Real.sin φ) := by
    rcases g with g | g
    · left; rw [g, Real.sin_zero]
    · right
      rw [abs_of_nonneg hφ] at g
      refine ⟨?_, (Real.abs_sin_le_one _).trans (one_le_pow₀ (by norm_num))⟩
      rw [abs_of_nonneg (by linarith only [s2, hφ])]
      refine le_trans (le_trans ?_ (div_le_div_of_nonneg_right g.1 (by norm_num))) s2
      rw [div_div, ← pow_succ]
  have mC : Rel (r1 * fc (T / N)) (R1 * Real.cos φ) (53 / 5 * uu) :=
    F.h1.mul C (by positivity) (by norm_num [uu]) ((gR.mul gC).nml (by norm_num)) (by norm_num [uu])
  have mS : Rel (r1 * fs (T / N)) (R1 * Real.sin φ) (56 / 5 * uu) :=
    F.h1.mul S (by positivity) (by norm_num [uu]) ((gR.mul gS).nml (by norm_num)) (by norm_num [uu])
  exact ⟨res_mul mC F.h2 F.p2.ne' (by positivity) (by positivity) (by norm_num [uu]) (by norm_num [uu]),
    res_mul mS F.h2 F.p2.ne' (by positivity) (by positivity) (by norm_num [uu]) (by norm_num [uu])⟩

end Mathri.Complex.Rootn
