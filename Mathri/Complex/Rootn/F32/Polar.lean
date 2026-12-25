/-
The polar form of the root of a complex binary32 in binary64: the argument (`theta_near`), its
quotient by `|n|`, the modulus `exp(log(hypot(x, y))/n)` (`modulus_rel`), and the products
(`polar_near`), each within `2^-40` of its value, relatively.
-/
module

public import Mathri.Complex.Rootn.Real
public import Mathri.Complex.Rootn.Err
public import Mathri.Complex.Sqrt.Sign
public import Mathri.Complex.Sinh.Rel
public import Mathri.Log.Spec
public import Mathri.Exp.Spec
import Mathri.Complex.Exp.Special
import Mathri.Complex.Log.Real
import Mathri.Complex.Log.F32.Arg
import Mathri.F64.Exact
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Complex.Rootn

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val extF zero64 cvt64F)
open Mathri.Real (atan2R)
open Hypot (norm)

/-- `|n|` in binary64. -/
def nabs (n : BitVec 64) : Binary64 := abs64F (cvt64F n)

theorem int_range (n : BitVec 64) (hn : n.toInt ≠ 0) :
    (1 : ℝ) ≤ |(n.toInt : ℝ)| ∧ |(n.toInt : ℝ)| ≤ 2 ^ 64 := by
  have h1 := BitVec.toInt_lt (x := n)
  have h2 := BitVec.le_toInt (x := n)
  rw [← Int.cast_abs]
  constructor
  · exact_mod_cast Int.one_le_abs hn
  · have : |n.toInt| ≤ 2 ^ 64 := by
      rw [abs_le]; constructor <;> push_cast at h1 h2 <;> omega
    exact_mod_cast this

theorem cvt_rel {n : BitVec 64} (hn : n.toInt ≠ 0) :
    Rel (cvt64F n) (n.toInt : ℝ) uu ∧ Nr 1 64 (nabs n) |(n.toInt : ℝ)| := by
  obtain ⟨h1, h2⟩ := int_range n hn
  have h := Rel.of_rn (F64.cvt64_spec n) (.inr (le_trans
    (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) h1))
  have hU : uu ≤ (1 : ℕ) * U := by rw [uu_eq]; unfold U; norm_num
  exact ⟨h, (h.mono hU).absF (.inr ⟨le_trans (by norm_num) h1, h2⟩)⟩

/-! ## The argument -/

/-- `arg(x + i|y|)`, computed. -/
theorem theta_near {f : Binary64 → Binary64 → Binary64} (hf : Atan2.Atan2Spec64CR f)
    {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hz : ¬ (F32.val x = 0 ∧ F32.val y = 0)) :
    Rel (f (abs64F (extF y)) (extF x)) (Complex.arg ⟨F32.val x, |F32.val y|⟩) (2 ^ (-40 : ℤ)) ∧
      Rg 300 (Complex.arg ⟨F32.val x, |F32.val y|⟩) := by
  obtain ⟨fx, vx⟩ := F64.ext_spec hx
  obtain ⟨⟨fY, -⟩, -, -⟩ := ext_abs hy
  have vY : val (abs64F (extF y)) = |F32.val y| := by
    rw [(abs64F_spec (F64.ext_spec hy).1).2, (F64.ext_spec hy).2]
  have pY : ExecFloat.Binary.toNatBits (abs64F (extF y)) < 2 ^ 63 := abs64F_pz _
  have nX := F64.not_nan_of_fin fx
  obtain ⟨-, e1, e2, -, -⟩ := hf.2
  have hw := Log.at_word false
  have k1 : (1 : ℝ) / 2 ^ 300 ≤ 1 :=
    (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have k4 : (4 : ℝ) ≤ 2 ^ 300 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have hd : ¬ decide (Atan2.a2w64.sgn ≤ ExecFloat.Binary.toNatBits (abs64F (extF y))) = true :=
    fun h' => absurd (of_decide_eq_true h') (not_le.2 pY)
  -- the words of `π` and `π/2`
  have word : ∀ w θ, (w = Atan2.a2w64.pi ∧ θ = Real.pi) ∨ (w = Atan2.a2w64.pi2 ∧ θ = Real.pi / 2) →
      Rel (ExecFloat.Binary.ofNatBits (if decide (Atan2.a2w64.sgn ≤
        ExecFloat.Binary.toNatBits (abs64F (extF y))) = true then w + Atan2.a2w64.sgn else w)) θ
        (2 ^ (-40 : ℤ)) := by
    intro w θ h
    rw [ite_eq_right hd]
    have := hw w θ (h.imp id .inl)
    simpa [Log.sgW] using this
  by_cases y0 : F32.val y = 0
  · have h : f (abs64F (extF y)) (extF x) =
        if decide (Atan2.a2w64.sgn ≤ ExecFloat.Binary.toNatBits (extF x)) = true then
          ExecFloat.Binary.ofNatBits (if decide (Atan2.a2w64.sgn ≤
            ExecFloat.Binary.toNatBits (abs64F (extF y))) = true then Atan2.a2w64.pi + Atan2.a2w64.sgn
              else Atan2.a2w64.pi)
        else abs64F (extF y) := e1 _ _ fY (vY.trans (by rw [y0, abs_zero])) nX
    rw [y0, abs_zero]
    have x0 : F32.val x ≠ 0 := fun h' => hz ⟨h', y0⟩
    obtain ⟨s1, s2, -, -⟩ := F64.val_word_sign _ fx
    rw [vx] at s1 s2
    rcases lt_or_gt_of_ne x0 with hlt | hgt
    · have e : Complex.arg ⟨F32.val x, 0⟩ = Real.pi := Complex.arg_eq_pi_iff.2 ⟨hlt, rfl⟩
      have hn : Atan2.a2w64.sgn ≤ ExecFloat.Binary.toNatBits (extF x) := by
        by_contra hc; exact absurd (s1 (not_le.1 hc)) (not_le.2 hlt)
      rw [e, h, ite_eq_left (decide_eq_true hn)]
      refine ⟨word _ _ (.inl ⟨rfl, rfl⟩), .inr ?_⟩
      rw [abs_of_pos Real.pi_pos]
      exact ⟨k1.trans (by linarith only [p3]), p4.trans k4⟩
    · have e : Complex.arg ⟨F32.val x, 0⟩ = 0 := Complex.arg_eq_zero_iff.2 ⟨hgt.le, rfl⟩
      have hn : ¬ decide (Atan2.a2w64.sgn ≤ ExecFloat.Binary.toNatBits (extF x)) = true :=
        fun h' => absurd (s2 (of_decide_eq_true h')) (not_le.2 hgt)
      rw [e, h, ite_eq_right hn]
      exact ⟨⟨fY, by rw [vY, y0]; simp⟩, .inl rfl⟩
  · have hY0 : 0 < |F32.val y| := abs_pos.2 y0
    by_cases x0 : F32.val x = 0
    · have h : f (abs64F (extF y)) (extF x) =
          ExecFloat.Binary.ofNatBits (if decide (Atan2.a2w64.sgn ≤
            ExecFloat.Binary.toNatBits (abs64F (extF y))) = true then Atan2.a2w64.pi2 + Atan2.a2w64.sgn
              else Atan2.a2w64.pi2) := e2 _ _ fY (by rw [vY]; exact hY0.ne') fx (vx.trans x0)
      have e : Complex.arg ⟨F32.val x, |F32.val y|⟩ = Real.pi / 2 :=
        Complex.arg_eq_pi_div_two_iff.2 ⟨x0, hY0⟩
      rw [e, h]
      refine ⟨word _ _ (.inr ⟨rfl, rfl⟩), .inr ?_⟩
      rw [abs_of_pos (by linarith only [p3])]
      exact ⟨k1.trans (by linarith only [p3]), le_trans (by linarith only [p4, p3]) k4⟩
    · have lo := (rg32 hy).resolve_left y0
      have hlt : |F32.val x| ≤ 2 ^ 130 := by
        refine (Formats.BinaryInterchange.Model.abs_toReal_le_posMaxFinite_of_isFinite
          (ExecFloat.Binary.toModel x) hx).trans (F32.posMax_eq.trans_le ?_)
        norm_num
      have := Log.at_rel hf fY fx (by rw [vY]; exact hY0.ne') (by rwa [vx])
        (by rw [vY, abs_abs]; exact lo.1) (by rw [vx]; exact hlt)
      rw [vY, vx, ← Log.arg_eq_atan2R x0] at this
      refine ⟨this.2.mono (zpow_le_zpow_right₀ (by norm_num) (by norm_num)), .inr ⟨this.1, ?_⟩⟩
      rw [abs_of_nonneg (arg_abs_nonneg _ _)]
      exact (Complex.arg_le_pi _).trans (p4.trans k4)

/-- For `|n| ≥ 3` the argument of the root is at most `π/3`. -/
theorem rootA_le {x y : ℝ} {n : ℤ} (hn : 3 ≤ |(n : ℝ)|) : rootA x y n ≤ Real.pi / 3 := by
  unfold rootA
  exact div_le_div₀ Real.pi_pos.le (Complex.arg_le_pi _) (by norm_num) hn

/-! ## The modulus -/

/-- The quotient of a logarithm with a small absolute error by a rounded `n`. -/
theorem div_quot {a b l ν : ℝ} (hn : 3 ≤ |ν|) (hb : |b - ν| ≤ uu * |ν|) (ha : |a - l| ≤ 1 / 2 ^ 45)
    (hl : |l| ≤ 105) : b ≠ 0 ∧ |a / b - l / ν| ≤ 1 / 2 ^ 44 := by
  have hν0 : ν ≠ 0 := by rintro rfl; norm_num at hn
  rw [uu_eq] at hb
  have h1 : 2 ≤ |b| := by
    have := abs_sub_abs_le_abs_sub ν b
    rw [abs_sub_comm] at this
    linarith only [this, hb, hn]
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at h1
  refine ⟨hb0, ?_⟩
  have e : a / b - l / ν = ((a - l) + l * ((ν - b) / ν)) / b := by field_simp; ring
  have h2 : |(ν - b) / ν| ≤ 1 / 9007199254740992 := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 hν0), abs_sub_comm]; exact hb
  have h3 : |l * ((ν - b) / ν)| ≤ 105 * (1 / 9007199254740992) := by
    rw [abs_mul]; exact mul_le_mul hl h2 (abs_nonneg _) (by norm_num)
  have h4 := abs_add_le (a - l) (l * ((ν - b) / ν))
  rw [e, abs_div, div_le_iff₀ (by linarith only [h1])]
  have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 ^ 44 by positivity)
  linarith only [ha, h3, h4, h5]

/-- `exp(log(h)/n)`, `h` the computed `hypot(x, y)`. -/
theorem modulus_rel {fh : Binary64 → Binary64 → Binary64} {fl fe : Binary64 → Binary64}
    (hh : Hypot.HypotSpec64CR fh) (hl : _root_.Mathri.Log.LogSpec64CR fl)
    (he : _root_.Mathri.Exp.ExpSpec64CR fe)
    {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hz : ¬ (F32.val x = 0 ∧ F32.val y = 0))
    {n : BitVec 64} (hn : 3 ≤ |(n.toInt : ℝ)|) :
    Rel (fe (fl (fh (extF x) (abs64F (extF y))) / cvt64F n)) (rootR (F32.val x) (F32.val y) n.toInt)
        (2 ^ (-40 : ℤ)) ∧
      1 / 2 ^ 60 ≤ rootR (F32.val x) (F32.val y) n.toInt ∧
      rootR (F32.val x) (F32.val y) n.toInt ≤ 2 ^ 60 := by
  have hn0 : n.toInt ≠ 0 := by rintro h; rw [h] at hn; norm_num at hn
  have hX : Rel (extF x) (F32.val x) ((0 : ℕ) * U) := by
    obtain ⟨h1, h2⟩ := F64.ext_spec hx
    exact ⟨h1, by rw [h2]; simp⟩
  have h1 := hypot_near hh hX (ext_abs hy).rel (rg32 hx) (ext_abs hy).rg (by norm_num) (by norm_num)
  rw [norm_abs] at h1
  generalize fh (extF x) (abs64F (extF y)) = H at h1 ⊢
  have hN : 0 < norm (F32.val x) (F32.val y) := by
    refine lt_of_le_of_ne h1.nn fun h => hz ?_
    have a := abs_le_norm (F32.val x) (F32.val y)
    have b := abs_le_norm' (F32.val x) (F32.val y)
    rw [← h] at a b
    exact ⟨abs_nonpos_iff.1 a, abs_nonpos_iff.1 b⟩
  obtain ⟨g1, g2⟩ := h1.rg.resolve_left hN.ne'
  have hH := (h1.pos_iff (by norm_num)).2 hN
  have hrel := h1.rel.2
  unfold rootR
  generalize norm (F32.val x) (F32.val y) = N at *
  rw [abs_of_pos hN] at g1 g2 hrel
  -- the logarithm
  have hU : ((0 + 1 : ℕ) : ℝ) * U ≤ 1 / 2 ^ 52 := by unfold U; norm_num
  have hlog : |Real.log (val H) - Real.log N| ≤ 1 / 2 ^ 51 := by
    rw [← Real.log_div hH.ne' hN.ne']
    refine (Log.abs_log_le (e := 1 / 2 ^ 52) ?_ (by norm_num)).trans (by norm_num)
    rw [div_sub_one hN.ne', abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact hrel.trans (mul_le_mul_of_nonneg_right hU hN.le)
  have hL : |Real.log N| ≤ 105 := by
    have l2 := Real.log_two_lt_d9
    have l2' := Real.log_two_gt_d9
    have a1 : Real.log N ≤ 150 * Real.log 2 := by
      have := Real.log_le_log hN g2
      rwa [Real.log_pow] at this
    have a2 : -(150 * Real.log 2) ≤ Real.log N := by
      have := Real.log_le_log (by positivity) g1
      rw [one_div, Real.log_inv, Real.log_pow] at this
      exact this
    rw [abs_le]; constructor <;> linarith only [a1, a2, l2, l2']
  obtain ⟨l1, l3⟩ := hl.1 H h1.rel.1 hH
  have l4 := rn_abs_err ⟨l1, l3⟩
  generalize fl H = L at l1 l4 ⊢
  have hd : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 ^ 60 := by
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have l5 : |val L - Real.log N| ≤ 1 / 2 ^ 45 := by
    have a := abs_sub_le (val L) (Real.log (val H)) (Real.log N)
    have b := abs_sub_abs_le_abs_sub (Real.log (val H)) (Real.log N)
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at l4
    generalize (2 : ℝ) ^ (-1074 : ℤ) = d at l4 hd
    linarith only [a, b, l4, hd, hlog, hL]
  -- the quotient
  obtain ⟨c1, c2⟩ := (cvt_rel hn0).1
  generalize cvt64F n = B at c1 c2 ⊢
  generalize Real.log N = l at *
  have hq := div_quot hn c2 l5 hL
  have hb0 : val B ≠ 0 := hq.1
  have hqle : |val L / val B| ≤ 40 := by
    have a := abs_sub_abs_le_abs_sub (val L / val B) (l / n.toInt)
    have b : |l / n.toInt| ≤ 35 := by
      rw [abs_div, div_le_iff₀ (by linarith only [hn])]
      linarith only [hL, hn]
    linarith only [a, b, hq.2]
  have hr35 : |l / n.toInt| ≤ 35 := by
    rw [abs_div, div_le_iff₀ (by linarith only [hn])]
    linarith only [hL, hn]
  have fq := F64.div_ok l1 c1 hb0 (hqle.trans (by norm_num))
  have hq2 := rn_abs_err fq
  have hq3 : |val (L / B) - l / n.toInt| ≤ 1 / 2 ^ 42 := by
    have a := abs_sub_le (val (L / B)) (val L / val B) (l / n.toInt)
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hq2
    have b := hq.2
    generalize (2 : ℝ) ^ (-1074 : ℤ) = d at hq2 hd
    linarith only [a, b, hq2, hd, hqle]
  have hE := Exp.exp_rel he fq.1 (by
    have a := abs_sub_abs_le_abs_sub (val (L / B)) (l / n.toInt)
    have : (1 : ℝ) / 2 ^ 42 ≤ 1 := by norm_num
    linarith only [a, hr35, hq3, this])
  refine ⟨rel_trans hE (exp_pert (by norm_num) hq3) (by positivity) (by norm_num [uu]), ?_, ?_⟩
  · have := exp_le_two_pow 60 (a := -(l / n.toInt)) (by
      norm_num; linarith only [(abs_le.1 hr35).1])
    rw [Real.exp_neg] at this
    rw [one_div]; exact inv_le_of_inv_le₀ (Real.exp_pos _) this
  · exact exp_le_two_pow 60 (by norm_num; linarith only [(abs_le.1 hr35).2])

/-! ## The products -/

/-- The parts for `|n| ≥ 3`: `m` is near the modulus, `t` near `arg(x + i|y|)`. -/
theorem polar_near {fs fc : Binary64 → Binary64} (hs : Sin.SinSpec64CR fs) (hc : Cos.CosSpec64CR fc)
    {m t N : Binary64} {R θ ν : ℝ} (hm : Rel m R (2 ^ (-40 : ℤ))) (hR1 : 1 / 2 ^ 60 ≤ R)
    (hR2 : R ≤ 2 ^ 60) (ht : Rel t θ (2 ^ (-40 : ℤ))) (hθ : 0 ≤ θ) (hθg : Rg 300 θ)
    (hN : Nr 1 64 N ν) (hν : 3 ≤ ν) (hp : θ / ν ≤ Real.pi / 3) :
    Rel (m * fc (t / N)) (R * Real.cos (θ / ν)) (2 ^ (-30 : ℤ)) ∧
      Rel (m * fs (t / N)) (R * Real.sin (θ / ν)) (2 ^ (-30 : ℤ)) := by
  have hν0 : 0 < ν := by linarith only [hν]
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR1
  have hNu : ((1 : ℕ) : ℝ) * U ≤ 2 ^ (-40 : ℤ) := by unfold U; norm_num
  have g := hθg.div hN.rg
  have h1 : Rel (t / N) (θ / ν) (2 ^ (-38 : ℤ)) :=
    ht.div (hN.rel.mono hNu) hν0.ne' (by norm_num) (by norm_num) (g.nml (by norm_num)) (by norm_num)
  have hφ : 0 ≤ θ / ν := div_nonneg hθ hν0.le
  generalize θ / ν = φ at *
  have h2 := h1.2
  rw [abs_of_nonneg hφ] at h2
  obtain ⟨c1, c2⟩ := cos_pert (by positivity) hφ hp h2
  have s1 := sin_pert (by positivity) hφ hp h2
  have s2 := sin_ge_half hφ hp
  have C : Rel (fc (t / N)) (Real.cos φ) (2 ^ (-36 : ℤ)) :=
    rel_trans (rel_cos hc h1.1) c1 (by positivity) (by norm_num [uu])
  have S : Rel (fs (t / N)) (Real.sin φ) (2 ^ (-36 : ℤ)) :=
    rel_trans (rel_sin hs h1.1) s1 (by positivity) (by norm_num [uu])
  have gR : Rg 60 R := .inr (by rw [abs_of_pos hR0]; exact ⟨hR1, hR2⟩)
  have gC : Rg 1 (Real.cos φ) := .inr (by
    rw [abs_of_nonneg (by linarith only [c2])]
    exact ⟨by linarith only [c2], (Real.cos_le_one _).trans (by norm_num)⟩)
  have gS : Rg 365 (Real.sin φ) := by
    rcases g with g | g
    · left; rw [g, Real.sin_zero]
    · right
      rw [abs_of_nonneg hφ] at g
      refine ⟨?_, (Real.abs_sin_le_one _).trans (one_le_pow₀ (by norm_num))⟩
      rw [abs_of_nonneg (by linarith only [s2, hφ])]
      refine le_trans (le_trans ?_ (div_le_div_of_nonneg_right g.1 (by norm_num))) s2
      rw [div_div, ← pow_succ]
  exact ⟨hm.mul C (by positivity) (by norm_num) ((gR.mul gC).nml (by norm_num)) (by norm_num),
    hm.mul S (by positivity) (by norm_num) ((gR.mul gS).nml (by norm_num)) (by norm_num)⟩

end Mathri.Complex.Rootn
