/-
`csinpif_pe0` and `ccospif_pe0`: the programs of `sinh(πw)` and `cosh(πw)` (`Mathri.Complex.Pi.F32.Core`) at
`w = y + ix` and `w = -y + ix`, the parts of the first swapped.
-/
module

public import Mathri.Complex.Pi.F32.Core
import Mathri.F64.Exact
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Complex.Pi

open Mathri.IR FloatLib.Floats Mathri.Complex.Sinh
open Mathri.F64 (Fin64 val rndF extF inf64 ninf64 zero64)

/-- `sinh(π(u + iv))`; `s` is `sinpi` and `c` is `cospi`. -/
def csinhpifFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s c : Mathri.Pi.CertifiedPi64) : Fn2I where
  name := "mathri_csinhpif_pe0"
  body := shellE "mathri_csinhpif_special" (mainPiE sh.fn c.fn ch.fn s.fn) (sinhPiSpecial s.fn c.fn)

/-- `cosh(π(u + iv))`. -/
def ccoshpifFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s c : Mathri.Pi.CertifiedPi64) : Fn2I where
  name := "mathri_ccoshpif_pe0"
  body := shellE "mathri_ccoshpif_special" (mainPiE ch.fn c.fn sh.fn s.fn) (coshPiSpecial s.fn c.fn)

def csinpifFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s c : Mathri.Pi.CertifiedPi64) : Fn2I :=
  swapFn32 "mathri_csinpif_pe0" (csinhpifFn sh ch s c)

def ccospifFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s c : Mathri.Pi.CertifiedPi64) : Fn2I :=
  negFn32 "mathri_ccospif_pe0" (ccoshpifFn sh ch s c)

/-! ## The special arms -/

section

variable (s c : Fn1D)

open Classical in
theorem sinhPiSpecial_ev (x y : Binary32) :
    (Zero32 y → ev x y (sinhPiSpecial s c) = (x, y)) ∧
    (F32.Fin32 y → F32.val y ≠ 0 → ev x y (sinhPiSpecial s c) =
      (rndF (if Zero64 (c.run (extF y)) then c.run (extF y) else extF x * c.run (extF y)),
        rndF (if Zero64 (s.run (extF y)) then s.run (extF y) else
          extF x * extF x * s.run (extF y)))) ∧
    (¬ F32.Fin32 y → ev x y (sinhPiSpecial s c) =
      (if Zero32 x then x else if F32.Fin32 x then y - y else x, y - y)) := by
  refine special_ev _ x y _ _ _ _ _ _ rfl rfl ?_ ?_
  · let ρ : Env [.f64, .f64, .f64, .f64, .f32, .f32] := .cons (t := .f64) (s.run (extF y))
      (.cons (t := .f64) (c.run (extF y)) (.cons (t := .f64) (extF y) (.cons (t := .f64) (extF x)
        (env x y))))
    have h1 := isZero64E_iff (ρ := ρ) (v# 1)
    have h2 := isZero64E_iff (ρ := ρ) (v# 0)
    change (rndF (if (isZero64E (v# 1)).eval ρ = true then _ else _),
      rndF (if (isZero64E (v# 0)).eval ρ = true then _ else _)) = _
    exact congrArg₂ (fun a b => (rndF a, rndF b)) (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)
  · have h1 := isFinE_iff (ρ := env3 x y) (v# 2)
    have h2 := isZeroE_iff (ρ := env3 x y) (v# 2)
    change (if (isZeroE (v# 2)).eval (env3 x y) = true then x else
      if (isFinE (v# 2)).eval (env3 x y) = true then y - y else x,
      y - y) = _
    exact congrArg (·, y - y) (if_congr h2 rfl (if_congr h1 rfl rfl))

open Classical in
theorem coshPiSpecial_ev (x y : Binary32) :
    (Zero32 y → ev x y (coshPiSpecial s c) =
      (x * x, if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then -y else y)) ∧
    (F32.Fin32 y → F32.val y ≠ 0 → ev x y (coshPiSpecial s c) =
      (rndF (if Zero64 (c.run (extF y)) then c.run (extF y) else extF x * extF x * c.run (extF y)),
        rndF (if Zero64 (s.run (extF y)) then s.run (extF y) else extF x * s.run (extF y)))) ∧
    (¬ F32.Fin32 y → ev x y (coshPiSpecial s c) =
      (if F32.Fin32 x then y - y else x * x, if Zero32 x then x else y - y)) := by
  refine special_ev _ x y _ _ _ _ _ _ rfl ?_ ?_ ?_
  · have h1 := isNegE_iff (ρ := env x y) (v# 1)
    change (x * x, if (isNegE (v# 1)).eval (env x y) = true then -y else y) = _
    exact congrArg (x * x, ·) (if_congr h1 rfl rfl)
  · let ρ : Env [.f64, .f64, .f64, .f64, .f32, .f32] := .cons (t := .f64) (s.run (extF y))
      (.cons (t := .f64) (c.run (extF y)) (.cons (t := .f64) (extF y) (.cons (t := .f64) (extF x)
        (env x y))))
    have h1 := isZero64E_iff (ρ := ρ) (v# 1)
    have h2 := isZero64E_iff (ρ := ρ) (v# 0)
    change (rndF (if (isZero64E (v# 1)).eval ρ = true then _ else _),
      rndF (if (isZero64E (v# 0)).eval ρ = true then _ else _)) = _
    exact congrArg₂ (fun a b => (rndF a, rndF b)) (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)
  · have h1 := isFinE_iff (ρ := env3 x y) (v# 2)
    have h2 := isZeroE_iff (ρ := env3 x y) (v# 2)
    change (if (isFinE (v# 2)).eval (env3 x y) = true then y - y else
      x * x, if (isZeroE (v# 2)).eval (env3 x y) = true then x else
      y - y) = _
    exact congrArg₂ Prod.mk (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)

end

section

variable (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
  (s c : Mathri.Pi.CertifiedPi64)

private theorem sinh_fin {u v : Binary32} (hu : F32.Fin32 u) (hv : F32.Fin32 v) :
    (csinhpifFn sh ch s c).run u v = (rndF (sh.fn.run (argF u) * c.fn.run (extF v)),
      rndF (ch.fn.run (argF u) * s.fn.run (extF v))) :=
  (shellE_fin u v _ _ (sinhPiSpecial s.fn c.fn) hu hv).trans (mainPiE_ev u v sh.fn c.fn ch.fn s.fn)

private theorem cosh_fin {u v : Binary32} (hu : F32.Fin32 u) (hv : F32.Fin32 v) :
    (ccoshpifFn sh ch s c).run u v = (rndF (ch.fn.run (argF u) * c.fn.run (extF v)),
      rndF (sh.fn.run (argF u) * s.fn.run (extF v))) :=
  (shellE_fin u v _ _ (coshPiSpecial s.fn c.fn) hu hv).trans (mainPiE_ev u v ch.fn c.fn sh.fn s.fn)

private theorem sinh_run {x y : Binary32} (h : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (csinhpifFn sh ch s c).run x y = ev x y (sinhPiSpecial s.fn c.fn) := shellE_not x y _ _ _ h

private theorem cosh_run {x y : Binary32} (h : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (ccoshpifFn sh ch s c).run x y = ev x y (coshPiSpecial s.fn c.fn) := shellE_not x y _ _ _ h

/-- `πu = ±0` at `u = ±0`. -/
private theorem arg_zero {u : Binary32} (h : Zero32 u) :
    argF u = extF u ∧ (extF u = zero64 ∨ extF u = nzero64) ∧ rndF (extF u) = u := by
  have hp : 0 < val piH := by rw [piH_spec.2]; norm_num
  rcases eq_zero32 h.1 h.2 with rfl | rfl
  · rw [ext_zero.1]
    refine ⟨?_, .inl rfl, rnd_zero.1⟩
    unfold argF
    rw [ext_zero.1, show cutPi zero64 = zero64 by decide]
    exact (pos_mul_zero piH_spec.1 hp (.inl rfl)).1
  · rw [ext_zero.2]
    refine ⟨?_, .inr rfl, rnd_zero.2⟩
    unfold argF
    rw [ext_zero.2, show cutPi nzero64 = nzero64 by decide]
    exact (pos_mul_zero piH_spec.1 hp (.inr rfl)).1

private theorem sinh_at_zero {u : Binary32} (h : Zero32 u) : sh.fn.run (argF u) = extF u := by
  rw [(arg_zero h).1]
  obtain ⟨f, v⟩ := zero_of_cases (arg_zero h).2.1
  exact sh.sound.2.2.2.2.2.2 _ f v

private theorem cosh_pos {u : Binary32} (hu : F32.Fin32 u) : 0 < val (ch.fn.run (argF u)) :=
  rel_pos (rel_ch hu ch) (by norm_num) (Real.cosh_pos _)

variable (hs : IsSin s) (hc : IsCos c)

section
include hs

private theorem rel_s {v : Binary32} (hv : F32.Fin32 v) :
    Rel (s.fn.run (extF v)) (Real.sin (Real.pi * F32.val v)) uu := by
  obtain ⟨f, e⟩ := F64.ext_spec hv
  rw [← e]
  refine rel_sinpi hs.sound f ?_
  by_cases h0 : F32.val v = 0
  · exact .inl (e.trans h0)
  · right; rw [e]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (min32 hv h0)

omit hs in
private theorem sin_0 {v : Binary32} (hv : F32.Fin32 v) :
    Real.sin (Real.pi * F32.val v) = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |Real.sin (Real.pi * F32.val v)| := by
  obtain ⟨f, e⟩ := F64.ext_spec hv
  by_cases hi : ∃ n : ℤ, F32.val v = n
  · obtain ⟨n, hn⟩ := hi
    left; rw [hn, sin_pi_int]
  · push Not at hi
    right
    have h1 := sin_pi_lower (F64.onGrid_val f) (by rw [e]; exact hi)
    rw [e] at h1
    refine le_trans (le_min ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) h1
    have h2 := min32 hv (fun h => hi 0 (by rw [h, Int.cast_zero]))
    have h3 : (2 : ℝ) ^ (-150 : ℤ) ≤ 2 ^ (-149 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h2, h3, abs_nonneg (F32.val v)]

private theorem s_int {v : Binary32} (hv : F32.Fin32 v) {n : ℤ} (hn : F32.val v = n) :
    (s.fn.run (extF v) = zero64 ∨ s.fn.run (extF v) = nzero64) ∧
      rndF (s.fn.run (extF v)) = ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf32 v) := by
  obtain ⟨f, e⟩ := F64.ext_spec hv
  rw [sinpi_int hs.sound f (e.trans hn)]
  exact ⟨zeroOf64_cases _, zeroOf_ext hv⟩

end

section
include hc

private theorem rel_c {v : Binary32} (hv : F32.Fin32 v) :
    Rel (c.fn.run (extF v)) (Real.cos (Real.pi * F32.val v)) uu := by
  obtain ⟨f, e⟩ := F64.ext_spec hv
  rw [← e]
  exact rel_cospi hc.sound f

omit hc in
private theorem cos_0 {v : Binary32} (hv : F32.Fin32 v) :
    Real.cos (Real.pi * F32.val v) = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |Real.cos (Real.pi * F32.val v)| := by
  obtain ⟨f, e⟩ := F64.ext_spec hv
  by_cases hi : ∃ n : ℤ, F32.val v = n + 1 / 2
  · obtain ⟨n, hn⟩ := hi
    left; rw [hn, cos_pi_half]
  · push Not at hi
    right
    have h1 := cos_pi_lower (F64.onGrid_val f) (by rw [e]; exact hi)
    rw [e] at h1
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h1

private theorem c_half {v : Binary32} (hv : F32.Fin32 v) {n : ℤ} (hn : F32.val v = n + 1 / 2) :
    val (c.fn.run (extF v)) = 0 := by
  have := rel_c c hc hv
  rw [hn, cos_pi_half] at this
  exact val_rel_zero this

private theorem c_one {v : Binary32} (hv : Zero32 v) :
    Fin64 (c.fn.run (extF v)) ∧ val (c.fn.run (extF v)) = 1 := by
  obtain ⟨f, e⟩ := F64.ext_spec hv.1
  have := hc.sound.1 (extF v) f (fun n h => by
    rw [e, hv.2] at h
    have h2 : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith only [h]
    have h3 : 2 * n + 1 = 0 := by exact_mod_cast h2
    omega)
  rw [e, hv.2, mul_zero, Real.cos_zero] at this
  exact ⟨this.1, this.2.trans (F64.roundAt_of_onGrid F64.onGrid_one)⟩

end

/-! ## `sinh(πw)` and `cosh(πw)` -/

private theorem int_word {v : Binary32} (hv : Zero32 v) :
    (ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf32 v) : Binary32) = v := by
  rcases eq_zero32 hv.1 hv.2 with rfl | rfl <;> decide

section
include hs hc

theorem csinhpif_close {u v : Binary32} (hu : F32.Fin32 u) (hv : F32.Fin32 v) :
    Close32 ((csinhpifFn sh ch s c).run u v).1
        (Real.sinh (Real.pi * F32.val u) * Real.cos (Real.pi * F32.val v)) 0 ∧
      Close32 ((csinhpifFn sh ch s c).run u v).2
        (Real.cosh (Real.pi * F32.val u) * Real.sin (Real.pi * F32.val v)) 0 := by
  rw [sinh_fin sh ch s c hu hv]
  exact ⟨part_pi hu (.inl rfl) (rel_sh hu sh) (rel_c c hc hv) (Real.abs_cos_le_one _) (cos_0 hv),
    part_pi hu (.inr rfl) (rel_ch hu ch) (rel_s s hs hv) (Real.abs_sin_le_one _) (sin_0 hv)⟩

theorem ccoshpif_close {u v : Binary32} (hu : F32.Fin32 u) (hv : F32.Fin32 v) :
    Close32 ((ccoshpifFn sh ch s c).run u v).1
        (Real.cosh (Real.pi * F32.val u) * Real.cos (Real.pi * F32.val v)) 0 ∧
      Close32 ((ccoshpifFn sh ch s c).run u v).2
        (Real.sinh (Real.pi * F32.val u) * Real.sin (Real.pi * F32.val v)) 0 := by
  rw [cosh_fin sh ch s c hu hv]
  exact ⟨part_pi hu (.inr rfl) (rel_ch hu ch) (rel_c c hc hv) (Real.abs_cos_le_one _) (cos_0 hv),
    part_pi hu (.inl rfl) (rel_sh hu sh) (rel_s s hs hv) (Real.abs_sin_le_one _) (sin_0 hv)⟩

open Classical in
theorem csinhpif_ends : CsinhpiEnds32 (csinhpifFn sh ch s c).run := by
  have im_int : ∀ u v, F32.Fin32 u → F32.Fin32 v → ∀ n : ℤ, F32.val v = n →
      ((csinhpifFn sh ch s c).run u v).2 = ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf32 v) := by
    intro u v hu hv n hn
    obtain ⟨z1, z2⟩ := s_int s hs hv hn
    rw [sinh_fin sh ch s c hu hv, ← z2]
    exact congrArg rndF (pos_mul_zero (rel_ch hu ch).1 (cosh_pos ch hu) z1).1
  refine ⟨fun x y hy => ?_, fun y hy h0 => ?_, fun x y hy => ?_, fun x y hx hy => ?_,
    fun u v hu hv => ⟨fun n hn => ?_, im_int u v hu hv⟩⟩
  · by_cases hx : F32.Fin32 x
    · refine ⟨(im_int x y hx hy.1 0 (by rw [hy.2, Int.cast_zero])).trans (int_word hy), ?_,
        fun hn => absurd hx (F32.nan_not_fin hn)⟩
      rintro (h | h)
      · rw [sinh_fin sh ch s c hx hy.1]
        show rndF _ = x
        obtain ⟨g1, g2⟩ := c_one c hc hy
        rw [sinh_at_zero sh h, (pos_mul_zero g1 (by rw [g2]; norm_num) (arg_zero h).2.1).2,
          (arg_zero h).2.2]
      · exact absurd hx (not_fin_inf32 h)
    · rw [sinh_run sh ch s c (fun h => hx h.1), (sinhPiSpecial_ev s.fn c.fn x y).1 hy]
      exact ⟨rfl, fun _ => rfl, id⟩
  · have h1 := inf_part_z (rel_c c hc hy)
    have h2 := inf_part_z (rel_s s hs hy)
    rw [sinh_run sh ch s c (fun h => absurd h.1 (by decide)),
      sinh_run sh ch s c (fun h => absurd h.1 (by decide)),
      (sinhPiSpecial_ev s.fn c.fn _ y).2.1 hy h0, (sinhPiSpecial_ev s.fn c.fn _ y).2.1 hy h0,
      ext_sq_inf (.inl rfl), ext_sq_inf (.inr rfl), ext_inf.1, ext_inf.2]
    exact ⟨h1.1, h2.1, h1.2, h2.1⟩
  · rw [sinh_run sh ch s c (fun h => hy h.2), (sinhPiSpecial_ev s.fn c.fn x y).2.2 hy]
    refine ⟨nan_self_sub32 hy, ?_, fun hx h0 => ?_⟩
    · rintro (h | h)
      · exact ite_eq_left h
      · exact (ite_eq_right (not_zero_of_not_fin (not_fin_inf32 h))).trans (ite_eq_right (not_fin_inf32 h))
    · show NaN32 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2), ite_eq_left hx]; exact nan_self_sub32 hy
  · have hf := F32.nan_not_fin hx
    rw [sinh_run sh ch s c (fun h => hf h.1)]
    by_cases hy' : F32.Fin32 y
    · rw [(sinhPiSpecial_ev s.fn c.fn x y).2.1 hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨nan_part_z (rel_c c hc hy') (nan_ext hx) hy',
        nan_part_z (rel_s s hs hy') (nan_mul (.inl (nan_ext hx))) hy'⟩
    · rw [(sinhPiSpecial_ev s.fn c.fn x y).2.2 hy']
      refine ⟨⟨fun h => absurd h.1 hy', fun _ => ?_⟩, ⟨fun h => absurd h.1 hy', fun _ => nan_self_sub32 hy'⟩⟩
      show NaN32 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin hf), ite_eq_right hf]; exact hx
  · rw [sinh_fin sh ch s c hu hv]
    obtain ⟨m1, m2⟩ := mul_zero' (rel_sh hu sh).1 (rel_c c hc hv).1 (c_half c hc hv hn)
    exact rnd_zero' m1 m2

open Classical in
theorem ccoshpif_ends : CcoshpiEnds32 (ccoshpifFn sh ch s c).run := by
  refine ⟨fun x y hy => ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩, fun y hy h0 => ?_,
    fun x y hy => ?_, fun x y hx hy => ?_, fun u v hu hv => ⟨fun n hn => ?_, fun n hn => ?_⟩⟩
  · rw [cosh_fin sh ch s c hx.1 hy.1]
    have g1 : Fin64 (ch.fn.run (argF x)) ∧ val (ch.fn.run (argF x)) = 1 := by
      rw [(arg_zero hx).1]
      obtain ⟨f, v⟩ := zero_of_cases (arg_zero hx).2.1
      have := ch.sound.1 (extF x) f (by
        rw [v, Real.cosh_zero]; exact one_lt_pow₀ (by norm_num) (by norm_num))
      rw [v, Real.cosh_zero, F64.roundAt_of_onGrid F64.onGrid_one] at this
      exact this
    obtain ⟨g3, g4⟩ := one_part g1 (c_one c hc hy)
    refine ⟨g3, g4, ?_⟩
    show rndF _ = _
    have e : s.fn.run (extF y) = extF y := by
      obtain ⟨f, v⟩ := F64.ext_spec hy.1
      exact sinpi_zero hs.sound f (v.trans hy.2)
    rw [sinh_at_zero sh hx, e]
    rcases eq_zero32 hx.1 hx.2 with rfl | rfl <;> rcases eq_zero32 hy.1 hy.2 with rfl | rfl <;> decide
  · rw [cosh_run sh ch s c (fun h => not_fin_inf32 hx h.1), (coshPiSpecial_ev s.fn c.fn x y).1 hy]
    rcases hx with rfl | rfl <;> rcases eq_zero32 hy.1 hy.2 with rfl | rfl <;> decide
  · rw [cosh_run sh ch s c (fun h => F32.nan_not_fin hx h.1), (coshPiSpecial_ev s.fn c.fn x y).1 hy]
    refine ⟨nan_mul32 (.inl hx), ?_⟩
    show Zero32 (ite _ _ _)
    split_ifs
    · rcases eq_zero32 hy.1 hy.2 with rfl | rfl
      · rw [neg_zero32.1]; exact zero32_spec.2
      · rw [neg_zero32.2]; exact zero32_spec.1
    · exact hy
  · have h1 := inf_part_z (rel_c c hc hy)
    have h2 := inf_part_z (rel_s s hs hy)
    rw [cosh_run sh ch s c (fun h => absurd h.1 (by decide)),
      cosh_run sh ch s c (fun h => absurd h.1 (by decide)),
      (coshPiSpecial_ev s.fn c.fn _ y).2.1 hy h0, (coshPiSpecial_ev s.fn c.fn _ y).2.1 hy h0,
      ext_sq_inf (.inl rfl), ext_sq_inf (.inr rfl), ext_inf.1, ext_inf.2]
    exact ⟨h1.1, h2.1, h1.1, h2.2⟩
  · rw [cosh_run sh ch s c (fun h => hy h.2), (coshPiSpecial_ev s.fn c.fn x y).2.2 hy]
    refine ⟨fun hx => ⟨?_, ite_eq_left hx⟩, fun hx => ⟨?_, ?_⟩, fun hx h0 => ⟨?_, ?_⟩⟩
    · show NaN32 (ite _ _ _)
      rw [ite_eq_left hx.1]; exact nan_self_sub32 hy
    · show ite _ _ _ = _
      rw [ite_eq_right (not_fin_inf32 hx)]
      rcases hx with rfl | rfl <;> decide
    · show NaN32 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin (not_fin_inf32 hx))]; exact nan_self_sub32 hy
    · show NaN32 (ite _ _ _)
      rw [ite_eq_left hx]; exact nan_self_sub32 hy
    · show NaN32 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2)]; exact nan_self_sub32 hy
  · have hf := F32.nan_not_fin hx
    rw [cosh_run sh ch s c (fun h => hf h.1)]
    by_cases hy' : F32.Fin32 y
    · rw [(coshPiSpecial_ev s.fn c.fn x y).2.1 hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨nan_part_z (rel_c c hc hy') (nan_mul (.inl (nan_ext hx))) hy',
        nan_part_z (rel_s s hs hy') (nan_ext hx) hy'⟩
    · rw [(coshPiSpecial_ev s.fn c.fn x y).2.2 hy']
      refine ⟨⟨fun h => absurd h.1 hy', fun _ => ?_⟩, ⟨fun h => absurd h.1 hy', fun _ => ?_⟩⟩
      · show NaN32 (ite _ _ _)
        rw [ite_eq_right hf]; exact nan_mul32 (.inl hx)
      · show NaN32 (ite _ _ _)
        rw [ite_eq_right (not_zero_of_not_fin hf)]; exact nan_self_sub32 hy'
  · rw [cosh_fin sh ch s c hu hv]
    obtain ⟨m1, m2⟩ := mul_zero' (rel_ch hu ch).1 (rel_c c hc hv).1 (c_half c hc hv hn)
    exact rnd_zero' m1 m2
  · rw [cosh_fin sh ch s c hu hv]
    obtain ⟨z1, z2⟩ := zero_of_cases (s_int s hs hv hn).1
    obtain ⟨m1, m2⟩ := mul_zero' (rel_sh hu sh).1 z1 z2
    exact rnd_zero' m1 m2

end

/-! ## The certified programs -/

private theorem neg_neg' (y : Binary32) : - -y = y := by
  rw [← ExecFloat.Binary.ofModel_toModel (- -y), ExecFloat.Binary.toModel_neg,
    ExecFloat.Binary.toModel_neg, Formats.BinaryInterchange.Model.neg_neg,
    ExecFloat.Binary.ofModel_toModel]

theorem csinpif_run (x y : Binary32) :
    (csinpifFn sh ch s c).run x y = ((csinhpifFn sh ch s c).run y x).swap :=
  swapFn32_run _ _ x y

theorem ccospif_run (x y : Binary32) :
    (ccospifFn sh ch s c).run x y = (ccoshpifFn sh ch s c).run (-y) x :=
  negFn32_run _ _ x y

theorem csinpif_sound (hs : IsSin s) (hc : IsCos c) : CsinpiSpec32 (csinpifFn sh ch s c).run 0 := by
  refine ⟨fun x y hx hy => ?_, csinhpif_ends sh ch s c hs hc⟩
  have h := csinhpif_close sh ch s c hs hc hy hx
  rw [csinpif_run]
  unfold CClose32 c32
  rw [pi_mk, (csin_parts _ _).1, (csin_parts _ _).2]
  exact ⟨h.2, h.1⟩

theorem ccospif_sound (hs : IsSin s) (hc : IsCos c) : CcospiSpec32 (ccospifFn sh ch s c).run 0 := by
  constructor
  · intro x y hx hy
    have h := ccoshpif_close sh ch s c hs hc (F32.neg_fin hy) hx
    rw [ccospif_run]
    unfold CClose32 c32
    rw [pi_mk, (ccos_parts _ _).1, (ccos_parts _ _).2]
    rw [F32.val_neg hy, mul_neg, Real.cosh_neg, Real.sinh_neg, neg_mul] at h
    exact h
  · have e : (fun u v => (ccospifFn sh ch s c).run v (-u)) = (ccoshpifFn sh ch s c).run := by
      funext u v; rw [ccospif_run, neg_neg']
    rw [e]; exact ccoshpif_ends sh ch s c hs hc

def csinpifImpl (hs : IsSin s) (hc : IsCos c) : CImpl csinpif :=
  ⟨csinpifFn sh ch s c, 0, "Mathri.Complex.Pi.csinpif_sound", csinpif_sound sh ch s c hs hc⟩

def ccospifImpl (hs : IsSin s) (hc : IsCos c) : CImpl ccospif :=
  ⟨ccospifFn sh ch s c, 0, "Mathri.Complex.Pi.ccospif_sound", ccospif_sound sh ch s c hs hc⟩

end

end Mathri.Complex.Pi
