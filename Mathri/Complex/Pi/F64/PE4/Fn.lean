/-
`csinpi_pe4` and `ccospi_pe4`: `sin πz = -i·sinh(πw)` and `cos πz = cosh(πw)` (`Mathri.Complex.Pi.F64.PE4.Core`),
with the special values.
-/
module

public import Mathri.Complex.Pi.F64.PE4.Core
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Pi

open Mathri.IR FloatLib.Floats Mathri.Complex.Sinh
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)

section

variable (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
  (s c : Mathri.Pi.CertifiedPi64) (e : Exp.CertifiedExpCR)

section

variable (hs : IsSin s) (hc : IsCos c)
include hs hc

/-! ## The special values -/

omit hs hc in
private theorem int_word {v : Binary64} (hv : Zero64 v) :
    (ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf64 v) : Binary64) = v := by
  rcases eq_zero64 hv.1 hv.2 with rfl | rfl <;> decide

omit hs hc in
private theorem small_zero {u : Binary64} (h : Zero64 u) : ¬ c222 < signF (cutU u) (cutU u) := by
  rcases eq_zero64 h.1 h.2 with rfl | rfl <;> decide

omit hs hc in
private theorem signF_zero {a z : Binary64} (h : z = zero64 ∨ z = nzero64) :
    signF a z = zero64 ∨ signF a z = nzero64 := by
  unfold signF
  split_ifs
  · rcases h with rfl | rfl
    · right; exact neg_zero64.1
    · left; exact neg_zero64.2
  · exact h

open Classical in
theorem csinhpi_ends : CsinhpiEnds64 (csinhpiFn sh ch s c e).run := by
  have im_int : ∀ u v, Fin64 u → Fin64 v → ∀ n : ℤ, val v = n →
      ((csinhpiFn sh ch s c e).run u v).2 = ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf64 v) := by
    intro u v hu hv n hn
    have z1 := s_int64 hs.sound hv hn
    have z2 := zeroOf64_cases v
    rcases cut_cases hu with ⟨h, h1, -⟩ | ⟨h, h1, -⟩
    · rw [sinh_small_pe4 sh ch s c e hu hv h]
      show coshF _ _ _ * _ * _ = _
      have hC := rel_coshF (cutU_spec hu).1 h1 sh.sound ch.sound
      rw [z1, (pos_mul_zero hC.1 (rel_pos hC (by norm_num [uu]) (Real.cosh_pos _)) z2).1,
        (pos_mul_zero (down_pos v).1 (down_pos v).2 z2).2]
    · rw [sinh_big_pe4 sh ch s c e hu hv h]
      show farF _ _ _ _ = _
      rw [z1]; exact (farF_zero e.sound hu h1 z2).2
  refine ⟨fun x y hy => ?_, fun y hy h0 => ?_, fun x y hy => ?_, fun x y hx hy => ?_,
    fun u v hu hv => ⟨fun n hn => ?_, im_int u v hu hv⟩⟩
  · by_cases hx : Fin64 x
    · refine ⟨(im_int x y hx hy.1 0 (by rw [hy.2, Int.cast_zero])).trans (int_word hy), ?_,
        fun hn => absurd hx (F64.nan_not_fin hn)⟩
      rintro (h | h)
      · rw [sinh_small_pe4 sh ch s c e hx hy.1 (small_zero h)]
        show sinhF _ _ _ * _ = x
        obtain ⟨g1, g2⟩ := c_one64 hc.sound hy
        have hz := eq_zero64 h.1 h.2
        rw [(arg_zero64 hz).1, sinhF_zero sh.sound hz, (pos_mul_zero g1 (by rw [g2]; norm_num) hz).2]
      · exact absurd hx (not_fin_inf64 h)
    · rw [sinh_run_pe4 sh ch s c e (fun h => hx h.1), (sinhPiSpecial64_ev s.fn c.fn x y).1 hy]
      exact ⟨rfl, fun _ => rfl, id⟩
  · have h1 := inf_part_z64 (rel_cospi hc.sound hy) (by norm_num [uu])
    have h2 := inf_part_z64 (rel_sinpi_half hs.sound hy h0) (by norm_num)
    rw [sinh_run_pe4 sh ch s c e (fun h => absurd h.1 (by decide)),
      sinh_run_pe4 sh ch s c e (fun h => absurd h.1 (by decide)),
      (sinhPiSpecial64_ev s.fn c.fn _ y).2.1 hy h0, (sinhPiSpecial64_ev s.fn c.fn _ y).2.1 hy h0,
      inf_sq.1, inf_sq.2]
    exact ⟨h1.1, h2.1, h1.2, h2.1⟩
  · rw [sinh_run_pe4 sh ch s c e (fun h => hy h.2), (sinhPiSpecial64_ev s.fn c.fn x y).2.2 hy]
    refine ⟨nan_self_sub64 hy, ?_, fun hx h0 => ?_⟩
    · rintro (h | h)
      · exact ite_eq_left h
      · exact (ite_eq_right (not_zero_of_not_fin64 (not_fin_inf64 h))).trans (ite_eq_right (not_fin_inf64 h))
    · show NaN64 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2), ite_eq_left hx]; exact nan_self_sub64 hy
  · have hf := F64.nan_not_fin hx
    rw [sinh_run_pe4 sh ch s c e (fun h => hf h.1)]
    by_cases hy' : Fin64 y
    · have h0 : val y ≠ 0 := fun h => hy ⟨hy', h⟩
      rw [(sinhPiSpecial64_ev s.fn c.fn x y).2.1 hy' h0]
      exact ⟨nan_part_z64 (rel_cospi hc.sound hy') (by norm_num [uu]) hx hy',
        nan_part_z64 (rel_sinpi_half hs.sound hy' h0) (by norm_num) (nan_mul (.inl hx)) hy'⟩
    · rw [(sinhPiSpecial64_ev s.fn c.fn x y).2.2 hy']
      refine ⟨⟨fun h => absurd h.1 hy', fun _ => ?_⟩, ⟨fun h => absurd h.1 hy', fun _ => nan_self_sub64 hy'⟩⟩
      show NaN64 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin64 hf), ite_eq_right hf]; exact hx
  · have hz := c_half64 hc.sound hv hn
    rcases cut_cases hu with ⟨h, h1, -⟩ | ⟨h, h1, -⟩
    · rw [sinh_small_pe4 sh ch s c e hu hv h]
      show Zero64 (_ * c.fn.run v)
      rw [hz]
      exact mul_zero' (ap_sinhF (cutU_spec hu).1 h1 sh.sound ch.sound).1 zeros.1.1 zeros.1.2
    · rw [sinh_big_pe4 sh ch s c e hu hv h]
      show Zero64 (farF _ _ _ _)
      have z2 := signF_zero (a := cutU u) (.inl hz)
      rw [(farF_zero (v := v) e.sound hu h1 z2).1]
      exact zero_of_cases z2

open Classical in
theorem ccoshpi_ends : CcoshpiEnds64 (ccoshpiFn sh ch s c e).run := by
  refine ⟨fun x y hy => ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩, fun y hy h0 => ?_,
    fun x y hy => ?_, fun x y hx hy => ?_, fun u v hu hv => ⟨fun n hn => ?_, fun n hn => ?_⟩⟩
  · rw [cosh_small_pe4 sh ch s c e hx.1 hy.1 (small_zero hx)]
    have hz := eq_zero64 hx.1 hx.2
    have hw := eq_zero64 hy.1 hy.2
    have e1 : s.fn.run (upF y) = y :=
      (s_int64 hs.sound hy.1 (n := 0) (by rw [hy.2, Int.cast_zero])).trans (int_word hy)
    obtain ⟨g3, g4⟩ := one_part64 (coshF_zero sh.sound ch.sound hz) (c_one64 hc.sound hy)
    rw [(arg_zero64 hz).1]
    refine ⟨g3, g4, ?_⟩
    show sinhF _ _ x * _ * _ = _
    rw [sinhF_zero sh.sound hz, e1]
    have z3 : x * y = zprod64 x y ∧ (zprod64 x y = zero64 ∨ zprod64 x y = nzero64) := by
      rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> decide
    rw [z3.1]
    exact (pos_mul_zero (down_pos y).1 (down_pos y).2 z3.2).2
  · rw [cosh_run_pe4 sh ch s c e (fun h => not_fin_inf64 hx h.1), (coshPiSpecial64_ev s.fn c.fn x y).1 hy]
    rcases hx with rfl | rfl <;> rcases eq_zero64 hy.1 hy.2 with rfl | rfl <;> decide
  · rw [cosh_run_pe4 sh ch s c e (fun h => F64.nan_not_fin hx h.1), (coshPiSpecial64_ev s.fn c.fn x y).1 hy]
    refine ⟨nan_mul (.inl hx), ?_⟩
    show Zero64 (ite _ _ _)
    split_ifs
    · rcases eq_zero64 hy.1 hy.2 with rfl | rfl
      · rw [neg_zero64.1]; exact zeros64.2
      · rw [neg_zero64.2]; exact zeros64.1
    · exact hy
  · have h1 := inf_part_z64 (rel_cospi hc.sound hy) (by norm_num [uu])
    have h2 := inf_part_z64 (rel_sinpi_half hs.sound hy h0) (by norm_num)
    rw [cosh_run_pe4 sh ch s c e (fun h => absurd h.1 (by decide)),
      cosh_run_pe4 sh ch s c e (fun h => absurd h.1 (by decide)),
      (coshPiSpecial64_ev s.fn c.fn _ y).2.1 hy h0, (coshPiSpecial64_ev s.fn c.fn _ y).2.1 hy h0,
      inf_sq.1, inf_sq.2]
    exact ⟨h1.1, h2.1, h1.1, h2.2⟩
  · rw [cosh_run_pe4 sh ch s c e (fun h => hy h.2), (coshPiSpecial64_ev s.fn c.fn x y).2.2 hy]
    refine ⟨fun hx => ⟨?_, ite_eq_left hx⟩, fun hx => ⟨?_, ?_⟩, fun hx h0 => ⟨?_, ?_⟩⟩
    · show NaN64 (ite _ _ _)
      rw [ite_eq_left hx.1]; exact nan_self_sub64 hy
    · show ite _ _ _ = _
      rw [ite_eq_right (not_fin_inf64 hx)]
      rcases hx with rfl | rfl <;> decide
    · show NaN64 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin64 (not_fin_inf64 hx))]; exact nan_self_sub64 hy
    · show NaN64 (ite _ _ _)
      rw [ite_eq_left hx]; exact nan_self_sub64 hy
    · show NaN64 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2)]; exact nan_self_sub64 hy
  · have hf := F64.nan_not_fin hx
    rw [cosh_run_pe4 sh ch s c e (fun h => hf h.1)]
    by_cases hy' : Fin64 y
    · have h0 : val y ≠ 0 := fun h => hy ⟨hy', h⟩
      rw [(coshPiSpecial64_ev s.fn c.fn x y).2.1 hy' h0]
      exact ⟨nan_part_z64 (rel_cospi hc.sound hy') (by norm_num [uu]) (nan_mul (.inl hx)) hy',
        nan_part_z64 (rel_sinpi_half hs.sound hy' h0) (by norm_num) hx hy'⟩
    · rw [(coshPiSpecial64_ev s.fn c.fn x y).2.2 hy']
      refine ⟨⟨fun h => absurd h.1 hy', fun _ => ?_⟩, ⟨fun h => absurd h.1 hy', fun _ => ?_⟩⟩
      · show NaN64 (ite _ _ _)
        rw [ite_eq_right hf]; exact nan_mul (.inl hx)
      · show NaN64 (ite _ _ _)
        rw [ite_eq_right (not_zero_of_not_fin64 hf)]; exact nan_self_sub64 hy'
  · have hz := c_half64 hc.sound hv hn
    rcases cut_cases hu with ⟨h, h1, -⟩ | ⟨h, h1, -⟩
    · rw [cosh_small_pe4 sh ch s c e hu hv h]
      show Zero64 (_ * c.fn.run v)
      rw [hz]
      exact mul_zero' (rel_coshF (cutU_spec hu).1 h1 sh.sound ch.sound).1 zeros.1.1 zeros.1.2
    · rw [cosh_big_pe4 sh ch s c e hu hv h]
      show Zero64 (farF _ _ _ _)
      rw [(farF_zero (v := v) e.sound hu h1 (.inl hz)).1, hz]
      exact zeros64.1
  · have z1 := s_int64 hs.sound hv hn
    have z2 := zeroOf64_cases v
    rw [← z1] at z2
    rcases cut_cases hu with ⟨h, h1, -⟩ | ⟨h, h1, -⟩
    · rw [cosh_small_pe4 sh ch s c e hu hv h]
      obtain ⟨f, w⟩ := zero_of_cases z2
      obtain ⟨m1, m2⟩ := mul_zero' (ap_sinhF (cutU_spec hu).1 h1 sh.sound ch.sound).1 f w
      show Zero64 (_ * downF v)
      rw [(pos_mul_zero (down_pos v).1 (down_pos v).2 (eq_zero64 m1 m2)).2]
      exact ⟨m1, m2⟩
    · rw [cosh_big_pe4 sh ch s c e hu hv h]
      show Zero64 (farF _ _ _ _)
      have z3 := signF_zero (a := cutU u) z2
      rw [(farF_zero e.sound hu h1 z3).2]
      exact zero_of_cases z3

end

/-! ## The certified programs -/

private theorem neg_neg' (y : Binary64) : - -y = y := by
  rw [← ExecFloat.Binary.ofModel_toModel (- -y), ExecFloat.Binary.toModel_neg,
    ExecFloat.Binary.toModel_neg, Formats.BinaryInterchange.Model.neg_neg,
    ExecFloat.Binary.ofModel_toModel]

theorem csinpi_run (x y : Binary64) :
    (csinpiFn sh ch s c e).run x y = ((csinhpiFn sh ch s c e).run y x).swap :=
  swapFn64_run _ _ x y

theorem ccospi_run (x y : Binary64) :
    (ccospiFn sh ch s c e).run x y = (ccoshpiFn sh ch s c e).run (-y) x :=
  negFn64_run _ _ x y

theorem csinpi_sound (hs : IsSin s) (hc : IsCos c) : CsinpiSpec64 (csinpiFn sh ch s c e).run 4 := by
  refine ⟨fun x y hx hy => ?_, csinhpi_ends sh ch s c e hs hc⟩
  have h := csinhpi_close sh ch s c e hs hc hy hx
  rw [csinpi_run]
  unfold CClose64 c64
  rw [pi_mk, (csin_parts _ _).1, (csin_parts _ _).2]
  exact ⟨h.2, h.1⟩

theorem ccospi_sound (hs : IsSin s) (hc : IsCos c) : CcospiSpec64 (ccospiFn sh ch s c e).run 4 := by
  constructor
  · intro x y hx hy
    have h := ccoshpi_close sh ch s c e hs hc (F64.neg_fin hy) hx
    rw [ccospi_run]
    unfold CClose64 c64
    rw [pi_mk, (ccos_parts _ _).1, (ccos_parts _ _).2]
    rw [F64.val_neg hy, mul_neg, Real.cosh_neg, Real.sinh_neg, neg_mul] at h
    exact h
  · have e' : (fun u v => (ccospiFn sh ch s c e).run v (-u)) = (ccoshpiFn sh ch s c e).run := by
      funext u v; rw [ccospi_run, neg_neg']
    rw [e']; exact ccoshpi_ends sh ch s c e hs hc

def csinpiImpl (hs : IsSin s) (hc : IsCos c) : CImpl csinpi :=
  ⟨csinpiFn sh ch s c e, 4, "Mathri.Complex.Pi.csinpi_sound", csinpi_sound sh ch s c e hs hc⟩

def ccospiImpl (hs : IsSin s) (hc : IsCos c) : CImpl ccospi :=
  ⟨ccospiFn sh ch s c e, 4, "Mathri.Complex.Pi.ccospi_sound", ccospi_sound sh ch s c e hs hc⟩

end

end Mathri.Complex.Pi
