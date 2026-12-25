/-
The polynomials of the tiers of the binary32 powers on the binary64 kernel of `powf_cr`
(`Mathri.Pow.F32.CR.Fma.FastFn`): `Q` with `log2(1 + w) ≈ C1·w + w²·Q(w)` and `P` with `2^r - 1 ≈ r·P(r)`,
for `|w|, |r| ≤ 1/256` (`TierOK`, the roundings included).

* `tCR`: `Q` of degree 3, `P` of degree 2, those of `powf_cr`, for `cr` and `in`;
* `t0`: degrees 2 and 1, for `p0`;
* `t7`: degrees 1 and 0, for `p7`;
* `t14`: degrees 0 and 0, for `p14`;
* `tCRn`, `t0n`, `t7n`: `tCR`, `t0`, `t7` without FMA.
-/
module

public import Mathri.Pow.F64.LiteKer
public import Mathri.Pow.F32.CR.Fma.FastExp
import Mathri.Pow.F32.CR.Fma.FastPoly
import Mathri.F64.Err
import Mathri.Real.Exp2
import Mathri.Real.Log2
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Pow.F64.Lite (Poly)

/-- `κ` and `ε` bound the errors of the polynomials with their roundings. -/
structure TierOK (S : Poly) (κ ε : ℝ) : Prop where
  q : ∀ r : Binary64, Fin64 r → |val r| ≤ 1 / 256 → Fin64 (S.Q r (r * r)) ∧ |val (S.Q r (r * r))| ≤ 3 / 4 ∧
    |val r * (3248660424278399 / 2251799813685248) + val r ^ 2 * val (S.Q r (r * r)) -
      Real.logb 2 (1 + val r)| ≤ κ * |val r|
  p : ∀ r : Binary64, Fin64 r → |val r| ≤ 1 / 256 → Fin64 (r * S.P r) ∧ |val (r * S.P r)| ≤ 31 / 10000 ∧
    |val (r * S.P r) - ((2 : ℝ) ^ val r - 1)| ≤ ε

/-! ## On real numbers -/

private noncomputable def qCR (r : ℝ) : ℝ := -6497320848403259 / 9007199254740992 +
  r * (8663094464479187 / 18014398509481984 + r * (-3248701200132921 / 9007199254740992 +
    r * (5197926580339579 / 18014398509481984)))
private noncomputable def q0 (r : ℝ) : ℝ := -6497320848349173 / 9007199254740992 +
  r * (8663160170781717 / 18014398509481984 + r * (-3248707078636539 / 9007199254740992))
private noncomputable def q7 (r : ℝ) : ℝ :=
  -6497358007507803 / 9007199254740992 + r * (4331586889302745 / 9007199254740992)
private noncomputable def q14 : ℝ := -1624342604921303 / 2251799813685248

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert0 : ∀ r ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256),
    |(3248660424278399 / 2251799813685248 - 1 / Real.log 2) +
      r * ((-6497320848349173 / 9007199254740992 + 1 / (2 * Real.log 2)) +
      r * ((8663160170781717 / 18014398509481984 - 1 / (3 * Real.log 2)) +
      r * ((-3248707078636539 / 9007199254740992 + 1 / (4 * Real.log 2)) +
      r * (-1 / (5 * Real.log 2) + r * (1 / (6 * Real.log 2) + r * (-1 / (7 * Real.log 2)))))))| ≤
      116 / 10 ^ 13 := by
  interval (precision := 128) (degree := 40) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert7 : ∀ r ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256),
    |(3248660424278399 / 2251799813685248 - 1 / Real.log 2) +
      r * ((-6497358007507803 / 9007199254740992 + 1 / (2 * Real.log 2)) +
      r * ((4331586889302745 / 9007199254740992 - 1 / (3 * Real.log 2)) +
      r * (1 / (4 * Real.log 2) + r * (-1 / (5 * Real.log 2) + r * (1 / (6 * Real.log 2) +
      r * (-1 / (7 * Real.log 2)))))))| ≤ 55 / 10 ^ 10 := by
  interval (precision := 128) (degree := 40) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert14 : ∀ r ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256),
    |(3248660424278399 / 2251799813685248 - 1 / Real.log 2) +
      r * ((-1624342604921303 / 2251799813685248 + 1 / (2 * Real.log 2)) +
      r * (-1 / (3 * Real.log 2) + r * (1 / (4 * Real.log 2) + r * (-1 / (5 * Real.log 2) +
      r * (1 / (6 * Real.log 2) + r * (-1 / (7 * Real.log 2)))))))| ≤ 74 / 10 ^ 7 := by
  interval (precision := 128) (degree := 40) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certP0 : ∀ r ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256),
    |r * ((390207530552611 / 562949953421312 - Real.log 2) +
      r * ((4327538672713931 / 18014398509481984 - Real.log 2 ^ 2 / 2) +
      r * (-(Real.log 2 ^ 3 / 6) + r * (-(Real.log 2 ^ 4 / 24) + r * (-(Real.log 2 ^ 5 / 120))))))| ≤
      84 / 10 ^ 11 := by
  interval (precision := 128) (degree := 40) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certP7 : ∀ r ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256),
    |r * ((1560830599148691 / 2251799813685248 - Real.log 2) + r * (-(Real.log 2 ^ 2 / 2) +
      r * (-(Real.log 2 ^ 3 / 6) + r * (-(Real.log 2 ^ 4 / 24) + r * (-(Real.log 2 ^ 5 / 120))))))| ≤
      37 / 10 ^ 7 := by
  interval (precision := 128) (degree := 40) (depth := 20)

/-- Taylor's remainder of `log2`, relatively to `r`. -/
private theorem log_rem {r : ℝ} (hr : |r| ≤ 1 / 256) :
    |(r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4 + r ^ 5 / 5 - r ^ 6 / 6 + r ^ 7 / 7) / Real.log 2 -
      Real.logb 2 (1 + r)| ≤ 1 / 2 ^ 55 * |r| := by
  have hL1 : 69 / 100 ≤ Real.log 2 := by have := Mathri.Real.log2_gt; linarith only [this]
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  have hT := Mathri.Real.log_one_add_taylor (w := r) (hr.trans_lt (by norm_num)) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hT
  have h0 := abs_nonneg r
  have h9 : |r| ^ 7 ≤ (1 / 256) ^ 7 := pow_le_pow_left₀ h0 hr 7
  have hq : |r| ^ (7 + 1) / (1 - |r|) ≤ |r| * (69 / 100 / 2 ^ 55) := by
    rw [div_le_iff₀ (by linarith only [hr]), pow_succ, mul_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h9.trans ?_) h0
    have : (255 / 256 : ℝ) ≤ 1 - |r| := by linarith only [hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
    norm_num
  rw [Mathri.Real.logb2_eq, ← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0, abs_sub_comm]
  refine le_trans (le_of_eq ?_) (hT.trans (hq.trans ?_))
  · congr 1; push_cast; ring
  · have := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ 1 / 2 ^ 55 * |r|)
    linarith only [this]

private theorem of_cert {r A B R κ κ' : ℝ} (hc : |R| ≤ κ) (h : |A - B| ≤ 1 / 2 ^ 55 * |r|) {V : ℝ}
    (e : V - A = r * R) (hκ : κ + 1 / 2 ^ 55 ≤ κ') : |V - B| ≤ κ' * |r| := by
  have a := abs_add_le (V - A) (A - B)
  rw [sub_add_sub_cancel, e, abs_mul] at a
  have b := mul_le_mul_of_nonneg_left hc (abs_nonneg r)
  have c := mul_le_mul_of_nonneg_right hκ (abs_nonneg r)
  linarith only [a, b, c, h]

private theorem L2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'

private theorem icc {r : ℝ} (hr : |r| ≤ 1 / 256) : r ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256) :=
  ⟨by linarith only [(abs_le.1 hr).1], (abs_le.1 hr).2⟩

private theorem q0_spec {r : ℝ} (hr : |r| ≤ 1 / 256) :
    |r * (3248660424278399 / 2251799813685248) + r ^ 2 * q0 r - Real.logb 2 (1 + r)| ≤ 117 / 10 ^ 13 * |r| := by
  have := L2
  exact of_cert (cert0 r (icc hr)) (log_rem hr) (by unfold q0; field_simp; ring) (by norm_num)

private theorem q7_spec {r : ℝ} (hr : |r| ≤ 1 / 256) :
    |r * (3248660424278399 / 2251799813685248) + r ^ 2 * q7 r - Real.logb 2 (1 + r)| ≤ 56 / 10 ^ 10 * |r| := by
  have := L2
  exact of_cert (cert7 r (icc hr)) (log_rem hr) (by unfold q7; field_simp; ring) (by norm_num)

private theorem q14_spec {r : ℝ} (hr : |r| ≤ 1 / 256) :
    |r * (3248660424278399 / 2251799813685248) + r ^ 2 * q14 - Real.logb 2 (1 + r)| ≤ 75 / 10 ^ 7 * |r| := by
  have := L2
  exact of_cert (cert14 r (icc hr)) (log_rem hr) (by unfold q14; field_simp; ring) (by norm_num)

private theorem qCR_spec {r : ℝ} (hr : |r| ≤ 1 / 256) :
    |r * (3248660424278399 / 2251799813685248) + r ^ 2 * qCR r - Real.logb 2 (1 + r)| ≤
      115 / 100 / 2 ^ 46 * |r| := by
  refine le_trans (le_of_eq ?_) (polyL_spec hr)
  congr 2; unfold qCR polyL; ring

/-- Taylor's remainder of `2^r`. -/
private theorem exp_rem {r : ℝ} (hr : |r| ≤ 1 / 256) :
    |(r * Real.log 2 + (r * Real.log 2) ^ 2 / 2 + (r * Real.log 2) ^ 3 / 6 + (r * Real.log 2) ^ 4 / 24 +
      (r * Real.log 2) ^ 5 / 120) - ((2 : ℝ) ^ r - 1)| ≤ 1 / 2 ^ 59 := by
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 := Mathri.Real.log2_lt
  have h0 := abs_nonneg r
  have ht : |r * Real.log 2| ≤ |r| * (7 / 10) := by
    rw [abs_mul, abs_of_pos hL0]; exact mul_le_mul_of_nonneg_left (by linarith only [hL1]) h0
  have hT := Real.exp_bound (ht.trans (by linarith only [hr])) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hT
  rw [← Mathri.Real.two_rpow_eq] at hT
  have h7 : |r * Real.log 2| ^ 6 ≤ (7 / 2560) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg _) (ht.trans (by linarith only [hr])) 6
  rw [abs_sub_comm]
  refine le_trans (le_of_eq ?_) (hT.trans ((mul_le_mul_of_nonneg_right h7 (by positivity)).trans ?_))
  · congr 1; push_cast; ring
  · norm_num

private theorem p0_spec {r : ℝ} (hr : |r| ≤ 1 / 256) :
    |r * (390207530552611 / 562949953421312 + r * (4327538672713931 / 18014398509481984)) -
      ((2 : ℝ) ^ r - 1)| ≤ 85 / 10 ^ 11 := by
  have h := abs_add_le _ _ |>.trans (add_le_add (certP0 r (icc hr)) (exp_rem hr))
  refine le_trans (le_of_eq ?_) (h.trans (by norm_num))
  congr 1; ring

private theorem p7_spec {r : ℝ} (hr : |r| ≤ 1 / 256) :
    |r * (1560830599148691 / 2251799813685248) - ((2 : ℝ) ^ r - 1)| ≤ 38 / 10 ^ 7 := by
  have h := abs_add_le _ _ |>.trans (add_le_add (certP7 r (icc hr)) (exp_rem hr))
  refine le_trans (le_of_eq ?_) (h.trans (by norm_num))
  congr 1; ring

/-! ## The programs -/

def tCR : Poly where
  Q r r2 := ExecFloat.Binary.fma r2 (ExecFloat.Binary.fma r (d64 wC5) (d64 wC4))
    (ExecFloat.Binary.fma r (d64 wC3) (d64 wC2))
  P r := fkP r
  QIR r r2 := .fma64 r2 (.fma64 r (.f64 wC5) (.f64 wC4)) (.fma64 r (.f64 wC3) (.f64 wC2))
  PIR r := .fma64 r (.fma64 r (.f64 wE3) (.f64 wE2)) (.f64 wE1)
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

def t0 : Poly where
  Q r r2 := ExecFloat.Binary.fma r2 (d64 0xbfd7155d1ecd87f6)
    (ExecFloat.Binary.fma r (d64 0x3fdec719289c9c15) (d64 0xbfe71547652857f5))
  P r := ExecFloat.Binary.fma r (d64 0x3fcebfbf3aad8196) (d64 0x3fe62e4453f4d230)
  QIR r r2 := .fma64 r2 (.f64 0xbfd7155d1ecd87f6) (.fma64 r (.f64 0x3fdec719289c9c15) (.f64 0xbfe71547652857f5))
  PIR r := .fma64 r (.f64 0x3fcebfbf3aad8196) (.f64 0x3fe62e4453f4d230)
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

def t7 : Poly where
  Q r _ := ExecFloat.Binary.fma r (d64 0x3fdec71c53b385b2) (d64 0xbfe715500c041b5b)
  P _ := d64 0x3fe62e44c5aad24c
  QIR r _ := .fma64 r (.f64 0x3fdec71c53b385b2) (.f64 0xbfe715500c041b5b)
  PIR _ := .f64 0x3fe62e44c5aad24c
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

def t14 : Poly where
  Q _ _ := d64 0xbfe71552efd6e75c
  P _ := d64 0x3fe62e44c5aad24c
  QIR _ _ := .f64 0xbfe71552efd6e75c
  PIR _ := .f64 0x3fe62e44c5aad24c
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

def tCRn : Poly where
  Q r r2 := r2 * (r * d64 wC5 + d64 wC4) + (r * d64 wC3 + d64 wC2)
  P r := r * (r * d64 wE3 + d64 wE2) + d64 wE1
  QIR r r2 := .add64 (.mul64 r2 (.add64 (.mul64 r (.f64 wC5)) (.f64 wC4))) (.add64 (.mul64 r (.f64 wC3)) (.f64 wC2))
  PIR r := .add64 (.mul64 r (.add64 (.mul64 r (.f64 wE3)) (.f64 wE2))) (.f64 wE1)
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

def t0n : Poly where
  Q r r2 := r2 * d64 0xbfd7155d1ecd87f6 + (r * d64 0x3fdec719289c9c15 + d64 0xbfe71547652857f5)
  P r := r * d64 0x3fcebfbf3aad8196 + d64 0x3fe62e4453f4d230
  QIR r r2 := .add64 (.mul64 r2 (.f64 0xbfd7155d1ecd87f6))
    (.add64 (.mul64 r (.f64 0x3fdec719289c9c15)) (.f64 0xbfe71547652857f5))
  PIR r := .add64 (.mul64 r (.f64 0x3fcebfbf3aad8196)) (.f64 0x3fe62e4453f4d230)
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

def t7n : Poly where
  Q r _ := r * d64 0x3fdec71c53b385b2 + d64 0xbfe715500c041b5b
  P _ := d64 0x3fe62e44c5aad24c
  QIR r _ := .add64 (.mul64 r (.f64 0x3fdec71c53b385b2)) (.f64 0xbfe715500c041b5b)
  PIR _ := .f64 0x3fe62e44c5aad24c
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

/-! ## The roundings -/

private def oCR : List SL.Op := sl% [r] {
  r2 := r * r;
  a := fma(r, 0x3fd2777c9763c37b, 0xbfd7155a6207d672);
  b := fma(r, 0x3fdec709dc35ffd3, 0xbfe7154765292b3b);
  q := fma(r2, a, b);
}
private def o0 : List SL.Op := sl% [r] {
  r2 := r * r;
  b := fma(r, 0x3fdec719289c9c15, 0xbfe71547652857f5);
  q := fma(r2, 0xbfd7155d1ecd87f6, b);
}
private def o7 : List SL.Op := sl% [r] {
  q := fma(r, 0x3fdec71c53b385b2, 0xbfe715500c041b5b);
}
private def e0 : List SL.Op := sl% [r] {
  b := fma(r, 0x3fcebfbf3aad8196, 0x3fe62e4453f4d230);
  q := r * b;
}
private def e7 : List SL.Op := sl% [r] {
  q := r * 0x3fe62e44c5aad24c;
}

private theorem cw (w : ℕ) (q : ℚ) (h : decodes w q = true) : val (SL.word w) = q := (of_decodes h).2

private theorem iCR (xs : List Binary64) (r : ℝ) : (SL.irun oCR xs [r]).getD 0 0 = qCR r := by
  obtain ⟨ps, h⟩ := SL.irun_eq oCR xs [r]
  rw [h]
  simp only [oCR, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fd2777c9763c37b (5197926580339579 / 18014398509481984) (by decide +kernel),
    cw 0xbfd7155a6207d672 (-3248701200132921 / 9007199254740992) (by decide +kernel),
    cw 0x3fdec709dc35ffd3 (8663094464479187 / 18014398509481984) (by decide +kernel),
    cw 0xbfe7154765292b3b (-6497320848403259 / 9007199254740992) (by decide +kernel)]
  unfold qCR; push_cast; ring

private theorem i0 (xs : List Binary64) (r : ℝ) : (SL.irun o0 xs [r]).getD 0 0 = q0 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq o0 xs [r]
  rw [h]
  simp only [o0, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fdec719289c9c15 (8663160170781717 / 18014398509481984) (by decide +kernel),
    cw 0xbfe71547652857f5 (-6497320848349173 / 9007199254740992) (by decide +kernel),
    cw 0xbfd7155d1ecd87f6 (-3248707078636539 / 9007199254740992) (by decide +kernel)]
  unfold q0; push_cast; ring

private theorem i7 (xs : List Binary64) (r : ℝ) : (SL.irun o7 xs [r]).getD 0 0 = q7 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq o7 xs [r]
  rw [h]
  simp only [o7, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero]
  rw [cw 0x3fdec71c53b385b2 (4331586889302745 / 9007199254740992) (by decide +kernel),
    cw 0xbfe715500c041b5b (-6497358007507803 / 9007199254740992) (by decide +kernel)]
  unfold q7; push_cast; ring

private theorem ie0 (xs : List Binary64) (r : ℝ) : (SL.irun e0 xs [r]).getD 0 0 =
    r * (390207530552611 / 562949953421312 + r * (4327538672713931 / 18014398509481984)) := by
  obtain ⟨ps, h⟩ := SL.irun_eq e0 xs [r]
  rw [h]
  simp only [e0, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fcebfbf3aad8196 (4327538672713931 / 18014398509481984) (by decide +kernel),
    cw 0x3fe62e4453f4d230 (390207530552611 / 562949953421312) (by decide +kernel)]
  push_cast; ring

private theorem ie7 (xs : List Binary64) (r : ℝ) : (SL.irun e7 xs [r]).getD 0 0 =
    r * (1560830599148691 / 2251799813685248) := by
  obtain ⟨ps, h⟩ := SL.irun_eq e7 xs [r]
  rw [h]
  simp only [e7, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero]
  rw [cw 0x3fe62e44c5aad24c (1560830599148691 / 2251799813685248) (by decide +kernel)]
  push_cast; ring

private def aR : SL.AV := ⟨2 ^ 248, 0, 0, 0, 1074⟩
private def cfg : SL.Cfg := ⟨2 ^ 256, 0⟩

private theorem kCR : SL.chk cfg oCR [aR] 0 0 (74 * 2 ^ 256 / 100) 0 (2 ^ 204) = true := by decide +kernel
private theorem k0 : SL.chk cfg o0 [aR] 0 0 (74 * 2 ^ 256 / 100) 0 (2 ^ 204) = true := by decide +kernel
private theorem k7 : SL.chk cfg o7 [aR] 0 0 (74 * 2 ^ 256 / 100) 0 (2 ^ 204) = true := by decide +kernel
private theorem ke0 : SL.chk cfg e0 [aR] 0 0 (3 * 2 ^ 256 / 1000) 0 (2 ^ 198) = true := by decide +kernel
private theorem ke7 : SL.chk cfg e7 [aR] 0 0 (3 * 2 ^ 256 / 1000) 0 (2 ^ 198) = true := by decide +kernel

private theorem ok1 : cfg.Ok 1 := ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold cfg; push_cast; norm_num,
  .inr (by unfold cfg; norm_num)⟩

private theorem use {os : List SL.Op} {r : Binary64} {m e : ℕ} {I : ℝ} (fr : Fin64 r)
    (hr : |val r| ≤ 1 / 256) (hi : (SL.irun os [r] [val r]).getD 0 0 = I)
    (hk : SL.chk cfg os [aR] 0 0 m 0 e = true) : Fin64 ((SL.run os [r]).getD 0 (SL.word 0)) ∧
      |I| ≤ m / 2 ^ 256 ∧ |val ((SL.run os [r]).getD 0 (SL.word 0)) - I| ≤ e / 2 ^ 256 := by
  have G : SL.Goods 1 [aR] [r] [val r] :=
    ⟨SL.good_exact fr (by push_cast; exact hr.trans (by norm_num)) (by simp) zero_le_one (by norm_num), trivial⟩
  obtain ⟨f, a1, -, a2⟩ := SL.chk_spec ok1 G hk
  rw [hi] at a1 a2
  exact ⟨f, by simpa using a1, by simpa using a2⟩

private theorem okQ {q I κ r L c : ℝ} (hr : |r| ≤ 1 / 256) (hI : |I| ≤ 74 / 100) (hq : |q - I| ≤ 1 / 2 ^ 52)
    (hκ : |r * c + r ^ 2 * I - L| ≤ κ * |r|) :
    |q| ≤ 3 / 4 ∧ |r * c + r ^ 2 * q - L| ≤ (κ + 1 / 2 ^ 60) * |r| := by
  refine ⟨by have := abs_le_of_sub hq; linarith only [this, hI], ?_⟩
  have h2 : |r ^ 2| ≤ 1 / 256 * |r| := by
    rw [abs_pow, sq]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have a := pm h2 hq
  have b := abs_add_le (r * c + r ^ 2 * I - L) (r ^ 2 * (q - I))
  rw [show r * c + r ^ 2 * I - L + r ^ 2 * (q - I) = r * c + r ^ 2 * q - L by ring] at b
  linarith only [a, b, hκ]

private theorem okP {v I E ε : ℝ} (a : |I| ≤ 3 / 1000) (b : |v - I| ≤ 1 / 2 ^ 58) (h : |I - E| ≤ ε) :
    |v| ≤ 31 / 10000 ∧ |v - E| ≤ ε + 1 / 2 ^ 58 :=
  ⟨by have := abs_le_of_sub b; linarith only [this, a], by
    have := abs_sub_le v I E; linarith only [this, b, h]⟩

theorem tCR_ok : TierOK tCR (115 / 100 / 2 ^ 46 + 1 / 2 ^ 60) (651 / 1000 / 2 ^ 40) where
  q r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := qCR (val r)) fr hr (iCR _ _) kCR
    exact ⟨f, okQ hr (a.trans (by norm_num)) (b.trans (by norm_num)) (qCR_spec hr)⟩
  p := fkP_spec

private theorem p7_ok (r : Binary64) (fr : Fin64 r) (hr : |val r| ≤ 1 / 256) :
    Fin64 (r * d64 0x3fe62e44c5aad24c) ∧ |val (r * d64 0x3fe62e44c5aad24c)| ≤ 31 / 10000 ∧
      |val (r * d64 0x3fe62e44c5aad24c) - ((2 : ℝ) ^ val r - 1)| ≤ 38 / 10 ^ 7 + 1 / 2 ^ 58 := by
  obtain ⟨f, a, b⟩ := use fr hr (ie7 _ _) ke7
  exact ⟨f, okP (a.trans (by norm_num)) (b.trans (by norm_num)) (p7_spec hr)⟩

theorem t0_ok : TierOK t0 (117 / 10 ^ 13 + 1 / 2 ^ 60) (85 / 10 ^ 11 + 1 / 2 ^ 58) where
  q r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := q0 (val r)) fr hr (i0 _ _) k0
    exact ⟨f, okQ hr (a.trans (by norm_num)) (b.trans (by norm_num)) (q0_spec hr)⟩
  p r fr hr := by
    obtain ⟨f, a, b⟩ := use fr hr (ie0 _ _) ke0
    exact ⟨f, okP (a.trans (by norm_num)) (b.trans (by norm_num)) (p0_spec hr)⟩

theorem t7_ok : TierOK t7 (56 / 10 ^ 10 + 1 / 2 ^ 60) (38 / 10 ^ 7 + 1 / 2 ^ 58) where
  q r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := q7 (val r)) fr hr (i7 _ _) k7
    exact ⟨f, okQ hr (a.trans (by norm_num)) (b.trans (by norm_num)) (q7_spec hr)⟩
  p := p7_ok

theorem t14_ok : TierOK t14 (75 / 10 ^ 7) (38 / 10 ^ 7 + 1 / 2 ^ 58) where
  q r fr hr := by
    have h := of_decodes (w := 0xbfe71552efd6e75c) (q := -1624342604921303 / 2251799813685248)
      (by decide +kernel)
    have e : val (d64 0xbfe71552efd6e75c) = q14 := by unfold q14; rw [h.2]; push_cast; rfl
    refine ⟨h.1, ?_, ?_⟩
    · change |val (d64 0xbfe71552efd6e75c)| ≤ _
      rw [e, q14, abs_of_neg (by norm_num)]; norm_num
    · change |_ + _ * val (d64 0xbfe71552efd6e75c) - _| ≤ _
      rw [e]; exact q14_spec hr
  p := p7_ok

/-! ## Without FMA -/

private def oCRn : List SL.Op := sl% [r] {
  r2 := r * r;
  m1 := r * 0x3fd2777c9763c37b;
  a := m1 + 0xbfd7155a6207d672;
  m2 := r * 0x3fdec709dc35ffd3;
  b := m2 + 0xbfe7154765292b3b;
  m3 := r2 * a;
  q := m3 + b;
}
private def o0n : List SL.Op := sl% [r] {
  r2 := r * r;
  m2 := r * 0x3fdec719289c9c15;
  b := m2 + 0xbfe71547652857f5;
  m3 := r2 * 0xbfd7155d1ecd87f6;
  q := m3 + b;
}
private def o7n : List SL.Op := sl% [r] {
  m := r * 0x3fdec71c53b385b2;
  q := m + 0xbfe715500c041b5b;
}
private def eCRn : List SL.Op := sl% [r] {
  m1 := r * 0x3fac6b095a17a14d;
  a := m1 + 0x3fcebfbeebe2d1a2;
  m2 := r * a;
  b := m2 + 0x3fe62e42fefa39ef;
  q := r * b;
}
private def e0n : List SL.Op := sl% [r] {
  m := r * 0x3fcebfbf3aad8196;
  b := m + 0x3fe62e4453f4d230;
  q := r * b;
}

private theorem iCRn (xs : List Binary64) (r : ℝ) : (SL.irun oCRn xs [r]).getD 0 0 = qCR r := by
  obtain ⟨ps, h⟩ := SL.irun_eq oCRn xs [r]
  rw [h]
  simp only [oCRn, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fd2777c9763c37b (5197926580339579 / 18014398509481984) (by decide +kernel),
    cw 0xbfd7155a6207d672 (-3248701200132921 / 9007199254740992) (by decide +kernel),
    cw 0x3fdec709dc35ffd3 (8663094464479187 / 18014398509481984) (by decide +kernel),
    cw 0xbfe7154765292b3b (-6497320848403259 / 9007199254740992) (by decide +kernel)]
  unfold qCR; push_cast; ring

private theorem i0n (xs : List Binary64) (r : ℝ) : (SL.irun o0n xs [r]).getD 0 0 = q0 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq o0n xs [r]
  rw [h]
  simp only [o0n, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fdec719289c9c15 (8663160170781717 / 18014398509481984) (by decide +kernel),
    cw 0xbfe71547652857f5 (-6497320848349173 / 9007199254740992) (by decide +kernel),
    cw 0xbfd7155d1ecd87f6 (-3248707078636539 / 9007199254740992) (by decide +kernel)]
  unfold q0; push_cast; ring

private theorem i7n (xs : List Binary64) (r : ℝ) : (SL.irun o7n xs [r]).getD 0 0 = q7 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq o7n xs [r]
  rw [h]
  simp only [o7n, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero]
  rw [cw 0x3fdec71c53b385b2 (4331586889302745 / 9007199254740992) (by decide +kernel),
    cw 0xbfe715500c041b5b (-6497358007507803 / 9007199254740992) (by decide +kernel)]
  unfold q7; push_cast; ring

private theorem ieCRn (xs : List Binary64) (r : ℝ) : (SL.irun eCRn xs [r]).getD 0 0 = polyE r := by
  obtain ⟨ps, h⟩ := SL.irun_eq eCRn xs [r]
  rw [h]
  simp only [eCRn, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fac6b095a17a14d (7998987258274125 / 144115188075855872) (by decide +kernel),
    cw 0x3fcebfbeebe2d1a2 (4327538011760849 / 18014398509481984) (by decide +kernel),
    cw 0x3fe62e42fefa39ef (6243314768165359 / 9007199254740992) (by decide +kernel)]
  unfold polyE; push_cast; ring

private theorem ie0n (xs : List Binary64) (r : ℝ) : (SL.irun e0n xs [r]).getD 0 0 =
    r * (390207530552611 / 562949953421312 + r * (4327538672713931 / 18014398509481984)) := by
  obtain ⟨ps, h⟩ := SL.irun_eq e0n xs [r]
  rw [h]
  simp only [e0n, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fcebfbf3aad8196 (4327538672713931 / 18014398509481984) (by decide +kernel),
    cw 0x3fe62e4453f4d230 (390207530552611 / 562949953421312) (by decide +kernel)]
  push_cast; ring

private theorem kCRn : SL.chk cfg oCRn [aR] 0 0 (74 * 2 ^ 256 / 100) 0 (2 ^ 204) = true := by decide +kernel
private theorem k0n : SL.chk cfg o0n [aR] 0 0 (74 * 2 ^ 256 / 100) 0 (2 ^ 204) = true := by decide +kernel
private theorem k7n : SL.chk cfg o7n [aR] 0 0 (74 * 2 ^ 256 / 100) 0 (2 ^ 204) = true := by decide +kernel
private theorem keCRn : SL.chk cfg eCRn [aR] 0 0 (3 * 2 ^ 256 / 1000) 0 (2 ^ 198) = true := by decide +kernel
private theorem ke0n : SL.chk cfg e0n [aR] 0 0 (3 * 2 ^ 256 / 1000) 0 (2 ^ 198) = true := by decide +kernel

theorem tCRn_ok : TierOK tCRn (115 / 100 / 2 ^ 46 + 1 / 2 ^ 60) (652 / 1000 / 2 ^ 40) where
  q r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := qCR (val r)) fr hr (iCRn _ _) kCRn
    exact ⟨f, okQ hr (a.trans (by norm_num)) (b.trans (by norm_num)) (qCR_spec hr)⟩
  p r fr hr := by
    obtain ⟨f, a, b⟩ := use fr hr (ieCRn _ _) keCRn
    have h := okP (a.trans (by norm_num)) (b.trans (by norm_num)) (polyE_spec hr)
    exact ⟨f, h.1, h.2.trans (by norm_num)⟩

theorem t0n_ok : TierOK t0n (117 / 10 ^ 13 + 1 / 2 ^ 60) (85 / 10 ^ 11 + 1 / 2 ^ 58) where
  q r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := q0 (val r)) fr hr (i0n _ _) k0n
    exact ⟨f, okQ hr (a.trans (by norm_num)) (b.trans (by norm_num)) (q0_spec hr)⟩
  p r fr hr := by
    obtain ⟨f, a, b⟩ := use fr hr (ie0n _ _) ke0n
    exact ⟨f, okP (a.trans (by norm_num)) (b.trans (by norm_num)) (p0_spec hr)⟩

theorem t7n_ok : TierOK t7n (56 / 10 ^ 10 + 1 / 2 ^ 60) (38 / 10 ^ 7 + 1 / 2 ^ 58) where
  q r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := q7 (val r)) fr hr (i7n _ _) k7n
    exact ⟨f, okQ hr (a.trans (by norm_num)) (b.trans (by norm_num)) (q7_spec hr)⟩
  p := p7_ok

end Mathri.Pow.F32.Fast
