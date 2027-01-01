/-
The tail of `Mathri.Atan.sqvAsinK` and `sqvAcosK` in every rounding mode: `sqvTail_zero` for `C = 0`, relatively to
`ku`, and `sqvTail_const` for `C = π/2` or `π`. The rounding errors are bounded by computation
(`Mathri.IR.SL.absRunM`).
-/
module

public import Mathri.Atan.F64.AnyMode.SqFn
public import Mathri.Atan.F64.P0.SqCore
import Mathri.IR.SL.Sound
import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 Mathri.Sinh FloatLib.Floats Mathri.Atan.F64.P0.SqData
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem vc (w : Nat) (q : ℚ) (h : val (d64 w) = (q : ℝ)) : val (SL.word w) = (q : ℝ) := h

set_option maxRecDepth 20000 in
/-- What the tail computes, without its roundings: `s` is a sum of `ch` and `ku`, and `t` the rest. -/
theorem sqv_ideal (m : Mode) (w ku ch cl cr : Binary64) :
    let Is := SL.irunM m sqvOps [cr, cl, ch, ku, w] [val cr, val cl, val ch, val ku, val w]
    Is.getD 4 0 = val ((sqvVals m w ku ch cl cr).getD 4 (SL.word 0)) ∧
      val ((sqvVals m w ku ch cl cr).getD 4 (SL.word 0)) + Is.getD 0 0 =
        val ch + val cl + (val ku + val cr + val ku * val w * hb sqP (val w)) := by
  refine ⟨rfl, ?_⟩
  simp only [sqvVals, sqvOps, SL.irunM, SL.runM, SL.Op.idealM, SL.Arg.ideal, SL.Op.evalM, SL.Arg.get,
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
  simp only [vc _ _ c0_spec.2, vc _ _ c1_spec.2, vc _ _ c2_spec.2, vc _ _ c3_spec.2, vc _ _ c4_spec.2,
    vc _ _ c5_spec.2, vc _ _ c6_spec.2, vc _ _ c7_spec.2, vc _ _ c8_spec.2, vc _ _ c9_spec.2,
    vc _ _ c10_spec.2, vc _ _ c11_spec.2, vc _ _ c12_spec.2, vc _ _ c13_spec.2,
    show SL.word 0x3fc5555555555555 = SL.word wC0 from rfl, show SL.word 0x3fb3333333334330 = SL.word wC1 from rfl,
    show SL.word 0x3fa6db6db6c9e9d5 = SL.word wC2 from rfl, show SL.word 0x3f9f1c71cf68fa01 = SL.word wC3 from rfl,
    show SL.word 0x3f96e8b90ef777ed = SL.word wC4 from rfl, show SL.word 0x3f91c5053cada7e5 = SL.word wC5 from rfl,
    show SL.word 0x3f8c96a93ad30afb = SL.word wC6 from rfl, show SL.word 0x3f87c7a40ebde1d5 = SL.word wC7 from rfl,
    show SL.word 0x3f8311e0c873d024 = SL.word wC8 from rfl, show SL.word 0x3f862c4c44a04ac0 = SL.word wC9 from rfl,
    show SL.word 0xbf6030855ffc425a = SL.word wC10 from rfl, show SL.word 0x3f9f388139d1c36b = SL.word wC11 from rfl,
    show SL.word 0xbfa107631ede3a45 = SL.word wC12 from rfl, show SL.word 0x3fa344bdb3008580 = SL.word wC13 from rfl,
    hb, sqP, sqT]
  push_cast
  ring

/-! ## The bounds -/

/-- The bounds of `w`, of `ku` relatively to `ρ^p`, and of `cr`. -/
def sqvW : SL.AV := ⟨2 ^ 254, 0, 0, 0, 1074⟩
def sqvK (p l : ℕ) : SL.AV := ⟨2 ^ 256, l, 0, p, 1074⟩
def sqvC (p : ℕ) : SL.AV := ⟨2 ^ 207, 0, 0, p, 1074⟩
def sqvCfg : SL.Cfg := ⟨2 ^ 256, 60⟩

/-- `t` within `E·2^-256·ρ^p` of its ideal and at most an eighth of `s`. -/
def sqvChk (as : List SL.AV) (p E : ℕ) : Bool :=
  match SL.absRunM sqvCfg sqvOps as with
  | some (t :: _ :: _ :: _ :: s :: _) =>
    decide (t.p = p) && decide (s.p = p) && decide (t.e ≤ E) && decide ((t.m + t.e) * 8 ≤ s.l)
  | _ => false

private theorem chk0 : sqvChk [sqvC 1, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, sqvK 1 (2 ^ 256), sqvW] 1
    (142 * 2 ^ 204 / 1000) = true := by decide +kernel

/-- The check for the constant of the words `wh` and `wl`. -/
def sqvChkC (wh wl : ℕ) : Bool :=
  match SL.cst wh, SL.cst wl with
  | some a, some b => sqvChk [sqvC 0, b, a, sqvK 0 0, sqvW] 0 (126 * 2 ^ 204 / 1000)
  | _, _ => false

private theorem chk1 : sqvChkC wPI2h wPI2l = true := by decide +kernel
private theorem chk2 : sqvChkC wPIh wPIl = true := by decide +kernel

private theorem chk_good (m : Mode) {as : List SL.AV} {p E : ℕ} (h : sqvChk as p E = true) {ρ : ℝ}
    (ok : sqvCfg.Ok ρ) {w ku ch cl cr : Binary64}
    (G : SL.Goods ρ as [cr, cl, ch, ku, w] [val cr, val cl, val ch, val ku, val w]) :
    Fin64 ((sqvVals m w ku ch cl cr).getD 4 (SL.word 0)) ∧ Fin64 ((sqvVals m w ku ch cl cr).getD 0 (SL.word 0)) ∧
      |val ((sqvVals m w ku ch cl cr).getD 0 (SL.word 0))| ≤
        |val ((sqvVals m w ku ch cl cr).getD 4 (SL.word 0))| / 8 ∧
      |val ((sqvVals m w ku ch cl cr).getD 4 (SL.word 0)) + val ((sqvVals m w ku ch cl cr).getD 0 (SL.word 0)) -
        (val ch + val cl + (val ku + val cr + val ku * val w * hb sqP (val w)))| * 2 ^ 256 ≤ E * ρ ^ p := by
  unfold sqvChk at h
  split at h
  case h_2 => exact absurd h (by simp)
  rename_i t r1 r2 r3 s rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpt, hps⟩, hE⟩, hl⟩ := h
  have R := SL.absRunM_good m ok sqvOps G hrun
  obtain ⟨ft, Ht⟩ := SL.goods_get R (i := 0) rfl
  obtain ⟨fs, Hs⟩ := SL.goods_get R (i := 4) rfl
  obtain ⟨i1, i2⟩ := sqv_ideal m w ku ch cl cr
  change Fin64 ((sqvVals m w ku ch cl cr).getD 0 _) at ft
  change Fin64 ((sqvVals m w ku ch cl cr).getD 4 _) at fs
  have e1 : |val ((sqvVals m w ku ch cl cr).getD 0 (SL.word 0)) - _| * _ ≤ _ := Ht.e
  have m1 := Ht.m
  have l1 := Hs.l
  rw [hpt, SL.S_eq] at e1 m1
  rw [hps, SL.S_eq, i1] at l1
  rw [← i2]
  set T := (SL.irunM m sqvOps [cr, cl, ch, ku, w] [val cr, val cl, val ch, val ku, val w]).getD 0 0
  set s' := val ((sqvVals m w ku ch cl cr).getD 4 (SL.word 0))
  set t' := val ((sqvVals m w ku ch cl cr).getD 0 (SL.word 0))
  have hρ : 0 ≤ ρ ^ p := pow_nonneg ok.nonneg p
  have hE' : (t.e : ℝ) ≤ E := by exact_mod_cast hE
  have hl' : ((t.m : ℝ) + t.e) * 8 ≤ s.l := by exact_mod_cast hl
  refine ⟨fs, ft, ?_, ?_⟩
  · have a := abs_le_of_sub (le_refl |t' - T|)
    have b := mul_le_mul_of_nonneg_right hl' hρ
    have c : |t'| * 2 ^ 256 * 8 ≤ |s'| * 2 ^ 256 := by
      have := mul_le_mul_of_nonneg_right a (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      linarith only [this, e1, m1, l1, b]
    linarith only [c]
  · rw [show s' + t' - (s' + T) = t' - T by ring]
    exact e1.trans (mul_le_mul_of_nonneg_right hE' hρ)

private theorem good_w {ρ : ℝ} {w : Binary64} (fw : Fin64 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4) :
    sqvW.Good ρ w (val w) := by
  refine ⟨fw, ⟨?_, ?_, ?_, fun h => absurd h (by simp [sqvW])⟩⟩
  · simp only [sqvW, pow_zero, mul_one]; rw [SL.S_eq, abs_of_nonneg h0]; push_cast; linarith only [h1]
  · simp only [sqvW, Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
  · simp [sqvW]

private theorem good_zero {ρ : ℝ} : (⟨0, 0, 0, 0, 0⟩ : SL.AV).Good ρ (d64 wZero64) (val (d64 wZero64)) :=
  SL.cst_good (ρ := ρ) 0 rfl

/-- **The tail for `C = 0`**, relatively to `ku`. -/
theorem sqvTail_zero (m : Mode) {w ku cr : Binary64} (fw : Fin64 w) (fk : Fin64 ku) (fc : Fin64 cr)
    (w0 : 0 ≤ val w) (w1 : val w ≤ 1 / 4) (k0 : 1 / 2 ^ 60 ≤ |val ku|) (k1 : |val ku| ≤ 1)
    (hc : |val cr| ≤ 1 / 2 ^ 49 * |val ku|) :
    Fin64 ((sqvVals m w ku (d64 wZero64) (d64 wZero64) cr).getD 4 (SL.word 0)) ∧
      Fin64 ((sqvVals m w ku (d64 wZero64) (d64 wZero64) cr).getD 0 (SL.word 0)) ∧
      |val ((sqvVals m w ku (d64 wZero64) (d64 wZero64) cr).getD 0 (SL.word 0))| ≤
        |val ((sqvVals m w ku (d64 wZero64) (d64 wZero64) cr).getD 4 (SL.word 0))| / 8 ∧
      |val ((sqvVals m w ku (d64 wZero64) (d64 wZero64) cr).getD 4 (SL.word 0)) +
          val ((sqvVals m w ku (d64 wZero64) (d64 wZero64) cr).getD 0 (SL.word 0)) -
        (val ku + val cr + val ku * val w * hb sqP (val w))| ≤ 142 / 1000 / 2 ^ 52 * |val ku| := by
  have ok : sqvCfg.Ok |val ku| := by
    refine ⟨abs_nonneg _, k1, by rw [SL.S_eq]; simp only [sqvCfg]; push_cast; linarith only [k1], .inr ?_⟩
    simp only [sqvCfg]
    have := mul_le_mul_of_nonneg_right k0 (by positivity : (0 : ℝ) ≤ 2 ^ 60)
    norm_num at this ⊢; exact this
  obtain ⟨a, b, c, d⟩ := chk_good m chk0 ok (w := w) (ku := ku) (ch := d64 wZero64) (cl := d64 wZero64) (cr := cr)
    ⟨⟨fc, ⟨by
        simp only [sqvC, pow_one]; rw [SL.S_eq]; push_cast; linarith only [hc], by
        simp only [sqvC, Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le, by
        simp [sqvC], fun h => absurd h (by simp [sqvC])⟩⟩,
      good_zero, good_zero, ⟨fk, ⟨by
        simp only [sqvK, pow_one]; rw [SL.S_eq]; push_cast; linarith only [], by
        simp only [sqvK, pow_one]; rw [SL.S_eq]; push_cast; linarith only [], by
        simp [sqvK], fun h => absurd h (by simp [sqvK])⟩⟩, good_w fw w0 w1, trivial⟩
  refine ⟨a, b, c, ?_⟩
  rw [sp64_zero64.2, zero_add, zero_add, pow_one] at d
  have e : ((142 * 2 ^ 204 / 1000 : ℕ) : ℝ) ≤ 142 * 2 ^ 204 / 1000 := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
  have := d.trans (mul_le_mul_of_nonneg_right e (abs_nonneg (val ku)))
  linarith only [this]

private theorem tail_const (m : Mode) {wh wl : ℕ} (hk : sqvChkC wh wl = true)
    {w ku cr : Binary64} (fw : Fin64 w) (fk : Fin64 ku) (fc : Fin64 cr)
    (w0 : 0 ≤ val w) (w1 : val w ≤ 1 / 4) (k1 : |val ku| ≤ 1) (hc : |val cr| ≤ 1 / 2 ^ 49) :
    Fin64 ((sqvVals m w ku (d64 wh) (d64 wl) cr).getD 4 (SL.word 0)) ∧
      Fin64 ((sqvVals m w ku (d64 wh) (d64 wl) cr).getD 0 (SL.word 0)) ∧
      |val ((sqvVals m w ku (d64 wh) (d64 wl) cr).getD 0 (SL.word 0))| ≤
        |val ((sqvVals m w ku (d64 wh) (d64 wl) cr).getD 4 (SL.word 0))| / 8 ∧
      |val ((sqvVals m w ku (d64 wh) (d64 wl) cr).getD 4 (SL.word 0)) +
          val ((sqvVals m w ku (d64 wh) (d64 wl) cr).getD 0 (SL.word 0)) -
        (val (d64 wh) + val (d64 wl) + (val ku + val cr + val ku * val w * hb sqP (val w)))| ≤
          126 / 1000 / 2 ^ 52 := by
  unfold sqvChkC at hk
  split at hk
  case h_2 => exact absurd hk (by simp)
  rename_i a' b' ha hb'
  have ok : sqvCfg.Ok 1 := by
    refine ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; simp only [sqvCfg]; push_cast; norm_num, .inr ?_⟩
    simp only [sqvCfg]; norm_num
  obtain ⟨a, b, c, d⟩ := chk_good m hk ok (w := w) (ku := ku) (ch := d64 wh) (cl := d64 wl) (cr := cr)
    ⟨⟨fc, ⟨by
        simp only [sqvC, pow_zero, mul_one]; rw [SL.S_eq]; push_cast; linarith only [hc], by
        simp only [sqvC, Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le, by
        simp [sqvC], fun h => absurd h (by simp [sqvC])⟩⟩,
      SL.cst_good _ hb', SL.cst_good _ ha, ⟨fk, ⟨by
        simp only [sqvK, pow_zero, mul_one]; rw [SL.S_eq]; push_cast; linarith only [k1], by
        simp only [sqvK, Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le, by
        simp [sqvK], fun h => absurd h (by simp [sqvK])⟩⟩, good_w fw w0 w1, trivial⟩
  refine ⟨a, b, c, ?_⟩
  rw [pow_zero, mul_one] at d
  have e : ((126 * 2 ^ 204 / 1000 : ℕ) : ℝ) ≤ 126 * 2 ^ 204 / 1000 := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
  have := d.trans e
  linarith only [this]

/-- **The tail for `C = π/2`.** -/
theorem sqvTail_pi2 (m : Mode) {w ku cr : Binary64} (fw : Fin64 w) (fk : Fin64 ku) (fc : Fin64 cr)
    (w0 : 0 ≤ val w) (w1 : val w ≤ 1 / 4) (k1 : |val ku| ≤ 1) (hc : |val cr| ≤ 1 / 2 ^ 49) :
    Fin64 ((sqvVals m w ku (d64 wPI2h) (d64 wPI2l) cr).getD 4 (SL.word 0)) ∧
      Fin64 ((sqvVals m w ku (d64 wPI2h) (d64 wPI2l) cr).getD 0 (SL.word 0)) ∧
      |val ((sqvVals m w ku (d64 wPI2h) (d64 wPI2l) cr).getD 0 (SL.word 0))| ≤
        |val ((sqvVals m w ku (d64 wPI2h) (d64 wPI2l) cr).getD 4 (SL.word 0))| / 8 ∧
      |val ((sqvVals m w ku (d64 wPI2h) (d64 wPI2l) cr).getD 4 (SL.word 0)) +
          val ((sqvVals m w ku (d64 wPI2h) (d64 wPI2l) cr).getD 0 (SL.word 0)) -
        (val (d64 wPI2h) + val (d64 wPI2l) + (val ku + val cr + val ku * val w * hb sqP (val w)))| ≤
          126 / 1000 / 2 ^ 52 := tail_const m chk1 fw fk fc w0 w1 k1 hc

/-- **The tail for `C = π`.** -/
theorem sqvTail_pi (m : Mode) {w ku cr : Binary64} (fw : Fin64 w) (fk : Fin64 ku) (fc : Fin64 cr)
    (w0 : 0 ≤ val w) (w1 : val w ≤ 1 / 4) (k1 : |val ku| ≤ 1) (hc : |val cr| ≤ 1 / 2 ^ 49) :
    Fin64 ((sqvVals m w ku (d64 wPIh) (d64 wPIl) cr).getD 4 (SL.word 0)) ∧
      Fin64 ((sqvVals m w ku (d64 wPIh) (d64 wPIl) cr).getD 0 (SL.word 0)) ∧
      |val ((sqvVals m w ku (d64 wPIh) (d64 wPIl) cr).getD 0 (SL.word 0))| ≤
        |val ((sqvVals m w ku (d64 wPIh) (d64 wPIl) cr).getD 4 (SL.word 0))| / 8 ∧
      |val ((sqvVals m w ku (d64 wPIh) (d64 wPIl) cr).getD 4 (SL.word 0)) +
          val ((sqvVals m w ku (d64 wPIh) (d64 wPIl) cr).getD 0 (SL.word 0)) -
        (val (d64 wPIh) + val (d64 wPIl) + (val ku + val cr + val ku * val w * hb sqP (val w)))| ≤
          126 / 1000 / 2 ^ 52 := tail_const m chk2 fw fk fc w0 w1 k1 hc

end Mathri.Atan
