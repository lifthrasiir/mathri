/-
**`asinpi_in` and `acospi_in` with FMA in every mode** (`Mathri.Atanpi.F64.AnyMode.asnRowInFn`, `acsRowInFn`): the test of
`Mathri.F64.endsDD` with a width that is a multiple of `|m|` (`RowClose.ends`), and the FMA-free program for the
other inputs.
-/
module

public import Mathri.Atanpi.F64.AnyMode.RowInFn
public import Mathri.Atanpi.F64.AnyMode.RowSpec
import Mathri.F64.ModeEnds
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD
import Mathri.F64.EndsZ
import Mathri.F64.EndsX
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.MagExact
import Mathri.F64.Interval
import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The test -/

private theorem eta_small : 2 * η ≤ 1 / 2 ^ 200 := by unfold η; norm_num

private theorem big64' : (64 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
  rw [show (64 : ℝ) = 2 ^ (6 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The width. -/
private theorem RowClose.width {h l mw : Binary64} {X : ℝ} (H : RowClose h l mw X) (m : Mode) :
    Fin64 (ExecFloat.Binary.mul mw (d64 wRowE) m) ∧
      |val (ExecFloat.Binary.mul mw (d64 wRowE) m) - val mw * (15 / 2 ^ 65)| ≤ |val mw| * (1 / 2 ^ 100) := by
  obtain ⟨fE, vE⟩ : Fin64 (d64 wRowE) ∧ val (d64 wRowE) = 15 / 2 ^ 65 := by
    have a := of_decodes (w := wRowE) (q := 15 / 2 ^ 65) (by decide +kernel)
    exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
  have a1 : |val mw * (15 / 2 ^ 65)| = |val mw| * (15 / 2 ^ 65) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 15 / 2 ^ 65)]
  obtain ⟨f, e⟩ := mulM_err m H.fw fE (by
    rw [vE, a1]; have := H.w1; have := big64'; linarith only [H.w1, big64'])
  rw [vE, a1, u_eq] at e
  exact ⟨f, by linarith only [e, H.w0, eta_small]⟩

/-- One end of the test. -/
private theorem RowClose.shift {h l mw : Binary64} {X : ℝ} (H : RowClose h l mw X) (m : Mode) {a : Binary64}
    {f : ℝ} (fa : Fin64 a) (va : val a = Model.roundAt fmt (val l + f) m) (hf : |f| ≤ |val mw| * (1 / 2 ^ 60)) :
    Fin64 (ExecFloat.Binary.add h a m) ∧
      val (ExecFloat.Binary.add h a m) = Model.roundAt fmt (val h + val a) m ∧
        |val a - (val l + f)| ≤ |val mw| * (145 / 1000 / 2 ^ 61) ∧ |val a| ≤ |val mw| * (72 / 1000 / 2 ^ 8) ∧
          |val h| ≤ 3 := by
  have a2 := abs_add_le (val l) f
  have ev := roundAtM_err m (val l + f)
  rw [← va, u_eq] at ev
  have w := H.w0
  have ev' : |val a - (val l + f)| ≤ |val mw| * (145 / 1000 / 2 ^ 61) := by
    linarith only [ev, a2, hf, H.hl, w, eta_small]
  have b := abs_le_of_sub ev'
  have hh : |val h| ≤ 3 := by
    have h1 := abs_le_of_sub H.hX
    have h2 := abs_sub (val h + val l) (val l)
    rw [add_sub_cancel_right] at h2
    linarith only [h1, h2, H.hl, H.X1, H.w1]
  have ba : |val a| ≤ |val mw| * (72 / 1000 / 2 ^ 8) := by linarith only [b, a2, hf, H.hl, w]
  obtain ⟨g2, v2⟩ := addM_spec m H.fh fa (by
    refine (abs_add_le _ _).trans ?_; linarith only [ba, hh, H.w1, big64'])
  exact ⟨g2, v2, ev', ba, hh⟩

/-- **Where the test passes**, `lb` is `X` rounded in `m`, and `h - lb` is exact. -/
private theorem RowClose.passed {h l mw : Binary64} {X : ℝ} (H : RowClose h l mw X) (m : Mode)
    (hc : zivEq m (ExecFloat.Binary.mul mw (d64 wRowE) m) h l) :
    Fin64 (lbDD m (ExecFloat.Binary.mul mw (d64 wRowE) m) h l) ∧
      val (lbDD m (ExecFloat.Binary.mul mw (d64 wRowE) m) h l) = Model.roundAt fmt X m ∧
        OnGrid (val h - val (lbDD m (ExecFloat.Binary.mul mw (d64 wRowE) m) h l)) ∧
          |val (lbDD m (ExecFloat.Binary.mul mw (d64 wRowE) m) h l) - val h| ≤ 1 / 100 * |X| ∧ |X| / 2 ≤ |val h| := by
  obtain ⟨fw, ew⟩ := H.width m
  unfold zivEq at hc
  unfold lbDD ubDD at hc
  unfold lbDD
  set w := ExecFloat.Binary.mul mw (d64 wRowE) m
  have w2 : 0 < |val mw| := lt_of_lt_of_le (by positivity) H.w0
  have bw : |val w| ≤ |val mw| * (1 / 2 ^ 60) := by
    have := abs_le_of_sub ew
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 15 / 2 ^ 65)] at this
    linarith only [this, w2]
  have small : |val l| + |val w| ≤ 2 ^ (1023 : ℤ) := by linarith only [H.hl, bw, H.w1, big64']
  obtain ⟨fa, va⟩ := subM_spec m H.fl fw ((abs_sub _ _).trans small)
  obtain ⟨fb, vb⟩ := addM_spec m H.fl fw ((abs_add_le _ _).trans small)
  rw [sub_eq_add_neg] at va
  obtain ⟨f1, v1, r1, ba, hh⟩ := H.shift m fa va (by rw [abs_neg]; exact bw)
  obtain ⟨f2, v2, r2, -, -⟩ := H.shift m fb vb bw
  set a := ExecFloat.Binary.sub l w m
  set b := ExecFloat.Binary.add l w m
  have heq : val (ExecFloat.Binary.add h a m) = val (ExecFloat.Binary.add h b m) := by
    have h1 := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (toNatBits_lt64 _), Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h1
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.add h a m), h1,
      ExecFloat.Binary.ofNatBits_toNatBits]
  have X2 : 0 < |X| := lt_of_lt_of_le (by positivity) H.X0
  have hlo : |X| * (99 / 100) ≤ |val h| := by
    have h1 := abs_sub_abs_le_abs_sub X (val h + val l)
    rw [abs_sub_comm] at h1
    have h2 := abs_add_le (val h) (val l)
    linarith only [h1, h2, H.hX, H.hl, H.wX, X2]
  refine ⟨f1, ?_, ?_, ?_, by linarith only [hlo, X2]⟩
  · have hX := H.hX
    rw [v1, v2] at heq
    rw [v1]
    rw [abs_le] at r1 r2 ew hX
    rcases abs_cases (val mw) with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] at r1 r2 hX w2 ew
    · exact (roundAtM_squeeze m (by linarith only [r1.2, hX.2, ew.1, w2]) (by linarith only [r2.1, hX.1, ew.1, w2])
        heq).symm
    · rw [heq]
      exact (roundAtM_squeeze m (by linarith only [r2.2, hX.2, ew.2, w2]) (by linarith only [r1.1, hX.1, ew.2, w2])
        heq.symm).symm
  · rw [v1]
    refine f2s_first_onGrid m (onGrid_val H.fh) (onGrid_val fa) ?_ ?_
    · linarith only [ba, hlo, H.wX, X2]
    · have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 71 := by
        rw [show (1 : ℝ) / 2 ^ 71 = 2 ^ (-71 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact this.trans (by linarith only [hlo, H.X0])
  · have er := roundAtM_err m (val h + val a)
    rw [← v1, u_eq] at er
    have h3 := abs_add_le (val h) (val a)
    have h4 := abs_sub_le (val (ExecFloat.Binary.add h a m)) (val h + val a) (val h)
    rw [add_sub_cancel_left] at h4
    have h5 : |val h| ≤ 2 * |X| := by
      have h1 := abs_le_of_sub H.hX
      have h2 := abs_sub (val h + val l) (val l)
      rw [add_sub_cancel_right] at h2
      linarith only [h1, h2, H.hl, H.wX, X2]
    linarith only [er, h3, h4, ba, h5, H.wX, eta_small, H.X0]

set_option maxRecDepth 8000 in
/-- **The two ends in any mode**, where the test passes. -/
theorem RowClose.ends {h l mw : Binary64} {X : ℝ} (H : RowClose h l mw X) (m : Mode)
    (hc : endsOKDD m (ExecFloat.Binary.mul mw (d64 wRowE) m) h l) :
    EndsOK (lbDD m (ExecFloat.Binary.mul mw (d64 wRowE) m) h l)
      (bits64 (errDD m (lbDD m (ExecFloat.Binary.mul mw (d64 wRowE) m) h l) h l)) X := by
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨fw, ew⟩ := H.width m
  obtain ⟨fy, vy, gy, by1, hlo⟩ := H.passed m hc1
  set w := ExecFloat.Binary.mul mw (d64 wRowE) m
  set y := lbDD m w h l
  have w2 : 0 < |val mw| := lt_of_lt_of_le (by positivity) H.w0
  have X2 : 0 < |X| := lt_of_lt_of_le (by positivity) H.X0
  obtain ⟨fs, vs⟩ := subM_exact m H.fh fy (by
    rw [abs_sub_comm]; linarith only [by1, H.X1, big64']) gy
  have hV : |val h - val y + val l| ≤ 1 := by
    have := abs_add_le (val h - val y) (val l)
    rw [abs_sub_comm (val h)] at this
    linarith only [this, by1, H.hl, H.w1, H.X1]
  obtain ⟨fd, vd⟩ := addM_spec m fs H.fl (by rw [vs]; linarith only [hV, big64'])
  rw [vs] at vd
  change Fin64 (errDD m y h l) at fd
  change val (errDD m y h l) = _ at vd
  set d := errDD m y h l
  rw [word64_abs_toNat, word64_abs_toNat] at hc2
  have hwd : |val w| < |val d| := abs_lt_of_mag fw fd hc2
  set D := val h - val y + val l with hD
  -- `D` exceeds the error of `h + l`
  have hDv : |val mw| * (78 / 100 / 2 ^ 61) < |D| := by
    have ed := roundAtM_err m D
    rw [← vd, u_eq] at ed
    have a1 := abs_le_of_sub ed
    have a2 := abs_sub_abs_le_abs_sub (val mw * (15 / 2 ^ 65)) (val w)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 15 / 2 ^ 65)] at a2
    by_contra hn
    rw [not_lt] at hn
    linarith only [hwd, a1, a2, ew, hn, w2, H.w0, eta_small]
  have hd0 : val d ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hwd; exact absurd hwd (not_lt.2 (abs_nonneg _))
  have hvD : |X - val y - D| < |D| := by
    refine lt_of_le_of_lt ?_ hDv
    rw [show X - val y - D = -(val h + val l - X) by rw [hD]; ring, abs_neg]; exact H.hX
  have hpos : 0 < val d → 0 < X - val y := fun hp => by
    have hDp : 0 < D := by
      by_contra hn
      have := Model.roundAt_mono fmt (not_lt.1 hn) m
      rw [roundAtM_of_onGrid m onGrid_zero, ← vd] at this
      linarith only [this, hp]
    rw [abs_of_pos hDp] at hvD
    linarith only [(abs_lt.1 hvD).1]
  have hneg : val d < 0 → X - val y < 0 := fun hp => by
    have hDn : D < 0 := by
      by_contra hn
      have := Model.roundAt_mono fmt (not_lt.1 hn) m
      rw [roundAtM_of_onGrid m onGrid_zero, ← vd] at this
      linarith only [this, hp]
    rw [abs_of_neg hDn] at hvD
    linarith only [(abs_lt.1 hvD).2]
  have hne : X ≠ val y := fun h0 => by
    rcases lt_or_gt_of_ne hd0 with h | h
    · have := hneg h; linarith only [this, h0]
    · have := hpos h; linarith only [this, h0]
  refine ⟨fy, fun h0 => ?_, fun z fz => ⟨fun hz => ?_, fun hz => ?_⟩, signW_of_val fd hd0 hpos hneg,
    fun z fz hz => hne ?_⟩
  · rw [h0, zero_sub, abs_neg] at by1; linarith only [by1, hlo, X2]
  · by_contra hn
    have := Model.roundAt_mono fmt (not_le.1 hn).le m
    rw [roundAtM_of_onGrid m (onGrid_val fz), ← vy] at this
    linarith only [this, hz]
  · by_contra hn
    have := Model.roundAt_mono fmt (not_le.1 hn).le m
    rw [roundAtM_of_onGrid m (onGrid_val fz), ← vy] at this
    linarith only [this, hz]
  · rw [vy, ← hz, roundAtM_of_onGrid m (onGrid_val fz)]

/-! ## The program -/

private theorem unpackM {m : Mode} {pool : Nat → Binary32} {Γ : List Ty} {nms : List String} {ts : List Ty}
    {t : Ty} (c : Exp Γ (.tup ts)) (b : Exp (ts.reverseAux Γ) t) (ρ : Env Γ) :
    (Exp.unpack c b nms).evalM m pool ρ = b.evalM m pool (Env.pushT (c.evalM m pool ρ) ρ) := by
  simp only [Exp.evalM]

private theorem endsFree {Γ : List Ty} : (endsSIR (Γ := Γ)).noRnd = true := rfl

/-- The choice of the program, on the values of its operations. -/
private theorem pick (w lb ub d : Binary64) (r : Binary64 × Binary64 × Unit) :
    (if (bits64 w &&& 0x7fffffffffffffff#64).toNat <
        (if bits64 lb = bits64 ub then bits64 d &&& 0x7fffffffffffffff#64 else 0#64).toNat then
      ((endsSF lb (bits64 d)).1, (endsSF lb (bits64 d)).2, ()) else r) =
    ((if bits64 lb = bits64 ub ∧ (bits64 w &&& 0x7fffffffffffffff#64).toNat <
        (bits64 d &&& 0x7fffffffffffffff#64).toNat then endsSF lb (bits64 d) else (r.1, r.2.1)).1,
      (if bits64 lb = bits64 ub ∧ (bits64 w &&& 0x7fffffffffffffff#64).toNat <
        (bits64 d &&& 0x7fffffffffffffff#64).toNat then endsSF lb (bits64 d) else (r.1, r.2.1)).2, ()) := by
  by_cases h : bits64 lb = bits64 ub
  · rw [ite_eq_left h]
    simp only [h, true_and]
    split_ifs <;> rfl
  · rw [ite_eq_right h, show (0#64).toNat = 0 from rfl, ite_eq_right (Nat.not_lt_zero _),
      ite_eq_right fun c => h c.1]

/-- The test. -/
private theorem test_evalM (m : Mode) (nm name : String) (rest : Exp [.f64] (.tup [.f64, .f64]))
    (w mm l h a x : Binary64) :
    (rowTestIR nm rest).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons w (.cons mm (.cons l (.cons h (.cons a (.cons x .nil)))))) =
      ((if endsOKDD m w h l then endsSF (lbDD m w h l) (bits64 (errDD m (lbDD m w h l) h l))
          else (⟨name, rest⟩ : Fn1DI).runM m x).1,
        (if endsOKDD m w h l then endsSF (lbDD m w h l) (bits64 (errDD m (lbDD m w h l) h l))
          else (⟨name, rest⟩ : Fn1DI).runM m x).2, ()) := by
  have p := pick w (lbDD m w h l) (ubDD m w h l) (errDD m (lbDD m w h l) h l)
    (rest.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil))
  refine Eq.trans ?_ (p.trans ?_)
  · clear p
    simp only [rowTestIR, Exp.evalM, Env.get, decide_eq_true_eq, Exp.evalM_of_noRnd m _ _ endsFree, endsSIR_eval]
    rfl
  · clear p
    rfl

/-- The program computes its model. -/
theorem rowInIR_runM (m : Mode) (c : RowC) (lo len : BitVec 64) (nm name : String)
    (rest : Exp [.f64] (.tup [.f64, .f64])) (x : Binary64) :
    (⟨name, rowInIR c lo len nm rest⟩ : Fn1DI).runM m x =
      rowInF m c lo len (fun x => (⟨name, rest⟩ : Fn1DI).runM m x) x := by
  have key : (rowInIR c lo len nm rest).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((rowInF m c lo len (fun x => (⟨name, rest⟩ : Fn1DI).runM m x) x).1,
        (rowInF m c lo len (fun x => (⟨name, rest⟩ : Fn1DI).runM m x) x).2, ()) := by
    unfold rowInIR rowInF
    by_cases h : (absW x - lo).toNat < len.toNat
    · rw [ite_eq_left h]
      refine (qk_T _ _ ?_).trans ?_
      · simp only [Exp.evalM, Env.get]; exact decide_eq_true h
      rw [qk_let]
      refine (unpackM _ _ _).trans ?_
      refine (congrArg (fun k => Exp.evalM m _ _ (Env.pushT k _))
        (rowRedIR_evalM m _ CR.RowData.T c (d64 (absW x).toNat) x .nil)).trans ?_
      refine Eq.trans ?_ (test_evalM m nm name rest (rowInK m c x).2.2
        (rowM m c (d64 (absW x).toNat) x) (rowInK m c x).2.1 (rowInK m c x).1 (d64 (absW x).toNat) x)
      obtain ⟨c0, c1, c2, acos⟩ := c
      unfold rowInK rowWd
      cases acos <;>
        simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, Bool.false_eq_true,
          ite_false, ite_true]
    · rw [ite_eq_right h]
      refine (qk_F _ _ ?_).trans ?_
      · simp only [Exp.evalM, Env.get]; exact decide_eq_false h
      simp only [Exp.evalM, Env.get]
      rfl
  unfold Fn1DI.runM
  exact Prod.ext (congrArg (·.1) key) (congrArg (·.2.1) key)

/-! ## The functions -/

/-- The range `[lo, 1)` of the kernel, on the words. -/
private theorem range {x : Binary64} {lo len : BitVec 64} (hl : 2 ^ 52 ≤ lo.toNat)
    (he : lo.toNat + len.toNat = 0x3ff0000000000000) (h : (absW x - lo).toNat < len.toNat) :
    Fin64 x ∧ wordAbs lo.toNat ≤ val (d64 (absW x).toNat) ∧ val (d64 (absW x).toNat) < 1 ∧
      Fin64 (d64 (absW x).toNat) ∧ val (d64 (absW x).toNat) = |val x| := by
  have hb : (absW x).toNat < 2 ^ 63 := by rw [sp64_absW]; omega
  rw [BitVec.toNat_sub] at h
  have hw : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by rw [← sp64_absW]; omega
  have hxw := toNatBits_lt64 x
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨fa, -, va, hxa⟩ := sp64_abs hx (by omega)
  refine ⟨hx, ?_, ?_, fa, va.trans hxa.symm⟩
  · rw [va]; exact sp64_le hl hw.1
  · rw [va, ← sp64_wa_one]; exact sp64_lt (by omega) hw.2

/-- Off the domain and at `0` the program is `rest`. -/
private theorem off (m : Mode) (c : RowC) {lo len : BitVec 64} (rest : Binary64 → Binary64 × Binary64)
    {x : Binary64} (hl : 2 ^ 52 ≤ lo.toNat) (he : lo.toNat + len.toNat = 0x3ff0000000000000)
    (h : ¬ (Fin64 x ∧ |val x| ≤ 1) ∨ val x = 0) : rowInF m c lo len rest x = rest x := by
  unfold rowInF
  refine ite_eq_right fun hc => ?_
  obtain ⟨hx, a0, a1, -, e⟩ := range hl he hc
  rw [e] at a0 a1
  rcases h with h | h
  · exact h ⟨hx, a1.le⟩
  · rw [h, abs_zero] at a0; exact absurd a0 (not_le.2 (wordAbs_pos _))

/-- In the range the ends enclose, if those of `rest` do. -/
private theorem encl (m : Mode) (c : RowC) {lo len : BitVec 64} {rest : Binary64 → Binary64 × Binary64}
    {x : Binary64} {X : ℝ} (hr : EnclX (rest x).1 (rest x).2 X)
    (H : (absW x - lo).toNat < len.toNat → RowClose (rowHL m CR.RowData.T c (d64 (absW x).toNat) x).1
      (rowHL m CR.RowData.T c (d64 (absW x).toNat) x).2
      (rowWd c (d64 (absW x).toNat) (rowM m c (d64 (absW x).toNat) x)) X) :
    EnclX (rowInF m c lo len rest x).1 (rowInF m c lo len rest x).2 X := by
  unfold rowInF
  by_cases h : (absW x - lo).toNat < len.toNat
  · rw [ite_eq_left h]
    dsimp only
    split_ifs with ht
    · exact enclX_ends ((H h).ends m ht)
    · exact hr
  · rw [ite_eq_right h]; exact hr

/-- **`asinpi_in` with FMA in the mode `m`** (axiom `Mathri.TMD.asinpi_in_tmd`). -/
theorem asnRowIn_spec (name : String) (m : Mode) : AsinpiSpec64In ((asnRowInFn name).runM m) := by
  have run : ∀ x, (asnRowInFn name).runM m x = _ := fun x => rowInIR_runM m _ _ _ _ name _ x
  obtain ⟨h1, h2, h3⟩ := ansIn_spec name m
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [run]
    refine encl m _ (h1 x hx hx1) fun h => ?_
    obtain ⟨-, a0, a1, fa, e⟩ := range (by decide) (by decide) h
    exact asn_arm m fa hx e (le_trans (le_of_eq (by
      rw [show (0x3df0000000000000#64).toNat = 0x3df0000000000000 from rfl]; unfold wordAbs; norm_num)) a0) a1
  · rw [run, off m _ _ (by decide) (by decide) (.inl hx)]; exact h2 x hx
  · rw [run, off m _ _ (by decide) (by decide) (.inr h0)]; exact h3 x hx h0

/-- **`acospi_in` with FMA in the mode `m`** (axiom `Mathri.TMD.acospi_in_tmd`). -/
theorem acsRowIn_spec (name : String) (m : Mode) : AcospiSpec64In ((acsRowInFn name).runM m) := by
  have run : ∀ x, (acsRowInFn name).runM m x = _ := fun x => rowInIR_runM m _ _ _ _ name _ x
  obtain ⟨h1, h2⟩ := ancIn_spec name m
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · rw [run]
    refine encl m _ (h1 x hx hx1) fun h => ?_
    obtain ⟨-, a0, a1, fa, e⟩ := range (by decide) (by decide) h
    refine acs_arm m fa hx e (le_trans ?_ a0) a1
    rw [show (0x3c80000000000000#64).toNat = 0x3c80000000000000 from rfl]; unfold wordAbs; norm_num
  · rw [run, off m _ _ (by decide) (by decide) (.inl hx)]; exact h2 x hx

end Mathri.Atanpi.F64.AnyMode
