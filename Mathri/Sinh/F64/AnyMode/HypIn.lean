/-
The programs of `Mathri.Sinh.hdInFn` enclose `sinh`, `cosh` and `tanh` in every rounding mode wherever they do not
return NaN, and their entries of `Mathri.Registry.Entries.tryInsFma`.
-/
module

public import Mathri.Sinh.F64.AnyMode.HypInFn
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Promise.TryIn
public import Mathri.Sinh.Promise
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Real.Sinh
import Mathri.Sinh.F64.AnyMode.HypDd
import Mathri.Sinh.F64.AnyMode.HypDdInst
import Mathri.Sinh.F64.AnyMode.NoFma.CoshTryInSpec
import Mathri.Sinh.F64.AnyMode.NoFma.TanhTryInSpec
import Mathri.Sinh.F64.AnyMode.NoFma.TryInSpec
import Mathri.Sinh.F64.AnyMode.TanhDd
import Mathri.Sinh.F64.P0.Hyp

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (endsW endsW_encl scales_id)

set_option exponentiation.threshold 2000

private theorem hyAbs_spec {x : Binary64} (hx : Fin64 x) : Fin64 (hyAbs x) ∧ val (hyAbs x) = |val x| := by
  have e : hyAbs x = ExecFloat.Binary.abs x := by rw [abs_eq_word]; unfold hyAbs; rw [word64_abs_toNat]
  rw [e]; exact ⟨abs_fin hx, val_abs hx⟩

/-- The sign of `x` on both parts of a pair, for an odd `f`. -/
private theorem odd_pair {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) {x y z : Binary64} (hx : Fin64 x) (x0 : val x ≠ 0)
    (fy : Fin64 y) (fz : Fin64 z) : Fin64 (hySgn y x) ∧ Fin64 (hySgn z x) ∧ |val (hySgn y x)| = |val y| ∧
      |val (hySgn z x)| = |val z| ∧
      |val (hySgn y x) + val (hySgn z x) - f (val x)| = |val y + val z - f (abs (val x))| := by
  have key : ∀ y : Binary64, Fin64 y → Fin64 (hySgn y x) ∧
      (0 ≤ val x ∧ val (hySgn y x) = val y ∨ val x ≤ 0 ∧ val (hySgn y x) = -val y) := fun y fy => sgn_val hx fy
  obtain ⟨gy, ky⟩ := key y fy
  obtain ⟨gz, kz⟩ := key z fz
  refine ⟨gy, gz, ?_⟩
  rcases ky with ⟨s, e⟩ | ⟨s, e⟩ <;> rcases kz with ⟨s', e'⟩ | ⟨s', e'⟩ <;> rw [e, e']
  · exact ⟨rfl, rfl, by rw [abs_of_nonneg s]⟩
  · exact absurd (le_antisymm s' s) x0
  · exact absurd (le_antisymm s s') x0
  · refine ⟨abs_neg _, abs_neg _, ?_⟩
    rw [abs_of_nonpos s, hf, ← abs_neg]; congr 1; ring

private theorem ends_of (m : Mode) {h l w : Binary64} {V W : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fw : Fin64 w)
    (b1 : |val h| ≤ 2 ^ 80) (b2 : |val w| ≤ 2 ^ 80) (hW : 0 < W) (hV : |val h + val l - V| ≤ W)
    (hl : |val l| ≤ |val h| / 4) (hWh : W ≤ |val h| / 8) (h0 : 1 / 2 ^ 20 ≤ |val h|)
    (hw : W + (|val l| + val w) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val w)
    (hn : ¬ ExecFloat.Binary.isNaN (endsW m w h l id).1 = true) :
    EnclX (endsW m w h l id).1 (endsW m w h l id).2 V := by
  have up : (2 : ℝ) ^ 80 ≤ 2 ^ 600 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have lo : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 20 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact endsW_encl m fh fl fw (lo.trans h0) (b1.trans up) hl (b2.trans up) hV hWh hw one_pos (mul_one V).symm
    (scales_id m V) hn

private theorem e1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- `sinh a` is no small part of `cosh a` from `2^-8` up. -/
private theorem sinh_part {a : ℝ} (h : 1 / 2 ^ 8 ≤ a) : 3 / 1000 * Real.cosh a ≤ Real.sinh a := by
  have e1 := Real.add_one_le_exp (2 * a)
  have e2 : Real.exp (2 * a) * Real.exp (-a) = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
  have e3 := Real.exp_pos (-a)
  have e4 := mul_le_mul_of_nonneg_right (show 1 + 2 / 2 ^ 8 ≤ Real.exp (2 * a) by linarith only [e1, h]) e3.le
  rw [e2] at e4
  rw [Real.cosh_eq, Real.sinh_eq]; norm_num at e4; linarith only [e4, e3]

/-- The words of a range from `2^-8`. -/
private theorem range8 {x : Binary64} (hx : Fin64 x) {H : ℕ} {B : ℝ} (hH : 2 ^ 52 ≤ H) (hB : wordAbs H = B)
    (h : wHdLo ≤ aw x ∧ aw x < H) : 1 / 2 ^ 8 ≤ |val x| ∧ |val x| < B := by
  have hi := (word_cmp hx (c := H) hH).1 h.2
  rw [hB] at hi
  obtain ⟨-, he, hg⟩ := word_cmp hx (c := wHdLo) (by decide)
  rw [show wordAbs wHdLo = 1 / 2 ^ 8 by unfold wordAbs wHdLo; norm_num] at he hg
  refine ⟨?_, hi⟩
  rcases h.1.eq_or_lt with h | h
  · exact (he h.symm).ge
  · exact (hg h).le

private theorem w40 : wordAbs wHdHi = 40 := by unfold wordAbs wHdHi; norm_num

/-- The width of `sinh` and `cosh`. -/
private theorem wid_ok {m : Mode} {c : Binary64} {K L : ℝ} (fc : Fin64 c) (K0 : 1 ≤ K) (K1 : K ≤ 2 ^ 60)
    (hc : |val c - K| ≤ 1 / 1000 * K) (hL : L ≤ 97 / 10 ^ 8 * K) :
    Fin64 (ExecFloat.Binary.mul c (d64 wHdW) m) ∧ |val (ExecFloat.Binary.mul c (d64 wHdW) m)| ≤ 2 ^ 80 ∧
      9 / 2 ^ 72 * K + (L + val (ExecFloat.Binary.mul c (d64 wHdW) m)) / 2 ^ 52 + 1 / 2 ^ 1000 ≤
        val (ExecFloat.Binary.mul c (d64 wHdW) m) := by
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨fw, bw, w1, -⟩ := hdWid m fc wHdW_spec.1 wHdW_spec.2 (by norm_num) (by norm_num) K0
    (K1.trans (by norm_num)) (by linarith only [c1, K0]) (by linarith only [c2, K0])
  refine ⟨fw, bw, ?_⟩
  have e := e1000
  generalize (1 : ℝ) / 2 ^ 1000 = t at e ⊢
  norm_num at w1 hL e ⊢; linarith only [w1, hL, e, c1, K0]

theorem hdSinhIn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    (m : Mode) {x : Binary64} (hx : Fin64 x) (b0 : 1 / 2 ^ 8 ≤ |val x|) (b1 : |val x| ≤ 40)
    (hn : ¬ ExecFloat.Binary.isNaN (hdSinhIn m T x).1 = true) :
    EnclX (hdSinhIn m T x).1 (hdSinhIn m T x).2 (Real.sinh (val x)) := by
  obtain ⟨fa, va⟩ := hyAbs_spec hx
  obtain ⟨K, K0, K1, hKC, -, fc, hc, ⟨fh, fl, bh, hV, bl⟩, -⟩ :=
    hdSC_spec hT hs m fa (by rw [va]; exact b0) (by rw [va]; exact b1)
  rw [va] at hV hKC
  have x0 : val x ≠ 0 := by intro h; rw [h, abs_zero] at b0; norm_num at b0
  obtain ⟨gh, gl, ah, al, aV⟩ := odd_pair Real.sinh_neg hx x0 fh fl
  rw [← aV] at hV
  have p := sinh_part b0
  have lo : 29 / 10000 * K ≤ |val (hdSinh m T (hyAbs x)).1| := by
    have a := abs_sub_abs_le_abs_sub (Real.sinh |val x|) (val (hdSinh m T (hyAbs x)).1 + val (hdSinh m T (hyAbs x)).2)
    have b := abs_add_le (val (hdSinh m T (hyAbs x)).1) (val (hdSinh m T (hyAbs x)).2)
    have c := le_abs_self (Real.sinh |val x|)
    rw [abs_sub_comm (Real.sinh |val x|), ← aV] at a
    norm_num at hV bl; linarith only [a, b, c, hV, bl, p, hKC, K0]
  unfold hdSinhIn hdW at hn ⊢
  obtain ⟨fw, bw, hw⟩ := wid_ok (m := m) fc K0 K1 hc (al.le.trans bl)
  refine ends_of m gh gl fw ?_ bw (by positivity) hV ?_ ?_ ?_ hw hn
  · rw [ah]; norm_num at K1 ⊢; linarith only [bh, K1]
  · rw [ah, al]; linarith only [lo, bl, K0]
  · rw [ah]; norm_num; linarith only [lo, K0]
  · rw [ah]; norm_num; linarith only [lo, K0]

theorem hdCoshIn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    (m : Mode) {x : Binary64} (hx : Fin64 x) (b0 : 1 / 2 ^ 8 ≤ |val x|) (b1 : |val x| ≤ 40)
    (hn : ¬ ExecFloat.Binary.isNaN (hdCoshIn m T x).1 = true) :
    EnclX (hdCoshIn m T x).1 (hdCoshIn m T x).2 (Real.cosh (val x)) := by
  obtain ⟨fa, va⟩ := hyAbs_spec hx
  obtain ⟨K, K0, K1, hKC, -, fc, hc, -, fh, fl, bh, hV, bl⟩ :=
    hdSC_spec hT hs m fa (by rw [va]; exact b0) (by rw [va]; exact b1)
  rw [va, Real.cosh_abs] at hV hKC
  have lo : 9 / 10 * K ≤ |val (hdCosh m T (hyAbs x)).1| := by
    have a := (abs_le.1 hV).1
    have b := (abs_le.1 bl).2
    have c := le_abs_self (val (hdCosh m T (hyAbs x)).1)
    norm_num at a; linarith only [a, b, c, hKC, K0]
  unfold hdCoshIn hdW at hn ⊢
  obtain ⟨fw, bw, hw⟩ := wid_ok (m := m) fc K0 K1 hc bl
  refine ends_of m fh fl fw ?_ bw (by positivity) hV ?_ ?_ ?_ hw hn
  · norm_num at K1 ⊢; linarith only [bh, K1]
  · linarith only [lo, bl, K0]
  · norm_num; linarith only [lo, K0]
  · norm_num; linarith only [lo, K0]

theorem tdIn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    (m : Mode) {x : Binary64} (hx : Fin64 x) (b0 : 1 / 2 ^ 8 ≤ |val x|) (b1 : |val x| ≤ 40)
    (hn : ¬ ExecFloat.Binary.isNaN (tdIn m T x).1 = true) :
    EnclX (tdIn m T x).1 (tdIn m T x).2 (Real.tanh (val x)) := by
  obtain ⟨fa, va⟩ := hyAbs_spec hx
  obtain ⟨K, K0, K1, hKC, -, -, -, ⟨f1, f2, a1, a2, a3⟩, g1, g2, c1, c2, c3⟩ :=
    hdSC_spec hT hs m fa (by rw [va]; exact b0) (by rw [va]; exact b1)
  rw [va] at a2 c2 hKC
  have S0 : 0 ≤ Real.sinh |val x| := Real.sinh_nonneg_iff.2 (abs_nonneg _)
  obtain ⟨fq, ft, hV, bt, bq⟩ := tdQ_spec m f1 f2 g1 g2 K0 K1 a1 a3 a2 c1 c3 c2 hKC (by
    rw [abs_of_nonneg S0]; exact (Real.sinh_lt_cosh _).le)
  rw [← Real.tanh_eq_sinh_div_cosh] at hV
  have x0 : val x ≠ 0 := by intro h; rw [h, abs_zero] at b0; norm_num at b0
  obtain ⟨gq, gt, aq, at', aV⟩ := odd_pair Real.tanh_neg hx x0 fq ft
  have p : 3 / 1000 ≤ Real.tanh |val x| := by
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _)]; exact sinh_part b0
  have lo : 29 / 10000 ≤ |val (tdQ m (hdSinh m T (hyAbs x)) (hdCosh m T (hyAbs x))).1| := by
    have a := (abs_le.1 hV).1
    have b := (abs_le.1 bt).2
    have c := le_abs_self (val (tdQ m (hdSinh m T (hyAbs x)) (hdCosh m T (hyAbs x))).1)
    norm_num at a; linarith only [a, b, c, p]
  rw [← aV] at hV
  obtain ⟨fw, vw⟩ : Fin64 (d64 wTdW) ∧ val (d64 wTdW) = 32 / 2 ^ 72 := by
    obtain ⟨f, v⟩ := of_decodes (w := wTdW) (q := 32 / 2 ^ 72) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  unfold tdIn at hn ⊢
  dsimp only at hn ⊢
  refine ends_of m gq gt fw ?_ (by rw [vw]; norm_num) (by norm_num) hV ?_ ?_ ?_ ?_ hn
  · rw [aq]; exact bq.trans (by norm_num)
  · rw [aq, at']; linarith only [lo, bt]
  · rw [aq]; norm_num; linarith only [lo]
  · rw [aq]; norm_num; linarith only [lo]
  · rw [at', vw]
    have e := e1000
    generalize (1 : ℝ) / 2 ^ 1000 = t at e ⊢
    norm_num at bt e ⊢; linarith only [bt, e]

/-! ## The entries -/

namespace F64.AnyMode.HypIn

open Mathri.Exp2.F64.CR

def sinhFn : Fn1DI := hdInFn wHdHi QuickHData.H512 hdSinhInTail shaTryFn "sinh_in_any_far" "mathri_sinh_in"
def coshFn : Fn1DI := hdInFn wHdHi QuickHData.H512 hdCoshInTail chTryFn "cosh_in_any_far" "mathri_cosh_in"
def tanhFn : Fn1DI := hdInFn wTd20 QuickHData.H512 tdInTail thTryFn "tanh_in_any_far" "mathri_tanh_in"

theorem sinhFn_spec (m : Mode) (x : Binary64) (hn : ¬ ExecFloat.Binary.isNaN (sinhFn.runM m x).1 = true) :
    Fin64 x ∧ EnclX (sinhFn.runM m x).1 (sinhFn.runM m x).2 (Real.sinh (val x)) ∧
      (val x = 0 → sinhFn.runM m x = (x, x)) := by
  unfold sinhFn at hn ⊢
  rw [hdInFn_runM (by decide) (by decide) _ _ _ m x (hdSinhIn_evalM _ m x)] at hn ⊢
  split_ifs at hn ⊢ with h
  · have hx := fin_of_aw (h.2.trans (by decide))
    obtain ⟨b0, b1⟩ := range8 hx (by decide) w40 h
    exact ⟨hx, hdSinhIn_spec QuickHData.tabOK QuickHData.shortOK m hx b0 b1.le hn, fun h0 => by
      rw [h0, abs_zero] at b0; norm_num at b0⟩
  · exact shaTryFn_spec m x hn

theorem coshFn_spec (m : Mode) (x : Binary64) (hn : ¬ ExecFloat.Binary.isNaN (coshFn.runM m x).1 = true) :
    Fin64 x ∧ EnclX (coshFn.runM m x).1 (coshFn.runM m x).2 (Real.cosh (val x)) := by
  unfold coshFn at hn ⊢
  rw [hdInFn_runM (by decide) (by decide) _ _ _ m x (hdCoshIn_evalM _ m x)] at hn ⊢
  split_ifs at hn ⊢ with h
  · have hx := fin_of_aw (h.2.trans (by decide))
    obtain ⟨b0, b1⟩ := range8 hx (by decide) w40 h
    exact ⟨hx, hdCoshIn_spec QuickHData.tabOK QuickHData.shortOK m hx b0 b1.le hn⟩
  · exact chTryFn_spec m x hn

theorem tanhFn_spec (m : Mode) (x : Binary64) (hn : ¬ ExecFloat.Binary.isNaN (tanhFn.runM m x).1 = true) :
    Fin64 x ∧ EnclX (tanhFn.runM m x).1 (tanhFn.runM m x).2 (Real.tanh (val x)) ∧
      (val x = 0 → tanhFn.runM m x = (x, x)) := by
  unfold tanhFn at hn ⊢
  rw [hdInFn_runM (by decide) (by decide) _ _ _ m x (tdIn_evalM _ m x)] at hn ⊢
  split_ifs at hn ⊢ with h
  · have hx := fin_of_aw (h.2.trans (by decide))
    obtain ⟨b0, b1⟩ := range8 hx (by decide) (show wordAbs wTd20 = 20 by unfold wordAbs wTd20; norm_num) h
    exact ⟨hx, tdIn_spec QuickHData.tabOK QuickHData.shortOK m hx b0 (by linarith only [b1]) hn, fun h0 => by
      rw [h0, abs_zero] at b0; norm_num at b0⟩
  · exact thTryFn_spec m x hn

def sinh_in : Mathri.TryIn where
  F := sinhIn
  onRun := SinhSpec64In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn1DI.runM_nearest f
    change SinhSpec64In f.run ↔ SinhSpec64In (f.runM .nearest)
    rw [e]
  fn := sinhFn
  anyMode m f hf := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf
    have key (x : Binary64) (hx : ¬ Fin64 x) : (sinhIn.progs.orElse
        (sinhIn.progs.runM m sinhFn) f) x = f x := by
      refine ite_eq_left ?_
      by_contra c
      exact hx (sinhFn_spec m x c).1
    refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
    · change EnclX (ite _ (f x) (sinhFn.runM m x)).1 (ite _ (f x) (sinhFn.runM m x)).2 _
      split_ifs with c
      · exact h1 x hx
      · exact (sinhFn_spec m x c).2.1
    · rw [key _ (by decide +kernel)]; exact h2
    · rw [key _ (by decide +kernel)]; exact h3
    · rw [key x (Mathri.Sinh.nan_not_fin hx)]; exact h4 x hx
    · change ite _ (f x) (sinhFn.runM m x) = (x, x)
      split_ifs with c
      · exact h5 x hx h0
      · exact (sinhFn_spec m x c).2.2 h0
  theorem_ := "Mathri.Sinh.F64.AnyMode.HypIn.sinh_in"

def cosh_in : Mathri.TryIn where
  F := coshIn
  onRun := CoshSpec64In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn1DI.runM_nearest f
    change CoshSpec64In f.run ↔ CoshSpec64In (f.runM .nearest)
    rw [e]
  fn := coshFn
  anyMode m f hf := by
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have key (x : Binary64) (hx : ¬ Fin64 x) : (coshIn.progs.orElse
        (coshIn.progs.runM m coshFn) f) x = f x := by
      refine ite_eq_left ?_
      by_contra c
      exact hx (coshFn_spec m x c).1
    refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
    · change EnclX (ite _ (f x) (coshFn.runM m x)).1 (ite _ (f x) (coshFn.runM m x)).2 _
      split_ifs with c
      · exact h1 x hx
      · exact (coshFn_spec m x c).2
    · rw [key _ (by decide +kernel)]; exact h2
    · rw [key _ (by decide +kernel)]; exact h3
    · rw [key x (Mathri.Sinh.nan_not_fin hx)]; exact h4 x hx
  theorem_ := "Mathri.Sinh.F64.AnyMode.HypIn.cosh_in"

def tanh_in : Mathri.TryIn where
  F := tanhIn
  onRun := TanhSpec64In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn1DI.runM_nearest f
    change TanhSpec64In f.run ↔ TanhSpec64In (f.runM .nearest)
    rw [e]
  fn := tanhFn
  anyMode m f hf := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf
    have key (x : Binary64) (hx : ¬ Fin64 x) : (tanhIn.progs.orElse
        (tanhIn.progs.runM m tanhFn) f) x = f x := by
      refine ite_eq_left ?_
      by_contra c
      exact hx (tanhFn_spec m x c).1
    refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
    · change EnclX (ite _ (f x) (tanhFn.runM m x)).1 (ite _ (f x) (tanhFn.runM m x)).2 _
      split_ifs with c
      · exact h1 x hx
      · exact (tanhFn_spec m x c).2.1
    · rw [key _ (by decide +kernel)]; exact h2
    · rw [key _ (by decide +kernel)]; exact h3
    · rw [key x (Mathri.Sinh.nan_not_fin hx)]; exact h4 x hx
    · change ite _ (f x) (tanhFn.runM m x) = (x, x)
      split_ifs with c
      · exact h5 x hx h0
      · exact (tanhFn_spec m x c).2.2 h0
  theorem_ := "Mathri.Sinh.F64.AnyMode.HypIn.tanh_in"

end F64.AnyMode.HypIn

end Mathri.Sinh
