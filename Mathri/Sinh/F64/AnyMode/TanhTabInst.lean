/-
`tanh` of the directed modes on every input, with the table kernels of `Mathri.Sinh.tmTL` in the middle
(`Mathri.Sinh.tmFaithFn`, `tmQuickFn`), and the entries of `Mathri.Registry.altModes64` of the programs with FMA.
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhTabFn
public import Mathri.Sinh.F64.AnyMode.FullInst
public import Mathri.Sinh.F64.P2.GenTanhTab
import Mathri.Sinh.F64.AnyMode.TanhPoly
import Mathri.Sinh.F64.AnyMode.TanhTab
import Mathri.Sinh.F64.CR.TanhQuickB
import Mathri.Sinh.F64.TanhSpec
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem hyAbs_spec {x : Binary64} (hx : Fin64 x) : Fin64 (hyAbs x) ∧ val (hyAbs x) = |val x| := by
  have e : hyAbs x = ExecFloat.Binary.abs x := by rw [abs_eq_word]; unfold hyAbs; rw [word64_abs_toNat]
  rw [e]; exact ⟨abs_fin hx, val_abs hx⟩

/-- The sign of `x` put back on a faithful value of `|x|`. -/
private theorem sgn_faithful {x y : Binary64} (hx : Fin64 x) (fy : Fin64 y)
    (h : abs (val y - Real.tanh (abs (val x))) ≤ ulp (Real.tanh (abs (val x)))) :
    Fin64 (hySgn y x) ∧ |val (hySgn y x) - Real.tanh (val x)| ≤ ulp (Real.tanh (val x)) := by
  obtain ⟨fs, k⟩ := sgn_val hx fy
  change Fin64 (hySgn y x) at fs
  change _ ∧ val (hySgn y x) = _ ∨ _ ∧ val (hySgn y x) = _ at k
  refine ⟨fs, ?_⟩
  rcases k with ⟨h0, k⟩ | ⟨h0, k⟩ <;> rw [k]
  · rwa [abs_of_nonneg h0] at h
  · rw [abs_of_nonpos h0, Real.tanh_neg, ulp_neg] at h
    rwa [show -val y - Real.tanh (val x) = -(val y - -Real.tanh (val x)) by ring, abs_neg]

/-- The two ranges of the programs: below `1/16` the value is `tmSmallF`'s, faithful. -/
private theorem ranges {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (h1 : wTanhTinyQ ≤ aw x) (h2 : aw x < 0x40330fc1931f09ca) :
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hyAbs x))).toNat < wQuickLoT.toNat ∧ Fin64 (tmSmallF m x) ∧
        |val (tmSmallF m x) - Real.tanh (val x)| ≤ ulp (Real.tanh (val x))) ∨
      (¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hyAbs x))).toNat < wQuickLoT.toNat ∧
        1 / 16 ≤ |val x| ∧ |val x| < 20) := by
  obtain ⟨fa, va⟩ := hyAbs_spec hx
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hyAbs x))).toNat = aw x := by
    have hl : aw x < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
    unfold hyAbs
    rw [word64_abs_toNat, word64_toNat, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)]
  rw [hw]
  have c16 := word_cmp hx (c := wQuickLoT.toNat) (by decide)
  rw [wordAbs_tqW.1] at c16
  have c27 := word_cmp hx (c := 0x3e40000000000000) (by norm_num)
  rw [th_wa_tiny] at c27
  have c20 := (word_cmp hx (c := 0x40330fc1931f09ca) (by norm_num)).1 h2
  rw [th_wa_one] at c20
  by_cases h : aw x < wQuickLoT.toNat
  · refine .inl ⟨h, ?_⟩
    have b1 : 1 / 2 ^ 27 ≤ |val x| := by
      rcases (show 0x3e40000000000000 ≤ aw x from h1).eq_or_lt with h | h
      · exact (c27.2.1 h.symm).ge
      · exact (c27.2.2 h).le
    have b2 := c16.1 h
    obtain ⟨fy, ey⟩ := thaPoly_spec hm fa (by rw [va]; exact b1) (by rw [va]; linarith only [b2])
    rw [va] at ey
    exact sgn_faithful hx fy ey
  · refine .inr ⟨h, ?_, c20.trans (by norm_num)⟩
    rcases (not_lt.1 h).eq_or_lt with h | h
    · exact (c16.2.1 h.symm).ge
    · exact (c16.2.2 h).le

theorem tmFaithFn_near {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true)
    (hTl : tqTlOK T = true) (name : String) : TanhNear (tmFaithFn T name) 0 := by
  intro m hm x hx h1 h2
  rw [tmFaithFn_runM, one_ulp]
  rcases ranges hm hx h1 h2 with ⟨h, k⟩ | ⟨h, k1, k2⟩
  · rw [ite_eq_left h]; exact k
  · rw [ite_eq_right h]; exact tmFaith_spec hT hTB hTl hm hx k1 k2

theorem tmQuickFn_near {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true)
    (hTl : tqTlOK T = true) (name : String) : TanhNear (tmQuickFn T name) 2 := by
  intro m hm x hx h1 h2
  rw [tmQuickFn_runM]
  rcases ranges hm hx h1 h2 with ⟨h, k, e⟩ | ⟨h, k1, k2⟩
  · rw [ite_eq_left h]; exact close_mono ⟨k, by rw [one_ulp]; exact e⟩ (by norm_num)
  · rw [ite_eq_right h]; exact tmQuick_spec hT hTB hTl m hx k1 k2

namespace F64.AnyMode.TanhTabInst

open Mathri.Sinh.F64.CR Mathri.Sinh.F64.P2.GenTanhTab Mathri.Sinh.F64.AnyMode.FullInst

/-- `tanh`, faithful on every input, printed as `name`. -/
def tanhAll (name : String) : Fn1D := tanhFull (tmFaithFn TanhQuickData.T264 name) name

/-- `tanh` within 4 ulp on every input, printed as `name`. -/
def tanhAllP2 (name : String) : Fn1D := tanhFull (tmQuickFn TanhQuickData.T264 name) name

theorem tanhAll_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    TanhSpec64 ((tanhAll name).runM m) 0 :=
  tanhFull_spec le_rfl name (tmFaithFn_near TanhQuickData.tabOK TanhQuickData.tabBOK tlOK name) m hm

theorem tanhAllP2_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    TanhSpec64 ((tanhAllP2 name).runM m) 2 :=
  tanhFull_spec (by norm_num) name (tmQuickFn_near TanhQuickData.tabOK TanhQuickData.tabBOK tlOK name) m hm

def tanh_p0 : AltMode64 := ofTanhAll Sinh.F64.QuickInst.tanhP0 (tanhAll "mathri_tanh_p0_any")
  (tanhAll_spec _) "Mathri.Sinh.F64.AnyMode.TanhTabInst.tanh_p0"
def tanh_p2 : AltMode64 := ofTanhAll Sinh.F64.QuickInst.tanhP2 (tanhAllP2 "mathri_tanh_p2_tab_any")
  (tanhAllP2_spec _) "Mathri.Sinh.F64.AnyMode.TanhTabInst.tanh_p2"

end F64.AnyMode.TanhTabInst

end Mathri.Sinh
