/-
`sinh` and `cosh` of the directed modes on every input, with the kernel on tables of `Mathri.Sinh.hyK` in the
middle (`Mathri.Sinh.hySinhFn`, `hyCoshFn`), and the entries of `Mathri.Registry.altModes64` of the programs
with FMA.
-/
module

public import Mathri.Sinh.F64.AnyMode.HypFn
public import Mathri.Sinh.F64.AnyMode.FullInst
public import Mathri.Exp2.F64.CR.QuickHData
import Mathri.Sinh.F64.AnyMode.HypSum
import Mathri.Sinh.F64.AnyMode.SinhPath
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Sinh.F64.CR.HypQuickRel
import Mathri.Sinh.F64.P0.Hyp
import Mathri.Sinh.F64.Wide

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem hyAbs_spec {x : Binary64} (hx : Fin64 x) : Fin64 (hyAbs x) ∧ val (hyAbs x) = |val x| := by
  have e : hyAbs x = ExecFloat.Binary.abs x := by rw [abs_eq_word]; unfold hyAbs; rw [word64_abs_toNat]
  rw [e]; exact ⟨abs_fin hx, val_abs hx⟩

/-- The sign of `x` put back on a faithful value of `|x|`. -/
private theorem sgn_faithful {x y : Binary64} (hx : Fin64 x) (fy : Fin64 y)
    (h : abs (val y - Real.sinh (abs (val x))) ≤ ulp (Real.sinh (abs (val x)))) :
    Fin64 (hySgn y x) ∧ |val (hySgn y x) - Real.sinh (val x)| ≤ ulp (Real.sinh (val x)) := by
  obtain ⟨fs, k⟩ := sgn_val hx fy
  change Fin64 (hySgn y x) at fs
  change _ ∧ val (hySgn y x) = _ ∨ _ ∧ val (hySgn y x) = _ at k
  refine ⟨fs, ?_⟩
  rcases k with ⟨h0, k⟩ | ⟨h0, k⟩ <;> rw [k]
  · rwa [abs_of_nonneg h0] at h
  · rw [abs_of_nonpos h0, Real.sinh_neg, ulp_neg] at h
    rwa [show -val y - Real.sinh (val x) = -(val y - -Real.sinh (val x)) by ring, abs_neg]

private theorem bounds {X : ℝ} (h : |X| ≤ 620) : 1002 / 1000 * Real.cosh X ≤ 2 ^ (1000 : ℤ) := by
  have h1 := cosh_wide h
  have h2 : (2 : ℝ) ^ 984 ≤ 2 ^ (1000 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show (2 : ℝ) ^ 984 = 2 * 2 ^ 983 by rw [← pow_succ']] at h2
  have h3 := Real.one_le_cosh X
  linarith only [h1, h2, h3]

private theorem small1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 100 := by
  refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -7)) ?_
  norm_num

theorem hySinh_faithful {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| ≤ 620) :
    Fin64 (hySinhF m T x) ∧ |val (hySinhF m T x) - Real.sinh (val x)| ≤ ulp (Real.sinh (val x)) := by
  obtain ⟨fa, va⟩ := hyAbs_spec hx
  obtain ⟨fh, fl, ah, al, hV⟩ := hySinhV hT hs m fa (by rw [va]; exact abs_nonneg _) (by rw [va]; exact h2)
  rw [va, Real.cosh_abs] at ah al hV
  have hc := cosh_le_sinh h1
  have hc0 := Real.one_le_cosh (val x)
  have hs0 : 0 < |Real.sinh (val x)| := by linarith only [hc, hc0]
  have vs : Real.sinh |val x| = |Real.sinh (val x)| := (Real.abs_sinh _).symm
  rw [vs] at hV
  have hlo : |Real.sinh (val x)| * (977 / 1000) ≤ |val (hySh m (hyK m T (hyAbs x))).1| := by
    have a := abs_sub_abs_le_abs_sub |Real.sinh (val x)|
      (val (hySh m (hyK m T (hyAbs x))).1 + val (hySh m (hyK m T (hyAbs x))).2)
    rw [abs_sub_comm, abs_abs] at a
    have b := abs_add_le (val (hySh m (hyK m T (hyAbs x))).1) (val (hySh m (hyK m T (hyAbs x))).2)
    norm_num [-abs_abs] at a b hV al hc ⊢; linarith only [a, b, hV, al, hc, hs0]
  have h100 : 1 / 17 ≤ |Real.sinh (val x)| := by linarith only [hc, hc0]
  obtain ⟨fy, ey⟩ := fixDD_faithful hm fh fl (small1000.trans (by linarith only [hlo, h100]))
    (ah.trans (bounds h2)) (by norm_num at al hc ⊢; linarith only [al, hc, hlo, hs0]) (v := |Real.sinh (val x)|)
    (by rw [abs_abs]; exact small1000.trans (by linarith only [h100])) (by
      rw [abs_abs]; refine hV.trans ?_; norm_num at hc ⊢; linarith only [hc, hs0])
  rw [← vs] at ey
  exact sgn_faithful hx fy ey

theorem hyCosh_faithful {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (h2 : |val x| ≤ 620) :
    Fin64 (hyCoshF m T x) ∧ |val (hyCoshF m T x) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x)) := by
  obtain ⟨fa, va⟩ := hyAbs_spec hx
  obtain ⟨fh, fl, ah, al, hV⟩ := hyCoshV hT hs m fa (by rw [va]; exact abs_nonneg _) (by rw [va]; exact h2)
  rw [va, Real.cosh_abs] at ah al hV
  have hc0 := Real.one_le_cosh (val x)
  have vc : |Real.cosh (val x)| = Real.cosh (val x) := abs_of_pos (Real.cosh_pos _)
  have hlo : Real.cosh (val x) * (977 / 1000) ≤ |val (hyCh m (hyK m T (hyAbs x))).1| := by
    have a := abs_sub_abs_le_abs_sub (Real.cosh (val x))
      (val (hyCh m (hyK m T (hyAbs x))).1 + val (hyCh m (hyK m T (hyAbs x))).2)
    rw [abs_sub_comm, vc] at a
    have b := abs_add_le (val (hyCh m (hyK m T (hyAbs x))).1) (val (hyCh m (hyK m T (hyAbs x))).2)
    norm_num at a b hV al ⊢; linarith only [a, b, hV, al, hc0]
  exact fixDD_faithful hm fh fl (small1000.trans (by linarith only [hlo, hc0]))
    (ah.trans (bounds h2)) (by norm_num at al ⊢; linarith only [al, hlo, hc0])
    (by rw [vc]; exact small1000.trans (by linarith only [hc0])) (by
      rw [vc]; refine hV.trans ?_; norm_num; linarith only [hc0])

/-! ## The programs -/

private theorem lt620 {x : Binary64} (hx : Fin64 x) (h : aw x < 0x4083600000000000) : |val x| ≤ 620 := by
  have := (word_cmp hx (c := 0x4083600000000000) (by norm_num)).1 h
  rw [show wordAbs 0x4083600000000000 = 620 by unfold wordAbs; norm_num] at this
  exact this.le

theorem hySinhFn_near {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) (name : String) : SinhNear 0x4083600000000000 (hySinhFn T name) := by
  intro m hm x hx h1 h2
  rw [hySinhFn_runM]
  obtain ⟨fa, va⟩ := hyAbs_spec hx
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hyAbs x))).toNat = aw x := by
    have hl : aw x < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
    unfold hyAbs
    rw [word64_abs_toNat, word64_toNat, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)]
  rw [hw, show wQuickLoS.toNat = 0x3fb0000000000000 from rfl]
  have c16 := word_cmp hx (c := 0x3fb0000000000000) (by norm_num)
  rw [show wordAbs 0x3fb0000000000000 = 1 / 16 by unfold wordAbs; norm_num] at c16
  split_ifs with h
  · have b1 : 1 / 2 ^ 26 ≤ |val x| := by
      obtain ⟨-, he, hg⟩ := word_cmp hx (c := wSinhTinyQ) (by decide)
      rw [show wordAbs wSinhTinyQ = 1 / 2 ^ 26 by unfold wordAbs wSinhTinyQ; norm_num] at he hg
      rcases h1.eq_or_lt with h | h
      · exact (he h.symm).ge
      · exact (hg h).le
    have b2 := c16.1 h
    obtain ⟨fy, ey⟩ := shaSmall_spec hm fa (by rw [va]; exact b1) (by rw [va]; linarith only [b2])
    rw [va] at ey
    exact sgn_faithful hx fy ey
  · refine hySinh_faithful hT hs hm hx ?_ (lt620 hx h2)
    rcases (not_lt.1 h).eq_or_lt with h | h
    · exact (c16.2.1 h.symm).ge
    · exact (c16.2.2 h).le

theorem hyCoshFn_near {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) (name : String) : CoshNear 0x4083600000000000 (hyCoshFn T name) := by
  intro m hm x hx _ h2
  rw [hyCoshFn_runM]
  exact hyCosh_faithful hT hs hm hx (lt620 hx h2)

namespace F64.AnyMode.HypInst

open Mathri.Exp2.F64.CR Mathri.Sinh.F64.AnyMode.FullInst

/-- `sinh` on every input, printed as `name`. -/
def sinhAll (name : String) : Fn1D := sinhFull 0x4083600000000000 (hySinhFn QuickHData.H512 name) name

theorem sinhAll_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    SinhSpec64 ((sinhAll name).runM m) 0 :=
  sinhFull_spec name (by decide) (hySinhFn_near QuickHData.tabOK QuickHData.shortOK name) m hm

/-- `cosh` on every input, printed as `name`. -/
def coshAll (name : String) : Fn1D := coshFull 0x4083600000000000 (hyCoshFn QuickHData.H512 name) name

theorem coshAll_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    CoshSpec64 ((coshAll name).runM m) 0 :=
  coshFull_spec name (by decide) (hyCoshFn_near QuickHData.tabOK QuickHData.shortOK name) m hm

def sinh_p0 : AltMode64 := ofSinhAll Sinh.F64.QuickInst.sinhP0 (by decide) (sinhAll "mathri_sinh_p0_any")
  (sinhAll_spec _) "Mathri.Sinh.F64.AnyMode.HypInst.sinh_p0"
def sinh_p5 : AltMode64 := ofSinhAll Sinh.F64.QuickInst.sinhP5 (by decide) (sinhAll "mathri_sinh_p5_any")
  (sinhAll_spec _) "Mathri.Sinh.F64.AnyMode.HypInst.sinh_p5"
def cosh_p0 : AltMode64 := ofCoshAll Sinh.F64.QuickInst.coshP0 (by decide) (coshAll "mathri_cosh_p0_any")
  (coshAll_spec _) "Mathri.Sinh.F64.AnyMode.HypInst.cosh_p0"
def cosh_p2 : AltMode64 := ofCoshAll Sinh.F64.QuickInst.coshP2 (by decide) (coshAll "mathri_cosh_p2_any")
  (coshAll_spec _) "Mathri.Sinh.F64.AnyMode.HypInst.cosh_p2"
def cosh_p5 : AltMode64 := ofCoshAll Sinh.F64.QuickInst.coshP5 (by decide) (coshAll "mathri_cosh_p5_any")
  (coshAll_spec _) "Mathri.Sinh.F64.AnyMode.HypInst.cosh_p5"

end F64.AnyMode.HypInst

end Mathri.Sinh
