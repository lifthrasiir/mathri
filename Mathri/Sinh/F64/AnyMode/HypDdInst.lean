/-
`sinh_cr` and `cosh_cr` of the directed modes on the kernel of `Mathri.Sinh.hdSinh` and `hdCosh`, and their entries
of `Mathri.Registry.altDirs64`.
-/
module

public import Mathri.Sinh.F64.AnyMode.HypDdFn
public import Mathri.Sinh.F64.AnyMode.FullCr
public import Mathri.Sinh.F64.AnyMode.CoshCrSpec
public import Mathri.Sinh.F64.AnyMode.SinhCrSpec
public import Mathri.Exp.F64.Inst
public import Mathri.Exp2.F64.CR.QuickHData
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Real.Sinh
import Mathri.Sinh.F64.AnyMode.HypDd
import Mathri.Sinh.F64.AnyMode.HypSum
import Mathri.Sinh.F64.P0.Hyp

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (zwF zw_spec isRound_fin)

set_option exponentiation.threshold 2000

private theorem hyAbs_spec {x : Binary64} (hx : Fin64 x) : Fin64 (hyAbs x) ∧ val (hyAbs x) = |val x| := by
  have e : hyAbs x = ExecFloat.Binary.abs x := by rw [abs_eq_word]; unfold hyAbs; rw [word64_abs_toNat]
  rw [e]; exact ⟨abs_fin hx, val_abs hx⟩

/-- The width `c·W`. -/
private theorem wid (m : Mode) {c : Binary64} {wd : ℕ} {W K : ℝ} (fc : Fin64 c) (fw : Fin64 (d64 wd))
    (vw : val (d64 wd) = W) (W0 : 1 / 2 ^ 70 ≤ W) (W1 : W ≤ 1) (K0 : 1 ≤ K) (K1 : K ≤ 2 ^ 61) (h1 : 99 / 100 * K ≤ val c)
    (h2 : val c ≤ 101 / 100 * K) : Fin64 (ExecFloat.Binary.mul c (d64 wd) m) ∧
      |val (ExecFloat.Binary.mul c (d64 wd) m)| ≤ 2 ^ 80 ∧
      9999 / 10000 * (val c * W) ≤ val (ExecFloat.Binary.mul c (d64 wd) m) ∧
      val (ExecFloat.Binary.mul c (d64 wd) m) ≤ 2 * K := by
  have c0 : 0 < val c := by linarith only [h1, K0]
  have Wp : 0 < W := lt_of_lt_of_le (by positivity) W0
  have p0 : 0 < val c * W := mul_pos c0 Wp
  have p1 : val c * W ≤ 101 / 100 * K := (mul_le_of_le_one_right c0.le W1).trans h2
  have p2 : 99 / 100 / 2 ^ 70 ≤ val c * W := by
    have := mul_le_mul (le_trans (by linarith only [K0]) h1 : 99 / 100 ≤ val c) W0 (by positivity) c0.le
    linarith only [this]
  obtain ⟨f, e⟩ := mulM_err m fc fw (by
    rw [vw, abs_of_pos p0]
    refine p1.trans (le_trans ?_ (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (62 : ℤ) ≤ 1023)))
    norm_num at K1 ⊢; linarith only [K1])
  have e := weakM e
  rw [vw, abs_of_pos p0] at e
  obtain ⟨a, b⟩ := abs_le.1 e
  have lo : 9999 / 10000 * (val c * W) ≤ val (ExecFloat.Binary.mul c (d64 wd) m) := by
    norm_num at a p2 ⊢; linarith only [a, p2]
  have hi : val (ExecFloat.Binary.mul c (d64 wd) m) ≤ 2 * K := by norm_num at b ⊢; linarith only [b, p1, K0]
  refine ⟨f, ?_, lo, hi⟩
  rw [abs_of_nonneg (le_trans (by positivity) lo)]
  norm_num at K1 ⊢; linarith only [hi, K1]

private theorem wHdW_spec : Fin64 (d64 wHdW) ∧ val (d64 wHdW) = 11 / 2 ^ 72 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHdW) (q := 11 / 2 ^ 72) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem wHyW_spec : Fin64 (d64 wHyW) ∧ val (d64 wHyW) = 3433994715870003 / 2 ^ 110 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHyW) (q := 3433994715870003 / 2 ^ 110) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- The end: a pair near `V`, of size `K`, and the test. -/
private theorem hd_end (m : Mode) {h l c : Binary64} {V K : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fc : Fin64 c)
    (K0 : 1 ≤ K) (K1 : K ≤ 2 ^ 60) (hc : |val c - K| ≤ 1 / 1000 * K) (bh : |val h| ≤ 101 / 100 * K)
    (hV : |val h + val l - V| ≤ 9 / 2 ^ 72 * K) (bl : |val l| ≤ 97 / 10 ^ 8 * K) (V0 : 1 / 2 ^ 8 ≤ |V|) :
    zwF m h l (ExecFloat.Binary.mul c (d64 wHdW) m) id = altNaN64 ∨
      IsRound m V (zwF m h l (ExecFloat.Binary.mul c (d64 wHdW) m) id) := by
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨fw, bw, w1, w2⟩ := wid m fc wHdW_spec.1 wHdW_spec.2 (by norm_num) (by norm_num) K0
    (K1.trans (by norm_num)) (by linarith only [c1, K0]) (by linarith only [c2, K0])
  have b80 : ∀ {a : ℝ}, |a| ≤ 2 * K → |a| ≤ 2 ^ 80 := fun h => h.trans (by norm_num at K1 ⊢; linarith only [K1])
  rcases zw_spec m id fh fl fw (b80 (by linarith only [bh, K0])) (b80 (by linarith only [bl, K0])) bw hV (by
    have e : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1 : ℝ) / 2 ^ 1000 = t at e ⊢
    norm_num at w1 bl e ⊢; linarith only [w1, bl, e, c1, K0]) with h | ⟨y, e, fy, vy⟩
  · exact .inl h
  · right; rw [e]
    refine isRound_fin fy vy (le_trans ?_ V0)
    rw [show (1 : ℝ) / 2 ^ 8 = 2 ^ (-8 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The words of the range. -/
private theorem hd_range {x : Binary64} (hx : Fin64 x) (h : wHdLo ≤ aw x ∧ aw x < wHdHi) :
    1 / 2 ^ 8 ≤ |val x| ∧ |val x| ≤ 40 := by
  have hi := (word_cmp hx (c := wHdHi) (by decide)).1 h.2
  rw [show wordAbs wHdHi = 40 by unfold wordAbs wHdHi; norm_num] at hi
  obtain ⟨-, he, hg⟩ := word_cmp hx (c := wHdLo) (by decide)
  rw [show wordAbs wHdLo = 1 / 2 ^ 8 by unfold wordAbs wHdLo; norm_num] at he hg
  refine ⟨?_, hi.le⟩
  rcases h.1.eq_or_lt with h | h
  · exact (he h.symm).ge
  · exact (hg h).le

/-- **`sinh` rounded, or NaN.** -/
theorem hdFn_sinh_near {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    {slow : Fn1D} (slowName name : String) (hn : CrNear Real.sinh slow) :
    CrNear Real.sinh (hdFn true T slow slowName name) := by
  intro m hm x hx h0 h1
  rw [hdFn_sinh_runM]
  split_ifs with h
  · obtain ⟨b0, b1⟩ := hd_range hx h
    obtain ⟨fa, va⟩ := hyAbs_spec hx
    obtain ⟨K, K0, K1, -, -, fc, hc, ⟨fh, fl, bh, hV, bl⟩, -⟩ :=
      hdSC_spec hT hs m fa (by rw [va]; exact b0) (by rw [va]; exact b1)
    rw [va] at hV
    have key : ∀ y : Binary64, Fin64 y → Fin64 (hySgn y x) ∧
        (0 ≤ val x ∧ val (hySgn y x) = val y ∨ val x ≤ 0 ∧ val (hySgn y x) = -val y) := fun y fy => sgn_val hx fy
    obtain ⟨gh, kh⟩ := key _ fh
    obtain ⟨gl, kl⟩ := key _ fl
    have x0 : val x ≠ 0 := by intro h; rw [h, abs_zero] at b0; norm_num at b0
    have V0 : 1 / 2 ^ 8 ≤ |Real.sinh (val x)| := by
      rw [Real.abs_sinh]; exact b0.trans (Real.self_le_sinh_iff.2 (abs_nonneg _))
    unfold hdSinhCr hdW
    refine hd_end m gh gl fc K0 K1 hc ?_ ?_ ?_ V0
    · rcases kh with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · exact bh
      · rw [abs_neg]; exact bh
    · rcases kh with ⟨s, e⟩ | ⟨s, e⟩ <;> rcases kl with ⟨s', e'⟩ | ⟨s', e'⟩ <;> rw [e, e']
      · rwa [abs_of_nonneg s] at hV
      · exact absurd (le_antisymm s' s) x0
      · exact absurd (le_antisymm s s') x0
      · rw [abs_of_nonpos s, Real.sinh_neg] at hV
        rwa [← abs_neg, show ∀ a b c : ℝ, -(-a + -b - c) = a + b - -c from fun a b c => by ring]
    · rcases kl with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · exact bl
      · rw [abs_neg]; exact bl
  · exact hn m hm x hx h0 h1

/-- **`cosh` rounded, or NaN.** -/
theorem hdFn_cosh_near {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    {slow : Fn1D} (slowName name : String) (hn : CrNear Real.cosh slow) :
    CrNear Real.cosh (hdFn false T slow slowName name) := by
  intro m hm x hx h0 h1
  rw [hdFn_cosh_runM]
  split_ifs with h
  · obtain ⟨b0, b1⟩ := hd_range hx h
    obtain ⟨fa, va⟩ := hyAbs_spec hx
    obtain ⟨K, K0, K1, -, -, fc, hc, -, fh, fl, bh, hV, bl⟩ :=
      hdSC_spec hT hs m fa (by rw [va]; exact b0) (by rw [va]; exact b1)
    rw [va, Real.cosh_abs] at hV
    unfold hdCoshCr hdW
    have C1 := Real.one_le_cosh (val x)
    exact hd_end m fh fl fc K0 K1 hc bh hV bl (by
      rw [abs_of_nonneg (zero_le_one.trans C1)]; exact le_trans (by norm_num) C1)
  · exact hn m hm x hx h0 h1

private theorem cosh40 {t : ℝ} (h : |t| ≤ 40) : Real.cosh t ≤ 2 ^ 60 := by
  have e : Real.exp |t| ≤ 2 ^ 60 := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast; linarith only [h, this]
  have e1 : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg t))
  have e2 : (1 : ℝ) ≤ 2 ^ 60 := one_le_pow₀ (by norm_num)
  rw [← Real.cosh_abs, Real.cosh_eq]; linarith only [e, e1, e2]

/-- The first try of `cosh`. -/
theorem hyCoshCrFn_near {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    {slow : Fn1D} (slowName name : String) (hn : CrNear Real.cosh slow) :
    CrNear Real.cosh (hyCoshCrFn T slow slowName name) := by
  intro m hm x hx h0 h1
  rw [hyCoshCrFn_runM]
  split_ifs with h
  · obtain ⟨fa, va⟩ := hyAbs_spec hx
    have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hyAbs x))).toNat = aw x := by
      have hl : aw x < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
      unfold hyAbs
      rw [word64_abs_toNat, word64_toNat, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)]
    rw [hw, show (BitVec.ofNat 64 wHdHi).toNat = wHdHi from rfl] at h
    have b1 := (word_cmp hx (c := wHdHi) (by decide)).1 h
    rw [show wordAbs wHdHi = 40 by unfold wordAbs wHdHi; norm_num] at b1
    obtain ⟨fh, fl, ah, al, hV⟩ := hyCoshV hT hs m fa (by rw [va]; exact abs_nonneg _) (by rw [va]; linarith only [b1])
    rw [va, Real.cosh_abs] at ah al hV
    have C1 := Real.one_le_cosh (val x)
    have C2 := cosh40 b1.le
    unfold hyCoshCr
    dsimp only
    set h := (hyCh m (hyK m T (hyAbs x))).1
    set l := (hyCh m (hyK m T (hyAbs x))).2
    obtain ⟨v1, v2⟩ := abs_le.1 hV
    obtain ⟨l1, l2⟩ := abs_le.1 al
    have hlo : 9986 / 10000 * Real.cosh (val x) ≤ val h := by norm_num at v1 l2 ⊢; linarith only [v1, l2, C1]
    obtain ⟨fw, bw, w1, w2⟩ := wid m fh wHyW_spec.1 wHyW_spec.2 (by norm_num) (by norm_num) C1
      (C2.trans (by norm_num)) (by linarith only [hlo, C1]) (by linarith only [(abs_le.1 ah).2, C1])
    have b80 : ∀ {a : ℝ}, |a| ≤ 2 * Real.cosh (val x) → |a| ≤ 2 ^ 80 := fun h =>
      h.trans (by norm_num at C2 ⊢; linarith only [C2])
    have z := zw_spec m id fh fl fw (b80 (by linarith only [ah, C1])) (b80 (by linarith only [al, C1])) bw hV (by
      have e : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      generalize (1 : ℝ) / 2 ^ 1000 = t at e ⊢
      norm_num at w1 al e ⊢; linarith only [w1, al, e, hlo, C1])
    unfold zwF at z
    dsimp only [id] at z
    split_ifs with q
    · rw [ite_eq_left q] at z
      rcases z with z | ⟨y, e, fy, vy⟩
      · exact .inl z
      · right; rw [e]
        refine isRound_fin fy vy (le_trans ?_ (C1.trans (le_abs_self _)))
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    · exact hn m hm x hx h0 h1
  · exact hn m hm x hx h0 h1

namespace F64.AnyMode.HypDdInst

open Mathri.Exp2.F64.CR

/-- `mathri_sinh_cr`: below `2^-8`, and from `40` up, `Mathri.Sinh.shaCRFn`. -/
def sinh_cr : AltDir64 := sinhCrAll (hdFn true QuickHData.H512 (shaCRFn Mathri.Exp.F64.Inst.E "sinh_cr_any_far")
    "sinh_cr_any_far" "mathri_sinh_cr_any")
  (hdFn_sinh_near QuickHData.tabOK QuickHData.shortOK _ _ fun m _ x hx h0 h1 => by
    rw [shaCRFn_runM]; exact shaCR_spec Mathri.Exp.F64.Inst.inst m hx h0 h1)
  "mathri_sinh_cr_any" "Mathri.Sinh.F64.AnyMode.HypDdInst.sinh_cr"

/-- `mathri_cosh_cr`: the faster kernel first, `Mathri.Sinh.chaCRFn` below `2^-8` and from `40` up. -/
def cosh_cr : AltDir64 := coshCrAll (hyCoshCrFn QuickHData.H512 (hdFn false QuickHData.H512
      (chaCRFn Mathri.Exp.F64.Inst.E "cosh_cr_any_far") "cosh_cr_any_far" "cosh_cr_any_second")
    "cosh_cr_any_second" "mathri_cosh_cr_any")
  (hyCoshCrFn_near QuickHData.tabOK QuickHData.shortOK _ _
    (hdFn_cosh_near QuickHData.tabOK QuickHData.shortOK _ _ fun m _ x hx h0 h1 => by
      rw [chaCRFn_runM]; exact chaCR_spec Mathri.Exp.F64.Inst.inst m hx h0 h1))
  "mathri_cosh_cr_any" "Mathri.Sinh.F64.AnyMode.HypDdInst.cosh_cr"

end F64.AnyMode.HypDdInst

end Mathri.Sinh
