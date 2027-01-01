/-
`mathri_sinc_p0` outside round-to-nearest (`Mathri.AltMode64`): `Mathri.Special.Sinc.F64.AnyMode.siFn`,
in the caller's mode for `|x| < 2^900`, within one ulp, without FMA and without an axiom (`p0NoFma`), and what the program with
FMA (`Mathri.Special.Sinc.F64.AnyMode.Fma`) shares with it.
-/
module

public import Mathri.Special.Sinc.F64.AnyMode.NoFmaFn
public import Mathri.Special.Sinc.F64.P0.Gen
public import Mathri.Special.Sinc.Promise
public import Mathri.Sin.F64.TableData
public import Mathri.Promise.Alt64
import Mathri.Special.F64.QuotMaskM.Spec
import Mathri.Special.Sinc.Real
import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.AnyMode.NoFma.Spec
import Mathri.Sin.F64.Core
import Mathri.Real.SinTaylor
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.Special.F64.UlpRel
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Sinc.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Sin Mathri.Sin.F64.TableData FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The word of `2^900`: the alternative runs below it. -/
def wTop : BitVec 64 := 0x7830000000000000#64

theorem tiny_sinc {v : ℝ} (hv : |v| < 1 / 2 ^ 27) : |1 - Real.sinc v| ≤ ulp (Real.sinc v) := by
  have h2 : v ^ 2 ≤ 1 / 2 ^ 54 := by
    have := mul_le_mul hv.le hv.le (abs_nonneg v) (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 27)
    rw [abs_mul_abs_self] at this
    rw [sq]; exact this.trans (by norm_num)
  have h := Sinc.sinc_small (hv.le.trans (by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1))
  have a := abs_le.1 h
  have h3 : v ^ 2 / 5 ≤ 1 / 2 ^ 54 := (div_le_self (sq_nonneg v) (by norm_num)).trans h2
  have s1 : 1 / 2 ≤ Real.sinc v := by
    have : (1 : ℝ) / 2 ^ 54 ≤ 1 / 2 := by norm_num
    linarith only [a.2, h3, this]
  have u := ulp_ge (Real.sinc v)
  rw [abs_of_nonneg (le_trans (by norm_num) s1), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
  have h4 := mul_le_mul_of_nonneg_left s1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have h5 : (1 : ℝ) / 2 ^ 53 * (1 / 2) = 1 / 2 ^ 54 := by norm_num
  exact h.trans (by linarith only [h3, h4, h5, u])

/-- The scale of `x`. -/
theorem scale {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hhi : |val x| < 2 ^ (900 : ℤ)) :
    ∃ k : ℤ, (k = 0 ∨ k = -640) ∧ Fin64 (sincK x) ∧ val (sincK x) = 2 ^ k ∧
      2 ^ (-390 : ℤ) ≤ |val x| * 2 ^ k ∧ |val x| * 2 ^ k ≤ 2 ^ (390 : ℤ) := by
  have eM : wordAbs 0x57b0000000000000 = 2 ^ (380 : ℤ) := by unfold wordAbs; norm_num
  have c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wMid.toNat ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x57b0000000000000 := by
    rw [word64_abs_toNat]; rfl
  have p27 : (1 : ℝ) / 2 ^ 27 = 2 ^ (-27 : ℤ) := by rw [zpow_neg, one_div]; norm_cast
  unfold sincK
  split_ifs with h
  · have lt := eM ▸ (word_cmp hx (c := 0x57b0000000000000) (by norm_num)).1 (c.1 h)
    obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
    push_cast at v
    refine ⟨0, .inl rfl, f, by rw [v, zpow_zero], ?_, ?_⟩
    · rw [zpow_zero, mul_one]
      exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-390 : ℤ) ≤ -27)).trans (p27 ▸ hlo)
    · rw [zpow_zero, mul_one]
      exact lt.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  · have ge := eM ▸ word_ge hx (c := 0x57b0000000000000) (by norm_num) (mt c.2 h)
    obtain ⟨f, v⟩ := of_decodes (w := wDown) (q := 1 / 2 ^ 640) (by decide +kernel)
    push_cast at v
    have vk : (1 : ℝ) / 2 ^ 640 = 2 ^ (-640 : ℤ) := by rw [zpow_neg, one_div]; norm_cast
    refine ⟨-640, .inr rfl, f, v.trans vk, ?_, ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ge (two_zpow_pos _).le)
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · refine (mul_le_mul_of_nonneg_right hhi.le (two_zpow_pos _).le).trans ?_
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem sin_low {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    1 / 2 ^ 61 ≤ |Real.sin (val x)| := by
  by_cases h : 1 / 2 ^ 26 ≤ |val x|
  · exact d1_sin_lower (onGrid_val hx) h (abs_val_lt_1024 hx)
  · have h26 := (not_le.1 h).le
    have hs := Mathri.Real.abs_sin_sub_self_le (val x)
    have h3 : |val x| ^ 3 ≤ (1 / 2 ^ 26) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h26 3
    have h4 := abs_sub_abs_le_abs_sub (val x) (Real.sin (val x))
    rw [abs_sub_comm] at h4
    linarith only [hs, h3, h4, hlo, show (1 : ℝ) / 2 ^ 61 ≤ 1 / 2 ^ 27 - (1 / 2 ^ 26) ^ 3 / 6 by norm_num]

/-- **The main arm**: `2^-27 ≤ |x| < 2^900`. -/
private theorem main_arm {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ (900 : ℤ)) :
    let y := ExecFloat.Binary.mul
      (qmF m (tqN m (anNfHL T.ws m 0#32 x).1 (anNfHL T.ws m 0#32 x).2)
        (tqE m (anNfHL T.ws m 0#32 x).1 (anNfHL T.ws m 0#32 x).2)
        (ExecFloat.Binary.mul x (sincK x) m) (ExecFloat.Binary.ofNatBits 0)) (sincK x) m
    Fin64 y ∧ |val y - Real.sinc (val x)| ≤ ulp (Real.sinc (val x)) := by
  intro y'
  obtain ⟨k, hk, fK, vK, xlo, xhi⟩ := scale hx hlo hhi
  have pk := two_zpow_pos k
  have pk' := two_zpow_pos (-k)
  have ax : 0 < |val x| := lt_of_lt_of_le (by positivity) hlo
  have h0 : val x ≠ 0 := abs_pos.1 ax
  have H := anNfSin_near T_ok d1TabCR_ok m hx hlo
  have sl := sin_low hx hlo
  have s1 := Real.abs_sin_le_one (val x)
  obtain ⟨fN, fe, n0, n1, ne, nv⟩ := tq_spec m H le_rfl sl s1
  have hs : Real.sin (val x) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) sl)
  have hxK : |val x * 2 ^ k| = |val x| * 2 ^ k := by rw [abs_mul, abs_of_pos pk]
  have gx : OnGrid (val x * 2 ^ k) := tq_grid (onGrid_val hx) (by
    rw [hxK]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans xlo)
  obtain ⟨fD, vD⟩ := tq_scale m hx fK vK gx (by
    rw [hxK]; exact xhi.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at vz
  set v := Real.sinc (val x) with hv
  have ev : v = Real.sin (val x) / val x := Real.sinc_of_ne_zero h0
  have av1 : |v| ≤ 1 := by
    rw [ev, abs_div, div_le_one ax]; exact Real.abs_sin_le_abs
  have vlo : (2 : ℝ) ^ (-961 : ℤ) ≤ |v| := by
    rw [ev, abs_div, le_div_iff₀ ax]
    refine (mul_le_mul_of_nonneg_left hhi.le (two_zpow_pos _).le).trans ?_
    rw [← zpow_add₀ (by norm_num)]
    refine le_trans (le_of_eq ?_) sl
    rw [show (-961 : ℤ) + 900 = -61 by norm_num, zpow_neg, one_div]; norm_cast
  set w := v * 2 ^ (-k) with hw
  have aw : |w| = |v| * 2 ^ (-k) := by rw [hw, abs_mul, abs_of_pos pk']
  have wv : w * 2 ^ k = v := by
    rw [hw, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  have wlo : (2 : ℝ) ^ (-600 : ℤ) ≤ |w| := by
    rw [aw]
    rcases hk with rfl | rfl
    · rw [neg_zero, zpow_zero, mul_one, ev, abs_div, le_div_iff₀ ax]
      have xs : |val x| ≤ 2 ^ (390 : ℤ) := by rwa [zpow_zero, mul_one] at xhi
      refine (mul_le_mul_of_nonneg_left xs (two_zpow_pos _).le).trans ?_
      rw [← zpow_add₀ (by norm_num)]
      refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-600 : ℤ) + 390 ≤ -61))
        (le_trans (le_of_eq ?_) sl)
      rw [zpow_neg, one_div]; norm_cast
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right vlo pk'.le)
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have D0 : (2 : ℝ) ^ (-390 : ℤ) ≤ |val (ExecFloat.Binary.mul x (sincK x) m)| := by rw [vD, hxK]; exact xlo
  obtain ⟨fy, ey⟩ := qm_faithful hm (N := tqN m (anNfHL T.ws m 0#32 x).1 (anNfHL T.ws m 0#32 x).2)
    (e1 := tqE m (anNfHL T.ws m 0#32 x).1 (anNfHL T.ws m 0#32 x).2)
    (D := ExecFloat.Binary.mul x (sincK x) m) (e2 := ExecFloat.Binary.ofNatBits 0)
    ⟨fN, fe, fD, fz, by
      refine le_trans ?_ n0
      rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num),
      n1.trans ((zpow_one (2 : ℝ)).symm.le.trans big), D0, by rw [vD, hxK]; exact xhi, ne,
      by rw [vz, abs_zero]; positivity⟩
    (v := w) wlo (by
      rw [vz, add_zero, vD]
      have e : w = Real.sin (val x) / (val x * 2 ^ k) := by
        rw [hw, ev, zpow_neg]; field_simp
      rw [e]
      refine (qm_quo (B := val x * 2 ^ k) (mul_ne_zero h0 pk.ne') nv ?_).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num))
      rw [sub_self, abs_zero]; positivity)
  generalize hq : qmF m (tqN m (anNfHL T.ws m 0#32 x).1 (anNfHL T.ws m 0#32 x).2)
    (tqE m (anNfHL T.ws m 0#32 x).1 (anNfHL T.ws m 0#32 x).2)
    (ExecFloat.Binary.mul x (sincK x) m) (ExecFloat.Binary.ofNatBits 0) = q at fy ey
  have ey' : y' = ExecFloat.Binary.mul q (sincK x) m := by rw [← hq]
  have m1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-961 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have uv : ulp w * 2 ^ k = ulp v := by
    have h := ulp_mul_two_zpow (v := w) k
      ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans wlo) (by rw [wv]; exact m1022.trans vlo)
    rw [wv] at h; exact h.symm
  have err : |val q * 2 ^ k - v| ≤ ulp v := by
    rw [← wv, ← sub_mul, abs_mul, abs_of_pos pk, wv, ← uv]
    exact mul_le_mul_of_nonneg_right ey pk.le
  have uvle : ulp v ≤ 1 / 2 ^ 52 * |v| :=
    ulp_le_rel_mul ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans vlo)
  have a := abs_sub_abs_le_abs_sub (val q * 2 ^ k) v
  have a' := abs_sub_abs_le_abs_sub v (val q * 2 ^ k)
  rw [abs_sub_comm v] at a'
  have ylt : |val q * 2 ^ k| < 2 ^ (1024 : ℤ) := by
    have b : |val q * 2 ^ k| ≤ 2 := by linarith only [a, err, uvle, av1]
    refine b.trans_lt ?_
    exact (zpow_one (2 : ℝ)).symm.le.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have ylo : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val q * 2 ^ k| := by
    have b : |v| / 2 ≤ |val q * 2 ^ k| := by linarith only [a', err, uvle, abs_nonneg v]
    refine le_trans ?_ ((div_le_div_of_nonneg_right vlo (by norm_num)).trans b)
    rw [le_div_iff₀ (by norm_num), ← zpow_add_one₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fm, vm⟩ := tq_scale m fy fK vK (tq_grid (onGrid_val fy) ylo) ylt
  rw [ey']
  exact ⟨fm, by rw [vm]; exact err⟩

/-- **`sinc` in the directed modes**, within one ulp. -/
theorem siF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (hhi : |val x| < 2 ^ (900 : ℤ)) : Fin64 (siF T.ws m x) ∧
      |val (siF T.ws m x) - Real.sinc (val x)| ≤ ulp (Real.sinc (val x)) := by
  unfold siF
  have e1 : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
  have c1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLo.toNat ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000 := by rw [word64_abs_toNat]; rfl
  split_ifs with h
  · have small : |val x| < 1 / 2 ^ 27 :=
      e1 ▸ (word_cmp hx (c := 0x3e40000000000000) (by norm_num)).1 (c1.1 h)
    obtain ⟨fo, vo⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
    push_cast at vo
    exact ⟨fo, by rw [vo]; exact tiny_sinc small⟩
  have hlo : 1 / 2 ^ 27 ≤ |val x| :=
    e1 ▸ word_ge hx (c := 0x3e40000000000000) (by norm_num) (mt c1.2 h)
  exact main_arm hm hx hlo hhi

theorem top_cond {x : Binary64} (h : alt64Cond wTop x) :
    Fin64 x ∧ |val x| < 2 ^ (900 : ℤ) := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wTop.toNat = 0x7830000000000000 from rfl] at h
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have e : wordAbs 0x7830000000000000 = 2 ^ (900 : ℤ) := by unfold wordAbs; norm_num
  exact ⟨fx, e ▸ (word_cmp fx (c := 0x7830000000000000) (by norm_num)).1 h⟩

set_option compiler.extract_closed false in
/-- The program of `mathri_sinc_p0` outside round-to-nearest. -/
def anyFn : Fn1D := siFn T.ws "mathri_sinc_p0_any"

/-- What a program of the caller's mode for `|x| < 2^900` promises. -/
def Alt (f : Fn1D) : Prop :=
  ∀ {m : Mode}, (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ {x : Binary64}, Fin64 x → |val x| < 2 ^ (900 : ℤ) →
    (Fin64 (f.runM m x) ∧ |val (f.runM m x) - Real.sinc (val x)| ≤ ulp (Real.sinc (val x))) ∧
      (val x = 0 → f.runM m x = ExecFloat.Binary.ofNatBits wOne)

theorem anyFn_alt : Alt anyFn := by
  intro m hm x hx hhi
  rw [show anyFn.runM m x = siF T.ws m x from siFn_runM ..]
  refine ⟨siF_spec hm hx hhi, fun h0 => ?_⟩
  have e1 : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
  have c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000 := by
    by_contra d
    have := e1 ▸ word_ge hx (c := 0x3e40000000000000) (by norm_num) d
    rw [h0, abs_zero] at this
    exact absurd this (not_le.2 (by positivity))
  unfold siF
  rw [ite_eq_left (by rw [word64_abs_toNat]; exact c1)]

/-- The entry for the round-to-nearest program `C` and the program `f` of the directed modes. -/
def entry (C : CertifiedSinc64) (h0 : C.p = 0) (f : Fn1D) (ha : Alt f) (thm : String) : AltMode64 where
  F := Sinc.sinc
  onRun g := fun | .cr => False | .p n => Sinc.SincSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Sinc.ofSinc C
  alt := f
  bound := wTop
  anyMode m hm := by
    have hf := C.sound
    have run : ∀ x : Binary64, alt64Cond wTop x → m ≠ .nearest → ∀ g : Fn1D,
        g.runAlt64 f wTop m x = f.runM m x := by
      intro x hx hn g
      unfold Fn1D.runAlt64
      rw [ite_eq_left ⟨hn, hx⟩]
    have other : ∀ x : Binary64, (m = .nearest ∨ ¬ alt64Cond wTop x) → ∀ g : Fn1D,
        g.runAlt64 f wTop m x = g.run x := by
      intro x h g
      unfold Fn1D.runAlt64
      rw [ite_eq_right]
      rintro ⟨c1, c2⟩
      rcases h with h | h
      · exact c1 h
      · exact h c2
    have noni : ∀ x : Binary64, ¬ Fin64 x → ∀ g : Fn1D, g.runAlt64 f wTop m x = g.run x :=
      fun x h g => other x (.inr fun c => h (top_cond c).1) g
    refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
    · show Fin64 (Fn1D.runAlt64 _ f wTop m x) ∧ |val (Fn1D.runAlt64 _ f wTop m x) - _| ≤ _
      by_cases c : m ≠ .nearest ∧ alt64Cond wTop x
      · rw [run x c.2 c.1, h0, zpow_zero, one_mul]
        exact (ha (hm.resolve_left c.1) hx (top_cond c.2).2).1
      · rw [other x (by
          by_cases h : m = .nearest
          · exact .inl h
          · exact .inr fun a => c ⟨h, a⟩)]
        exact hf.1 x hx
    · show Fn1D.runAlt64 _ f wTop m x = _
      by_cases c : m ≠ .nearest ∧ alt64Cond wTop x
      · rw [run x c.2 c.1]
        exact (ha (hm.resolve_left c.1) hx (top_cond c.2).2).2 h0
      · rw [other x (by
          by_cases h : m = .nearest
          · exact .inl h
          · exact .inr fun a => c ⟨h, a⟩)]
        exact hf.2.1 x hx h0
    · show Fn1D.runAlt64 _ f wTop m _ = _
      rw [noni _ (by
        intro h
        have := (fin_iff_word64 _).1 h
        unfold F64.inf64 at this
        rw [toNatBits_ofNatBits64 _ (by norm_num)] at this
        omega)]
      exact hf.2.2.1
    · show Fn1D.runAlt64 _ f wTop m _ = _
      rw [noni _ (by
        intro h
        have := (fin_iff_word64 _).1 h
        unfold F64.ninf64 at this
        rw [toNatBits_ofNatBits64 _ (by norm_num)] at this
        omega)]
      exact hf.2.2.2.1
    · show ExecFloat.Binary.isNaN (Fn1D.runAlt64 _ f wTop m x) = true
      rw [noni x (nan_not_fin hx)]
      exact hf.2.2.2.2 x hx
  theorem_ := "Mathri.Special.Sinc.F64.AnyMode." ++ thm

/-- The entry for `Mathri.Registry.altModes64NoFma`. -/
def p0NoFma : AltMode64 := entry Sinc.F64.P0.Gen.noFma rfl anyFn anyFn_alt "p0NoFma"

end Mathri.Special.Sinc.F64.AnyMode
