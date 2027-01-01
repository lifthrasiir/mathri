/-
`mathri_sinc_p0` with FMA outside round-to-nearest (`Mathri.AltMode64`), in the caller's mode for `|x| < 2^900`,
within one ulp and without an axiom (`p0`): the double-double of the sine with FMA (`Mathri.Sin.anWHL`) over `x`,
whose reciprocal does not wait for it (`Mathri.Special.F64.qxF`).
-/
module

public import Mathri.Special.Sinc.F64.AnyMode.NoFma
public import Mathri.Special.F64.QuotExactM
public import Mathri.Sin.F64.AnyMode.WideHL
import Mathri.Tan.F64.AnyMode.Spec
import Mathri.Special.Sinc.Real
import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.Core
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.Special.F64.UlpRel
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Sinc.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Sin Mathri.Sin.F64.TableData FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The model. -/
noncomputable def siWF (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLo.toNat then
    ExecFloat.Binary.ofNatBits wOne
  else
    ExecFloat.Binary.mul (qxF m (anWHL false ws m 0#32 x).1 (anWHL false ws m 0#32 x).2
      (ExecFloat.Binary.mul x (sincK x) m)) (sincK x) m

/-- The program. -/
def siWFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word wLo)) false)
      (.note (.rem "sinc x rounds to 1 or its neighbour below 2^-27.") (.f64 wOne))
      (.let_ "k" (.ite (.ult (v# 0) (.word wMid)) (.f64 wOne) (.f64 wDown))
        (.unpack (ts := [.f64, .f64]) (names := ["h", "l"])
          (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) "sin_any_wide_hl" .hot
            (anWHLIR false ws 0#32) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) .tnil))))
          (.mul64 (.let_ "D" (.mul64 (v# 5) (v# 2)) qxIR) (v# 2))))))⟩

theorem siWFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (siWFn ws name).runM m x = siWF ws m x := by
  have h := anWHLIR_evalM false ws 0#32 m x
  unfold env3 at h
  simp only [siWFn, Fn1D.runM, siWF, sincK, Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  simp only [h, qxIR_evalM]

/-- **The main arm**: `2^-27 ≤ |x| < 2^900`. -/
private theorem main_arm {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ (900 : ℤ)) :
    let y := ExecFloat.Binary.mul
      (qxF m (anWHL false T.ws m 0#32 x).1 (anWHL false T.ws m 0#32 x).2 (ExecFloat.Binary.mul x (sincK x) m)) (sincK x) m
    Fin64 y ∧ |val y - Real.sinc (val x)| ≤ ulp (Real.sinc (val x)) := by
  intro y'
  obtain ⟨k, hk, fK, vK, xlo, xhi⟩ := scale hx hlo hhi
  have pk := two_zpow_pos k
  have pk' := two_zpow_pos (-k)
  have ax : 0 < |val x| := lt_of_lt_of_le (by positivity) hlo
  have h0 : val x ≠ 0 := abs_pos.1 ax
  have sl := sin_low hx hlo
  have e0 : val x + (0#32).toNat * Real.pi / 128 = val x := by simp
  have H := anWHL_near false T_ok d1TabCR_ok m 0#32 hx hlo (by rw [e0]; exact sl)
    (by rw [e0]; exact fun h => (Mathri.Tan.sc_low (onGrid_val hx) hlo h).1.2)
  rw [e0] at H
  have s1 := Real.abs_sin_le_one (val x)
  have hs : Real.sin (val x) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) sl)
  have hxK : |val x * 2 ^ k| = |val x| * 2 ^ k := by rw [abs_mul, abs_of_pos pk]
  have gx : OnGrid (val x * 2 ^ k) := tq_grid (onGrid_val hx) (by
    rw [hxK]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans xlo)
  obtain ⟨fD, vD⟩ := tq_scale m hx fK vK gx (by
    rw [hxK]; exact xhi.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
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
  have D0 : (2 : ℝ) ^ (-390 : ℤ) ≤ |val (ExecFloat.Binary.mul x (sincK x) m)| := by rw [vD, hxK]; exact xlo
  have as : 0 < |Real.sin (val x)| := lt_of_lt_of_le (by positivity) sl
  have hv := H.hv
  have hl := H.hl
  have hh : 999 / 1000 * |Real.sin (val x)| ≤ |val (anWHL false T.ws m 0#32 x).1| ∧
      |val (anWHL false T.ws m 0#32 x).1| ≤ 1001 / 1000 * |Real.sin (val x)| := by
    have a := abs_sub_abs_le_abs_sub (Real.sin (val x)) (val (anWHL false T.ws m 0#32 x).1 + val (anWHL false T.ws m 0#32 x).2)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val (anWHL false T.ws m 0#32 x).1) (val (anWHL false T.ws m 0#32 x).2)
    have c := abs_sub (val (anWHL false T.ws m 0#32 x).1 + val (anWHL false T.ws m 0#32 x).2) (val (anWHL false T.ws m 0#32 x).2)
    rw [add_sub_cancel_right] at c
    have d := abs_le_of_sub hv
    constructor <;> linarith only [a, b, c, d, hv, hl, as]
  have ew : w * (val x * 2 ^ k) = Real.sin (val x) := by
    rw [hw, ev, zpow_neg]; field_simp
  obtain ⟨fy, ey⟩ := qx_faithful hm H.fh H.fl fD
    (by
      refine le_trans ?_ hh.1
      have : (2 : ℝ) ^ (-100 : ℤ) ≤ 999 / 1000 * (1 / 2 ^ 61) := by norm_num
      linarith only [this, sl])
    (by
      refine hh.2.trans ?_
      have : (2 : ℝ) ≤ 2 ^ (100 : ℤ) := by norm_num
      linarith only [this, s1]) D0 (by rw [vD, hxK]; exact xhi) (by linarith only [hl, hh.1, as])
    (v := w) (by
      rw [vD, ew]
      exact hv.trans (mul_le_mul_of_nonneg_right (by norm_num) as.le))
  generalize hq : qxF m (anWHL false T.ws m 0#32 x).1 (anWHL false T.ws m 0#32 x).2
    (ExecFloat.Binary.mul x (sincK x) m) = q at fy ey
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

/-- **`sinc` with FMA in the directed modes**, within one ulp. -/
theorem siWF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (hhi : |val x| < 2 ^ (900 : ℤ)) :
    (Fin64 (siWF T.ws m x) ∧ |val (siWF T.ws m x) - Real.sinc (val x)| ≤ ulp (Real.sinc (val x))) ∧
      (val x = 0 → siWF T.ws m x = ExecFloat.Binary.ofNatBits wOne) := by
  unfold siWF
  have e1 : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
  have c1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLo.toNat ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000 := by rw [word64_abs_toNat]; rfl
  split_ifs with h
  · have small : |val x| < 1 / 2 ^ 27 :=
      e1 ▸ (word_cmp hx (c := 0x3e40000000000000) (by norm_num)).1 (c1.1 h)
    obtain ⟨fo, vo⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
    push_cast at vo
    exact ⟨⟨fo, by rw [vo]; exact tiny_sinc small⟩, fun _ => rfl⟩
  have hlo : 1 / 2 ^ 27 ≤ |val x| :=
    e1 ▸ word_ge hx (c := 0x3e40000000000000) (by norm_num) (mt c1.2 h)
  refine ⟨main_arm hm hx hlo hhi, fun h0 => ?_⟩
  rw [h0, abs_zero] at hlo
  exact absurd hlo (not_le.2 (by positivity))

set_option compiler.extract_closed false in
/-- The program of `mathri_sinc_p0` with FMA outside round-to-nearest. -/
def anyWFn : Fn1D := siWFn T.ws "mathri_sinc_p0_any"

theorem anyWFn_alt : Alt anyWFn := fun hm _ hx hhi => by
  rw [show anyWFn = siWFn T.ws "mathri_sinc_p0_any" from rfl, siWFn_runM]
  exact siWF_spec hm hx hhi

/-- The entry for `Mathri.Registry.altModes64`. -/
def p0 : AltMode64 := entry Sinc.F64.P0.Gen.certified rfl anyWFn anyWFn_alt "p0"

end Mathri.Special.Sinc.F64.AnyMode
