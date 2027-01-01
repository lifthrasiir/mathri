/-
The programs of `Mathri.Tan.F64.AnyMode.Fn` keep their promises for `|x| < 2^29`: `tanAnyF` is
faithful in the directed modes (`tanAnyF_spec`), and `tanAnyCR` is NaN or `tan x` rounded in the
mode, from `2^-27` (`tanAnyCR_spec`).
-/
module

public import Mathri.Tan.F64.AnyMode.Fn
public import Mathri.Sin.F64.AnyMode.Spec
public import Mathri.Tan.Promise
public import Mathri.Promise.Alt64
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.RelLower
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `sin` and `cos` at a grid point from `2^-27` to `2^29` are not small beside it. -/
theorem sc_low {x : ℝ} (hg : OnGrid x) (hlo : 1 / 2 ^ 27 ≤ |x|) (hhi : |x| < 2 ^ 29) :
    (1 / 2 ^ 70 ≤ |Real.sin x| ∧ |x| ≤ 2 ^ 84 * |Real.sin x|) ∧
      (1 / 2 ^ 70 ≤ |Real.cos x| ∧ |x| ≤ 2 ^ 84 * |Real.cos x|) := by
  rcases lt_or_ge |x| 1 with h | h
  · have h1 := Real.sin_ge_sub_cube (abs_nonneg x)
    have h2 : |x| ^ 3 ≤ |x| := by
      calc |x| ^ 3 ≤ |x| ^ 1 := pow_le_pow_of_le_one (abs_nonneg x) h.le (by norm_num)
        _ = |x| := pow_one _
    have h3 : Real.sin |x| ≤ |Real.sin x| := by
      rcases abs_choice x with e | e <;> rw [e]
      · exact le_abs_self _
      · rw [Real.sin_neg]; exact neg_le_abs _
    have c1 := Real.one_sub_sq_div_two_le_cos (x := x)
    have c2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) h.le
    have c3 := le_abs_self (Real.cos x)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [h1, h2, h3, hlo, c1, c2, c3, h]
  · have h1 := sc_lower_rel hg h (hhi.trans (by norm_num))
    have h2 := mul_le_of_le_one_right (abs_nonneg (Real.sin x)) (Real.abs_cos_le_one x)
    have h3 := mul_le_of_le_one_left (abs_nonneg (Real.cos x)) (Real.abs_sin_le_one x)
    have e29 : (2 : ℝ) ^ 29 = 2 ^ (29 : ℤ) := by norm_cast
    refine ⟨⟨(by norm_num : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61).trans (d1_sin_lower hg
        (le_trans (by norm_num) h) (hhi.trans ?_)), by linarith only [h1, h2, abs_nonneg x]⟩,
      (by norm_num : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61).trans
        (Mathri.Cos.d1_cos_lower hg (hhi.trans ?_)),
      by linarith only [h1, h3, abs_nonneg x]⟩
    all_goals rw [e29]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

/-- **`q + t` in any mode**, against `tan x`. -/
theorem tanAnyQT_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 29) :
    Fin64 (tanAnyQT T.ws m x).1 ∧ Fin64 (tanAnyQT T.ws m x).2 ∧
      |val (tanAnyQT T.ws m x).1 + val (tanAnyQT T.ws m x).2 - Real.tan (val x)| ≤
        673 / 2 ^ 69 * |Real.tan (val x)| ∧
      |val (tanAnyQT T.ws m x).2| ≤ 1 / 2 ^ 45 * |Real.tan (val x)| ∧
      1 / 2 ^ 70 ≤ |Real.tan (val x)| ∧ |Real.tan (val x)| ≤ 2 ^ 70 := by
  obtain ⟨⟨s1, s2⟩, c1, c2⟩ := sc_low (onGrid_val hx) hlo hhi
  have es : val x + (0#32).toNat * Real.pi / 128 = val x := by simp
  have ec : Real.sin (val x + (64#32).toNat * Real.pi / 128) = Real.cos (val x) := by
    rw [show val x + (64#32).toNat * Real.pi / 128 = val x + Real.pi / 2 by
      rw [show (64#32).toNat = 64 from rfl]; push_cast; ring, Real.sin_add_pi_div_two]
  obtain ⟨f1, g1, a1, b1⟩ := anHL_near hok hcr m 0#32 hx hlo hhi (by rwa [es]) (by rwa [es])
  obtain ⟨f2, g2, a2, b2⟩ := anHL_near hok hcr m 64#32 hx hlo hhi (by rwa [ec]) (by rwa [ec])
  rw [es] at a1 b1
  rw [ec] at a2 b2
  have sb := Real.abs_sin_le_one (val x)
  have cb := Real.abs_cos_le_one (val x)
  obtain ⟨fq, ft, e1, e2⟩ := qtDD_spec m f1 g1 f2 g2 s1 sb c1 cb a1 b1 a2 b2
  rw [← Real.tan_eq_sin_div_cos] at e1 e2
  have c0 : 0 < |Real.cos (val x)| := lt_of_lt_of_le (by norm_num) c1
  have s0 : 0 < |Real.sin (val x)| := lt_of_lt_of_le (by norm_num) s1
  have et : |Real.tan (val x)| = |Real.sin (val x)| / |Real.cos (val x)| := by
    rw [Real.tan_eq_sin_div_cos, abs_div]
  refine ⟨fq, ft, e1, e2, ?_, ?_⟩
  · rw [et, le_div_iff₀ c0]; linarith only [s1, cb]
  · rw [et, div_le_iff₀ c0]; linarith only [c1, sb]

private theorem tanAnyF_eq (ws : List (BitVec 64)) (m : Mode) (x : Binary64) :
    tanAnyF ws m x = if alt64Cond wAnLo x then x
      else fixDD m (tanAnyQT ws m x).1 (tanAnyQT ws m x).2 := rfl

/-- **`tan` in the directed modes**, faithful; `x` itself at `±0`. -/
theorem tanAnyF_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hc : alt64Cond wAnHi x) :
    Fin64 (tanAnyF T.ws m x) ∧
      |val (tanAnyF T.ws m x) - Real.tan (val x)| ≤ ulp (Real.tan (val x)) ∧
      (val x = 0 → tanAnyF T.ws m x = x) := by
  obtain ⟨hx, hhi⟩ := anHi_cond hc
  by_cases h : alt64Cond wAnLo x
  · rw [tanAnyF_eq, ite_eq_left h]
    refine ⟨hx, ?_, fun _ => rfl⟩
    have hb := (anLo_cond hx).1 h
    refine le_trans ?_ (ulp_ge _)
    have key : ∀ y : ℝ, 0 ≤ y → y < 1 / 2 ^ 27 → |y - Real.tan y| ≤ 1 / 2 ^ 53 * |Real.tan y| := by
      intro y h0 h1
      have hy1 : y ≤ 1 := h1.le.trans (by norm_num)
      have s1 := Real.sin_ge_sub_cube h0
      have s2 := Real.sin_le h0
      have c1 := Real.one_sub_sq_div_two_le_cos (x := y)
      have c2 := Real.cos_le_one y
      have y2 : y ^ 2 ≤ 1 / 2 ^ 54 := by
        calc y ^ 2 ≤ (1 / 2 ^ 27) ^ 2 := pow_le_pow_left₀ h0 h1.le 2
          _ = _ := by norm_num
      have c0 : 0 < Real.cos y := by linarith only [c1, y2]
      have t1 : y ≤ Real.tan y := by
        rcases h0.lt_or_eq with h2 | h2
        · exact (Real.lt_tan h2 (by
            have := Real.pi_gt_three; linarith only [this, hy1])).le
        · rw [← h2, Real.tan_zero]
      have t2 : Real.tan y * (1 - 1 / 2 ^ 53) ≤ y := by
        have t3 : Real.tan y * Real.cos y = Real.sin y := by
          rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ c0.ne']
        have t4 : 1 - 1 / 2 ^ 53 ≤ Real.cos y := by linarith only [c1, y2]
        have := mul_le_mul_of_nonneg_left t4 (h0.trans t1)
        linarith only [this, t3, s2]
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [t1]), abs_of_nonneg (h0.trans t1)]
      linarith only [t2]
    have k : |val x - Real.tan (val x)| ≤ 1 / 2 ^ 53 * |Real.tan (val x)| := by
      rcases le_total 0 (val x) with h0 | h0
      · rw [abs_of_nonneg h0] at hb; exact key _ h0 hb
      · rw [abs_of_nonpos h0] at hb
        have := key (-val x) (by linarith only [h0]) hb
        rwa [Real.tan_neg, abs_neg, show -val x - -Real.tan (val x) = -(val x - Real.tan (val x))
          by ring, abs_neg] at this
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    exact k
  · have hlo := (anLo_cond hx).2 h
    rw [tanAnyF_eq, ite_eq_right h]
    obtain ⟨fq, ft, e1, e2, y1, y2⟩ := tanAnyQT_near hok hcr m hx hlo hhi
    set q := (tanAnyQT T.ws m x).1
    set t := (tanAnyQT T.ws m x).2
    set y := Real.tan (val x)
    have hy0 : 0 < |y| := lt_of_lt_of_le (by norm_num) y1
    have a := abs_sub_abs_le_abs_sub y (val q + val t)
    rw [abs_sub_comm] at a
    have b := abs_le_of_sub e1
    have c1 := abs_add_le (val q) (val t)
    have c2 := abs_sub (val q + val t) (val t)
    rw [add_sub_cancel_right] at c2
    have qlo : 1 / 2 ^ 71 ≤ |val q| := by linarith only [a, e1, c1, e2, y1, hy0]
    have m1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 71 := by
      rw [show (1 : ℝ) / 2 ^ 71 = 2 ^ (-71 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have p1000 : (2 : ℝ) ^ 72 ≤ 2 ^ (1000 : ℤ) := by
      rw [show (2 : ℝ) ^ 72 = 2 ^ (72 : ℤ) by norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have r := fixDD_faithful hm fq ft (m1000.trans qlo)
      (le_trans (by linarith only [c2, b, e2, y2, hy0]) p1000)
      (by linarith only [a, e1, e2, c1, hy0]) (v := y)
      (m1000.trans (le_trans (by norm_num) y1))
      (e1.trans (mul_le_mul_of_nonneg_right (by norm_num) hy0.le))
    refine ⟨r.1, r.2, fun h0 => ?_⟩
    rw [h0, abs_zero] at hlo; norm_num at hlo

private theorem wTanE_val : Fin64 (ExecFloat.Binary.ofNatBits wTanE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wTanE : Binary64) = 768 / 2 ^ 69 := by
  have := of_decodes (w := wTanE) (q := 768 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

/-- **`tan` in any mode**, rounded in the mode or NaN, from `2^-27`. -/
theorem tanAnyCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64}
    (hl : ¬ alt64Cond wAnLo x) (hc : alt64Cond wAnHi x) :
    tanAnyCR T.ws m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.tan (val x)) (tanAnyCR T.ws m x) := by
  obtain ⟨hx, hhi⟩ := anHi_cond hc
  obtain ⟨fq, ft, e1, e2, y1, y2⟩ := tanAnyQT_near hok hcr m hx ((anLo_cond hx).2 hl) hhi
  obtain ⟨fE, vE⟩ := wTanE_val
  refine zivDD_spec m fq ft fE vE (by norm_num) (B := 673 / 2 ^ 69) (by norm_num) (by norm_num) e1
    (e2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) ?_ ?_
  · refine le_trans ?_ y1
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · refine y2.trans ?_
    rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- A program of `tan` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `tanAnyFn` on
`|x| < 2^29` (`Mathri.AltMode64`). -/
theorem tan_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : TanSpec64 f.run p) {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (name : String) (m : Mode) (hm : m.InC) :
    TanSpec64 (f.runAlt64 (tanAnyFn T.ws name) wAnHi m) p := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key : ∀ x, f.runAlt64 (tanAnyFn T.ws name) wAnHi m x = f.run x ∨
      (alt64Cond wAnHi x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧
        f.runAlt64 (tanAnyFn T.ws name) wAnHi m x = tanAnyF T.ws m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, tanAnyFn_runM ..⟩
    · exact .inl rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx
    · obtain ⟨g1, g2, -⟩ := tanAnyF_spec hok hcr hd hc
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h2 x hx
    · exact absurd (anHi_cond hc).1 hx
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h3 x hx h0
    · exact (tanAnyF_spec hok hcr hd hc).2.2 h0

end Mathri.Tan
