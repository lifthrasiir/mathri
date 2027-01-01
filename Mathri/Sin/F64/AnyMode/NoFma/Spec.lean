/-
The FMA-free programs of `Mathri.Sin.F64.AnyMode.NoFma.Fn` for `sin`, in every rounding mode: `h + l` is within
`336·2^-69` of the value (`anNfHL_near`), so `anNfF` is faithful in the directed modes (`anNfSin_spec`), and the
interval version encloses strictly in all (`anNfSinIn_spec`).
-/
module

public import Mathri.Sin.F64.AnyMode.NoFma.Fn
public import Mathri.Sin.F64.AnyMode.NoFma.In
public import Mathri.Sin.F64.AnyMode.Spec
import Mathri.Sin.F64.CR.Quick
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

private theorem wAnE_val : Fin64 (ExecFloat.Binary.ofNatBits wAnE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wAnE : Binary64) = 384 / 2 ^ 69 := by
  have := of_decodes (w := wAnE) (q := 384 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

/-- **`h + l` in any mode**, against `sin(x + off·π/128)`. -/
theorem anNfHL_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (off : BitVec 32)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hs1 : 1 / 2 ^ 61 ≤ |Real.sin (val x + off.toNat * Real.pi / 128)|) :
    NearDD (ExecFloat.Binary.ofNatBits wAnE) (anNfHL T.ws m off x).1 (anNfHL T.ws m off x).2
      (Real.sin (val x + off.toNat * Real.pi / 128)) (384 / 2 ^ 69) (336 / 2 ^ 69) := by
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfRedM_ok m hx hlo
  have hX : Real.sin (val x + off.toNat * Real.pi / 128) =
      Real.sin (((K + off.toNat : ℤ) : ℝ) * Real.pi / 128 + (val x - K * Real.pi / 128)) := by
    congr 1; push_cast; ring
  have hge := qk_sin_ge (K + off.toNat) hr
  rw [← hX] at hge
  have hb := Real.abs_sin_le_one (val x + off.toNat * Real.pi / 128)
  unfold anNfHL
  generalize nfRedM m x = R at hidx frh frl hh hl hrh0 hred ⊢
  obtain ⟨i, rh, rl⟩ := R
  dsimp only at hidx frh frl hh hl hrh0 hred ⊢
  set s := Real.sin (val x + off.toNat * Real.pi / 128)
  set r := val x - K * Real.pi / 128
  have hs0 := abs_nonneg s
  have hi : (((i + off).toNat : ℕ) : ℤ) % 256 = (K + off.toNat) % 256 := by
    rw [BitVec.toNat_add]; omega
  have hρ := abs_le_of_sub hred
  have hrpi : |r| ≤ 1 / 81 - 1 / 2 ^ 20 := hr.trans (by linarith only [Real.pi_lt_d2])
  obtain ⟨g1, g2, g3, g4⟩ := anKer_near hok hcr m false hi frh frl hX hr hh hrh0
    (by linarith only [hρ, hrpi]) (by linarith only [hred, hge, hs1, hs0])
    (by linarith only [hl, hge, hs1, hs0]) (le_trans (by norm_num) hs1)
  obtain ⟨fE, vE⟩ := wAnE_val
  refine ⟨g1, g2, fE, vE, by norm_num, by norm_num, by norm_num, g3, g4, le_trans ?_ hs1, hb.trans ?_⟩
  · rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact one_le_zpow₀ (by norm_num) (by norm_num)

/-- `|sin x|` from below, for every finite `x` from `2^-27` up. -/
theorem sin_low_all {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    1 / 2 ^ 61 ≤ |Real.sin (val x)| := by
  rcases lt_or_ge |val x| (1 / 2 ^ 26) with h | h
  · have h1 := Real.sin_ge_sub_cube (abs_nonneg (val x))
    have h2 : |val x| ^ 3 ≤ |val x| := by
      calc |val x| ^ 3 ≤ |val x| ^ 1 :=
            pow_le_pow_of_le_one (abs_nonneg _) (h.le.trans (by norm_num)) (by norm_num)
        _ = |val x| := pow_one _
    have h3 : Real.sin |val x| ≤ |Real.sin (val x)| := by
      rcases abs_choice (val x) with e | e <;> rw [e]
      · exact le_abs_self _
      · rw [Real.sin_neg]; exact neg_le_abs _
    linarith only [h1, h2, h3, hlo]
  · exact d1_sin_lower (onGrid_val hx) h (abs_val_lt_1024 hx)

theorem anNfSin_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wAnE) (anNfHL T.ws m 0#32 x).1 (anNfHL T.ws m 0#32 x).2
      (Real.sin (val x)) (384 / 2 ^ 69) (336 / 2 ^ 69) := by
  have e : val x + (0#32).toNat * Real.pi / 128 = val x := by simp
  have := anNfHL_near hok hcr m 0#32 hx hlo (by rw [e]; exact sin_low_all hx hlo)
  rwa [e] at this

/-- The word of infinity. -/
def wAnInf : BitVec 64 := 0x7ff0000000000000#64

theorem anInf_cond {x : Binary64} (h : alt64Cond wAnInf x) : Fin64 x := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAnInf.toNat = 2047 * 2 ^ 52 from rfl] at h
  have hw := toNatBits_lt64 x
  exact (fin_iff_word64 x).2 (by omega)

/-- **`sin` in the directed modes without FMA**, faithful; `x` itself at `±0`. -/
theorem anNfSin_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    Fin64 (anNfF T.ws false m x) ∧
      |val (anNfF T.ws false m x) - Real.sin (val x)| ≤ ulp (Real.sin (val x)) ∧
      (val x = 0 → anNfF T.ws false m x = x) := by
  have e : anNfF T.ws false m x = if alt64Cond wAnLo x then x
      else fixDD m (anNfHL T.ws m 0#32 x).1 (anNfHL T.ws m 0#32 x).2 := rfl
  rw [e]
  split_ifs with h
  · exact ⟨hx, sin_tiny_ulp ((anLo_cond hx).1 h), fun _ => rfl⟩
  · have hlo := (anLo_cond hx).2 h
    obtain ⟨h1, h2⟩ := (anNfSin_near hok hcr m hx hlo).faithful (by norm_num) hm
    refine ⟨h1, h2, fun h0 => ?_⟩
    rw [h0, abs_zero] at hlo; norm_num at hlo

theorem ge_of_not_tiny {x : Binary64} (hx : Fin64 x) (hl : ¬ alt64Cond 0x0030000000000000#64 x) :
    (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x| := by
  unfold alt64Cond at hl
  rw [word64_abs_toNat, show (0x0030000000000000#64).toNat = 3 * 2 ^ 52 from rfl] at hl
  have hw := toNatBits_lt64 x
  have := (le_abs_of_word hx (T := 3) (by norm_num) (by omega)).1
  rwa [show (((3 : ℕ) : ℤ) - 1023) = -1020 by norm_num] at this

/-- `sin x` is just below `x` in magnitude. -/
theorem sin_just_below {X : ℝ} (hx0 : X ≠ 0) (hlt : |X| < 1 / 2 ^ 27) :
    0 < (Real.sin X - X) * (-X) ∧ |Real.sin X - X| ≤ |X| / 2 ^ 54 := by
  have key : ∀ y : ℝ, 0 < y → y < 1 / 2 ^ 27 → Real.sin y < y ∧ y - y / 2 ^ 54 ≤ Real.sin y := by
    intro y hy hy'
    refine ⟨Real.sin_lt hy, ?_⟩
    have h1 := Real.sin_ge_sub_cube hy.le
    have h2 : y * y ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := mul_le_mul hy'.le hy'.le hy.le (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 hy.le
    have h4 : y ^ 3 = y * (y * y) := by ring
    linarith only [h1, h3, h4, hy]
  rcases lt_or_gt_of_ne hx0 with hn | hp
  · rw [abs_of_neg hn] at hlt ⊢
    obtain ⟨a, b⟩ := key (-X) (neg_pos.2 hn) hlt
    rw [Real.sin_neg] at a b
    have d : 0 < Real.sin X - X := by linarith only [a]
    exact ⟨mul_pos d (neg_pos.2 hn), by rw [abs_of_pos d]; linarith only [b]⟩
  · rw [abs_of_pos hp] at hlt ⊢
    obtain ⟨a, b⟩ := key X hp hlt
    have d : Real.sin X - X < 0 := by linarith only [a]
    exact ⟨mul_pos_of_neg_of_neg d (neg_neg_of_pos hp), by rw [abs_of_neg d]; linarith only [b]⟩

/-- **`sin` in the directed modes without FMA**, rounded or NaN, from `2^-1020` up: one step toward zero from
`x` below `2^-27`. -/
theorem anNfSinCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hl : ¬ alt64Cond 0x0030000000000000#64 x) :
    (if alt64Cond wAnLo x then subStepM m false x
      else zivDDN m (ExecFloat.Binary.ofNatBits wAnE) (anNfHL T.ws m 0#32 x).1 (anNfHL T.ws m 0#32 x).2) =
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.sin (val x))
        (if alt64Cond wAnLo x then subStepM m false x
          else zivDDN m (ExecFloat.Binary.ofNatBits wAnE) (anNfHL T.ws m 0#32 x).1
            (anNfHL T.ws m 0#32 x).2) := by
  split_ifs with h
  swap
  · exact zivDDN_spec m (anNfSin_near hok hcr m hx ((anLo_cond hx).2 h))
  refine .inr ?_
  have hlt := (anLo_cond hx).1 h
  have hge := ge_of_not_tiny hx hl
  have small : |val x| ≤ (2 : ℝ) ^ (900 : ℤ) :=
    hlt.le.trans ((by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1).trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  have hx0 : val x ≠ 0 := abs_pos.1 ((zpow_pos (by norm_num : (0 : ℝ) < 2) _).trans_le hge)
  have both := sin_just_below hx0 hlt
  exact subStepM_isRound hm hx hge small both.1 both.2

/-- **`sin_in` in every mode without FMA** (axiom `Mathri.TMD.sin_in_tmd`). -/
theorem anNfSinIn_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (name : String) (m : Mode) :
    SinSpec64In ((sinInFnM (anNfHLIR T.ws 0#32) wAnE name).runM m) :=
  sinInM_spec m (anNfHLIR_evalM T.ws 0#32 m)
    (fun hx hlo => anNfSin_near hok hcr m hx (le_trans (by norm_num) hlo)) name

end Mathri.Sin
