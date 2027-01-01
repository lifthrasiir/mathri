/-
The binary64 `sin` and `cos` with FMA in every rounding mode, as MathriIR programs and their Lean models, on all
of `2^-27 ≤ |x| < 2^1024`: the Cody–Waite reduction of `Mathri.Sin.F64.AnyMode.Red` below `2^29` and the
Payne–Hanek reduction of `Mathri.Sin.F64.AnyMode.PHRed` above, which is in integers but for its last steps;
then the kernel of `Mathri.Sin.F64.AnyMode.Head` at the table's row `i + off`, `off = 0` for `sin` and `64` for
`cos`. From `h + l`

* `ahFn` ends with `Mathri.F64.fixDD`, faithful, or with the sum `h + l` alone, within 4 ulps: the directed
  modes of the `_pN` (`Mathri.AltMode64`);
* `ahCRFn` ends with `Mathri.F64.zivDD`, rounded in the mode or NaN, and is one step off `x` or `1` below
  `2^-27`: those of `_cr` (`Mathri.AltDir64`).
-/
module

public import Mathri.Sin.F64.AnyMode.Head
public import Mathri.Sin.F64.AnyMode.Spec
public import Mathri.Sin.F64.AnyMode.PHRed
public import Mathri.Sin.F64.AnyMode.NoFma.Spec
import Mathri.Sin.F64.CR.Quick
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The Lean models -/

/-- The index, `rh` and `rl` of the reduction. -/
noncomputable def ahRed (m : Mode) (x : Binary64) : BitVec 32 × Binary64 × Binary64 :=
  if alt64Cond wAnHi x then
    ((near36B (anS m x) >>> 16).setWidth 32, anRR m (near36K m (anS m x)) x)
  else phRed m x

/-- `(h, l)` close to `sin(x + off·π/128)`. -/
noncomputable def ahHL (ws : List (BitVec 64)) (m : Mode) (off : BitVec 32) (x : Binary64) : Binary64 × Binary64 :=
  ahKer ws m ((ahRed m x).1 + off) (ahRed m x).2.1 (ahRed m x).2.2

/-- The width of the rounding test below `2^29`, `343·2^-69`. -/
def wAhE1 : Nat := 0x3c25700000000000
/-- The width of the rounding test from `2^29` up, `408·2^-69`. -/
def wAhE2 : Nat := 0x3c29800000000000

/-- The width of the rounding test. -/
def ahE (x : Binary64) : Binary64 :=
  if alt64Cond wAnHi x then ExecFloat.Binary.ofNatBits wAhE1 else ExecFloat.Binary.ofNatBits wAhE2

private theorem wAhE1_val : Fin64 (ExecFloat.Binary.ofNatBits wAhE1 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wAhE1 : Binary64) = 343 / 2 ^ 69 := by
  have := of_decodes (w := wAhE1) (q := 343 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

private theorem wAhE2_val : Fin64 (ExecFloat.Binary.ofNatBits wAhE2 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wAhE2 : Binary64) = 408 / 2 ^ 69 := by
  have := of_decodes (w := wAhE2) (q := 408 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

/-! ## The error -/

private theorem ge_of_not_low {x : Binary64} (h : ¬ alt64Cond wAnHi x) (hx : Fin64 x) : 1 / 2 ^ 26 ≤ |val x| := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAnHi.toNat = 1052 * 2 ^ 52 from rfl] at h
  have hw := toNatBits_lt64 x
  have := (le_abs_of_word hx (T := 1052) (by norm_num) (by omega)).1
  exact le_trans (by norm_num) this

/-- **The reduction**, `r = x - K·π/128`: `rh + rl` is close to `r`, relatively but for a part of `|x|` below
`2^29`. -/
theorem ahRed_ok (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    ∃ K : ℤ, ((ahRed m x).1.toNat : ℤ) % 256 = K % 256 ∧ Fin64 (ahRed m x).2.1 ∧ Fin64 (ahRed m x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧ |val (ahRed m x).2.1| ≤ 1 / 80 ∧
      (val (ahRed m x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ahRed m x).2.1|) ∧
      (|val x| < 2 ^ 29 ∧ |val (ahRed m x).2.1 + val (ahRed m x).2.2 - (val x - K * Real.pi / 128)| ≤
          1 / 2 ^ 100 * |val x - K * Real.pi / 128| + (82 / 2 ^ 160 * |val x| + 1 / 2 ^ 190) ∨
        |val (ahRed m x).2.1 + val (ahRed m x).2.2 - (val x - K * Real.pi / 128)| ≤
          1 / 2 ^ 68 * |val x - K * Real.pi / 128| + 1 / 2 ^ 128) ∧
      (|val x| < 2 ^ 29 ∧ |val (ahRed m x).2.2| ≤
          1 / 2 ^ 50 * |val x - K * Real.pi / 128| + (82 / 2 ^ 110 * |val x| + 1 / 2 ^ 190) ∨
        |val (ahRed m x).2.2| ≤ 1 / 2 ^ 50 * |val x - K * Real.pi / 128| + 3 / 5 / 2 ^ 76) ∧
      |val (ahRed m x).2.2| ≤ 23 / 10 * (1 / 4503599627370496) * |val x - K * Real.pi / 128| + 1 / 2 ^ 74 := by
  by_cases hc : alt64Cond wAnHi x
  · have e : ahRed m x = ((near36B (anS m x) >>> 16).setWidth 32, anRR m (near36K m (anS m x)) x) := by
      unfold ahRed; rw [ite_eq_left hc]
    rw [e]
    obtain ⟨-, hhi⟩ := anHi_cond hc
    obtain ⟨-, -, ⟨fMK, vMK⟩, -⟩ := crRed_consts
    push_cast at vMK
    obtain ⟨fC, vC⟩ := wSh36_val
    have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
    have hp : |val x * (5734161139222659 / 140737488355328)| ≤ 2 ^ 35 - 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)]
      linarith only [hhi]
    obtain ⟨fs, vs⟩ := fmaM_val m hx fMK fC (by
      rw [vMK, vC]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 103079215104)]; linarith only [hp, big])
    rw [vMK, vC] at vs
    obtain ⟨K, hidx, fk, vk, hKp, hKb⟩ := near36_spec m fs hp vs
    obtain ⟨frh, frl, hr, hh, hrh0, -, hL, hred⟩ := anRR_spec m hx hhi hlo fk vk hKb hKp
    have hKb' : |(K : ℝ)| ≤ 2 ^ 35 := by exact_mod_cast hKb
    have hKx : |(K : ℝ)| ≤ 82 * |val x| := by
      by_cases hK0 : K = 0
      · rw [hK0, Int.cast_zero, abs_zero]; positivity
      have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
      have h := abs_sub_abs_le_abs_sub (K : ℝ) (val x * (5734161139222659 / 140737488355328))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h
      linarith only [h, hKp, hK1]
    have hr0 := abs_nonneg (val x - K * Real.pi / 128)
    refine ⟨K, ?_, frh, frl, hr, hh, hrh0, .inl ⟨hhi, hred.trans ?_⟩, .inl ⟨hhi, hL.trans ?_⟩, hL.trans ?_⟩
    · change ((near36B (anS m x) >>> 16).toNat : ℤ) % 2 ^ 32 = _ at hidx
      dsimp only
      rw [BitVec.toNat_setWidth]
      omega
    · linarith only [hKx]
    · linarith only [hKx, hr0]
    · linarith only [hKb', hr0]
  · have e : ahRed m x = phRed m x := by unfold ahRed; rw [ite_eq_right hc]
    rw [e]
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := phRed_ok m hx (ge_of_not_low hc hx)
    have hr0 := abs_nonneg (val x - K * Real.pi / 128)
    exact ⟨K, hidx, frh, frl, hr, hh, hrh0, .inr hred, .inr (hl.trans (by linarith only [hr0])),
      hl.trans (by linarith only [hr0])⟩

/-- **`h + l` below `2^29`**, against `s = sin(x + off·π/128)`. -/
theorem ahHL_low {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (off : BitVec 32)
    {x : Binary64} (hc : alt64Cond wAnHi x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hs1 : 1 / 2 ^ 70 ≤ |Real.sin (val x + off.toNat * Real.pi / 128)|)
    (hs2 : |val x| ≤ 2 ^ 84 * |Real.sin (val x + off.toNat * Real.pi / 128)|) :
    Fin64 (ahHL T.ws m off x).1 ∧ Fin64 (ahHL T.ws m off x).2 ∧
      |val (ahHL T.ws m off x).1 + val (ahHL T.ws m off x).2 -
          Real.sin (val x + off.toNat * Real.pi / 128)| ≤
        305 / 2 ^ 69 * |Real.sin (val x + off.toNat * Real.pi / 128)| ∧
      |val (ahHL T.ws m off x).2| ≤ 1 / 4000 * |Real.sin (val x + off.toNat * Real.pi / 128)| := by
  obtain ⟨hx, hhi⟩ := anHi_cond hc
  -- the integer
  obtain ⟨-, -, ⟨fMK, vMK⟩, -⟩ := crRed_consts
  push_cast at vMK
  obtain ⟨fC, vC⟩ := wSh36_val
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hp : |val x * (5734161139222659 / 140737488355328)| ≤ 2 ^ 35 - 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)]
    linarith only [hhi]
  obtain ⟨fs, vs⟩ := fmaM_val m hx fMK fC (by
    rw [vMK, vC]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 103079215104)]; linarith only [hp, big])
  rw [vMK, vC] at vs
  obtain ⟨K, hidx, fk, vk, hKp, hKb⟩ := near36_spec m fs hp vs
  obtain ⟨frh, frl, hr, hh, hrh0, -, hL, hred⟩ := anRR_spec m hx hhi hlo fk vk hKb hKp
  have hKb' : |(K : ℝ)| ≤ 2 ^ 35 := by exact_mod_cast hKb
  -- `|K|` and the rest beside `s`
  have hKx : |(K : ℝ)| ≤ 82 * |val x| := by
    by_cases hK0 : K = 0
    · rw [hK0, Int.cast_zero, abs_zero]; positivity
    have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
    have h := abs_sub_abs_le_abs_sub (K : ℝ) (val x * (5734161139222659 / 140737488355328))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h
    linarith only [h, hKp, hK1]
  have hX : Real.sin (val x + off.toNat * Real.pi / 128) =
      Real.sin (((K + off.toNat : ℤ) : ℝ) * Real.pi / 128 + (val x - K * Real.pi / 128)) := by
    congr 1; push_cast; ring
  have hge := qk_sin_ge (K + off.toNat) hr
  rw [← hX] at hge
  have hi : (((near36B (anS m x) >>> 16).setWidth 32 + off).toNat : ℤ) % 256 =
      (K + off.toNat) % 256 := by
    change ((near36B (anS m x) >>> 16).toNat : ℤ) % 2 ^ 32 = _ at hidx
    rw [BitVec.toNat_add, BitVec.toNat_setWidth]
    omega
  have e : ahHL T.ws m off x = ahKer T.ws m ((near36B (anS m x) >>> 16).setWidth 32 + off)
      (anRR m (near36K m (anS m x)) x).1 (anRR m (near36K m (anS m x)) x).2 := by
    unfold ahHL ahRed; rw [ite_eq_left hc]
  rw [e]
  change Fin64 (anRR m (near36K m (anS m x)) x).1 at frh
  change Fin64 (anRR m (near36K m (anS m x)) x).2 at frl
  change |val (anRR m (near36K m (anS m x)) x).1| ≤ _ at hh
  change val (anRR m (near36K m (anS m x)) x).1 = 0 ∨ _ ≤ |val (anRR m (near36K m (anS m x)) x).1| at hrh0
  change |val (anRR m (near36K m (anS m x)) x).2| ≤ _ at hL
  change |val (anRR m (near36K m (anS m x)) x).1 + val (anRR m (near36K m (anS m x)) x).2 - _| ≤ _ at hred
  generalize anRR m (near36K m (anS m x)) x = R at frh frl hh hrh0 hL hred ⊢
  set s := Real.sin (val x + off.toNat * Real.pi / 128)
  have hs0 := abs_nonneg s
  obtain ⟨g1, g2, g3, g4⟩ := ahKer_near hok hcr m hi frh frl hX hr hh hrh0 (κ := 101 / 100)
    (by linarith only [hred, hge, hKx, hs1, hs2, hs0]) (by norm_num) (by norm_num)
    (by linarith only [hL, hge, hKx, hs1, hs2, hs0]) (by linarith only [hL, hKb']) hs1
  exact ⟨g1, g2, g3.trans (mul_le_mul_of_nonneg_right (by norm_num) hs0), g4⟩

/-- **`h + l` from `2^29` up.** -/
theorem ahHL_high {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (off : BitVec 32)
    {x : Binary64} (hc : ¬ alt64Cond wAnHi x) (hx : Fin64 x)
    (hs1 : 1 / 2 ^ 61 ≤ |Real.sin (val x + off.toNat * Real.pi / 128)|) :
    Fin64 (ahHL T.ws m off x).1 ∧ Fin64 (ahHL T.ws m off x).2 ∧
      |val (ahHL T.ws m off x).1 + val (ahHL T.ws m off x).2 -
          Real.sin (val x + off.toNat * Real.pi / 128)| ≤
        371 / 2 ^ 69 * |Real.sin (val x + off.toNat * Real.pi / 128)| ∧
      |val (ahHL T.ws m off x).2| ≤ 1 / 4000 * |Real.sin (val x + off.toNat * Real.pi / 128)| := by
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := phRed_ok m hx (ge_of_not_low hc hx)
  have hX : Real.sin (val x + off.toNat * Real.pi / 128) =
      Real.sin (((K + off.toNat : ℤ) : ℝ) * Real.pi / 128 + (val x - K * Real.pi / 128)) := by
    congr 1; push_cast; ring
  have hge := qk_sin_ge (K + off.toNat) hr
  rw [← hX] at hge
  have e : ahHL T.ws m off x = ahKer T.ws m ((phRed m x).1 + off) (phRed m x).2.1 (phRed m x).2.2 := by
    unfold ahHL ahRed; rw [ite_eq_right hc]
  rw [e]
  generalize phRed m x = R at hidx frh frl hh hl hrh0 hred ⊢
  obtain ⟨i, rh, rl⟩ := R
  dsimp only at hidx frh frl hh hl hrh0 hred ⊢
  set s := Real.sin (val x + off.toNat * Real.pi / 128)
  have hs0 := abs_nonneg s
  have hi : (((i + off).toNat : ℕ) : ℤ) % 256 = (K + off.toNat) % 256 := by
    rw [BitVec.toNat_add]; omega
  obtain ⟨g1, g2, g3, g4⟩ := ahKer_near hok hcr m hi frh frl hX hr hh hrh0 (κ := 23 / 10)
    (by linarith only [hred, hge, hs1, hs0]) (by norm_num) (by norm_num)
    (by linarith only [hl, hge, hs1, hs0]) (by linarith only [hl]) (le_trans (by norm_num) hs1)
  exact ⟨g1, g2, g3.trans (mul_le_mul_of_nonneg_right (by norm_num) hs0), g4⟩

/-- **`h + l` in any mode**, `E` the width `e` of a rounding test that covers its error `B`. -/
theorem ahHL_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (off : BitVec 32)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hs1 : 1 / 2 ^ 61 ≤ |Real.sin (val x + off.toNat * Real.pi / 128)|)
    (hs2 : |val x| < 2 ^ 29 → |val x| ≤ 2 ^ 84 * |Real.sin (val x + off.toNat * Real.pi / 128)|) :
    NearDD (ExecFloat.Binary.ofNatBits wAhE2) (ahHL T.ws m off x).1 (ahHL T.ws m off x).2
        (Real.sin (val x + off.toNat * Real.pi / 128)) (408 / 2 ^ 69) (371 / 2 ^ 69) ∧
      ∃ e B, NearDD (ahE x) (ahHL T.ws m off x).1 (ahHL T.ws m off x).2
        (Real.sin (val x + off.toNat * Real.pi / 128)) e B := by
  have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Real.sin (val x + off.toNat * Real.pi / 128)| := by
    refine le_trans ?_ hs1
    rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h900' : |Real.sin (val x + off.toNat * Real.pi / 128)| ≤ 2 ^ (900 : ℤ) :=
    (Real.abs_sin_le_one _).trans (one_le_zpow₀ (by norm_num) (by norm_num))
  obtain ⟨f1, v1⟩ := wAhE1_val
  obtain ⟨f2, v2⟩ := wAhE2_val
  have hs0 := abs_nonneg (Real.sin (val x + off.toNat * Real.pi / 128))
  by_cases hc : alt64Cond wAnHi x
  · obtain ⟨g1, g2, g3, g4⟩ := ahHL_low hok hcr m off hc hlo (le_trans (by norm_num) hs1)
      (hs2 (anHi_cond hc).2)
    refine ⟨⟨g1, g2, f2, v2, by norm_num, by norm_num, by norm_num,
      g3.trans (mul_le_mul_of_nonneg_right (by norm_num) hs0), g4, h900, h900'⟩, 343 / 2 ^ 69, 305 / 2 ^ 69, ?_⟩
    rw [ahE, ite_eq_left hc]
    exact ⟨g1, g2, f1, v1, by norm_num, by norm_num, by norm_num, g3, g4, h900, h900'⟩
  · obtain ⟨g1, g2, g3, g4⟩ := ahHL_high hok hcr m off hc hx hs1
    have H : NearDD (ExecFloat.Binary.ofNatBits wAhE2) (ahHL T.ws m off x).1 (ahHL T.ws m off x).2
        (Real.sin (val x + off.toNat * Real.pi / 128)) (408 / 2 ^ 69) (371 / 2 ^ 69) :=
      ⟨g1, g2, f2, v2, by norm_num, by norm_num, by norm_num, g3, g4, h900, h900'⟩
    exact ⟨H, 408 / 2 ^ 69, 371 / 2 ^ 69, by rw [ahE, ite_eq_right hc]; exact H⟩

/-- The test `zivDD` on a double-double near `v`. -/
theorem zivDD_near {m : Mode} {E h l : Binary64} {v e B : ℝ} (H : NearDD E h l v e B) :
    zivDD m E h l = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨ IsRound m v (zivDD m E h l) := by
  have h0 : 0 ≤ e := by linarith only [H.hB0, H.hBe]
  exact zivDD_spec m H.fh H.fl H.fE H.hE H.he1 H.hB0 (by linarith only [H.hBe, h0]) H.hv H.hl H.h1 H.h2

/-- **The sum alone** is within 4 ulps in any mode. -/
theorem sum_near (m : Mode) {E h l : Binary64} {v e B : ℝ} (H : NearDD E h l v e B) :
    Fin64 (ExecFloat.Binary.add h l m) ∧ |val (ExecFloat.Binary.add h l m) - v| ≤ 2 ^ (2 : ℤ) * ulp v := by
  have hv0 : 0 < |v| := (zpow_pos (by norm_num) _).trans_le H.h1
  have hB : B ≤ 1 / 2 ^ 54 := by linarith only [H.hBe, H.he1, H.hB0]
  have hBv := H.hv.trans (mul_le_mul_of_nonneg_right hB hv0.le)
  have a := abs_le_of_sub hBv
  have big : 8 * (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1 := H.h1
  have h2 := H.h2
  have hη : 2 * η ≤ 1 / 2 ^ 80 * |v| := by
    have : 2 * η ≤ 1 / 2 ^ 80 * 2 ^ (-900 : ℤ) := by unfold η; norm_num
    exact this.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  obtain ⟨f, r⟩ := addM_err m H.fh H.fl (by
    generalize (2 : ℝ) ^ (900 : ℤ) = T at h2 big
    linarith only [a, h2, big, hv0])
  refine ⟨f, ?_⟩
  rw [u_eq] at r
  have g := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at g
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  have t := abs_add_le (val (ExecFloat.Binary.add h l m) - (val h + val l)) (val h + val l - v)
  rw [sub_add_sub_cancel] at t
  linarith only [t, r, hBv, a, hη, g, hv0]

/-! ## The programs -/

/-- The Cody–Waite reduction of `anHL`, on `[ax, ux, x]`. -/
def ahCWIR : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]) :=
  .note (.rem "x = k*pi/128 + rh + rl. s = x*128/pi + 1.5*2^36 keeps 16 bits below the integer part; k \
      rounds it to nearest on its word b, whatever the mode.") <|
    .let_ "s" (.fma64 (v# 2) (.f64 wMK) (.f64 wSh36))
  (.let_ "b" (.iadd (.bits64 (v# 0)) (.word (0x8000#64)))
  (.let_ "kf" (.sub64 (.ofBits64 (.and (v# 0) (.word (0xffffffffffff0000#64)))) (.f64 wSh36))
  (.note (.rem "pi/128 = P1 + P2 + P3: r1 = x - k*P1 (exact), k*P2 = w + we (exact).") <|
    .let_ "r1" (.fma64 (v# 0) (.f64 wNP1) (v# 5))
  (.let_ "w" (.mul64 (v# 1) (.f64 wP2))
  (.let_ "we" (.fma64 (v# 2) (.f64 wP2) (.neg64 (v# 0)))
  (.let_ "rh" (.sub64 (v# 2) (v# 1))
  (.let_ "rl" (.sub64 (.sub64 (.sub64 (v# 3) (v# 0)) (v# 2)) (.fma64 (v# 4) (.f64 wP3) (v# 1)))
    (.tcons (.trunc (.shr (v# 6) 16)) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))))))

/-- `|x| < 2^29`, on `[ax, …]`. -/
def ahLowIR {Γ : List Ty} : Exp (.u64 :: Γ) .bool := .ult (v# 0) (.word wAnHi)

/-- The reduction, on `[ax, ux, x]`. -/
def ahRedIR : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]) :=
  .note (.rem "In any rounding mode: the reduction by pi/128, Cody-Waite below 2^29, Payne-Hanek above.") <|
  .ite (.expect ahLowIR true) ahCWIR phRedIR

theorem ahRedIR_evalM (m : Mode) (x : Binary64) :
    ahRedIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((ahRed m x).1, (ahRed m x).2.1, (ahRed m x).2.2, ()) := by
  by_cases hc : alt64Cond wAnHi x
  · have hd : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        wAnHi.toNat := hc
    rw [ahRed, ite_eq_left hc]
    simp only [ahRedIR, ahLowIR, ahCWIR, env3, Exp.evalM, Env.get, decide_eq_true_eq, ite_eq_left hd, anRR,
      near36K, near36B, anS]
  · have hd : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        wAnHi.toNat := hc
    rw [ahRed, ite_eq_right hc, ← phRedIR_evalM m x]
    simp only [ahRedIR, ahLowIR, env3, Exp.evalM, Env.get, decide_eq_true_eq, ite_eq_right hd]

/-- The kernel `ahKer`, on `[rl, rh, i, …]`. -/
def ahKerIR {Γ : List Ty} (ws : List (BitVec 64)) : Exp (.f64 :: .f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode: h + l ~ sin(i*pi/128 + rh + rl) within 2^-60 of it.\n\
      The table row i mod 256 holds sin and cos of i*pi/128 as sh + sl and ch + cl.") <|
    .let_ "j" (.shl (v# 2) 2)
  (.let_ "sh" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  (.note (.rem "\nPolynomials of rh alone, rl counted once: v ~ sin rh - rh + rl and c ~ cos rh - 1.") <|
    .let_ "z" (.mul64 (v# 6) (v# 6))
  (.let_ "r3" (.mul64 (v# 7) (v# 0))
  (.let_ "z4" (.mul64 (v# 1) (v# 1))
  (.let_ "v" (maIR true (v# 1) (maIR true (v# 2) (maIR true (v# 2) (.f64 wS3) (.f64 wS2)) (.f64 wS1)) (v# 8))
  (.let_ "c" (.mul64 (v# 3) (maIR true (v# 1) (.f64 wqC6) (maIR true (v# 3) (.f64 wqC4) (.f64 wNH))))
  (.note (.rem "\nh = sh + ch*rh, he its rounding error (rounded once more), pe that of ch*rh (exact).") <|
    .let_ "p" (.mul64 (v# 6) (v# 11))
  (.let_ "pe" (peIR true (v# 7) (v# 12) (v# 0))
  (.let_ "h" (.add64 (v# 10) (v# 1))
  (.let_ "he" (.add64 (.sub64 (v# 11) (v# 0)) (v# 2))
    (.note (.rem "l collects all below h: he, sl, cl*rh, sh*(cos rh - 1) and ch*(sin rh - rh + rl).") <|
     .tcons (v# 1) (.tcons (maIR true (v# 10) (v# 5) (maIR true (v# 12) (v# 4) (.add64 (.add64 (v# 0) (v# 11))
      (maIR true (v# 9) (v# 15) (v# 2))))) .tnil)))))))))))))))

theorem ahKerIR_evalM {Γ : List Ty} (ws : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32)
    (i : BitVec 32) (rh rl : Binary64) (ρ : Env Γ) :
    (ahKerIR ws).evalM m pool (.cons rl (.cons rh (.cons i ρ))) =
      ((ahKer ws m i rh rl).1, (ahKer ws m i rh rl).2, ()) := by
  simp only [ahKerIR, Exp.evalM, maIR_evalM, peIR_evalM, Env.get, ahKer, ahRow, ahWord, anSide, anPoly]

/-- `ahHL`, on `[ax, ux, x]`. -/
def ahHLIR (ws : List (BitVec 64)) (off : BitVec 32) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"])
    (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) "trig64_any_red" .hot ahRedIR
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "trig64_any_head" .hot
      (ahKerIR ws) (.tcons (.iadd (v# 2) (.word off)) (.tcons (v# 1) (.tcons (v# 0) .tnil))))

theorem ahHLIR_evalM (ws : List (BitVec 64)) (off : BitVec 32) (m : Mode) (x : Binary64) :
    (ahHLIR ws off).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((ahHL ws m off x).1, (ahHL ws m off x).2, ()) := by
  have h := ahRedIR_evalM m x
  unfold env3 at h
  simp only [ahHLIR, env3, Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  rw [h]
  simp only [ahKerIR_evalM, ahHL]

/-! ## The `_pN` -/

/-- The end of a `_pN`: faithful (`fix`), or the sum alone. -/
noncomputable def ahEnd (fix : Bool) (m : Mode) (h l : Binary64) : Binary64 :=
  if fix then fixDD m h l else ExecFloat.Binary.add h l m

/-- The function: `x`, or `1` for `cos`, below `2^-27`. -/
noncomputable def ahF (ws : List (BitVec 64)) (cos fix : Bool) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnLo x then
    if cos then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else x
  else ahEnd fix m (ahHL ws m (if cos then 64#32 else 0#32) x).1 (ahHL ws m (if cos then 64#32 else 0#32) x).2

/-- The body around `hl`, the program of `(h, l)`. -/
def ahBody (cos fix : Bool) (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word wAnLo)) false)
      (.note (.rem (if cos then "cos x rounds to 1 or its neighbour below 2^-27." else
        "sin x rounds to x or its neighbour below 2^-27."))
        (if cos then .f64 0x3ff0000000000000 else (v# 2)))
      (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) hl
        (if fix then fixDDIR else .add64 (v# 1) (v# 0)))))

private theorem ahBody_evalM (cos fix : Bool) (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (m : Mode)
    (pool : Nat → Binary32) (x h l : Binary64) (e : hl.evalM m pool (env3 x) = (h, l, ())) :
    (ahBody cos fix hl).evalM m pool (.cons x .nil) =
      if alt64Cond wAnLo x then if cos then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else x
      else ahEnd fix m h l := by
  unfold env3 at e
  unfold ahBody alt64Cond
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> first
    | rfl
    | (erw [e]; simp only [ahEnd, *]; rfl)

/-- The program of a `_pN`. -/
def ahFn (ws : List (BitVec 64)) (cos fix : Bool) (name : String) : Fn1D :=
  ⟨name, ahBody cos fix (ahHLIR ws (if cos then 64#32 else 0#32))⟩

theorem ahFn_runM (ws : List (BitVec 64)) (cos fix : Bool) (name : String) (m : Mode) (x : Binary64) :
    (ahFn ws cos fix name).runM m x = ahF ws cos fix m x :=
  ahBody_evalM cos fix _ m _ x _ _ (ahHLIR_evalM ws _ m x)

/-! ## `_cr` -/

/-- The function of `_cr`, or NaN: one step off `x` or `1` below `2^-27`. -/
noncomputable def ahCR (ws : List (BitVec 64)) (cos : Bool) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnLo x then if cos then oneStepM m false else subStepM m false x
  else zivDD m (ahE x) (ahHL ws m (if cos then 64#32 else 0#32) x).1 (ahHL ws m (if cos then 64#32 else 0#32) x).2

/-- `zivDD`, on `[l, h, E, …]`. -/
def zivDDVIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Rounding test: lb and ub are h + l moved down and up by more than its error. If they \
      differ, return NaN (undecided).") <|
    .let_ "lb" (.add64 (v# 1) (.fma64 (v# 1) (.neg64 (v# 2)) (v# 0)))
  (.let_ "ub" (.add64 (v# 2) (.fma64 (v# 2) (v# 3) (v# 1)))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true) (v# 1)
      (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- The body around `hl`, the program of `(h, l)`. -/
def ahCRBody (cos : Bool) (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word wAnLo)) false)
      (.note (.rem (if cos then "cos x is just below 1." else "sin x is just below x in magnitude."))
        (if cos then oneStepIR false (v# 0) else subStepIR false (v# 1) (v# 2)))
      (.note (.rem "E: the relative error of h + l, with that of the rounding test.") <|
       .let_ "E" (.ite ahLowIR (.f64 wAhE1) (.f64 wAhE2))
        (.unpack (ts := [.f64, .f64]) (names := ["h", "l"])
          (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"])
            (if cos then "cos_any_hl" else "sin_any_hl") .hot hl
            (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) .tnil))))
          zivDDVIR))))

private theorem ahCRBody_evalM (cos : Bool) (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (m : Mode)
    (pool : Nat → Binary32) (x h l : Binary64) (e : hl.evalM m pool (env3 x) = (h, l, ())) :
    (ahCRBody cos hl).evalM m pool (.cons x .nil) =
      if alt64Cond wAnLo x then if cos then oneStepM m false else subStepM m false x
      else zivDD m (ahE x) h l := by
  unfold env3 at e
  unfold ahCRBody
  by_cases ht : alt64Cond wAnLo x
  · have hd : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wAnLo.toNat := ht
    rw [ite_eq_left ht]
    cases cos <;> simp only [Exp.evalM, Env.get, decide_eq_true hd, ite_true, ite_false, Bool.false_eq_true]
    · exact subStepIR_evalM m _ false _ _ _ (by simp only [Exp.evalM, Env.get])
    · refine oneStepIR_evalM m _ false _ _ ?_
      simp only [Exp.evalM, Env.get]
      exact lt_trans hd (by decide)
  · have hd : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wAnLo.toNat := ht
    rw [ite_eq_right ht]
    simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_false hd, ite_false, Bool.false_eq_true]
    erw [e]
    simp only [zivDDVIR, ahLowIR, Exp.evalM, Env.get, List.reverseAux, zivDD, ahE, alt64Cond,
      decide_eq_true_eq]
    rfl

/-- The program of `_cr`. -/
def ahCRFn (ws : List (BitVec 64)) (cos : Bool) (name : String) : Fn1D :=
  ⟨name, ahCRBody cos (ahHLIR ws (if cos then 64#32 else 0#32))⟩

theorem ahCRFn_runM (ws : List (BitVec 64)) (cos : Bool) (name : String) (m : Mode) (x : Binary64) :
    (ahCRFn ws cos name).runM m x = ahCR ws cos m x :=
  ahCRBody_evalM cos _ m _ x _ _ (ahHLIR_evalM ws _ m x)

end Mathri.Sin
