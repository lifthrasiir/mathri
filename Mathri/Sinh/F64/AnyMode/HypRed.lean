/-
The reduction of `Mathri.Sinh.hyK` in any rounding mode (`hyRed_spec`): for `0 ≤ a ≤ 620`, `s` is
`1.5·2^52 - 512 + n` with `n` either integer next to `a·512/log 2`, and `r` is within `2.8·2^-62` of
`z = a - n·log 2/512`, `|z| ≤ 1.3541·10^-3`.
-/
module

public import Mathri.Sinh.F64.AnyMode.HypFn
public import Mathri.F64.Mode
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.Real.Exp
import Mathri.Real.Exp2
import Mathri.Sinh.F64.CR.HypQuick

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem big60 {a : ℝ} (h : |a| ≤ 2 ^ 60) : |a| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- `s` and `k`. -/
private theorem hyS_spec (m : Mode) {x : Binary64} {C : ℝ} (hx : Fin64 x) (hCv : val (d64 wQInv) = C)
    (h0 : 0 ≤ val x * C) (hXC : val x * C ≤ 458180) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ 458181 ∧ |(k : ℝ) - val x * C| ≤ 1 ∧ Fin64 (hyN m x) ∧ val (hyN m x) = k ∧
      (ExecFloat.Binary.toNatBits (hyS m x) : ℤ) % 4503599627370496 = 2251799813685248 + (k - 512) := by
  obtain ⟨hSf, hSv⟩ := wQSHb_spec
  have hSv' : val (d64 wQSHb) = 6755399441055232 := by rw [hSv]; norm_num
  have hc := wQ_red.1
  set p := val x * C with hpd
  obtain ⟨hsf, hsv⟩ := fmaM_val m hx hc hSf (by
    rw [hCv, hSv']; refine big60 ?_
    rw [abs_of_nonneg (by linarith only [h0])]; linarith only [hXC])
  rw [hCv, hSv', ← hpd] at hsv
  change val (hyS m x) = _ at hsv
  change Fin64 (hyS m x) at hsf
  set n0 : ℤ := ⌊p⌋
  have n0a : (n0 : ℝ) ≤ p := Int.floor_le _
  have n0b : p < n0 + 1 := Int.lt_floor_add_one _
  have n0lo : 0 ≤ n0 := Int.floor_nonneg.2 h0
  have n0hi : n0 ≤ 458180 := by
    have : (n0 : ℝ) ≤ 458180 := n0a.trans hXC
    exact_mod_cast this
  have g0 : OnGrid (6755399441055232 + n0) := by
    have := onGrid_int (6755399441055232 + n0) (by rw [abs_lt]; constructor <;> omega)
    push_cast at this; exact this
  have g1 : OnGrid (6755399441055232 + ((n0 + 1 : ℤ) : ℝ)) := by
    have := onGrid_int (6755399441055232 + (n0 + 1)) (by rw [abs_lt]; constructor <;> omega)
    push_cast at this ⊢; exact this
  obtain ⟨s0, s1⟩ := roundAtM_between m g0 g1
    (by linarith only [n0a] : 6755399441055232 + (n0 : ℝ) ≤ p + 6755399441055232) (by push_cast; linarith only [n0b])
  rw [← hsv] at s0 s1
  have n0r : (0 : ℝ) ≤ n0 := by exact_mod_cast n0lo
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val hsf) 52 (by
    rw [abs_of_nonneg (by linarith only [s0, n0r])]; norm_num; linarith only [s0, n0r])
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hN
  set k : ℤ := N - 6755399441055232 with hkd
  have hsk : val (hyS m x) = 6755399441055232 + k := by rw [hN, hkd]; push_cast; ring
  have k0 : n0 ≤ k := by
    have : (n0 : ℝ) ≤ k := by rw [hsk] at s0; linarith only [s0]
    exact_mod_cast this
  have k1 : k ≤ n0 + 1 := by
    have : (k : ℝ) ≤ n0 + 1 := by rw [hsk] at s1; push_cast at s1; linarith only [s1]
    exact_mod_cast this
  have kr0 : (n0 : ℝ) ≤ k := by exact_mod_cast k0
  have kr1 : (k : ℝ) ≤ n0 + 1 := by exact_mod_cast k1
  have e : val (hyS m x) - val (d64 wQSHb) = k := by rw [hsk, hSv']; ring
  have ka : |(k : ℝ)| ≤ 458181 := by
    have : (0 : ℝ) ≤ k ∧ (k : ℝ) ≤ 458181 := ⟨n0r.trans kr0, by linarith only [kr1, n0a, hXC]⟩
    rw [abs_of_nonneg this.1]; exact this.2
  obtain ⟨kf, kv⟩ := subM_exact m hsf hSf (by rw [e]; exact big60 (ka.trans (by norm_num)))
    (by rw [e]; exact onGrid_int k (by rw [abs_lt]; constructor <;> omega))
  rw [e] at kv
  refine ⟨k, n0lo.trans k0, by omega, ?_, kf, kv, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [kr0, kr1, n0a, n0b]
  · have := toNatBits_mod_normal (hyS m x) hsf N 0 (by rw [hN, zpow_zero, mul_one])
      (by omega) (by omega) (by norm_num)
    rw [this]; omega

set_option maxHeartbeats 1000000 in
/-- **The reduction in any mode.** -/
theorem hyRed_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 0 ≤ val x) (hxa : val x ≤ 620) :
    ∃ n : ℤ, 0 ≤ n ∧ n ≤ 458181 ∧ (val x ≤ 1 → n ≤ 740) ∧
      (ExecFloat.Binary.toNatBits (hyS m x) : ℤ) % 4503599627370496 = 2251799813685248 + (n - 512) ∧
      Fin64 (hyR m x) ∧ |val (hyR m x) - (val x - n * (Real.log 2 / 512))| ≤ 28 / 10 / 2 ^ 62 ∧
      |val x - n * (Real.log 2 / 512)| ≤ 13541 / 10 ^ 7 := by
  obtain ⟨-, v1, f2, v2, f3, v3⟩ := wQ_red
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2
  have l1' : (235865763225513294137944142764154484399 / 2 ^ 128 : ℝ) ≤ L := by
    have := l1; unfold Mathri.Real.ln2Lo at this; push_cast at this; exact this
  have l2' : L ≤ (235865763225513294137944142764154484401 / 2 ^ 128 : ℝ) := by
    have := l2; unfold Mathri.Real.ln2Hi at this; push_cast at this; exact this
  have hL1 : 6931 / 10000 < L := by norm_num at l1' ⊢; linarith only [l1']
  have hL2 : L < 69315 / 100000 := by norm_num at l2' ⊢; linarith only [l2']
  set X := val x
  have hc0 : (0 : ℝ) ≤ X * (3248660424278399 / 4398046511104) := mul_nonneg h0 (by norm_num)
  obtain ⟨n, n0, n1, hk, kf, kv, hmod⟩ := hyS_spec m hx v1 hc0 (by linarith only [hxa])
  have na : |(n : ℝ)| ≤ 458181 := by
    have a : (0 : ℝ) ≤ n := by exact_mod_cast n0
    rw [abs_of_nonneg a]; exact_mod_cast n1
  -- the real reduction
  have hCL : |3248660424278399 / 4398046511104 * (L / 512) - 1| ≤ 1 / 2 ^ 50 := by
    rw [abs_le]; norm_num at l1' l2' ⊢; constructor <;> linarith only [l1', l2']
  have hz : |X - n * (L / 512)| ≤ 13541 / 10 ^ 7 := by
    have e : X - n * (L / 512) = -((n - X * (3248660424278399 / 4398046511104)) * (L / 512)) -
        X * (3248660424278399 / 4398046511104 * (L / 512) - 1) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    have a1 := pm hk (show |L / 512| ≤ 69315 / 100000 / 512 by
      rw [abs_of_pos (by linarith only [hL1])]; linarith only [hL2])
    have a2 := pm (show |X| ≤ 620 by rw [abs_of_nonneg h0]; exact hxa) hCL
    norm_num at a1 a2 ⊢; linarith only [a1, a2]
  have hs1 : X ≤ 1 → n ≤ 740 := by
    intro h
    have b := (abs_le.1 hk).2
    have : (n : ℝ) ≤ 740 := by linarith only [b, h]
    exact_mod_cast this
  -- the two steps
  have vn : val (-(hyN m x)) = -n := by rw [val_neg kf, kv]
  set H : ℝ := ((6243314768165359 : ℕ) : ℝ) / 2 ^ (10 + 52)
  set Lo : ℝ := 7525737178955839 / 166153499473114484112975882535043072
  have hHL : |H + Lo - L / 512| ≤ 1 / 2 ^ 118 := by
    rw [abs_le]; norm_num [H, Lo] at l1' l2' ⊢; constructor <;> linarith only [l1', l2']
  have hLo : |Lo| ≤ 1 / 2 ^ 64 := by norm_num [Lo, abs_of_pos]
  have mLo := pm na hLo
  have mHL := pm na hHL
  have ea : |-(n : ℝ) * H + X| ≤ 13542 / 10 ^ 7 := by
    have e : -(n : ℝ) * H + X = (X - n * (L / 512)) + n * Lo - n * (H + Lo - L / 512) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := abs_add_le (X - n * (L / 512)) (n * Lo)
    norm_num at this mLo mHL hz ⊢; linarith only [this, mLo, mHL, hz]
  obtain ⟨fa, va⟩ := fmaM_val m (neg_fin kf) f2 hx (by
    rw [vn, v2]; exact big60 (ea.trans (by norm_num)))
  rw [vn, v2] at va
  have era := weakM (by have := roundAtM_err m (-(n : ℝ) * H + X); rwa [← va] at this)
  set zh := ExecFloat.Binary.fma (-(hyN m x)) (d64 wQL2H) x m
  have hzh : |val zh| ≤ 13543 / 10 ^ 7 := by
    have := abs_le_of_sub era; norm_num at this ea ⊢; linarith only [this, ea]
  have eb : |-(n : ℝ) * Lo + val zh| ≤ 13544 / 10 ^ 7 := by
    refine (abs_add_le _ _).trans ?_
    rw [neg_mul, abs_neg]; norm_num at mLo hzh ⊢; linarith only [mLo, hzh]
  obtain ⟨fr, vr⟩ := fmaM_val m (neg_fin kf) f3 fa (by
    rw [vn, v3]; exact big60 (eb.trans (by norm_num)))
  rw [vn, v3] at vr
  have erb := weakM (by have := roundAtM_err m (-(n : ℝ) * Lo + val zh); rwa [← vr] at this)
  change |val (hyR m x) - _| ≤ _ at erb
  refine ⟨n, n0, n1, hs1, hmod, fr, ?_, hz⟩
  have e : val (hyR m x) - (X - n * (L / 512)) = (val (hyR m x) - (-(n : ℝ) * Lo + val zh)) +
      (val zh - (-(n : ℝ) * H + X)) - n * (H + Lo - L / 512) := by ring
  rw [e]
  have a1 := abs_sub ((val (hyR m x) - (-(n : ℝ) * Lo + val zh)) + (val zh - (-(n : ℝ) * H + X)))
    (n * (H + Lo - L / 512))
  have a2 := abs_add_le (val (hyR m x) - (-(n : ℝ) * Lo + val zh)) (val zh - (-(n : ℝ) * H + X))
  norm_num at a1 a2 era erb ea eb mHL ⊢
  linarith only [a1, a2, era, erb, ea, eb, mHL]

end Mathri.Sinh
