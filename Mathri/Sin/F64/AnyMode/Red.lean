/-
The Cody–Waite reduction of `Mathri.Sin.F64.CW` in any rounding mode `m`, for `|x| < 2^29`:

    s  = fma(x, 128/π, 1.5·2^36);  k from the word of s (`Mathri.F64.near36K`)
    r1 = fma(k, -P1, x)            exact
    w  = k·P2,  we = fma(k, P2, -w)
    rh = r1 - w,  rl = ((r1 - rh) - w) - fma(k, P3, we),  r = rh + rl

Of the steps that are exact in round-to-nearest only `(r1 - rh) - w` is not, and it is rounded once. The
three parts of `π/128` keep the result relatively accurate at every binary64, next to the multiples of `π`
too, so that nothing needs checking after the kernel.
-/
module

public import Mathri.Sin.F64.CW
public import Mathri.F64.ModeNear
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.Real.PiBounds
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.AnyMode.Kernel

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `s = x·128/π + 1.5·2^36`. -/
def anS (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma x (ExecFloat.Binary.ofNatBits wMK) (ExecFloat.Binary.ofNatBits wSh36) m

/-- `(rh, rl)` from `k`. -/
def anRR (m : Mode) (kf x : Binary64) : Binary64 × Binary64 :=
  let r1 := ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wNP1) x m
  let w := ExecFloat.Binary.mul kf (ExecFloat.Binary.ofNatBits wP2) m
  let we := ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wP2) (-w) m
  let rh := ExecFloat.Binary.sub r1 w m
  (rh, ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.sub r1 rh m) w m)
    (ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wP3) we m) m)

/-- `P1` alone is `π/128` to `2^-59`, `P1 + P2` to `2^-113`. -/
private theorem an_P : |Real.pi / 128 - qP1| ≤ 1 / 2 ^ 59 ∧
    |Real.pi / 128 - qP1 - qP2| ≤ 1 / 2 ^ 113 := by
  have := d1_P123
  have h2 : |(qP2 : ℝ)| ≤ 1 / 2 ^ 59 - 1 / 2 ^ 62 := by unfold qP2; push_cast; norm_num [abs_le]
  have h3 : |(qP3 : ℝ)| ≤ 1 / 2 ^ 114 := by unfold qP3; push_cast; norm_num [abs_le]
  rw [abs_le] at this h2 h3 ⊢; rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [this.1, this.2, h2.1, h2.2, h3.1, h3.2]

/-- The reduced argument, from `k` within `1/2 + 2^-16` of `x·128/π`. -/
private theorem an_r_bounds {X : ℝ} {K : ℤ} (hhi : |X| < 2 ^ 29)
    (hKp : |(K : ℝ) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 16) :
    |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 14) ∧
      |X - K * Real.pi / 128| ≤ 12273 / 1000000 := by
  have hpi4 := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  obtain ⟨hip1, hip2⟩ := ip_bounds
  have hd : |128 / Real.pi - 5734161139222659 / 140737488355328| ≤ 1 / 2 ^ 48 := by
    rw [abs_le]; unfold ipLo ipHi at *; push_cast at *
    constructor <;> linarith only [hip1, hip2]
  have h1 := pm hhi.le hd
  have hT : |X * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 15 := by
    have e : X * (128 / Real.pi) - K = X * (128 / Real.pi - 5734161139222659 / 140737488355328) -
        ((K : ℝ) - X * (5734161139222659 / 140737488355328)) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_; linarith only [h1, hKp]
  have hre : X - K * Real.pi / 128 = (X * (128 / Real.pi) - K) * (Real.pi / 128) := by field_simp
  have hrb : |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 14) := by
    rw [hre, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
    refine (mul_le_mul_of_nonneg_right hT (by positivity)).trans (le_of_eq ?_); ring
  exact ⟨hrb, by linarith only [hrb, hpi4]⟩

/-- `r1 = x - k·P1` is a grid point, and a multiple of `2^-59` unless `k = 0`. -/
private theorem an_r1_grid {X : ℝ} {K : ℤ} (hX : OnGrid X) (hKb : |(K : ℝ)| ≤ 2 ^ 35)
    (hKp : |(K : ℝ) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 16)
    (hr0 : |X - K * Real.pi / 128| ≤ 12273 / 1000000) :
    |X - K * qP1| ≤ 12274 / 1000000 ∧ OnGrid (X - K * qP1) ∧
      (K ≠ 0 → ∃ j : ℤ, X - K * qP1 = j * 2 ^ (-59 : ℤ)) := by
  have hqP1 : (qP1 : ℝ) = 884279719003555 / 2 ^ 55 := by unfold qP1; push_cast; ring
  have hKP1 := pm hKb an_P.1
  have hz1 : |X - K * qP1| ≤ 12274 / 1000000 := by
    rw [show X - K * qP1 = (X - K * Real.pi / 128) + K * (Real.pi / 128 - qP1) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [hr0, hKP1]
  have hj : K ≠ 0 → ∃ j : ℤ, X - K * qP1 = j * 2 ^ (-59 : ℤ) := by
    intro hK0
    have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
    have hX7 : (2 : ℝ) ^ (-7 : ℤ) ≤ |X| := by
      have h1 := abs_sub_abs_le_abs_sub (K : ℝ) (X * (5734161139222659 / 140737488355328))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h1
      rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]
      linarith only [h1, hKp, hK1]
    obtain ⟨n, hn⟩ := exists_int_of_le hX (-7) hX7
    refine ⟨n - K * 884279719003555 * 16, ?_⟩
    rw [hn, hqP1]; push_cast
    rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]
    ring
  refine ⟨hz1, ?_, hj⟩
  by_cases hK0 : K = 0
  · rw [hK0]; simp only [Int.cast_zero, zero_mul, sub_zero]; exact hX
  obtain ⟨j, h⟩ := hj hK0
  rw [h]
  refine onGrid_of_int j (-59) ?_ (by norm_num)
  have : |(j : ℝ)| < 2 ^ 53 := by
    have e : (j : ℝ) = (X - K * qP1) * 2 ^ 59 := by
      rw [h, show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]; field_simp
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 59)]
    linarith only [hz1]
  exact_mod_cast this

/-- `w = RM(k·P2)`, with what `rh = r1 - w` needs of it: `r1 - RM(r1 - w)` is exact, and `r1 - w` is zero
or not tiny. -/
private theorem an_w (m : Mode) {K : ℤ} {a : ℝ} (hK0 : K ≠ 0) (hKb : |(K : ℝ)| ≤ 2 ^ 35)
    (ha : ∃ j : ℤ, a = j * 2 ^ (-59 : ℤ)) (hab : |a| ≤ 12274 / 1000000) :
    OnGrid (a - Model.roundAt fmt (a - Model.roundAt fmt (K * qP2) m) m) ∧
      (a - Model.roundAt fmt (K * qP2) m = 0 ∨
        1 / 2 ^ 113 ≤ |a - Model.roundAt fmt (K * qP2) m|) := by
  have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
  have q1 : (1 : ℝ) / 2 ^ 60 * (105 / 100) ≤ qP2 := by unfold qP2; push_cast; norm_num
  have q2 : |(qP2 : ℝ)| ≤ 1 / 2 ^ 59 := by unfold qP2; push_cast; norm_num [abs_le]
  have l1 : 1 / 2 ^ 60 * (105 / 100) ≤ |(K : ℝ) * qP2| := by
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) q1)]
    exact q1.trans (le_mul_of_one_le_left (le_trans (by norm_num) q1) hK1)
  have l2 := pm hKb q2
  have hw := weakenM (roundAtM_err m ((K : ℝ) * qP2))
  have gw := onGrid_roundAtM m ((K : ℝ) * qP2)
  set w := Model.roundAt fmt ((K : ℝ) * qP2) m
  have w1 : (2 : ℝ) ^ (-60 : ℤ) ≤ |w| := by
    have := abs_sub_abs_le_abs_sub ((K : ℝ) * qP2) w
    rw [abs_sub_comm] at this
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]
    linarith only [this, hw, l1]
  have w2 : |w| < 2 ^ (-22 : ℤ) := by
    have := abs_le_of_sub hw
    rw [show (2 : ℝ) ^ (-22 : ℤ) = 1 / 2 ^ 22 by norm_num]
    linarith only [this, l2]
  obtain ⟨j, rfl⟩ := ha
  constructor
  · obtain ⟨E, hE1, hE2⟩ := exists_binade (show w ≠ 0 by
      intro h0; rw [h0, abs_zero] at w1; exact absurd w1 (not_le.2 (two_zpow_pos _)))
    have e1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hE1.trans_lt w2)
    have e2 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (w1.trans_lt hE2)
    refine sub_round_onGridM m (-59) E ⟨j, rfl⟩ gw hE1 hE2 (by omega) ?_ (by omega)
    refine (abs_sub _ _).trans_lt ?_
    rw [show (2 : ℝ) ^ ((-59 : ℤ) + 53) = 1 / 64 by norm_num]
    rw [show (2 : ℝ) ^ (-22 : ℤ) = 1 / 2 ^ 22 by norm_num] at w2
    linarith only [hab, w2]
  · obtain ⟨n, hn⟩ := exists_int_of_le gw (-60) w1
    have e : (j : ℝ) * 2 ^ (-59 : ℤ) - w = ((j * 2 ^ 53 - n : ℤ) : ℝ) * (1 / 2 ^ 112) := by
      rw [hn]; push_cast
      rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num,
        show (2 : ℝ) ^ (-112 : ℤ) = 1 / 2 ^ 112 by norm_num]
      ring
    rw [e]
    by_cases h0 : j * 2 ^ 53 - n = 0
    · left; rw [h0, Int.cast_zero, zero_mul]
    · right
      have h1 : (1 : ℝ) ≤ |((j * 2 ^ 53 - n : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 112)]
      have := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 112)
      linarith only [this]

/-- **The two parts of the reduced argument**, in any mode, for an integer `K` near `x·128/π`. -/
theorem anRR_spec (m : Mode) {x kf : Binary64} {K : ℤ} (hx : Fin64 x) (hhi : |val x| < 2 ^ 29)
    (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (fk : Fin64 kf) (vk : val kf = K) (hKb : |K| ≤ 2 ^ 35)
    (hKp : |(K : ℝ) - val x * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 16) :
    Fin64 (anRR m kf x).1 ∧ Fin64 (anRR m kf x).2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (anRR m kf x).1| ≤ 1 / 80 ∧
      (val (anRR m kf x).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (anRR m kf x).1|) ∧
      |val (anRR m kf x).1 + val (anRR m kf x).2| ≤ 1 / 81 ∧
      |val (anRR m kf x).2| ≤ 101 / 100 * (1 / 2 ^ 52) * |val x - K * Real.pi / 128| +
        (1 / 2 ^ 110 * |(K : ℝ)| + 1 / 2 ^ 190) ∧
      |val (anRR m kf x).1 + val (anRR m kf x).2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 100 * |val x - K * Real.pi / 128| + (1 / 2 ^ 160 * |(K : ℝ)| + 1 / 2 ^ 190) := by
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩⟩ := d1CW_consts
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hKb' : |(K : ℝ)| ≤ 2 ^ 35 := by exact_mod_cast hKb
  have hK0' := abs_nonneg (K : ℝ)
  obtain ⟨hrb, hr0⟩ := an_r_bounds hhi hKp
  obtain ⟨hz1, hg1, hj1⟩ := an_r1_grid (onGrid_val hx) hKb' hKp hr0
  have q2 : |(qP2 : ℝ)| ≤ 1 / 2 ^ 59 := by unfold qP2; push_cast; norm_num [abs_le]
  have q3 : |(qP3 : ℝ)| ≤ 1 / 2 ^ 114 := by unfold qP3; push_cast; norm_num [abs_le]
  have k2 := pm (le_refl |(K : ℝ)|) q2
  have k3 := pm (le_refl |(K : ℝ)|) q3
  have k12 := pm (le_refl |(K : ℝ)|) an_P.2
  have k123 := pm (le_refl |(K : ℝ)|) d1_P123
  -- `r1`, exactly
  have e1 : val kf * val (ExecFloat.Binary.ofNatBits wNP1 : Binary64) + val x = val x - K * qP1 := by
    rw [vk, v1]; ring
  obtain ⟨fr1, vr1⟩ := fmaM_val m fk f1 hx (by rw [e1]; linarith only [hz1, big])
  rw [e1, roundAtM_of_onGrid m hg1] at vr1
  -- `w` and `we`
  obtain ⟨fw, vw⟩ := mulM_spec m fk f2 (by rw [vk, v2]; linarith only [k2, hKb', big])
  rw [vk, v2] at vw
  have ew := weakenM (roundAtM_err m ((K : ℝ) * qP2))
  have gwe : OnGrid ((K : ℝ) * qP2 - Model.roundAt fmt (K * qP2) m) := by
    by_cases hK0 : K = 0
    · rw [hK0]; simp only [Int.cast_zero, zero_mul]
      rw [roundAtM_of_onGrid m onGrid_zero, sub_zero]; exact onGrid_zero
    have := onGrid_neg (mul_err_onGridM m (onGrid_val fk) (onGrid_val f2) (Ea := 0) (Eb := -60)
      (by rw [vk, zpow_zero]; exact_mod_cast Int.one_le_abs hK0)
      (by rw [v2, show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]
          unfold qP2; push_cast; norm_num [abs_of_pos]) (by norm_num))
    rwa [neg_sub, vk, v2] at this
  have hw := an_w m (K := K) (a := val x - K * qP1)
  rw [← vw] at ew gwe hw
  unfold anRR
  dsimp only
  set r1 := ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wNP1) x m
  set w := ExecFloat.Binary.mul kf (ExecFloat.Binary.ofNatBits wP2) m
  have hwz : K = 0 → val w = 0 := by
    intro h0; rw [vw, h0]; simp only [Int.cast_zero, zero_mul]
    exact roundAtM_of_onGrid m onGrid_zero
  have bw := abs_le_of_sub ew
  have e2 : val kf * val (ExecFloat.Binary.ofNatBits wP2 : Binary64) + val (-w) =
      K * qP2 - val w := by rw [vk, v2, val_neg fw]; ring
  obtain ⟨fwe, vwe⟩ := fmaM_val m fk f2 (neg_fin fw) (by
    rw [e2, abs_sub_comm]; linarith only [ew, k2, hKb', big])
  rw [e2, roundAtM_of_onGrid m gwe] at vwe
  set we := ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wP2) (-w) m
  have bwe : |val we| ≤ 1 / 2 ^ 111 * |(K : ℝ)| + 1 / 2 ^ 200 := by
    rw [vwe, abs_sub_comm]; linarith only [ew, k2]
  -- `rh`
  set r := val x - K * Real.pi / 128 with hr
  have hz : val r1 - val w = r + (K * (Real.pi / 128 - qP1 - qP2) + val we) := by
    rw [vr1, vwe, hr]; ring
  have dz : |K * (Real.pi / 128 - qP1 - qP2) + val we| ≤ 126 / 100 / 2 ^ 111 * |(K : ℝ)| + 1 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [k12, bwe, hK0'])
  have bz : |val r1 - val w| ≤ 12274 / 1000000 := by
    rw [hz]; refine (abs_add_le _ _).trans ?_; linarith only [hr0, dz, hKb']
  have bz' : |val r1 - val w| ≤ |r| + 126 / 100 / 2 ^ 111 * |(K : ℝ)| + 1 / 2 ^ 200 := by
    rw [hz]; refine (abs_add_le _ _).trans ?_; linarith only [dz]
  obtain ⟨frh, vrh⟩ := subM_spec m fr1 fw (by linarith only [bz, big])
  have erh := weakenM (roundAtM_err m (val r1 - val w))
  rw [← vrh] at erh
  set rh := ExecFloat.Binary.sub r1 w m
  have brh := abs_le_of_sub erh
  -- `r1 - rh`, exactly
  have gd : OnGrid (val r1 - val rh) := by
    by_cases hK0 : K = 0
    · rw [vrh, hwz hK0, sub_zero, roundAtM_of_onGrid m (onGrid_val fr1), sub_self]; exact onGrid_zero
    · rw [vrh, vr1]; exact (hw hK0 hKb' (hj1 hK0) hz1).1
  have r1b : |val r1| ≤ 12274 / 1000000 := by rw [vr1]; exact hz1
  obtain ⟨fd, vd⟩ := subM_exact m fr1 frh (by
    refine (abs_sub _ _).trans ?_; linarith only [r1b, brh, bz, big]) gd
  -- `(r1 - rh) - w`
  have e3 : val (ExecFloat.Binary.sub r1 rh m) - val w = -(val rh - (val r1 - val w)) := by rw [vd]; ring
  obtain ⟨fe, ve⟩ := subM_err m fd fw (by rw [e3, abs_neg]; linarith only [erh, bz, big])
  replace ve := weakenM ve
  rw [e3, abs_neg] at ve
  set e := ExecFloat.Binary.sub (ExecFloat.Binary.sub r1 rh m) w m
  have be := abs_le_of_sub ve
  rw [abs_neg] at be
  -- `k·P3 + we`
  have e4 : val kf * val (ExecFloat.Binary.ofNatBits wP3 : Binary64) + val we = K * qP3 + val we := by
    rw [vk, v3]
  have bf0 : |(K : ℝ) * qP3 + val we| ≤ 9 / 8 / 2 ^ 111 * |(K : ℝ)| + 1 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [k3, bwe])
  obtain ⟨ff, vf⟩ := fmaM_val m fk f3 fwe (by rw [e4]; linarith only [bf0, hKb', big])
  have ef := weakenM (roundAtM_err m ((K : ℝ) * qP3 + val we))
  rw [e4] at vf
  rw [← vf] at ef
  set f := ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wP3) we m
  have bf := abs_le_of_sub ef
  -- `rl`
  have tl := abs_sub (val e) (val f)
  obtain ⟨fl, vl⟩ := subM_err m fe ff (by linarith only [tl, be, erh, bz, bf, bf0, hKb', big])
  replace vl := weakenM vl
  set rl := ExecFloat.Binary.sub e f m
  have bl := abs_le_of_sub vl
  have hr0n := abs_nonneg r
  have bl' : |val rl| ≤ 101 / 100 * (1 / 2 ^ 52) * |r| + (1 / 2 ^ 110 * |(K : ℝ)| + 1 / 2 ^ 190) := by
    linarith only [bl, tl, be, erh, bz', bf, bf0, hK0', hr0n]
  have hfin : |val rh + val rl - r| ≤ 1 / 2 ^ 100 * |r| + (1 / 2 ^ 160 * |(K : ℝ)| + 1 / 2 ^ 190) := by
    have id : val rh + val rl - r = (val rl - (val e - val f)) +
        (val e - -(val rh - (val r1 - val w))) - (val f - (K * qP3 + val we)) +
        K * (Real.pi / 128 - (qP1 + qP2 + qP3)) := by
      rw [vwe, vr1, hr]; ring
    rw [id]
    have t1 := abs_add_le ((val rl - (val e - val f)) +
        (val e - -(val rh - (val r1 - val w))) - (val f - (K * qP3 + val we)))
        (K * (Real.pi / 128 - (qP1 + qP2 + qP3)))
    have t2 := abs_sub ((val rl - (val e - val f)) + (val e - -(val rh - (val r1 - val w))))
        (val f - (K * qP3 + val we))
    have t3 := abs_add_le (val rl - (val e - val f)) (val e - -(val rh - (val r1 - val w)))
    linarith only [t1, t2, t3, vl, ve, ef, k123, tl, be, erh, bz', bf, bf0, hK0', hr0n]
  refine ⟨frh, fl, ?_, by linarith only [brh, bz], ?_, ?_, bl', hfin⟩
  · have := Real.pi_pos
    exact hrb.trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  · by_cases hK0 : K = 0
    · right
      have : val rh = val x := by
        rw [vrh, hwz hK0, sub_zero, roundAtM_of_onGrid m (onGrid_val fr1), vr1, hK0]; simp
      rw [this]; linarith only [hlo]
    · rcases (hw hK0 hKb' (hj1 hK0) hz1).2 with h | h
      · left; rw [vrh, vr1, h]; exact roundAtM_of_onGrid m onGrid_zero
      · right
        rw [← vr1] at h
        have := abs_sub_abs_le_abs_sub (val r1 - val w) (val rh)
        rw [abs_sub_comm (val r1 - val w) (val rh)] at this
        linarith only [this, h, erh]
  · have := abs_le_of_sub hfin
    linarith only [this, hr0, hKb']

end Mathri.Sin
