/-
Proof of the first stage of the correctly rounded binary64 `expm1` (`Mathri.Expm1.quickMFn`): it
returns `RN(e^x - 1)` whenever its rounding test passes, with no axiom (`quickMFn_spec`, given a
correctly rounded second stage). `t - 1` is exact (`quickM_grid`), `t - 1 + t·q` is within
`3.43·2^-63·t` of `e^x - 1` (`quickMTQ_spec`), and `δ = 3.9375·2^-63` leaves half a unit for the
rounding of `q ± δ`.
-/
module

public import Mathri.Expm1.F64.CR.QuickFn
public import Mathri.Expm1.Spec
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp.F64.Red
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem quickMP_real {r z a p : ℝ} (hz : |z| ≤ 67691 / 10 ^ 8)
    (hrz : |r - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97) (hr : |r| ≤ 6770 / 10 ^ 7)
    (ea : |a - (r * rC4 + rC3)| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200)
    (ep : |p - (r * a + 1 / 2)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200) :
    |p - (1 / 2 + z * (rC3 + z * rC4))| ≤ 3 / 2 ^ 54 := by
  have c3 : |rC3| ≤ 1 / 5 := by unfold rC3; norm_num [abs_le]
  have c4 : |rC4| ≤ 1 / 20 := by unfold rC4; norm_num [abs_le]
  have hD : |r * rC4 + rC3 + z * rC4| ≤ 6770 / 10 ^ 7 * (1 / 20) + 1 / 5 + 67691 / 10 ^ 8 * (1 / 20) :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (pm hr c4) c3)) (pm hz c4))
  have m1 := pm hr ea
  have m2 := pm hrz hD
  have e : p - (1 / 2 + z * (rC3 + z * rC4)) = (p - (r * a + 1 / 2)) + r * (a - (r * rC4 + rC3)) +
      (r - z) * (r * rC4 + rC3 + z * rC4) := by ring
  rw [e]
  have a1 := abs_add_le ((p - (r * a + 1 / 2)) + r * (a - (r * rC4 + rC3)))
    ((r - z) * (r * rC4 + rC3 + z * rC4))
  have a2 := abs_add_le (p - (r * a + 1 / 2)) (r * (a - (r * rC4 + rC3)))
  linarith only [a1, a2, ep, m1, m2]

private theorem quickMQ_round {r lam : Binary64} {z : ℝ} (fr : Fin64 r) (fl : Fin64 lam)
    (hz : |z| ≤ 67691 / 10 ^ 8) (hrz : |val r - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97)
    (hlam : |val lam| ≤ 1 / 2 ^ 42) :
    Fin64 (quickMQF r lam) ∧ |val (quickMQF r lam) -
      (Real.exp z - 1 + val lam * (1 + (Real.exp z - 1)))| ≤ 3425 / 1000 / 2 ^ 63 := by
  obtain ⟨f2, v2, f3, v3, f4, v4⟩ := wQC_spec
  have hr : |val r| ≤ 6770 / 10 ^ 7 := by have := abs_le_of_sub hrz; linarith only [this, hz]
  have b2 : |val (d64 wQC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have b3 : |val (d64 wQC3)| ≤ 1 / 5 := by rw [v3]; norm_num [abs_le]
  have b4 : |val (d64 wQC4)| ≤ 1 / 20 := by rw [v4]; norm_num [abs_le]
  obtain ⟨gw, -, aw⟩ := rn_mul fr fr hr hr (by norm_num)
  obtain ⟨ga, -, aa⟩ := rn_fma fr f4 f3 hr b4 b3 (by norm_num)
  obtain ⟨gp, -, ap⟩ := rn_fma fr ga f2 hr aa b2 (by norm_num)
  obtain ⟨gl, -, al⟩ := rn_fma fl fr fl hlam hr hlam (by norm_num)
  obtain ⟨gs, -, as⟩ := rn_add fr gl hr al (by norm_num)
  obtain ⟨gq, -, -⟩ := rn_fma gw gp gs aw ap as (by norm_num)
  have ew := rnd_lt (v := val r * val r) 20 (by norm_num) ((pm hr hr).trans (by norm_num))
  rw [← mul_val gw] at ew
  have hA : |val r * val (d64 wQC4) + val (d64 wQC3)| ≤ 1 / 2 ^ 1 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr b4) b3).trans (by norm_num))
  have ea := rnd_lt 1 (by norm_num) hA
  rw [← fma_val ga] at ea
  set a := ExecFloat.Binary.fma r (d64 wQC4) (d64 wQC3)
  have ha : |val a| ≤ 3 / 5 := by
    have := abs_le_of_sub ea; norm_num at this hA ⊢; linarith only [this, hA]
  have hP : |val r * val a + val (d64 wQC2)| ≤ 502 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr ha) b2).trans (by norm_num))
  have ep := rnd_lt 0 (by norm_num) (hP.trans (by norm_num))
  rw [← fma_val gp] at ep
  set p := ExecFloat.Binary.fma r a (d64 wQC2)
  have hp : |val p| ≤ 503 / 1000 := by
    have := abs_le_of_sub ep; norm_num at this hP ⊢; linarith only [this, hP]
  have hL : |val lam * val r + val lam| ≤ 1 / 2 ^ 41 :=
    (abs_add_le _ _).trans ((add_le_add (pm hlam hr) hlam).trans (by norm_num))
  have el := rnd_lt 41 (by norm_num) hL
  rw [← fma_val gl] at el
  set l := ExecFloat.Binary.fma lam r lam
  have hl : |val l| ≤ 1 / 2 ^ 40 := by
    have := abs_le_of_sub el; norm_num at this hL ⊢; linarith only [this, hL]
  have hs0 : |val r + val l| ≤ 6771 / 10 ^ 7 :=
    (abs_add_le _ _).trans ((add_le_add hr hl).trans (by norm_num))
  have es := rnd_lt 10 (by norm_num) (hs0.trans (by norm_num))
  rw [← add_val gs] at es
  have hs : |val (r + l)| ≤ 6772 / 10 ^ 7 := by
    have := abs_le_of_sub es; norm_num at this hs0 ⊢; linarith only [this, hs0]
  have hw : |val (r * r)| ≤ 1 / 2 ^ 19 := by
    have := abs_le_of_sub ew; have h2 := pm hr hr; norm_num at this h2 ⊢; linarith only [this, h2]
  have hQ : |val (r * r) * val p + val (r + l)| ≤ 1 / 2 ^ 10 :=
    (abs_add_le _ _).trans ((add_le_add (pm hw hp) hs).trans (by norm_num))
  have eq := rnd_lt 10 (by norm_num) hQ
  rw [← fma_val gq] at eq
  refine ⟨gq, ?_⟩
  rw [v4, v3] at ea; rw [v2] at ep
  refine quickHQ_real hz hrz hlam ew (quickMP_real hz hrz hr ea ep) hp ?_ es eq
  rw [show val lam * (1 + val r) = val lam * val r + val lam by ring]
  exact el.trans (by norm_num)

/-- `t - 1` is a binary64 value: `t = 2^k·h`, `h` with 42 bits, `-12 ≤ k ≤ 11`. -/
private theorem quickM_grid {h : ℝ} {m k : ℤ} (hm : h = m / 2 ^ 41) (h1 : 1 ≤ h)
    (h2 : h ≤ 1998 / 1000) (hk1 : -12 ≤ k) (hk2 : k ≤ 11) : OnGrid (h * 2 ^ k - 1) := by
  have hk := two_zpow_pos k
  rcases le_or_gt 0 k with h0 | h0
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have e : h * 2 ^ (i : ℤ) - 1 = ((m * 2 ^ i - 2 ^ 41 : ℤ) : ℝ) * (1 / 2 ^ 41) := by
      rw [hm, zpow_natCast]; push_cast; ring
    have h11 : (2 : ℝ) ^ (i : ℤ) ≤ 2 ^ (11 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    rw [show (2 : ℝ) ^ (11 : ℤ) = 2048 by norm_num] at h11
    have h10 : (1 : ℝ) ≤ 2 ^ (i : ℤ) := one_le_zpow₀ (by norm_num) h0
    have b1 : h * 2 ^ (i : ℤ) - 1 < 4096 := by nlinarith only [h11, h2, hk]
    have b2 : 0 ≤ h * 2 ^ (i : ℤ) - 1 := by nlinarith only [h10, h1]
    rw [e] at b1 b2 ⊢
    generalize m * 2 ^ i - 2 ^ 41 = N at b1 b2 ⊢
    rw [show (1 / 2 ^ 41 : ℝ) = 2 ^ (-41 : ℤ) by norm_num]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have c1 : (N : ℝ) < 2 ^ 53 := by norm_num at b1 ⊢; linarith only [b1]
    have c2 : (0 : ℝ) ≤ N := by norm_num at b2 ⊢; linarith only [b2]
    rw [abs_of_nonneg (by exact_mod_cast c2)]; exact_mod_cast c1
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + 12 by omega)
    have hz : (2 : ℝ) ^ k = 2 ^ i / 2 ^ 12 := by
      rw [show k = (i : ℤ) - 12 by omega, zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
    have e : h * 2 ^ k - 1 = ((m * 2 ^ i - 2 ^ 53 : ℤ) : ℝ) * (1 / 2 ^ 53) := by
      rw [hm, hz]; push_cast; ring
    have hk1' : (2 : ℝ) ^ k ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at hk1'
    have b1 : h * 2 ^ k - 1 < 0 := by nlinarith only [hk1', h2, hk]
    have b2 : -1 < h * 2 ^ k - 1 := by nlinarith only [h1, hk]
    rw [e] at b1 b2 ⊢
    generalize m * 2 ^ i - 2 ^ 53 = N at b1 b2 ⊢
    rw [show (1 / 2 ^ 53 : ℝ) = 2 ^ (-53 : ℤ) by norm_num]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have c1 : (N : ℝ) < 0 := by linarith only [b1]
    have c2 : (-(2 ^ 53) : ℝ) < N := by linarith only [b2]
    have c1' : N < 0 := by exact_mod_cast c1
    have c2' : -(2 ^ 53) < N := by exact_mod_cast c2
    rw [abs_lt]; constructor <;> omega

/-- **The kernel**: `t - 1` is exact, and `t - 1 + t·q` within `3.43·2^-63·t` of `e^x - 1`. -/
theorem quickMTQ_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 8) :
    Fin64 (quickMTQ T x).1 ∧ Fin64 (quickMTQ T x).2 ∧
      0 < val (quickMTQ T x).1 ∧ val (quickMTQ T x).1 ≤ 2 ^ 12 ∧ OnGrid (val (quickMTQ T x).1 - 1) ∧
      |val (quickMTQ T x).2| ≤ 679 / 10 ^ 6 ∧
      |val (quickMTQ T x).1 * val (quickMTQ T x).2 + val (quickMTQ T x).1 - Real.exp (val x)| ≤
        343 / 100 / 2 ^ 63 * val (quickMTQ T x).1 := by
  obtain ⟨fS, vS⟩ := wSH52_spec
  obtain ⟨n, -, fr, hrz, hz, hmod⟩ := quickERed (b := 0) hx (hxa.le.trans (by norm_num)) fS
    (by rw [vS]; norm_num) (by norm_num)
  rw [add_zero] at hmod
  obtain ⟨n1, n2⟩ := abs_le.1 (quickN (N := 5910) hxa.le hz (by norm_num))
  obtain ⟨k, j, h, lam, m, hj, hnk, hm, ft, ftr, vt, vtr, h1, h2, hlam, hTj⟩ :=
    quickTH_spec hT hs _ n (by omega) (by omega) hmod
  have hk1 : -12 ≤ k := by omega
  have hk2 : k ≤ 11 := by omega
  unfold quickMTQ
  dsimp only
  set s := ExecFloat.Binary.fma x (d64 wQInv) (d64 wSH52)
  set r := ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2L)
    (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H) x)
  set v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  obtain ⟨fq, hq⟩ := quickMQ_round fr ftr hz hrz (by rw [vtr]; exact hlam)
  rw [vtr] at hq
  have hk := two_zpow_pos k
  obtain ⟨hqa, hV⟩ := quickHV_err hk h1 hlam hTj hz hq
  have vt' : val (quickTF T v) = 2 ^ k * h := by rw [vt, mul_comm]
  refine ⟨ft, fq, ?_, ?_, ?_, hqa, ?_⟩
  · rw [vt']; exact mul_pos hk (by linarith only [h1])
  · rw [vt']
    have : (2 : ℝ) ^ k ≤ 2 ^ (11 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    norm_num at this ⊢; nlinarith only [this, h2, hk]
  · rw [vt]; exact quickM_grid hm h1 h2 hk1 hk2
  · rw [vt', quickExp rfl hnk]; exact hV

private theorem wQuickD_spec : Fin64 (d64 wQuickD) ∧ val (d64 wQuickD) = 63 / 2 ^ 67 := by
  have := of_decodes (w := wQuickD) (q := 63 / 2 ^ 67) (by decide +kernel)
  push_cast at this; exact this

/-- **The end of the first stage.** -/
private theorem quickMEnd_spec {t q z : Binary64} {Y : ℝ} (ft : Fin64 t) (fq : Fin64 q)
    (ht0 : 0 < val t) (ht : val t ≤ 2 ^ 12) (hg : OnGrid (val t - 1)) (hq : |val q| ≤ 679 / 10 ^ 6)
    (hV : |val t * val q + val t - (Y + 1)| ≤ 343 / 100 / 2 ^ 63 * val t)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (quickMEndF t q z) ∧ val (quickMEndF t q z) = Model.roundAt fmt Y := by
  obtain ⟨fD, vD⟩ := wQuickD_spec
  obtain ⟨f1, v1⟩ : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
    have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
    exact_mod_cast this
  have hta : |val t| ≤ 2 ^ 12 := by rw [abs_of_pos ht0]; exact ht
  have fA : Fin64 (t - d64 wOne64) := (rn_sub ft f1 hta (by rw [v1, abs_one]) (by norm_num)).1
  have vA : val (t - d64 wOne64) = val t - 1 := by rw [sub_exact fA (by rw [v1]; exact hg), v1]
  unfold quickMEndF
  dsimp only
  set A := t - d64 wOne64
  have hAa : |val A| ≤ 2 ^ 13 := by
    rw [vA, abs_le]; constructor <;> norm_num at ht ⊢ <;> linarith only [ht0, ht]
  have hDa : |val (d64 wQuickD)| ≤ 1 / 2 ^ 60 := by rw [vD]; norm_num [abs_of_pos]
  -- `q ± δ`, rounded
  obtain ⟨fm, -, am⟩ := rn_sub fq fD hq hDa (by norm_num)
  obtain ⟨fp, -, ap⟩ := rn_add fq fD hq hDa (by norm_num)
  have em := rnd_lt (v := val q - val (d64 wQuickD)) 10 (by norm_num)
    ((abs_sub _ _).trans ((add_le_add hq hDa).trans (by norm_num)))
  have ep := rnd_lt (v := val q + val (d64 wQuickD)) 10 (by norm_num)
    ((abs_add_le _ _).trans ((add_le_add hq hDa).trans (by norm_num)))
  rw [← sub_val fm, vD] at em
  rw [← add_val fp, vD] at ep
  obtain ⟨gy, -, -⟩ := rn_fma ft fq fA hta hq hAa (by norm_num)
  obtain ⟨ga, -, -⟩ := rn_fma ft fm fA hta am hAa (by norm_num)
  obtain ⟨gb, -, -⟩ := rn_fma ft fp fA hta ap hAa (by norm_num)
  split_ifs with h
  · refine ⟨gy, ?_⟩
    rw [fma_val gy]
    have hm2 := (abs_le.1 em).2
    have hp1 := (abs_le.1 ep).1
    have m1 : val (q - d64 wQuickD) ≤ val q - 3435 / 1000 / 2 ^ 63 := by
      norm_num at hm2 ⊢; linarith only [hm2]
    have m2 : val q + 3435 / 1000 / 2 ^ 63 ≤ val (q + d64 wQuickD) := by
      norm_num at hp1 ⊢; linarith only [hp1]
    have k1 := mul_le_mul_of_nonneg_left m1 ht0.le
    have k2 := mul_le_mul_of_nonneg_left m2 ht0.le
    obtain ⟨V1, V2⟩ := abs_le.1 hV
    exact quickSqueeze gb (fun _ => fma_val ga) (fma_val gb) h
      (by linarith only [k1, ht0]) (by linarith only [k2, ht0])
      (by rw [vA]; linarith only [k1, V2, ht0]) (by rw [vA]; linarith only [k2, V1, ht0])
  · exact hz

private theorem wordAbs_quickM : wordAbs wQuickLoM.toNat = 1 / 16 ∧ wordAbs wQuickHiM.toNat = 8 := by
  change wordAbs 0x3fb0000000000000 = 1 / 16 ∧ wordAbs 0x4020000000000000 = 8
  unfold wordAbs; norm_num

/-- **`expm1` in two stages is correctly rounded**, given a correctly rounded second stage. -/
theorem quickMFn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1D} (hS : Expm1Spec64CR slow.run)
    (slowName name : String) : Expm1Spec64CR (quickMFn T slow slowName name).run := by
  rw [show (quickMFn T slow slowName name).run = quickMF T slow.run from
    funext (quickMFn_run T slow slowName name)]
  obtain ⟨hcr, hhi, hnan, hinf, hninf, h0⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16 ∨ 8 ≤ |val x|) →
      quickMF T slow.run x = slow.run x := fun x hx =>
    quickShell_out (by decide) (by decide) (by decide) wordAbs_quickM.1 wordAbs_quickM.2 _ _ hx
  have hL : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_, fun x hx h => ?_⟩
  · unfold quickMF
    rcases quickShell_ge (lo := wQuickLoM) (by decide) (by decide) (by decide) wordAbs_quickM.1
      wordAbs_quickM.2 (fun x => quickMEndF (quickMTQ T x).1 (quickMTQ T x).2 (slow.run x))
      slow.run x with ⟨-, -, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, t0, t1, hg, hq, hV⟩ := quickMTQ_spec hT hs hx hxa
      exact quickMEnd_spec ft fq t0 t1 hg hq (by rw [sub_add_cancel]; exact hV) (hcr x hx h1024)
    · rw [he]; exact hcr x hx h1024
  · rw [hslow x (fun _ => .inr (le_abs.2 (.inl (by linarith only [h, hL]))))]; exact hhi x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

end Mathri.Expm1
