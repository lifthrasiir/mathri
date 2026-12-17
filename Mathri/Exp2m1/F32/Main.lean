/-
The main path of the binary32 `exp2m1` kernel in any rounding mode `m`: for a finite `x` with
`1/128 ≤ |x|` and `-25 ≤ x < 128`, `Mathri.Exp2m1.mainM` is within `2^-47·|2^x - 1|` of
`2^x - 1` (`mainM_spec`), and exactly `2^x - 1` at an integer `x` up to `53` (`mainM_int`).

The reduction is that of the binary32 `exp2` in any mode (`Mathri.Exp2.e2RedM`); `r = x - k/64` is
exact, a multiple of `2^-30` at most `1/64`. The table is the binary64 `exp2`'s `2^(j/64)`
(`Mathri.Exp2.F64.Data`), checked again here (`tabOK`); the error analysis is `main_real`.
-/
module

public import Mathri.Exp2m1.F32.Poly
public import Mathri.Exp2m1.F32.ErrReal
public import Mathri.Exp2.F64.Table
import Mathri.Exp2.F32.AnyMode.Red
import Mathri.Exp2.F32.Kernel
public import Mathri.F64.Split

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 FloatLib.Floats Mathri.NoFma Mathri.Real
open Mathri.IR (Mode)
open Mathri.Exp2 (tabW e64TabOK e64Tab_spec wSH wBias e2ScaleF tabF)

set_option exponentiation.threshold 2000

/-- The table `2^(j/64)` of the binary64 `exp2`. -/
theorem tabOK : e64TabOK TH TL 64 (19785 / 10000) = true := by decide +kernel

theorem vOne : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  simpa using this

/-- `r = x - k/64` is exact for `1/128 ≤ |x|`: a multiple of `2^-30`, at most `1/64`. -/
theorem red_exact {X : ℝ} (hX : F32.OnGrid X) (h7 : 1 / 128 ≤ |X|) (k : ℤ)
    (hk : |X - k / 64| ≤ 1 / 64) :
    OnGrid (X - k / 64) ∧ IsMul (-30) (X - k / 64) := by
  obtain ⟨M, e, hMe, hM, -⟩ := hX
  have he : -30 ≤ e := by
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-31 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hM' : |(M : ℝ)| < 2 ^ 24 := by rw [← Int.cast_abs]; exact_mod_cast hM
    have : |X| < 1 / 128 := by
      rw [hMe, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      calc |(M : ℝ)| * 2 ^ e ≤ |(M : ℝ)| * 2 ^ (-31 : ℤ) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ < 2 ^ 24 * 2 ^ (-31 : ℤ) := mul_lt_mul_of_pos_right hM' (by positivity)
        _ = 1 / 128 := by norm_num
    linarith only [h7, this]
  have hm1 : IsMul (-30) X := IsMul.mono ⟨M, hMe⟩ he
  have hm2 : IsMul (-30) ((k : ℝ) / 64) :=
    IsMul.mono ⟨k, by rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring⟩ (by norm_num)
  have hm := hm1.sub hm2
  exact ⟨onGrid_isMul (by norm_num) hm hk (by norm_num), hm⟩

/-- The parts of the main path: the reduction `k = 64e + j`, the exact `r`, the table and the scale,
and `q`. -/
theorem main_parts (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h7 : 1 / 128 ≤ |F32.val x|)
    (hlo : -25 ≤ F32.val x) (hhi : F32.val x < 128) :
    ∃ (k e : ℤ) (j : ℕ), j < 64 ∧ k = 64 * e + j ∧ -25 ≤ e ∧ e ≤ 128 ∧
      Fin64 (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH)) (f64w wSH))) ∧
      val (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH)) (f64w wSH))) =
        F32.val x - k / 64 ∧
      |F32.val x - k / 64| ≤ 1 / 64 ∧ (k = ⌊64 * F32.val x⌋ ∨ k = ⌈64 * F32.val x⌉) ∧
      (F32.val x - k / 64 = 0 ∨ 1 / 2 ^ 30 ≤ |F32.val x - k / 64|) ∧
      tabF TH (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m (extM m x) (f64w wSH)))) =
        tabW TH j ∧
      tabF TL (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m (extM m x) (f64w wSH)))) =
        tabW TL j ∧
      Fin64 (e2ScaleF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m (extM m x) (f64w wSH))))) ∧
      val (e2ScaleF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m (extM m x) (f64w wSH))))) =
        2 ^ e := by
  obtain ⟨k, hk1, hk2, hrf, -, -, hbits, hkfc, hkX, hrv⟩ :=
    Mathri.Exp2.e2RedM m hx (by linarith only [hlo]) hhi
  obtain ⟨hg, hmul⟩ := red_exact (F32.onGrid_val hx) h7 k hkX
  rw [roundAtM_of_onGrid m hg] at hrv
  have hw : ExecFloat.Binary.toNatBits (add64M m (extM m x) (f64w wSH)) < 2 ^ 64 :=
    (ExecFloat.Binary.toModel _).toNatBits_lt_two_pow
  obtain ⟨e, hke, he1, he2, hsc, hj⟩ := Mathri.Exp2.e2_bits _ hw k (by omega) (by omega) hbits
  -- the range of `k`
  have hkr : -1600 ≤ k := by
    rcases hkfc with h | h
    · rw [h]; exact Int.le_floor.2 (by push_cast; linarith only [hlo])
    · rw [h]; exact Int.le_ceil_iff.2 (by push_cast; linarith only [hlo])
  set j := ExecFloat.Binary.toNatBits (add64M m (extM m x) (f64w wSH)) % 64 with hjd
  have hj64 : j < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hTH, hTL, -⟩ := e64Tab_spec (by norm_num) tabOK
  obtain ⟨hscf, hscv⟩ := Mathri.Exp2.e2Scale_spec e he1 he2
  refine ⟨k, e, j, hj64, hke, by omega, by omega, hrf, hrv, hkX, hkfc, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hmul.ge with h | h
    · exact Or.inl h
    · exact Or.inr (le_of_eq_of_le (by norm_num) h)
  · unfold tabF tabW; rw [hTH, hj]
  · unfold tabF tabW; rw [hTL, hj]
  · unfold e2ScaleF; rw [hsc]; exact hscf
  · unfold e2ScaleF; rw [hsc]; exact hscv

private theorem rnd_bnd {v z B : ℝ} (h : |v - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B) :
    |v| ≤ 2 * B + 1 := by
  have := abs_sub_abs_le_abs_sub v z
  have h1 : 2 * u * |z| ≤ B := by
    have : 2 * u ≤ 1 := by norm_num
    nlinarith [abs_nonneg z]
  have h2 : 2 * η ≤ 1 := by norm_num
  linarith only [h, hz, this, h1, h2]

private theorem e1074 {v z : ℝ} (h : |v - z| ≤ 2 * u * |z| + 2 * η) :
    |v - z| ≤ 1 / 2 ^ 52 * |z| + 1 / 2 ^ 1074 := by
  have h1 : 2 * u = 1 / 2 ^ 52 := by norm_num
  have h2 : 2 * η = 1 / 2 ^ 1074 := by norm_num
  rw [h1, h2] at h; exact h

private theorem le1023 {B : ℝ} (h : B ≤ 2 ^ 200) : B ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

set_option maxHeartbeats 2000000 in
/-- **The main path in any mode**: for a finite `x` with `1/128 ≤ |x|` and `-25 ≤ x < 128`, within
`2^-47·|2^x - 1|` of `2^x - 1`. -/
theorem mainM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h7 : 1 / 128 ≤ |F32.val x|)
    (hlo : -25 ≤ F32.val x) (hhi : F32.val x < 128) :
    Fin64 (mainM m (extM m x)) ∧
      |val (mainM m (extM m x)) - ((2 : ℝ) ^ F32.val x - 1)| ≤
        1 / 2 ^ 47 * |(2 : ℝ) ^ F32.val x - 1| := by
  obtain ⟨k, e, j, hj, hke, he1, he2, hrf, hrv, hkX, -, hr0, hTH, hTL, hscf, hscv⟩ :=
    main_parts m hx h7 hlo hhi
  obtain ⟨-, -, hT⟩ := e64Tab_spec (by norm_num) tabOK
  obtain ⟨fh, fl, h1, h2, hl, hhl⟩ := hT j hj
  set X := F32.val x with hXd
  set sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m (extM m x) (f64w wSH)))
  set r := sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH)) (f64w wSH)) with hrd
  set h := val (tabW TH j) with hhd
  set l := val (tabW TL j) with hld
  have hmain : mainM m (extM m x) = coreM m sb r := rfl
  rw [hmain]
  unfold coreM
  simp only [hTH, hTL]
  have h2e : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have h2e1 : (2 : ℝ) ^ e ≤ 2 ^ (128 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he2
  have h2e0 : (2 : ℝ) ^ (-25 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he1
  have hh2 : h ≤ 2 := by
    have : ((19785 / 10000 : ℚ) : ℝ) ≤ 2 := by norm_num
    linarith only [h2]
  -- th, exact
  have hthb : |val (tabW TH j) * val (e2ScaleF sb)| ≤ 2 ^ 129 := by
    rw [hscv, abs_mul, abs_of_pos h2e, abs_of_pos (by linarith only [h1])]
    calc h * 2 ^ e ≤ 2 * 2 ^ (128 : ℤ) := mul_le_mul hh2 h2e1 h2e.le (by norm_num)
      _ = 2 ^ 129 := by norm_num
  have hh1 : 1 ≤ |h| := by rw [abs_of_pos (by linarith only [h1])]; exact h1
  have hgr : OnGrid (val (tabW TH j) * val (e2ScaleF sb)) := by
    rw [hscv]; exact Mathri.Exp2.onGrid_mul_pow (onGrid_val fh) hh1 (by omega)
  obtain ⟨fth, vth⟩ := mulM_exact m fh hscf (le1023 (hthb.trans (by norm_num))) hgr
  rw [hscv] at vth
  set th := ExecFloat.Binary.mul (tabW TH j) (e2ScaleF sb) m with hthd
  -- tl
  have htlb : |val (tabW TL j) * val (e2ScaleF sb)| ≤ 2 ^ 129 := by
    rw [hscv, abs_mul, abs_of_pos h2e]
    have : |l| ≤ 2 := by
      have : h / 2 ^ 53 ≤ 2 := by linarith only [hh2]
      linarith only [hl, this]
    calc |l| * 2 ^ e ≤ 2 * 2 ^ (128 : ℤ) := mul_le_mul this h2e1 h2e.le (by norm_num)
      _ = 2 ^ 129 := by norm_num
  obtain ⟨ftl, etl⟩ := mulM_err m fl hscf (le1023 (htlb.trans (by norm_num)))
  rw [hscv] at etl
  set tl := ExecFloat.Binary.mul (tabW TL j) (e2ScaleF sb) m with htld
  -- the table, scaled
  have hη : 1 / 2 ^ 1074 ≤ (2 : ℝ) ^ e / 2 ^ 1000 := by
    have : (1 : ℝ) / 2 ^ 1074 ≤ 2 ^ (-25 : ℤ) / 2 ^ 1000 := by norm_num
    exact this.trans (div_le_div_of_nonneg_right h2e0 (by positivity))
  obtain ⟨hTab, htl⟩ := tab_real h2e h1 hl hhl (e1074 etl) hη
  have hG : (2 : ℝ) ^ ((j : ℝ) / ((64 : ℕ) : ℝ)) * 2 ^ e = (2 : ℝ) ^ ((k : ℝ) / 64) := by
    rw [← two_rpow_int, ← two_rpow_add, hke]; congr 1; push_cast; ring
  rw [hG, ← vth] at hTab
  rw [← vth] at htl
  -- q
  have hra : |val r| ≤ 1 / 64 := by rw [hrv]; exact hkX
  obtain ⟨fq, eq⟩ := qM_spec m hrf hra (by rw [hrv]; exact hr0)
  have hQ : |(2 : ℝ) ^ val r - 1| ≤ 71 / 100 * |val r| := abs_two_rpow_sub_one_le hra
  have hq1 : |val (qM m r)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (qM m r)) ((2 : ℝ) ^ val r - 1)
    have k1 : 2 / 2 ^ 52 * |val r| ≤ 1 / 64 := by
      have := mul_le_mul_of_nonneg_left hra (show (0 : ℝ) ≤ 2 / 2 ^ 52 by norm_num)
      linarith [show (2 : ℝ) / 2 ^ 52 * (1 / 64) ≤ 1 / 64 by norm_num]
    have k2 : 71 / 100 * |val r| ≤ 1 / 64 := by linarith only [hra]
    linarith only [eq, hQ, this, k2]
  -- the last operations
  have hthv : |val th| ≤ 2 ^ 129 := by rw [vth, ← hscv]; exact hthb
  have hthl : |val th - val (f64w wOne64)| ≤ 2 ^ 130 := by
    rw [vOne.2]; refine (abs_sub _ _).trans ?_; rw [abs_one]; linarith only [hthv]
  obtain ⟨fhi, ehi⟩ := subM_err m fth vOne.1 (le1023 (hthl.trans (by norm_num)))
  have hpb : |val th * val (qM m r)| ≤ 2 ^ 129 := by
    rw [abs_mul]; nlinarith [abs_nonneg (val th), abs_nonneg (val (qM m r))]
  obtain ⟨fp, ep⟩ := mulM_err m fth fq (le1023 (hpb.trans (by norm_num)))
  have hpv := rnd_bnd ep hpb
  have htlv : |val tl| ≤ 2 ^ 129 := by
    have : val th / 2 ^ 52 ≤ 2 ^ 129 := by
      have := le_abs_self (val th); linarith [show (2 : ℝ) ^ 129 / 2 ^ 52 ≤ 2 ^ 129 by norm_num]
    linarith only [htl, this]
  have hlob : |val (ExecFloat.Binary.mul th (qM m r) m) + val tl| ≤ 2 ^ 131 :=
    (abs_add_le _ _).trans (by linarith only [hpv, htlv])
  obtain ⟨flo, elo⟩ := addM_err m fp ftl (le1023 (hlob.trans (by norm_num)))
  have hhiv := rnd_bnd ehi hthl
  have hlov := rnd_bnd elo hlob
  have hyb : |val (ExecFloat.Binary.sub th (f64w wOne64) m) +
      val (ExecFloat.Binary.add (ExecFloat.Binary.mul th (qM m r) m) tl m)| ≤ 2 ^ 134 :=
    (abs_add_le _ _).trans (by linarith only [hhiv, hlov])
  obtain ⟨fy, ey⟩ := addM_err m fhi flo (le1023 (hyb.trans (by norm_num)))
  refine ⟨fy, ?_⟩
  rw [vOne.2] at ehi
  have hth0 : 0 < val th := by rw [vth]; exact mul_pos (by linarith only [h1]) h2e
  exact main_real h7 (by linarith only [hlo]) (show X = (k : ℝ) / 64 + val r by rw [hrv]; ring) hra rfl
    hTab htl hth0 eq (e1074 ehi) (e1074 ep) (e1074 elo) (e1074 ey)

/-- `2^N - 1` is a binary64 value for `-25 ≤ N ≤ 53`. -/
theorem onGrid_pow_sub_one {N : ℤ} (h1 : -25 ≤ N) (h2 : N ≤ 53) : OnGrid ((2 : ℝ) ^ N - 1) := by
  rcases le_or_gt 0 N with h0 | h0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n ≤ 53 := by omega
    have e : (2 : ℝ) ^ (n : ℤ) - 1 = ((2 ^ n - 1 : ℤ) : ℝ) := by push_cast; rw [zpow_natCast]
    rw [e]
    refine onGrid_int _ ?_
    have : (2 : ℤ) ^ n ≤ 2 ^ 53 := pow_le_pow_right₀ (by norm_num) hn
    have : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [abs_lt]; constructor <;> omega
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, N = -(n : ℤ) := ⟨(-N).toNat, by omega⟩
    subst hn
    have hn : n ≤ 25 := by omega
    have e : (2 : ℝ) ^ (-(n : ℤ)) - 1 = ((1 - 2 ^ n : ℤ) : ℝ) * 2 ^ (-(n : ℤ)) := by
      push_cast; rw [zpow_neg, zpow_natCast]; field_simp
    rw [e]
    refine onGrid_of_int _ _ ?_ (by omega)
    have : (2 : ℤ) ^ n ≤ 2 ^ 25 := pow_le_pow_right₀ (by norm_num) hn
    have : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [abs_lt]; constructor <;> omega

end Mathri.Exp2m1
