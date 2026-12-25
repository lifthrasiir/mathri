/-
Fast division-free kernel and FP-only wrapper for the correctly rounded binary64 `hypot`
(`Mathri.Hypot.F64.crFastFn`), with FMA or without (`nf`):

    ax = |x|, ay = |y|;  X = max(ax, ay), Y = min(ax, ay)
    if X < 2^400 ∧ 2^-400 < Y:
      P = X², Q = Y², r = P + Q, e = (Q - (r - P)) + (dx² + dy²)
      th = √r, y0 = rsqrt512(r) ≈ 1/(2√r)        (512-entry table, relative error ≤ 1/1000)
      tl = (e - RN(th² - r))·y0,  eps = th·2^-61
      lo = th + (tl - eps),  hi = th + (tl + eps)
      if lo < hi then hypot_cr_slow(x, y) else lo
    else hypot_cr_slow(x, y)

On `2^-400 < Y ≤ X < 2^400`, `lo ≤ h ≤ hi` (`rootFast_spec`), so `lo = hi` gives `RN(h)` by
`pick_eq`; otherwise the cold `hypot_cr_slow` runs the full `crFn`.
-/
module

public import Mathri.Hypot.F64.CR.FastTab
public import Mathri.Hypot.F64.CR.Fn
import Mathri.Hypot.F64.CR.FastTabSpec
import Mathri.Hypot.F64.CR.FastReal
import Mathri.Hypot.F64.CR.Pick
import Mathri.Hypot.F64.EvalStep
import Mathri.F64.Scale
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-! ## Constants -/

/-- `2^400`. -/
def w2p400 : Nat := 0x58F0000000000000

/-- `2^-400`. -/
def w2m400 : Nat := 0x26F0000000000000

/-- `2^-61`, the fast-path half-width factor. -/
def wEpsF : Nat := 0x3C20000000000000

theorem w2p400_spec : Fin64 (ExecFloat.Binary.ofNatBits w2p400 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits w2p400 : Binary64) = 2 ^ (400 : ℤ) := by
  have h := of_decodes (w := w2p400) (q := 2 ^ 400) (by decide +kernel)
  exact ⟨h.1, by rw [h.2]; push_cast; norm_num⟩

theorem w2m400_spec : Fin64 (ExecFloat.Binary.ofNatBits w2m400 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits w2m400 : Binary64) = 2 ^ (-400 : ℤ) := by
  have h := of_decodes (w := w2m400) (q := 1 / 2 ^ 400) (by decide +kernel)
  exact ⟨h.1, by rw [h.2]; push_cast; rw [zpow_neg]; norm_num⟩

theorem wEpsF_spec : Fin64 (ExecFloat.Binary.ofNatBits wEpsF : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wEpsF : Binary64) = 2 ^ (-61 : ℤ) := by
  have h := of_decodes (w := wEpsF) (q := 1 / 2 ^ 61) (by decide +kernel)
  exact ⟨h.1, by rw [h.2]; push_cast; rw [zpow_neg]; norm_num⟩

/-! ## Fast root step without division -/

/-- `tl = (e - RN(th² - r)) · rsqrt512(r)`. -/
def rTlFast (nf : Bool) (X Y : Binary64) : Binary64 :=
  (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) * rsqrt512 (sqR X Y)

/-- `eps = th · 2^-61`. -/
def rEpsFast (X Y : Binary64) : Binary64 :=
  rTh X Y * ExecFloat.Binary.ofNatBits wEpsF

/-- Lower and upper ends of the division-free fast step. -/
def rLoFast (nf : Bool) (X Y : Binary64) : Binary64 :=
  rTh X Y + (rTlFast nf X Y - rEpsFast X Y)

def rHiFast (nf : Bool) (X Y : Binary64) : Binary64 :=
  rTh X Y + (rTlFast nf X Y + rEpsFast X Y)

/-- The ranges of `S = A² + B²` and its root. -/
private theorem h_ranges {A B S h : ℝ} (hY : 2 ^ (-480 : ℤ) ≤ B) (hYX : B ≤ A) (hX : A ≤ 2 ^ (424 : ℤ))
    (hS : S = A ^ 2 + B ^ 2) (hh : h = Real.sqrt S) :
    S ≤ 2 ^ (849 : ℤ) ∧ (2 : ℝ) ^ (-959 : ℤ) ≤ S ∧ 0 < h ∧ h ^ 2 = S ∧ h ≤ 2 ^ (425 : ℤ) ∧
      (2 : ℝ) ^ (-480 : ℤ) ≤ h ∧ η ≤ h / 2 ^ 200 ∧ η ≤ S / 2 ^ 110 := by
  have hp := two_zpow_pos (-480 : ℤ)
  have hY0 : 0 ≤ B := hp.le.trans hY
  have hS1 : S ≤ 2 ^ (849 : ℤ) := by
    have : A ^ 2 ≤ (2 : ℝ) ^ (848 : ℤ) := by
      rw [show (848 : ℤ) = 424 + 424 by norm_num, zpow_add₀ (by norm_num), sq]
      exact mul_le_mul hX hX (hY0.trans hYX) (two_zpow_pos _).le
    have hYX2 : B ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hY0 hYX 2
    calc S = A ^ 2 + B ^ 2 := hS
      _ ≤ 2 ^ (848 : ℤ) + 2 ^ (848 : ℤ) := add_le_add this (hYX2.trans this)
      _ = 2 ^ (849 : ℤ) := by rw [show (849 : ℤ) = 848 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have hS0 : (2 : ℝ) ^ (-959 : ℤ) ≤ S := by
    have : (2 : ℝ) ^ (-960 : ℤ) = 2 ^ (-480 : ℤ) * 2 ^ (-480 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have h1 := mul_le_mul hY hY hp.le hY0
    have h2 := mul_le_mul (hY.trans hYX) (hY.trans hYX) hp.le (hY0.trans hYX)
    rw [← sq] at h1
    rw [← sq] at h2
    have h3 : (2 : ℝ) ^ (-959 : ℤ) = 2 ^ (-960 : ℤ) + 2 ^ (-960 : ℤ) := by
      rw [show (-959 : ℤ) = -960 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    linarith only [h1, h2, h3, this, hS]
  have hSp : 0 < S := lt_of_lt_of_le (two_zpow_pos _) hS0
  have hh0 : 0 < h := hh ▸ Real.sqrt_pos.2 hSp
  have hhS : h ^ 2 = S := hh ▸ Real.sq_sqrt hSp.le
  have hh1 : h ≤ 2 ^ (425 : ℤ) := by
    rw [hh, show (2 : ℝ) ^ (425 : ℤ) = Real.sqrt (2 ^ (850 : ℤ)) by
      rw [show (850 : ℤ) = 425 * 2 by norm_num, zpow_mul, zpow_two,
        Real.sqrt_mul_self (two_zpow_pos _).le]]
    exact Real.sqrt_le_sqrt (hS1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hh2 : (2 : ℝ) ^ (-480 : ℤ) ≤ h := by
    rw [hh, show (2 : ℝ) ^ (-480 : ℤ) = Real.sqrt (2 ^ (-960 : ℤ)) by
      rw [show (-960 : ℤ) = -480 * 2 by norm_num, zpow_mul, zpow_two,
        Real.sqrt_mul_self (two_zpow_pos _).le]]
    exact Real.sqrt_le_sqrt ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hS0)
  have hηh : η ≤ h / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hh2 (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hηS : η ≤ S / 2 ^ 110 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hS0 (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 110 = 2 ^ (110 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact ⟨hS1, hS0, hh0, hhS, hh1, hh2, hηh, hηS⟩

/-- The range of the rounded sum `r`. -/
private theorem r_range {S r : ℝ} (hS1 : S ≤ 2 ^ (849 : ℤ)) (hS0 : (2 : ℝ) ^ (-959 : ℤ) ≤ S)
    (br : |r - S| ≤ 21 / 10 / 2 ^ 53 * S) : (2 : ℝ) ^ (-960 : ℤ) ≤ r ∧ r ≤ 2 ^ (850 : ℤ) := by
  have hSp : 0 < S := (two_zpow_pos _).trans_le hS0
  have br' := abs_le.1 br
  have hr_lo : (2 : ℝ) ^ (-960 : ℤ) ≤ r := by
    have h2 : (2 : ℝ) ^ (-959 : ℤ) = 2 * 2 ^ (-960 : ℤ) := by
      rw [show (-959 : ℤ) = -960 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    linarith only [br'.1, hS0, h2, hSp, two_zpow_pos (-960 : ℤ)]
  have hr_hi : r ≤ 2 ^ (850 : ℤ) := by
    have h2 : (2 : ℝ) ^ (850 : ℤ) = 2 * 2 ^ (849 : ℤ) := by
      rw [show (850 : ℤ) = 849 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    have h1 : 21 / 10 / 2 ^ 53 * S ≤ S := by linarith only [hSp]
    rw [h2]
    generalize (2 : ℝ) ^ (849 : ℤ) = T at hS1 ⊢
    linarith only [br'.2, h1, hS1]
  exact ⟨hr_lo, hr_hi⟩

/-- Nothing near `h` overflows. -/
private theorem h_big {h v : ℝ} (hh1 : h ≤ 2 ^ (425 : ℤ)) (hv : |v| ≤ 32 * h) :
    |v| ≤ 2 ^ (1023 : ℤ) := by
  have hC1 : (2 : ℝ) ^ (425 : ℤ) * 32 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 425 + 598 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by
      rw [show (32 : ℝ) = 2 ^ (5 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (two_zpow_pos _).le
  generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC1 ⊢
  generalize (2 : ℝ) ^ (425 : ℤ) = Q at hh1 hC1
  linarith only [hv, hh1, hC1]

/-- `th = √r`. -/
private theorem th_spec {X Y : Binary64} {S h : ℝ} (fr : Fin64 (sqR X Y)) (hh0 : 0 < h) (hhS : h ^ 2 = S)
    (hηh : η ≤ h / 2 ^ 200) (br : |val (sqR X Y) - S| ≤ 21 / 10 / 2 ^ 53 * S) (hr0 : 0 ≤ val (sqR X Y)) :
    Fin64 (rTh X Y) ∧
      |val (rTh X Y) - Real.sqrt (val (sqR X Y))| ≤ 1 / 2 ^ 53 * Real.sqrt (val (sqR X Y)) + η ∧
      h / 2 ≤ Real.sqrt (val (sqR X Y)) ∧ val (rTh X Y) ≤ 2 * h ∧ h / 2 ≤ val (rTh X Y) ∧
      |val (rTh X Y) - h| ≤ h / 2 ^ 50 := by
  have va : val (rTh X Y) = Model.roundAt fmt (Real.sqrt (val (sqR X Y))) := sqrt_val fr hr0
  have ra := round_err (Real.sqrt (val (sqR X Y)))
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  rw [← va, abs_of_nonneg (Real.sqrt_nonneg _), hu] at ra
  have hsh' := abs_le.1 (sqrt_close hh0 hhS (Real.sqrt_nonneg _) (Real.sq_sqrt hr0) br)
  have fa : Fin64 (rTh X Y) := sqrt_fin fr hr0
  generalize Real.sqrt (val (sqR X Y)) = s at *
  generalize val (rTh X Y) = a at *
  have ra' := abs_le.1 ra
  refine ⟨fa, ra, by linarith only [hsh'.1, hh0], by linarith only [ra'.2, hsh'.2, hηh, hh0],
    by linarith only [ra'.1, hsh'.1, hsh'.2, hηh, hh0], ?_⟩
  rw [abs_le]; constructor <;> linarith only [ra'.1, ra'.2, hsh'.1, hsh'.2, hηh, hh0]

/-- The magnitudes of `ρ` and `d`, as reals. -/
private theorem rho_b {S h r a ρ : ℝ} (hh0 : 0 < h) (hhS : h ^ 2 = S) (hηS : η ≤ S / 2 ^ 110)
    (br : |r - S| ≤ 21 / 10 / 2 ^ 53 * S) (ha1 : a ≤ 2 * h) (ha0 : h / 2 ≤ a)
    (rρ : |ρ - (a ^ 2 - r)| ≤ 1 / 2 ^ 53 * |a ^ 2 - r| + η) : |ρ| ≤ 5 * S := by
  have hSp : 0 < S := by rw [← hhS]; positivity
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have haa : a * a ≤ 4 * S := by
    have := mul_le_mul ha1 ha1 (by linarith only [ha0, hh0]) (by linarith only [hh0])
    rw [← hhS]; linarith only [this]
  have br' := abs_le.1 br
  have hρ0 : |a ^ 2 - r| ≤ 4 * S := by
    rw [abs_le, sq]; constructor <;> linarith only [haa, br'.1, br'.2, hSp, mul_self_nonneg a]
  have rρ' := abs_le.1 rρ
  have hρ0' := abs_le.1 hρ0
  rw [abs_le]; constructor <;> linarith only [rρ'.1, rρ'.2, hρ0, hρ0'.1, hρ0'.2, hηS, hSp, hη0]

private theorem d_b {S e ρ d : ℝ} (hηS : η ≤ S / 2 ^ 110) (be : |e| ≤ S / 2 ^ 51)
    (hρb : |ρ| ≤ 5 * S) (rd : |d - (e - ρ)| ≤ 1 / 2 ^ 53 * |e - ρ| + η) :
    |e - ρ| ≤ 6 * S ∧ |d| ≤ 7 * S := by
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have be' := abs_le.1 be
  have hρb' := abs_le.1 hρb
  have rd' := abs_le.1 rd
  have this : |e - ρ| ≤ 6 * S := by
    rw [abs_le]; constructor <;> linarith only [be'.1, be'.2, hρb'.1, hρb'.2]
  have this' := abs_le.1 this
  refine ⟨this, ?_⟩
  rw [abs_le]; constructor <;> linarith only [rd'.1, rd'.2, this, this'.1, this'.2, hηS, hη0]

/-- `d = RN(e - ρ)`. -/
private theorem d_spec (nf : Bool) {X Y : Binary64} {S h : ℝ} (fr : Fin64 (sqR X Y)) (fe : Fin64 (sqE nf X Y))
    (hh0 : 0 < h) (hhS : h ^ 2 = S) (hh1 : h ≤ 2 ^ (425 : ℤ)) (hh2 : 2 ^ (-480 : ℤ) ≤ h)
    (hS1 : S ≤ 2 ^ (849 : ℤ)) (hηS : η ≤ S / 2 ^ 110)
    (br : |val (sqR X Y) - S| ≤ 21 / 10 / 2 ^ 53 * S) (be : |val (sqE nf X Y)| ≤ S / 2 ^ 51)
    (fa : Fin64 (rTh X Y)) (ha1 : val (rTh X Y) ≤ 2 * h) (ha0 : h / 2 ≤ val (rTh X Y))
    (hah : |val (rTh X Y) - h| ≤ h / 2 ^ 50) :
    ∃ ρ : ℝ, Fin64 (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) ∧
      |ρ - (val (rTh X Y) ^ 2 - val (sqR X Y))| ≤ 1 / 2 ^ 53 * |val (rTh X Y) ^ 2 - val (sqR X Y)| + η ∧
      |val (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) - (val (sqE nf X Y) - ρ)| ≤
        1 / 2 ^ 53 * |val (sqE nf X Y) - ρ| + η ∧
      |val (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y))| ≤ 7 * S := by
  have hSp : 0 < S := by rw [← hhS]; positivity
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  obtain ⟨fρ, vρ⟩ := rho_spec nf fa fr hhS hh1 hh2 (br.trans (by linarith only [hSp])) hah
  have rρ := round_err (val (rTh X Y) ^ 2 - val (sqR X Y))
  rw [← vρ, hu] at rρ
  have hρb := rho_b hh0 hhS hηS br ha1 ha0 rρ
  have hC2 : (2 : ℝ) ^ (849 : ℤ) * 16 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 849 + 174 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by
      rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (two_zpow_pos _).le
  have hbig : ∀ {v : ℝ}, |v| ≤ 6 * S → |v| ≤ 2 ^ (1023 : ℤ) := fun {v} hv => by
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC2 ⊢
    generalize (2 : ℝ) ^ (849 : ℤ) = T at hS1 hC2
    linarith only [hv, hS1, hC2, hSp]
  have fd : Fin64 (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) := sub_fin fe fρ (hbig (by
    have b := abs_sub (val (sqE nf X Y)) (val (rhoF nf (rTh X Y) (sqR X Y)))
    linarith only [b, be, hρb, hSp]))
  have rd := round_err (val (sqE nf X Y) - val (rhoF nf (rTh X Y) (sqR X Y)))
  rw [← sub_val fd, hu] at rd
  exact ⟨_, fd, rρ, rd, (d_b hηS be hρb rd).2⟩

private theorem y0_b {s h y0 : ℝ} (hh0 : 0 < h) (hsp : h / 2 ≤ s)
    (hy0 : |y0 - 1 / (2 * s)| ≤ 1 / 1000 * (1 / (2 * s))) : |y0| ≤ 2 / h := by
  have hs0' : 0 < s := by linarith only [hsp, hh0]
  have hy0' : -(1 / 1000 * (1 / (2 * s))) ≤ y0 - 1 / (2 * s) ∧
      y0 - 1 / (2 * s) ≤ 1 / 1000 * (1 / (2 * s)) := abs_le.1 hy0
  have h1 : 1 / (2 * s) ≤ 1 / h := by
    rw [div_le_div_iff₀ (by positivity) hh0]; linarith only [hsp]
  have h2 : 0 < 1 / (2 * s) := by positivity
  rw [show (2 : ℝ) / h = 2 * (1 / h) by ring, abs_le]
  constructor <;> linarith only [hy0'.1, hy0'.2, h1, h2, show 0 < 1 / h by positivity]

/-- `t = RN(d·y0)`. -/
private theorem tl_spec (nf : Bool) {X Y : Binary64} {S h : ℝ} (hh0 : 0 < h) (hhS : h ^ 2 = S)
    (hh1 : h ≤ 2 ^ (425 : ℤ)) (hηh : η ≤ h / 2 ^ 200)
    (fd : Fin64 (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y))) (fy0 : Fin64 (rsqrt512 (sqR X Y)))
    (hdb : |val (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y))| ≤ 7 * S)
    (hy0b : |val (rsqrt512 (sqR X Y))| ≤ 2 / h) :
    Fin64 (rTlFast nf X Y) ∧
      |val (rTlFast nf X Y) -
          val (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) * val (rsqrt512 (sqR X Y))| ≤
        1 / 2 ^ 53 * |val (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) * val (rsqrt512 (sqR X Y))| + η ∧
      |val (rTlFast nf X Y)| ≤ 15 * h := by
  have hSp : 0 < S := by rw [← hhS]; positivity
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hdy0 : |val (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) * val (rsqrt512 (sqR X Y))| ≤ 14 * h := by
    rw [abs_mul]
    have := mul_le_mul hdb hy0b (abs_nonneg _) (by positivity)
    have hSh : 7 * S * (2 / h) = 14 * h := by rw [← hhS, sq]; field_simp; ring
    linarith only [this, hSh]
  have ft : Fin64 (rTlFast nf X Y) := mul_fin fd fy0 (h_big hh1 (by linarith only [hdy0, hh0]))
  have rt := round_err (val (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) * val (rsqrt512 (sqR X Y)))
  rw [← mul_val ft, hu] at rt
  change |val (rTlFast nf X Y) - _| ≤ _ at rt
  refine ⟨ft, rt, ?_⟩
  have rt' := abs_le.1 rt
  have hdy0' := abs_le.1 hdy0
  rw [abs_le]; constructor <;> linarith only [rt'.1, rt'.2, hdy0, hdy0'.1, hdy0'.2, hηh, hh0]

/-- `ε = th·2^-61`, exact. -/
private theorem eps_spec {X Y : Binary64} {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 2 ^ (425 : ℤ))
    (hh2 : 2 ^ (-480 : ℤ) ≤ h) (fa : Fin64 (rTh X Y)) (ha1 : val (rTh X Y) ≤ 2 * h)
    (ha0 : h / 2 ≤ val (rTh X Y)) :
    Fin64 (rEpsFast X Y) ∧ val (rEpsFast X Y) = val (rTh X Y) / 2 ^ 61 := by
  obtain ⟨fq, vq⟩ := wEpsF_spec
  have ga := onGrid_val fa
  obtain ⟨a, haa⟩ : ∃ a, a = val (rTh X Y) := ⟨_, rfl⟩
  rw [← haa] at ha1 ha0 ga ⊢
  have hq0 := two_zpow_pos (-61 : ℤ)
  have hq1 : (2 : ℝ) ^ (-61 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have ha2 : (2 : ℝ) ^ (-480 : ℤ) / 2 ≤ a := by linarith only [hh2, ha0]
  have hn1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-480 : ℤ) / 2 := by
    rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hn' : (2 : ℝ) ^ (-1022 : ℤ) ≤ a * 2 ^ (-61 : ℤ) := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-480 : ℤ) / 2 * 2 ^ (-61 : ℤ) := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (mul_le_mul_of_nonneg_right ha2 hq0.le)
  have fε : Fin64 (rEpsFast X Y) := mul_fin fa fq (h_big hh1 (by
    rw [vq, ← haa, abs_of_nonneg (mul_nonneg (by linarith only [ha0, hh0]) hq0.le)]
    have := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ a by linarith only [ha0, hh0])
    linarith only [this, ha1, hh0]))
  refine ⟨fε, ?_⟩
  rw [rEpsFast, mul_val fε, vq, ← haa,
    roundAt_mul_two_zpow (-61) (by rw [abs_of_pos (by linarith only [ha0, hh0])]; exact hn1.trans ha2)
      (by rw [abs_of_pos (mul_pos (by linarith only [ha0, hh0]) hq0)]; exact hn'),
    roundAt_of_onGrid ga, zpow_neg]
  norm_num [div_eq_mul_inv]

/-- A sum `RN(t ± ε)` beside `th` is far from overflow. -/
private theorem end_b {h a w v : ℝ} (hηh : η ≤ h / 2 ^ 200) (ha0 : 0 ≤ a) (ha1 : a ≤ 2 * h)
    (hw : |w| ≤ 16 * h) (rv : |v - w| ≤ 1 / 2 ^ 53 * |w| + η) : |a + v| ≤ 32 * h := by
  have rv' := abs_le.1 rv
  have hw' := abs_le.1 hw
  rw [abs_le]; constructor <;> linarith only [rv'.1, rv'.2, hw, hw'.1, hw'.2, ha0, ha1, hηh]

/-- **Fast root step**: `rLoFast` and `rHiFast` enclose `h = √(X² + Y²)`, and `th + tlFast` is within
`2.4·2^-63·h` of `h`. -/
theorem rootFast_spec (nf : Bool) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y)
    (hY : 2 ^ (-480 : ℤ) ≤ val Y) (hYX : val Y ≤ val X) (hX : val X ≤ 2 ^ (424 : ℤ)) :
    Fin64 (rTh X Y) ∧ Fin64 (rTlFast nf X Y) ∧ Fin64 (rLoFast nf X Y) ∧ Fin64 (rHiFast nf X Y) ∧
      |val (rTh X Y) + val (rTlFast nf X Y) - Real.sqrt (val X ^ 2 + val Y ^ 2)| ≤
        25 / 10 / 2 ^ 63 * Real.sqrt (val X ^ 2 + val Y ^ 2) ∧
      |val (rTh X Y) - Real.sqrt (val X ^ 2 + val Y ^ 2)| ≤
        207 / 100 / 2 ^ 53 * Real.sqrt (val X ^ 2 + val Y ^ 2) ∧
      ∃ lr hr : ℝ, val (rLoFast nf X Y) = Model.roundAt fmt lr ∧
        val (rHiFast nf X Y) = Model.roundAt fmt hr ∧
        lr ≤ Real.sqrt (val X ^ 2 + val Y ^ 2) ∧ Real.sqrt (val X ^ 2 + val Y ^ 2) ≤ hr := by
  obtain ⟨fr, fe, br, bre, be⟩ := sq_spec nf fX fY hY hYX hX
  obtain ⟨S, hS⟩ : ∃ S, S = val X ^ 2 + val Y ^ 2 := ⟨_, rfl⟩
  rw [← hS] at br bre be ⊢
  obtain ⟨h, hh⟩ : ∃ h, h = Real.sqrt S := ⟨_, rfl⟩
  rw [← hh]
  obtain ⟨hS1, hS0, hh0, hhS, hh1, hh2, hηh, hηS⟩ := h_ranges hY hYX hX hS hh
  clear hS hh hY hYX hX fX fY
  obtain ⟨hr_lo, hr_hi⟩ := r_range hS1 hS0 br
  have hr0 : 0 ≤ val (sqR X Y) := (two_zpow_pos _).le.trans hr_lo
  obtain ⟨fa, ra, hsp, ha1, ha0, hah⟩ := th_spec fr hh0 hhS hηh br hr0
  obtain ⟨ρ, fd, rρ, rd, hdb⟩ := d_spec nf fr fe hh0 hhS hh1 hh2 hS1 hηS br be fa ha1 ha0 hah
  obtain ⟨fy0, hy0⟩ := rsqrt512_spec fr hr_lo hr_hi
  obtain ⟨ft, rt, htb0⟩ := tl_spec nf hh0 hhS hh1 hηh fd fy0 hdb (y0_b hh0 hsp hy0)
  obtain ⟨fε, vε⟩ := eps_spec hh0 hh1 hh2 fa ha1 ha0
  have ha00 : 0 ≤ val (rTh X Y) := by linarith only [ha0, hh0]
  have hεb : |val (rEpsFast X Y)| ≤ h := by
    rw [vε, abs_of_nonneg (by positivity)]; linarith only [ha0, ha1, hh0]
  have bm : |val (rTlFast nf X Y) - val (rEpsFast X Y)| ≤ 16 * h :=
    (abs_sub _ _).trans (by linarith only [htb0, hεb])
  have bp : |val (rTlFast nf X Y) + val (rEpsFast X Y)| ≤ 16 * h :=
    (abs_add_le _ _).trans (by linarith only [htb0, hεb])
  have fm : Fin64 (rTlFast nf X Y - rEpsFast X Y) :=
    sub_fin ft fε (h_big hh1 (bm.trans (by linarith only [hh0])))
  have fp : Fin64 (rTlFast nf X Y + rEpsFast X Y) :=
    add_fin ft fε (h_big hh1 (bp.trans (by linarith only [hh0])))
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have rm := round_err (val (rTlFast nf X Y) - val (rEpsFast X Y))
  have rp := round_err (val (rTlFast nf X Y) + val (rEpsFast X Y))
  rw [← sub_val fm, hu] at rm
  rw [← add_val fp, hu] at rp
  obtain ⟨hat, -, hah', hl1, hr1⟩ := fast_err hh0 hhS (Real.sqrt_nonneg _) (Real.sq_sqrt hr0)
    (two_zpow_pos _).le hηh hηS br bre ra rρ rd hy0 rt vε rm rp
  have fl : Fin64 (rLoFast nf X Y) := add_fin fa fm (h_big hh1 (end_b hηh ha00 ha1 bm rm))
  have fh : Fin64 (rHiFast nf X Y) := add_fin fa fp (h_big hh1 (end_b hηh ha00 ha1 bp rp))
  exact ⟨fa, ft, fl, fh, hat, hah', _, _, add_val fl, add_val fh, hl1, hr1⟩

/-! ## Fast-path wrapper lemma on `X, Y` -/

private theorem not_nan_of_lt_left {a b : Binary64} (h : a < b) :
    ExecFloat.Binary.isNaN a = false := by
  rw [ExecFloat.Binary.lt_iff_compare_eq_lt] at h
  cases hn : ExecFloat.Binary.isNaN a
  · rfl
  · rw [(Model.compare_eq_none_iff _ _).2 (.inl hn)] at h
    cases h

private theorem not_nan_of_lt_right {a b : Binary64} (h : a < b) :
    ExecFloat.Binary.isNaN b = false := by
  rw [ExecFloat.Binary.lt_iff_compare_eq_lt] at h
  cases hn : ExecFloat.Binary.isNaN b
  · rfl
  · rw [(Model.compare_eq_none_iff _ _).2 (.inr hn)] at h
    cases h

private theorem not_inf_lt_hi : ¬ (inf64 < (ExecFloat.Binary.ofNatBits w2p400 : Binary64)) := by
  decide

private theorem fin_absW_of_lt_hi {x : Binary64}
    (h : absW x < ExecFloat.Binary.ofNatBits w2p400) : Fin64 x ∧ Fin64 (absW x) := by
  have hnn := not_nan_of_lt_left h
  have hw := toNatBits_lt64 x
  have habs_bits : ExecFloat.Binary.toNatBits (absW x) = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    unfold absW wAbs
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    exact toNatBits_ofNatBits_lt _ (by omega)
  have hle := word_not_nan hnn
  rw [habs_bits, Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63)] at hle
  have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0x7ff0000000000000 := by
    intro heq
    have hinf : absW x = inf64 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (absW x), habs_bits, heq]; rfl
    exact not_inf_lt_hi (hinf ▸ h)
  have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by omega
  have fx : Fin64 x := fin_of_magword hlt
  exact ⟨fx, (absW_spec fx).1⟩

private theorem fin_absW_of_lt_absW {x y : Binary64} (h : absW x < absW y) (fy : Fin64 (absW y)) :
    Fin64 x ∧ Fin64 (absW x) := by
  have hnn := not_nan_of_lt_left h
  have hw := toNatBits_lt64 x
  have habs_bits : ExecFloat.Binary.toNatBits (absW x) = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    unfold absW wAbs
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    exact toNatBits_ofNatBits_lt _ (by omega)
  have hle := word_not_nan hnn
  rw [habs_bits, Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63)] at hle
  have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0x7ff0000000000000 := by
    intro heq
    have hinf : absW x = inf64 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (absW x), habs_bits, heq]; rfl
    rw [hinf, ExecFloat.Binary.lt_iff_compare_eq_lt] at h
    have hfy : ExecFloat.Binary.isFinite (absW y) = true := fy
    have hny : Model.isNaN (ExecFloat.Binary.toModel (absW y)) = false := not_nan_of_fin hfy
    have hlt_e := (Model.compare_eq_some_lt_iff_toEReal_lt
      (show Model.toEReal? (ExecFloat.Binary.toModel inf64) = some ⊤ by decide)
      (Model.toEReal?_eq_some_toReal_of_isFinite_eq_true _ hfy)).1 h
    exact not_lt_of_ge le_top hlt_e
  have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by omega
  have fx : Fin64 x := fin_of_magword hlt
  exact ⟨fx, (absW_spec fx).1⟩

private theorem fin_absW_of_gt_lo_and_not_lt {x y : Binary64} (fx : Fin64 (absW x))
    (hnlt : ¬ absW x < absW y) (hgt : ExecFloat.Binary.ofNatBits w2m400 < absW y) :
    Fin64 y ∧ Fin64 (absW y) := by
  have hnn := not_nan_of_lt_right hgt
  have hw := toNatBits_lt64 y
  have habs_bits : ExecFloat.Binary.toNatBits (absW y) = ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
    unfold absW wAbs
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    exact toNatBits_ofNatBits_lt _ (by omega)
  have hle := word_not_nan hnn
  rw [habs_bits, Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 2 ^ 63)] at hle
  have hne : ExecFloat.Binary.toNatBits y % 2 ^ 63 ≠ 0x7ff0000000000000 := by
    intro heq
    have hinf : absW y = inf64 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (absW y), habs_bits, heq]; rfl
    apply hnlt
    rw [hinf, ExecFloat.Binary.lt_iff_compare_eq_lt]
    exact (Model.compare_eq_some_lt_iff_toEReal_lt
      (Model.toEReal?_eq_some_toReal_of_isFinite_eq_true _ fx)
      (show Model.toEReal? (ExecFloat.Binary.toModel inf64) = some ⊤ by decide)).2
      (EReal.coe_lt_top _)
  have hlt : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x7ff0000000000000 := by omega
  have fy : Fin64 y := fin_of_magword hlt
  exact ⟨fy, (absW_spec fy).1⟩

/-- If `ax < ay` picks `X, Y` and `X < 2^400` and `2^-400 < Y`, then `x, y` are finite and
`2^-400 < Y ≤ X < 2^400`. -/
theorem fp_range_spec {x y : Binary64}
    (hXlt : (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400)
    (hYgt : ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y)) :
    Fin64 x ∧ Fin64 y ∧
      Fin64 (if absW x < absW y then absW y else absW x) ∧
      Fin64 (if absW x < absW y then absW x else absW y) ∧
      2 ^ (-400 : ℤ) < val (if absW x < absW y then absW x else absW y) ∧
      val (if absW x < absW y then absW x else absW y) ≤
        val (if absW x < absW y then absW y else absW x) ∧
      val (if absW x < absW y then absW y else absW x) < 2 ^ (400 : ℤ) ∧
      val (if absW x < absW y then absW y else absW x) ^ 2 +
        val (if absW x < absW y then absW x else absW y) ^ 2 = val x ^ 2 + val y ^ 2 := by
  obtain ⟨fhi, vhi⟩ := w2p400_spec
  obtain ⟨flo, vlo⟩ := w2m400_spec
  by_cases hc : absW x < absW y
  · simp only [hc, ↓reduceIte] at hXlt hYgt ⊢
    obtain ⟨fy, fay⟩ := fin_absW_of_lt_hi hXlt
    obtain ⟨fx, fax⟩ := fin_absW_of_lt_absW hc fay
    have hvx := (absW_spec fx).2
    have hvy := (absW_spec fy).2
    refine ⟨fx, fy, fay, fax, ?_, ?_, ?_, ?_⟩
    · rw [← vlo]; exact (lt_iff flo fax).1 hYgt
    · exact ((lt_iff fax fay).1 hc).le
    · rw [← vhi]; exact (lt_iff fay fhi).1 hXlt
    · rw [hvx, hvy, sq_abs, sq_abs, add_comm]
  · simp only [hc, ↓reduceIte] at hXlt hYgt ⊢
    obtain ⟨fx, fax⟩ := fin_absW_of_lt_hi hXlt
    obtain ⟨fy, fay⟩ := fin_absW_of_gt_lo_and_not_lt fax hc hYgt
    have hvx := (absW_spec fx).2
    have hvy := (absW_spec fy).2
    refine ⟨fx, fy, fax, fay, ?_, ?_, ?_, ?_⟩
    · rw [← vlo]; exact (lt_iff flo fay).1 hYgt
    · exact not_lt.1 (fun h => hc ((lt_iff fax fay).2 h))
    · rw [← vhi]; exact (lt_iff fax fhi).1 hXlt
    · rw [hvx, hvy, sq_abs, sq_abs]

/-! ## The fast `hypot_cr` model and MathriIR program -/

/-- The fast-path `hypot_cr` model: falls back to `hypotCR nf x y` outside `2^-400 < Y ≤ X < 2^400`
or when `rLoFast < rHiFast`. -/
def hypotCRFast (nf : Bool) (x y : Binary64) : Binary64 :=
  let ax := absW x
  let ay := absW y
  let X := if ax < ay then ay else ax
  let Y := if ax < ay then ax else ay
  if X < ExecFloat.Binary.ofNatBits w2p400 then
    if ExecFloat.Binary.ofNatBits w2m400 < Y then
      if rLoFast nf X Y < rHiFast nf X Y then hypotCR nf x y else rLoFast nf X Y
    else hypotCR nf x y
  else hypotCR nf x y

theorem hypotCRFast_spec (nf : Bool) : HypotSpec64CR (hypotCRFast nf) := by
  have hcr := hypotCR_spec nf
  have hfast_fin : ∀ x y : Binary64,
      (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400 →
      ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y) →
      Fin64 x ∧ Fin64 y ∧ norm (val x) (val y) < ovf64 ∧ 0 < norm (val x) (val y) := by
    intro x y hX hY
    obtain ⟨fx, fy, -, -, hYlo, hYX, hXhi, hsq⟩ := fp_range_spec hX hY
    set X := if absW x < absW y then absW y else absW x
    set Y := if absW x < absW y then absW x else absW y
    have hY0 : 0 ≤ val Y := (two_zpow_pos (-400 : ℤ)).le.trans hYlo.le
    have hnorm : norm (val x) (val y) = Real.sqrt (val X ^ 2 + val Y ^ 2) := by
      unfold norm; rw [hsq]
    have hpos : 0 < norm (val x) (val y) := by
      rw [hnorm]
      have : val Y ≤ Real.sqrt (val X ^ 2 + val Y ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (val X)])
      exact lt_of_lt_of_le (lt_trans (two_zpow_pos (-400 : ℤ)) hYlo) this
    have hlt_ovf : norm (val x) (val y) < ovf64 := by
      rw [hnorm, ovf64_def]
      have hX2 : val X ^ 2 < 2 ^ (800 : ℤ) := by
        have : (2 : ℝ) ^ (800 : ℤ) = 2 ^ (400 : ℤ) * 2 ^ (400 : ℤ) := by
          rw [← zpow_add₀ (by norm_num)]; norm_num
        rw [this, sq]
        exact mul_lt_mul'' hXhi hXhi (hY0.trans hYX) (hY0.trans hYX)
      have hY2 : val Y ^ 2 ≤ val X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
      have hs : Real.sqrt (val X ^ 2 + val Y ^ 2) < 2 ^ (401 : ℤ) := by
        rw [show (2 : ℝ) ^ (401 : ℤ) = Real.sqrt (2 ^ (802 : ℤ)) by
          rw [show (802 : ℤ) = 401 * 2 by norm_num, zpow_mul, zpow_two,
            Real.sqrt_mul_self (two_zpow_pos _).le]]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        have h802 : (2 : ℝ) ^ (802 : ℤ) = 4 * 2 ^ (800 : ℤ) := by
          rw [show (802 : ℤ) = 800 + 2 by norm_num, zpow_add₀ (by norm_num),
            show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]; ring
        have h800p := two_zpow_pos (800 : ℤ)
        rw [h802]
        generalize (2 : ℝ) ^ (800 : ℤ) = T at hX2 h800p ⊢
        linarith only [hX2, hY2, h800p]
      have h401 : (2 : ℝ) ^ (401 : ℤ) < 2 ^ 1024 - 2 ^ 970 := by
        have h1 : (2 : ℝ) ^ (401 : ℤ) < 2 ^ (1023 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
        have h2 : (2 : ℝ) ^ (970 : ℤ) < 2 ^ (1023 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
        have h3 : (2 : ℝ) ^ (1024 : ℕ) = 2 * (2 : ℝ) ^ (1023 : ℤ) := by
          rw [← zpow_natCast (2 : ℝ) 1024, show ((1024 : ℕ) : ℤ) = 1023 + 1 by norm_num,
            zpow_add_one₀ (by norm_num)]; ring
        have h4 : (2 : ℝ) ^ (970 : ℕ) = (2 : ℝ) ^ (970 : ℤ) := (zpow_natCast 2 970).symm
        rw [h3, h4]
        generalize (2 : ℝ) ^ (1023 : ℤ) = A at h1 h2 ⊢
        generalize (2 : ℝ) ^ (970 : ℤ) = B at h2 ⊢
        generalize (2 : ℝ) ^ (401 : ℤ) = C at h1 ⊢
        linarith only [h1, h2]
      exact hs.trans h401
    exact ⟨fx, fy, hlt_ovf, hpos⟩
  have hslow : ∀ x y : Binary64,
      (¬((if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400) ∨
        ¬(ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y))) →
      hypotCRFast nf x y = hypotCR nf x y := by
    intro x y h
    unfold hypotCRFast; dsimp only
    rcases h with hX | hY
    · simp only [hX, ↓reduceIte]
    · by_cases hX : (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400
      · simp only [hX, hY, ↓reduceIte]
      · simp only [hX, ↓reduceIte]
  refine ⟨fun x y fx fy hlt => ?_, fun x y fx fy hov => ?_, ?_, ?_, ?_⟩
  · unfold hypotCRFast; dsimp only
    set X := if absW x < absW y then absW y else absW x
    set Y := if absW x < absW y then absW x else absW y
    by_cases hX : X < ExecFloat.Binary.ofNatBits w2p400
    · simp only [hX, ↓reduceIte]
      by_cases hY : ExecFloat.Binary.ofNatBits w2m400 < Y
      · simp only [hY, ↓reduceIte]
        by_cases hlt' : rLoFast nf X Y < rHiFast nf X Y
        · simp only [hlt', ↓reduceIte]; exact hcr.1 x y fx fy hlt
        · simp only [hlt', ↓reduceIte]
          obtain ⟨-, -, fX, fY, hYlo, hYX, hXhi, hsq⟩ := fp_range_spec hX hY
          have hY480 : (2 : ℝ) ^ (-480 : ℤ) ≤ val Y :=
            (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hYlo.le
          have hX424 : val X ≤ 2 ^ (424 : ℤ) :=
            hXhi.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
          obtain ⟨-, -, fl, fh, -, -, lr, hr, vlo, vhi, hl1, hr1⟩ :=
            rootFast_spec nf fX fY hY480 hYX hX424
          have hlh : val (rLoFast nf X Y) ≤ val (rHiFast nf X Y) := by
            rw [vlo, vhi]; exact Model.roundAt_mono fmt (hl1.trans hr1)
          have heq : val (rLoFast nf X Y) = val (rHiFast nf X Y) :=
            le_antisymm hlh (not_lt.1 (fun h' => hlt' ((lt_iff fl fh).2 h')))
          have hrn : val (rLoFast nf X Y) = Model.roundAt fmt (Real.sqrt (val X ^ 2 + val Y ^ 2)) :=
            (pick_eq vlo (heq.trans vhi) hl1 hr1).symm
          exact ⟨fl, by unfold norm; rw [← hsq]; exact hrn⟩
      · simp only [hY, ↓reduceIte]; exact hcr.1 x y fx fy hlt
    · simp only [hX, ↓reduceIte]; exact hcr.1 x y fx fy hlt
  · rw [hslow x y (by
      by_contra h; push Not at h
      linarith only [(hfast_fin x y h.1 h.2).2.2.1, hov])]
    exact hcr.2.1 x y fx fy hov
  · intro x y hinf
    rw [hslow x y (by
      by_contra h; push Not at h
      obtain ⟨fx, fy, -, -⟩ := hfast_fin x y h.1 h.2
      rcases hinf with (rfl | rfl) | (rfl | rfl) <;>
        first | exact Bool.noConfusion (by simpa [Fin64] using fx)
              | exact Bool.noConfusion (by simpa [Fin64] using fy))]
    exact hcr.2.2.1 x y hinf
  · intro x y hnan hni
    rw [hslow x y (by
      by_contra h; push Not at h
      obtain ⟨fx, fy, -, -⟩ := hfast_fin x y h.1 h.2
      rcases hnan with hx | hy
      · exact nan_not_fin hx fx
      · exact nan_not_fin hy fy)]
    exact hcr.2.2.2.1 x y hnan hni
  · intro x y fx fy hx0 hy0
    rw [hslow x y (by
      by_contra h; push Not at h
      have hpos := (hfast_fin x y h.1 h.2).2.2.2
      rw [norm, hx0, hy0] at hpos; norm_num at hpos)]
    exact hcr.2.2.2.2 x y fx fy hx0 hy0

/-- Cold helper name for the full `hypot_cr` fallback. -/
def crSlowName (nf : Bool) : String :=
  if nf then "hypot_cr_nf_slow" else "hypot_cr_slow"

/-- Cold call to the full `hypot_cr` fallback on `(x, y)`. -/
def crSlowCall (nf : Bool) {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["x", "y"]) (crSlowName nf) .cold
    (hShellIR (kerIR nf)) (.tcons x (.tcons y .tnil))

/-- The fast `rsqrt512` lookup on `r` in `v# 0`. -/
def rsqrt512IR {Γ : List Ty} (r : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "Table estimate of 1/(2 sqrt r), relative error 1/1000: 9 bits of r index it,") <|
  .note (.rem "the exponent of r is halved and subtracted.") <|
  .let_ "ur" (.bits64 r)
    (.ofBits64 (.isub (.table "" rsqrt512Tab (.trunc (.and (.shr (v# 0) 44) (.word 511#64))))
      (.shl (.shr (v# 0) 53) 52)))

/-- The fast-path `hypot_cr` IR on finite arguments. -/
def crFastIR0 (nf : Bool) : Exp [.f64, .f64] .f64 :=
  -- [y, x]
  -- ax: [ax, y, x]
  .note (.rem "Fast correctly rounded hypot of finite x, y. X = max(|x|, |y|),") <|
  .note (.rem "Y = min(|x|, |y|).") <|
  .let_ "ax" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
  -- ay: [ay, ax, y, x]
  (.let_ "ay" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
  -- c: [c, ay, ax, y, x]
  (.let_ "c" (.lt64 (v# 1) (v# 0))
  -- X: [X, c, ay, ax, y, x]
  (.let_ "X" (.ite (v# 0) (v# 1) (v# 2))
  -- Y: [Y, X, c, ay, ax, y, x]
  (.let_ "Y" (.ite (v# 1) (v# 3) (v# 2))
    (.note (.rem "Outside X < 2^400 and Y > 2^-400 the full program runs (cold).") <|
     .ite (.lt64 (v# 1) (.f64 w2p400))
      (.ite (.lt64 (.f64 w2m400) (v# 0))
        -- P: [P, Y, X, c, ay, ax, y, x]
        (.note (.rem "r + e = X^2 + Y^2, r = RN(P + Q), with the errors of the squares in e.") <|
         .let_ "P" (.mul64 (v# 1) (v# 1))
        -- Q: [Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "Q" (.mul64 (v# 1) (v# 1))
        -- r: [r, Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "r" (.add64 (v# 1) (v# 0))
        -- th: [th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.note (.rem "th = sqrt(r), then the correction tl = (e - RN(th^2 - r))*y0 with") <|
         .note (.rem "y0 ~ 1/(2 sqrt r).") <|
         .let_ "th" (.sqrt64 (v# 0))
        -- e: [e, th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "e" (.add64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3)))
            (.add64 (sqErrIR nf (v# 5) (v# 3)) (sqErrIR nf (v# 4) (v# 2))))
        -- y0: [y0, e, th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "y0" (rsqrt512IR (v# 2))
        -- tl: [tl, y0, e, th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "tl" (.mul64 (.sub64 (v# 1) (rhoIR nf (v# 2) (v# 3))) (v# 0))
        -- eps: [eps, tl, y0, e, th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.note (.rem "lo <= h <= hi with half width eps = th*2^-61. lo = hi: it is the rounded") <|
         .note (.rem "result; else the full program (cold).") <|
         .let_ "eps" (.mul64 (v# 3) (.f64 wEpsF))
        -- lo: [lo, eps, tl, y0, e, th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "lo" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
        -- hi: [hi, lo, eps, tl, y0, e, th, r, Q, P, Y, X, c, ay, ax, y, x]
        (.let_ "hi" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
          (.ite (.lt64 (v# 1) (v# 0))
            (crSlowCall nf (v# 16) (v# 15))
            (v# 1))))))))))))
        (crSlowCall nf (v# 6) (v# 5)))
      (crSlowCall nf (v# 6) (v# 5)))))))

/-- The word `|x|` is below the infinity word: `x` is finite (an integer test: no flag on a NaN). -/
def finWord (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
    (0x7ff0000000000000#64).toNat

/-- The fast-path `hypot_cr` model with the integer finiteness gate (no flag on a NaN or infinity). -/
noncomputable def hypotCRFastQ (nf : Bool) (x y : Binary64) : Binary64 :=
  open Classical in if finWord x ∧ finWord y then hypotCRFast nf x y else hypotCR nf x y

/-- The fast `hypot_cr` IR behind an integer finiteness test: the comparisons of `crFastIR0` only
see finite values, so no flag is raised on a NaN. -/
def crFastIR (nf : Bool) : Exp [.f64, .f64] .f64 :=
  .note (.rem "Infinities and NaN, told by integer tests (no flag on a NaN), take the full") <|
  .note (.rem "program.") <|
  .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
      (crFastIR0 nf)
      (crSlowCall nf (v# 1) (v# 0)))
    (crSlowCall nf (v# 1) (v# 0))

/-- The fast `mathri_hypot_cr` program. -/
def crFastFn (nf : Bool) (name : String) : Fn2D := ⟨name, crFastIR nf⟩

theorem rsqrt512IR_eval {Γ : List Ty} (r : Exp Γ .f64) (ρ : Env Γ) :
    (rsqrt512IR r).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      rsqrt512 (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold rsqrt512IR rsqrt512
  simp only [Exp.evalP, Env.get, rsqrt_len]
  congr 2
  rw [BitVec.toNat_setWidth]
  have hlt : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)) >>> 44) &&& 511#64).toNat < 512 := by
    rw [BitVec.toNat_and, show (511#64).toNat = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by norm_num)
  rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32), Nat.mod_eq_of_lt hlt]
  rfl

private theorem crSlow_run (nf : Bool) (x y : Binary64) :
    (hShellIR (kerIR nf)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      hypotCR nf x y := hShellIR_run (kerIR_eval nf) x y

theorem crSlowCall_eval (nf : Bool) {Γ : List Ty} (x y : Exp Γ .f64) (ρ : Env Γ) :
    (crSlowCall nf x y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      hypotCR nf (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  exact (call2_step x y).trans (crSlow_run nf _ _)

/-- The inner kernel body of `crFastIR0` in context `[Y, X, c, ay, ax, y, x]`. -/
private def crFastBody (nf : Bool) : Exp [.f64, .f64, .bool, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "r + e = X^2 + Y^2, r = RN(P + Q), with the errors of the squares in e.") <|
   .let_ "P" (.mul64 (v# 1) (v# 1))
  (.let_ "Q" (.mul64 (v# 1) (v# 1))
  (.let_ "r" (.add64 (v# 1) (v# 0))
  (.note (.rem "th = sqrt(r), then the correction tl = (e - RN(th^2 - r))*y0 with") <|
   .note (.rem "y0 ~ 1/(2 sqrt r).") <|
   .let_ "th" (.sqrt64 (v# 0))
  (.let_ "e" (.add64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3)))
      (.add64 (sqErrIR nf (v# 5) (v# 3)) (sqErrIR nf (v# 4) (v# 2))))
  (.let_ "y0" (rsqrt512IR (v# 2))
  (.let_ "tl" (.mul64 (.sub64 (v# 1) (rhoIR nf (v# 2) (v# 3))) (v# 0))
  (.note (.rem "lo <= h <= hi with half width eps = th*2^-61. lo = hi: it is the rounded") <|
   .note (.rem "result; else the full program (cold).") <|
   .let_ "eps" (.mul64 (v# 3) (.f64 wEpsF))
  (.let_ "lo" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  (.let_ "hi" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
    (.ite (.lt64 (v# 1) (v# 0))
      (crSlowCall nf (v# 16) (v# 15))
      (v# 1)))))))))))

/-- `crFastIR0` around its body. -/
private def crFastOuter (nf : Bool) (body : Exp [.f64, .f64, .bool, .f64, .f64, .f64, .f64] .f64) :
    Exp [.f64, .f64] .f64 :=
  .note (.rem "Fast correctly rounded hypot of finite x, y. X = max(|x|, |y|),") <|
  .note (.rem "Y = min(|x|, |y|).") <|
  .let_ "ax" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
  (.let_ "ay" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
  (.let_ "c" (.lt64 (v# 1) (v# 0))
  (.let_ "X" (.ite (v# 0) (v# 1) (v# 2))
  (.let_ "Y" (.ite (v# 1) (v# 3) (v# 2))
    (.note (.rem "Outside X < 2^400 and Y > 2^-400 the full program runs (cold).") <|
     .ite (.lt64 (v# 1) (.f64 w2p400))
      (.ite (.lt64 (.f64 w2m400) (v# 0))
        body
        (crSlowCall nf (v# 6) (v# 5)))
      (crSlowCall nf (v# 6) (v# 5)))))))

private theorem crFastBody_eval (nf : Bool) (X Y : Binary64) (c : Bool) (ay ax y x : Binary64) :
    (crFastBody nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons Y (.cons X (.cons c (.cons ay (.cons ax (.cons y (.cons x .nil))))))) =
    if rLoFast nf X Y < rHiFast nf X Y then hypotCR nf x y else rLoFast nf X Y := by
  unfold crFastBody
  refine note_step (let_step (v := X * X) rfl ?_)
  refine let_step (v := Y * Y) rfl ?_
  refine let_step (v := sqR X Y) rfl ?_
  refine note_step (note_step (let_step (v := rTh X Y) rfl ?_))
  refine let_step (v := sqE nf X Y) (sqE_eval nf rfl rfl rfl rfl rfl) ?_
  refine let_step (v := rsqrt512 (sqR X Y)) (rsqrt512IR_eval _ _) ?_
  refine let_step (v := rTlFast nf X Y) (by simp only [Exp.evalP, rhoIR_eval nf _ _ rfl rfl]; rfl) ?_
  refine note_step (note_step (let_step (v := rEpsFast X Y) rfl ?_))
  refine let_step (v := rLoFast nf X Y) rfl ?_
  refine let_step (v := rHiFast nf X Y) rfl ?_
  exact ite_step rfl (crSlowCall_eval nf _ _ _) rfl

private theorem crFastOuter_eval (nf : Bool) {body : Exp [.f64, .f64, .bool, .f64, .f64, .f64, .f64] .f64}
    (F : Binary64 → Binary64 → Binary64) (x y : Binary64)
    (hb : ∀ X Y c ay ax, body.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons Y (.cons X (.cons c (.cons ay (.cons ax (.cons y (.cons x .nil))))))) = F X Y) :
    (crFastOuter nf body).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      if (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400 then
        if ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y) then
          F (if absW x < absW y then absW y else absW x) (if absW x < absW y then absW x else absW y)
        else hypotCR nf x y
      else hypotCR nf x y := by
  unfold crFastOuter
  refine note_step (note_step (let_step (v := absW x) rfl (let_step (v := absW y) rfl ?_)))
  refine let_step (v := decide (absW x < absW y)) rfl ?_
  refine let_step (v := if absW x < absW y then absW y else absW x) (ite_step rfl rfl rfl) ?_
  refine let_step (v := if absW x < absW y then absW x else absW y) (ite_step rfl rfl rfl) ?_
  exact note_step (ite_step rfl (ite_step rfl (hb _ _ _ _ _) (crSlowCall_eval nf _ _ _))
    (crSlowCall_eval nf _ _ _))

private theorem crFastIR0_eval (nf : Bool) (x y : Binary64) :
    (crFastIR0 nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      hypotCRFast nf x y := by
  rw [show crFastIR0 nf = crFastOuter nf (crFastBody nf) from rfl,
    crFastOuter_eval nf _ x y fun X Y c ay ax => crFastBody_eval nf X Y c ay ax y x]
  rfl

private theorem finWord_of_fin {x : Binary64} (hx : Fin64 x) : finWord x := by
  have hw := toNatBits_lt64 x
  have h := (fin_iff_word64 x).1 hx
  unfold finWord
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
  omega

private theorem hypotCRFastQ_eq (nf : Bool) : hypotCRFastQ nf = hypotCRFast nf := by
  funext x y
  unfold hypotCRFastQ
  by_cases h : finWord x ∧ finWord y
  · simp only [h, and_self, ite_true]
  · simp only [h, ite_false]
    symm
    unfold hypotCRFast
    by_cases h1 : (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400
    · by_cases h2 : ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y)
      · obtain ⟨fx, fy, -⟩ := fp_range_spec h1 h2
        exact absurd ⟨finWord_of_fin fx, finWord_of_fin fy⟩ h
      · simp only [h1, h2, ite_true, ite_false]
    · simp only [h1, ite_false]

private theorem crFastFn_run (nf : Bool) (name : String) :
    (crFastFn nf name).run = hypotCRFastQ nf := by
  funext x y
  unfold Fn2D.run crFastFn crFastIR hypotCRFastQ Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, crFastIR0_eval, crSlowCall_eval, finWord]
  split_ifs <;> first | (exfalso; omega) | simp_all

theorem crFastFn_spec (nf : Bool) (name : String) : HypotSpec64CR (crFastFn nf name).run := by
  rw [crFastFn_run, hypotCRFastQ_eq]; exact hypotCRFast_spec nf

end Mathri.Hypot.F64

