/-
The programs of `Mathri.Pi.F64.AnyMode.Fn` keep the promises of binary64 `sinpi`, `cospi` and
`tanpi` in the directed modes: `sin(πx)` and `cos(πx)` are rows of the sine's table at
`K + off`, `r' = πr` (`Mathri.Sin.anKer_near`), and a multiple of `1/128` is exact exactly when
`r = 0`.
-/
module

public import Mathri.Pi.F64.AnyMode.Fn
public import Mathri.Pi.Spec
public import Mathri.Sin.F64.AnyMode.Spec
public import Mathri.Tan.F64.AnyMode.Quot
import Mathri.Pi.F64.Red
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.ModeDD
import Mathri.F64.ModeOut
import Mathri.F64.EFT
public import Mathri.F64.QuotNoFmaM

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The word of `2^27`: the programs run on `|x|` below it. -/
def wAnPiHi : BitVec 64 := 0x41a0000000000000#64

/-! ## The domain -/

private theorem pi_lt_word {x : Binary64} (hx : Fin64 x) {b : BitVec 64} {T : ℕ} (hT : 1 ≤ T)
    (hT2 : T < 2047) (hb : b.toNat = T * 2 ^ 52) :
    (alt64Cond b x → |val x| < 2 ^ ((T : ℤ) - 1023)) ∧
      (¬ alt64Cond b x → 2 ^ ((T : ℤ) - 1023) ≤ |val x|) := by
  unfold alt64Cond
  rw [word64_abs_toNat, hb]
  have hw := toNatBits_lt64 x
  refine ⟨fun h => abs_lt_of_word hx (T := T) hT (by omega),
    fun h => (le_abs_of_word hx (T := T) hT (by omega)).1⟩

theorem piHi_cond {x : Binary64} (h : alt64Cond wAnPiHi x) : Fin64 x ∧ |val x| < 2 ^ 27 := by
  have hf : Fin64 x := by
    unfold alt64Cond at h
    rw [word64_abs_toNat, show wAnPiHi.toNat = 1050 * 2 ^ 52 from rfl] at h
    have hw := toNatBits_lt64 x
    exact (fin_iff_word64 x).2 (by omega)
  have := (pi_lt_word hf (T := 1050) (by norm_num) (by norm_num) rfl).1 h
  rw [show ((1050 : ℕ) : ℤ) - 1023 = 27 by norm_num] at this
  exact ⟨hf, by exact_mod_cast this⟩

theorem piTiny_cond {x : Binary64} (hx : Fin64 x) :
    (alt64Cond wAnPiTiny x → |val x| < 1 / 2 ^ 60) ∧
      (¬ alt64Cond wAnPiTiny x → 1 / 2 ^ 60 ≤ |val x|) := by
  have h := pi_lt_word hx (b := wAnPiTiny) (T := 963) (by norm_num) (by norm_num) rfl
  rwa [show (2 : ℝ) ^ (((963 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 60 by norm_num] at h

theorem piCos_cond {x : Binary64} (hx : Fin64 x) :
    (alt64Cond wAnCosTiny x → |val x| < 1 / 2 ^ 30) ∧
      (¬ alt64Cond wAnCosTiny x → 1 / 2 ^ 30 ≤ |val x|) := by
  have h := pi_lt_word hx (b := wAnCosTiny) (T := 993) (by norm_num) (by norm_num) rfl
  rwa [show (2 : ℝ) ^ (((993 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 30 by norm_num] at h

/-! ## The reduction and the row -/

theorem pi_exW {r0 : Binary64} (f0 : Fin64 r0) (k mask want : BitVec 32) :
    piExW r0 k mask want = 0#64 ↔ val r0 = 0 ∧ k &&& mask = want := by
  have hv : val r0 = 0 ↔ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r0) <<< 1 = 0#64 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hw := toNatBits_lt64 r0
    have e : ExecFloat.Binary.toNatBits r0 % 2 ^ 64 * 2 ^ 1 % 2 ^ 64 = 0 ↔
        ExecFloat.Binary.toNatBits r0 % 2 ^ 63 = 0 := by omega
    rw [show (0#64).toNat = 0 from rfl, e]
    exact ⟨an_word_of_val_zero f0, (val_word_sign r0 f0).2.2.2⟩
  have hk : (k &&& mask ^^^ want).setWidth 64 = 0#64 ↔ k &&& mask = want := by
    rw [← BitVec.xor_eq_zero_iff (x := k &&& mask)]
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num))] at this
      exact this
    · intro h; rw [h]; rfl
  unfold piExW
  rw [BitVec.or_eq_zero_iff, hv, hk]

/-- What the reduction gives, for `2^-60 ≤ |x| < 2^27`. -/
theorem pi_red (m : Mode) (f : Bool) {x : Binary64} (hx : Fin64 x)
    (hlo : val x = 0 ∨ 1 / 2 ^ 60 ≤ |val x|)
    (hhi : |val x| < 2 ^ 27) :
    ∃ (K : ℤ) (r : ℝ) (rl : Binary64),
      ((piAnyRed m f x).1.toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32 ∧
      val x = K / 128 + r ∧ |r| ≤ 1 / 256 + 1 / 2 ^ 22 ∧
      Fin64 (piAnyRed m f x).2.1 ∧ (val (piAnyRed m f x).2.1 = 0 ↔ r = 0) ∧
      Fin64 (piAnyRed m f x).2.2.1 ∧ Fin64 rl ∧
      (∀ (ws : List (BitVec 64)) (i : BitVec 32),
        anRow ws m f i (piAnyRed m f x).2.2.1 (piAnyRed m f x).2.2.2.1 (piAnyRed m f x).2.2.2.2 =
          anKer ws m f i (piAnyRed m f x).2.2.1 rl) ∧
      (val (piAnyRed m f x).2.2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (piAnyRed m f x).2.2.1|) ∧
      |val rl| ≤ 1 / 2 ^ 46 * |r| + 1 / 2 ^ 190 ∧
      |val (piAnyRed m f x).2.2.1 + val rl - Real.pi * r| ≤ 1 / 2 ^ 95 * |r| + 1 / 2 ^ 190 := by
  obtain ⟨K, r, hK, er, hr, h⟩ := piRed_spec m f hx hlo
    (hhi.le.trans (by norm_num))
  obtain ⟨f0, h0, fh, fl, hh0, hl, hs⟩ := h
  refine ⟨K, r, _, ?_, by rw [er]; ring, hr, f0, h0, fh, fl, fun ws i => ?_, hh0, hl, hs⟩
  · change (((near36B (piS m f x) >>> 16).setWidth 32).toNat : ℤ) % 2 ^ 32 = _
    rw [BitVec.toNat_setWidth]; omega
  · exact (anKer_eq_anRow ws m f i _ _).symm

/-- **`h + l` in any mode**, against `s = sin((K + off)·π/128 + πr)`. -/
private theorem pi_row {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (f : Bool)
    (off : BitVec 32)
    {k : BitVec 32} {K : ℤ} (hK : (k.toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32) {rh rl : Binary64} {r s : ℝ}
    (hs : s = Real.sin (((K + off.toNat : ℤ) : ℝ) * Real.pi / 128 + Real.pi * r))
    (hr : |r| ≤ 1 / 256 + 1 / 2 ^ 22) (frh : Fin64 rh) (frl : Fin64 rl)
    (hh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) (hl : |val rl| ≤ 1 / 2 ^ 46 * |r| + 1 / 2 ^ 190)
    (hsum : |val rh + val rl - Real.pi * r| ≤ 1 / 2 ^ 95 * |r| + 1 / 2 ^ 190)
    (hs1 : 1 / 2 ^ 70 ≤ |s|) :
    Fin64 (anKer T.ws m f (k + off) rh rl).1 ∧ Fin64 (anKer T.ws m f (k + off) rh rl).2 ∧
      |val (anKer T.ws m f (k + off) rh rl).1 + val (anKer T.ws m f (k + off) rh rl).2 - s| ≤
        336 / 2 ^ 69 * |s| ∧
      |val (anKer T.ws m f (k + off) rh rl).2| ≤ 1 / 4000 * |s| := by
  have hpi0 := Real.pi_pos
  have hpi4 := Real.pi_lt_d4
  have ar := abs_nonneg r
  have hr' : |Real.pi * r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
    rw [abs_mul, abs_of_pos hpi0]
    refine (mul_le_mul_of_nonneg_left hr hpi0.le).trans ?_
    have e : Real.pi / 256 * (1 + 1 / 2 ^ 10) = Real.pi * (1 / 256 * (1 + 1 / 2 ^ 10)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by norm_num) hpi0.le
  have hp : |Real.pi * r| ≤ 12274 / 1000000 := by
    rw [abs_mul, abs_of_pos hpi0]
    refine (mul_le_mul hpi4.le hr ar (by norm_num)).trans (by norm_num)
  have hge := qk_sin_ge (K + off.toNat) hr'
  rw [← hs] at hge
  have h3 : 3 * |r| ≤ |Real.pi * r| := by
    rw [abs_mul, abs_of_pos hpi0]; exact mul_le_mul_of_nonneg_right Real.pi_gt_three.le ar
  have rs : |r| ≤ |s| := by linarith only [hge, h3, ar]
  have hL : |val rl| ≤ 1 / 2 ^ 15 * |s| := by linarith only [hl, rs, hs1]
  have hred : |val rh + val rl - Real.pi * r| ≤ 8 / 2 ^ 69 * |s| := by
    linarith only [hsum, rs, hs1]
  have hr1 : |r| ≤ 1 / 200 := hr.trans (by norm_num)
  have hsm : |val rh + val rl| ≤ 1 / 81 := by
    have := abs_le_of_sub hsum
    linarith only [this, hp, hr1]
  have hh : |val rh| ≤ 1 / 80 := by
    have := abs_sub (val rh + val rl) (val rl)
    rw [add_sub_cancel_right] at this
    linarith only [this, hsm, hl, hr1]
  have hi : (((k + off).toNat : ℤ)) % 256 = (K + off.toNat) % 256 := by
    rw [BitVec.toNat_add]; omega
  exact anKer_near hok hcr m f hi frh frl hs hr' hh hh0 hsm hred hL hs1

/-! ## The exact points -/

/-- A multiple of `1/128` has `r = 0`. -/
theorem pi_grid {x r : ℝ} {K j : ℤ} (hx : x = K / 128 + r)
    (hr : |r| ≤ 1 / 256 + 1 / 2 ^ 22) (hj : x = j / 128) : r = 0 ∧ K = j := by
  have e : r = ((j - K : ℤ) : ℝ) / 128 := by push_cast; linarith only [hx, hj]
  have h : |((j - K : ℤ) : ℝ)| < 1 := by
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at hr
    linarith only [hr]
  have h0 : j - K = 0 := by
    have : |j - K| < 1 := by exact_mod_cast h
    exact Int.abs_lt_one_iff.1 this
  refine ⟨by rw [e, h0, Int.cast_zero, zero_div], by omega⟩

private theorem pi_and127 {k : BitVec 32} {K : ℤ} (hK : (k.toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32)
    (w : BitVec 32) : k &&& 127#32 = w ↔ K % 128 = w.toNat := by
  have h : (k &&& 127#32).toNat = k.toNat % 128 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 7
  rw [← BitVec.toNat_inj, h]; omega

theorem pi_and63 {k : BitVec 32} {K : ℤ} (hK : (k.toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32) :
    k &&& 63#32 = 0#32 ↔ K % 64 = 0 := by
  have h : (k &&& 63#32).toNat = k.toNat % 64 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  rw [← BitVec.toNat_inj, h, show (0#32).toNat = 0 from rfl]; omega

/-! ## Lower bounds -/

theorem pi_sin_low {x : ℝ} (hg : OnGrid x) (hlo : 1 / 2 ^ 60 ≤ |x|)
    (hn : ∀ n : ℤ, x ≠ n) : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * x)| := by
  have ga : OnGrid |x| := by
    rcases le_total 0 x with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact onGrid_neg hg
  have := sin_pi_lower64 ga (by rwa [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num])
    (fun n h => by
      rcases le_total 0 x with h0 | h0
      · exact hn n (by rwa [abs_of_nonneg h0] at h)
      · exact hn (-n) (by rw [abs_of_nonpos h0] at h; push_cast; linarith only [h]))
  rcases le_total 0 x with h0 | h0
  · rwa [abs_of_nonneg h0] at this
  · rwa [abs_of_nonpos h0, mul_neg, Real.sin_neg, abs_neg] at this

theorem pi_cos_low {x : ℝ} (hg : OnGrid x) (hn : ∀ n : ℤ, x ≠ n + 1 / 2) :
    1 / 2 ^ 61 ≤ |Real.cos (Real.pi * x)| := by
  have ga : OnGrid |x| := by
    rcases le_total 0 x with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact onGrid_neg hg
  have := cos_pi_lower64 ga (abs_nonneg x) (fun n h => by
    rcases le_total 0 x with h0 | h0
    · exact hn n (by rwa [abs_of_nonneg h0] at h)
    · exact hn (-n - 1) (by rw [abs_of_nonpos h0] at h; push_cast; linarith only [h]))
  rcases le_total 0 x with h0 | h0
  · rwa [abs_of_nonneg h0] at this
  · rwa [abs_of_nonpos h0, mul_neg, Real.cos_neg] at this

/-! ## The values of `h + l` -/

private theorem pi_sin_eq {x r : ℝ} {K : ℤ} (hx : x = K / 128 + r) :
    Real.sin (Real.pi * x) =
      Real.sin (((K + (0#32).toNat : ℤ) : ℝ) * Real.pi / 128 + Real.pi * r) := by
  rw [hx, show (0#32).toNat = 0 from rfl]; congr 1; push_cast; ring

private theorem pi_cos_eq {x r : ℝ} {K : ℤ} (hx : x = K / 128 + r) :
    Real.cos (Real.pi * x) =
      Real.sin (((K + (64#32).toNat : ℤ) : ℝ) * Real.pi / 128 + Real.pi * r) := by
  rw [hx, show (64#32).toNat = 64 from rfl, ← Real.sin_add_pi_div_two]; congr 1; push_cast; ring

/-- `q + t` near `v` rounds faithfully. -/
theorem pi_fix {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {q t : Binary64}
    (fq : Fin64 q) (ft : Fin64 t) {v : ℝ} (e1 : |val q + val t - v| ≤ 673 / 2 ^ 69 * |v|)
    (e2 : |val t| ≤ 1 / 4000 * |v|) (y1 : 1 / 2 ^ 70 ≤ |v|) (y2 : |v| ≤ 2 ^ 70) :
    Fin64 (fixDD m q t) ∧ |val (fixDD m q t) - v| ≤ ulp v := by
  have hy0 : 0 < |v| := lt_of_lt_of_le (by norm_num) y1
  have a := abs_sub_abs_le_abs_sub v (val q + val t)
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
  exact fixDD_faithful hm fq ft (m1000.trans qlo)
    (le_trans (by linarith only [c2, b, e2, y2, hy0]) p1000)
    (by linarith only [a, e1, e2, c1, hy0]) (v := v)
    (m1000.trans (le_trans (by norm_num) y1))
    (e1.trans (mul_le_mul_of_nonneg_right (by norm_num) hy0.le))

/-- The row `k + off` of `x`, against `s`. -/
private theorem pi_HL {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (f : Bool)
    (off : BitVec 32) {x : Binary64} {K : ℤ} {r s : ℝ} {rl : Binary64}
    (hK : ((piAnyRed m f x).1.toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32)
    (hs : s = Real.sin (((K + off.toNat : ℤ) : ℝ) * Real.pi / 128 + Real.pi * r))
    (hr : |r| ≤ 1 / 256 + 1 / 2 ^ 22) (frh : Fin64 (piAnyRed m f x).2.2.1) (frl : Fin64 rl)
    (hrow : ∀ (ws : List (BitVec 64)) (i : BitVec 32),
      anRow ws m f i (piAnyRed m f x).2.2.1 (piAnyRed m f x).2.2.2.1 (piAnyRed m f x).2.2.2.2 =
        anKer ws m f i (piAnyRed m f x).2.2.1 rl)
    (hh0 : val (piAnyRed m f x).2.2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (piAnyRed m f x).2.2.1|)
    (hl : |val rl| ≤ 1 / 2 ^ 46 * |r| + 1 / 2 ^ 190)
    (hsum : |val (piAnyRed m f x).2.2.1 + val rl - Real.pi * r| ≤ 1 / 2 ^ 95 * |r| + 1 / 2 ^ 190)
    (hs1 : 1 / 2 ^ 70 ≤ |s|) :
    Fin64 (piHL T.ws m f x off).1 ∧ Fin64 (piHL T.ws m f x off).2 ∧
      |val (piHL T.ws m f x off).1 + val (piHL T.ws m f x off).2 - s| ≤ 336 / 2 ^ 69 * |s| ∧
      |val (piHL T.ws m f x off).2| ≤ 1 / 4000 * |s| := by
  unfold piHL
  rw [hrow]
  exact pi_row hok hcr m f off hK hs hr frh frl hh0 hl hsum hs1

private theorem pi_nz {x : ℝ} (h : x = 0 ∨ 1 / 2 ^ 60 ≤ |x|) (h0 : x ≠ 0) : 1 / 2 ^ 60 ≤ |x| :=
  h.resolve_left h0

private theorem pi_le70 : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61 := by norm_num

/-- **`sin(πx)`** off the integers, or exact, from `2^-60`. -/
theorem sinpi_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (f : Bool)
    {x : Binary64} (hx : Fin64 x) (hlo : val x = 0 ∨ 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 27) :
    (piExW (piAnyRed m f x).2.1 (piAnyRed m f x).1 127#32 0#32 = 0#64 ↔ ∃ n : ℤ, val x = n) ∧
    ((∀ n : ℤ, val x ≠ n) →
      Fin64 (piHL T.ws m f x 0#32).1 ∧ Fin64 (piHL T.ws m f x 0#32).2 ∧
        |val (piHL T.ws m f x 0#32).1 + val (piHL T.ws m f x 0#32).2 -
          Real.sin (Real.pi * val x)| ≤ 336 / 2 ^ 69 * |Real.sin (Real.pi * val x)| ∧
        |val (piHL T.ws m f x 0#32).2| ≤ 1 / 4000 * |Real.sin (Real.pi * val x)| ∧
        1 / 2 ^ 70 ≤ |Real.sin (Real.pi * val x)|) := by
  obtain ⟨K, r, rl, hK, ex, hr, f0, h0, frh, frl, hrow, hh0, hl, hsum⟩ := pi_red m f hx hlo hhi
  refine ⟨?_, fun hn => ?_⟩
  · rw [pi_exW f0, h0, pi_and127 hK]
    refine ⟨fun ⟨hr0, hm⟩ => ?_, fun ⟨n, hn⟩ => ?_⟩
    · rw [show (0#32).toNat = 0 from rfl] at hm
      refine ⟨K / 128, ?_⟩
      have e : K = K / 128 * 128 := by omega
      rw [ex, hr0, add_zero]
      conv_lhs => rw [e]
      push_cast; ring
    · have := pi_grid ex hr (j := n * 128) (by rw [hn]; push_cast; ring)
      rw [show (0#32).toNat = 0 from rfl]
      exact ⟨this.1, by omega⟩
  · have low := pi_sin_low (onGrid_val hx) (pi_nz hlo (fun h => hn 0 (by rw [h, Int.cast_zero]))) hn
    obtain ⟨a, b, c, d⟩ := pi_HL hok hcr m f 0#32 hK (pi_sin_eq ex) hr frh frl hrow hh0 hl hsum
      (pi_le70.trans low)
    exact ⟨a, b, c, d, pi_le70.trans low⟩

/-- **`cos(πx)`** off the half-integers, or exact, from `2^-60`. -/
theorem cospi_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (f : Bool)
    {x : Binary64} (hx : Fin64 x) (hlo : val x = 0 ∨ 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 27) :
    (piExW (piAnyRed m f x).2.1 (piAnyRed m f x).1 127#32 64#32 = 0#64 ↔
      ∃ n : ℤ, val x = n + 1 / 2) ∧
    ((∀ n : ℤ, val x ≠ n + 1 / 2) →
      Fin64 (piHL T.ws m f x 64#32).1 ∧ Fin64 (piHL T.ws m f x 64#32).2 ∧
        |val (piHL T.ws m f x 64#32).1 + val (piHL T.ws m f x 64#32).2 -
          Real.cos (Real.pi * val x)| ≤ 336 / 2 ^ 69 * |Real.cos (Real.pi * val x)| ∧
        |val (piHL T.ws m f x 64#32).2| ≤ 1 / 4000 * |Real.cos (Real.pi * val x)| ∧
        1 / 2 ^ 70 ≤ |Real.cos (Real.pi * val x)|) := by
  obtain ⟨K, r, rl, hK, ex, hr, f0, h0, frh, frl, hrow, hh0, hl, hsum⟩ := pi_red m f hx hlo hhi
  refine ⟨?_, fun hn => ?_⟩
  · rw [pi_exW f0, h0, pi_and127 hK]
    refine ⟨fun ⟨hr0, hm⟩ => ?_, fun ⟨n, hn⟩ => ?_⟩
    · rw [show (64#32).toNat = 64 from rfl] at hm
      refine ⟨K / 128, ?_⟩
      have e : K = K / 128 * 128 + 64 := by omega
      rw [ex, hr0, add_zero]
      conv_lhs => rw [e]
      push_cast; ring
    · have := pi_grid ex hr (j := n * 128 + 64) (by rw [hn]; push_cast; ring)
      rw [show (64#32).toNat = 64 from rfl]
      exact ⟨this.1, by omega⟩
  · have low := pi_cos_low (onGrid_val hx) hn
    obtain ⟨a, b, c, d⟩ := pi_HL hok hcr m f 64#32 hK (pi_cos_eq ex) hr frh frl hrow hh0 hl hsum
      (pi_le70.trans low)
    exact ⟨a, b, c, d, pi_le70.trans low⟩

/-- At a multiple of `1/2`, the reduction's `k` is `64·j`. -/
private theorem pi_half {x r : ℝ} {K j : ℤ} {k : BitVec 32}
    (hK : (k.toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32) (ex : x = K / 128 + r)
    (hr : |r| ≤ 1 / 256 + 1 / 2 ^ 22) (hj : x = j / 2) :
    r = 0 ∧ (k.toNat : ℤ) % 2 ^ 32 = 64 * j % 2 ^ 32 := by
  have := pi_grid ex hr (j := 64 * j) (by rw [hj]; push_cast; ring)
  exact ⟨this.1, by rw [hK, this.2]⟩

/-- **`tan(πx)`** off the multiples of `1/2`, or exact with `k = 64·j`, from `2^-60`. -/
theorem tanpi_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (f : Bool)
    {x : Binary64} (hx : Fin64 x) (hlo : val x = 0 ∨ 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 27) :
    (piExW (piAnyRed m f x).2.1 (piAnyRed m f x).1 63#32 0#32 = 0#64 ↔ ∃ j : ℤ, val x = j / 2) ∧
    (∀ j : ℤ, val x = j / 2 → ((piAnyRed m f x).1.toNat : ℤ) % 2 ^ 32 = 64 * j % 2 ^ 32) ∧
    ((∀ j : ℤ, 2 * val x ≠ j) →
      ∀ q : Binary64 × Binary64, q = (if f then qtDD m else qtNf m) (piHL T.ws m f x 0#32).1
          (piHL T.ws m f x 0#32).2 (piHL T.ws m f x 64#32).1 (piHL T.ws m f x 64#32).2 →
      Fin64 q.1 ∧ Fin64 q.2 ∧
        |val q.1 + val q.2 - Real.tan (Real.pi * val x)| ≤
          673 / 2 ^ 69 * |Real.tan (Real.pi * val x)| ∧
        |val q.2| ≤ 1 / 2 ^ 45 * |Real.tan (Real.pi * val x)| ∧
        1 / 2 ^ 70 ≤ |Real.tan (Real.pi * val x)| ∧ |Real.tan (Real.pi * val x)| ≤ 2 ^ 70) := by
  obtain ⟨K, r, rl, hK, ex, hr, f0, h0, frh, frl, hrow, hh0, hl, hsum⟩ := pi_red m f hx hlo hhi
  refine ⟨?_, fun j hj => (pi_half hK ex hr hj).2, fun hn => ?_⟩
  · rw [pi_exW f0, h0, pi_and63 hK]
    refine ⟨fun ⟨hr0, hm⟩ => ⟨K / 64, ?_⟩, fun ⟨j, hj⟩ => ?_⟩
    · have e : K = K / 64 * 64 := by omega
      rw [ex, hr0, add_zero]
      conv_lhs => rw [e]
      push_cast; ring
    · have := pi_grid ex hr (j := 64 * j) (by rw [hj]; push_cast; ring)
      exact ⟨this.1, by omega⟩
  · have s1 := pi_sin_low (onGrid_val hx)
      (pi_nz hlo (fun h => hn 0 (by rw [h, mul_zero, Int.cast_zero])))
      (fun n h => hn (2 * n) (by rw [h]; push_cast; ring))
    have c1 := pi_cos_low (onGrid_val hx)
      (fun n h => hn (2 * n + 1) (by rw [h]; push_cast; ring))
    obtain ⟨f1, g1, a1, b1⟩ := pi_HL hok hcr m f 0#32 hK (pi_sin_eq ex) hr frh frl hrow hh0 hl hsum
      (pi_le70.trans s1)
    obtain ⟨f2, g2, a2, b2⟩ := pi_HL hok hcr m f 64#32 hK (pi_cos_eq ex) hr frh frl hrow hh0 hl hsum
      (pi_le70.trans c1)
    have sb := Real.abs_sin_le_one (Real.pi * val x)
    have cb := Real.abs_cos_le_one (Real.pi * val x)
    intro q hq
    have key : Fin64 q.1 ∧ Fin64 q.2 ∧
        |val q.1 + val q.2 - Real.sin (Real.pi * val x) / Real.cos (Real.pi * val x)| ≤
          673 / 2 ^ 69 * |Real.sin (Real.pi * val x) / Real.cos (Real.pi * val x)| ∧
        |val q.2| ≤ 1 / 2 ^ 45 * |Real.sin (Real.pi * val x) / Real.cos (Real.pi * val x)| := by
      subst hq
      cases f with
      | true =>
        exact qtDD_spec m f1 g1 f2 g2 (pi_le70.trans s1) sb (pi_le70.trans c1) cb a1 b1 a2 b2
      | false =>
        exact qtNf_spec m f1 g1 f2 g2 (pi_le70.trans s1) sb (pi_le70.trans c1) cb a1 b1 a2 b2
    obtain ⟨fq, ft, e1, e2⟩ := key
    rw [← Real.tan_eq_sin_div_cos] at e1 e2
    have c0 : 0 < |Real.cos (Real.pi * val x)| := lt_of_lt_of_le (by norm_num) c1
    have et : |Real.tan (Real.pi * val x)| =
        |Real.sin (Real.pi * val x)| / |Real.cos (Real.pi * val x)| := by
      rw [Real.tan_eq_sin_div_cos, abs_div]
    refine ⟨fq, ft, e1, e2, ?_, ?_⟩
    · rw [et, le_div_iff₀ c0]; linarith only [s1, cb]
    · rw [et, div_le_iff₀ c0]; linarith only [c1, sb]

/-! ## The faithful functions -/

theorem pi_word_tiny {x : Binary64} (h : alt64Cond wAnPiTiny x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52 ∧
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
  unfold alt64Cond at h
  rw [word64_abs_toNat] at h
  refine ⟨h, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

theorem pi_int_zero {x : Binary64} (hs : |val x| < 1 / 2 ^ 60) {n : ℤ} (hn : val x = n) :
    n = 0 ∧ val x = 0 := by
  have h : |(n : ℝ)| < 1 := by rw [← hn]; exact hs.trans (by norm_num)
  have : |n| < 1 := by exact_mod_cast h
  have h0 := Int.abs_lt_one_iff.1 this
  exact ⟨h0, by rw [hn, h0, Int.cast_zero]⟩

theorem pi_tiny_zero {x : Binary64} (hx : Fin64 x) (h : alt64Cond wAnPiTiny x)
    (h0 : val x = 0) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
      (tinyWordZ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat) : Binary64) =
      zeroOf64 x := by
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := an_word_of_val_zero hx h0
  rw [(pi_word_tiny h).2, tinyWordZ_zero hw]
  unfold zeroOf64
  have := toNatBits_lt64 x
  exact toNatBits_ofNatBits64 _ (by omega)

theorem piZero_word (x : Binary64) :
    ExecFloat.Binary.toNatBits (piZero x) = zeroOf64 x := by
  unfold piZero zeroOf64
  have hw := toNatBits_lt64 x
  have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat =
      ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    change _ &&& (2 ^ 63) = _
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases (show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 ∨
      ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega) with h | h <;> rw [h] <;> rfl
  rw [e]
  exact toNatBits_ofNatBits64 _ (by omega)

/-- **`sinpi` in the directed modes**: faithful off the integers, the signed zero at them. -/
theorem sinpiAnyF_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hc : alt64Cond wAnPiHi x) :
    ((∀ n : ℤ, val x ≠ n) → Fin64 (sinpiAnyF T.ws m x) ∧
      |val (sinpiAnyF T.ws m x) - Real.sin (Real.pi * val x)| ≤
        ulp (Real.sin (Real.pi * val x))) ∧
    (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (sinpiAnyF T.ws m x) = zeroOf64 x) := by
  obtain ⟨hx, hhi⟩ := piHi_cond hc
  unfold sinpiAnyF
  by_cases h : alt64Cond wAnPiTiny x
  · rw [ite_eq_left h]
    have hs := (piTiny_cond hx).1 h
    refine ⟨fun _ => ?_, fun n hn => ?_⟩
    · have w := pi_word_tiny h
      rw [w.2]
      exact anTinyZ_sin hx w.1 hs
    · exact pi_tiny_zero hx h (pi_int_zero hs hn).2
  · rw [ite_eq_right h]
    obtain ⟨ex, val_⟩ := sinpi_near hok hcr m true hx (.inr ((piTiny_cond hx).2 h)) hhi
    refine ⟨fun hn => ?_, fun n hn => ?_⟩
    · rw [ite_eq_right (show ¬ _ from fun e => by
        obtain ⟨n, h⟩ := ex.1 e; exact hn n h)]
      obtain ⟨f1, f2, e1, e2, low⟩ := val_ hn
      exact pi_fix hm f1 f2 (e1.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
        e2 low ((Real.abs_sin_le_one _).trans (by norm_num))
    · rw [ite_eq_left (ex.2 ⟨n, hn⟩)]
      exact piZero_word x

theorem pi_one : Fin64 (ExecFloat.Binary.ofNatBits wAnOne : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wAnOne : Binary64) = 1 := by
  have := of_decodes (w := wAnOne) (q := 1) (by decide +kernel)
  push_cast at this; exact this

/-- `cos(πx)` is just below 1 for `|x| < 2^-30`. -/
theorem pi_cos_tiny {x : ℝ} (h : |x| < 1 / 2 ^ 30) :
    1 - 1 / 2 ^ 56 ≤ Real.cos (Real.pi * x) ∧ Real.cos (Real.pi * x) ≤ 1 ∧
      (x ≠ 0 → Real.cos (Real.pi * x) < 1) := by
  have hpi0 := Real.pi_pos
  have hy : |Real.pi * x| ≤ 4 * (1 / 2 ^ 30) := by
    rw [abs_mul, abs_of_pos hpi0]
    exact mul_le_mul Real.pi_le_four h.le (abs_nonneg _) (by norm_num)
  have c1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * x)
  have c2 : (Real.pi * x) ^ 2 ≤ (4 * (1 / 2 ^ 30)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  refine ⟨by linarith only [c1, c2], Real.cos_le_one _, fun h0 => ?_⟩
  refine lt_of_le_of_ne (Real.cos_le_one _) fun e => ?_
  have h2 : |Real.pi * x| < 2 * Real.pi :=
    hy.trans_lt (lt_of_lt_of_le (by norm_num : (4 : ℝ) * (1 / 2 ^ 30) < 2 * 3)
      (mul_le_mul_of_nonneg_left Real.pi_gt_three.le (by norm_num)))
  have := (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.1 h2).1 (abs_lt.1 h2).2).1 e
  rcases mul_eq_zero.1 this with h3 | h3
  · exact hpi0.ne' h3
  · exact h0 h3

/-- **`cospi` in the directed modes**: faithful off the half-integers, `+0` at them. -/
theorem cospiAnyF_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hc : alt64Cond wAnPiHi x) :
    ((∀ n : ℤ, val x ≠ n + 1 / 2) → Fin64 (cospiAnyF T.ws m x) ∧
      |val (cospiAnyF T.ws m x) - Real.cos (Real.pi * val x)| ≤
        ulp (Real.cos (Real.pi * val x))) ∧
    (∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (cospiAnyF T.ws m x) = 0) := by
  obtain ⟨hx, hhi⟩ := piHi_cond hc
  unfold cospiAnyF
  by_cases h : alt64Cond wAnCosTiny x
  · rw [ite_eq_left h]
    have hs := (piCos_cond hx).1 h
    refine ⟨fun _ => ⟨pi_one.1, ?_⟩, fun n hn => ?_⟩
    · obtain ⟨c1, c2, -⟩ := pi_cos_tiny hs
      rw [pi_one.2]
      have u := ulp_ge (Real.cos (Real.pi * val x))
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num,
        abs_of_nonneg (by linarith only [c1] : 0 ≤ Real.cos (Real.pi * val x))] at u
      rw [abs_of_nonneg (by linarith only [c2])]
      linarith only [u, c1]
    · exfalso
      have h1 : |((2 * n + 1 : ℤ) : ℝ)| < 1 := by
        have e : ((2 * n + 1 : ℤ) : ℝ) = 2 * val x := by rw [hn]; push_cast; ring
        rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hs]
      have : |2 * n + 1| < 1 := by exact_mod_cast h1
      have := Int.abs_lt_one_iff.1 this
      omega
  · rw [ite_eq_right h]
    have hlo : 1 / 2 ^ 60 ≤ |val x| := le_trans (by norm_num) ((piCos_cond hx).2 h)
    obtain ⟨ex, val_⟩ := cospi_near hok hcr m true hx (.inr hlo) hhi
    refine ⟨fun hn => ?_, fun n hn => ?_⟩
    · rw [ite_eq_right (show ¬ _ from fun e => by
        obtain ⟨n, h⟩ := ex.1 e; exact hn n h)]
      obtain ⟨f1, f2, e1, e2, low⟩ := val_ hn
      exact pi_fix hm f1 f2 (e1.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
        e2 low ((Real.abs_cos_le_one _).trans (by norm_num))
    · rw [ite_eq_left (ex.2 ⟨n, hn⟩)]
      exact toNatBits_ofNatBits64 0 (by norm_num)

/-- The word of a pole or a zero of `tan(πx)` at `x = j/2`. -/
theorem pi_tanW {x : Binary64} {k : BitVec 32} {j : ℤ}
    (hk : (k.toNat : ℤ) % 2 ^ 32 = 64 * j % 2 ^ 32) :
    (∀ n : ℤ, j = 2 * n → (piTanW x k).toNat =
      (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
    (∀ n : ℤ, j = 2 * n + 1 → (piTanW x k).toNat =
      0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63) := by
  have hw := toNatBits_lt64 x
  have hkl := k.isLt
  have h64 : (k &&& 64#32).toNat = k.toNat / 64 % 2 * 64 := by
    rw [BitVec.toNat_and]
    change k.toNat &&& 2 ^ 6 = _
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rw [show k.toNat / 64 = k.toNat / 2 ^ 6 by norm_num]
    rcases Nat.mod_two_eq_zero_or_one (k.toNat / 2 ^ 6) with h | h <;> rw [h] <;> rfl
  have hs : ((k.setWidth 64 <<< 56) &&& 0x8000000000000000#64).toNat =
      k.toNat / 128 % 2 * 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show k.toNat < 2 ^ 64 by omega)]
    change _ &&& (2 ^ 63) = _
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    have e : k.toNat * 2 ^ 56 % 2 ^ 64 / 2 ^ 63 = k.toNat / 128 % 2 := by
      rw [show (2 : ℕ) ^ 64 = 256 * 2 ^ 56 by norm_num, Nat.mul_mod_mul_right,
        show (2 : ℕ) ^ 63 = 128 * 2 ^ 56 by norm_num, Nat.mul_div_mul_right _ _ (by positivity)]
      omega
    rcases Nat.mod_two_eq_zero_or_one (k.toNat / 128) with h | h <;> rw [e, h] <;> rfl
  have sx : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat =
      ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    change _ &&& (2 ^ 63) = _
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases (show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 ∨
      ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega) with h | h <;> rw [h] <;> rfl
  have hsg : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 ∨
      ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 := by omega
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have e1 : k &&& 64#32 = 0#32 := by
      rw [← BitVec.toNat_inj, h64, show (0#32).toNat = 0 from rfl]; omega
    have e2 : k.toNat / 128 % 2 = n.natAbs % 2 := by omega
    unfold piTanW
    rw [ite_eq_left e1, BitVec.toNat_xor, sx, hs, e2]
    rcases hsg with h | h <;> rcases Nat.mod_two_eq_zero_or_one n.natAbs with h' | h' <;>
      rw [h, h', Nat.add_mod, h'] <;> rfl
  · have e1 : k &&& 64#32 ≠ 0#32 := by
      rw [Ne, ← BitVec.toNat_inj, h64, show (0#32).toNat = 0 from rfl]; omega
    have e2 : k.toNat / 128 % 2 = n.natAbs % 2 := by omega
    unfold piTanW
    rw [ite_eq_right e1, BitVec.toNat_xor, hs, e2]
    rcases Nat.mod_two_eq_zero_or_one n.natAbs with h' | h' <;> rw [h'] <;> rfl

/-- **`tanpi` in the directed modes**: faithful off the multiples of `1/2`, the signed zeros and
poles at them. -/
theorem tanpiAnyF_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hc : alt64Cond wAnPiHi x) :
    ((∀ n : ℤ, 2 * val x ≠ n) → Fin64 (tanpiAnyF T.ws m x) ∧
      |val (tanpiAnyF T.ws m x) - Real.tan (Real.pi * val x)| ≤
        ulp (Real.tan (Real.pi * val x))) ∧
    (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (tanpiAnyF T.ws m x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
    (∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (tanpiAnyF T.ws m x) =
      0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63) := by
  obtain ⟨hx, hhi⟩ := piHi_cond hc
  unfold tanpiAnyF
  by_cases h : alt64Cond wAnPiTiny x
  · rw [ite_eq_left h]
    have hs := (piTiny_cond hx).1 h
    refine ⟨fun _ => ?_, fun n hn => ?_, fun n hn => ?_⟩
    · have w := pi_word_tiny h
      rw [w.2]
      exact anTinyZ_tan hx w.1 hs
    · obtain ⟨n0, x0⟩ := pi_int_zero hs hn
      rw [pi_tiny_zero hx h x0, n0]
      unfold zeroOf64
      have := toNatBits_lt64 x
      rw [Int.natAbs_zero, add_zero, Nat.mod_eq_of_lt (show _ < 2 by omega)]
    · exfalso
      have h1 : |((2 * n + 1 : ℤ) : ℝ)| < 1 := by
        have e : ((2 * n + 1 : ℤ) : ℝ) = 2 * val x := by rw [hn]; push_cast; ring
        rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hs]
      have : |2 * n + 1| < 1 := by exact_mod_cast h1
      have := Int.abs_lt_one_iff.1 this
      omega
  · rw [ite_eq_right h]
    obtain ⟨ex, hk, val_⟩ := tanpi_near hok hcr m true hx (.inr ((piTiny_cond hx).2 h)) hhi
    have exact_ : ∀ j : ℤ, val x = j / 2 →
        ExecFloat.Binary.toNatBits
          (if piExW (piAnyRed m true x).2.1 (piAnyRed m true x).1 63#32 0#32 = 0#64 then
            (ExecFloat.Binary.ofNatBits (piTanW x (piAnyRed m true x).1).toNat : Binary64)
          else fixDD m (piQT T.ws m x).1 (piQT T.ws m x).2) =
        (piTanW x (piAnyRed m true x).1).toNat := by
      intro j hj
      rw [ite_eq_left (ex.2 ⟨j, hj⟩)]
      exact toNatBits_ofNatBits64 _ (BitVec.isLt _)
    refine ⟨fun hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
    · rw [ite_eq_right (show ¬ _ from fun e => by
        obtain ⟨j, h⟩ := ex.1 e; exact hn j (by rw [h]; ring))]
      obtain ⟨f1, f2, e1, e2, low, up⟩ := val_ hn (piQT T.ws m x) rfl
      exact pi_fix hm f1 f2 e1 (e2.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (abs_nonneg _))) low up
    · have hj : val x = ((2 * n : ℤ) : ℝ) / 2 := by rw [hn]; push_cast; ring
      rw [exact_ _ hj]
      exact (pi_tanW (hk _ hj)).1 n rfl
    · have hj : val x = ((2 * n + 1 : ℤ) : ℝ) / 2 := by rw [hn]; push_cast; ring
      rw [exact_ _ hj]
      exact (pi_tanW (hk _ hj)).2 n rfl

end Mathri.Pi
