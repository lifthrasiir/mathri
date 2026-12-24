/-
The reduction of the fast shells of the binary64 `sinpi`, `cospi` and `tanpi` (`Mathri.Pi.F64.Fast`) on
`2^-60 ≤ |x| < 2^43`, on `x` itself, sign included: one addition of a shifter gives `t128 = x - K/128`
exactly (`ppRed45_spec`). Also the exact points, and the lower bounds of `|sin(πx)|` and `|cos(πx)|` for
signed `x`.
-/
module

public import Mathri.Pi.F64.Fn
public import Mathri.Pi.F64.Red
public import Mathri.Pi.F64.Spec
public import Mathri.Pi.F64.CR.Fn
public import Mathri.Pi.F64.CR.Spec
public import Mathri.Pi.F64.CR.NoFma
public import Mathri.Pi.F64.NoFma
public import Mathri.Pi.F64.NoFma.Red
public import Mathri.Pi.F64.NoFma.Short
public import Mathri.Pi.F64.IN.Fn
public import Mathri.Pi.F64.IN.Spec
public import Mathri.Pi.F64.IN.NoFma
import Mathri.Real.PiBounds
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Cos Mathri.F64 Mathri.NoFma Mathri.TMD FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Constants -/

/-- `1.5·2^45` (`52776558133248`), shifter with ulp `2^-7 = 1/128`. -/
def wC45 : Nat := 0x42c8000000000000
/-- `128·wP2`, the low part of `π` matching `wPI = 128·wP1`. -/
def wPI2 : Nat := 0x3ca1a62633145c07
/-- Fast-path range `2^-60 ≤ |x| < 2^43` (`ax - 0x3c30000000000000 < 0x0670000000000000`). -/
def wLoPi : BitVec 64 := 0x3c30000000000000#64
def wSpanPi : BitVec 64 := 0x0670000000000000#64

theorem ppFastConsts :
    (Fin64 (ExecFloat.Binary.ofNatBits wC45 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wC45 : Binary64) = (52776558133248 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wPI2 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wPI2 : Binary64) = (4967757600021511 / 2 ^ 105 : ℚ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

/-! ## Signed reduction and double-doubles scaled by 128 -/

/-- Single-shifter reduction of signed `x`: `(t128, x + 1.5·2^45)`. -/
def ppRed45 (x : Binary64) : Binary64 × Binary64 :=
  let C : Binary64 := ExecFloat.Binary.ofNatBits wC45
  let kf := x + C
  (x - (kf - C), kf)

/-- `t128·π` as a double-double with FMA. -/
def ppRH128 (t : Binary64) : Binary64 := t * ExecFloat.Binary.ofNatBits wPI
def ppRL128 (t : Binary64) : Binary64 :=
  ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wPI2)
    (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wPI) (-ppRH128 t))

def ppDD128 (t : Binary64) : Binary64 × Binary64 := (ppRH128 t, ppRL128 t)

/-- `t128·π` as a double-double without FMA. -/
def ppnDD128 (t : Binary64) : Binary64 × Binary64 :=
  let PI : Binary64 := ExecFloat.Binary.ofNatBits wPI
  let p := hi PI 27 * hi t 26
  let l := (hi PI 27 * (t - hi t 26) + (PI - hi PI 27) * t) + t * ExecFloat.Binary.ofNatBits wPI2
  let rh := p + l
  (rh, (p - rh) + l)

/-- `t128·π` as a single product + `-0`, without FMA. -/
def ppn1DD128 (t : Binary64) : Binary64 × Binary64 :=
  (t * ExecFloat.Binary.ofNatBits wPI, ExecFloat.Binary.ofNatBits wNZ)

/-- Exact value at `t128 = 0 ∧ (i & 63) = 0` for signed `x`. -/
def ppExactVal (cos : Bool) (ux : BitVec 64) (i : BitVec 32) : Binary64 :=
  if cos then
    ExecFloat.Binary.ofNatBits ((ppTab .cos).getD (((i >>> 6) &&& 3#32).toNat % 4) 0).toNat
  else if (i &&& 64#32) = 0#32 then
    ExecFloat.Binary.ofNatBits (ux &&& 0x8000000000000000#64).toNat
  else
    ExecFloat.Binary.ofNatBits ((ppTab .sin).getD (((i >>> 6) &&& 3#32).toNat % 4) 0).toNat

/-! ## Proof of the signed single-shifter reduction -/

theorem ax_fast_iff {x : Binary64} (hx : Fin64 x) :
    let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
    ((ax - wLoPi).toNat < wSpanPi.toNat) ↔
      ((2 : ℝ) ^ (-60 : ℤ) ≤ |val x| ∧ |val x| < 2 ^ 43) := by
  intro ax
  have hw := toNatBits_lt64 x
  have hax : ax.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hax_lt : ax.toNat < 2 ^ 63 := by rw [hax]; exact Nat.mod_lt _ (by norm_num)
  have hsub : (ax - wLoPi).toNat < wSpanPi.toNat ↔
      0x3c30000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x42a0000000000000 := by
    rw [BitVec.toNat_sub, hax, show wLoPi.toNat = 0x3c30000000000000 from rfl,
      show wSpanPi.toNat = 0x0670000000000000 from rfl]
    have : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
    omega
  rw [hsub]
  -- Compare `ax` against `2^-60` (`0x3c30000000000000`) and `2^43` (`0x42a0000000000000`)
  have hlo_iff : 0x3c30000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ↔
      (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| := by
    have h1 := word_cmp hx (c := 0x3c30000000000000) (by norm_num)
    have wc : wordAbs 0x3c30000000000000 = (2 : ℝ) ^ (-60 : ℤ) := by unfold wordAbs; norm_num
    rw [wc] at h1
    constructor
    · intro h
      rcases eq_or_lt_of_le h with heq | hlt
      · exact le_of_eq (h1.2.1 heq.symm).symm
      · exact (h1.2.2 hlt).le
    · intro h; by_contra hc; push Not at hc; linarith only [h1.1 hc, h]
  have hhi_iff : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x42a0000000000000 ↔ |val x| < 2 ^ 43 := by
    have h1 := word_cmp hx (c := 0x42a0000000000000) (by norm_num)
    have wc : wordAbs 0x42a0000000000000 = (2 : ℝ) ^ 43 := by unfold wordAbs; norm_num
    rw [wc] at h1
    constructor
    · exact h1.1
    · intro h; by_contra hc; push Not at hc
      rcases eq_or_lt_of_le hc with heq | hlt
      · linarith only [h1.2.1 heq.symm, h]
      · linarith only [h1.2.2 hlt, h]
  rw [hlo_iff, hhi_iff]

/-- Two finite normal binary64 values with the same real value have the same word. -/
theorem toNatBits_eq_of_val_eq_normal {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (hb_norm : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits b % 2 ^ 63) (hv : val a = val b) :
    ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b := by
  have ha_lt := toNatBits_lt64 a
  have hb_lt := toNatBits_lt64 b
  have hvb_abs : |val b| = wordAbs (ExecFloat.Binary.toNatBits b % 2 ^ 63) := by
    rw [val_word fb hb_norm, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
  have hcm := word_cmp fa hb_norm
  have hmag : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits b % 2 ^ 63 := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits a % 2 ^ 63) (ExecFloat.Binary.toNatBits b % 2 ^ 63) with h | h | h
    · exfalso; have := hcm.1 h; rw [hv, hvb_abs] at this; exact lt_irrefl _ this
    · exact h
    · exfalso; have := hcm.2.2 h; rw [hv, hvb_abs] at this; exact lt_irrefl _ this
  have ha_norm : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits a % 2 ^ 63 := hmag ▸ hb_norm
  have hsa := sign_word fa ha_norm
  have hsb := sign_word fb hb_norm
  have hsign : ExecFloat.Binary.toNatBits a < 2 ^ 63 ↔ ExecFloat.Binary.toNatBits b < 2 ^ 63 := by
    constructor
    · intro h; by_contra hc; have h1 := hsa.1 h; have h2 := hsb.2 (by omega); linarith only [hv, h1, h2]
    · intro h; by_contra hc; have h1 := hsb.1 h; have h2 := hsa.2 (by omega); linarith only [hv, h1, h2]
  by_cases hs : ExecFloat.Binary.toNatBits a < 2 ^ 63
  · have hs' := hsign.1 hs; omega
  · have hs' : ¬ ExecFloat.Binary.toNatBits b < 2 ^ 63 := mt hsign.2 hs; omega

/-- **The single-shifter reduction on signed `x` (`2^-60 ≤ |x| < 2^43`)**:
exact `t128 = x - K/128`, `|t128| ≤ 1/256`, `i ≡ K (mod 256)`, and `128·t128` is a multiple of `2^-105`. -/
theorem ppRed45_spec {x : Binary64} (hx : Fin64 x) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x|)
    (hhi : |val x| < 2 ^ 43) :
    let t128 := (ppRed45 x).1
    let kf := (ppRed45 x).2
    let i := ppIdx kf
    ∃ K : ℤ, |K| ≤ 2 ^ 50 ∧ (i.toNat : ℤ) % 256 = K % 256 ∧
      Fin64 t128 ∧ val t128 = val x - (K : ℝ) / 128 ∧ |val t128| ≤ 1 / 256 ∧
      ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ) := by
  intro t128 kf i
  obtain ⟨⟨hCf, hCv⟩, -⟩ := ppFastConsts
  push_cast at hCv
  set C : Binary64 := ExecFloat.Binary.ofNatBits wC45
  have hX := abs_lt.1 hhi
  -- `kf = x + C45`
  have hkf_fin : Fin64 kf := add_fin hx hCf (by
    rw [hCv]; refine fin_le ?_; rw [abs_le]; constructor <;> linarith only [hX.1, hX.2])
  have hkf_val : val kf = Model.roundAt fmt (val x + 52776558133248) := by
    change val (x + C) = _; rw [add_val hkf_fin, hCv]
  -- `w = val x + 1.5·2^45 ∈ [2^45 + 2^43, 2^46 - 2^43)`, so rounding lands on `K/128 + 1.5·2^45`
  set w := val x + 52776558133248
  set K : ℤ := round (128 * val x)
  have hK_err : |128 * val x - (K : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hK_le : |K| ≤ 2 ^ 50 := by
    have h1 : |(K : ℝ)| < (2 : ℝ) ^ 50 + 1 := by
      have := abs_sub_abs_le_abs_sub (K : ℝ) (128 * val x)
      rw [abs_sub_comm] at this
      have h128 : |128 * val x| < 2 ^ 50 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith only [hhi]
      linarith only [this, hK_err, h128]
    rw [← Int.cast_abs] at h1
    have h2 : |K| < 2 ^ 50 + 1 := by exact_mod_cast h1
    omega
  -- Wait: `round (128 * val x)` might break halfway ties differently from `Model.roundAt fmt`!
  -- Extract `K` DIRECTLY from `Model.roundAt fmt w` using `onGrid_val hkf_fin` + `exists_int_of_le`!
  have hw_lo : (2 : ℝ) ^ (45 : ℤ) ≤ w := by dsimp only [w]; norm_num at hX ⊢; linarith only [hX.1]
  have hw_hi : w ≤ 2 ^ (46 : ℤ) - 2 ^ 43 := by dsimp only [w]; norm_num at hX ⊢; linarith only [hX.2]
  have hg45 : OnGrid ((2 : ℝ) ^ (45 : ℤ)) := by
    simpa using onGrid_of_int 1 45 (by norm_num) (by norm_num)
  have hgHi : OnGrid ((2 : ℝ) ^ (46 : ℤ) - 2 ^ 43) := by
    have := onGrid_of_int 7 43 (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have hkf_lo : (2 : ℝ) ^ (45 : ℤ) ≤ val kf := by
    rw [hkf_val]; exact rn_ge hg45 hw_lo
  have hkf_hi : val kf ≤ (2 : ℝ) ^ (46 : ℤ) - 2 ^ 43 := by
    rw [hkf_val]; exact rn_le hgHi hw_hi
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val hkf_fin) 45 (by
    rw [abs_of_nonneg (by linarith only [hkf_lo, show (0 : ℝ) < 2 ^ (45 : ℤ) by positivity])]; exact hkf_lo)
  -- `val kf = N * 2^(-7)` where `N = 3 * 2^51 + K`!
  set K' : ℤ := N - 3 * 2 ^ 51
  have hkf_K : val kf = (K' : ℝ) / 128 + 52776558133248 := by
    rw [hN, show N = K' + 3 * 2 ^ 51 by omega, show (45 - 52 : ℤ) = -7 by norm_num]
    push_cast; norm_num; ring
  have hN_err : |val kf - w| ≤ 1 / 256 := by
    have hgw : OnGrid ((round (128 * w) : ℤ) / 128 : ℝ) := by
      have hr : |(round (128 * w) : ℤ)| < 2 ^ 53 := by
        have h1 := abs_sub_round (128 * w)
        have h1' := abs_le.1 h1
        have hw_lo' : (0 : ℝ) < 128 * w := by dsimp only [w]; norm_num at hX ⊢; linarith only [hX.1]
        have hw_hi' : 128 * w < (2 : ℝ) ^ 53 - 1 := by dsimp only [w]; norm_num at hX ⊢; linarith only [hX.2]
        have h2 : |(round (128 * w) : ℝ)| < 2 ^ 53 := by
          rw [abs_lt]; constructor <;> linarith only [h1'.1, h1'.2, hw_lo', hw_hi']
        rw [← Int.cast_abs] at h2; exact_mod_cast h2
      have := onGrid_of_int (round (128 * w)) (-7) hr (by norm_num)
      convert this using 1; norm_num; ring
    have hnear := round_nearest hgw w
    rw [← hkf_val] at hnear
    have hr := abs_sub_round (128 * w)
    have hdiv : |((round (128 * w) : ℤ) : ℝ) / 128 - w| ≤ 1 / 256 := by
      rw [show ((round (128 * w) : ℤ) : ℝ) / 128 - w = -(128 * w - (round (128 * w) : ℝ)) / 128 by ring,
        abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
      linarith only [hr]
    exact hnear.trans hdiv
  have hK'_err : |val x - (K' : ℝ) / 128| ≤ 1 / 256 := by
    have : val x - (K' : ℝ) / 128 = -(val kf - w) := by rw [hkf_K]; dsimp only [w]; ring
    rw [this, abs_neg]; exact hN_err
  have hK'_le : |K'| ≤ 2 ^ 50 := by
    have h1 : |(K' : ℝ)| < (2 : ℝ) ^ 50 + 1 := by
      have h128 : |128 * val x - (K' : ℝ)| ≤ 1 / 2 := by
        have : 128 * val x - (K' : ℝ) = 128 * (val x - (K' : ℝ) / 128) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num)]; linarith only [hK'_err]
      have := abs_sub_abs_le_abs_sub (K' : ℝ) (128 * val x)
      rw [abs_sub_comm] at this
      have hx128 : |128 * val x| < 2 ^ 50 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith only [hhi]
      linarith only [this, h128, hx128]
    rw [← Int.cast_abs] at h1
    have h2 : |K'| < 2 ^ 50 + 1 := by exact_mod_cast h1
    omega
  -- `toNatBits kf` gives `i.toNat % 256 = K' % 256`
  have hidx : (i.toNat : ℤ) % 256 = K' % 256 := by
    -- `val kf = (2^52 + (2^51 + K')) * 2^(1068 - 1075)`, where `0 ≤ 2^51 + K' < 2^52`
    set F : ℕ := (2 ^ 51 + K').toNat
    have hF_eq : (F : ℤ) = 2 ^ 51 + K' := Int.toNat_of_nonneg (by rw [abs_le] at hK'_le; omega)
    have hF_lt : F < 2 ^ 52 := by rw [abs_le] at hK'_le; omega
    have hwb : ExecFloat.Binary.toNatBits kf = 1068 * 2 ^ 52 + F := by
      -- Compare `kf` against `ofNatBits (1068 * 2^52 + F)` via `val` (both positive normals!)
      have hlt : 1068 * 2 ^ 52 + F < 2 ^ 64 := by omega
      set b : Binary64 := ExecFloat.Binary.ofNatBits (1068 * 2 ^ 52 + F)
      have hbw : ExecFloat.Binary.toNatBits b = 1068 * 2 ^ 52 + F :=
        ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ hlt
      have fb : Fin64 b := fin_ofNatBits _ hlt (by omega)
      have vb : val b = ((2 ^ 52 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((1068 : ℤ) - 1075) := by
        have hv := val_of_word b fb (by rw [hbw]; omega)
        rw [hbw] at hv
        have h1 : (1068 * 2 ^ 52 + F) / 2 ^ 63 = 0 := by omega
        have h2 : (1068 * 2 ^ 52 + F) % 2 ^ 52 = F := by omega
        have h3 : (1068 * 2 ^ 52 + F) / 2 ^ 52 % 2048 = 1068 := by omega
        rw [h1, h2, h3] at hv; simpa using hv
      have hveq : val kf = val b := by
        rw [hkf_K, vb]
        have hF' : (F : ℝ) = (2 : ℝ) ^ 51 + (K' : ℝ) := by exact_mod_cast hF_eq
        push_cast; rw [hF']; norm_num; ring
      have hwb_eq := toNatBits_eq_of_val_eq_normal hkf_fin fb (by rw [hbw]; omega) hveq
      rw [hwb_eq, hbw]
    have hi_nat : i.toNat = (1068 * 2 ^ 52 + F) % 2 ^ 32 := by
      show ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits kf)).setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hwb,
        Nat.mod_eq_of_lt (by omega : 1068 * 2 ^ 52 + F < 2 ^ 64)]
    have hmod : i.toNat % 256 = F % 256 := by
      rw [hi_nat, Nat.mod_mod_of_dvd _ (by norm_num)]
      omega
    have hmodZ : (i.toNat : ℤ) % 256 = (F : ℤ) % 256 := by exact_mod_cast hmod
    rw [hmodZ, hF_eq]
    omega
  -- `kf - C45` is exact: `K' / 128`
  have hK'_grid : OnGrid ((K' : ℝ) / 128) := by
    have := onGrid_of_int K' (-7) (by rw [abs_le] at hK'_le; rw [abs_lt]; omega) (by norm_num)
    convert this using 1; norm_num; ring
  have hkfc_fin : Fin64 (kf - C) := sub_fin hkf_fin hCf (by
    rw [hkf_K, hCv]; refine fin_le ?_; rw [show (K' : ℝ) / 128 + 52776558133248 - 52776558133248 =
      (K' : ℝ) / 128 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
    have : |(K' : ℝ)| ≤ 2 ^ 50 := by rw [← Int.cast_abs]; exact_mod_cast hK'_le
    linarith only [this])
  have hkfc_val : val (kf - C) = (K' : ℝ) / 128 := by
    rw [sub_exact hkfc_fin (by rw [hkf_K, hCv]; simpa using hK'_grid), hkf_K, hCv]; ring
  -- `t128 = x - (kf - C45)` is exact and `128 * val t128 = z * 2^-105`
  have ht_grid_z : OnGrid (val x - (K' : ℝ) / 128) ∧ ∃ z : ℤ, 128 * (val x - (K' : ℝ) / 128) = z * 2 ^ (-105 : ℤ) := by
    by_cases hK0 : K' = 0
    · rw [hK0, Int.cast_zero, zero_div, sub_zero]
      refine ⟨onGrid_val hx, ?_⟩
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) (-60) hlo
      refine ⟨n, ?_⟩
      rw [hn, show (-60 - 52 : ℤ) = -112 by norm_num]
      rw [show (128 : ℝ) = 2 ^ (7 : ℤ) by norm_num, mul_left_comm, ← zpow_add₀ (by norm_num)]
      norm_num
    · have hK1 : (1 : ℝ) ≤ |(K' : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
      have hx_lo8 : (2 : ℝ) ^ (-8 : ℤ) ≤ |val x| := by
        have := abs_sub_abs_le_abs_sub ((K' : ℝ) / 128) (val x)
        rw [abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at this
        rw [show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num]
        linarith only [this, hK'_err, hK1]
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) (-8) hx_lo8
      have hdiff_eq : val x - (K' : ℝ) / 128 = ((n - K' * 2 ^ 53 : ℤ) : ℝ) * 2 ^ (-60 : ℤ) := by
        rw [hn, show (-8 - 52 : ℤ) = -60 by norm_num]; push_cast
        rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; ring
      have hbd_int : |n - K' * 2 ^ 53| < 2 ^ 53 := by
        have h1 : |((n - K' * 2 ^ 53 : ℤ) : ℝ)| ≤ 2 ^ 52 := by
          have hp : (0 : ℝ) < 2 ^ (-60 : ℤ) := by positivity
          rw [hdiff_eq, abs_mul, abs_of_pos hp] at hK'_err
          have : (1 : ℝ) / 256 = 2 ^ 52 * 2 ^ (-60 : ℤ) := by norm_num
          rw [this] at hK'_err; exact le_of_mul_le_mul_right hK'_err hp
        rw [← Int.cast_abs] at h1
        have h2 : |n - K' * 2 ^ 53| ≤ 2 ^ 52 := by exact_mod_cast h1
        omega
      refine ⟨hdiff_eq ▸ onGrid_of_int _ (-60) hbd_int (by norm_num),
        ⟨(n - K' * 2 ^ 53) * 2 ^ 52, ?_⟩⟩
      rw [hdiff_eq]; push_cast
      rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num,
        show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num]
      ring
  have ht_fin : Fin64 t128 := by
    change Fin64 (x - (kf - C))
    exact sub_fin hx hkfc_fin (by rw [hkfc_val]; exact fin_le (hK'_err.trans (by norm_num)))
  have ht_val : val t128 = val x - (K' : ℝ) / 128 := by
    have h1 : Fin64 (x - (kf - C)) := ht_fin
    change val (x - (kf - C)) = _
    rw [sub_exact h1 (by rw [hkfc_val]; exact ht_grid_z.1), hkfc_val]
  exact ⟨K', hK'_le, hidx, ht_fin, ht_val, ht_val ▸ hK'_err, ht_val ▸ ht_grid_z.2⟩

/-! ## Exact points and lower bounds for signed `x` -/

theorem sin_pi_lower64_signed {A : ℝ} (hg : OnGrid A) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |A|)
    (hn : ∀ n : ℤ, A ≠ n) : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * A)| := by
  rcases le_or_gt 0 A with hp | hneg
  · rw [abs_of_nonneg hp] at hlo
    exact sin_pi_lower64 hg hlo hn
  · have hg' : OnGrid (-A) := onGrid_neg hg
    rw [abs_of_neg hneg] at hlo
    have hn' : ∀ n : ℤ, -A ≠ n := fun n h => hn (-n) (by push_cast; linarith)
    have h := sin_pi_lower64 hg' hlo hn'
    rwa [mul_neg, Real.sin_neg, abs_neg] at h

theorem cos_pi_lower64_signed {A : ℝ} (hg : OnGrid A) (hn : ∀ n : ℤ, A ≠ n + 1 / 2) :
    1 / 2 ^ 61 ≤ |Real.cos (Real.pi * A)| := by
  rcases le_or_gt 0 A with hp | hneg
  · exact cos_pi_lower64 hg hp hn
  · have hg' : OnGrid (-A) := onGrid_neg hg
    have hn' : ∀ n : ℤ, -A ≠ n + 1 / 2 := fun n h => hn (-n - 1) (by push_cast; linarith)
    have h := cos_pi_lower64 hg' (by linarith) hn'
    rwa [mul_neg, Real.cos_neg] at h

/-- `ppExact t128 i` holds iff `2 * val x` is an integer, and when it holds `ppExactVal` gives the
exact IEEE 754 `sinpi` / `cospi` value. -/
theorem ppExact45_iff {t128 : Binary64} {i : BitVec 32} {K : ℤ} {x : Binary64}
    (ft : Fin64 t128) (vt : val t128 = val x - (K : ℝ) / 128) (hidx : (i.toNat : ℤ) % 256 = K % 256)
    (htb : |val t128| ≤ 1 / 256) :
    ppExact t128 i ↔ ∃ n : ℤ, 2 * val x = n := by
  have h1 : ppExact t128 i ↔ val t128 = 0 ∧ (i &&& 63#32).toNat = 0 := by
    unfold ppExact
    have hw := toNatBits_lt64 t128
    have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t128) &&& 0x7fffffffffffffff#64).toNat =
        ExecFloat.Binary.toNatBits t128 % 2 ^ 63 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hb : ((i &&& 63#32).setWidth 64).toNat = (i &&& 63#32).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (i &&& 63#32).isLt; omega)]
    have hor_zero : ∀ a b : ℕ, (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := fun a b => by
      constructor
      · intro h
        constructor <;> (apply Nat.eq_of_testBit_eq; intro k; have := congrArg (fun n => n.testBit k) h
                         simp [Nat.testBit_or] at this; rw [Nat.zero_testBit])
        · exact this.1
        · exact this.2
      · rintro ⟨rfl, rfl⟩; rfl
    have hor : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t128) &&& 0x7fffffffffffffff#64) |||
        (i &&& 63#32).setWidth 64).toNat < (1#64).toNat ↔
        ExecFloat.Binary.toNatBits t128 % 2 ^ 63 = 0 ∧ (i &&& 63#32).toNat = 0 := by
      rw [BitVec.toNat_or, ha, hb, show (1#64).toNat = 1 from rfl, Nat.lt_one_iff, hor_zero]
    rw [hor]
    have hz : ExecFloat.Binary.toNatBits t128 % 2 ^ 63 = 0 ↔ val t128 = 0 := by
      constructor
      · intro h
        have he : ExecFloat.Binary.toNatBits t128 / 2 ^ 52 % 2048 = 0 := by omega
        have hf : ExecFloat.Binary.toNatBits t128 % 2 ^ 52 = 0 := by omega
        rw [val_of_word_sub t128 he, hf]; simp
      · intro h; by_contra hc
        rcases eq_or_ne (ExecFloat.Binary.toNatBits t128 / 2 ^ 52 % 2048) 0 with he | he
        · have hf : ExecFloat.Binary.toNatBits t128 % 2 ^ 52 ≠ 0 := by omega
          rw [val_of_word_sub t128 he] at h
          have hpos : (0 : ℝ) < ((ExecFloat.Binary.toNatBits t128 % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := by
            have : (0 : ℝ) < (ExecFloat.Binary.toNatBits t128 % 2 ^ 52 : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hf
            positivity
          split_ifs at h <;> linarith only [h, hpos]
        · rw [val_of_word t128 ft he] at h
          have hpos : (0 : ℝ) < ((2 ^ 52 + ExecFloat.Binary.toNatBits t128 % 2 ^ 52 : ℕ) : ℝ) *
              2 ^ (((ExecFloat.Binary.toNatBits t128 / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by positivity
          split_ifs at h <;> linarith only [h, hpos]
    rw [hz]
  have h64 : (i &&& 63#32).toNat = 0 ↔ K % 64 = 0 := by
    rw [BitVec.toNat_and, show (63#32).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have : (i.toNat : ℤ) % 64 = K % 64 := by omega
    omega
  rw [h1, h64]
  constructor
  · rintro ⟨ht0, hK64⟩
    refine ⟨K / 64, ?_⟩
    have hKr : (K : ℝ) = 64 * ((K / 64 : ℤ) : ℝ) := by exact_mod_cast (by omega : K = 64 * (K / 64))
    have hvx : val x = (K : ℝ) / 128 := by linarith only [vt, ht0]
    rw [hvx, hKr]; ring
  · rintro ⟨n, hn⟩
    have hdiff : |(64 * (n : ℝ) - (K : ℝ)) / 128| ≤ 1 / 256 := by
      have : (64 * (n : ℝ) - (K : ℝ)) / 128 = val t128 := by rw [vt]; linarith only [hn]
      rw [this]; exact htb
    have hKeq : K = 64 * n := by
      have : |(64 * (n : ℝ) - (K : ℝ))| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at hdiff; linarith only [hdiff]
      have : |((64 * n - K : ℤ) : ℝ)| < 1 := by push_cast; linarith only [this]
      rw [← Int.cast_abs] at this
      have h1 : |64 * n - K| < 1 := by exact_mod_cast this
      rw [abs_lt] at h1; omega
    exact ⟨by rw [vt, hKeq]; push_cast; linarith only [hn], by omega⟩

theorem ppExactVal_spec (cos : Bool) {x t128 : Binary64} {i : BitVec 32} {K : ℤ}
    (_fx : Fin64 x) (ft : Fin64 t128) (vt : val t128 = val x - (K : ℝ) / 128)
    (hidx : (i.toNat : ℤ) % 256 = K % 256) (htb : |val t128| ≤ 1 / 256)
    (hex : ppExact t128 i) :
    let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
    let r := ppExactVal cos ux i
    (cos = false →
      ((∀ n : ℤ, val x ≠ n) → Fin64 r ∧ val r = Real.sin (Real.pi * val x)) ∧
      (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits r = zeroOf64 x)) ∧
    (cos = true →
      ((∀ n : ℤ, val x ≠ n + 1 / 2) → Fin64 r ∧ val r = Real.cos (Real.pi * val x)) ∧
      (∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits r = 0)) := by
  intro ux r
  obtain ⟨n, hn⟩ := (ppExact45_iff ft vt hidx htb).1 hex
  have hKeq : K = 64 * n := by
    have : |(64 * (n : ℝ) - (K : ℝ)) / 128| ≤ 1 / 256 := by
      have : (64 * (n : ℝ) - (K : ℝ)) / 128 = val t128 := by rw [vt]; linarith only [hn]
      rw [this]; exact htb
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at this
    have : |((64 * n - K : ℤ) : ℝ)| < 1 := by push_cast; linarith only [this]
    rw [← Int.cast_abs] at this
    have h1 : |64 * n - K| < 1 := by exact_mod_cast this
    rw [abs_lt] at h1; omega
  have hq : (((i >>> 6) &&& 3#32).toNat : ℤ) = n % 4 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (3#32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have : (i.toNat : ℤ) % 256 = (64 * n) % 256 := by rw [hidx, hKeq]
    omega
  have h64 : (i &&& 64#32) = 0#32 ↔ n % 2 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and, show (64#32).toNat = 64 from rfl,
      show (0#32).toNat = 0 from rfl]
    have : (i.toNat : ℤ) % 256 = (64 * n) % 256 := by rw [hidx, hKeq]
    have hbit : i.toNat &&& 64 = (i.toNat / 64 % 2) * 64 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.mul_comm _ 64, show (64 : ℕ) = 2 ^ 6 from rfl,
        Nat.testBit_two_pow, Nat.testBit_two_pow_mul]
      by_cases hk : 6 = k
      · subst hk
        simp only [Nat.sub_self, Nat.testBit_zero, Nat.mod_mod, decide_true, Bool.and_true,
          ge_iff_le, le_refl, Bool.true_and]
        rw [← Nat.testBit_zero, Nat.testBit_div_two_pow, Nat.zero_add]
      · by_cases hk6 : 6 ≤ k
        · have hlt2 : (i.toNat / 2 ^ 6 % 2) < 2 ^ (k - 6) :=
            lt_of_lt_of_le (Nat.mod_lt (i.toNat / 2 ^ 6) (by norm_num : 0 < 2))
              (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ k - 6))
          have htb0 : (i.toNat / 2 ^ 6 % 2).testBit (k - 6) = false := Nat.testBit_eq_false_of_lt hlt2
          simp only [hk, hk6, htb0, decide_false, Bool.and_false, decide_true]
        · simp only [hk, hk6, decide_false, Bool.and_false, Bool.false_and]
    rw [hbit]; omega
  have hux_sgn : (ux &&& 0x8000000000000000#64).toNat = zeroOf64 x := by
    have hw := toNatBits_lt64 x
    have hz64 : zeroOf64 x = (ExecFloat.Binary.toNatBits x / 2 ^ 63) * 2 ^ 63 := rfl
    rw [hz64]
    show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.mul_comm _ (2 ^ 63), Nat.testBit_two_pow, Nat.testBit_two_pow_mul]
    by_cases hk : 63 = k
    · subst hk
      simp only [Nat.sub_self, Nat.testBit_div_two_pow, Nat.zero_add, decide_true, Bool.and_true,
        ge_iff_le, le_refl, Bool.true_and]
    · by_cases hk63 : 63 ≤ k
      · have h2 : (ExecFloat.Binary.toNatBits x / 2 ^ 63).testBit (k - 63) = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show ExecFloat.Binary.toNatBits x / 2 ^ 63 < 2 ^ 1 by omega)
            (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)))
        simp only [hk, hk63, h2, decide_false, Bool.and_false, decide_true]
      · simp only [hk, hk63, decide_false, Bool.and_false, Bool.false_and]
  have h1f : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := wOne64_spec
  have hm1f : Fin64 (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) = -1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  constructor
  · intro hcf
    have hr : r = if (i &&& 64#32) = 0#32 then
        ExecFloat.Binary.ofNatBits (ux &&& 0x8000000000000000#64).toNat
      else ExecFloat.Binary.ofNatBits ((ppTab .sin).getD (((i >>> 6) &&& 3#32).toNat % 4) 0).toNat := by
      simp [r, ppExactVal, hcf]
    constructor
    · intro hni
      have hodd : n % 2 ≠ 0 := fun hev => hni (n / 2) (by
        have : n = 2 * (n / 2) := by omega
        rw [this] at hn; push_cast at hn; linarith only [hn])
      have hne64 : ¬ (i &&& 64#32) = 0#32 := by rw [h64]; exact hodd
      rw [hr]; simp only [hne64, ↓reduceIte]
      have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases hn4 with h1 | h3
      · have hi1 : ((i >>> 6) &&& 3#32).toNat = 1 := by omega
        rw [hi1, show ((ppTab .sin).getD (1 % 4) 0).toNat = 0x3ff0000000000000 from rfl]
        refine ⟨h1f.1, ?_⟩
        rw [h1f.2]
        have hx : val x = 2 * ((n / 4 : ℤ) : ℝ) + 1 / 2 := by
          have : n = 4 * (n / 4) + 1 := by omega
          rw [this] at hn; push_cast at hn; linarith only [hn]
        rw [hx, show Real.pi * (2 * ((n / 4 : ℤ) : ℝ) + 1 / 2) =
          Real.pi / 2 + ((n / 4 : ℤ) : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
      · have hi3 : ((i >>> 6) &&& 3#32).toNat = 3 := by omega
        rw [hi3, show ((ppTab .sin).getD (3 % 4) 0).toNat = 0xbff0000000000000 from rfl]
        refine ⟨hm1f.1, ?_⟩
        rw [hm1f.2]
        have hx : val x = 2 * ((n / 4 : ℤ) : ℝ) + 3 / 2 := by
          have : n = 4 * (n / 4) + 3 := by omega
          rw [this] at hn; push_cast at hn; linarith only [hn]
        rw [hx, show Real.pi * (2 * ((n / 4 : ℤ) : ℝ) + 3 / 2) =
          Real.pi / 2 + Real.pi + ((n / 4 : ℤ) : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    · intro m hm
      have hn2 : n = 2 * m := by
        have : (n : ℝ) = (2 * m : ℤ) := by push_cast; linarith only [hn, hm]
        exact_mod_cast this
      have he64 : (i &&& 64#32) = 0#32 := h64.2 (by omega)
      rw [hr]; simp only [he64, ↓reduceIte, hux_sgn]
      have hw := toNatBits_lt64 x
      exact toNatBits_ofNatBits64 _ (by unfold zeroOf64; omega)
  · intro hct
    have hr : r = ExecFloat.Binary.ofNatBits ((ppTab .cos).getD (((i >>> 6) &&& 3#32).toNat % 4) 0).toNat := by
      simp [r, ppExactVal, hct]
    constructor
    · intro hnh
      have hev : n % 2 = 0 := by
        by_contra hodd
        apply hnh ((n - 1) / 2)
        have : n = 2 * ((n - 1) / 2) + 1 := by omega
        rw [this] at hn; push_cast at hn; linarith only [hn]
      rw [hr]
      have hn4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
      rcases hn4 with h0 | h2
      · have hi0 : ((i >>> 6) &&& 3#32).toNat = 0 := by omega
        rw [hi0, show ((ppTab .cos).getD (0 % 4) 0).toNat = 0x3ff0000000000000 from rfl]
        refine ⟨h1f.1, ?_⟩; rw [h1f.2]
        have hx : val x = 2 * ((n / 4 : ℤ) : ℝ) := by
          have : n = 4 * (n / 4) := by omega
          rw [this] at hn; push_cast at hn; linarith only [hn]
        rw [hx, show Real.pi * (2 * ((n / 4 : ℤ) : ℝ)) = 0 + ((n / 4 : ℤ) : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_zero]
      · have hi2 : ((i >>> 6) &&& 3#32).toNat = 2 := by omega
        rw [hi2, show ((ppTab .cos).getD (2 % 4) 0).toNat = 0xbff0000000000000 from rfl]
        refine ⟨hm1f.1, ?_⟩; rw [hm1f.2]
        have hx : val x = 2 * ((n / 4 : ℤ) : ℝ) + 1 := by
          have : n = 4 * (n / 4) + 2 := by omega
          rw [this] at hn; push_cast at hn; linarith only [hn]
        rw [hx, show Real.pi * (2 * ((n / 4 : ℤ) : ℝ) + 1) =
          Real.pi + ((n / 4 : ℤ) : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_pi]
    · intro m hm
      have hn2 : n = 2 * m + 1 := by
        have : (n : ℝ) = (2 * m + 1 : ℤ) := by push_cast; linarith only [hn, hm]
        exact_mod_cast this
      rw [hr]
      have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases hn4 with h1 | h3
      · have hi1 : ((i >>> 6) &&& 3#32).toNat = 1 := by omega
        rw [hi1, show ((ppTab .cos).getD (1 % 4) 0).toNat = 0 from rfl]
        exact toNatBits_ofNatBits64 0 (by norm_num)
      · have hi3 : ((i >>> 6) &&& 3#32).toNat = 3 := by omega
        rw [hi3, show ((ppTab .cos).getD (3 % 4) 0).toNat = 0 from rfl]
        exact toNatBits_ofNatBits64 0 (by norm_num)

end Mathri.Pi
