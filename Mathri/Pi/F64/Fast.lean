/-
Single-shifter, signed-`x` fast path for binary64 `sinpi` and `cospi` (`p0`, `p2`, `p9`, `p26`,
`cr`, `in`, both with FMA and without FMA); `Mathri.Pi.F64.FastTan` reuses it for `tanpi`:

For `2^-60 ≤ |x| < 2^43` (`ax - 0x3c30000000000000 < 0x0670000000000000`, one branch):
  kf   = x + 1.5·2^45          (rounds x to the nearest multiple K/128, |K| ≤ 2^50)
  t128 = x - (kf - 1.5·2^45)   (exact, |t128| ≤ 1/256, 128·t128 is a multiple of 2^-105)
  i    = (uint32_t)bits(kf)    (i ≡ K mod 256 in two's complement)
  if |t128| == 0 ∧ (i & 63) == 0: exact table (with IEEE zero sign for sinpi integers)
  else:
    rh + rl ≈ t128·π = (128·t128)·(π/128)  (bit-for-bit equal to ppDD / ppnDD / ppn1DD on 128·t128)
    run the sin kernel directly at i (sinpi) or i + 64 (cospi) — no fabs, no final sign XOR!

Outside `[2^-60, 2^43)`, a `.cold` call delegates to the existing verified program.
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
private theorem toNatBits_eq_of_val_eq_normal {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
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

/-! ## Scaling bridge: `t128` with `(wPI, wPI2)` equals `t = 128·t128` with `(wP1, wP2)` -/

/-- Multiply `t128` (`|t128| ≤ 1/256`) by `128`: exact, same value as `128 * val t128`. -/
private theorem mul128_exact {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256) :
    Fin64 (t128 * ExecFloat.Binary.ofNatBits w128d) ∧
      val (t128 * ExecFloat.Binary.ofNatBits w128d) = 128 * val t128 := by
  obtain ⟨-, -, ⟨h128f, h128v⟩, -⟩ := ppConsts
  push_cast at h128v
  have hg : OnGrid (val t128 * 128) := by
    obtain ⟨m, e, hm, hmlt, he⟩ := onGrid_val ht
    refine ⟨m, e + 7, ?_, hmlt, by omega⟩
    rw [hm, zpow_add₀ (by norm_num)]; norm_num; ring
  have hf : Fin64 (t128 * ExecFloat.Binary.ofNatBits w128d) := mul_fin ht h128f (by
    refine fin_le ?_; rw [h128v, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)]; linarith only [hb])
  have hv : val (t128 * ExecFloat.Binary.ofNatBits w128d) = 128 * val t128 := by
    rw [mul_exact hf (by rw [h128v]; exact hg), h128v]; ring
  exact ⟨hf, hv⟩

/-- **FMA double-double `ppDD128` equals `ppDD` on `128·t128`.** -/
theorem ppDD128_specT {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppDD128 t128).1 ∧ Fin64 (ppDD128 t128).2 ∧ |val (ppDD128 t128).1| ≤ 1 / 80 ∧
      |val (ppDD128 t128).2| ≤ 1 / 2 ^ 51 * |val (ppDD128 t128).1| + 1 / 2 ^ 84 ∧
      (val (ppDD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppDD128 t128).1|) ∧
      |val (ppDD128 t128).1 + val (ppDD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 102 * |val t128 * Real.pi| + 1 / 2 ^ 135 := by
  obtain ⟨ft, vt⟩ := mul128_exact ht hb
  set t := t128 * ExecFloat.Binary.ofNatBits w128d
  have htb : |val t| ≤ 1 / 2 := by rw [vt, abs_mul, abs_of_pos (by norm_num)]; linarith only [hb]
  have htz : ∃ z : ℤ, val t = z * 2 ^ (-105 : ℤ) := by rw [vt]; exact hz
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := ppDD_specT ft htb htz
  obtain ⟨-, -, -, ⟨fP1, vP1⟩, ⟨fP2, vP2⟩, ⟨fPI, vPI⟩⟩ := ppConsts
  obtain ⟨-, ⟨fPI2, vPI2⟩⟩ := ppFastConsts
  push_cast at vP1 vP2 vPI vPI2
  have hprod1 : val t128 * val (ExecFloat.Binary.ofNatBits wPI : Binary64) =
      val t * val (ExecFloat.Binary.ofNatBits wP1 : Binary64) := by rw [vt, vPI, vP1]; ring
  have hprod2 : val t128 * val (ExecFloat.Binary.ofNatBits wPI2 : Binary64) =
      val t * val (ExecFloat.Binary.ofNatBits wP2 : Binary64) := by rw [vt, vPI2, vP2]; ring
  have hrh_fin : Fin64 (ppRH128 t128) := mul_fin ht fPI (by
    refine fin_le ?_; rw [hprod1, vP1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)]
    linarith only [htb])
  have hrh_val : val (ppRH128 t128) = val (ppRH t) := by
    have f1 : Fin64 (ppRH t) := frh
    rw [show ppRH128 t128 = t128 * ExecFloat.Binary.ofNatBits wPI from rfl, mul_val hrh_fin,
      hprod1, show ppRH t = t * ExecFloat.Binary.ofNatBits wP1 from rfl, mul_val f1]
  have hh' : |val (ppRH t)| ≤ 1 / 80 := hh
  -- `fma(t128, wPI, -ppRH128 t128)` has same value as `fma(t, wP1, -ppRH t)`
  have hfn1 : Fin64 (-ppRH128 t128) := neg_fin hrh_fin
  have hfn2 : Fin64 (-ppRH t) := neg_fin frh
  have hvn1 : val (-ppRH128 t128) = val (-ppRH t) := by rw [val_neg hrh_fin, val_neg frh, hrh_val]
  have hf1_a : Fin64 (ExecFloat.Binary.fma t128 (ExecFloat.Binary.ofNatBits wPI) (-ppRH128 t128)) :=
    fma_fin ht fPI hfn1 (by
      rw [hprod1, hvn1, val_neg frh, vP1]
      refine fin_le ?_; have := abs_add_le (val t * (7074237752028440 / 2 ^ 58)) (-val (ppRH t))
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)] at this
      linarith only [this, htb, hh'])
  have hf1_b : Fin64 (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP1) (-ppRH t)) :=
    fma_fin ft fP1 hfn2 (by
      rw [val_neg frh, vP1]
      refine fin_le ?_; have := abs_add_le (val t * (7074237752028440 / 2 ^ 58)) (-val (ppRH t))
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)] at this
      linarith only [this, htb, hh'])
  have hv1 : val (ExecFloat.Binary.fma t128 (ExecFloat.Binary.ofNatBits wPI) (-ppRH128 t128)) =
      val (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP1) (-ppRH t)) := by
    rw [fma_val hf1_a, fma_val hf1_b, hprod1, hvn1]
  have hrl_fin : Fin64 (ppRL128 t128) := fma_fin ht fPI2 hf1_a (by
    rw [hprod2, hv1]
    refine fin_le ?_
    have h1 : |val t * val (ExecFloat.Binary.ofNatBits wP2 : Binary64)| ≤ 1 := by
      rw [vP2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 2 ^ 112)]; linarith only [htb]
    have h2 : |val (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP1) (-ppRH t))| ≤ 1 := by
      rw [fma_val hf1_b, val_neg frh, vP1]
      have := rn_abs (val t * (7074237752028440 / 2 ^ 58) + -val (ppRH t))
      have h3 := abs_add_le (val t * (7074237752028440 / 2 ^ 58)) (-val (ppRH t))
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)] at h3
      linarith only [this, h3, htb, hh']
    have := abs_add_le (val t * val (ExecFloat.Binary.ofNatBits wP2 : Binary64))
      (val (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP1) (-ppRH t)))
    linarith only [this, h1, h2])
  have hrl_val : val (ppRL128 t128) = val (ppRL t) := by
    rw [show ppRL128 t128 = ExecFloat.Binary.fma t128 (ExecFloat.Binary.ofNatBits wPI2)
      (ExecFloat.Binary.fma t128 (ExecFloat.Binary.ofNatBits wPI) (-ppRH128 t128)) from rfl,
      fma_val hrl_fin, hprod2, hv1,
      show ppRL t = ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP2)
        (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP1) (-ppRH t)) from rfl,
      fma_val frl]
  have hpi_eq : val t * Real.pi / 128 = val t128 * Real.pi := by rw [vt]; ring
  rw [hpi_eq] at hred
  refine ⟨hrh_fin, hrl_fin, ?_, ?_, ?_, ?_⟩
  · change |val (ppRH128 t128)| ≤ 1 / 80; rw [hrh_val]; exact hh
  · change |val (ppRL128 t128)| ≤ 1 / 2 ^ 51 * |val (ppRH128 t128)| + 1 / 2 ^ 84
    rw [hrh_val, hrl_val]; exact hl
  · change val (ppRH128 t128) = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppRH128 t128)|; rw [hrh_val]; exact hrh0
  · change |val (ppRH128 t128) + val (ppRL128 t128) - val t128 * Real.pi| ≤ _
    rw [hrh_val, hrl_val]; exact hred

/-- `ppDD128_specT` with the absolute parts the other kernels take. -/
theorem ppDD128_spec {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppDD128 t128).1 ∧ Fin64 (ppDD128 t128).2 ∧ |val (ppDD128 t128).1| ≤ 1 / 80 ∧
      |val (ppDD128 t128).2| ≤ 1 / 2 ^ 51 * |val (ppDD128 t128).1| + 1 / 2 ^ 76 ∧
      (val (ppDD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppDD128 t128).1|) ∧
      |val (ppDD128 t128).1 + val (ppDD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 102 * |val t128 * Real.pi| + 1 / 2 ^ 128 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ppDD128_specT ht hb hz
  exact ⟨h1, h2, h3, h4.trans (add_le_add le_rfl (by norm_num)), h5,
    h6.trans (add_le_add le_rfl (by norm_num))⟩

/-- **Short NoFma `ppn1DD128` equals `ppn1DD` on `128·t128`.** -/
theorem ppn1DD128_spec {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppn1DD128 t128).1 ∧ Fin64 (ppn1DD128 t128).2 ∧ |val (ppn1DD128 t128).1| ≤ 1 / 80 ∧
      |val (ppn1DD128 t128).2| ≤ 1 / 2 ^ 51 * |val (ppn1DD128 t128).1| + 1 / 2 ^ 76 ∧
      (val (ppn1DD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppn1DD128 t128).1|) ∧
      |val (ppn1DD128 t128).1 + val (ppn1DD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 52 * |val t128 * Real.pi| + 1 / 2 ^ 200 := by
  obtain ⟨ft, vt⟩ := mul128_exact ht hb
  set t := t128 * ExecFloat.Binary.ofNatBits w128d
  have htb : |val t| ≤ 1 / 2 := by rw [vt, abs_mul, abs_of_pos (by norm_num)]; linarith only [hb]
  have htz : ∃ z : ℤ, val t = z * 2 ^ (-105 : ℤ) := by rw [vt]; exact hz
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := ppn1DD_spec ft htb htz
  obtain ⟨-, -, -, ⟨fP1, vP1⟩, -, ⟨fPI, vPI⟩⟩ := ppConsts
  push_cast at vP1 vPI
  have hprod1 : val t128 * val (ExecFloat.Binary.ofNatBits wPI : Binary64) =
      val t * val (ExecFloat.Binary.ofNatBits wP1 : Binary64) := by rw [vt, vPI, vP1]; ring
  have hrh_fin : Fin64 (ppn1DD128 t128).1 := mul_fin ht fPI (by
    refine fin_le ?_; rw [hprod1, vP1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)]
    linarith only [htb])
  have hrh_val : val (ppn1DD128 t128).1 = val (ppn1DD t).1 := by
    rw [show (ppn1DD128 t128).1 = t128 * ExecFloat.Binary.ofNatBits wPI from rfl, mul_val hrh_fin,
      hprod1, show (ppn1DD t).1 = t * ExecFloat.Binary.ofNatBits wP1 from rfl, mul_val frh]
  have hpi_eq : val t * Real.pi / 128 = val t128 * Real.pi := by rw [vt]; ring
  rw [hpi_eq] at hred
  refine ⟨hrh_fin, frl, ?_, ?_, ?_, ?_⟩
  · rw [hrh_val]; exact hh
  · change |val (ppn1DD t).2| ≤ 1 / 2 ^ 51 * |val (ppn1DD128 t128).1| + 1 / 2 ^ 76
    rw [hrh_val]; exact hl
  · rw [hrh_val]; exact hrh0
  · change |val (ppn1DD128 t128).1 + val (ppn1DD t).2 - val t128 * Real.pi| ≤ _
    rw [hrh_val]; exact hred

/-- Clearing the low 26 bits of a normal `t128` (`|t128| ≥ 2^-112`) commutes with `* 128`. -/
private theorem hi_mul128 {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    let t := t128 * ExecFloat.Binary.ofNatBits w128d
    Fin64 (hi t128 26) ∧ Fin64 (hi t 26) ∧ val (hi t 26) = 128 * val (hi t128 26) := by
  intro t
  obtain ⟨ft, vt⟩ := mul128_exact ht hb
  by_cases h0 : val t128 = 0
  · have ht0 : val t = 0 := by rw [vt, h0, mul_zero]
    obtain ⟨f1, -, -, -, h1⟩ := hi_spec ht (Or.inl h0) 26 ⟨by norm_num, by norm_num⟩
    obtain ⟨f2, -, -, -, h2⟩ := hi_spec ft (Or.inl ht0) 26 ⟨by norm_num, by norm_num⟩
    rw [h0, abs_zero] at h1; rw [ht0, abs_zero] at h2
    exact ⟨f1, f2, by rw [abs_nonpos_iff.1 h1, abs_nonpos_iff.1 h2, mul_zero]⟩
  · obtain ⟨z, hz⟩ := hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact h0 hz
    have hlo128 : (1 : ℝ) / 2 ^ 112 ≤ |val t128| := by
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      have : |128 * val t128| = |(z : ℝ)| * 2 ^ (-105 : ℤ) := by
        rw [hz, abs_mul, abs_of_pos (two_zpow_pos _)]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128),
        show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num] at this
      linarith only [this, h1]
    have hlo_t : (1 : ℝ) / 2 ^ 105 ≤ |val t| := by
      rw [vt, abs_mul, abs_of_pos (by norm_num)]; linarith only [hlo128]
    obtain ⟨f1, -, -, -, -⟩ := hi_spec ht (Or.inr (hlo128.trans' (by norm_num))) 26 ⟨by norm_num, by norm_num⟩
    obtain ⟨f2, -, -, -, -⟩ := hi_spec ft (Or.inr (hlo_t.trans' (by norm_num))) 26 ⟨by norm_num, by norm_num⟩
    -- Compare the words of `t128` and `t`: same sign, same mantissa, exponent differs by 7!
    have he1 : ExecFloat.Binary.toNatBits t128 / 2 ^ 52 % 2048 ≠ 0 := by
      intro he; have hs := val_of_word_sub t128 he
      have hf : ((ExecFloat.Binary.toNatBits t128 % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 := by
        exact_mod_cast Nat.mod_lt _ (by norm_num)
      have : |val t128| < 1 / 2 ^ 112 := by
        rw [hs, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
        have hsg : |(if ExecFloat.Binary.toNatBits t128 / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
          split_ifs <;> simp
        rw [hsg, one_mul, abs_of_nonneg (by positivity)]
        calc ((ExecFloat.Binary.toNatBits t128 % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ)
            ≤ 2 ^ 52 * 2 ^ (-1074 : ℤ) := mul_le_mul_of_nonneg_right hf.le (by positivity)
          _ < 1 / 2 ^ 112 := by norm_num
      linarith only [this, hlo128]
    set w1 := ExecFloat.Binary.toNatBits t128
    set S := w1 / 2 ^ 63
    set E := w1 / 2 ^ 52 % 2048
    set F := w1 % 2 ^ 52
    have hv1 : val t128 = (if S = 1 then -1 else 1) * ((2 ^ 52 + F : ℕ) : ℝ) *
        (2 : ℝ) ^ ((E : ℤ) - 1075) := val_of_word t128 ht he1
    have hw1 : w1 < 2 ^ 64 := toNatBits_lt64 t128
    have hE_hi : E ≤ 1020 := by
      by_contra hc; push Not at hc
      have hF0 : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + F : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ^ 52 ≤ 2 ^ 52 + F)
      have h2e : (2 : ℝ) ^ (-54 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have : (1 : ℝ) / 4 ≤ |val t128| := by
        rw [hv1, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
        have hsg : |(if S = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
        rw [hsg, one_mul, abs_of_nonneg (by positivity)]
        calc (1 : ℝ) / 4 = 2 ^ 52 * 2 ^ (-54 : ℤ) := by norm_num
          _ ≤ _ := mul_le_mul hF0 h2e (by positivity) (by positivity)
      linarith only [this, hb]
    have hw2_eq : ExecFloat.Binary.toNatBits t = w1 + 7 * 2 ^ 52 := by
      have hlt : w1 + 7 * 2 ^ 52 < 2 ^ 64 := by
        have : w1 = S * 2 ^ 63 + E * 2 ^ 52 + F := by omega
        have : S ≤ 1 := by omega
        have : F < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
        omega
      set b : Binary64 := ExecFloat.Binary.ofNatBits (w1 + 7 * 2 ^ 52)
      have hbw : ExecFloat.Binary.toNatBits b = w1 + 7 * 2 ^ 52 :=
        ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ hlt
      have fb : Fin64 b := fin_ofNatBits _ hlt (by omega)
      have vb : val b = 128 * val t128 := by
        have hv := val_of_word b fb (by rw [hbw]; omega)
        rw [hbw] at hv
        have hS : (w1 + 7 * 2 ^ 52) / 2 ^ 63 = S := by omega
        have hE : (w1 + 7 * 2 ^ 52) / 2 ^ 52 % 2048 = E + 7 := by omega
        have hF : (w1 + 7 * 2 ^ 52) % 2 ^ 52 = F := by omega
        rw [hS, hE, hF] at hv
        rw [hv, hv1]
        have hpow : (2 : ℝ) ^ (((E + 7 : ℕ) : ℤ) - 1075) = 128 * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
          rw [show ((E + 7 : ℕ) : ℤ) - 1075 = ((E : ℤ) - 1075) + 7 by push_cast; ring,
            zpow_add₀ (by norm_num)]; norm_num; ring
        rw [hpow]; ring
      have htb_eq := toNatBits_eq_of_val_eq_normal ft fb (by rw [hbw]; omega) (by rw [vt, vb])
      rw [htb_eq, hbw]
    -- Now `hiWord t 26 = hiWord t128 26 + 7 * 2^52`, hence `val (hi t 26) = 128 * val (hi t128 26)`!
    have hhi1_eq := hiWord_eq t128 26 (by norm_num)
    have hhi2_eq := hiWord_eq t 26 (by norm_num)
    rw [hw2_eq] at hhi2_eq
    have hhi_w : hiWord t 26 = hiWord t128 26 + 7 * 2 ^ 52 := by
      rw [hhi2_eq, hhi1_eq]; change w1 + 7 * 2 ^ 52 - (w1 + 7 * 2 ^ 52) % 2 ^ 26 = w1 - w1 % 2 ^ 26 + 7 * 2 ^ 52
      omega
    have he_hi1 : hiWord t128 26 / 2 ^ 52 % 2048 = E := by rw [hhi1_eq]; omega
    have he_hi2 : hiWord t 26 / 2 ^ 52 % 2048 = E + 7 := by rw [hhi_w, hhi1_eq]; omega
    have hS_hi1 : hiWord t128 26 / 2 ^ 63 = S := by rw [hhi1_eq]; omega
    have hS_hi2 : hiWord t 26 / 2 ^ 63 = S := by rw [hhi_w, hhi1_eq]; omega
    have hF_hi : hiWord t 26 % 2 ^ 52 = hiWord t128 26 % 2 ^ 52 := by rw [hhi_w, hhi1_eq]; omega
    have h1w : ExecFloat.Binary.toNatBits (hi t128 26) = hiWord t128 26 := by
      unfold hi; exact toNatBits_ofNatBits64 _ (by rw [hhi1_eq]; omega)
    have h2w : ExecFloat.Binary.toNatBits (hi t 26) = hiWord t 26 := by
      unfold hi; exact toNatBits_ofNatBits64 _ (by rw [hhi_w, hhi1_eq]; omega)
    refine ⟨f1, f2, ?_⟩
    rw [val_of_word (hi t 26) f2 (by rw [h2w, he_hi2]; omega),
      val_of_word (hi t128 26) f1 (by rw [h1w, he_hi1]; omega),
      h2w, h1w, hS_hi2, hS_hi1, he_hi2, he_hi1, hF_hi]
    have hpow : (2 : ℝ) ^ (((E + 7 : ℕ) : ℤ) - 1075) = 128 * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
      rw [show ((E + 7 : ℕ) : ℤ) - 1075 = ((E : ℤ) - 1075) + 7 by push_cast; ring,
        zpow_add₀ (by norm_num)]; norm_num; ring
    rw [hpow]
    generalize (if S = 1 then (-1 : ℝ) else 1) = sg
    generalize ((2 ^ 52 + hiWord t128 26 % 2 ^ 52 : ℕ) : ℝ) = mf
    generalize (2 : ℝ) ^ ((E : ℤ) - 1075) = pe
    ring

/-- **NoFma double-double `ppnDD128` equals `ppnDD` on `128·t128`.** -/
theorem ppnDD128_spec {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppnDD128 t128).1 ∧ Fin64 (ppnDD128 t128).2 ∧ |val (ppnDD128 t128).1| ≤ 1 / 80 ∧
      |val (ppnDD128 t128).2| ≤ 1 / 2 ^ 51 * |val (ppnDD128 t128).1| + 1 / 2 ^ 76 ∧
      (val (ppnDD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppnDD128 t128).1|) ∧
      |val (ppnDD128 t128).1 + val (ppnDD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 71 * |val t128 * Real.pi| + 1 / 2 ^ 180 := by
  obtain ⟨ft, vt⟩ := mul128_exact ht hb
  set t := t128 * ExecFloat.Binary.ofNatBits w128d
  have htb : |val t| ≤ 1 / 2 := by rw [vt, abs_mul, abs_of_pos (by norm_num)]; linarith only [hb]
  have htz : ∃ z : ℤ, val t = z * 2 ^ (-105 : ℤ) := by rw [vt]; exact hz
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := ppnDD_ok ft htb htz
  obtain ⟨-, -, -, ⟨fP1, vP1⟩, ⟨fP2, vP2⟩, ⟨fPI, vPI⟩⟩ := ppConsts
  obtain ⟨-, ⟨fPI2, vPI2⟩⟩ := ppFastConsts
  push_cast at vP1 vP2 vPI vPI2
  obtain ⟨fht1, fht2, vht⟩ := hi_mul128 ht hb hz
  set P1 : Binary64 := ExecFloat.Binary.ofNatBits wP1
  set PI : Binary64 := ExecFloat.Binary.ofNatBits wPI
  have hwa : hiWord PI 27 = 0x400921fb50000000 := by
    rw [hiWord_eq PI 27 (by norm_num), toNatBits_ofNatBits64 wPI (by norm_num [wPI])]; norm_num [wPI]
  have hwb : hiWord P1 27 = 0x3f9921fb50000000 := by
    rw [hiWord_eq P1 27 (by norm_num), toNatBits_ofNatBits64 wP1 (by norm_num [wP1])]; norm_num [wP1]
  set hiPI := hi PI 27
  set hiP1 := hi P1 27
  set ht1 := hi t128 26
  set ht2 := hi t 26
  have hhiP : Fin64 hiPI ∧ Fin64 hiP1 ∧ val hiPI = 128 * val hiP1 := by
    obtain ⟨fa, va⟩ := of_decodes (w := 0x400921fb50000000) (q := 52707178 / 2 ^ 24) (by decide +kernel)
    obtain ⟨fb, vb⟩ := of_decodes (w := 0x3f9921fb50000000) (q := 52707178 / 2 ^ 31) (by decide +kernel)
    have ha : hiPI = ExecFloat.Binary.ofNatBits 0x400921fb50000000 := by dsimp [hiPI, hi]; rw [hwa]
    have hb' : hiP1 = ExecFloat.Binary.ofNatBits 0x3f9921fb50000000 := by dsimp [hiP1, hi]; rw [hwb]
    rw [ha, hb']; refine ⟨fa, fb, ?_⟩; rw [va, vb]; push_cast; ring
  have hval_hiP1 : val hiP1 = (52707178 / 2 ^ 31 : ℝ) := by
    obtain ⟨-, vb⟩ := of_decodes (w := 0x3f9921fb50000000) (q := 52707178 / 2 ^ 31) (by decide +kernel)
    have hb' : hiP1 = ExecFloat.Binary.ofNatBits 0x3f9921fb50000000 := by dsimp [hiP1, hi]; rw [hwb]
    rw [hb', vb]; push_cast; rfl
  have hval_hiPI : val hiPI = (52707178 / 2 ^ 24 : ℝ) := by
    rw [hhiP.2.2, hval_hiP1]; ring
  set loPI := PI - hiPI
  set loP1 := P1 - hiP1
  have hloP : Fin64 loPI ∧ Fin64 loP1 ∧ val loPI = 128 * val loP1 := by
    have h1 : Fin64 loPI := sub_fin fPI hhiP.1 (by
      rw [vPI, hval_hiPI]; exact fin_le (by norm_num))
    have h2 : Fin64 loP1 := sub_fin fP1 hhiP.2.1 (by
      rw [vP1, hval_hiP1]; exact fin_le (by norm_num))
    have e : val PI - val hiPI = 128 * (val P1 - val hiP1) := by
      rw [vPI, vP1, hhiP.2.2]; ring
    have h1_ex : val loPI = val PI - val hiPI := by
      have : val PI - val hiPI = (7074237752028440 - 52707178 * 2 ^ 27 : ℤ) * 2 ^ (-51 : ℤ) := by
        rw [vPI, hval_hiPI]; push_cast; norm_num
      exact sub_exact h1 (this ▸ onGrid_of_int _ (-51) (by norm_num) (by norm_num))
    have h2_ex : val loP1 = val P1 - val hiP1 := by
      have : val P1 - val hiP1 = (7074237752028440 - 52707178 * 2 ^ 27 : ℤ) * 2 ^ (-58 : ℤ) := by
        rw [vP1, hval_hiP1]; push_cast; norm_num
      exact sub_exact h2 (this ▸ onGrid_of_int _ (-58) (by norm_num) (by norm_num))
    exact ⟨h1, h2, by rw [h1_ex, h2_ex, e]⟩
  have ht128_norm : val t128 = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val t128| := by
    by_cases h0 : val t128 = 0
    · exact Or.inl h0
    · right; obtain ⟨z, hz⟩ := hz
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact h0 hz
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      have h2 : |128 * val t128| = |(z : ℝ)| * 2 ^ (-105 : ℤ) := by
        rw [hz, abs_mul, abs_of_pos (two_zpow_pos _)]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128),
        show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num] at h2
      have h3 : (1 : ℝ) / 2 ^ 112 ≤ |val t128| := by linarith only [h2, h1]
      exact le_trans (by norm_num) h3
  have ht_norm : val t = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val t| := by
    rcases ht128_norm with h0 | h1
    · exact Or.inl (by rw [vt, h0, mul_zero])
    · right; rw [vt, abs_mul, abs_of_pos (by norm_num)]; linarith only [h1, two_zpow_pos (-1022)]
  -- Compare each intermediate step of `ppnDD128 t128` against `ppnDD t`
  have hht_bd : |val ht1| ≤ 1 := by
    obtain ⟨-, -, -, -, h⟩ := hi_spec ht ht128_norm 26 ⟨by norm_num, by norm_num⟩
    linarith only [h, hb]
  have hhiP_bd : |val hiPI| ≤ 4 := by rw [hval_hiPI]; norm_num
  have hloP_bd : |val loPI| ≤ 1 := by
    have := hloP.2.2
    have h2 : |val loP1| ≤ 1 / 128 := by
      rw [sub_val hloP.2.1, vP1, hval_hiP1]
      have := rn_abs (7074237752028440 / 2 ^ 58 - 52707178 / 2 ^ 31)
      linarith only [this]
    rw [this, abs_mul, abs_of_pos (by norm_num)]; linarith only [h2]
  -- `p`
  set p1 := hiPI * ht1
  set p2 := hiP1 * ht2
  have fp1 : Fin64 p1 := mul_fin hhiP.1 fht1 (fin_le (by
    rw [abs_mul]; exact (mul_le_mul hhiP_bd hht_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have fp2 : Fin64 p2 := mul_fin hhiP.2.1 fht2 (fin_le (by
    rw [vht, show val hiP1 * (128 * val ht1) = val hiPI * val ht1 by rw [hhiP.2.2]; ring, abs_mul]
    exact (mul_le_mul hhiP_bd hht_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have vp : val p1 = val p2 := by
    rw [mul_val fp1, mul_val fp2, hhiP.2.2, vht]
    exact congrArg (Model.roundAt fmt) (by ring)
  -- `d1 = t128 - ht1`, `d2 = t - ht2`
  set d1 := t128 - ht1
  set d2 := t - ht2
  have fd1 : Fin64 d1 := sub_fin ht fht1 (fin_le (by
    have := abs_sub (val t128) (val ht1); linarith only [this, hb, hht_bd]))
  have fd2 : Fin64 d2 := sub_fin ft fht2 (fin_le (by
    have := abs_sub (val t) (val ht2)
    have h2 : |val ht2| ≤ 128 := by rw [vht, abs_mul, abs_of_pos (by norm_num)]; linarith only [hht_bd]
    linarith only [this, htb, h2]))
  have vd : val d2 = 128 * val d1 := by
    have he1 : val d1 = val t128 - val ht1 :=
      sub_exact fd1 (hi_spec ht ht128_norm 26 ⟨by norm_num, by norm_num⟩).2.2.1
    have he2 : val d2 = val t - val ht2 :=
      sub_exact fd2 (hi_spec ft ht_norm 26 ⟨by norm_num, by norm_num⟩).2.2.1
    rw [he1, he2, vt, vht]; ring
  have hd1_bd : |val d1| ≤ 2 := by
    rw [sub_val fd1]; have := rn_abs (val t128 - val ht1)
    have h2 := abs_sub (val t128) (val ht1); linarith only [this, h2, hb, hht_bd]
  set A1 := hiPI * d1; set A2 := hiP1 * d2
  have fA1 : Fin64 A1 := mul_fin hhiP.1 fd1 (fin_le (by
    rw [abs_mul]; exact (mul_le_mul hhiP_bd hd1_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have fA2 : Fin64 A2 := mul_fin hhiP.2.1 fd2 (fin_le (by
    rw [vd, show val hiP1 * (128 * val d1) = val hiPI * val d1 by rw [hhiP.2.2]; ring, abs_mul]
    exact (mul_le_mul hhiP_bd hd1_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have vA : val A1 = val A2 := by
    rw [mul_val fA1, mul_val fA2, hhiP.2.2, vd]
    exact congrArg (Model.roundAt fmt) (by ring)
  set B1 := loPI * t128; set B2 := loP1 * t
  have fB1 : Fin64 B1 := mul_fin hloP.1 ht (fin_le (by
    rw [abs_mul]; exact (mul_le_mul hloP_bd hb (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have fB2 : Fin64 B2 := mul_fin hloP.2.1 ft (fin_le (by
    rw [vt, show val loP1 * (128 * val t128) = val loPI * val t128 by rw [hloP.2.2]; ring, abs_mul]
    exact (mul_le_mul hloP_bd hb (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have vB : val B1 = val B2 := by
    rw [mul_val fB1, mul_val fB2, hloP.2.2, vt]
    exact congrArg (Model.roundAt fmt) (by ring)
  have fA1_bd : |val A1| ≤ 10 := by
    rw [mul_val fA1]; have := rn_abs (val hiPI * val d1)
    have h2 : |val hiPI * val d1| ≤ 8 := by
      rw [abs_mul]; exact (mul_le_mul hhiP_bd hd1_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith only [this, h2]
  have fB1_bd : |val B1| ≤ 1 := by
    rw [mul_val fB1]; have := rn_abs (val loPI * val t128)
    have h2 : |val loPI * val t128| ≤ 1 / 256 := by
      rw [abs_mul]; linarith only [mul_le_mul hloP_bd hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
    linarith only [this, h2]
  set AB1 := A1 + B1; set AB2 := A2 + B2
  have fAB1 : Fin64 AB1 := add_fin fA1 fB1 (fin_le (by have := abs_add_le (val A1) (val B1); linarith only [this, fA1_bd, fB1_bd]))
  have fAB2 : Fin64 AB2 := add_fin fA2 fB2 (fin_le (by rw [← vA, ← vB]; have := abs_add_le (val A1) (val B1); linarith only [this, fA1_bd, fB1_bd]))
  have vAB : val AB1 = val AB2 := by rw [add_val fAB1, add_val fAB2, vA, vB]
  set C1 := t128 * ExecFloat.Binary.ofNatBits wPI2; set C2 := t * ExecFloat.Binary.ofNatBits wP2
  have fC1 : Fin64 C1 := mul_fin ht fPI2 (fin_le (by
    rw [vPI2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 2 ^ 105)]; linarith only [hb]))
  have fC2 : Fin64 C2 := mul_fin ft fP2 (fin_le (by
    rw [vP2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 2 ^ 112)]; linarith only [htb]))
  have vC : val C1 = val C2 := by
    rw [mul_val fC1, mul_val fC2, vt, vPI2, vP2]
    exact congrArg (Model.roundAt fmt) (by ring)
  have fAB1_bd : |val AB1| ≤ 12 := by
    rw [add_val fAB1]; have := rn_abs (val A1 + val B1); have h2 := abs_add_le (val A1) (val B1); linarith only [this, h2, fA1_bd, fB1_bd]
  have fC1_bd : |val C1| ≤ 1 := by
    rw [mul_val fC1, vPI2]; have := rn_abs (val t128 * (4967757600021511 / 2 ^ 105))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 2 ^ 105)] at this; linarith only [this, hb]
  set l1 := AB1 + C1; set l2 := AB2 + C2
  have fl1 : Fin64 l1 := add_fin fAB1 fC1 (fin_le (by have := abs_add_le (val AB1) (val C1); linarith only [this, fAB1_bd, fC1_bd]))
  have fl2 : Fin64 l2 := add_fin fAB2 fC2 (fin_le (by rw [← vAB, ← vC]; have := abs_add_le (val AB1) (val C1); linarith only [this, fAB1_bd, fC1_bd]))
  have vl : val l1 = val l2 := by rw [add_val fl1, add_val fl2, vAB, vC]
  have fp1_bd : |val p1| ≤ 5 := by
    rw [mul_val fp1]; have := rn_abs (val hiPI * val ht1)
    have h2 : |val hiPI * val ht1| ≤ 4 := by
      rw [abs_mul]; exact (mul_le_mul hhiP_bd hht_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith only [this, h2]
  have fl1_bd : |val l1| ≤ 14 := by
    rw [add_val fl1]; have := rn_abs (val AB1 + val C1); have h2 := abs_add_le (val AB1) (val C1); linarith only [this, h2, fAB1_bd, fC1_bd]
  have frh1 : Fin64 (p1 + l1) := add_fin fp1 fl1 (fin_le (by have := abs_add_le (val p1) (val l1); linarith only [this, fp1_bd, fl1_bd]))
  have vrh : val (p1 + l1) = val (p2 + l2) := by
    have frh2 : Fin64 (p2 + l2) := frh
    rw [add_val frh1, add_val frh2, vp, vl]
  have hh' : |val (p2 + l2)| ≤ 1 / 80 := hh
  have fsub1 : Fin64 (p1 - (p1 + l1)) := sub_fin fp1 frh1 (fin_le (by
    rw [vrh]; have := abs_sub (val p1) (val (p2 + l2)); linarith only [this, fp1_bd, hh']))
  have fsub2 : Fin64 (p2 - (p2 + l2)) := sub_fin fp2 frh (fin_le (by
    rw [← vp]; have := abs_sub (val p1) (val (p2 + l2)); linarith only [this, fp1_bd, hh']))
  have vsub : val (p1 - (p1 + l1)) = val (p2 - (p2 + l2)) := by
    rw [sub_val fsub1, sub_val fsub2, vp, vrh]
  have frl1 : Fin64 ((p1 - (p1 + l1)) + l1) := add_fin fsub1 fl1 (fin_le (by
    have h1 : |val (p1 - (p1 + l1))| ≤ 6 := by
      rw [sub_val fsub1, vrh]; have := rn_abs (val p1 - val (p2 + l2)); have h2 := abs_sub (val p1) (val (p2 + l2))
      linarith only [this, h2, fp1_bd, hh']
    have := abs_add_le (val (p1 - (p1 + l1))) (val l1); linarith only [this, h1, fl1_bd]))
  have vrl : val ((p1 - (p1 + l1)) + l1) = val ((p2 - (p2 + l2)) + l2) := by
    have frl2 : Fin64 ((p2 - (p2 + l2)) + l2) := frl
    rw [add_val frl1, add_val frl2, vsub, vl]
  have hpi_eq : val t * Real.pi / 128 = val t128 * Real.pi := by rw [vt]; ring
  rw [hpi_eq] at hred
  refine ⟨frh1, frl1, ?_, ?_, ?_, ?_⟩
  · change |val (p1 + l1)| ≤ 1 / 80; rw [vrh]; exact hh
  · change |val (p1 - (p1 + l1) + l1)| ≤ 1 / 2 ^ 51 * |val (p1 + l1)| + 1 / 2 ^ 76
    rw [vrh, vrl]; exact hl
  · change val (p1 + l1) = 0 ∨ 1 / 2 ^ 200 ≤ |val (p1 + l1)|; rw [vrh]; exact hrh0
  · change |val (p1 + l1) + val (p1 - (p1 + l1) + l1) - val t128 * Real.pi| ≤ _
    rw [vrh, vrl]; exact hred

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

private theorem ppExactVal_spec (cos : Bool) {x t128 : Binary64} {i : BitVec 32} {K : ℤ}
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

/-! ## MathriIR builders and soundness theorems -/

/-- Exact value IR in context `[i, t128, kf, ax, ux, x]`. -/
def ppExactValIR (cos : Bool) : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  if cos then
    .ofBits64 (.table (ppTab .cos) (.and (.shr (v# 0) 6) (.word 3#32)))
  else
    .ite (.eq (.and (v# 0) (.word 64#32)) (.word 0#32))
      (.ofBits64 (.and (v# 4) (.word 0x8000000000000000#64)))
      (.ofBits64 (.table (ppTab .sin) (.and (.shr (v# 0) 6) (.word 3#32))))

/-- Double-double IR on `t128` in `v# 1` and `i` in `v# 0`, passing `[rl, rh, i, ...]` to `k`. -/
def dd128FmaIR {Γ : List Ty} (k : Exp (.f64 :: .f64 :: .u32 :: .f64 :: Γ) .f64) :
    Exp (.u32 :: .f64 :: Γ) .f64 :=
  -- [rh, i, t128, …]
  .let_ (.mul64 (v# 1) (.f64 wPI)) <|
  -- [rl, rh, i, t128, …]
  .let_ (.fma64 (v# 2) (.f64 wPI2) (.fma64 (v# 2) (.f64 wPI) (.neg64 (v# 0)))) k

/-- NoFma double-double IR on `t128` in `v# 1` and `i` in `v# 0`, passing `[rl, rh, i, ...]` to `k`. -/
def dd128NfIR {Γ : List Ty}
    (k : Exp (.f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: .f64 :: Γ) .f64) :
    Exp (.u32 :: .f64 :: Γ) .f64 :=
  .let_ (.mul64 (hiIR (.f64 wPI) 27) (hiIR (v# 1) 26)) <|
  .let_ (.add64 (.add64 (.mul64 (hiIR (.f64 wPI) 27) (.sub64 (v# 2) (hiIR (v# 2) 26)))
      (.mul64 (.sub64 (.f64 wPI) (hiIR (.f64 wPI) 27)) (v# 2))) (.mul64 (v# 2) (.f64 wPI2))) <|
  .let_ (v# 2) <|
  .let_ (.add64 (v# 2) (v# 1)) <|
  .let_ (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) k

/-- Short NoFma `rh = t128 * wPI, rl = -0` IR on `t128` in `v# 1` and `i` in `v# 0`. -/
def dd128ShortIR {Γ : List Ty} (k : Exp (.f64 :: .f64 :: .u32 :: .f64 :: Γ) .f64) :
    Exp (.u32 :: .f64 :: Γ) .f64 :=
  .let_ (.mul64 (v# 1) (.f64 wPI)) <|
  .let_ (.f64 wNZ) k

/-- Hot/cold wrapper for `sinpi` / `cospi` (`Fn1D`). -/
def fastPiIR (cos : Bool) (restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64)
    (slowName : String) (slowBody : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x]
  .let_ (.bits64 (v# 0)) <|
  -- [ax, ux, x]
  .let_ (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (.isub (v# 0) (.word wLoPi)) (.word wSpanPi))
    (-- [kf, ax, ux, x]
     .let_ (.add64 (v# 2) (.f64 wC45)) <|
     -- [t128, kf, ax, ux, x]
     .let_ (.sub64 (v# 3) (.sub64 (v# 0) (.f64 wC45))) <|
     -- [i, t128, kf, ax, ux, x]
     .let_ (.trunc (.bits64 (v# 1))) <|
     .ite (.ult (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
         (.zext (.and (v# 0) (.word 63#32)))) (.word 1#64))
       (ppExactValIR cos)
       restIR)
    (.call (ps := [.f64]) slowName .cold slowBody (.tcons (v# 2) .tnil))

/-- Hot/cold wrapper for `sinpi_in` / `cospi_in` (`Fn1DI`). -/
def fastPiInIR (cos : Bool) (restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64)
    (slowName : String) (slowBody : Exp [.f64] (.tup [.f64, .f64])) : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ (.bits64 (v# 0)) <|
  .let_ (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (.isub (v# 0) (.word wLoPi)) (.word wSpanPi))
    (.let_ (.add64 (v# 2) (.f64 wC45)) <|
     .let_ (.sub64 (v# 3) (.sub64 (v# 0) (.f64 wC45))) <|
     .let_ (.trunc (.bits64 (v# 1))) <|
     .ite (.ult (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
         (.zext (.and (v# 0) (.word 63#32)))) (.word 1#64))
       (.let_ (ppExactValIR cos) (.tcons (v# 0) (.tcons (v# 0) .tnil)))
       (.let_ restIR (.let_ (.bits64 (v# 0)) endsSIR)))
    (.call (ps := [.f64]) slowName .cold slowBody (.tcons (v# 2) .tnil))

/-- Helper: `FastRest1` evaluates a rest in `[i, t128, kf, ax, ux, x]`. -/
def FastRestOK (restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64)
    (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64) : Prop :=
  ∀ (i : BitVec 32) (t128 kf : Binary64) (ax ux : BitVec 64) (x : Binary64),
    restIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t128 (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) = rest ux i t128

private theorem ppExactValIR_eval (cos : Bool) (i : BitVec 32) (t128 kf : Binary64) (ax ux : BitVec 64)
    (x : Binary64) :
    (ppExactValIR cos).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t128 (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) =
    ppExactVal cos ux i := by
  cases cos <;>
    simp only [ppExactValIR, ppExactVal, Exp.evalP, Env.get, decide_eq_true_eq,
      Bool.false_eq_true, ↓reduceIte, ppTab, List.length_cons, List.length_nil]

/-- Strip a leading `"mathri_"` so `.call` helper names don't trigger the printer's double-prefix check. -/
def slowTag (name sfx : String) : String :=
  (name.replace "mathri_" "") ++ sfx

private theorem fastPiIR_eval (cos : Bool) {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {rest : BitVec 64 → BitVec 32 → Binary64 → Binary64} (hr : FastRestOK restIR rest)
    (name slowName : String) (slowBody : Exp [.f64] .f64) (x : Binary64) :
    (Fn1D.mk name (fastPiIR cos restIR slowName slowBody)).run x =
      let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let ax := ux &&& 0x7fffffffffffffff#64
      if (ax - wLoPi).toNat < wSpanPi.toNat then
        let t128 := (ppRed45 x).1
        let i := ppIdx (ppRed45 x).2
        if ppExact t128 i then ppExactVal cos ux i else rest ux i t128
      else (Fn1D.mk name slowBody).run x := by
  unfold Fn1D.run Exp.eval fastPiIR
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  rw [hr, ppExactValIR_eval]
  rfl

private theorem fastPiInIR_eval (cos : Bool) {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {rest : BitVec 64 → BitVec 32 → Binary64 → Binary64} (hr : FastRestOK restIR rest)
    (name slowName : String) (slowBody : Exp [.f64] (.tup [.f64, .f64])) (x : Binary64) :
    (Fn1DI.mk name (fastPiInIR cos restIR slowName slowBody)).run x =
      let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let ax := ux &&& 0x7fffffffffffffff#64
      if (ax - wLoPi).toNat < wSpanPi.toNat then
        let t128 := (ppRed45 x).1
        let i := ppIdx (ppRed45 x).2
        if ppExact t128 i then (ppExactVal cos ux i, ppExactVal cos ux i)
        else endsSF (rest ux i t128) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rest ux i t128)))
      else (Fn1DI.mk name slowBody).run x := by
  unfold Fn1DI.run Exp.eval fastPiInIR
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq, endsSIR_eval]
  rw [hr, ppExactValIR_eval]
  by_cases h1 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2)
    · have h2' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x - (x + ExecFloat.Binary.ofNatBits wC45 - ExecFloat.Binary.ofNatBits wC45))) &&&
          0x7fffffffffffffff#64 |||
          (BitVec.setWidth 32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + ExecFloat.Binary.ofNatBits wC45))) &&& 63#32).setWidth 64).toNat <
          (1#64).toNat := h2
      simp only [h2, h2', ↓reduceIte]; rfl
    · have h2' : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x - (x + ExecFloat.Binary.ofNatBits wC45 - ExecFloat.Binary.ofNatBits wC45))) &&&
          0x7fffffffffffffff#64 |||
          (BitVec.setWidth 32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + ExecFloat.Binary.ofNatBits wC45))) &&& 63#32).setWidth 64).toNat <
          (1#64).toNat := h2
      simp only [h2, h2', ↓reduceIte]; rfl
  · simp only [h1, ↓reduceIte]; rfl

/-! ## Generic soundness for `p<p>`, `cr`, and `in` -/

private theorem ulp_nonneg64 (v : ℝ) : 0 ≤ ulp v :=
  le_trans (mul_nonneg (two_zpow_pos _).le (abs_nonneg v)) (ulp_ge v)

private theorem enclX_exact {r : Binary64} {v : ℝ} (hf : Fin64 r) (hv : val r = v) : EnclX r r v :=
  ⟨by rw [← hv]; exact encl_self hf, fun h => absurd rfl h,
    fun h _ h0 => by rw [← hv, h0] at h; exact absurd h (lt_irrefl 0),
    fun h _ h0 => by rw [← hv, h0] at h; exact absurd h (lt_irrefl 0)⟩

private theorem not_special_of_not_half (cos : Bool) {v : ℝ} (hn2 : ∀ n : ℤ, 2 * v ≠ n) :
    ¬ pifSpecial (ppFnOf cos) |v| := by
  cases cos
  · rintro ⟨n, hn⟩
    rcases abs_choice v with h | h
    · exact hn2 (2 * n) (by push_cast; linarith only [h, hn])
    · exact hn2 (-2 * n) (by push_cast; linarith only [h, hn])
  · rintro ⟨n, hn⟩
    rcases abs_choice v with h | h
    · exact hn2 (2 * n + 1) (by push_cast; linarith only [h, hn])
    · exact hn2 (-(2 * n + 1)) (by push_cast; linarith only [h, hn])

private theorem not_exactPt_of_not_half (cos : Bool) {v : ℝ} (hn2 : ∀ n : ℤ, 2 * v ≠ n) :
    ¬ pifExactPt (ppFnOf cos) |v| := by
  cases cos
  · rintro ⟨n, hn⟩
    rcases abs_choice v with h | h
    · exact hn2 n (by linarith only [h, hn])
    · exact hn2 (-n) (by push_cast; linarith only [h, hn])
  · rintro ⟨n, hn⟩
    rcases abs_choice v with h | h
    · exact hn2 n (by linarith only [h, hn])
    · exact hn2 (-n) (by push_cast; linarith only [h, hn])

/-- **Generic `p<p>` soundness** for fast `sinpi` / `cospi` (FMA, NoFma, or short NoFma). -/
theorem fastPiP_spec (cos : Bool) {p : ℤ} {ε : ℝ}
    {dd : Binary64 → Binary64 × Binary64}
    (hdd : ∀ {t128 : Binary64}, Fin64 t128 → |val t128| ≤ 1 / 256 →
      (∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) →
      Fin64 (dd t128).1 ∧ Fin64 (dd t128).2 ∧ |val (dd t128).1| ≤ 1 / 80 ∧
      |val (dd t128).2| ≤ 1 / 2 ^ 50 * |val (dd t128).1| + 1 / 2 ^ 70 ∧
      (val (dd t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (dd t128).1|) ∧
      |val (dd t128).1 + val (dd t128).2 - val t128 * Real.pi| ≤
        ε * |val t128 * Real.pi| + 1 / 2 ^ 125)
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerOK ker p ε)
    {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    (hr : FastRestOK restIR (fun _ i t128 => ker (if cos then i + 64#32 else i) (dd t128).1 (dd t128).2))
    (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run (some p)) (name slowName : String) :
    PiSpec64 (ppFnOf cos) (Fn1D.mk name (fastPiIR cos restIR slowName slow.body)).run (some p) := by
  have hev := fun x => fastPiIR_eval cos hr name slowName slow.body x
  have hslow_eq : (Fn1D.mk name slow.body).run = slow.run := rfl
  cases cos
  · -- `sinpi`
    refine ⟨fun x hx hni => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rw [hev x, hslow_eq]; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hfast hex
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        obtain ⟨hf, -⟩ := (ppExactVal_spec false hx ft vt hidx htb hex).1 rfl
        have ⟨f', v'⟩ := hf hni
        exact ⟨f', by rw [v', sub_self, abs_zero]; exact mul_nonneg (two_zpow_pos p).le (ulp_nonneg64 _)⟩
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
        set t128 := (ppRed45 x).1
        obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hdd ft htb hz
        have hX : Real.sin (Real.pi * val x) = Real.sin (K * Real.pi / 128 + val t128 * Real.pi) := by
          congr 1; rw [vt]; ring
        have hrb : |val t128 * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [htb, Real.pi_pos]
        have hlow := sin_pi_lower64_signed (onGrid_val hx) hlo hni
        exact hk hidx frh frl hh hl hrh0 hX hrb hred hlow
      · exact hslow.1 x hx hni
    · rw [hev x, hslow_eq]; dsimp only
      by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
      · simp only [hfast, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
          (ppExact45_iff ft vt hidx htb).2 ⟨2 * n, by push_cast; linarith only [hn]⟩
        simp only [hex, ↓reduceIte]
        exact ((ppExactVal_spec false hx ft vt hidx htb hex).1 rfl).2 n hn
      · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
    · rw [hev x, hslow_eq]; dsimp only
      have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat <
          wSpanPi.toNat := by
        have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
        have hlt := toNatBits_lt64 x
        rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
        omega
      simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2 x hnf
  · -- `cospi`
    refine ⟨fun x hx hnh => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rw [hev x, hslow_eq]; dsimp only
      simp only [↓reduceIte]
      split_ifs with hfast hex
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        obtain ⟨hf, -⟩ := (ppExactVal_spec true hx ft vt hidx htb hex).2 rfl
        have ⟨f', v'⟩ := hf hnh
        exact ⟨f', by rw [v', sub_self, abs_zero]; exact mul_nonneg (two_zpow_pos p).le (ulp_nonneg64 _)⟩
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
        set t128 := (ppRed45 x).1
        obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hdd ft htb hz
        have hX : Real.sin (Real.pi * val x + Real.pi / 2) =
            Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t128 * Real.pi) := by
          congr 1; rw [vt]; push_cast; ring
        have hrb : |val t128 * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [htb, Real.pi_pos]
        have hlow : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val x + Real.pi / 2)| := by
          rw [Real.sin_add_pi_div_two]; exact cos_pi_lower64_signed (onGrid_val hx) hnh
        have hres := hk (Mathri.Cos.idx_add64 hidx) frh frl hh hl hrh0 hX hrb hred hlow
        rwa [Real.sin_add_pi_div_two] at hres
      · exact hslow.1 x hx hnh
    · rw [hev x, hslow_eq]; dsimp only
      by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
      · simp only [hfast, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
          (ppExact45_iff ft vt hidx htb).2 ⟨2 * n + 1, by push_cast; linarith only [hn]⟩
        simp only [hex, ↓reduceIte]
        exact ((ppExactVal_spec true hx ft vt hidx htb hex).2 rfl).2 n hn
      · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
    · rw [hev x, hslow_eq]; dsimp only
      have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat <
          wSpanPi.toNat := by
        have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
        have hlt := toNatBits_lt64 x
        rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
        omega
      simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2 x hnf

/-- **The main path on any rest.** A rest that is correctly rounded away from the exact results (`2x`
an integer) gives, with the table of exact results and a correctly rounded `slow` outside
`2^-60 ≤ |x| < 2^43`, a correctly rounded function. -/
theorem fastPiRest_spec (cos : Bool)
    {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {rest : BitVec 64 → BitVec 32 → Binary64 → Binary64} (hr : FastRestOK restIR rest)
    (hrest : ∀ {x t128 : Binary64} {i : BitVec 32} {K : ℤ}, Fin64 x → (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| →
      |val x| < 2 ^ 43 → (∀ n : ℤ, 2 * val x ≠ n) → (i.toNat : ℤ) % 256 = K % 256 → Fin64 t128 →
      val t128 = val x - (K : ℝ) / 128 → |val t128| ≤ 1 / 256 →
      (∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) →
      Fin64 (rest (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) i t128) ∧
        val (rest (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) i t128) =
          Model.roundAt fmt (if cos then Real.cos (Real.pi * val x) else Real.sin (Real.pi * val x)))
    (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run none) (name slowName : String) :
    PiSpec64 (ppFnOf cos) (Fn1D.mk name (fastPiIR cos restIR slowName slow.body)).run none := by
  have hev := fun x => fastPiIR_eval cos hr name slowName slow.body x
  have hslow_eq : (Fn1D.mk name slow.body).run = slow.run := rfl
  cases cos
  · refine ⟨fun x hx hni => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rw [hev x, hslow_eq]; dsimp only
      split_ifs with hfast hex
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        obtain ⟨hf, -⟩ := (ppExactVal_spec false hx ft vt hidx htb hex).1 rfl
        have ⟨f', v'⟩ := hf hni
        exact ⟨f', by rw [← v', roundAt_of_onGrid (onGrid_val f')]⟩
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
        have hn2 : ∀ n : ℤ, 2 * val x ≠ n := fun n h => hex ((ppExact45_iff ft vt hidx htb).2 ⟨n, h⟩)
        have h := hrest hx hlo hhi hn2 hidx ft vt htb hz
        simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
      · exact hslow.1 x hx hni
    · rw [hev x, hslow_eq]; dsimp only
      by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
      · simp only [hfast, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
          (ppExact45_iff ft vt hidx htb).2 ⟨2 * n, by push_cast; linarith only [hn]⟩
        simp only [hex, ↓reduceIte]
        exact ((ppExactVal_spec false hx ft vt hidx htb hex).1 rfl).2 n hn
      · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
    · rw [hev x, hslow_eq]; dsimp only
      have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat <
          wSpanPi.toNat := by
        have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
        have hlt := toNatBits_lt64 x
        rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
        omega
      simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2 x hnf
  · refine ⟨fun x hx hnh => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rw [hev x, hslow_eq]; dsimp only
      split_ifs with hfast hex
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        obtain ⟨hf, -⟩ := (ppExactVal_spec true hx ft vt hidx htb hex).2 rfl
        have ⟨f', v'⟩ := hf hnh
        exact ⟨f', by rw [← v', roundAt_of_onGrid (onGrid_val f')]⟩
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
        have hn2 : ∀ n : ℤ, 2 * val x ≠ n := fun n h => hex ((ppExact45_iff ft vt hidx htb).2 ⟨n, h⟩)
        have h := hrest hx hlo hhi hn2 hidx ft vt htb hz
        simp only [↓reduceIte] at h; exact h
      · exact hslow.1 x hx hnh
    · rw [hev x, hslow_eq]; dsimp only
      by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
      · simp only [hfast, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
          (ppExact45_iff ft vt hidx htb).2 ⟨2 * n + 1, by push_cast; linarith only [hn]⟩
        simp only [hex, ↓reduceIte]
        exact ((ppExactVal_spec true hx ft vt hidx htb hex).2 rfl).2 n hn
      · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
    · rw [hev x, hslow_eq]; dsimp only
      have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat <
          wSpanPi.toNat := by
        have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
        have hlt := toNatBits_lt64 x
        rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
        omega
      simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2 x hnf

/-- **Generic `cr` soundness** for fast `sinpi_cr` / `cospi_cr` (FMA or NoFma). -/
theorem fastPiCR_spec (cos : Bool)
    {dd : Binary64 → Binary64 × Binary64} {lam ε δ : ℝ}
    (hdd : ∀ {t128 : Binary64}, Fin64 t128 → |val t128| ≤ 1 / 256 →
      (∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) →
      Fin64 (dd t128).1 ∧ Fin64 (dd t128).2 ∧ |val (dd t128).1| ≤ 1 / 80 ∧
      |val (dd t128).2| ≤ 1 / 2 ^ 51 * |val (dd t128).1| + lam ∧
      (val (dd t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (dd t128).1|) ∧
      |val (dd t128).1 + val (dd t128).2 - val t128 * Real.pi| ≤
        ε * |val t128 * Real.pi| + δ)
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hk : ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
      Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + lam →
      (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → Real.sin X = Real.sin (K * Real.pi / 128 + r) →
      |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) → |val rh + val rl - r| ≤ ε * |r| + δ →
      1 / 2 ^ 61 ≤ |Real.sin X| →
      ¬ Fin64 (ker i rh rl) ∨ (Fin64 (ker i rh rl) ∧ val (ker i rh rl) = Model.roundAt fmt (Real.sin X)))
    {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    (hr : FastRestOK restIR (fun ux i t128 =>
      let k := ker (if cos then i + 64#32 else i) (dd t128).1 (dd t128).2
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
          (0x7ff0000000000000#64).toNat then k else accF cos ux))
    (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run none) (name slowName : String) :
    PiSpec64 (ppFnOf cos) (Fn1D.mk name (fastPiIR cos restIR slowName slow.body)).run none := by
  have hfin_test : ∀ k : Binary64,
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
        (0x7ff0000000000000#64).toNat ↔ Fin64 k := by
    intro k; unfold Fin64
    rw [fin_iff_word64, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 k),
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
    have := toNatBits_lt64 k; omega
  refine fastPiRest_spec cos hr ?_ slow hslow name slowName
  intro x t128 i K hx hlo hhi hn2 hidx ft vt htb hz
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hdd ft htb hz
  have hrb : |val t128 * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [htb, Real.pi_pos]
  have hacc := accCallP_eval cos (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil) rfl hx
    (by rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact hlo)
    (hhi.trans (by norm_num)) (not_special_of_not_half cos hn2)
  cases cos
  · dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hkf
    · have hX : Real.sin (Real.pi * val x) = Real.sin (K * Real.pi / 128 + val t128 * Real.pi) := by
        congr 1; rw [vt]; ring
      have hlow := sin_pi_lower64_signed (onGrid_val hx) hlo
        (fun n h => hn2 (2 * n) (by push_cast; linarith only [h]))
      rcases hk hidx frh frl hh hl hrh0 hX hrb hred hlow with hnf | hok
      · exact absurd ((hfin_test _).1 hkf) hnf
      · exact hok
    · exact hacc
  · dsimp only
    simp only [↓reduceIte]
    split_ifs with hkf
    · have hX : Real.sin (Real.pi * val x + Real.pi / 2) =
          Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t128 * Real.pi) := by
        congr 1; rw [vt]; push_cast; ring
      have hlow : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val x + Real.pi / 2)| := by
        rw [Real.sin_add_pi_div_two]
        exact cos_pi_lower64_signed (onGrid_val hx)
          (fun n h => hn2 (2 * n + 1) (by push_cast; linarith only [h]))
      rcases hk (Mathri.Cos.idx_add64 hidx) frh frl hh hl hrh0 hX hrb hred hlow with hnf | hok
      · exact absurd ((hfin_test _).1 hkf) hnf
      · rwa [Real.sin_add_pi_div_two] at hok
    · exact hacc

/-- **Generic `in` soundness** for fast `sinpi_in` / `cospi_in` (FMA or NoFma). -/
theorem fastPiIn_spec (cos : Bool)
    {dd : Binary64 → Binary64 × Binary64} {ε δ : ℝ}
    (hdd : ∀ {t128 : Binary64}, Fin64 t128 → |val t128| ≤ 1 / 256 →
      (∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) →
      Fin64 (dd t128).1 ∧ Fin64 (dd t128).2 ∧ |val (dd t128).1| ≤ 1 / 80 ∧
      |val (dd t128).2| ≤ 1 / 2 ^ 51 * |val (dd t128).1| + 1 / 2 ^ 76 ∧
      (val (dd t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (dd t128).1|) ∧
      |val (dd t128).1 + val (dd t128).2 - val t128 * Real.pi| ≤
        ε * |val t128 * Real.pi| + δ)
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hk : ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
      Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
      (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → Real.sin X = Real.sin (K * Real.pi / 128 + r) →
      |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) → |val rh + val rl - r| ≤ ε * |r| + δ →
      1 / 2 ^ 61 ≤ |Real.sin X| →
      ¬ Fin64 (ker i rh rl) ∨ TruncOK (ker i rh rl) (Real.sin X))
    {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    (hr : FastRestOK restIR (fun ux i t128 =>
      let k := ker (if cos then i + 64#32 else i) (dd t128).1 (dd t128).2
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
          (0x7ff0000000000000#64).toNat then k else accZF cos ux))
    (slow : Fn1DI) (hslow : PiSpec64In (ppFnOf cos) slow.run) (name slowName : String) :
    PiSpec64In (ppFnOf cos) (Fn1DI.mk name (fastPiInIR cos restIR slowName slow.body)).run := by
  have hev := fun x => fastPiInIR_eval cos hr name slowName slow.body x
  have hslow_eq : (Fn1DI.mk name slow.body).run = slow.run := rfl
  have hfin_test : ∀ k : Binary64,
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
        (0x7ff0000000000000#64).toNat ↔ Fin64 k := by
    intro k; unfold Fin64
    rw [fin_iff_word64, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 k),
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
    have := toNatBits_lt64 k; omega
  cases cos
  · refine ⟨fun x hx hni => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rw [hev x, hslow_eq]; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hfast hex hkf
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        obtain ⟨hf, -⟩ := (ppExactVal_spec false hx ft vt hidx htb hex).1 rfl
        have ⟨f', v'⟩ := hf hni
        exact enclX_exact f' v'
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
        set t128 := (ppRed45 x).1
        obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hdd ft htb hz
        have hX : Real.sin (Real.pi * val x) = Real.sin (K * Real.pi / 128 + val t128 * Real.pi) := by
          congr 1; rw [vt]; ring
        have hrb : |val t128 * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [htb, Real.pi_pos]
        have hlow := sin_pi_lower64_signed (onGrid_val hx) hlo hni
        apply enclX_trunc
        rcases hk hidx frh frl hh hl hrh0 hX hrb hred hlow with hnf | hok
        · exact absurd ((hfin_test _).1 hkf) hnf
        · exact hok
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hn2 : ∀ n : ℤ, 2 * val x ≠ n := fun n h => hex ((ppExact45_iff ft vt hidx htb).2 ⟨n, h⟩)
        apply enclX_trunc
        exact accZCallP_eval false _ (.cons _ .nil) rfl hx
          (by rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact hlo)
          (hhi.trans (by norm_num)) (not_exactPt_of_not_half false hn2)
      · exact hslow.1 x hx hni
    · rw [hev x, hslow_eq]; dsimp only
      by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
      · simp only [hfast, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
          (ppExact45_iff ft vt hidx htb).2 ⟨2 * n, by push_cast; linarith only [hn]⟩
        simp only [hex, ↓reduceIte]
        have h := ((ppExactVal_spec false hx ft vt hidx htb hex).1 rfl).2 n hn
        exact ⟨h, h⟩
      · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
    · rw [hev x, hslow_eq]; dsimp only
      have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat <
          wSpanPi.toNat := by
        have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
        have hlt := toNatBits_lt64 x
        rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
        omega
      simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2 x hnf
  · refine ⟨fun x hx hnh => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rw [hev x, hslow_eq]; dsimp only
      simp only [↓reduceIte]
      split_ifs with hfast hex hkf
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        obtain ⟨hf, -⟩ := (ppExactVal_spec true hx ft vt hidx htb hex).2 rfl
        have ⟨f', v'⟩ := hf hnh
        exact enclX_exact f' v'
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
        set t128 := (ppRed45 x).1
        obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hdd ft htb hz
        have hX : Real.sin (Real.pi * val x + Real.pi / 2) =
            Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t128 * Real.pi) := by
          congr 1; rw [vt]; push_cast; ring
        have hrb : |val t128 * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [htb, Real.pi_pos]
        have hlow : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val x + Real.pi / 2)| := by
          rw [Real.sin_add_pi_div_two]; exact cos_pi_lower64_signed (onGrid_val hx) hnh
        apply enclX_trunc
        rcases hk (Mathri.Cos.idx_add64 hidx) frh frl hh hl hrh0 hX hrb hred hlow with hnf | hok
        · exact absurd ((hfin_test _).1 hkf) hnf
        · rwa [Real.sin_add_pi_div_two] at hok
      · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hn2 : ∀ n : ℤ, 2 * val x ≠ n := fun n h => hex ((ppExact45_iff ft vt hidx htb).2 ⟨n, h⟩)
        apply enclX_trunc
        exact accZCallP_eval true _ (.cons _ .nil) rfl hx
          (by rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact hlo)
          (hhi.trans (by norm_num)) (not_exactPt_of_not_half true hn2)
      · exact hslow.1 x hx hnh
    · rw [hev x, hslow_eq]; dsimp only
      by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat
      · simp only [hfast, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
        obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
        have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
          (ppExact45_iff ft vt hidx htb).2 ⟨2 * n + 1, by push_cast; linarith only [hn]⟩
        simp only [hex, ↓reduceIte]
        have h := ((ppExactVal_spec true hx ft vt hidx htb hex).2 rfl).2 n hn
        exact ⟨h, h⟩
      · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
    · rw [hev x, hslow_eq]; dsimp only
      have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wLoPi).toNat <
          wSpanPi.toNat := by
        have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
        have hlt := toNatBits_lt64 x
        rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
        omega
      simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2 x hnf

/-! ## Concrete wrappers for `Inst.lean`, `NoFma/Inst.lean`, `IN/Inst.lean` -/

/-- `p<p>` FMA fast wrapper around a sin kernel (at `i` or `i + 64`). -/
def fastPiFmaFn (cos : Bool) (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastPiIR cos (dd128FmaIR kerIR) (slowTag name "_slow") slow.body⟩

/-- `p<p>` NoFma (double-double) fast wrapper around a sin kernel. -/
def fastPiNfFn (cos : Bool) (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastPiIR cos (dd128NfIR kerIR) (slowTag name "_nf_slow") slow.body⟩

/-- `p<p>` NoFma (short) fast wrapper around a sin kernel. -/
def fastPiShortFn (cos : Bool) (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastPiIR cos (dd128ShortIR kerIR) (slowTag name "_nfs_slow") slow.body⟩

/-- Abstract FMA CR/IN rest IR so `Exp.evalP` never unfolds `kerIR` or `accIR`. -/
def fastCRRestFmaIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (accIR : Exp [.u64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64) :
    Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  dd128FmaIR
    (.let_ kerIR
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
        (v# 0)
        (.let_ (v# 7) accIR)))

/-- Abstract NoFma CR/IN rest IR so `Exp.evalP` never unfolds `kerIR` or `accIR`. -/
def fastCRRestNfIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (accIR : Exp [.u64, .f64, .f64, .f64, .u32, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64) :
    Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  dd128NfIR
    (.let_ kerIR
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
        (v# 0)
        (.let_ (v# 10) accIR)))

theorem fastCRRestFma_ok {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker)
    {accIR : Exp [.u64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {acc : BitVec 64 → Binary64}
    (hacc : ∀ (w : BitVec 64) (ρ : Env [.f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64]),
      accIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = acc w) :
    FastRestOK (fastCRRestFmaIR kerIR accIR) (fun ux i t128 =>
      let k := ker i (ppDD128 t128).1 (ppDD128 t128).2
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
          (0x7ff0000000000000#64).toNat then k else acc ux) := by
  intro i t128 kf ax ux x
  simp only [fastCRRestFmaIR, dd128FmaIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hk, hacc]; rfl

theorem fastCRRestNf_ok {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker)
    {accIR : Exp [.u64, .f64, .f64, .f64, .u32, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {acc : BitVec 64 → Binary64}
    (hacc : ∀ (w : BitVec 64) (ρ : Env [.f64, .f64, .f64, .u32, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64]),
      accIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = acc w) :
    FastRestOK (fastCRRestNfIR kerIR accIR) (fun ux i t128 =>
      let k := ker i (ppnDD128 t128).1 (ppnDD128 t128).2
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
          (0x7ff0000000000000#64).toNat then k else acc ux) := by
  intro i t128 kf ax ux x
  simp only [fastCRRestNfIR, dd128NfIR, hiIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hk, hacc]; unfold ppnDD128 hi hiWord; rfl

/-- `cr` FMA fast wrapper. -/
def fastPiCRFmaFn (ws : List (BitVec 64)) (cos : Bool) (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastPiIR cos (fastCRRestFmaIR (crKerIR ws cos) (accCallP cos _)) (slowTag name "_slow") slow.body⟩

/-- `cr` NoFma fast wrapper. -/
def fastPiCRNfFn (ws : List (BitVec 64)) (cos : Bool) (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastPiIR cos (fastCRRestNfIR (nfcrKerIR ws cos) (accCallP cos _)) (slowTag name "_nf_slow") slow.body⟩

/-- `in` FMA fast wrapper. -/
def fastPiInFmaFn (ws : List (BitVec 64)) (cos : Bool) (slow : Fn1DI) (name : String) : Fn1DI :=
  ⟨name, fastPiInIR cos (fastCRRestFmaIR (inKerIR ws cos) (accZCallP cos _)) (slowTag name "_slow") slow.body⟩

/-- `in` NoFma fast wrapper. -/
def fastPiInNfFn (ws : List (BitVec 64)) (cos : Bool) (slow : Fn1DI) (name : String) : Fn1DI :=
  ⟨name, fastPiInIR cos (fastCRRestNfIR (inNfKerIR ws cos) (accZCallP cos _)) (slowTag name "_nf_slow") slow.body⟩

/-! ## Concrete soundness theorems -/

private theorem dd128_le {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppDD128 t128).1 ∧ Fin64 (ppDD128 t128).2 ∧ |val (ppDD128 t128).1| ≤ 1 / 80 ∧
      |val (ppDD128 t128).2| ≤ 1 / 2 ^ 50 * |val (ppDD128 t128).1| + 1 / 2 ^ 70 ∧
      (val (ppDD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppDD128 t128).1|) ∧
      |val (ppDD128 t128).1 + val (ppDD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 62 * |val t128 * Real.pi| + 1 / 2 ^ 125 := by
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ppDD128_spec ht hb hz
  refine ⟨f1, f2, h1, by linarith only [h2, abs_nonneg (val (ppDD128 t128).1)], h3,
    by linarith only [h4, abs_nonneg (val t128 * Real.pi)]⟩

private theorem dd128Nf_le {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppnDD128 t128).1 ∧ Fin64 (ppnDD128 t128).2 ∧ |val (ppnDD128 t128).1| ≤ 1 / 80 ∧
      |val (ppnDD128 t128).2| ≤ 1 / 2 ^ 50 * |val (ppnDD128 t128).1| + 1 / 2 ^ 70 ∧
      (val (ppnDD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppnDD128 t128).1|) ∧
      |val (ppnDD128 t128).1 + val (ppnDD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 62 * |val t128 * Real.pi| + 1 / 2 ^ 125 := by
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ppnDD128_spec ht hb hz
  refine ⟨f1, f2, h1, by linarith only [h2, abs_nonneg (val (ppnDD128 t128).1)], h3,
    by linarith only [h4, abs_nonneg (val t128 * Real.pi)]⟩

private theorem dd128Short_le {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppn1DD128 t128).1 ∧ Fin64 (ppn1DD128 t128).2 ∧ |val (ppn1DD128 t128).1| ≤ 1 / 80 ∧
      |val (ppn1DD128 t128).2| ≤ 1 / 2 ^ 50 * |val (ppn1DD128 t128).1| + 1 / 2 ^ 70 ∧
      (val (ppn1DD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppn1DD128 t128).1|) ∧
      |val (ppn1DD128 t128).1 + val (ppn1DD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 52 * |val t128 * Real.pi| + 1 / 2 ^ 125 := by
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ppn1DD128_spec ht hb hz
  refine ⟨f1, f2, h1, by linarith only [h2, abs_nonneg (val (ppn1DD128 t128).1)], h3,
    by linarith only [h4, abs_nonneg (val t128 * Real.pi)]⟩

theorem fastPiFmaFn_spec (cos : Bool) {p : ℤ} {ε : ℝ} (hε : 1 / 2 ^ 62 ≤ ε)
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hir : D1KerIR kerIR (fun i rh rl => ker (if cos then i + 64#32 else i) rh rl))
    (hk : D1KerOK ker p ε) (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run (some p))
    (name : String) :
    PiSpec64 (ppFnOf cos) (fastPiFmaFn cos kerIR slow name).run (some p) :=
  fastPiP_spec cos
    (fun {t128} ht hb hz => by
      obtain ⟨f1, f2, h1, h2, h3, h4⟩ := dd128_le ht hb hz
      exact ⟨f1, f2, h1, h2, h3, h4.trans (by nlinarith only [hε, abs_nonneg (val t128 * Real.pi)])⟩)
    hk (fun i t128 kf ax ux x => by
      simp only [dd128FmaIR, Exp.evalP, Env.get]; rw [hir]; rfl)
    slow hslow name (slowTag name "_slow")

theorem fastPiNfFn_spec (cos : Bool) {p : ℤ} {ε : ℝ} (hε : 1 / 2 ^ 62 ≤ ε)
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hir : D1KerIR kerIR (fun i rh rl => ker (if cos then i + 64#32 else i) rh rl))
    (hk : D1KerOK ker p ε) (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run (some p))
    (name : String) :
    PiSpec64 (ppFnOf cos) (fastPiNfFn cos kerIR slow name).run (some p) :=
  fastPiP_spec cos
    (fun {t128} ht hb hz => by
      obtain ⟨f1, f2, h1, h2, h3, h4⟩ := dd128Nf_le ht hb hz
      exact ⟨f1, f2, h1, h2, h3, h4.trans (by nlinarith only [hε, abs_nonneg (val t128 * Real.pi)])⟩)
    hk (fun i t128 kf ax ux x => by
      simp only [dd128NfIR, hiIR, Exp.evalP, Env.get]; rw [hir]
      unfold ppnDD128 hi hiWord; rfl)
    slow hslow name (slowTag name "_nf_slow")

theorem fastPiShortFn_spec (cos : Bool) {p : ℤ}
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hir : D1KerIR kerIR (fun i rh rl => ker (if cos then i + 64#32 else i) rh rl))
    (hk : D1KerOK ker p (1 / 2 ^ 52)) (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run (some p))
    (name : String) :
    PiSpec64 (ppFnOf cos) (fastPiShortFn cos kerIR slow name).run (some p) :=
  fastPiP_spec cos dd128Short_le hk
    (fun i t128 kf ax ux x => by
      simp only [dd128ShortIR, Exp.evalP, Env.get]; rw [hir]; rfl)
    slow hslow name (slowTag name "_nfs_slow")

private theorem crKerIR_eval' (ws : List (BitVec 64)) (cos : Bool) :
    D1KerIR (crKerIR ws cos) (fun i rh rl => c64FKer ws (if cos then i + 64#32 else i) rh rl) := by
  intro Γ i rh rl ρ; cases cos
  · exact kerCall_eval _ (c64FKerIR_eval ws) i rh rl ρ
  · simp only [crKerIR, ite_true, Exp.evalP, Env.get, Env.pushT]
    exact c64FKerIR_eval ws _ _ _ .nil

private theorem nfcrKerIR_eval' (ws : List (BitVec 64)) (cos : Bool) :
    D1KerIR (nfcrKerIR ws cos) (fun i rh rl => nfCRKer ws (if cos then i + 64#32 else i) rh rl) := by
  intro Γ i rh rl ρ; cases cos
  · exact kerCall_eval _ (nfCRKerIR_eval ws) i rh rl ρ
  · exact Mathri.Cos.kerCallAt_eval _ _ (nfCRKerIR_eval ws) i rh rl ρ

private theorem inKerIR_eval' (ws : List (BitVec 64)) (cos : Bool) :
    D1KerIR (inKerIR ws cos) (fun i rh rl => c64FKerZ ws (if cos then i + 64#32 else i) rh rl) := by
  intro Γ i rh rl ρ; cases cos
  · exact kerCall_eval _ (c64FKerZIR_eval ws) i rh rl ρ
  · simp only [inKerIR, ite_true, Exp.evalP, Env.get, Env.pushT]
    exact c64FKerZIR_eval ws _ _ _ .nil

private theorem inNfKerIR_eval' (ws : List (BitVec 64)) (cos : Bool) :
    D1KerIR (inNfKerIR ws cos) (fun i rh rl => nfKerZ ws (if cos then i + 64#32 else i) rh rl) := by
  intro Γ i rh rl ρ; cases cos
  · exact kerCall_eval _ (nfKerZIR_eval ws) i rh rl ρ
  · exact Mathri.Cos.kerCallAt_eval _ _ (nfKerZIR_eval ws) i rh rl ρ

theorem fastPiCRFmaFn_spec {ws : List (BitVec 64)} (hk : C64KerOK (c64FKer ws)) (cos : Bool)
    (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run none) (name : String) :
    PiSpec64 (ppFnOf cos) (fastPiCRFmaFn ws cos slow name).run none :=
  fastPiCR_spec cos ppDD128_specT hk.of_abs
    (fastCRRestFma_ok (crKerIR_eval' ws cos) (fun w ρ => accCallP_top cos _ w ρ))
    slow hslow name (slowTag name "_slow")

theorem fastPiCRNfFn_spec {ws : List (BitVec 64)} (hk : NfCRKerOK (nfCRKer ws)) (cos : Bool)
    (slow : Fn1D) (hslow : PiSpec64 (ppFnOf cos) slow.run none) (name : String) :
    PiSpec64 (ppFnOf cos) (fastPiCRNfFn ws cos slow name).run none :=
  fastPiCR_spec cos
    (fun {t128} ht hb hz => by
      obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ppnDD128_spec ht hb hz
      exact ⟨f1, f2, h1, h2, h3, by linarith only [h4, abs_nonneg (val t128 * Real.pi)]⟩)
    hk
    (fastCRRestNf_ok (nfcrKerIR_eval' ws cos) (fun w ρ => accCallP_top cos _ w ρ))
    slow hslow name (slowTag name "_nf_slow")

theorem fastPiInFmaFn_spec {ws : List (BitVec 64)} (hk : C64KerZOK (c64FKerZ ws)) (cos : Bool)
    (slow : Fn1DI) (hslow : PiSpec64In (ppFnOf cos) slow.run) (name : String) :
    PiSpec64In (ppFnOf cos) (fastPiInFmaFn ws cos slow name).run :=
  fastPiIn_spec cos ppDD128_spec hk
    (fastCRRestFma_ok (inKerIR_eval' ws cos) (fun w ρ => accZCallP_top cos _ w ρ))
    slow hslow name (slowTag name "_slow")

theorem fastPiInNfFn_spec {ws : List (BitVec 64)} (hk : NfKerZOK (nfKerZ ws)) (cos : Bool)
    (slow : Fn1DI) (hslow : PiSpec64In (ppFnOf cos) slow.run) (name : String) :
    PiSpec64In (ppFnOf cos) (fastPiInNfFn ws cos slow name).run :=
  fastPiIn_spec cos
    (fun {t128} ht hb hz => by
      obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ppnDD128_spec ht hb hz
      exact ⟨f1, f2, h1, h2, h3, by linarith only [h4, abs_nonneg (val t128 * Real.pi)]⟩)
    hk
    (fastCRRestNf_ok (inNfKerIR_eval' ws cos) (fun w ρ => accZCallP_top cos _ w ρ))
    slow hslow name (slowTag name "_nf_slow")

end Mathri.Pi
