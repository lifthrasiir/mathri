/-
The reduction of the binary64 `sind`, `cosd` and `tand`, on the word of `|x|` wrapped below `2^67`
(`Mathri.Special.Deg.dhW`):

    s  = 2^-36·a1 + (a - a1)              from 2^55 on: a1 = a rounded to a multiple of 2^41, and
                                          2^-36·a1 ≡ a1 (mod 360), as a1 = 2^41·m and 2^36 ≡ 1 (mod 45)
    r  = b - 360·rint(b/360)              from 2^30 on (exact), b = s or a; r = a below
    kf = r·RN(32/45) + 1.5·2^52, y = 32r - 45K            (exact: `Mathri.Special.Deg.dgY_spec`)
    rh + rl = y·(π/5760)                  a double-double, with FMA, to 2^-102 relative (`dhDD_spec`)

Every step but the last is exact: `πa/180 = Kπ/128 + yπ/5760` modulo `2π` (`dhRed_spec`). Also here:
the lower bounds `2^-61` of `|sin(πa/180)|` and `|cos(πa/180)|` that the kernels ask, off their
zeros, from `a = 2^-54` on.
-/
module

public import Mathri.Special.Deg.F64.Wrap
public import Mathri.Special.Deg.F32.Red
import Mathri.Real.PiBounds
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Sin.F32.CR.Fn

@[expose] public section

namespace Mathri.Special.Deg

set_option exponentiation.threshold 2000

open Mathri.Pi Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `1.5·2^93`, whose ulp is `2^41`, and `2^-36`. -/
def wC93 : Nat := 0x45c8000000000000
def wM36 : Nat := 0x3db0000000000000
/-- `π/5760` as a double-double, and `RN(π/180)`. -/
def wQ1 : Nat := 0x3f41df46a2529d39
def wQ2 : Nat := 0x3bc5c1d8becdd291
def wRad : Nat := 0x3f91df46a2529d39

/-- `a` from `2^55` on, below `2^42` modulo 360. -/
def dhS (a : Binary64) : Binary64 :=
  let a1 := (a + ExecFloat.Binary.ofNatBits wC93) - (ExecFloat.Binary.ofNatBits wC93 : Binary64)
  a1 * ExecFloat.Binary.ofNatBits wM36 + (a - a1)

/-- `b - 360·rint(b/360)`. -/
def dhT (b : Binary64) : Binary64 :=
  b - ((b * (ExecFloat.Binary.ofNatBits wI360 : Binary64) + ExecFloat.Binary.ofNatBits wC) -
    ExecFloat.Binary.ofNatBits wC) * ExecFloat.Binary.ofNatBits w360

/-- The first steps: `r`, equal to `a` modulo 360, `|r| ≤ 2^30`. -/
def dhR (a : Binary64) : Binary64 :=
  let s := dhS a
  let b := if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat < (0x4360000000000000#64).toNat
    then a else s
  let r := dhT b
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat < (0x41d0000000000000#64).toNat
    then a else r

/-- `y·(π/5760)` as a double-double. -/
def dhRH (y : Binary64) : Binary64 := y * ExecFloat.Binary.ofNatBits wQ1
def dhRL (y : Binary64) : Binary64 :=
  ExecFloat.Binary.fma y (ExecFloat.Binary.ofNatBits wQ2)
    (ExecFloat.Binary.fma y (ExecFloat.Binary.ofNatBits wQ1) (-dhRH y))

theorem dhConsts :
    (Fin64 (ExecFloat.Binary.ofNatBits wC93 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wC93 : Binary64) = ((3 * 2 ^ 92 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wM36 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wM36 : Binary64) = ((1 / 2 ^ 36 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wQ1 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wQ1 : Binary64) = ((5030569068109113 / 2 ^ 63 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wQ2 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wQ2 : Binary64) = ((6124111169180305 / 2 ^ 119 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wRad : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wRad : Binary64) = ((5030569068109113 / 2 ^ 58 : ℚ) : ℝ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

/-! ## The first steps -/

/-- An integer times a power of two is on the grid. -/
private theorem grid_pow {v : ℝ} (z : ℤ) (e : ℕ) (hv : v = z * 2 ^ e) (hz : |(z : ℝ)| ≤ 2 ^ 53) :
    OnGrid v := by
  rw [hv, ← zpow_natCast]
  exact onGrid_of_int_le z e (by exact_mod_cast hz) (by omega)

/-- **The split**: from `2^55` on, `s` is an integer of at most `2^42` equal to `a` modulo 360. -/
private theorem dhS_spec {a : Binary64} (ha : Fin64 a) (h0 : 2 ^ 55 ≤ val a) (h67 : val a < 2 ^ 67) :
    Fin64 (dhS a) ∧ |val (dhS a)| ≤ 2 ^ 42 ∧ (∃ z : ℤ, val (dhS a) = z) ∧
      ∃ q : ℤ, val a = val (dhS a) + 360 * q := by
  obtain ⟨⟨hCf, hCv⟩, ⟨hMf, hMv⟩, -⟩ := dhConsts
  push_cast at hCv hMv
  set A := val a with hA
  set C : Binary64 := ExecFloat.Binary.ofNatBits wC93
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val ha) 55 (by
    rw [abs_of_pos (by linarith only [h0])]; norm_num; linarith only [h0])
  rw [show (2 : ℝ) ^ ((55 : ℤ) - 52) = 8 by norm_num, ← hA] at hn
  -- kf = a + C, a multiple of 2^41
  have hkf : Fin64 (a + C) := add_fin ha hCf (by
    rw [hCv, ← hA]; refine le_trans (b := (2 : ℝ) ^ (100 : ℤ)) ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [abs_of_pos (by linarith only [h0])]; norm_num; linarith only [h67])
  have hkv : val (a + C) = Model.roundAt fmt (A + 3 * 2 ^ 92) := by rw [add_val hkf, hCv]
  set m := round (A / 2 ^ 41) with hm
  have hmr := abs_sub_round (A / 2 ^ 41)
  rw [← hm] at hmr
  have hmr' := abs_le.1 hmr
  have hm0 : (0 : ℝ) ≤ m ∧ (m : ℝ) ≤ 2 ^ 26 + 1 := by
    constructor <;> linarith only [hmr'.1, hmr'.2, h0, h67]
  have hkn : |val (a + C) - (A + 3 * 2 ^ 92)| ≤ 2 ^ 40 := by
    rw [hkv]
    refine (round_nearest (g := ((m + 3 * 2 ^ 51 : ℤ) : ℝ) * 2 ^ 41)
      (grid_pow (m + 3 * 2 ^ 51) 41 rfl ?_) _).trans ?_
    · push_cast; rw [abs_of_nonneg (by linarith only [hm0.1])]; linarith only [hm0.2]
    · push_cast; rw [abs_le]; constructor <;> linarith only [hmr'.1, hmr'.2]
  have hkn' := abs_le.1 hkn
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val hkf) 93 (by
    rw [abs_of_pos (by linarith only [hkn'.1, h0])]; norm_num; linarith only [hkn'.1, h0])
  rw [show (2 : ℝ) ^ ((93 : ℤ) - 52) = 2 ^ 41 by norm_num] at hN
  set M : ℤ := N - 3 * 2 ^ 51 with hM
  have hMA : |(M : ℝ) * 2 ^ 41 - A| ≤ 2 ^ 40 := by
    have e : (M : ℝ) * 2 ^ 41 - A = val (a + C) - (A + 3 * 2 ^ 92) := by
      rw [hN, hM]; push_cast; ring
    rw [e]; exact hkn
  have hMA' := abs_le.1 hMA
  have hMb : |(M : ℝ)| ≤ 2 ^ 27 := by
    rw [abs_le]; constructor <;> linarith only [hMA'.1, hMA'.2, h0, h67]
  have hMb' := abs_le.1 hMb
  -- a1 = M·2^41
  have h1g : OnGrid ((M : ℝ) * 2 ^ 41) := grid_pow M 41 rfl (by linarith only [hMb])
  have h1e : val (a + C) - val C = M * 2 ^ 41 := by rw [hN, hCv, hM]; push_cast; ring
  have h1f : Fin64 (a + C - C) := sub_fin hkf hCf (by
    rw [h1e]; refine le_trans (b := (2 : ℝ) ^ (100 : ℤ)) ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 41)]; norm_num; linarith only [hMb])
  have h1v : val (a + C - C) = M * 2 ^ 41 := by rw [sub_exact h1f (by rw [h1e]; exact h1g), h1e]
  set a1 := a + C - C with ha1
  -- 2^-36·a1
  have h2e : val a1 * val (ExecFloat.Binary.ofNatBits wM36 : Binary64) = ((M * 32 : ℤ) : ℝ) := by
    rw [h1v, hMv]; push_cast; ring
  have hM32 : |((M * 32 : ℤ) : ℝ)| ≤ 2 ^ 32 := by
    push_cast; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; linarith only [hMb]
  have h2f : Fin64 (a1 * ExecFloat.Binary.ofNatBits wM36) := mul_fin h1f hMf (by
    rw [h2e]; exact fin_le (by linarith only [hM32]))
  have h2v : val (a1 * ExecFloat.Binary.ofNatBits wM36) = ((M * 32 : ℤ) : ℝ) := by
    rw [mul_exact h2f (by rw [h2e]; exact int_grid (by linarith only [hM32])), h2e]
  -- a - a1
  have h3e : val a - val a1 = ((n * 8 - M * 2 ^ 41 : ℤ) : ℝ) := by rw [h1v, ← hA, hn]; push_cast; ring
  have h3b : |((n * 8 - M * 2 ^ 41 : ℤ) : ℝ)| ≤ 2 ^ 40 := by
    rw [← h3e, h1v, ← hA, abs_sub_comm]; exact hMA
  have h3f : Fin64 (a - a1) := sub_fin ha h1f (by rw [h3e]; exact fin_le (by linarith only [h3b]))
  have h3v : val (a - a1) = ((n * 8 - M * 2 ^ 41 : ℤ) : ℝ) := by
    rw [sub_exact h3f (by rw [h3e]; exact int_grid (by linarith only [h3b])), h3e]
  -- the sum
  have h4e : val (a1 * ExecFloat.Binary.ofNatBits wM36) + val (a - a1) =
      ((M * 32 + (n * 8 - M * 2 ^ 41) : ℤ) : ℝ) := by rw [h2v, h3v]; push_cast; ring
  have h4b : |((M * 32 + (n * 8 - M * 2 ^ 41) : ℤ) : ℝ)| ≤ 2 ^ 42 := by
    rw [Int.cast_add]
    have := abs_add_le ((M * 32 : ℤ) : ℝ) ((n * 8 - M * 2 ^ 41 : ℤ) : ℝ)
    linarith only [this, hM32, h3b]
  have h4f : Fin64 (dhS a) := add_fin h2f h3f (by rw [h4e]; exact fin_le (by linarith only [h4b]))
  have h4v : val (dhS a) = ((M * 32 + (n * 8 - M * 2 ^ 41) : ℤ) : ℝ) := by
    change val (a1 * _ + (a - a1)) = _
    rw [add_exact h4f (by rw [h4e]; exact int_grid (by linarith only [h4b])), h4e]
  refine ⟨h4f, by rw [h4v]; exact h4b, ⟨_, h4v⟩, ⟨M * 6108397932, ?_⟩⟩
  rw [h4v, hn]; push_cast; ring

/-- The remainder modulo 360, for `2^22 ≤ |b| ≤ 2^55` a multiple of `2^-22`. -/
private theorem dhT_spec {b : Binary64} (hb : Fin64 b) (hB : |val b| ≤ 2 ^ 55) {z : ℤ}
    (hz : val b = z / 2 ^ 22) :
    Fin64 (dhT b) ∧ |val (dhT b)| ≤ 200 ∧ (∃ n : ℤ, val (dhT b) = val b - 360 * n) ∧
      ∃ z' : ℤ, val (dhT b) = z' / 2 ^ 22 := by
  obtain ⟨⟨hif, hiv⟩, ⟨h3f, h3v⟩, -⟩ := consts
  push_cast at hiv h3v
  set B := val b with hBd
  have hB' := abs_le.1 hB
  set I : Binary64 := ExecFloat.Binary.ofNatBits wI360
  set D : Binary64 := ExecFloat.Binary.ofNatBits w360
  have hp : |B * (6405119470038039 / 2305843009213693952)| ≤ 2 ^ 47 := by
    rw [abs_le]; constructor <;> linarith only [hB'.1, hB'.2]
  have hp' := abs_le.1 hp
  have hyf : Fin64 (b * I) := mul_fin hb hif (by rw [hiv]; exact fin_le (by linarith only [hp]))
  have hyv := weaken_η (roundAt_err (B * (6405119470038039 / 2305843009213693952)))
  rw [← hiv, ← mul_val hyf, hiv] at hyv
  have hyv' := abs_le.1 hyv
  obtain ⟨n, hn1, -, -, hnf, hnv⟩ := shift_spec hyf (B := 2 ^ 48) (by
    rw [abs_le]; constructor <;> linarith only [hyv'.1, hyv'.2, hp, hp'.1, hp'.2]) (by norm_num)
  have hn1' := abs_le.1 hn1
  have hr : |B - n * 360| ≤ 200 := by
    rw [abs_le]
    constructor <;> linarith only [hn1'.1, hn1'.2, hyv'.1, hyv'.2, hp, hB'.1, hB'.2]
  have hnb : |(n : ℝ)| ≤ 2 ^ 47 + 2 := by
    rw [abs_le]; constructor <;> linarith only [hn1'.1, hn1'.2, hyv'.1, hyv'.2, hp, hp'.1, hp'.2]
  set N := b * I + ExecFloat.Binary.ofNatBits wC - ExecFloat.Binary.ofNatBits wC
  have hng : OnGrid ((n : ℝ) * 360) := by
    refine grid_pow (n * 45) 3 (by push_cast; ring) ?_
    push_cast; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 45)]; linarith only [hnb]
  have hmf : Fin64 (N * D) := mul_fin hnf h3f (by
    rw [hnv, h3v]; refine fin_le ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 360)]; linarith only [hnb])
  have hmv : val (N * D) = n * 360 := by
    rw [mul_exact hmf (by rw [hnv, h3v]; exact hng), hnv, h3v]
  have hre : ((z - n * 360 * 2 ^ 22 : ℤ) : ℝ) = (B - n * 360) * 2 ^ 22 := by
    rw [hz]; push_cast; field_simp; ring
  have hrg : OnGrid (B - n * 360) := by
    refine ⟨z - n * 360 * 2 ^ 22, -22, ?_, ?_, by norm_num⟩
    · rw [hre, show (2 : ℝ) ^ (-22 : ℤ) = 1 / 2 ^ 22 by norm_num]; field_simp
    · have : |((z - n * 360 * 2 ^ 22 : ℤ) : ℝ)| < 2 ^ 53 := by
        rw [hre, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 22)]; linarith only [hr]
      exact_mod_cast this
  have hrf : Fin64 (b - N * D) := sub_fin hb hmf (by rw [hmv]; exact fin_le (by linarith only [hr]))
  have hrv : val (b - N * D) = B - n * 360 := by rw [sub_exact hrf (by rw [hmv]; exact hrg), hmv]
  change Fin64 (b - N * D) ∧ |val (b - N * D)| ≤ 200 ∧ (∃ n : ℤ, val (b - N * D) = _) ∧
    ∃ z' : ℤ, val (b - N * D) = _
  rw [hrv]
  exact ⟨hrf, hr, ⟨n, by ring⟩, ⟨z - n * 360 * 2 ^ 22, by rw [hre]; field_simp⟩⟩

/-- What the reduction asks of `a`: the word of `dhW_spec`, from `2^-54` on. -/
structure DhIn (a : Binary64) : Prop where
  fin : Fin64 a
  word : ExecFloat.Binary.toNatBits a < 2 ^ 63
  lo : 1 / 2 ^ 54 ≤ val a
  hi : val a < 2 ^ 67

/-- `r ≡ a (mod 360)`, `|r| ≤ 2^30`, a multiple of `2^-53` unless it is `a < 1/2`. -/
private theorem dhR_spec {a : Binary64} (h : DhIn a) :
    Fin64 (dhR a) ∧ |val (dhR a)| ≤ 2 ^ 30 ∧ (∃ n : ℤ, val (dhR a) = val a - 360 * n) ∧
      ((|val (dhR a)| < 1 / 2) ∨ ∃ z : ℤ, val (dhR a) = z / 2 ^ 53) ∧
      ∃ z : ℤ, val (dhR a) = z / 2 ^ 107 := by
  obtain ⟨ha, hw, h0, h67⟩ := h
  have hpos : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hfin := (fin_iff_word64 a).1 ha
  have hofn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat = ExecFloat.Binary.toNatBits a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold dhR
  rw [hofn, show (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 from rfl,
    show (0x4360000000000000#64).toNat = 1078 * 2 ^ 52 from rfl]
  by_cases hs : ExecFloat.Binary.toNatBits a < 1053 * 2 ^ 52
  · simp only [hs, ite_true]
    have hlt := abs_lt_of_word ha (T := 1053) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 by norm_num] at hlt
    refine ⟨ha, hlt.le, ⟨0, by simp⟩, ?_, ?_⟩
    · by_cases hh : val a < 1 / 2
      · left; rw [abs_of_pos hpos]; exact hh
      · right
        obtain ⟨z, hz⟩ := exists_int_of_le (onGrid_val ha) (-1) (by
          rw [abs_of_pos hpos]; norm_num; linarith only [hh])
        exact ⟨z, by rw [hz]; norm_num; ring⟩
    · obtain ⟨z, hz⟩ := exists_int_of_le (onGrid_val ha) (-54) (by
        rw [abs_of_pos hpos]; norm_num; linarith only [h0])
      exact ⟨z * 2, by rw [hz, show (2 : ℝ) ^ ((-54 : ℤ) - 52) = 1 / 2 ^ 106 by norm_num]; push_cast; ring⟩
  · simp only [hs, ite_false]
    have hge := (le_abs_of_word ha (T := 1053) (by norm_num) (by omega)).1
    rw [show (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 by norm_num, abs_of_pos hpos] at hge
    -- the middle and the large inputs
    have hB : ∃ b, (if ExecFloat.Binary.toNatBits a < 1078 * 2 ^ 52 then a else dhS a) = b ∧ Fin64 b ∧
        |val b| ≤ 2 ^ 55 ∧ (∃ z : ℤ, val b = z / 2 ^ 22) ∧ ∃ q : ℤ, val a = val b + 360 * q := by
      by_cases hm : ExecFloat.Binary.toNatBits a < 1078 * 2 ^ 52
      · have hlt := abs_lt_of_word ha (T := 1078) (by norm_num) (by omega)
        rw [show (2 : ℝ) ^ ((1078 : ℕ) - 1023 : ℤ) = 2 ^ 55 by norm_num] at hlt
        obtain ⟨z, hz⟩ := exists_int_of_le (onGrid_val ha) 30 (by
          rw [abs_of_pos hpos]; norm_num; linarith only [hge])
        exact ⟨a, by rw [ite_eq_left hm], ha, hlt.le, ⟨z, by rw [hz]; norm_num; ring⟩, 0, by simp⟩
      · have hge' := (le_abs_of_word ha (T := 1078) (by norm_num) (by omega)).1
        rw [show (2 : ℝ) ^ ((1078 : ℕ) - 1023 : ℤ) = 2 ^ 55 by norm_num, abs_of_pos hpos] at hge'
        obtain ⟨sf, sb, ⟨z, sz⟩, sq⟩ := dhS_spec ha hge' h67
        exact ⟨dhS a, by rw [ite_eq_right hm], sf, by linarith only [sb],
          ⟨z * 2 ^ 22, by rw [sz]; push_cast; field_simp; ring⟩, sq⟩
    obtain ⟨b, hbe, bf, bb, ⟨z, bz⟩, q, bq⟩ := hB
    rw [hbe]
    obtain ⟨tf, tb, ⟨n, tn⟩, z', tz⟩ := dhT_spec bf bb bz
    refine ⟨tf, by linarith only [tb], ⟨n + q, by rw [tn, bq]; push_cast; ring⟩,
      .inr ⟨z' * 2 ^ 31, by rw [tz]; push_cast; ring⟩, ⟨z' * 2 ^ 85, by rw [tz]; push_cast; ring⟩⟩

/-- **The reduction is exact**: `πa/180 = Kπ/128 + yπ/5760 + 2πm`. -/
theorem dhRed_spec {a : Binary64} (h : DhIn a) :
    ∃ K m : ℤ, (pfIdx (dgY (dhR a)).2).toNat % 256 = (K % 256).toNat ∧ Fin64 (dgY (dhR a)).1 ∧
      |val (dgY (dhR a)).1| ≤ 45 * (1 / 2 + 1 / 2 ^ 20) ∧
      (∃ z : ℤ, val (dgY (dhR a)).1 = z / 2 ^ 107) ∧
      32 * val a = val (dgY (dhR a)).1 + 45 * K + 32 * (360 * m) := by
  obtain ⟨rf, rb, ⟨n, rn⟩, rg, z, rz⟩ := dhR_spec h
  obtain ⟨K, k1, k2, yf, yv⟩ := dgY_spec rf rb rg
  refine ⟨K, n, k2, yf, ?_, ⟨32 * z - 45 * K * 2 ^ 107, ?_⟩, ?_⟩
  · rw [yv, show 32 * val (dhR a) - 45 * K = 45 * (32 * val (dhR a) / 45 - K) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 45)]
    linarith only [k1]
  · rw [yv, rz]; push_cast; field_simp; ring
  · rw [yv, rn]; ring

/-! ## `y·π/5760` as a double-double -/

theorem q_dd : |(5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119 : ℝ) - Real.pi / 5760| ≤
    1 / 2 ^ 118 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  simp only [Mathri.Real.piLo, Mathri.Real.piHi] at h1 h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith only [h1, h2]

set_option maxHeartbeats 1000000 in
/-- **The double-double `rh + rl` is `y·π/5760` to `2^-102` relative**, with the bounds the kernels
ask, for `|y| ≤ 45(1/2 + 2^-20)` a multiple of `2^-107`. -/
theorem dhDD_spec {y : Binary64} (hy : Fin64 y) (hyb : |val y| ≤ 45 * (1 / 2 + 1 / 2 ^ 20))
    (hz : ∃ z : ℤ, val y = z / 2 ^ 107) :
    Fin64 (dhRH y) ∧ Fin64 (dhRL y) ∧ |val (dhRH y)| ≤ 1 / 80 ∧
      |val (dhRL y)| ≤ 1 / 2 ^ 51 * |val (dhRH y)| + 1 / 2 ^ 76 ∧
      (val (dhRH y) = 0 ∨ 1 / 2 ^ 200 ≤ |val (dhRH y)|) ∧
      |val (dhRH y) + val (dhRL y) - val y * (Real.pi / 5760)| ≤
        1 / 2 ^ 102 * |val y * (Real.pi / 5760)| + 1 / 2 ^ 128 := by
  obtain ⟨-, -, ⟨hP1f, hP1v⟩, ⟨hP2f, hP2v⟩, -⟩ := dhConsts
  push_cast at hP1v hP2v
  set T := val y with hT
  set P1 : Binary64 := ExecFloat.Binary.ofNatBits wQ1
  set P2 : Binary64 := ExecFloat.Binary.ofNatBits wQ2
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = 5030569068109113 / 2 ^ 63 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = 6124111169180305 / 2 ^ 119 := ⟨_, rfl⟩
  rw [← hc1] at hP1v
  rw [← hc2] at hP2v
  have c1b : 1 / 2 ^ 11 ≤ c1 ∧ c1 ≤ 546 / 10 ^ 6 := by rw [hc1]; constructor <;> norm_num
  have c2b : 0 < c2 ∧ c2 ≤ 1 / 2 ^ 66 := by rw [hc2]; constructor <;> norm_num
  have hη0 : (0 : ℝ) ≤ η := (two_zpow_pos _).le
  have hη := η_le
  set X := |T| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  have hXc : X * c1 ≤ 1 / 81 := by
    have := mul_le_mul hyb c1b.2 (by linarith only [c1b.1]) (by norm_num : (0 : ℝ) ≤ 45 * (1 / 2 + 1 / 2 ^ 20))
    linarith only [this]
  have hXc0 : 0 ≤ X * c1 := mul_nonneg hX0 (by linarith only [c1b.1])
  have hTP1 : |T * c1| = X * c1 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < c1 by linarith only [c1b.1])]
  have hrhf : Fin64 (y * P1) := mul_fin hy hP1f (by
    rw [hP1v, ← hT]; exact fin_le (by rw [hTP1]; linarith only [hXc]))
  have hrhv : val (y * P1) = Model.roundAt fmt (T * c1) := by rw [mul_val hrhf, hP1v]
  have ehr := roundAt_err (T * c1)
  rw [← hrhv, hTP1, u_eq] at ehr
  set rh := val (y * P1) with hrh
  have ehr' := abs_le.1 ehr
  have hng : Fin64 (-(y * P1)) := neg_fin hrhf
  have hTlo : T = 0 ∨ 1 / 2 ^ 107 ≤ X := by
    obtain ⟨z, hz⟩ := hz
    by_cases hz0 : z = 0
    · left; rw [hz, hz0]; simp
    · right
      have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      rw [hX, hz, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 107)]
      linarith only [this]
  have he1g : OnGrid (T * c1 + -rh) := by
    rcases hTlo with hT0 | hTlo
    · rw [hrhv, hT0]; simp only [zero_mul, Model.roundAt_zero, neg_zero, add_zero]
      exact onGrid_zero
    have := mul_err_onGrid (onGrid_val hy) (hP1v ▸ onGrid_val hP1f) (Ea := -107) (Eb := -11) (by
      norm_num; linarith only [hTlo]) (by
      rw [abs_of_pos (by linarith only [c1b.1])]; norm_num; linarith only [c1b.1]) (by norm_num)
    rw [← hT, ← hrhv] at this
    have := onGrid_neg this
    rwa [show -(rh - T * c1) = T * c1 + -rh by ring] at this
  have hTc := abs_le.1 (hTP1.le.trans hXc)
  have he1f : Fin64 (ExecFloat.Binary.fma y P1 (-(y * P1))) := fma_fin hy hP1f hng (by
    rw [hP1v, val_neg hrhf, ← hT, ← hrh]; refine fin_le ?_
    rw [abs_le]; constructor <;> linarith only [ehr'.1, ehr'.2, hTc.1, hTc.2, hXc, hη])
  have he1v : val (ExecFloat.Binary.fma y P1 (-(y * P1))) = T * c1 - rh := by
    rw [fma_exact he1f (by rw [hP1v, val_neg hrhf]; exact he1g), hP1v, val_neg hrhf]; ring
  set sv := T * c2 + (T * c1 - rh) with hsv
  have hTP2 : |T * c2| = X * c2 := by rw [abs_mul, abs_of_pos c2b.1]
  have hXc2 : X * c2 ≤ 1 / 2 ^ 55 * (X * c1) := by
    have := mul_le_mul_of_nonneg_left (show c2 ≤ 1 / 2 ^ 55 * c1 by linarith only [c2b.2, c1b.1]) hX0
    linarith only [this]
  have hsb : |sv| ≤ X * c2 + (1 / 9007199254740992 * (X * c1) + η) := by
    have := abs_add_le (T * c2) (T * c1 - rh)
    rw [hTP2, abs_sub_comm, ← hsv] at this; linarith only [this, ehr]
  have hrlf : Fin64 (ExecFloat.Binary.fma y P2 (ExecFloat.Binary.fma y P1 (-(y * P1)))) :=
    fma_fin hy hP2f he1f (by
      rw [hP2v, he1v, ← hsv]; refine fin_le ?_
      linarith only [hsb, hXc2, hXc, hη])
  have hrlv : val (ExecFloat.Binary.fma y P2 (ExecFloat.Binary.fma y P1 (-(y * P1)))) =
      Model.roundAt fmt sv := by rw [fma_val hrlf, hP2v, he1v]
  have ehl := roundAt_err sv
  rw [← hrlv, u_eq] at ehl
  set rl := val (ExecFloat.Binary.fma y P2 (ExecFloat.Binary.fma y P1 (-(y * P1))))
  have hpi := q_dd
  rw [← hc1, ← hc2] at hpi
  have hpi0 : (0 : ℝ) < Real.pi / 5760 := by positivity
  have hpi1 : c1 ≤ 2 * (Real.pi / 5760) := by
    have := (abs_le.1 hpi).2; linarith only [this, c2b.1, c1b.1]
  rw [show val (dhRH y) = rh from rfl, show val (dhRL y) = rl from rfl]
  have hrhX : X * c1 * (1 - 1 / 2 ^ 52) - 1 / 2 ^ 200 ≤ |rh| := by
    have := abs_sub_abs_le_abs_sub (T * c1) rh
    rw [hTP1, abs_sub_comm] at this
    linarith only [this, ehr, hXc0, hη]
  refine ⟨hrhf, hrlf, ?_, ?_, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub rh (T * c1)
    rw [hTP1] at this
    linarith only [this, ehr, hXc, hη]
  · have h1 := abs_sub_abs_le_abs_sub rl sv
    linarith only [h1, ehl, hsb, hXc2, hrhX, hη, hXc0]
  · rcases hTlo with hT0 | hTlo
    · left; rw [hrhv, hT0, zero_mul, Model.roundAt_zero]
    · right
      have := mul_le_mul hTlo c1b.1 (by norm_num) hX0
      linarith only [this, hrhX]
  · have e : rh + rl - T * (Real.pi / 5760) = T * ((c1 + c2) - Real.pi / 5760) + (rl - sv) := by
      rw [hsv]; ring
    have h1 : |T * ((c1 + c2) - Real.pi / 5760)| ≤ X * (1 / 2 ^ 118) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hpi hX0
    have h2 : |T * (Real.pi / 5760)| = X * (Real.pi / 5760) := by rw [abs_mul, abs_of_pos hpi0]
    have h3 : X * c1 ≤ 2 * (X * (Real.pi / 5760)) := by
      have := mul_le_mul_of_nonneg_left hpi1 hX0; linarith only [this]
    have h4 : X * (1 / 2 ^ 11) ≤ X * c1 := mul_le_mul_of_nonneg_left c1b.1 hX0
    rw [e, h2]
    have := abs_add_le (T * ((c1 + c2) - Real.pi / 5760)) (rl - sv)
    linarith only [this, h1, h3, h4, ehl, hsb, hXc2, hη, hη0, hXc0]

/-! ## Lower bounds at binary64 points -/

private theorem half_turns {A : ℝ} (n : ℤ) :
    |Real.sin (Real.pi * A)| = |Real.sin (Real.pi * (A - n))| := by
  have hpm : |((-1 : ℝ)) ^ n| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  have e : Real.pi * A = Real.pi * (A - n) + n * Real.pi := by ring
  rw [e, Real.sin_add_int_mul_pi, abs_mul, hpm, one_mul]

/-- `|sin(πa/180)| ≥ 2^-61` at a binary64 `a ≥ 2^-54` that is no multiple of 180. -/
theorem sin_deg_lower64 {X : ℝ} (hg : OnGrid X) (hX : 1 / 2 ^ 54 ≤ X) (hn : ∀ n : ℤ, X ≠ 180 * n) :
    1 / 2 ^ 61 ≤ |Real.sin (Real.pi * (X / 180))| := by
  by_cases hs : X ≤ 90
  · have h2 := sin_pi_ge (r := X / 180) (by
      rw [abs_of_nonneg (by linarith only [hX])]; linarith only [hs])
    rw [abs_of_nonneg (by linarith only [hX] : 0 ≤ X / 180)] at h2
    linarith only [h2, hX]
  · set n := round (X / 180)
    set r := X / 180 - n with hr
    have hr2 : |r| ≤ 1 / 2 := abs_sub_round _
    have hr0 : r ≠ 0 := by intro h; exact hn n (by linarith only [h, hr])
    obtain ⟨N, hN⟩ := exists_int_of_le hg 6 (by
      rw [abs_of_pos (by linarith only [hs])]; norm_num; linarith only [hs])
    rw [show (2 : ℝ) ^ ((6 : ℤ) - 52) = 1 / 2 ^ 46 by norm_num] at hN
    have hrg : r * (180 * 2 ^ 46) = ((N - 180 * n * 2 ^ 46 : ℤ) : ℝ) := by
      rw [hr, hN]; push_cast; field_simp; ring
    have h1 := one_le_int (z := N - 180 * n * 2 ^ 46) (by
      rw [← hrg]; exact mul_ne_zero hr0 (by norm_num))
    rw [← hrg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 180 * 2 ^ 46)] at h1
    rw [half_turns n]
    have h2 := sin_pi_ge hr2
    linarith only [h1, h2]

/-- `|cos(πa/180)| ≥ 2^-61` at a binary64 `a ≥ 0` that is not 90 more than a multiple of 180. -/
theorem cos_deg_lower64 {X : ℝ} (hg : OnGrid X) (h0 : 0 ≤ X) (hn : ∀ n : ℤ, X ≠ 180 * n + 90) :
    1 / 2 ^ 61 ≤ |Real.cos (Real.pi * (X / 180))| := by
  have e : |Real.cos (Real.pi * (X / 180))| = |Real.sin (Real.pi * (X / 180 - 1 / 2))| := by
    rw [show Real.pi * (X / 180 - 1 / 2) = Real.pi * (X / 180) - Real.pi / 2 by ring,
      Real.sin_sub_pi_div_two, abs_neg]
  rw [e]
  by_cases hs : X ≤ 45
  · have h2 := sin_pi_ge (r := X / 180 - 1 / 2) (by
      rw [abs_le]; constructor <;> linarith only [h0, hs])
    rw [abs_of_neg (by linarith only [hs] : X / 180 - 1 / 2 < 0)] at h2
    linarith only [h2, hs]
  · set n := round (X / 180 - 1 / 2)
    set r := X / 180 - 1 / 2 - n with hr
    have hr2 : |r| ≤ 1 / 2 := abs_sub_round _
    have hr0 : r ≠ 0 := by intro h; exact hn n (by linarith only [h, hr])
    obtain ⟨N, hN⟩ := exists_int_of_le hg 5 (by
      rw [abs_of_pos (by linarith only [hs])]; norm_num; linarith only [hs])
    rw [show (2 : ℝ) ^ ((5 : ℤ) - 52) = 1 / 2 ^ 47 by norm_num] at hN
    have hrg : r * (180 * 2 ^ 47) = ((N - (180 * n + 90) * 2 ^ 47 : ℤ) : ℝ) := by
      rw [hr, hN]; push_cast; field_simp; ring
    have h1 := one_le_int (z := N - (180 * n + 90) * 2 ^ 47) (by
      rw [← hrg]; exact mul_ne_zero hr0 (by norm_num))
    rw [← hrg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 180 * 2 ^ 47)] at h1
    rw [half_turns n]
    have h2 := sin_pi_ge hr2
    linarith only [h1, h2]

end Mathri.Special.Deg
