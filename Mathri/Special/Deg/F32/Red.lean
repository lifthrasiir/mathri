/-
The reduction of the binary32 `sind`, `cosd` and `tand`, for `0 ≤ a < 2^39`, in binary64, without
FMA:

    n  = rint(a/360),  r = a - 360n       from 2^30 on (exact; |r| ≤ 181); r = a below
    kf = r·RN(32/45) + C                  (C = 1.5·2^52: kf holds an integer K near 32r/45)
    t  = (32r - 45K) / 45                 (the numerator exact, one rounding)

so `t` is `32a/45 - (K + 256n)`, the argument `x·128/π - K'` that the kernel of `sinf_cr` takes at
`x = πa/180`, with one relative rounding error (`dgRed_spec`): it is exactly zero at the multiples of
`45/32` degrees, among them the zeros and poles. The low eight bits of the word of `kf` are `K' mod
256`.

Also here: `|sin(πa/180)·cos(πa/180)| ≥ 2^-156` and `|cos(πa/180)| ≥ 2^-25` at a binary32 `a ≥ 0`
that is no multiple of 90.
-/
module

public import Mathri.Pi.F32.Red
public import Mathri.F32.Cmp
import Mathri.F64.Err
import Mathri.Sin.F32.CR.Fn

@[expose] public section

namespace Mathri.Special.Deg

open Mathri.Pi Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `RN(1/360)`. -/
def wI360 : Nat := 0x3f66c16c16c16c17
/-- `360.0`. -/
def w360 : Nat := 0x4076800000000000
/-- `RN(32/45)`. -/
def wKD : Nat := 0x3fe6c16c16c16c17
/-- `32.0` and `45.0`. -/
def w32 : Nat := 0x4040000000000000
def w45 : Nat := 0x4046800000000000

/-- `a` below `2^30`, `a - 360n` from there on. -/
def dgR (a : Binary32) : Binary64 :=
  let n := (extF a * (ExecFloat.Binary.ofNatBits wI360 : Binary64) + ExecFloat.Binary.ofNatBits wC) -
    ExecFloat.Binary.ofNatBits wC
  let r := extF a - n * ExecFloat.Binary.ofNatBits w360
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)).toNat < (0x4e800000#32).toNat then extF a else r

/-- The numerator `32r - 45K` and `kf`. -/
def dgY (r : Binary64) : Binary64 × Binary64 :=
  let kf := r * (ExecFloat.Binary.ofNatBits wKD : Binary64) + ExecFloat.Binary.ofNatBits wC
  (r * ExecFloat.Binary.ofNatBits w32 -
    (kf - ExecFloat.Binary.ofNatBits wC) * ExecFloat.Binary.ofNatBits w45, kf)

/-- The reduction of `a`: `t` and `kf`, whose word holds the index. -/
def dgRed (a : Binary32) : Binary64 × Binary64 :=
  ((dgY (dgR a)).1 / ExecFloat.Binary.ofNatBits w45, (dgY (dgR a)).2)

theorem consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wI360 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wI360 : Binary64) =
        ((6405119470038039 / 2305843009213693952 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits w360 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w360 : Binary64) = ((360 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wKD : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wKD : Binary64) =
        ((6405119470038039 / 9007199254740992 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits w32 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w32 : Binary64) = ((32 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits w45 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w45 : Binary64) = ((45 : ℚ) : ℝ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

/-- An integer is on the grid. -/
theorem int_grid {z : ℤ} (h : |(z : ℝ)| < 2 ^ 53) : OnGrid (z : ℝ) :=
  onGrid_int z (by exact_mod_cast h)

/-- **The shifter**: `y + C` holds the integer nearest to `y`, `|y| ≤ 2^50`. -/
theorem shift_spec {y : Binary64} (hy : Fin64 y) {B : ℝ} (hb : |val y| ≤ B) (hB : B ≤ 2 ^ 50) :
    ∃ K : ℤ, |val y - K| ≤ 1 / 2 ∧ |(K : ℝ)| ≤ B + 1 ∧
      (pfIdx (y + ExecFloat.Binary.ofNatBits wC)).toNat % 256 = (K % 256).toNat ∧
      Fin64 (y + ExecFloat.Binary.ofNatBits wC - ExecFloat.Binary.ofNatBits wC) ∧
      val (y + ExecFloat.Binary.ofNatBits wC - ExecFloat.Binary.ofNatBits wC) = K := by
  obtain ⟨-, -, -, ⟨hCf, hCv⟩⟩ := crRed_consts
  push_cast at hCv
  set C : Binary64 := ExecFloat.Binary.ofNatBits wC
  have hb' := abs_le.1 (hb.trans hB)
  have hb1 := abs_le.1 hb
  have hkff : Fin64 (y + C) := add_fin hy hCf (by
    rw [hCv]; refine fin_le ?_
    rw [abs_le]; constructor <;> linarith only [hb'.1, hb'.2])
  have hkfv : val (y + C) = Model.roundAt fmt (val y + 6755399441055744) := by
    rw [add_val hkff, hCv]
  set kf := y + C
  have hkfn : |val kf - (val y + 6755399441055744)| ≤ 1 / 2 := by
    rw [hkfv]
    set z := val y + 6755399441055744 with hz
    have h1 := abs_sub_round z
    refine (round_nearest (int_grid (z := round z) ?_) z).trans (by rw [abs_sub_comm]; exact h1)
    rw [abs_le] at h1; rw [abs_lt]
    constructor <;> linarith only [h1.1, h1.2, hz, hb'.1, hb'.2]
  have hk2 := abs_le.1 hkfn
  have hkfr : 4503599627370496 ≤ val kf ∧ val kf < 9007199254740992 := by
    constructor <;> linarith only [hk2.1, hk2.2, hb'.1, hb'.2]
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val kf = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hkff) 52 (by
      rw [abs_of_pos (by linarith only [hkfr.1])]; norm_num; linarith only [hkfr.1])
    exact ⟨n, by rw [hn]; norm_num⟩
  have hNr : 4503599627370496 ≤ N := by rw [hN] at hkfr; exact_mod_cast hkfr.1
  have hNr' : N < 9007199254740992 := by rw [hN] at hkfr; exact_mod_cast hkfr.2
  have hKc : (((N - 6755399441055744 : ℤ)) : ℝ) = val kf - 6755399441055744 := by
    rw [hN]; push_cast; ring
  have hKb : |((N - 6755399441055744 : ℤ) : ℝ)| ≤ B + 1 := by
    rw [hKc, abs_le]; constructor <;> linarith only [hk2.1, hk2.2, hb1.1, hb1.2]
  have hkf' : Fin64 (kf - C) := sub_fin hkff hCf (by
    rw [hCv, ← hKc]; exact fin_le (by linarith only [hKb, hB]))
  refine ⟨N - 6755399441055744, ?_, hKb, ?_, hkf', ?_⟩
  · rw [hKc, abs_le]; constructor <;> linarith only [hk2.1, hk2.2]
  · have hw := toNatBits_int kf hkff N hN hNr hNr'
    unfold pfIdx
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [sub_val hkf', hCv, ← hKc]
    exact roundAt_of_onGrid (int_grid (by linarith only [hKb, hB]))

/-- The first step: `r = a - 360n`, below `2^30`, a multiple of `2^-24` unless it is `a < 1/2`. -/
private theorem dgR_spec {a : Binary32} (ha : F32.Fin32 a)
    (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 ≤ F32.val a) (h39 : F32.val a < 2 ^ 39) :
    Fin64 (dgR a) ∧ |val (dgR a)| ≤ 2 ^ 30 ∧ (∃ n : ℤ, val (dgR a) = F32.val a - 360 * n) ∧
      ((|val (dgR a)| < 1 / 2) ∨ ∃ z : ℤ, val (dgR a) = z / 2 ^ 24) := by
  obtain ⟨⟨hif, hiv⟩, ⟨h3f, h3v⟩, -, -, -⟩ := consts
  push_cast at hiv h3v
  obtain ⟨hadf, hadv⟩ := ext_spec ha
  set A := F32.val a with hA
  have hgA := F32.onGrid_val ha
  obtain ⟨c1, c2, c3⟩ := F32.word_cmp32 ha (c := 0x4e800000) (by norm_num)
  have h30 : F32.wordAbs32 0x4e800000 = 2 ^ 30 := by unfold F32.wordAbs32; norm_num
  rw [Nat.mod_eq_of_lt hw, abs_of_nonneg h0, h30] at c1 c2 c3
  have hcond : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)).toNat < (0x4e800000#32).toNat ↔
      ExecFloat.Binary.toNatBits a < 0x4e800000 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  unfold dgR
  by_cases hs : ExecFloat.Binary.toNatBits a < 0x4e800000
  · rw [ite_eq_left (hcond.2 hs), hadv]
    refine ⟨hadf, by rw [abs_of_nonneg h0]; exact (c1 hs).le, ⟨0, by simp⟩, ?_⟩
    by_cases hh : A < 1 / 2
    · left; rw [abs_of_nonneg h0]; exact hh
    · right
      obtain ⟨z, hz⟩ := F32.exists_int_of_le hgA (-1) (by
        rw [abs_of_nonneg h0]; norm_num; linarith only [hh])
      exact ⟨z, by rw [hA, hz]; norm_num; ring⟩
  · rw [ite_eq_right (fun h => hs (hcond.1 h))]
    have hA30 : 2 ^ 30 ≤ A := by
      rcases Nat.lt_or_ge 0x4e800000 (ExecFloat.Binary.toNatBits a) with h | h
      · exact (c3 h).le
      · exact (c2 (by omega)).ge
    obtain ⟨z, hz⟩ : ∃ z : ℤ, A = z := by
      obtain ⟨z, hz⟩ := F32.exists_int_of_le hgA 23 (by
        rw [abs_of_nonneg h0]; norm_num; linarith only [hA30])
      exact ⟨z, by rw [hA, hz]; norm_num⟩
    set I : Binary64 := ExecFloat.Binary.ofNatBits wI360
    set D : Binary64 := ExecFloat.Binary.ofNatBits w360
    have hp : |A * (6405119470038039 / 2305843009213693952)| ≤ 2 ^ 31 - 1 := by
      rw [abs_of_nonneg (by positivity)]; linarith only [h39]
    have hyf : Fin64 (extF a * I) := mul_fin hadf hif (by
      rw [hadv, hiv]; exact fin_le (by linarith only [hp]))
    have hyv := weaken_η (roundAt_err (A * (6405119470038039 / 2305843009213693952)))
    have hyv' : val (extF a * I) = Model.roundAt fmt (A * (6405119470038039 / 2305843009213693952)) := by
      rw [mul_val hyf, hadv, hiv]
    rw [← hyv'] at hyv
    have hyv2 := abs_le.1 hyv
    have hp2 := abs_le.1 hp
    have hp3 : |A * (6405119470038039 / 2305843009213693952)| = A * (6405119470038039 / 2305843009213693952) :=
      abs_of_nonneg (by positivity)
    rw [hp3] at hyv2
    obtain ⟨n, hn1, hn2, -, hnf, hnv⟩ := shift_spec hyf (B := 2 ^ 31) (by
      rw [abs_le]; constructor <;> linarith only [hyv2.1, hyv2.2, hp2.2, h0]) (by norm_num)
    have hn1' := abs_le.1 hn1
    have hr : |A - n * 360| ≤ 181 := by
      rw [abs_le]
      constructor <;> linarith only [hn1'.1, hn1'.2, hyv2.1, hyv2.2, h39, h0]
    set N := extF a * I + ExecFloat.Binary.ofNatBits wC - ExecFloat.Binary.ofNatBits wC
    have hn2' := abs_le.1 hn2
    have hNb : |(n : ℝ) * 360| ≤ 2 ^ 40 := by
      rw [abs_le]; constructor <;> linarith only [hn2'.1, hn2'.2]
    have hmf : Fin64 (N * D) := mul_fin hnf h3f (by rw [hnv, h3v]; exact fin_le (by linarith only [hNb]))
    have hmv : val (N * D) = n * 360 := by
      rw [mul_exact hmf, hnv, h3v]
      rw [hnv, h3v]
      have := int_grid (z := n * 360) (by push_cast; linarith only [hNb])
      push_cast at this; exact this
    have hrf : Fin64 (extF a - N * D) := sub_fin hadf hmf (by
      rw [hadv, hmv]; exact fin_le (by linarith only [hr]))
    have hrv : val (extF a - N * D) = A - n * 360 := by
      rw [sub_exact hrf, hadv, hmv]
      rw [hadv, hmv, hz]
      have := int_grid (z := z - n * 360) (by
        push_cast; rw [← hz]; linarith only [hr])
      push_cast at this; exact this
    refine ⟨hrf, by rw [hrv]; linarith only [hr], ⟨n, by rw [hrv]; ring⟩, .inr ⟨(z - n * 360) * 2 ^ 24, ?_⟩⟩
    rw [hrv, hz, eq_div_iff (by norm_num)]; push_cast; ring

/-- The second step: the numerator is exactly `32r - 45K`, for `r` below `1/2` or a multiple of
`2^-53`. -/
theorem dgY_spec {r : Binary64} (hr : Fin64 r) (hb : |val r| ≤ 2 ^ 30)
    (hg : (|val r| < 1 / 2) ∨ ∃ z : ℤ, val r = z / 2 ^ 53) :
    ∃ K : ℤ, |32 * val r / 45 - K| ≤ 1 / 2 + 1 / 2 ^ 20 ∧
      (pfIdx (dgY r).2).toNat % 256 = (K % 256).toNat ∧ Fin64 (dgY r).1 ∧
      val (dgY r).1 = 32 * val r - 45 * K := by
  obtain ⟨-, -, ⟨hkf, hkv⟩, ⟨h32f, h32v⟩, ⟨h45f, h45v⟩⟩ := consts
  push_cast at hkv h32v h45v
  set R := val r with hR
  have hb' := abs_le.1 hb
  set Q : Binary64 := ExecFloat.Binary.ofNatBits wKD
  have hpb : |R * (6405119470038039 / 9007199254740992)| ≤ 2 ^ 30 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6405119470038039 / 9007199254740992)]
    linarith only [hb, abs_nonneg R]
  have hpf : Fin64 (r * Q) := mul_fin hr hkf (by rw [hkv]; exact fin_le (by linarith only [hpb]))
  have hpe := weaken_η (roundAt_err (R * (6405119470038039 / 9007199254740992)))
  rw [← hkv, ← mul_val hpf, hkv] at hpe
  have hpe2 := abs_le.1 hpe
  have hpb' := abs_le.1 hpb
  obtain ⟨K, k1, k2, k3, kf, kv⟩ := shift_spec hpf (B := 2 ^ 31) (by
    rw [abs_le]; constructor <;> linarith only [hpe2.1, hpe2.2, hpb, hpb'.1, hpb'.2]) (by norm_num)
  have k1' := abs_le.1 k1
  have hT : |32 * R / 45 - K| ≤ 1 / 2 + 1 / 2 ^ 20 := by
    rw [abs_le]
    constructor <;> linarith only [k1'.1, k1'.2, hpe2.1, hpe2.2, hpb, hb'.1, hb'.2]
  have hT' := abs_le.1 hT
  refine ⟨K, hT, k3, ?_⟩
  set F : Binary64 := ExecFloat.Binary.ofNatBits w32
  set G : Binary64 := ExecFloat.Binary.ofNatBits w45
  set k := r * Q + ExecFloat.Binary.ofNatBits wC - ExecFloat.Binary.ofNatBits wC with hk
  have hug : OnGrid (R * 32) := by
    obtain ⟨n, e, hne, hn, he⟩ := onGrid_val hr
    refine ⟨n, e + 5, ?_, hn, by omega⟩
    rw [hR, hne, zpow_add₀ (by norm_num)]; norm_num; ring
  have huf : Fin64 (r * F) := mul_fin hr h32f (by
    rw [h32v]; refine fin_le ?_
    rw [abs_le]; constructor <;> linarith only [hb'.1, hb'.2])
  have huv : val (r * F) = R * 32 := by rw [mul_exact huf (by rw [h32v]; exact hug), h32v]
  have k2' := abs_le.1 k2
  have hKb : |(K : ℝ) * 45| ≤ 2 ^ 40 := by
    rw [abs_le]; constructor <;> linarith only [k2'.1, k2'.2]
  have hvf : Fin64 (k * G) := mul_fin kf h45f (by rw [kv, h45v]; exact fin_le (by linarith only [hKb]))
  have hvv : val (k * G) = K * 45 := by
    rw [mul_exact hvf, kv, h45v]
    rw [kv, h45v]
    have := int_grid (z := K * 45) (by push_cast; linarith only [hKb])
    push_cast at this; exact this
  have hd : |R * 32 - K * 45| ≤ 23 := by
    rw [abs_le]; constructor <;> linarith only [hT'.1, hT'.2]
  have hdf : Fin64 (r * F - k * G) := sub_fin huf hvf (by
    rw [huv, hvv]; exact fin_le (by linarith only [hd]))
  refine ⟨hdf, ?_⟩
  change val (r * F - k * G) = _
  rw [sub_exact hdf, huv, hvv]
  · ring
  rw [huv, hvv]
  rcases hg with hs | ⟨z, hz⟩
  · have hK0 : K = 0 := by
      have hs' := abs_lt.1 hs
      have h1 : |(K : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith only [hT'.1, hT'.2, hs'.1, hs'.2]
      have h2 : |K| < 1 := by exact_mod_cast h1
      have := abs_lt.1 h2; omega
    rw [hK0]; simpa using hug
  · have e : ((z - K * 45 * 2 ^ 48 : ℤ) : ℝ) = (R * 32 - K * 45) * 2 ^ 48 := by
      rw [hz]; push_cast; field_simp; ring
    refine ⟨z - K * 45 * 2 ^ 48, -48, ?_, ?_, by norm_num⟩
    · rw [e, show (2 : ℝ) ^ (-48 : ℤ) = 1 / 2 ^ 48 by norm_num]
      field_simp
    · have : |((z - K * 45 * 2 ^ 48 : ℤ) : ℝ)| < 2 ^ 53 := by
        rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 48)]
        linarith only [hd]
      exact_mod_cast this

/-- A multiple of `2^-24` is one of `2^-53`. -/
private theorem grid24 {r : ℝ} (h : (|r| < 1 / 2) ∨ ∃ z : ℤ, r = z / 2 ^ 24) :
    (|r| < 1 / 2) ∨ ∃ z : ℤ, r = z / 2 ^ 53 := by
  rcases h with h | ⟨z, h⟩
  · exact .inl h
  · exact .inr ⟨z * 2 ^ 29, by rw [h]; push_cast; ring⟩

/-- **The reduction**: `t` is `128a/180 - K` to a relative rounding error, zero when that is, with
`K mod 256` the index. -/
theorem dgRed_spec {a : Binary32} (ha : F32.Fin32 a) (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31)
    (h0 : 0 ≤ F32.val a) (h39 : F32.val a < 2 ^ 39) :
    ∃ K : ℤ, (pfIdx (dgRed a).2).toNat % 256 = (K % 256).toNat ∧ Fin64 (dgRed a).1 ∧
      |val (dgRed a).1 - (128 * (F32.val a / 180) - K)| ≤
        u * |128 * (F32.val a / 180) - K| + 1 / 2 ^ 200 ∧
      |128 * (F32.val a / 180) - K| ≤ 1 / 2 + 1 / 2 ^ 20 ∧
      (128 * (F32.val a / 180) = K → val (dgRed a).1 = 0) ∧
      val (dgY (dgR a)).1 = 45 * (128 * (F32.val a / 180) - K) := by
  obtain ⟨rf, rb, ⟨n, rn⟩, rg⟩ := dgR_spec ha hw h0 h39
  obtain ⟨K, k1, k2, yf, yv⟩ := dgY_spec rf rb (grid24 rg)
  obtain ⟨-, -, -, -, ⟨h45f, h45v⟩⟩ := consts
  push_cast at h45v
  have e : 32 * val (dgR a) / 45 - K = 128 * (F32.val a / 180) - ((K + 256 * n : ℤ) : ℝ) := by
    rw [rn]; push_cast; ring
  have ye : val (dgY (dgR a)).1 / 45 = 128 * (F32.val a / 180) - ((K + 256 * n : ℤ) : ℝ) := by
    rw [yv, ← e]; ring
  rw [e] at k1
  have tf : Fin64 (dgRed a).1 := div_fin yf h45f (by rw [h45v]; norm_num) (by
    rw [h45v, ye]; exact fin_le (by linarith only [k1]))
  have tv : val (dgRed a).1 = Model.roundAt fmt (128 * (F32.val a / 180) - ((K + 256 * n : ℤ) : ℝ)) := by
    change val ((dgY (dgR a)).1 / _) = _
    rw [div_val h45f tf, h45v, ye]
  refine ⟨K + 256 * n, ?_, tf, ?_, k1, ?_, ?_⟩
  · change (pfIdx (dgY (dgR a)).2).toNat % 256 = _
    rw [k2]; congr 1; omega
  · rw [tv]
    exact (roundAt_err _).trans (by linarith only [η_le])
  · intro h
    rw [tv, h, sub_self]
    simp
  · rw [← ye]; ring

/-- The numerator is finite. -/
theorem dgRed_num_fin {a : Binary32} (ha : F32.Fin32 a) (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31)
    (h0 : 0 ≤ F32.val a) (h39 : F32.val a < 2 ^ 39) : Fin64 (dgY (dgR a)).1 := by
  obtain ⟨rf, rb, -, rg⟩ := dgR_spec ha hw h0 h39
  obtain ⟨K, -, -, yf, -⟩ := dgY_spec rf rb (grid24 rg)
  exact yf

/-! ## Lower bounds at binary32 points -/

private theorem grid149 {A : ℝ} (h : F32.OnGrid A) : ∃ z : ℤ, A = z * 2 ^ (-149 : ℤ) := by
  obtain ⟨n, e, rfl, -, he⟩ := h
  refine ⟨n * 2 ^ (e + 149).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

theorem one_le_int {z : ℤ} (h : (z : ℝ) ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  have hz : z ≠ 0 := by exact_mod_cast h
  exact_mod_cast Int.one_le_abs hz

/-- `|sin(πX/180)·cos(πX/180)| ≥ 1/(90·2^k)` at a multiple `X` of `2^-k` that is none of 90. -/
theorem sincos_deg_grid {X : ℝ} {z : ℤ} {k : ℕ} (hz : X = z / 2 ^ k) (hX : ∀ n : ℤ, X ≠ 90 * n) :
    1 / (90 * 2 ^ k) ≤ |Real.sin (Real.pi * (X / 180))| * |Real.cos (Real.pi * (X / 180))| := by
  set n := round (X / 90)
  set r := X / 90 - n with hr
  have hr2 : |r| ≤ 1 / 2 := abs_sub_round _
  have hr0 : r ≠ 0 := by intro h; exact hX n (by linarith only [h, hr])
  have hp : (0 : ℝ) < 90 * 2 ^ k := by positivity
  have hrg : r * (90 * 2 ^ k) = ((z - 90 * n * 2 ^ k : ℤ) : ℝ) := by
    rw [hr, hz]; push_cast; field_simp
  have h1 : 1 / (90 * 2 ^ k) ≤ |r| := by
    have := one_le_int (z := z - 90 * n * 2 ^ k) (by
      rw [← hrg]; exact mul_ne_zero hr0 hp.ne')
    rw [← hrg, abs_mul, abs_of_pos hp] at this
    rw [div_le_iff₀ hp]; exact this
  have h2 := sin_pi_ge hr2
  have e : Real.sin (Real.pi * (X / 180)) * Real.cos (Real.pi * (X / 180)) =
      Real.sin (Real.pi * r + n * Real.pi) / 2 := by
    have : Real.pi * r + n * Real.pi = 2 * (Real.pi * (X / 180)) := by rw [hr]; ring
    rw [this, Real.sin_two_mul]; ring
  have hpm : |((-1 : ℝ)) ^ n| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [← abs_mul, e, Real.sin_add_int_mul_pi, abs_div, abs_mul, hpm, one_mul, abs_two]
  linarith only [h1, h2]

/-- `|sin(πa/180)·cos(πa/180)| ≥ 2^-156` at a binary32 `a` that is no multiple of 90. -/
theorem sincos_deg_lower {X : ℝ} (hg : F32.OnGrid X) (hX : ∀ n : ℤ, X ≠ 90 * n) :
    1 / 2 ^ 156 ≤ |Real.sin (Real.pi * (X / 180))| * |Real.cos (Real.pi * (X / 180))| := by
  obtain ⟨z, hz⟩ := grid149 hg
  refine le_trans (by norm_num) (sincos_deg_grid (z := z) (k := 149) ?_ hX)
  rw [hz, show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num]; ring

/-- `|cos(πa/180)| ≥ 2^-25` at a binary32 `a ≥ 0` that is no multiple of 90. -/
theorem cos_deg_lower {X : ℝ} (hg : F32.OnGrid X) (h0 : 0 ≤ X) (hX : ∀ n : ℤ, X ≠ 90 * n) :
    1 / 2 ^ 25 ≤ |Real.cos (Real.pi * (X / 180))| := by
  rcases lt_or_ge X 45 with hs | hs
  · have := sin_pi_ge (r := 1 / 2 - X / 180) (by
      rw [abs_le]; constructor <;> linarith only [hs, h0])
    rw [show Real.pi * (1 / 2 - X / 180) = Real.pi / 2 - Real.pi * (X / 180) by ring,
      Real.sin_pi_div_two_sub, abs_of_nonneg (by linarith only [hs] : (0 : ℝ) ≤ 1 / 2 - X / 180)] at this
    linarith only [this, hs]
  · obtain ⟨z, hz⟩ := F32.exists_int_of_le hg 5 (by rw [abs_of_nonneg h0]; norm_num; linarith only [hs])
    rw [show (2 : ℝ) ^ ((5 : ℤ) - 23) = 1 / 2 ^ 18 by norm_num] at hz
    set m := round (X / 180 - 1 / 2)
    set r := X / 180 - 1 / 2 - m with hr
    have hr2 : |r| ≤ 1 / 2 := abs_sub_round _
    have hr0 : r ≠ 0 := by
      intro h; exact hX (2 * m + 1) (by push_cast; linarith only [h, hr])
    have hrg : r * (180 * 2 ^ 18) = ((z - (180 * m + 90) * 2 ^ 18 : ℤ) : ℝ) := by
      rw [hr, hz]; push_cast; field_simp; ring
    have h1 : 1 ≤ |r| * (180 * 2 ^ 18) := by
      have := one_le_int (z := z - (180 * m + 90) * 2 ^ 18) (by
        rw [← hrg]; exact mul_ne_zero hr0 (by norm_num))
      rw [← hrg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 180 * 2 ^ 18)] at this
      exact this
    have h2 := sin_pi_ge hr2
    have e : Real.cos (Real.pi * (X / 180)) = Real.cos (Real.pi * r + Real.pi / 2 + m * Real.pi) := by
      congr 1; rw [hr]; ring
    have hpm : |((-1 : ℝ)) ^ m| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [e, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, abs_mul, hpm, one_mul, abs_neg]
    linarith only [h1, h2]

end Mathri.Special.Deg
