/-
The Payne–Hanek path of the CellPoly `sinf` and `cosf` (docs/cellpoly.md), `|x| ≥ 2^20`, in any
rounding mode: the 128-bit reduction of `mathri_sinf_cr` (`Mathri.Sin.crPHFM`) gives `t` near
`T = a·128/π - K` and the index `K mod 256`, then

    w = (K + 64 (+ 64 for cosf)) mod 256,   j = (w mod 128) - 64,   neg = w >> 7
    u = ((double)j + t)·2^-7

so that `a/π + s0 = N + (j + T)/128` with `N = ⌊(K + 64 + 64·[cosf])/128⌋`, `N ≡ neg (mod 2)`.
`u` is within `6u·|U| + 2^-88` of `U = (j + T)/128` (`scpPHM_spec`), as on the fast path.
-/
module

public import Mathri.Sin.F32.CR.CellPoly.Red
public import Mathri.Sin.F32.AnyMode.Slow
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `2^-7`. -/
def wcp2m7 : Nat := 0x3f80000000000000

/-- The index of the table entry: `K + 64`, plus `64` for cosf, mod 256. -/
def scpW (cos : Bool) (idx : BitVec 32) : BitVec 32 :=
  (idx + (if cos then 128#32 else 64#32)) &&& 255#32

/-- The tail of the Payne–Hanek path in the mode `m`, from `(t, idx)`: `u` and the word whose bit 0
is the parity of `N`. -/
noncomputable def scpPHU (m : Mode) (cos : Bool) (ph : Binary64 × BitVec 32) : Binary64 × BitVec 32 :=
  (ExecFloat.Binary.mul
    (ExecFloat.Binary.add (cvt64M m ((scpW cos ph.2 &&& 127#32).setWidth 64 - 64#64)) ph.1 m)
    (ExecFloat.Binary.ofNatBits wcp2m7) m, scpW cos ph.2 >>> 7)

set_option maxRecDepth 10000 in
theorem wcp2m7_spec : Fin64 (ExecFloat.Binary.ofNatBits wcp2m7 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wcp2m7 : Binary64) = (1 / 128 : ℚ) :=
  of_decodes (by decide +kernel)

/-- The integers of the tail: `j` and the parity of `N`. -/
private theorem scpW_spec (cos : Bool) (idx : BitVec 32) (K : ℤ)
    (hK : (idx.toNat : ℤ) = K % 256) :
    ((scpW cos idx &&& 127#32).setWidth 64 - 64#64).toInt =
        (K + 64 + (if cos then 64 else 0)) % 128 - 64 ∧
      ((scpW cos idx >>> 7).toNat : ℤ) = ((K + 64 + (if cos then 64 else 0)) / 128) % 2 := by
  have hw : ((scpW cos idx).toNat : ℤ) = (K + 64 + (if cos then 64 else 0)) % 256 := by
    unfold scpW
    rw [BitVec.toNat_and, show (255#32).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
    have hi := idx.isLt
    cases cos
    · simp only [Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
      push_cast; omega
    · simp only [ite_true, BitVec.toNat_ofNat]
      push_cast; omega
  generalize scpW cos idx = w at hw
  have hw1 : (((w &&& 127#32).setWidth 64).toNat) = w.toNat % 128 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  generalize hc : (if cos then (64 : ℤ) else 0) = c at hw ⊢
  have hr := Nat.mod_lt w.toNat (by norm_num : 128 > 0)
  have hw2 : (w &&& 127#32).setWidth 64 = BitVec.ofNat 64 (w.toNat % 128) := by
    apply BitVec.eq_of_toNat_eq; rw [hw1, BitVec.toNat_ofNat]; omega
  constructor
  · rw [hw2]
    have key : ∀ r < 128, ((BitVec.ofNat 64 r) - 64#64).toInt = (r : ℤ) - 64 := by
      intro r hr; interval_cases r <;> rfl
    rw [key _ hr]
    push_cast
    omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h1 := w.isLt
    omega

/-- The error of the tail, on reals: `t` near `T`, `s = J + t` and `v = s/128` rounded. -/
private theorem scpPH_err {J T t s v E e : ℝ} (he : e = 1 / 2 ^ 52) (hJ : |J| ≤ 64)
    (hT : |T| ≤ 1 / 2 + 1 / 2 ^ 50) (hTJ : |T| ≤ |J + T| + 1 / 2 ^ 49)
    (ht : |t - T| ≤ e * |T| + 1 / 2 ^ 94) (hs : |s - (J + t)| ≤ e * |J + t| + E)
    (hv : |v - s * (1 / 128)| ≤ e * |s * (1 / 128)| + E) (_hE0 : 0 ≤ E) (hE : E ≤ 1 / 2 ^ 198) :
    |v - (J + T) / 128| ≤ 3 * e * |(J + T) / 128| + 1 / 2 ^ 88 := by
  subst he
  have k1 : |J + t| ≤ |J + T| + |t - T| := by
    have := abs_add_le (J + T) (t - T); rw [show J + T + (t - T) = J + t by ring] at this
    exact this
  have k2 : |s - (J + T)| ≤ |s - (J + t)| + |t - T| := by
    have := abs_add_le (s - (J + t)) (t - T); rw [show s - (J + t) + (t - T) = s - (J + T) by ring]
      at this; exact this
  have k3 : |s * (1 / 128)| ≤ |J + T| / 128 + |s - (J + T)| / 128 := by
    rw [show s * (1 / 128) = (J + T) / 128 + (s - (J + T)) / 128 by ring]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    simp only [abs_div, abs_of_pos (show (0 : ℝ) < 128 by norm_num)]
  have k4 : |v - (J + T) / 128| ≤ |v - s * (1 / 128)| + |s - (J + T)| / 128 := by
    rw [show v - (J + T) / 128 = (v - s * (1 / 128)) + (s - (J + T)) / 128 by ring]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    simp only [abs_div, abs_of_pos (show (0 : ℝ) < 128 by norm_num)]
  have hU : |(J + T) / 128| = |J + T| / 128 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
  rw [hU]
  have hJT : |J + T| ≤ 65 := by
    have := abs_add_le J T; linarith only [this, hJ, hT]
  have htT : |t - T| ≤ 1 / 2 ^ 52 * |J + T| + 1 / 2 ^ 93 := by
    have : 1 / 2 ^ 52 * |T| ≤ 1 / 2 ^ 52 * (|J + T| + 1 / 2 ^ 49) :=
      mul_le_mul_of_nonneg_left hTJ (by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 49) + 1 / 2 ^ 94 ≤ 1 / 2 ^ 93 := by norm_num
    linarith only [this, ht, h2]
  have hsJ : |s - (J + T)| ≤ 2 / 2 ^ 52 * |J + T| + 1 / 2 ^ 91 := by
    have : 1 / 2 ^ 52 * |J + t| ≤ 1 / 2 ^ 52 * (|J + T| + (1 / 2 ^ 52 * |J + T| + 1 / 2 ^ 93)) :=
      mul_le_mul_of_nonneg_left (k1.trans (by linarith only [htT])) (by norm_num)
    have h65 : 1 / 2 ^ 52 * (1 / 2 ^ 52 * |J + T|) ≤ 1 / 2 ^ 52 * (1 / 2 ^ 52 * 65) := by
      have := abs_nonneg (J + T)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hJT (by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 52 * 65) + 1 / 2 ^ 52 * (1 / 2 ^ 93) + 1 / 2 ^ 198 +
        1 / 2 ^ 93 ≤ 1 / 2 ^ 91 := by norm_num
    linarith only [k2, hs, this, h65, h2, htT, hE]
  have hvs : 1 / 2 ^ 52 * |s * (1 / 128)| ≤
      1 / 2 ^ 52 * (|J + T| / 128 + (2 / 2 ^ 52 * |J + T| + 1 / 2 ^ 91) / 128) :=
    mul_le_mul_of_nonneg_left (k3.trans (by linarith only [hsJ])) (by norm_num)
  have h3 : 1 / 2 ^ 52 * (2 / 2 ^ 52 * |J + T| / 128) ≤ 1 / 2 ^ 52 * (2 / 2 ^ 52 * 65 / 128) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have := mul_le_mul_of_nonneg_left hJT (by norm_num : (0 : ℝ) ≤ 2 / 2 ^ 52)
    linarith only [this]
  have h4 : (1 : ℝ) / 2 ^ 52 * (2 / 2 ^ 52 * 65 / 128) + 1 / 2 ^ 52 * (1 / 2 ^ 91 / 128) +
      1 / 2 ^ 198 + 1 / 2 ^ 91 / 128 ≤ 1 / 2 ^ 88 := by norm_num
  linarith only [k4, hv, hvs, hsJ, h3, h4, hE]

set_option maxHeartbeats 1000000 in
/-- **The Payne–Hanek path in any mode.** -/
theorem scpPHM_spec (m : Mode) (cos : Bool) {lo hi : ℚ} (hlo : (lo : ℝ) < Real.pi)
    (hhi : Real.pi < hi) {T0 T1 T2 T3 : List (BitVec 64)} (hl0 : T0.length = 256)
    (hl1 : T1.length = 256) (hl2 : T2.length = 256) (hl3 : T3.length = 256)
    (hrows : ∀ b, 147 ≤ b → b ≤ 254 → crRowOK lo hi T0 T1 T2 T3 b = true)
    {x : Binary32} (hx : F32.Fin32 x) (hbig : 2 ^ 20 ≤ |F32.val x|) :
    ∃ N : ℤ,
      ((scpPHU m cos (crPHFM m T0 T1 T2 T3
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).2.toNat : ℤ) = N % 2 ∧
      Fin64 (scpPHU m cos (crPHFM m T0 T1 T2 T3
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1 ∧
      |(|F32.val x| / Real.pi + scpS0 cos - N)| ≤ 129 / 256 + 1 / 2 ^ 56 ∧
      |val (scpPHU m cos (crPHFM m T0 T1 T2 T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1 -
        (|F32.val x| / Real.pi + scpS0 cos - N)| ≤
        6 * u * |(|F32.val x| / Real.pi + scpS0 cos - N)| + 1 / 2 ^ 88 := by
  obtain ⟨K, hidx, hfin, hT, htT⟩ := crPHM_spec m hlo hhi hl0 hl1 hl2 hl3 hrows x hx hbig
  set ph := crPHFM m T0 T1 T2 T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with hph
  set A := |F32.val x| with hA
  set T := A * (128 / Real.pi) - K with hTd
  set c : ℤ := if cos then 64 else 0 with hc
  set L := K + 64 + c with hL
  obtain ⟨hj, hpar⟩ := scpW_spec cos ph.2 K hidx
  refine ⟨L / 128, ?_, ?_⟩
  · exact hpar
  obtain ⟨J, hJ⟩ : ∃ J : ℤ, J = L % 128 - 64 := ⟨_, rfl⟩
  rw [← hJ] at hj
  have hJb : -64 ≤ J ∧ J ≤ 63 := by
    constructor <;> omega
  have hU : A / Real.pi + scpS0 cos - ((L / 128 : ℤ) : ℝ) = (J + T) / 128 := by
    have e1 : ((L % 128 : ℤ) : ℝ) = K + 64 + c - 128 * ((L / 128 : ℤ) : ℝ) := by
      have : L % 128 = K + 64 + c - 128 * (L / 128) := by omega
      rw [this]; push_cast; ring
    have e2 : scpS0 cos = (c : ℝ) / 128 := by
      rw [scpS0, hc]; split_ifs <;> norm_num
    rw [hJ, hTd, e2]
    push_cast
    rw [e1]
    ring
  rw [hU]
  -- the operations
  obtain ⟨h7f, h7v⟩ := wcp2m7_spec
  push_cast at h7v
  obtain ⟨hjf, hjv⟩ := cvt64M_exact m ((scpW cos ph.2 &&& 127#32).setWidth 64 - 64#64)
    (by rw [hj]; rw [abs_lt]; constructor <;> norm_num <;> omega)
  rw [hj] at hjv
  have hJr : |(J : ℝ)| ≤ 64 := by
    have : |J| ≤ 64 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have hu : 2 * u = 1 / 4503599627370496 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 198 := by
    unfold η; rw [show (1 : ℝ) / 2 ^ 198 = 2 * 2 ^ (-199 : ℤ) by norm_num]
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-199 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this]
  have hη0 : 0 ≤ 2 * η := by positivity
  rw [hu] at htT
  have hTa := abs_le.mp hT
  have htb : |val ph.1| ≤ 1 := by
    have := abs_le_of_sub htT; linarith only [hT, this]
  obtain ⟨hsf, hse⟩ := addM_err m hjf hfin (by
    rw [hjv]; refine fin_le ?_; have := abs_add_le (J : ℝ) (val ph.1); linarith only [hJr, htb, this])
  rw [hjv, hu] at hse
  set s := ExecFloat.Binary.add (cvt64M m ((scpW cos ph.2 &&& 127#32).setWidth 64 - 64#64)) ph.1 m
  have hTJ : |T| ≤ |(J : ℝ) + T| + 1 / 2 ^ 49 := by
    by_cases hJ0 : J = 0
    · rw [hJ0]; simp
    · have h1 : (1 : ℝ) ≤ |(J : ℝ)| := by exact_mod_cast Int.one_le_abs hJ0
      have h2 := abs_sub_abs_le_abs_sub (J : ℝ) (-T)
      rw [abs_neg, sub_neg_eq_add] at h2
      have h3 : (1 : ℝ) / 2 + 1 / 2 ^ 50 ≤ 1 - (1 / 2 + 1 / 2 ^ 50) + 1 / 2 ^ 49 := by norm_num
      linarith only [h1, h2, hT, h3]
  obtain ⟨hvf, hve⟩ := mulM_err m hsf h7f (by
    rw [h7v]; refine fin_le ?_
    have := abs_add_le (J : ℝ) (val ph.1)
    have := abs_le_of_sub hse
    have h3 : |(J : ℝ) + val ph.1| ≤ 66 := by linarith
    have h4 : 1 / 4503599627370496 * |(J : ℝ) + val ph.1| ≤ 1 / 4503599627370496 * 66 :=
      mul_le_mul_of_nonneg_left h3 (by norm_num)
    have h5 : |val s| ≤ 67 := by linarith only [this, h4]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128)]; linarith only [h5])
  rw [h7v, hu] at hve
  refine ⟨hvf, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
    have := abs_add_le (J : ℝ) T
    have h1 : (64 + (1 / 2 + 1 / 2 ^ 50)) / 128 ≤ (129 / 256 + 1 / 2 ^ 56 : ℝ) := by norm_num
    have h2 : |(J : ℝ) + T| / 128 ≤ (64 + (1 / 2 + 1 / 2 ^ 50)) / 128 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); linarith only [this, hJr, hT]
    linarith only [h1, h2]
  · have := scpPH_err (J := (J : ℝ)) (T := T) (t := val ph.1) (s := val s) (by norm_num) hJr hT hTJ htT hse
      hve hη0 hη
    rw [show 6 * u = 3 * (2 * u) by ring, hu]
    exact this

end Mathri.Sin
