/-
The reductions of the CellPoly `tanf` (docs/cellpoly.md, docs/tanf.md), in any rounding mode:
`2a/π = N + W` (`a = |x|`), with `|W| ≤ 65/128 + 2^-56`.

* `a < 2^20`: the fast reduction of the CellPoly `sinf` (`Mathri.Sin.scpRedA`) on `2a = a + a`
  (exact), which is on the binary32 grid and below `2^21`;
* `a ≥ 2^20`: the 128-bit Payne–Hanek reduction of `mathri_sinf_cr` (`Mathri.Sin.crPHFM`), which
  gives `t` near `T = a·128/π - K` and `K mod 256`, then

      w = (K + 32) mod 256,   j = (w mod 64) - 32,   N ≡ w >> 6 (mod 2)
      u = ((double)j + t)·2^-6

  so that `2a/π = N + (j + T)/64` with `N = ⌊(K + 32)/64⌋`.

Both give `u` within `6u·|W| + 2^-88` of `W`.
-/
module

public import Mathri.Sin.F32.CR.CellPoly.RedPH
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Tan

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The fast path -/

/-- The fast reduction of `tanf` in the mode `m`, for `a = |x|`: that of `sinf` on `a + a`. -/
noncomputable def tcpRedM (m : Mode) (x : Binary32) : Binary64 × BitVec 64 :=
  scpRedA m false (ExecFloat.Binary.add (extM m (ExecFloat.Binary.abs x))
    (extM m (ExecFloat.Binary.abs x)) m)

/-- **The fast reduction in any mode.** -/
theorem tcpRedM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 4096 ≤ |F32.val x|) (hhi : |F32.val x| < 2 ^ 20) :
    ∃ K : ℤ, (tcpRedM m x).2.toNat % 2 = (K % 2).toNat ∧ Fin64 (tcpRedM m x).1 ∧
      |(2 * |F32.val x| / Real.pi - K)| ≤ 1 / 2 + 1 / 2 ^ 20 ∧
      |val (tcpRedM m x).1 - (2 * |F32.val x| / Real.pi - K)| ≤
        (6 * u + 1 / 2 ^ 68) * |(2 * |F32.val x| / Real.pi - K)| + 1 / 2 ^ 88 := by
  have haf := F32.abs_fin hx
  have hav := F32.val_abs hx
  obtain ⟨hxdf, hxdv⟩ := extM_spec m haf
  rw [hav] at hxdv
  obtain ⟨n, e, hne, hn, he⟩ := hav ▸ F32.onGrid_val haf
  have g2 : OnGrid (|F32.val x| + |F32.val x|) := by
    refine ⟨n, e + 1, ?_, by omega, by omega⟩
    rw [hne, zpow_add₀ (by norm_num), zpow_one]; ring
  have hgA : F32.OnGrid (2 * |F32.val x|) := by
    refine ⟨n, e + 1, ?_, hn, by omega⟩
    rw [hne, zpow_add₀ (by norm_num), zpow_one]; ring
  obtain ⟨haf2, hav2⟩ := addM_exact m hxdf hxdf (by
    rw [hxdv]; refine fin_le ?_
    rw [abs_of_nonneg (by positivity)]; linarith only [hhi, abs_nonneg (F32.val x)]) (by
    rw [hxdv]; exact g2)
  rw [hxdv, ← two_mul] at hav2
  obtain ⟨K, h1, h2, h3, h4⟩ := scpRedA_spec m false haf2 hav2 hgA (by linarith only [hlo])
    (by linarith only [hhi])
  simp only [scpS0, Bool.false_eq_true, ite_false, add_zero] at h3 h4
  exact ⟨K, h1, h2, h3, h4⟩

/-! ## The Payne–Hanek path -/

/-- `2^-6`. -/
def wcp2m6 : Nat := 0x3f90000000000000

/-- The index of the table entry: `K + 32` mod 256. -/
def tcpW (idx : BitVec 32) : BitVec 32 := (idx + 32#32) &&& 255#32

/-- The tail of the Payne–Hanek path in the mode `m`, from `(t, idx)`: `u` and the word whose bit 0
is the parity of `N`. -/
noncomputable def tcpPHU (m : Mode) (ph : Binary64 × BitVec 32) : Binary64 × BitVec 32 :=
  (ExecFloat.Binary.mul
    (ExecFloat.Binary.add (cvt64M m ((tcpW ph.2 &&& 63#32).setWidth 64 - 32#64)) ph.1 m)
    (ExecFloat.Binary.ofNatBits wcp2m6) m, tcpW ph.2 >>> 6)

set_option maxRecDepth 10000 in
theorem wcp2m6_spec : Fin64 (ExecFloat.Binary.ofNatBits wcp2m6 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wcp2m6 : Binary64) = (1 / 64 : ℚ) :=
  of_decodes (by decide +kernel)

/-- The integers of the tail: `j` and the parity of `N`. -/
private theorem tcpW_spec (idx : BitVec 32) (K : ℤ) (hK : (idx.toNat : ℤ) = K % 256) :
    ((tcpW idx &&& 63#32).setWidth 64 - 32#64).toInt = (K + 32) % 64 - 32 ∧
      ((tcpW idx >>> 6).toNat : ℤ) % 2 = ((K + 32) / 64) % 2 := by
  have hw : ((tcpW idx).toNat : ℤ) = (K + 32) % 256 := by
    unfold tcpW
    rw [BitVec.toNat_and, show (255#32).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
    have hi := idx.isLt
    simp only [BitVec.toNat_ofNat]
    push_cast; omega
  generalize tcpW idx = w at hw
  have hw1 : (((w &&& 63#32).setWidth 64).toNat) = w.toNat % 64 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (63#32).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  have hr := Nat.mod_lt w.toNat (by norm_num : 64 > 0)
  have hw2 : (w &&& 63#32).setWidth 64 = BitVec.ofNat 64 (w.toNat % 64) := by
    apply BitVec.eq_of_toNat_eq; rw [hw1, BitVec.toNat_ofNat]; omega
  constructor
  · rw [hw2]
    have key : ∀ r < 64, ((BitVec.ofNat 64 r) - 32#64).toInt = (r : ℤ) - 32 := by
      intro r hr; interval_cases r <;> rfl
    rw [key _ hr]
    push_cast
    omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h1 := w.isLt
    omega

/-- The error of the tail, on reals: `t` near `T`, `s = J + t` and `v = s/64` rounded. -/
private theorem tcpPH_err {J T t s v E e : ℝ} (he : e = 1 / 2 ^ 52) (hJ : |J| ≤ 32)
    (hT : |T| ≤ 1 / 2 + 1 / 2 ^ 50) (hTJ : |T| ≤ |J + T| + 1 / 2 ^ 49)
    (ht : |t - T| ≤ e * |T| + 1 / 2 ^ 94) (hs : |s - (J + t)| ≤ e * |J + t| + E)
    (hv : |v - s * (1 / 64)| ≤ e * |s * (1 / 64)| + E) (hE : E ≤ 1 / 2 ^ 198) :
    |v - (J + T) / 64| ≤ 3 * e * |(J + T) / 64| + 1 / 2 ^ 88 := by
  subst he
  have k1 : |J + t| ≤ |J + T| + |t - T| := by
    have := abs_add_le (J + T) (t - T); rw [show J + T + (t - T) = J + t by ring] at this
    exact this
  have k2 : |s - (J + T)| ≤ |s - (J + t)| + |t - T| := by
    have := abs_add_le (s - (J + t)) (t - T); rw [show s - (J + t) + (t - T) = s - (J + T) by ring]
      at this; exact this
  have k3 : |s * (1 / 64)| ≤ |J + T| / 64 + |s - (J + T)| / 64 := by
    rw [show s * (1 / 64) = (J + T) / 64 + (s - (J + T)) / 64 by ring]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    simp only [abs_div, abs_of_pos (show (0 : ℝ) < 64 by norm_num)]
  have k4 : |v - (J + T) / 64| ≤ |v - s * (1 / 64)| + |s - (J + T)| / 64 := by
    rw [show v - (J + T) / 64 = (v - s * (1 / 64)) + (s - (J + T)) / 64 by ring]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    simp only [abs_div, abs_of_pos (show (0 : ℝ) < 64 by norm_num)]
  have hU : |(J + T) / 64| = |J + T| / 64 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
  rw [hU]
  have hJT : |J + T| ≤ 33 := by
    have := abs_add_le J T; linarith only [this, hJ, hT]
  have htT : |t - T| ≤ 1 / 2 ^ 52 * |J + T| + 1 / 2 ^ 93 := by
    have : 1 / 2 ^ 52 * |T| ≤ 1 / 2 ^ 52 * (|J + T| + 1 / 2 ^ 49) :=
      mul_le_mul_of_nonneg_left hTJ (by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 49) + 1 / 2 ^ 94 ≤ 1 / 2 ^ 93 := by norm_num
    linarith only [this, ht, h2]
  have hsJ : |s - (J + T)| ≤ 2 / 2 ^ 52 * |J + T| + 1 / 2 ^ 91 := by
    have : 1 / 2 ^ 52 * |J + t| ≤ 1 / 2 ^ 52 * (|J + T| + (1 / 2 ^ 52 * |J + T| + 1 / 2 ^ 93)) :=
      mul_le_mul_of_nonneg_left (k1.trans (by linarith only [htT])) (by norm_num)
    have h65 : 1 / 2 ^ 52 * (1 / 2 ^ 52 * |J + T|) ≤ 1 / 2 ^ 52 * (1 / 2 ^ 52 * 33) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hJT (by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 52 * 33) + 1 / 2 ^ 52 * (1 / 2 ^ 93) + 1 / 2 ^ 198 +
        1 / 2 ^ 93 ≤ 1 / 2 ^ 91 := by norm_num
    linarith only [k2, hs, this, h65, h2, htT, hE]
  have hvs : 1 / 2 ^ 52 * |s * (1 / 64)| ≤
      1 / 2 ^ 52 * (|J + T| / 64 + (2 / 2 ^ 52 * |J + T| + 1 / 2 ^ 91) / 64) :=
    mul_le_mul_of_nonneg_left (k3.trans (by linarith only [hsJ])) (by norm_num)
  have h3 : 1 / 2 ^ 52 * (2 / 2 ^ 52 * |J + T| / 64) ≤ 1 / 2 ^ 52 * (2 / 2 ^ 52 * 33 / 64) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have := mul_le_mul_of_nonneg_left hJT (by norm_num : (0 : ℝ) ≤ 2 / 2 ^ 52)
    linarith only [this]
  have h4 : (1 : ℝ) / 2 ^ 52 * (2 / 2 ^ 52 * 33 / 64) + 1 / 2 ^ 52 * (1 / 2 ^ 91 / 64) +
      1 / 2 ^ 198 + 1 / 2 ^ 91 / 64 ≤ 1 / 2 ^ 88 := by norm_num
  linarith only [k4, hv, hvs, hsJ, h3, h4, hE]

set_option maxHeartbeats 1000000 in
/-- **The Payne–Hanek path in any mode.** -/
theorem tcpPHM_spec (m : Mode) {lo hi : ℚ} (hlo : (lo : ℝ) < Real.pi)
    (hhi : Real.pi < hi) {T0 T1 T2 T3 : List (BitVec 64)} (hl0 : T0.length = 256)
    (hl1 : T1.length = 256) (hl2 : T2.length = 256) (hl3 : T3.length = 256)
    (hrows : ∀ b, 147 ≤ b → b ≤ 254 → crRowOK lo hi T0 T1 T2 T3 b = true)
    {x : Binary32} (hx : F32.Fin32 x) (hbig : 2 ^ 20 ≤ |F32.val x|) :
    ∃ N : ℤ,
      ((tcpPHU m (crPHFM m T0 T1 T2 T3
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).2.toNat : ℤ) % 2 = N % 2 ∧
      Fin64 (tcpPHU m (crPHFM m T0 T1 T2 T3
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1 ∧
      |(2 * |F32.val x| / Real.pi - N)| ≤ 65 / 128 + 1 / 2 ^ 56 ∧
      |val (tcpPHU m (crPHFM m T0 T1 T2 T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1 -
        (2 * |F32.val x| / Real.pi - N)| ≤
        6 * u * |(2 * |F32.val x| / Real.pi - N)| + 1 / 2 ^ 88 := by
  obtain ⟨K, hidx, hfin, hT, htT⟩ := crPHM_spec m hlo hhi hl0 hl1 hl2 hl3 hrows x hx hbig
  set ph := crPHFM m T0 T1 T2 T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with hph
  set A := |F32.val x| with hA
  set T := A * (128 / Real.pi) - K with hTd
  set L := K + 32 with hL
  obtain ⟨hj, hpar⟩ := tcpW_spec ph.2 K hidx
  refine ⟨L / 64, ?_, ?_⟩
  · exact hpar
  obtain ⟨J, hJ⟩ : ∃ J : ℤ, J = L % 64 - 32 := ⟨_, rfl⟩
  rw [← hJ] at hj
  have hJb : -32 ≤ J ∧ J ≤ 31 := by
    constructor <;> omega
  have hU : 2 * A / Real.pi - ((L / 64 : ℤ) : ℝ) = (J + T) / 64 := by
    have e1 : ((L % 64 : ℤ) : ℝ) = K + 32 - 64 * ((L / 64 : ℤ) : ℝ) := by
      have : L % 64 = K + 32 - 64 * (L / 64) := by omega
      rw [this]; push_cast; ring
    rw [hJ, hTd]
    push_cast
    rw [e1]
    ring
  rw [hU]
  -- the operations
  obtain ⟨h6f, h6v⟩ := wcp2m6_spec
  push_cast at h6v
  obtain ⟨hjf, hjv⟩ := cvt64M_exact m ((tcpW ph.2 &&& 63#32).setWidth 64 - 32#64)
    (by rw [hj]; rw [abs_lt]; constructor <;> norm_num <;> omega)
  rw [hj] at hjv
  have hJr : |(J : ℝ)| ≤ 32 := by
    have : |J| ≤ 32 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have hu : 2 * u = 1 / 4503599627370496 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 198 := by
    unfold η; rw [show (1 : ℝ) / 2 ^ 198 = 2 * 2 ^ (-199 : ℤ) by norm_num]
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-199 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this]
  rw [hu] at htT
  have htb : |val ph.1| ≤ 1 := by
    have := abs_le_of_sub htT; linarith only [hT, this]
  obtain ⟨hsf, hse⟩ := addM_err m hjf hfin (by
    rw [hjv]; refine fin_le ?_; have := abs_add_le (J : ℝ) (val ph.1); linarith only [hJr, htb, this])
  rw [hjv, hu] at hse
  set s := ExecFloat.Binary.add (cvt64M m ((tcpW ph.2 &&& 63#32).setWidth 64 - 32#64)) ph.1 m
  have hTJ : |T| ≤ |(J : ℝ) + T| + 1 / 2 ^ 49 := by
    by_cases hJ0 : J = 0
    · rw [hJ0]; simp
    · have h1 : (1 : ℝ) ≤ |(J : ℝ)| := by exact_mod_cast Int.one_le_abs hJ0
      have h2 := abs_sub_abs_le_abs_sub (J : ℝ) (-T)
      rw [abs_neg, sub_neg_eq_add] at h2
      have h3 : (1 : ℝ) / 2 + 1 / 2 ^ 50 ≤ 1 - (1 / 2 + 1 / 2 ^ 50) + 1 / 2 ^ 49 := by norm_num
      linarith only [h1, h2, hT, h3]
  obtain ⟨hvf, hve⟩ := mulM_err m hsf h6f (by
    rw [h6v]; refine fin_le ?_
    have := abs_add_le (J : ℝ) (val ph.1)
    have := abs_le_of_sub hse
    have h3 : |(J : ℝ) + val ph.1| ≤ 34 := by linarith
    have h4 : 1 / 4503599627370496 * |(J : ℝ) + val ph.1| ≤ 1 / 4503599627370496 * 34 :=
      mul_le_mul_of_nonneg_left h3 (by norm_num)
    have h5 : |val s| ≤ 35 := by linarith only [this, h4]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]; linarith only [h5])
  rw [h6v, hu] at hve
  refine ⟨hvf, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    have := abs_add_le (J : ℝ) T
    have h1 : (32 + (1 / 2 + 1 / 2 ^ 50)) / 64 ≤ (65 / 128 + 1 / 2 ^ 56 : ℝ) := by norm_num
    have h2 : |(J : ℝ) + T| / 64 ≤ (32 + (1 / 2 + 1 / 2 ^ 50)) / 64 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); linarith only [this, hJr, hT]
    linarith only [h1, h2]
  · have := tcpPH_err (J := (J : ℝ)) (T := T) (t := val ph.1) (s := val s) (by norm_num) hJr hT hTJ
      htT hse hve hη
    rw [show 6 * u = 3 * (2 * u) by ring, hu]
    exact this

end Mathri.Tan
