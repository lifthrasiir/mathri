/-
The reduction of the CellPoly `sinpif` and `cospif` (`Mathri.Pi.pcSinF`, `pcCosF`) in any mode
`m`, for a finite binary32 `x` with `A = |x|` zero or in `[2^-29, 2^23)`:

* `s = A + 1.5·2^52` is `1.5·2^52 + K` with `K = ⌊A⌋` or `⌈A⌉` (which, the mode decides), and
  the low bit of its word is the parity of `K`;
* `u = A - K` exactly, a multiple of `2^-52` with `|u| ≤ 1`; then `v = 1/2 - |u|`,
  `1/2 - |v|` (`sinpi`'s `r`) and `|v|` (`cospi`'s) are exact too (`pcRed_spec`);
* `sin(πA) = (-1)^K·sign(u)·sin(πr)` and `cos(πA) = (-1)^K·sign(v)·sin(π|v|)` (`pc_sin_fold`,
  `pc_cos_fold`), and `r` is the same for both `K` (`pc_rS_floor`, `pc_rC_floor`).
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Fn
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.SignBit

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## Exact steps -/

private theorem pc_big_le {v : ℝ} (h : |v| ≤ 2 ^ 60) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)

/-- A multiple of `2^-52` below `2^53·2^-52` in magnitude is a binary64. -/
private theorem grid52 {n : ℤ} (hn : |n| < 2 ^ 53) : OnGrid ((n : ℝ) * 2 ^ (-52 : ℤ)) :=
  ⟨n, -52, rfl, hn, by norm_num⟩

theorem pcAbs_spec {u : Binary64} (hu : Fin64 u) : Fin64 (pcAbs u) ∧ val (pcAbs u) = |val u| := by
  have e : pcAbs u = ExecFloat.Binary.abs u := by
    rw [abs_eq_word, pcAbs, toNat_and_mag64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (toNatBits_lt64 u)]
  rw [e]; exact ⟨abs_fin hu, val_abs hu⟩

/-- `a - b` exactly where the result is a multiple of `2^-52` below 2 in magnitude. -/
private theorem sub52 (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) {n : ℤ}
    (hn : |n| < 2 ^ 53) (hv : val a - val b = n * 2 ^ (-52 : ℤ)) :
    Fin64 (sub64M m a b) ∧ val (sub64M m a b) = n * 2 ^ (-52 : ℤ) := by
  have hb' : |val a - val b| ≤ 2 ^ (1023 : ℤ) := by
    rw [hv]; refine pc_big_le ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-52 : ℤ))]
    have : |(n : ℝ)| < 2 ^ 53 := by exact_mod_cast hn
    have h2 : (2 : ℝ) ^ (-52 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    nlinarith [abs_nonneg (n : ℝ)]
  obtain ⟨f, v⟩ := subM_spec m ha hb hb'
  exact ⟨f, by rw [v, hv]; exact roundAtM_of_onGrid m (grid52 hn)⟩

/-- An integer of `[2^52, 2^53)` held by a binary64, minus `1.5·2^52`, exactly. -/
private theorem int_sub_SH (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) {N : ℤ}
    (hav : val a = N) (hbv : val b = 6755399441055744) (hN0 : 6755399441055744 ≤ N)
    (hN1 : N ≤ 6755399441055744 + 2 ^ 24 + 1) :
    Fin64 (sub64M m a b) ∧ val (sub64M m a b) = ((N - 6755399441055744 : ℤ) : ℝ) := by
  have hg := onGrid_int (N - 6755399441055744) (by rw [abs_lt]; constructor <;> omega)
  have hb' : |val a - val b| ≤ 2 ^ (1023 : ℤ) := by
    rw [hav, hbv]; refine pc_big_le ?_
    have : ((N : ℝ)) ≤ 6755399441055744 + 2 ^ 24 + 1 := by exact_mod_cast hN1
    have : (6755399441055744 : ℝ) ≤ N := by exact_mod_cast hN0
    rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨f, v⟩ := subM_spec m ha hb hb'
  refine ⟨f, ?_⟩
  rw [v, hav, hbv, show (N : ℝ) - 6755399441055744 = ((N - 6755399441055744 : ℤ) : ℝ) by
    push_cast; ring]
  exact roundAtM_of_onGrid m hg

private theorem pc_consts :
    (Fin64 (f64w wPCSH) ∧ val (f64w wPCSH) = 6755399441055744) ∧
    (Fin64 (f64w wPCHalf) ∧ val (f64w wPCHalf) = 1 / 2) := by
  refine ⟨?_, ?_⟩
  · have h := of_decodes (w := wPCSH) (q := 6755399441055744) (by decide +kernel)
    push_cast at h; exact h
  · have h := of_decodes (w := wPCHalf) (q := 1 / 2) (by decide +kernel)
    push_cast at h; exact h

/-- `A = |x|` as a multiple of `2^-52`. -/
private theorem pc_A52 {x : Binary32} (hx : F32.Fin32 x)
    (hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x|) :
    ∃ n : ℤ, 0 ≤ n ∧ |F32.val x| = n * 2 ^ (-52 : ℤ) := by
  rcases hA with h | h
  · exact ⟨0, le_refl _, by rw [h]; simp⟩
  · obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-29) h
    refine ⟨|n|, abs_nonneg _, ?_⟩
    rw [hn, show (-29 : ℤ) - 23 = -52 by norm_num, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-52 : ℤ)), Int.cast_abs]

set_option maxHeartbeats 1000000 in
/-- **The reduction in any mode**, below `2^24`, with `|x| - K < 1` (`K` is `|x|` rounded down
or up). -/
theorem pcRed_spec_lt (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x|) (h24 : |F32.val x| < 2 ^ 24) :
    ∃ K : ℤ, 0 ≤ K ∧ |(|F32.val x|) - K| ≤ 1 ∧ |F32.val x| - K < 1 ∧
      ExecFloat.Binary.toNatBits (pcS m x) % 2 = (K % 2).toNat ∧
      ∃ n : ℤ, |n| ≤ 2 ^ 52 ∧ |F32.val x| - K = n * 2 ^ (-52 : ℤ) ∧
        Fin64 (pcU m x) ∧ val (pcU m x) = n * 2 ^ (-52 : ℤ) := by
  obtain ⟨⟨hSHf, hSHv⟩, -⟩ := pc_consts
  obtain ⟨haf, hav⟩ : Fin64 (pcA m x) ∧ val (pcA m x) = F32.val (ExecFloat.Binary.abs x) :=
    extM_spec m (F32.abs_fin hx)
  rw [F32.val_abs hx] at hav
  set A := |F32.val x| with hAdef
  have hA0 : 0 ≤ A := abs_nonneg _
  -- s = SH + K
  obtain ⟨hsf, hsv⟩ : Fin64 (pcS m x) ∧
      val (pcS m x) = Model.roundAt fmt (val (pcA m x) + val (f64w wPCSH)) m :=
    addM_spec m haf hSHf (by
      rw [hav, hSHv]; refine pc_big_le ?_; rw [abs_of_nonneg (by positivity)]; linarith)
  rw [hav, hSHv] at hsv
  set n0 := ⌊A⌋ with hn0
  have hf0 : (n0 : ℝ) ≤ A := Int.floor_le _
  have hf1 : A < n0 + 1 := Int.lt_floor_add_one _
  have hn00 : 0 ≤ n0 := Int.floor_nonneg.2 hA0
  have hn0b : n0 < 2 ^ 24 := by
    have : (n0 : ℝ) < 2 ^ 24 := hf0.trans_lt h24
    exact_mod_cast this
  have g0 := onGrid_int (6755399441055744 + n0) (by rw [abs_lt]; constructor <;> omega)
  have g1 := onGrid_int (6755399441055744 + n0 + 1) (by rw [abs_lt]; constructor <;> omega)
  push_cast at g0 g1
  obtain ⟨b0, b1⟩ := roundAtM_between m g0 g1 (z := A + 6755399441055744) (by linarith)
    (by linarith)
  rw [← hsv] at b0 b1
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val (pcS m x) = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hsf) 52 (by
      rw [abs_of_pos (by linarith)]; norm_num; linarith)
    exact ⟨n, by rw [hn]; norm_num⟩
  rw [hN] at b0 b1
  have c0 : 6755399441055744 + n0 ≤ N := by
    have : ((6755399441055744 + n0 : ℤ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have c1 : N ≤ 6755399441055744 + n0 + 1 := by
    have : (N : ℝ) ≤ ((6755399441055744 + n0 + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set K := N - 6755399441055744 with hK
  have hKA : |A - K| ≤ 1 := by
    rcases (show K = n0 ∨ K = n0 + 1 by omega) with e | e <;>
      rw [e] <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  -- the parity
  have hpar : ExecFloat.Binary.toNatBits (pcS m x) % 2 = (K % 2).toNat := by
    have hw := toNatBits_int (pcS m x) hsf N hN (by omega) (by omega)
    have : ((ExecFloat.Binary.toNatBits (pcS m x) : ℤ) % 2) = K % 2 := by omega
    omega
  -- k = s - SH = K, u = A - K
  obtain ⟨hkf, hkv⟩ := int_sub_SH m hsf hSHf hN hSHv (by omega) (by omega)
  obtain ⟨nA, hnA0, hnA⟩ := pc_A52 hx hA
  have hnA' : A = nA * 2 ^ (-52 : ℤ) := hnA
  have hAK : A - K = (nA - K * 2 ^ 52 : ℤ) * 2 ^ (-52 : ℤ) := by
    rw [hnA']; push_cast
    rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]; ring
  have hn52 : |nA - K * 2 ^ 52| ≤ 2 ^ 52 := by
    have h1 := hKA
    rw [hAK, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-52 : ℤ)),
      show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num, mul_one_div,
      div_le_one (by positivity)] at h1
    exact_mod_cast h1
  have hlt : A - K < 1 := by
    rcases (show K = n0 ∨ K = n0 + 1 by omega) with e | e <;> rw [e] <;> push_cast <;> linarith
  refine ⟨K, by omega, hKA, hlt, hpar, nA - K * 2 ^ 52, hn52, hAK, ?_⟩
  have hu := sub52 m haf hkf (n := nA - K * 2 ^ 52) (by
    have := abs_le.1 hn52; rw [abs_lt]; constructor <;> linarith)
    (by rw [hav, hkv]; exact hAK)
  exact hu

/-- **The reduction in any mode.** -/
theorem pcRed_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x|) (h23 : |F32.val x| < 2 ^ 23) :
    ∃ K : ℤ, 0 ≤ K ∧ |(|F32.val x|) - K| ≤ 1 ∧
      ExecFloat.Binary.toNatBits (pcS m x) % 2 = (K % 2).toNat ∧
      ∃ n : ℤ, |n| ≤ 2 ^ 52 ∧ |F32.val x| - K = n * 2 ^ (-52 : ℤ) ∧
        Fin64 (pcU m x) ∧ val (pcU m x) = n * 2 ^ (-52 : ℤ) := by
  obtain ⟨K, h0, h1, -, h2⟩ := pcRed_spec_lt m hx hA (h23.trans (by norm_num))
  exact ⟨K, h0, h1, h2⟩

/-- **The folds**: from `u = n·2^-52` with `|n| ≤ 2^52`, `v = 1/2 - |u|`, `1/2 - |v|` and `|v|`
exactly, as multiples of `2^-52`. -/
theorem pcFold_spec (m : Mode) {x : Binary32} {n : ℤ} (hn : |n| ≤ 2 ^ 52)
    (huf : Fin64 (pcU m x)) (huv : val (pcU m x) = n * 2 ^ (-52 : ℤ)) :
    Fin64 (pcV m x) ∧ val (pcV m x) = 1 / 2 - |val (pcU m x)| ∧
    Fin64 (pcRS m x) ∧ val (pcRS m x) = 1 / 2 - |val (pcV m x)| ∧
    Fin64 (pcRC m x) ∧ val (pcRC m x) = |val (pcV m x)| ∧
    (∃ k : ℤ, val (pcRS m x) = k * 2 ^ (-52 : ℤ)) ∧
    (∃ k : ℤ, val (pcRC m x) = k * 2 ^ (-52 : ℤ)) := by
  obtain ⟨-, ⟨hHf, hHv⟩⟩ := pc_consts
  have hp : (0 : ℝ) < 2 ^ (-52 : ℤ) := by positivity
  have e2 : (1 / 2 : ℝ) = ((2 ^ 51 : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by norm_num
  obtain ⟨na, hna⟩ : ∃ na : ℤ, na = |n| := ⟨_, rfl⟩
  have hna0 : 0 ≤ na := hna ▸ abs_nonneg n
  have hna1 : na ≤ 2 ^ 52 := hna ▸ hn
  have habs : |val (pcU m x)| = (na : ℝ) * 2 ^ (-52 : ℤ) := by
    rw [huv, abs_mul, abs_of_pos hp, hna, Int.cast_abs]
  obtain ⟨haf, hav⟩ := pcAbs_spec huf
  obtain ⟨hvf, hvv⟩ : Fin64 (pcV m x) ∧ val (pcV m x) = ((2 ^ 51 - na : ℤ) : ℝ) * 2 ^ (-52 : ℤ) :=
    sub52 m hHf haf (by rw [abs_lt]; constructor <;> linarith)
      (by rw [hHv, hav, habs, e2]; push_cast; ring)
  have hvv' : val (pcV m x) = 1 / 2 - |val (pcU m x)| := by
    rw [hvv, habs, e2]; push_cast; ring
  obtain ⟨nb, hnb⟩ : ∃ nb : ℤ, nb = |2 ^ 51 - na| := ⟨_, rfl⟩
  have hnb0 : 0 ≤ nb := hnb ▸ abs_nonneg _
  have hnb1 : nb ≤ 2 ^ 51 := hnb ▸ abs_le.2 ⟨by linarith, by linarith⟩
  have habs2 : |val (pcV m x)| = (nb : ℝ) * 2 ^ (-52 : ℤ) := by
    rw [hvv, abs_mul, abs_of_pos hp, hnb, Int.cast_abs]
  obtain ⟨hvaf, hvav⟩ := pcAbs_spec hvf
  obtain ⟨hrf, hrv⟩ : Fin64 (pcRS m x) ∧ val (pcRS m x) = ((2 ^ 51 - nb : ℤ) : ℝ) * 2 ^ (-52 : ℤ) :=
    sub52 m hHf hvaf (by rw [abs_lt]; constructor <;> linarith)
      (by rw [hHv, hvav, habs2, e2]; push_cast; ring)
  refine ⟨hvf, hvv', hrf, ?_, hvaf, hvav, ⟨_, hrv⟩, ⟨nb, ?_⟩⟩
  · rw [hrv, habs2, e2]; push_cast; ring
  · exact hvav.trans habs2

/-! ## The trigonometry -/

/-- `sin(πt) = sign(t)·sin(πr)` with `r = 1/2 - |1/2 - |t||`, for `|t| ≤ 1`. -/
theorem pc_sin_fold {t : ℝ} (ht : |t| ≤ 1) :
    Real.sin (Real.pi * t) =
      (if t < 0 then -1 else 1) * Real.sin (Real.pi * (1 / 2 - abs (1 / 2 - |t|))) := by
  have key : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      Real.sin (Real.pi * w) = Real.sin (Real.pi * (1 / 2 - |1 / 2 - w|)) := by
    intro w h0 h1
    rcases abs_cases (1 / 2 - w) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; ring_nf
    · rw [h, show Real.pi * (1 / 2 - -(1 / 2 - w)) = Real.pi - Real.pi * w by ring,
        Real.sin_pi_sub]
  split_ifs with hneg
  · have := key (-t) (by linarith) (by rw [abs_of_neg hneg] at ht; linarith)
    rw [abs_of_neg hneg]
    rw [show Real.pi * (-t) = -(Real.pi * t) by ring, Real.sin_neg] at this
    linarith
  · push Not at hneg
    rw [abs_of_nonneg hneg, one_mul]
    exact key t hneg (by rw [abs_of_nonneg hneg] at ht; exact ht)

/-- `cos(πt) = sign(v)·sin(π|v|)` with `v = 1/2 - |t|`. -/
theorem pc_cos_fold (t : ℝ) :
    Real.cos (Real.pi * t) =
      (if 1 / 2 - |t| < 0 then -1 else 1) * Real.sin (Real.pi * abs (1 / 2 - |t|)) := by
  have e : Real.cos (Real.pi * t) = Real.sin (Real.pi * (1 / 2 - |t|)) := by
    rw [show Real.pi * (1 / 2 - |t|) = Real.pi / 2 - Real.pi * |t| by ring, Real.sin_pi_div_two_sub]
    rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, show Real.pi * -t = -(Real.pi * t) by ring, Real.cos_neg]
  rw [e]
  split_ifs with hneg
  · rw [abs_of_neg hneg, show Real.pi * -(1 / 2 - |t|) = -(Real.pi * (1 / 2 - |t|)) by ring,
      Real.sin_neg]; ring
  · push Not at hneg
    rw [abs_of_nonneg hneg, one_mul]

/-- `sin(πA)` and `cos(πA)` from `A = K + t`. -/
theorem pc_shift (A t : ℝ) (K : ℤ) (h : A = K + t) :
    Real.sin (Real.pi * A) = (-1) ^ K * Real.sin (Real.pi * t) ∧
      Real.cos (Real.pi * A) = (-1) ^ K * Real.cos (Real.pi * t) := by
  rw [h, show Real.pi * (K + t) = Real.pi * t + K * Real.pi by ring]
  exact ⟨Real.sin_add_int_mul_pi _ _, Real.cos_add_int_mul_pi _ _⟩

/-! ## `r` from the floor -/

/-- `sinpi`'s `r` does not depend on the choice of `K` within 1 of `A`. -/
theorem pc_rS_floor {A : ℝ} {K : ℤ} (h : |A - K| ≤ 1) :
    1 / 2 - abs (1 / 2 - |A - K|) = 1 / 2 - |1 / 2 - (A - ⌊A⌋)| := by
  have f0 : (⌊A⌋ : ℝ) ≤ A := Int.floor_le _
  have f1 : A < ⌊A⌋ + 1 := Int.lt_floor_add_one _
  rw [abs_le] at h
  have hK1 : K ≤ ⌊A⌋ + 1 := by
    have : (K : ℝ) < ⌊A⌋ + 2 := by linarith
    have : K < ⌊A⌋ + 2 := by exact_mod_cast this
    omega
  have hK0 : ⌊A⌋ - 1 ≤ K := by
    have : (⌊A⌋ : ℝ) - 1 ≤ K := by linarith
    exact_mod_cast this
  rcases (show K = ⌊A⌋ - 1 ∨ K = ⌊A⌋ ∨ K = ⌊A⌋ + 1 by omega) with e | e | e <;> subst e <;>
    push_cast at h ⊢
  · have hf : A - ⌊A⌋ = 0 := by linarith
    rw [show A - (⌊A⌋ - 1) = 1 by linarith, hf]; norm_num
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ A - ⌊A⌋)]
  · rw [abs_of_nonpos (by linarith : A - (⌊A⌋ + 1) ≤ 0)]
    rcases abs_cases (1 / 2 - -(A - (⌊A⌋ + 1))) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases abs_cases (1 / 2 - (A - ⌊A⌋)) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2] <;> linarith

/-- `cospi`'s `r` does not depend on the choice of `K` within 1 of `A`. -/
theorem pc_rC_floor {A : ℝ} {K : ℤ} (h : |A - K| ≤ 1) :
    abs (1 / 2 - |A - K|) = |1 / 2 - (A - ⌊A⌋)| := by
  have f0 : (⌊A⌋ : ℝ) ≤ A := Int.floor_le _
  have f1 : A < ⌊A⌋ + 1 := Int.lt_floor_add_one _
  rw [abs_le] at h
  have hK1 : K ≤ ⌊A⌋ + 1 := by
    have : (K : ℝ) < ⌊A⌋ + 2 := by linarith
    have : K < ⌊A⌋ + 2 := by exact_mod_cast this
    omega
  have hK0 : ⌊A⌋ - 1 ≤ K := by
    have : (⌊A⌋ : ℝ) - 1 ≤ K := by linarith
    exact_mod_cast this
  rcases (show K = ⌊A⌋ - 1 ∨ K = ⌊A⌋ ∨ K = ⌊A⌋ + 1 by omega) with e | e | e <;> subst e <;>
    push_cast at h ⊢
  · have hf : A - ⌊A⌋ = 0 := by linarith
    rw [show A - (⌊A⌋ - 1) = 1 by linarith, hf]; norm_num
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ A - ⌊A⌋)]
  · rw [abs_of_nonpos (by linarith : A - (⌊A⌋ + 1) ≤ 0)]
    rcases abs_cases (1 / 2 - -(A - (⌊A⌋ + 1))) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases abs_cases (1 / 2 - (A - ⌊A⌋)) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2] <;> linarith

end Mathri.Pi
