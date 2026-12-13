/-
The binary64 kernel of the binary32 `log2` in any rounding mode `m` (`Mathri.Log2.l2KerGM`): for a
finite binary32 `x > 0`, within `(6·u + 1.1·A)·|log2 x| + 16η` of `log2 x` when `|x - 1| < 1/32`, and
`(3·u + A/8)·|log2 x| + 16η` otherwise (`l2KerGM_spec`), for a tail within `A·|w| + 4η` before its
last rounding (`L2TailOKM`).

The steps up to the tail stay exact in every mode: the extension (`extM_eq`: the same word as in
round-to-nearest, so the same `k`, index and `z`), the conversion of `k` (`cvt64M_small`), `k + Lh`,
`z·R` and `w = z·R - 1`, whose exact values are on the binary64 grid. The index comes from the
word of `x`, not from a rounding, so it is the same in every mode.
-/
import Mathri.Log2.F32.AnyMode.Fn
import Mathri.Log2.F32.AnyMode.Err
import Mathri.Log2.F32.Kernel

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp2 (add64M sub64M mul64M)

set_option exponentiation.threshold 2000

/-! ## Exact steps in any mode -/

/-- binary64 holds every binary32. -/
theorem b32_extends_b64 : FloatFormat.binary32.Extends FloatFormat.binary64 := by
  refine ⟨by decide, by decide, ?_⟩
  have h1 := F32.posMax_eq
  have h2 := posMax_eq
  simp only [F32.fmt, fmt] at h1 h2
  rw [h1, h2]; norm_num

/-- The extension in any mode is the same binary64 as in round-to-nearest. -/
theorem extM_eq (m : Mode) {x : Binary32} (hx : F32.Fin32 x) : extM m x = extF x := by
  unfold extM extF
  exact congrArg _ (Model.cast_eq_cast_nearest_of_extends b32_extends_b64 fmt_ieee m hx)

/-- The conversion of a small nonnegative integer is exact in any mode. -/
theorem cvt64M_small (m : Mode) {a : BitVec 64} (h : a.toNat < 2 ^ 53) :
    Fin64 (cvt64M m a) ∧ val (cvt64M m a) = a.toNat := by
  have hn : a.toInt = (a.toNat : ℤ) := BitVec.toInt_eq_toNat_of_lt (by omega)
  set d : FloatLib.Numerics.Dyadic :=
    { negative := decide (a.toInt < 0), significand := a.toInt.natAbs, exponent := 0 } with hdd
  have hd : d.toReal = (a.toNat : ℝ) := by
    rw [hdd, hn]; simp [FloatLib.Numerics.Dyadic.toReal]
  have hb : |d.toReal| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [hd, posMax_eq, abs_of_nonneg (by positivity)]
    have : (a.toNat : ℝ) < 2 ^ 53 := by exact_mod_cast h
    have : (2 : ℝ) ^ 53 ≤ 9007199254740991 * 2 ^ (971 : ℤ) := by norm_num
    linarith
  obtain ⟨h1, h2⟩ := Model.Internal.Directed.roundDyadic_finite_roundAt fmt fmt_ieee m d hb
  have hg : OnGrid (a.toNat : ℝ) := by
    have := onGrid_int (a.toNat : ℤ) (by rw [abs_lt]; constructor <;> omega)
    exact_mod_cast this
  have e : cvt64M m a = ExecFloat.Binary.ofModel (Model.Internal.Directed.roundDyadic fmt m d) := rfl
  refine ⟨?_, ?_⟩
  · rw [e]; unfold Fin64
    exact (congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1
  · rw [e]; unfold val
    exact (ExecFloat.Binary.toReal_ofModel _).trans (h2.trans (by rw [hd, roundAtM_of_onGrid m hg]))

/-- An exact sum (on the grid) is exact in any mode. -/
theorem addM_exact (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (hr : |val a + val b| ≤ 2 ^ (1023 : ℤ)) (hg : OnGrid (val a + val b)) :
    Fin64 (ExecFloat.Binary.add a b m) ∧ val (ExecFloat.Binary.add a b m) = val a + val b := by
  obtain ⟨f, v⟩ := addM_spec m ha hb hr
  exact ⟨f, by rw [v]; exact roundAtM_of_onGrid m hg⟩

/-- `w = z·R - 1`, exact in any mode. -/
theorem l2_wM (m : Mode) {Z RR : Binary64} {X z : ℝ} {k : ℤ} {r : ℚ} {nr : ℤ} (hx : F32.OnGrid X)
    (fZ : Fin64 Z) (vZ : val Z = z) (hzx : z * 2 ^ k = X) (hz7 : 7 / 10 ≤ z)
    (fR : Fin64 RR) (vR : val RR = r) (hr0 : (0 : ℝ) < r) (hnr : (r : ℝ) = nr / 2 ^ 28)
    (hwb' : |z * r - 1| ≤ 1 / 256) :
    Fin64 (sub64M m (mul64M m Z RR) (f64w wOne)) ∧
      val (sub64M m (mul64M m Z RR) (f64w wOne)) = z * r - 1 := by
  obtain ⟨N, hN⟩ := z_int hx hzx hz7
  have hzr0 : 0 < z * r := mul_pos (by linarith) hr0
  have hzr : z * r ≤ 257 / 256 := by linarith [(abs_le.1 hwb').2]
  have hNn : ((N * nr : ℤ) : ℝ) = z * r * 2 ^ 52 := by
    rw [hN, hnr]; push_cast; field_simp
  have h52 : (2 : ℝ) ^ (-52 : ℤ) * 2 ^ 52 = 1 := by norm_num
  have hgZR : OnGrid (val Z * val RR) := by
    rw [vZ, vR]
    have e : z * (r : ℝ) = ((N * nr : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
      rw [hNn, mul_assoc, mul_comm ((2 : ℝ) ^ 52), h52, mul_one]
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have : |((N * nr : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [hNn, abs_of_pos (by positivity)]
      have := mul_le_mul_of_nonneg_right hzr (by norm_num : (0 : ℝ) ≤ 2 ^ 52)
      linarith [show (257 : ℝ) / 256 * 2 ^ 52 < 2 ^ 53 by norm_num]
    exact_mod_cast this
  obtain ⟨hZRf, hZRv'⟩ := mulM_exact m fZ fR (by
    rw [vZ, vR, abs_of_pos hzr0]; exact hzr.trans (by norm_num)) hgZR
  have hZRv : val (mul64M m Z RR) = z * r := by rw [hZRv', vZ, vR]
  obtain ⟨fOne, vOne⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  have hg : OnGrid (val (mul64M m Z RR) - val (f64w wOne)) := by
    rw [hZRv, vOne]; push_cast
    have e : z * (r : ℝ) - 1 = ((N * nr - 2 ^ 52 : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
      have : ((N * nr - 2 ^ 52 : ℤ) : ℝ) = ((N * nr : ℤ) : ℝ) - 2 ^ 52 := by push_cast; ring
      rw [this, hNn, sub_mul, mul_assoc, mul_comm ((2 : ℝ) ^ 52), h52, mul_one]
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have : |((N * nr - 2 ^ 52 : ℤ) : ℝ)| < 2 ^ 53 := by
      have : ((N * nr - 2 ^ 52 : ℤ) : ℝ) = (z * r - 1) * 2 ^ 52 := by
        have h' : ((N * nr - 2 ^ 52 : ℤ) : ℝ) = ((N * nr : ℤ) : ℝ) - 2 ^ 52 := by push_cast; ring
        rw [h', hNn]; ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 52)]
      have : |z * r - 1| * 2 ^ 52 ≤ 1 / 256 * 2 ^ 52 :=
        mul_le_mul_of_nonneg_right hwb' (by norm_num)
      linarith [show (1 : ℝ) / 256 * 2 ^ 52 < 2 ^ 53 by norm_num]
    exact_mod_cast this
  obtain ⟨hWf, hWv⟩ := subM_exact m hZRf fOne (by
    rw [hZRv, vOne]; push_cast; exact hwb'.trans (by norm_num)) hg
  refine ⟨hWf, ?_⟩
  rw [hWv, hZRv, vOne]; push_cast; ring

/-! ## The kernel -/

/-- What a kernel's tail `tl w ll` must do in any mode: on `|w| ≤ 1/256` and `|ll| ≤ 2^-44`, be
finite, at most `1`, and within `2u·|p + ll| + 2η` of `p + ll` for some `p` within `A·|w| + 4η` of
`log2 (1 + w)`. -/
def L2TailOKM (tl : Binary64 → Binary64 → Binary64) (A : ℝ) : Prop :=
  ∀ w ll : Binary64, Fin64 w → |val w| ≤ 1 / 256 → Fin64 ll → |val ll| ≤ 1 / 2 ^ 44 →
    Fin64 (tl w ll) ∧ |val (tl w ll)| ≤ 1 ∧
      ∃ p : ℝ, |p - Real.logb 2 (1 + val w)| ≤ A * |val w| + 4 * η ∧
      |val (tl w ll) - (p + val ll)| ≤ 2 * u * |p + val ll| + 2 * η

/-- **A kernel in any mode** on checked tables against `log2 x`, from its tail's promise. -/
theorem l2KerGM_spec (m : Mode) {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true)
    {tl : Binary64 → Binary64 → Binary64} {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 2 ^ 20)
    (htl : L2TailOKM tl A) {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    Fin64 (l2KerGM m W tl x) ∧
      |val (l2KerGM m W tl x) - Real.logb 2 (F32.val x)| ≤
        (if |F32.val x - 1| < 1 / 32 then 6 * u + 11 / 10 * A else 3 * u + A / 8) *
          |Real.logb 2 (F32.val x)| + 16 * η := by
  set X := F32.val x with hXd
  obtain ⟨k, j, zw, hk1, hk2, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l2_red hx hpos
  rw [← hXd] at hzx
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2Tab_spec htab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr1, ⟨nr, hnr⟩, ⟨nl, hnl⟩, hlh, hll, hwb, hlam, hone, hother⟩ :=
    l2Entry_spec hE
  set ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x)) with hixd
  set kk := (ix + wAdd) >>> 52 with hkkd
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l2Tab T ((ix + wAdd) >>> 45) = ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l2Tab; rw [hTl, hjj]
  set RR : Binary64 := ExecFloat.Binary.ofNatBits (W.R.getD j 0).toNat with hRRd
  set LH : Binary64 := ExecFloat.Binary.ofNatBits (W.Lh.getD j 0).toNat with hLHd
  set LL : Binary64 := ExecFloat.Binary.ofNatBits (W.Ll.getD j 0).toNat with hLLd
  set Z : Binary64 := ExecFloat.Binary.ofNatBits zw with hZd
  have hK : l2KerGM m W tl x = add64M m (add64M m (sub64M m (cvt64M m kk) (f64w w1024)) LH)
      (tl (sub64M m (mul64M m Z RR) (f64w wOne)) LL) := by
    unfold l2KerGM; rw [extM_eq m hx]; dsimp only; rw [hTab _ hRl, hTab _ hLhl, hTab _ hLll, hzw]
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  set z := wordAbs zw with hzd
  have hzlo : (zLo j : ℝ) ≤ z := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [hzd, show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : z ≤ (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz14 : z ≤ 141 / 100 := hzhi.trans zh141
  -- `k`
  have hkn : kk.toNat < 2 ^ 53 := by omega
  obtain ⟨fkd, vkd⟩ := cvt64M_small m hkn
  have vkd' : val (cvt64M m kk) = (k : ℝ) + 1024 := by rw [vkd]; exact_mod_cast hkk
  obtain ⟨f1024, v1024⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  have hk150 : |(k : ℝ)| ≤ 150 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
  have hkd : val (cvt64M m kk) - val (f64w w1024) = k := by
    rw [vkd', v1024]; push_cast; ring
  obtain ⟨hkf, hkv'⟩ := subM_exact m fkd f1024 (by rw [hkd]; exact hk150.trans (by norm_num))
    (by rw [hkd]; exact onGrid_int k (by rw [abs_lt]; constructor <;> omega))
  have hkv : val (sub64M m (cvt64M m kk) (f64w w1024)) = k := hkv'.trans hkd
  obtain ⟨hs0f', hs0v'⟩ := l2_s0 hkf hkv (K := 150) (G := 44) hk150 (by norm_num) fLh vLh hlh hnl
  have hs0g : OnGrid (val (sub64M m (cvt64M m kk) (f64w w1024)) + val LH) := by
    rw [hkv, vLh, ← hs0v']; exact onGrid_val hs0f'
  obtain ⟨hs0f, hs0v''⟩ := addM_exact m hkf fLh (by
    rw [hkv, vLh]
    have : |(lh : ℝ)| ≤ 52 / 100 := hlh
    exact (abs_add_le _ _).trans (by linarith [show (151 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])) hs0g
  have hs0v : val (add64M m (sub64M m (cvt64M m kk) (f64w w1024)) LH) = k + lh := by
    rw [hs0v'', hkv, vLh]
  have hr0' : (0 : ℝ) < r := hr0
  have hwb' : |z * r - 1| ≤ 1 / 256 := hwb z hzlo hzhi
  obtain ⟨hWf, hWv⟩ := l2_wM m (F32.onGrid_val hx) fZ vZ hzx hz7 fR vR hr0' hnr hwb'
  have hw256 : |val (sub64M m (mul64M m Z RR) (f64w wOne))| ≤ 1 / 256 := by rw [hWv]; exact hwb'
  -- the tail `t ≈ p + Ll` and `y = s0 + t`
  have hℓ1 := Mathri.Real.abs_logb2_one_add_le hw256
  have hll' : |val LL| ≤ 1 / 2 ^ 44 := by rw [vLl]; exact hll
  obtain ⟨ft, at', p, hP, et⟩ := htl _ _ hWf hw256 fLl hll'
  have hs0a : |val (add64M m (sub64M m (cvt64M m kk) (f64w w1024)) LH)| ≤ 151 := by
    rw [hs0v]
    have : |(lh : ℝ)| ≤ 52 / 100 := hlh
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨fy, ey, -⟩ := rm_add m hs0f ft hs0a at' (by norm_num)
  rw [hK]
  refine ⟨fy, ?_⟩
  rw [vLl] at et
  have hℓ := l2_decomp (by linarith : 0 < z) hr0' hzx hWv
  by_cases hn : |X - 1| < 1 / 32
  · simp only [hn, ↓reduceIte]
    have hk0 := l2_k0 hzx hz7 hz14 hn
    have hXz : X = z := by rw [← hzx, hk0, zpow_zero, mul_one]
    rw [hXz] at hℓ ⊢
    have hℓn := Mathri.Real.logb2_near hpos (by linarith [(abs_lt.1 hn).2])
    rw [hXz] at hℓn
    have hzl0 := abs_nonneg (z - 1)
    by_cases hjo : j = iOne
    · obtain ⟨rfl, rfl, rfl⟩ := hone hjo
      push_cast at hWv hℓ et hs0v ⊢
      refine l2NearM hℓ hs0v hA0 hA ?_ hℓ1 hP (by simp; positivity) (by simp; positivity) et ey
      have e1 : val (sub64M m (mul64M m Z RR) (f64w wOne)) = z - 1 := by rw [hWv]; ring
      rw [e1]; linarith
    · obtain ⟨h1, h2⟩ := hother hjo z hzlo hzhi
      have hℓ0 : 139 / 100 * (1 / 512) ≤ |Real.logb 2 z| := by
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 139 / 100); linarith
      refine l2NearM hℓ hs0v hA0 hA ?_ hℓ1 hP ?_ ?_ et ey
      · rw [hWv]; linarith
      · rw [le_div_iff₀ (by norm_num)]
        have := mul_le_mul_of_nonneg_right hll (by norm_num : (0 : ℝ) ≤ 2 ^ 30)
        linarith [show (1 : ℝ) / 2 ^ 44 * 2 ^ 30 ≤ 139 / 100 * (1 / 512) by norm_num]
      · rw [le_div_iff₀ (by norm_num)]
        have := mul_le_mul_of_nonneg_right hlam (by norm_num : (0 : ℝ) ≤ 2 ^ 60)
        linarith [show (1 : ℝ) / 2 ^ 90 * 2 ^ 60 ≤ 139 / 100 * (1 / 512) by norm_num]
  · simp only [hn, ↓reduceIte]
    have hfar := Mathri.Real.logb2_far hpos (not_lt.1 hn)
    exact l2FarM hℓ hs0v hfar hA0 hA hw256 hℓ1 hP hll hlam et ey

end Mathri.Log2
