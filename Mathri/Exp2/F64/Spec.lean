/-
The binary64 `exp2` of `Mathri.Exp2.F64.Fn` against its promises, from the kernel's promise
`E64KerSpec` (proved in `Mathri.Exp2.F64.Kernel`).

* The ends (`e64Shell_ends`, `e64Shell_fin`): the shell reads `x ≥ 1024`, `x ≤ -1075`, `|x| < 2^-56`
  and the non-finite inputs off the word of `x`.
* `p0` is faithful (`e64F_spec`). With `T = 2^(x - ie) ∈ [2^-2^-13, 2^(1-2^-13)]` and `v = th + fl`
  within `2^-63.5·T` of `T`:
  - from `-1022` up, `RN(v)` is within `ulp(T)` of `T` and `ulp(T)·2^ie = ulp(2^x)`; the word of
    `RN(v)` plus `ie·2^52` is `RN(v)·2^ie` (`scale_word`);
  - below, `RN(v)·2^(ie+64)` is normal and the product by `2^-64` rounds `RN(v)·2^ie` once; that is
    within `2^-1075` of `2^x` (`RN(v)` within `2^-54` of `v` when `ie = -1022`, since `T < 1`
    there), half an ulp of `2^x`.
-/
import Mathri.Exp2.F64.Fn
import Mathri.F64.Scale
import Mathri.Real.Exp2

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the fast kernel promises (proved in Mathri.Exp2.F64.Kernel as `e64Ker_spec`). -/
def E64KerSpec (W : E64Words) : Prop :=
  ∀ x : Binary64, Fin64 x → -1075 < val x → val x < 1024 → 1 / 2 ^ 56 ≤ |val x| →
    ∃ ie : ℤ, val x - 1 + 1 / 8192 ≤ ie ∧ ie ≤ val x + 1 / 8192 ∧
      ((e64Ker W x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (e64Ker W x).1 ∧ Fin64 (e64Ker W x).2.1 ∧
      |val (e64Ker W x).1 + val (e64Ker W x).2.1 - (2 : ℝ) ^ (val x - ie)| ≤
        37 / 2 ^ 69 * (2 : ℝ) ^ (val x - ie) ∧
      |val (e64Ker W x).2.1| ≤ (2 : ℝ) ^ (val x - ie) / 2 ^ 12

/-- What the proofs below need of a kernel's result `(th, fl, sb)` on `2^X`: `th + fl` within
`44·2^-69` of `2^(X - ie)`, `X - ie` in `[-1/4096, 1 - 1/16384]`, and `ie` in the word `sb`. The
kernel of `exp2` has `X = x` (`e64Ker_weak`); that of `exp`, `X = x/log 2`. -/
def E64KerOK (X : ℝ) (r : Binary64 × Binary64 × BitVec 64) : Prop :=
  ∃ ie : ℤ, X - 1 + 1 / 16384 ≤ ie ∧ ie ≤ X + 1 / 4096 ∧
    (r.2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧ Fin64 r.1 ∧ Fin64 r.2.1 ∧
    |val r.1 + val r.2.1 - (2 : ℝ) ^ (X - ie)| ≤ 44 / 2 ^ 69 * (2 : ℝ) ^ (X - ie) ∧
    |val r.2.1| ≤ (2 : ℝ) ^ (X - ie) / 2 ^ 12

/-- The kernel's promise, weakened to `E64KerOK`. -/
theorem e64Ker_weak {W : E64Words} (hK : E64KerSpec W) {x : Binary64} (hx : Fin64 x)
    (hlo : -1075 < val x) (hhi : val x < 1024) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    E64KerOK (val x) (e64Ker W x) := by
  obtain ⟨ie, h1, h2, h3, h4, h5, h6, h7⟩ := hK x hx hlo hhi htiny
  have := Mathri.Real.two_rpow_pos (val x - ie)
  exact ⟨ie, by linarith only [h1], by linarith only [h2], h3, h4, h5,
    h6.trans (by linarith only [this]), h7⟩

/-- `E64KerOK` on every input the shell leaves to the main path: what `p0` and `cr` need of a
kernel (`e64FG_spec`, `e64CRFG_spec`). -/
def E64KerGood (ker : Ker64) : Prop :=
  ∀ x : Binary64, Fin64 x → -1075 < val x → val x < 1024 → 1 / 2 ^ 56 ≤ |val x| →
    E64KerOK (val x) (ker x)

theorem e64Ker_good {W : E64Words} (hK : E64KerSpec W) : E64KerGood (e64Ker W) :=
  fun _ hx hlo hhi htiny => e64Ker_weak hK hx hlo hhi htiny

/-! ## Real facts -/

/-- `2^(-2^-k) ≤ 1 - 2^-(k+3)`. -/
theorem two_rpow_neg_le (k : ℕ) : (2 : ℝ) ^ (-(1 / 2 ^ k : ℝ)) ≤ 1 - 1 / 2 ^ (k + 3) := by
  by_contra hc
  push Not at hc
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hp : ((2 : ℝ) ^ (-(1 / 2 ^ k : ℝ))) ^ (2 ^ k : ℕ) = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [show -(1 / (2 : ℝ) ^ k) * 2 ^ k = -1 by field_simp]
    norm_num
  have h8 : (1 : ℝ) / 2 ^ (k + 3) ≤ 1 / 8 := by
    rw [pow_add]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h0 : (0 : ℝ) ≤ 1 - 1 / 2 ^ (k + 3) := by linarith
  have h1 := pow_lt_pow_left₀ hc h0 (show (2 ^ k : ℕ) ≠ 0 by positivity)
  have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 2 ^ (k + 3)) by linarith) (2 ^ k)
  rw [hp] at h1
  have e : ((2 ^ k : ℕ) : ℝ) * -(1 / 2 ^ (k + 3)) = -1 / 8 := by
    push_cast; rw [pow_add]; field_simp; norm_num
  rw [e, ← sub_eq_add_neg] at h2
  linarith

/-- A finite binary64 at least `2^9` in magnitude is a multiple of `2^-43`. -/
theorem f64_int43 {x : Binary64} (hx : Fin64 x) (h : (2 : ℝ) ^ (9 : ℤ) ≤ |val x|) :
    ∃ n : ℤ, val x = n / 2 ^ 43 := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) 9 h
  refine ⟨n, ?_⟩
  rw [hn]; norm_num; ring

/-- A finite binary64 below `1024` is at most `1024 - 2^-43`. -/
theorem f64_lt_1024' {x : Binary64} (hx : Fin64 x) (h : val x < 1024) :
    val x ≤ 1024 - 1 / 2 ^ 43 := by
  by_cases h9 : (2 : ℝ) ^ (9 : ℤ) ≤ |val x|
  · obtain ⟨n, hn⟩ := f64_int43 hx h9
    rw [hn] at h ⊢
    have h1 : (n : ℝ) < 1024 * 2 ^ 43 := by
      rw [div_lt_iff₀ (by positivity)] at h; linarith
    have h2 : (n : ℝ) ≤ 1024 * 2 ^ 43 - 1 := by
      have : n < 1024 * 2 ^ 43 := by exact_mod_cast h1
      exact_mod_cast (by omega : n ≤ 1024 * 2 ^ 43 - 1)
    rw [div_le_iff₀ (by positivity)]; linarith
  · push Not at h9
    have := (abs_lt.1 h9).2
    norm_num at this ⊢; linarith

/-- A finite binary64 below `1024` is at most `1024 - 2^-45`. -/
theorem f64_lt_1024 {x : Binary64} (hx : Fin64 x) (h : val x < 1024) :
    val x ≤ 1024 - 1 / 2 ^ 45 := by
  have := f64_lt_1024' hx h
  linarith only [this, show (1 : ℝ) / 2 ^ 45 ≤ 1 / 2 ^ 43 by norm_num]

/-- `2^X` for `X ≤ 1024 - 2^-45` (a finite `x` below `1024` for `exp2`, `x/log 2` for `exp`),
against the top of the format. -/
theorem two_rpow_hi {X : ℝ} (h : X ≤ 1024 - 1 / 2 ^ 45) :
    (2 : ℝ) ^ X ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) := by
  have h1 : (2 : ℝ) ^ (-(1 / 2 ^ 45 : ℝ)) ≤ 1 - 1 / 2 ^ 48 := two_rpow_neg_le 45
  calc (2 : ℝ) ^ X ≤ 2 ^ ((1024 : ℝ) + -(1 / 2 ^ 45)) := Mathri.Real.two_rpow_le (by linarith only [h])
    _ = 2 ^ (1024 : ℝ) * 2 ^ (-(1 / 2 ^ 45 : ℝ)) := Mathri.Real.two_rpow_add _ _
    _ ≤ 2 ^ (1024 : ℝ) * (1 - 1 / 2 ^ 48) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) := by
        rw [show (1024 : ℝ) = ((1024 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int]

/-- `2^x` near `0`. -/
theorem two_rpow_tiny {X : ℝ} (h : |X| < 1 / 2 ^ 56) : |(2 : ℝ) ^ X - 1| ≤ 1 / 2 ^ 55 := by
  rw [Mathri.Real.two_rpow_eq]
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith
  have ha : |X * Real.log 2| ≤ |X| := by
    rw [abs_mul, abs_of_pos hl0]
    exact mul_le_of_le_one_right (abs_nonneg _) hl1.le
  have := Real.abs_exp_sub_one_le (x := X * Real.log 2) (by
    refine ha.trans (h.le.trans ?_); norm_num)
  linarith

/-- The range of `T = 2^(X - ie)`. -/
theorem e64T {X : ℝ} {ie : ℤ} (h1 : X - 1 + 1 / 16384 ≤ ie) (h2 : ie ≤ X + 1 / 4096) :
    1 / 2 ≤ (2 : ℝ) ^ (X - ie) ∧ (2 : ℝ) ^ (X - ie) ≤ 2 * (1 - 1 / 2 ^ 17) ∧
      (2 : ℝ) ^ X = 2 ^ (X - ie) * 2 ^ ie := by
  refine ⟨?_, ?_, ?_⟩
  · have := Mathri.Real.two_rpow_le (show (-1 : ℝ) ≤ X - ie by linarith)
    rw [Real.rpow_neg_one] at this; norm_num at this ⊢; exact this
  · have h3 : (2 : ℝ) ^ (-(1 / 2 ^ 14 : ℝ)) ≤ 1 - 1 / 2 ^ 17 := two_rpow_neg_le 14
    calc (2 : ℝ) ^ (X - ie) ≤ 2 ^ ((1 : ℝ) + -(1 / 2 ^ 14)) :=
          Mathri.Real.two_rpow_le (by linarith only [h1])
      _ = 2 * 2 ^ (-(1 / 2 ^ 14 : ℝ)) := by rw [Mathri.Real.two_rpow_add, Real.rpow_one]
      _ ≤ 2 * (1 - 1 / 2 ^ 17) := mul_le_mul_of_nonneg_left h3 (by norm_num)
  · rw [← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add]; congr 1; ring

/-- `|v| ≤ 4` is far from overflow. -/
theorem le_2_1023 {v : ℝ} (h : |v| ≤ 4) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_of_eq_of_le (by norm_num : (4 : ℝ) = 2 ^ (2 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- Rounding in `[1/4, 2)`: within `2^-53`, and within `2^-54` up to `1 + 2^-54`. -/
theorem rn_err_small {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v < 2) :
    |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 53 ∧
      (v ≤ 1 + 1 / 2 ^ 54 → |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 54) := by
  rcases lt_or_ge v (1 / 2) with hv | hv
  · obtain ⟨hd, -⟩ := round_near v (-2) (by norm_num)
      (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
      (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
    norm_num at hd
    exact ⟨hd.trans (by norm_num), fun _ => hd.trans (by norm_num)⟩
  rcases lt_or_ge v 1 with hv' | hv'
  · obtain ⟨hd, -⟩ := round_near v (-1) (by norm_num)
      (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
      (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
    norm_num at hd
    exact ⟨hd.trans (by norm_num), fun _ => hd.trans (by norm_num)⟩
  · obtain ⟨hd, -⟩ := round_near v 0 (by norm_num)
      (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
      (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
    norm_num at hd
    refine ⟨hd.trans (by norm_num), fun h3 => ?_⟩
    have := round_nearest (onGrid_int 1 (by norm_num)) v
    push_cast at this
    rw [abs_of_nonpos (show 1 - v ≤ 0 by linarith)] at this
    exact this.trans (by linarith)

theorem m1022_le : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 56 := by
  rw [show (1 : ℝ) / 2 ^ 56 = 2 ^ (-56 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem u_val : u = 1 / 2 ^ 53 := by norm_num

theorem η_small : η ≤ 1 / 2 ^ 200 := by
  rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- Every `ulp` is at least the subnormal spacing. -/
theorem ulp64_ge_min (v : ℝ) : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp v := by
  obtain ⟨c, hc, hu, -⟩ := ulp_spec v
  rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc

theorem two_rpow_zpow {X : ℝ} {k : ℤ} (h : X ≤ k) : (2 : ℝ) ^ X ≤ 2 ^ k := by
  have := Mathri.Real.two_rpow_le h
  rwa [Mathri.Real.two_rpow_int] at this

theorem zpow_two_rpow {X : ℝ} {k : ℤ} (h : (k : ℝ) ≤ X) : (2 : ℝ) ^ k ≤ 2 ^ X := by
  have := Mathri.Real.two_rpow_le h
  rwa [Mathri.Real.two_rpow_int] at this

/-! ## The shell -/

theorem wordAbs_hi : wordAbs (1033 * 2 ^ 52) = 1024 := by unfold wordAbs; norm_num
theorem wordAbs_lo : wordAbs 0x4090cc0000000000 = 1075 := by unfold wordAbs; norm_num
theorem wordAbs_sub : wordAbs 0x408ff00000000000 = 1022 := by unfold wordAbs; norm_num
theorem wordAbs_tiny : wordAbs (967 * 2 ^ 52) = 1 / 2 ^ 56 := by unfold wordAbs; norm_num

/-- `¬ a < c` reads as `wordAbs c ≤ |x|`. -/
theorem word_ge {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c)
    (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : wordAbs c ≤ |val x| := by
  obtain ⟨-, h2, h3⟩ := word_cmp hx hc
  rcases lt_or_eq_of_le (not_lt.1 h) with h' | h'
  · exact (h3 h').le
  · exact (h2 h'.symm).ge

theorem word64_toNat (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)

theorem word64_abs_toNat (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]

theorem c_inf : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
theorem c_sign : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
theorem c_hi : wHi64.toNat = 1033 * 2 ^ 52 := rfl
theorem c_lo : wLo64.toNat = 2 ^ 63 + 0x4090cc0000000000 := rfl
theorem c_tiny : wTiny64.toNat = 967 * 2 ^ 52 := rfl
theorem c_sub : wSub64.toNat = 2 ^ 63 + 0x408ff00000000000 + 1 := rfl

/-- The word of a finite `x` has its exponent field below `2047`. -/
theorem fin_word {x : Binary64} (hx : Fin64 x) : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
  have := (fin_iff_word64 x).1 hx
  have := toNatBits_lt64 x
  omega

set_option maxRecDepth 100000 in
/-- From `2^-56` up, the word of `x` has a nonzero exponent field. -/
theorem word_normal {x : Binary64} (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  by_contra h
  have := abs_val_lt_of_word (x := x) (by omega)
  exact lt_irrefl _ (htiny.trans_lt (this.trans_le m1022_le))

/-- `ux < c` bounds `|x|` by the binary64 just below `c`. -/
theorem abs_le_of_word_lt {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 < c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : |val x| ≤ wordAbs (c - 1) := by
  obtain ⟨h1, h2, -⟩ := word_cmp hx (c := c - 1) (by omega)
  rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ c - 1 by omega) with h' | h'
  · exact (h1 h').le
  · exact (h2 h').le

set_option maxRecDepth 100000 in
/-- **The shell on finite inputs**, in terms of the word `ux` of `x`: `+0` for a negative `x` from
`lo` up, `+∞` for a nonnegative one from `hi` up, `1` for `|x| < 2^-56`, and `main x` between. -/
theorem e64ShellG_fin (hi lo : BitVec 64) (main : Binary64 → Binary64) {x : Binary64}
    (hx : Fin64 x) (hhi : 967 * 2 ^ 52 ≤ hi.toNat) (hhi' : hi.toNat ≤ 2 ^ 63)
    (hlo : 2 ^ 63 + hi.toNat ≤ lo.toNat) :
    (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ lo.toNat ≤ ExecFloat.Binary.toNatBits x ∧
        e64ShellG hi lo main x = zero64) ∨
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ hi.toNat ≤ ExecFloat.Binary.toNatBits x ∧
        e64ShellG hi lo main x = inf64) ∨
      (|val x| < 1 / 2 ^ 56 ∧ e64ShellG hi lo main x = d64 wOne64) ∨
      (1 / 2 ^ 56 ≤ |val x| ∧
        (ExecFloat.Binary.toNatBits x < 2 ^ 63 → ExecFloat.Binary.toNatBits x < hi.toNat) ∧
        (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x → ExecFloat.Binary.toNatBits x < lo.toNat) ∧
        e64ShellG hi lo main x = main x) := by
  have hf := fin_word hx
  have hw := toNatBits_lt64 x
  unfold e64ShellG
  simp only [word64_toNat, word64_abs_toNat, c_inf, c_sign, c_tiny, hf, ite_true]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 967 * 2 ^ 52
  · have hlt := (word_cmp hx (c := 967 * 2 ^ 52) (by norm_num)).1 ht
    rw [wordAbs_tiny] at hlt
    right; right; left
    refine ⟨hlt, ?_⟩
    have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat := by omega
    simp only [ht, h1, ite_true]
  · have hge := word_ge hx (c := 967 * 2 ^ 52) (by norm_num) ht
    rw [wordAbs_tiny] at hge
    simp only [ht, ite_false]
    by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat
    · right; right; right
      exact ⟨hge, fun h => by omega, fun h => by omega, by simp only [h1, ite_true]⟩
    · by_cases h2 : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · right; left
        exact ⟨h2, by omega, by simp only [h1, h2, ite_true, ite_false]; rfl⟩
      · by_cases h3 : ExecFloat.Binary.toNatBits x < lo.toNat
        · right; right; right
          exact ⟨hge, fun h => absurd h h2, fun _ => h3, by simp only [h1, h2, h3, ite_true, ite_false]⟩
        · left
          exact ⟨by omega, by omega, by simp only [h1, h2, h3, ite_false]; rfl⟩

set_option maxRecDepth 100000 in
/-- **The shell on the non-finite inputs**, for any thresholds and main path. -/
theorem e64ShellG_special (hi lo : BitVec 64) (main : Binary64 → Binary64) :
    (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (e64ShellG hi lo main x) = true) ∧
    e64ShellG hi lo main inf64 = inf64 ∧ e64ShellG hi lo main ninf64 = zero64 := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hnf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hw := toNatBits_lt64 x
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      intro h
      exact hnf ((fin_iff_word64 x).2 (by omega))
    have hne : ∀ c : BitVec 64, (ExecFloat.Binary.ofNatBits c.toNat : Binary64).isNaN = false →
        ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word64_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold e64ShellG
    simp only [word64_abs_toNat, c_inf, hlt, hne 0x7ff0000000000000#64 (by decide),
      hne 0xfff0000000000000#64 (by decide), ite_false]
    decide
  · unfold e64ShellG inf64; simp +decide only [ite_true, ite_false]
  · unfold e64ShellG ninf64 zero64; simp +decide only [ite_true, ite_false]

theorem hi64_ok : 967 * 2 ^ 52 ≤ wHi64.toNat ∧ wHi64.toNat ≤ 2 ^ 63 := by rw [c_hi]; omega
theorem lo64_ok : 2 ^ 63 + wHi64.toNat ≤ wLo64.toNat := by rw [c_lo, c_hi]; omega

set_option maxRecDepth 100000 in
/-- **The shell on finite inputs below `1024`.** -/
theorem e64Shell_fin (main : Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    (hhi : val x < 1024) :
    (val x ≤ -1075 ∧ e64Shell main x = zero64) ∨
      (|val x| < 1 / 2 ^ 56 ∧ e64Shell main x = d64 wOne64) ∨
      (-1075 < val x ∧ 1 / 2 ^ 56 ≤ |val x| ∧ e64Shell main x = main x) := by
  have hf := fin_word hx
  have hw := toNatBits_lt64 x
  rcases e64ShellG_fin wHi64 wLo64 main hx hi64_ok.1 hi64_ok.2 lo64_ok with
    ⟨hn, hl, he⟩ | ⟨hp, hh, -⟩ | h | ⟨ht, hp, hn, he⟩
  · left
    rw [c_lo] at hl
    have hb := word_ge hx (c := 0x4090cc0000000000) (by norm_num) (by omega)
    rw [wordAbs_lo] at hb
    have := (sign_word hx (by omega)).2 hn
    rw [abs_of_neg this] at hb
    exact ⟨by linarith, he⟩
  · exfalso
    rw [c_hi] at hh
    have hb := word_ge hx (c := 1033 * 2 ^ 52) (by norm_num) (by omega)
    rw [wordAbs_hi] at hb
    have := (sign_word hx (by omega)).1 hp
    rw [abs_of_pos this] at hb; linarith
  · right; left; exact h
  · right; right
    refine ⟨?_, ht, he⟩
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := hp hs
      rw [c_hi] at this
      have := (word_cmp hx (c := 1033 * 2 ^ 52) (by norm_num)).1 (by omega)
      rw [wordAbs_hi] at this
      linarith [(abs_lt.1 this).1]
    · have := hn (by omega)
      rw [c_lo] at this
      have := (word_cmp hx (c := 0x4090cc0000000000) (by norm_num)).1 (by omega)
      rw [wordAbs_lo] at this
      linarith [(abs_lt.1 this).1]

set_option maxRecDepth 100000 in
/-- **The ends and the non-finite inputs**, for any main path. -/
theorem e64Shell_ends (main : Binary64 → Binary64) : Exp2SpecEnds64 (e64Shell main) := by
  obtain ⟨hn, hi, hni⟩ := e64ShellG_special wHi64 wLo64 main
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, hn, hi, hni⟩
  · have hw := toNatBits_lt64 x
    rcases e64ShellG_fin wHi64 wLo64 main hx hi64_ok.1 hi64_ok.2 lo64_ok with
      ⟨hn, -, -⟩ | ⟨-, -, he⟩ | ⟨ht, -⟩ | ⟨-, hp, -, -⟩
    · have := (sign_word hx (by have := word_normal (x := x) (by
        rw [abs_of_pos (by linarith)]; linarith); omega)).2 hn
      linarith
    · exact he
    · rw [abs_of_pos (by linarith)] at ht; linarith
    · have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
        word_normal (by rw [abs_of_pos (by linarith)]; linarith)
      have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
        by_contra hc
        have := (sign_word hx h0).2 (by omega); linarith
      have := hp hs
      rw [c_hi] at this
      have := (word_cmp hx (c := 1033 * 2 ^ 52) (by norm_num)).1 (by omega)
      rw [wordAbs_hi, abs_of_pos (by linarith)] at this; linarith
  · have hw := toNatBits_lt64 x
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      word_normal (by rw [abs_of_neg (by linarith)]; linarith)
    have hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra hc
      have := (sign_word hx h0).1 (by omega); linarith
    rcases e64ShellG_fin wHi64 wLo64 main hx hi64_ok.1 hi64_ok.2 lo64_ok with
      ⟨-, -, he⟩ | ⟨hp, -, -⟩ | ⟨ht, -⟩ | ⟨-, -, hn, -⟩
    · exact he
    · omega
    · rw [abs_of_neg (by linarith)] at ht; linarith
    · have := hn hs
      rw [c_lo] at this
      have := (word_cmp hx (c := 0x4090cc0000000000) (by norm_num)).1 (by omega)
      rw [wordAbs_lo, abs_of_neg (by linarith)] at this; linarith

/-! ## `p0`'s main path -/

set_option maxRecDepth 100000 in
/-- The first steps of the main path: `y = RN(th + fl)` near `T = 2^(x - ie)`, for `th + fl` within
`ε·T` of `T`, `ε ≤ 7·2^-57` (less than half an ulp of `T`). -/
theorem e64Y {th fl : Binary64} {T ε : ℝ} (hT1 : 1 / 2 ≤ T) (hT2 : T ≤ 2 * (1 - 1 / 2 ^ 17))
    (hε0 : 0 ≤ ε) (hε : ε ≤ 7 / 2 ^ 57)
    (fth : Fin64 th) (ffl : Fin64 fl) (herr : |val th + val fl - T| ≤ ε * T) :
    Fin64 (th + fl) ∧ val (th + fl) = Model.roundAt fmt (val th + val fl) ∧
      T * (1 - ε) ≤ val th + val fl ∧ val th + val fl ≤ T * (1 + ε) ∧
      1 / 4 ≤ Model.roundAt fmt (val th + val fl) ∧ Model.roundAt fmt (val th + val fl) ≤ 3 ∧
      |Model.roundAt fmt (val th + val fl) - T| ≤ ulp T := by
  obtain ⟨hv1, hv2⟩ := abs_le.1 herr
  have hεT : ε * T ≤ 7 / 2 ^ 57 * T := mul_le_mul_of_nonneg_right hε (by linarith only [hT1])
  have hεT0 : 0 ≤ ε * T := mul_nonneg hε0 (by linarith only [hT1])
  have fy : Fin64 (th + fl) := add_fin fth ffl (le_2_1023 (by
    rw [abs_le]; constructor <;> linarith only [hv1, hv2, hT1, hT2, hεT, hεT0]))
  set v := val th + val fl
  have ey := roundAt_err v
  rw [u_val, abs_of_pos (show 0 < v by linarith only [hv1, hT1, hεT])] at ey
  have hη := η_small
  have hη0 : (0 : ℝ) ≤ η := by positivity
  obtain ⟨e1, e2⟩ := abs_le.1 ey
  have hu := ulp_ge T
  rw [abs_of_pos (by linarith only [hT1])] at hu
  norm_num at hu
  refine ⟨fy, add_val fy, by linarith only [hv1], by linarith only [hv2],
    by linarith only [e1, hv1, hT1, hη, hεT], by linarith only [e2, hv2, hT2, hη, hεT], faithful ?_⟩
  linarith only [herr, hu, hT1, hεT]

set_option maxRecDepth 100000 in
/-- `RN(v)·2^ie` is normal and finite when `x ≥ -1022`. -/
theorem p0_range {X v T ε : ℝ} {ie : ℤ} (hX : (2 : ℝ) ^ X = T * 2 ^ ie) (hhi : X ≤ 1024 - 1 / 2 ^ 45)
    (hlo : -1022 ≤ X) (h1 : X - 1 + 1 / 16384 ≤ ie) (hT1 : 1 / 2 ≤ T) (hε : ε ≤ 7 / 2 ^ 57)
    (hv1 : T * (1 - ε) ≤ v) (hv2 : v ≤ T * (1 + ε))
    (hy1 : 1 / 4 ≤ Model.roundAt fmt v) (hy2 : Model.roundAt fmt v ≤ 3) :
    2 ^ (-1022 : ℤ) ≤ Model.roundAt fmt v * 2 ^ ie ∧ Model.roundAt fmt v * 2 ^ ie < 2 ^ (1024 : ℤ) := by
  have hP := two_zpow_pos ie
  have hie : -1022 ≤ ie := by
    have : (-1023 : ℝ) < ie := by linarith only [h1, hlo]
    have : (-1023 : ℤ) < ie := by exact_mod_cast this
    omega
  constructor
  · rcases eq_or_lt_of_le hie with he | he
    · subst he
      have hT : 1 ≤ T := by
        have h2x := zpow_two_rpow (k := -1022) (X := X) (by push_cast; exact hlo)
        rw [hX] at h2x
        by_contra hc; push Not at hc
        have := mul_lt_mul_of_pos_right hc (two_zpow_pos (-1022))
        linarith only [this, h2x]
      have hTe : 1 - ε ≤ T * (1 - ε) := by nlinarith
      have h0 := roundAt_ge_pow' (j := 0) (w := v) (by norm_num)
        (by rw [zpow_zero]; linarith only [hv1, hTe, hε])
      rw [zpow_zero] at h0
      exact le_mul_of_one_le_left (two_zpow_pos _).le h0
    · have e1 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      have hTe : 1 / 2 * (1 - ε) ≤ T * (1 - ε) := by nlinarith
      have := roundAt_ge_pow' (j := -1) (w := v) (by norm_num) (by rw [e1]; linarith only [hv1, hTe, hε])
      have hp : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-1 : ℤ) * 2 ^ (-1021 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; norm_num
      rw [e]
      exact mul_le_mul this hp (two_zpow_pos _).le (by linarith only [hy1])
  · by_cases hie2 : ie ≤ 1021
    · have hp : (2 : ℝ) ^ ie ≤ 2 ^ (1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hie2
      have e : (2 : ℝ) ^ (1024 : ℤ) = 8 * 2 ^ (1021 : ℤ) := by
        rw [show (1024 : ℤ) = 3 + 1021 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      have h3 := mul_le_mul hy2 hp hP.le (by norm_num)
      have h0 := two_zpow_pos 1021
      rw [e]
      generalize (2 : ℝ) ^ (1021 : ℤ) = c at h3 h0 ⊢
      linarith only [h3, h0]
    · push Not at hie2
      have hp1 : (1 : ℝ) ≤ 2 ^ ie := one_le_zpow₀ (by norm_num) (by omega)
      have hTe : 1 / 2 * (1 - ε) ≤ T * (1 - ε) := by nlinarith
      have hv0 : 0 < v := by linarith only [hv1, hTe, hε]
      have hs := roundAt_mul_two_zpow ie (v := v)
        (by rw [abs_of_pos hv0]; exact le_trans m1022_le (by linarith only [hv1, hTe, hε]))
        (by rw [abs_of_pos (by positivity)]
            exact le_trans m1022_le (le_trans (by linarith only [hv1, hTe, hε])
              (le_mul_of_one_le_right hv0.le hp1)))
      rw [← hs]
      have h2x := two_rpow_hi hhi
      rw [hX] at h2x
      have hm : v * 2 ^ ie ≤ (T * 2 ^ ie) * (1 + 7 / 2 ^ 57) := by
        have := mul_le_mul_of_nonneg_right hv2 hP.le
        have h2 : (T * 2 ^ ie) * (1 + ε) ≤ (T * 2 ^ ie) * (1 + 7 / 2 ^ 57) :=
          mul_le_mul_of_nonneg_left (by linarith only [hε]) (by positivity)
        linarith only [this, h2]
      have hpm := posMax_eq
      have e : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 53 * 2 ^ (971 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      rw [e] at h2x ⊢
      have h971 := two_zpow_pos 971
      have h3 : (T * 2 ^ ie) * (1 + 7 / 2 ^ 57) ≤ (2 ^ 53 * 2 ^ (971 : ℤ) * (1 - 1 / 2 ^ 48)) *
          (1 + 7 / 2 ^ 57) := mul_le_mul_of_nonneg_right h2x (by norm_num)
      have hle : v * 2 ^ ie ≤ (Model.posMaxFinite fmt).toReal := by
        rw [hpm]
        generalize (2 : ℝ) ^ (971 : ℤ) = c at h3 h971 ⊢
        linarith only [hm, h3, h971]
      have := roundAt_le_posMax hle
      rw [hpm] at this
      generalize (2 : ℝ) ^ (971 : ℤ) = c at this h971 ⊢
      linarith only [this, h971]

set_option maxRecDepth 100000 in
/-- **`p0` from `-1022` up**: `RN(th + fl)` scaled by the word. -/
theorem p0_normal {X ε : ℝ} {th fl : Binary64} {ie : ℤ} (hhi : X ≤ 1024 - 1 / 2 ^ 45)
    (hlo : -1022 ≤ X) (h1 : X - 1 + 1 / 16384 ≤ ie) (h2 : ie ≤ X + 1 / 4096)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 7 / 2 ^ 57) (fth : Fin64 th) (ffl : Fin64 fl)
    (herr : |val th + val fl - (2 : ℝ) ^ (X - ie)| ≤ ε * (2 : ℝ) ^ (X - ie)) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + fl)) +
        BitVec.ofInt 64 (ie * 2 ^ 52)).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + fl)) +
        BitVec.ofInt 64 (ie * 2 ^ 52)).toNat : Binary64) - (2 : ℝ) ^ X| ≤
        ulp ((2 : ℝ) ^ X) := by
  obtain ⟨hT1, hT2, hX⟩ := e64T h1 h2
  obtain ⟨fy, vy, hv1, hv2, hy1, hy2, hf⟩ := e64Y hT1 hT2 hε0 hε fth ffl herr
  obtain ⟨hlow, hhigh⟩ := p0_range hX hhi hlo h1 hT1 hε hv1 hv2 hy1 hy2
  set T := (2 : ℝ) ^ (X - ie)
  have hP := two_zpow_pos ie
  have hT0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T| := by
    rw [abs_of_pos (by linarith only [hT1])]; exact le_trans m1022_le (by linarith only [hT1])
  have h2x : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T * 2 ^ ie| := by
    rw [← hX, abs_of_pos (Mathri.Real.two_rpow_pos _)]
    exact zpow_two_rpow (by push_cast; exact hlo)
  have hulp := ulp_mul_two_zpow ie hT0 h2x
  obtain ⟨fr, vr⟩ := scale_word fy ie (by rw [vy]; exact le_trans m1022_le (by linarith only [hy1]))
    (by rw [vy]; exact hlow) (by rw [vy]; exact hhigh)
  refine ⟨fr, ?_⟩
  rw [vr, vy, hX, hulp, ← sub_mul, abs_mul, abs_of_pos hP]
  exact mul_le_mul_of_nonneg_right hf hP.le

set_option maxRecDepth 100000 in
theorem wM64_spec : Fin64 (d64 wM64) ∧ val (d64 wM64) = 1 / 2 ^ 64 := by
  have := of_decodes (w := wM64) (q := 1 / 2 ^ 64) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 100000 in
/-- **`p0` below `-1022`**: `RN(th + fl)·2^(ie+64)` by the word, then rounded once by `·2^-64`. -/
theorem p0_sub {X ε : ℝ} {th fl : Binary64} {ie : ℤ} (hlo : -1075 < X) (hhi : X < -1022)
    (h1 : X - 1 + 1 / 16384 ≤ ie) (h2 : ie ≤ X + 1 / 4096)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 7 / 2 ^ 57) (fth : Fin64 th) (ffl : Fin64 fl)
    (herr : |val th + val fl - (2 : ℝ) ^ (X - ie)| ≤ ε * (2 : ℝ) ^ (X - ie)) :
    Fin64 ((ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + fl)) +
        BitVec.ofInt 64 (ie * 2 ^ 52) + 0x0400000000000000#64).toNat : Binary64) * d64 wM64) ∧
      |val ((ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + fl)) +
        BitVec.ofInt 64 (ie * 2 ^ 52) + 0x0400000000000000#64).toNat : Binary64) * d64 wM64) -
          (2 : ℝ) ^ X| ≤ ulp ((2 : ℝ) ^ X) := by
  obtain ⟨hT1, hT2, hX⟩ := e64T h1 h2
  obtain ⟨fy, vy, hv1, hv2, hy1, hy2, -⟩ := e64Y hT1 hT2 hε0 hε fth ffl herr
  set T := (2 : ℝ) ^ (X - ie) with hTd
  set v := val th + val fl
  have hie1 : ie ≤ -1022 := by
    have : (ie : ℝ) < -1021 := by linarith only [h2, hhi]
    have : ie < -1021 := by exact_mod_cast this
    omega
  have hie2 : -1075 ≤ ie := by
    have : (-1076 : ℝ) < ie := by linarith only [h1, hlo]
    have : (-1076 : ℤ) < ie := by exact_mod_cast this
    omega
  have hw : BitVec.ofInt 64 (ie * 2 ^ 52) + 0x0400000000000000#64 =
      BitVec.ofInt 64 ((ie + 64) * 2 ^ 52) := by
    rw [show (0x0400000000000000#64) = BitVec.ofInt 64 (64 * 2 ^ 52) from rfl, ← BitVec.ofInt_add]
    congr 1; ring
  rw [BitVec.add_assoc, hw]
  have hQ1 : (2 : ℝ) ^ (-1011 : ℤ) ≤ 2 ^ (ie + 64) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hQ2 : (2 : ℝ) ^ (ie + 64) ≤ 2 ^ (-958 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hQ0 := two_zpow_pos (ie + 64)
  obtain ⟨fr, vr⟩ := scale_word fy (ie + 64) (by rw [vy]; exact le_trans m1022_le (by linarith only [hy1]))
    (by
      rw [vy]
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 * 2 ^ (-1011 : ℤ) := by
            rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := mul_le_mul hy1 hQ1 (by positivity) (by linarith))
    (by
      rw [vy]
      calc _ ≤ 3 * (2 : ℝ) ^ (-958 : ℤ) := mul_le_mul hy2 hQ2 hQ0.le (by norm_num)
        _ < 2 ^ (1024 : ℤ) := by
            have h3 : (2 : ℝ) ^ (-958 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
            have h4 : (4 : ℝ) ≤ 2 ^ (1024 : ℤ) := le_of_eq_of_le (by norm_num : (4 : ℝ) = 2 ^ (2 : ℤ))
              (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
            generalize (2 : ℝ) ^ (-958 : ℤ) = c at h3 ⊢
            generalize (2 : ℝ) ^ (1024 : ℤ) = d at h4 ⊢
            linarith only [h3, h4])
  rw [vy] at vr
  obtain ⟨fm, vm⟩ := wM64_spec
  set r : Binary64 := ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + fl)) +
    BitVec.ofInt 64 ((ie + 64) * 2 ^ 52)).toNat
  have hrm : val r * val (d64 wM64) = Model.roundAt fmt v * 2 ^ ie := by
    rw [vr, vm, mul_assoc]
    congr 1
    rw [zpow_add₀ (by norm_num), mul_assoc]
    norm_num
  have fp : Fin64 (r * d64 wM64) := mul_fin fr fm (by
    rw [hrm]
    have hp : (2 : ℝ) ^ ie ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hy0 : (0 : ℝ) < Model.roundAt fmt v := by linarith only [hy1]
    have := mul_le_mul hy2 hp (two_zpow_pos ie).le (by norm_num)
    exact le_2_1023 (by rw [abs_of_pos (mul_pos hy0 (two_zpow_pos ie))]; linarith))
  refine ⟨fp, ?_⟩
  rw [mul_val fp, hrm, hX]
  apply faithful
  have hu := ulp64_ge_min (T * 2 ^ ie)
  have hP := two_zpow_pos ie
  -- `|RN(v) - T|·2^ie ≤ 2^-1075`
  have key : |Model.roundAt fmt v - T| * 2 ^ ie ≤ 2 ^ (-1075 : ℤ) := by
    rcases eq_or_lt_of_le hie1 with he | he
    · have hT : T < 1 := by
        rw [hTd, he]
        have := Mathri.Real.two_rpow_lt (show X - ((-1022 : ℤ) : ℝ) < 0 by push_cast; linarith only [hhi])
        rwa [Real.rpow_zero] at this
      have hεT : ε * T ≤ 7 / 2 ^ 57 := by
        have := mul_le_mul hε hT.le (by linarith only [hT1]) (by norm_num); linarith only [this]
      have hεT0 : 0 ≤ ε * T := mul_nonneg hε0 (by linarith only [hT1])
      have hv : v ≤ 1 + 1 / 2 ^ 54 := by linarith only [hv2, hT, hεT]
      have hd := (rn_err_small (v := v) (by linarith only [hv1, hT1, hεT])
        (by linarith only [hv2, hT2, hεT])).2 hv
      have : |Model.roundAt fmt v - T| ≤ 1 / 2 ^ 53 := by
        have := abs_sub_le (Model.roundAt fmt v) v T
        linarith only [this, hd, herr, hεT]
      rw [he]
      calc _ ≤ 1 / 2 ^ 53 * (2 : ℝ) ^ (-1022 : ℤ) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 ^ (-1075 : ℤ) := by
            rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    · have hεT : ε * T ≤ 7 / 2 ^ 57 * 2 := by
        have := mul_le_mul hε (show T ≤ 2 by linarith only [hT2]) (by linarith only [hT1]) (by norm_num)
        linarith only [this]
      have hεT0 : 0 ≤ ε * T := mul_nonneg hε0 (by linarith only [hT1])
      have hd := (rn_err_small (v := v) (by linarith only [hv1, hT1, hεT])
        (by linarith only [hv2, hT2, hεT])).1
      have : |Model.roundAt fmt v - T| ≤ 1 / 2 ^ 52 := by
        have := abs_sub_le (Model.roundAt fmt v) v T
        linarith only [this, hd, herr, hεT]
      have hp : (2 : ℝ) ^ ie ≤ 2 ^ (-1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      calc _ ≤ 1 / 2 ^ 52 * (2 : ℝ) ^ (-1023 : ℤ) := mul_le_mul this hp hP.le (by norm_num)
        _ = 2 ^ (-1075 : ℤ) := by
            rw [show (1 : ℝ) / 2 ^ 52 = 2 ^ (-52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
  rw [← sub_mul, abs_mul, abs_of_pos hP]
  have e : (2 : ℝ) ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) / 2 := by
    rw [show (-1075 : ℤ) = -1074 + -1 by norm_num, zpow_add₀ (by norm_num), zpow_neg_one]; ring
  rw [e] at key
  exact key.trans (div_le_div_of_nonneg_right hu (by norm_num))

set_option maxRecDepth 100000 in
/-- The test `ux < wSub64` is `x ≥ -1022`. -/
theorem word_sub_iff {x : Binary64} (hx : Fin64 x) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    ExecFloat.Binary.toNatBits x < 2 ^ 63 + 0x408ff00000000000 + 1 ↔ -1022 ≤ val x := by
  have h0 := word_normal htiny
  have hw := toNatBits_lt64 x
  have hc := word_cmp hx (c := 0x408ff00000000000) (by norm_num)
  rw [wordAbs_sub] at hc
  constructor
  · intro hs
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := (sign_word hx h0).1 hp; linarith
    · have hn := (sign_word hx h0).2 (by omega)
      have : |val x| ≤ 1022 := by
        rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x408ff00000000000 by omega)
          with h | h
        · exact (hc.1 h).le
        · exact (hc.2.1 h).le
      rw [abs_of_neg hn] at this; linarith
  · intro hl
    by_contra hs
    have hc' := hc.2.2 (by omega)
    have hn := (sign_word hx h0).2 (by omega)
    rw [abs_of_neg hn] at hc'; linarith

set_option maxRecDepth 100000 in
/-- **`p0`'s main path is faithful** on `2^X`, for a kernel that keeps `E64KerOK` and a word
`sub` that tests `X ≥ -1022`. -/
theorem e64MainG_spec {sub : BitVec 64} {ker : Ker64} {x : Binary64} {X : ℝ}
    (hK : E64KerOK X (ker x)) (hlo : -1075 < X) (hhi : X ≤ 1024 - 1 / 2 ^ 45)
    (hsub : ExecFloat.Binary.toNatBits x < sub.toNat ↔ -1022 ≤ X) :
    Fin64 (e64MainG sub ker x) ∧ |val (e64MainG sub ker x) - (2 : ℝ) ^ X| ≤ ulp ((2 : ℝ) ^ X) := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, -⟩ := hK
  unfold e64MainG scaleF
  simp only [word64_toNat, hsb]
  by_cases hs : ExecFloat.Binary.toNatBits x < sub.toNat
  · simp only [hs, ite_true]
    exact p0_normal hhi (hsub.1 hs) h1 h2 (by norm_num) (by norm_num) fth ffl herr
  · simp only [hs, ite_false]
    exact p0_sub hlo (lt_of_not_ge (mt hsub.2 hs)) h1 h2 (by norm_num) (by norm_num) fth ffl herr

/-- **`p0`'s main path is faithful.** -/
theorem e64MainF_spec {ker : Ker64} (hK : E64KerGood ker) {x : Binary64} (hx : Fin64 x)
    (hlo : -1075 < val x) (hhi : val x < 1024) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    Fin64 (e64MainG wSub64 ker x) ∧
      |val (e64MainG wSub64 ker x) - (2 : ℝ) ^ val x| ≤ ulp ((2 : ℝ) ^ val x) :=
  e64MainG_spec (hK x hx hlo hhi htiny) hlo (f64_lt_1024 hx hhi)
    (by rw [c_sub]; exact word_sub_iff hx htiny)

set_option maxRecDepth 100000 in
theorem zero64_spec : Fin64 zero64 ∧ val zero64 = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [zero64, this.2]; norm_num⟩

set_option maxRecDepth 100000 in
theorem one64_spec : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `2^x ≤ 2^-1075` from `-1075` down. -/
theorem two_rpow_le_m1075 {X : ℝ} (h : X ≤ -1075) : (2 : ℝ) ^ X ≤ 2 ^ (-1075 : ℤ) :=
  two_rpow_zpow (by push_cast; exact h)

/-- **`p0` is faithful**, around any kernel that meets `E64KerOK`. -/
theorem e64FG_spec {ker : Ker64} (hK : E64KerGood ker) :
    Exp2Spec64 (e64Shell (e64MainG wSub64 ker)) 0 := by
  refine ⟨fun x hx hhi => ?_, e64Shell_ends _⟩
  rw [zpow_zero, one_mul]
  have hu := ulp64_ge_min ((2 : ℝ) ^ val x)
  have h0 := Mathri.Real.two_rpow_pos (val x)
  rcases e64Shell_fin (e64MainG wSub64 ker) hx hhi with ⟨hl, he⟩ | ⟨ht, he⟩ | ⟨hl, ht, he⟩
  · rw [he]
    obtain ⟨fz, vz⟩ := zero64_spec
    refine ⟨fz, ?_⟩
    rw [vz, zero_sub, abs_neg, abs_of_pos h0]
    have := two_rpow_le_m1075 hl
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  · rw [he]
    obtain ⟨f1, v1⟩ := one64_spec
    refine ⟨f1, ?_⟩
    have ht' := two_rpow_tiny ht
    have hg := ulp_ge ((2 : ℝ) ^ val x)
    rw [abs_of_pos h0] at hg
    norm_num at hg
    rw [v1, abs_sub_comm]
    have := abs_le.1 ht'
    linarith [this.1]
  · rw [he]; exact e64MainF_spec hK hx hl hhi ht

/-- **`p0` is faithful.** -/
theorem e64F_spec {W : E64Words} (hK : E64KerSpec W) : Exp2Spec64 (e64F W) 0 :=
  e64FG_spec (e64Ker_good hK)

/-- **`p0` as a program is faithful.** -/
theorem e64Fn_spec {W : E64Words} (hK : E64KerSpec W) (name : String) :
    Exp2Spec64 (e64Fn W name).run 0 := by
  rw [show (e64Fn W name).run = e64F W from funext (e64Fn_run W name)]
  exact e64F_spec hK

end Mathri.Exp2
