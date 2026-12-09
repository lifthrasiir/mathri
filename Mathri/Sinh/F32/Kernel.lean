/-
The kernels of the binary32 `sinh` and `cosh` on `E⁺ ≈ e^a` and `E⁻ ≈ e^-a` (`a = |x|`, below the
overflow threshold `0x42b2d4fd`): `(E⁺ + E⁻)·0.5` is within `5·2^-53` of `cosh a` (`coshKer_spec`),
and `(E⁺ - E⁻)·0.5` within `28·2^-53` of `sinh a` from `a = 1/8` up (`sinhBig_spec`), relatively;
both stay below `2^128·(1 - 2^-21)`.
-/
import Mathri.Sinh.F32.Fn
import Mathri.Sinh.F32.Poly
import Mathri.Exp.F32.Kernel
import Mathri.Real.Sinh
import Mathri.F32.Cmp
import Mathri.Atan.F32.Arc
import Mathri.Sin.F32.CR.Kernel

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (wordOf ofNatBits_abs32)

set_option exponentiation.threshold 2000

theorem ax_toNat (x : Binary32) :
    (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  Mathri.Sin.word_abs_toNat _ (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow

/-! ## The arguments of the `exp` kernel -/

/-- The word `ax | 0x80000000` is `-|x|`. -/
theorem w32_negAbs (x : Binary32) :
    w32 ((wordOf x &&& 0x7fffffff#32) ||| 0x80000000#32) = -(ExecFloat.Binary.abs x) := by
  have e : (wordOf x &&& 0x7fffffff#32) ||| 0x80000000#32 =
      (wordOf x &&& 0x7fffffff#32) ^^^ 0x80000000#32 := by
    generalize wordOf x = w; bv_decide
  rw [w32, e, ← F32.ofNatBits_xor_sign, F32.toNatBits_abs32, ← ax_toNat, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-- The greatest `|x|` below the threshold `0x42b2d4fd`. -/
theorem abs_le_thr {x : Binary32} (hx : F32.Fin32 x)
    (h : (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat) :
    |F32.val x| ≤ 11719932 / 131072 := by
  rw [ax_toNat] at h
  have := F32.word_lt_le32 hx (c := 0x42b2d4fd) (by norm_num) h
  have hw : F32.wordAbs32 (0x42b2d4fd - 1) = 11719932 / 131072 := by
    unfold F32.wordAbs32; norm_num
  rwa [hw] at this

theorem log2_gt : 6879 / 10000 < Real.log 2 := by
  obtain ⟨l1, -⟩ := Mathri.Real.ln2_mem
  have : (6879 / 10000 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  linarith

/-- `E⁺` and `E⁻`, within `13·2^-55` of `e^a` and `e^-a`. -/
theorem shE_spec {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst S.E c1 c2 c3 c4 c5 n il) {x : Binary32} (hx : F32.Fin32 x)
    (hr : |F32.val x| ≤ 11719932 / 131072) :
    (Fin64 (shEP S (wordOf x &&& 0x7fffffff#32)) ∧
      |val (shEP S (wordOf x &&& 0x7fffffff#32)) - Real.exp (|F32.val x|)| ≤
        13 / 2 ^ 55 * Real.exp (|F32.val x|)) ∧
    (Fin64 (shEN S (wordOf x &&& 0x7fffffff#32)) ∧
      |val (shEN S (wordOf x &&& 0x7fffffff#32)) - Real.exp (-|F32.val x|)| ≤
        13 / 2 ^ 55 * Real.exp (-|F32.val x|)) := by
  have hL := log2_gt
  have hL0 : (0 : ℝ) < Real.log 2 := by linarith only [hL]
  have ha0 := abs_nonneg (F32.val x)
  have hq : |F32.val x| / Real.log 2 < 130 := by
    rw [div_lt_iff₀ hL0]; linarith only [hr, hL]
  have hq0 : 0 ≤ |F32.val x| / Real.log 2 := div_nonneg ha0 hL0.le
  have hfa := F32.abs_fin hx
  have hva := F32.val_abs hx
  constructor
  · unfold shEP; rw [w32, ofNatBits_abs32]
    have := efKer_spec hI hfa (by rw [hva]; linarith only [hq0]) (by rw [hva]; exact hq)
    rwa [hva] at this
  · unfold shEN; rw [w32_negAbs]
    have hfn := F32.neg_fin hfa
    have hvn : F32.val (-(ExecFloat.Binary.abs x)) = -|F32.val x| := by
      rw [F32.val_neg hfa, hva]
    have := efKer_spec hI hfn (by rw [hvn, neg_div]; linarith only [hq])
      (by rw [hvn, neg_div]; linarith only [hq0])
    rwa [hvn] at this

/-! ## Halving -/

set_option maxRecDepth 10000 in
/-- Half a grid point of at least `2^-100` is a grid point. -/
theorem onGrid_half {v : ℝ} (hv : OnGrid v) (hE : (2 : ℝ) ^ (-100 : ℤ) ≤ |v|) :
    OnGrid (v * (1 / 2)) := by
  obtain ⟨m, e, rfl, hm, he⟩ := hv
  have he' : -160 ≤ e := by
    by_contra h
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-161 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)] at hE
    have h3a := mul_le_mul_of_nonneg_left h1 (abs_nonneg (m : ℝ))
    have h3b := mul_lt_mul_of_pos_right h2 (zpow_pos (by norm_num : (0 : ℝ) < 2) (-161))
    have h4 : (2 : ℝ) ^ 53 * 2 ^ (-161 : ℤ) = 2 ^ (-108 : ℤ) := by
      rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    have h5 : (2 : ℝ) ^ (-108 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  refine ⟨m, e - 1, ?_, hm, by omega⟩
  rw [zpow_sub₀ (by norm_num), zpow_one]; ring

theorem half_spec : Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2 := by
  have := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  push_cast at this; exact this

/-- `s·0.5` is exact for `2^-100 ≤ |s| ≤ 2^200`. -/
theorem half_exact {s : Binary64} (hs : Fin64 s) (h1 : 1 / 2 ^ 100 ≤ |val s|)
    (h2 : |val s| ≤ 2 ^ 200) : Fin64 (s * f64w wHalf) ∧ val (s * f64w wHalf) = val s / 2 := by
  obtain ⟨hf, hv⟩ := half_spec
  have hm : Fin64 (s * f64w wHalf) := mul_fin hs hf (by
    rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (2 : ℝ) ^ (200 : ℕ) ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h2, this])
  refine ⟨hm, ?_⟩
  have h1' : (2 : ℝ) ^ (-100 : ℤ) ≤ |val s| := by
    have : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
    rw [this]; exact h1
  rw [mul_exact hm (by rw [hv]; exact onGrid_half (onGrid_val hs) h1'), hv]; ring

/-! ## The real error bounds -/

theorem η_tiny : η ≤ 1 / 2 ^ 200 := Mathri.Sin.η_le

/-- `cosh`: `(E⁺ + E⁻)/2` with one rounding. -/
theorem cosh_err {P N s A B E : ℝ} (hE : E ≤ 1 / 2 ^ 200) (hA : 1 ≤ A)
    (hB : 0 < B) (eP : |P - A| ≤ 13 / 2 ^ 55 * A) (eN : |N - B| ≤ 13 / 2 ^ 55 * B)
    (es : |s - (P + N)| ≤ 1 / 9007199254740992 * |P + N| + E) :
    |s / 2 - (A + B) / 2| ≤ 5 / 2 ^ 53 * ((A + B) / 2) ∧ s ≤ (1 + 5 / 2 ^ 53) * (A + B) ∧
      1 / 2 ≤ s := by
  obtain ⟨p1, p2⟩ := abs_le.1 eP
  obtain ⟨n1, n2⟩ := abs_le.1 eN
  have hPN : 0 ≤ P + N := by linarith only [p1, n1, hA, hB]
  rw [abs_of_nonneg hPN] at es
  obtain ⟨s1, s2⟩ := abs_le.1 es
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [p1, p2, n1, n2, s1, s2, hE, hA, hB]
  · linarith only [p1, p2, n1, n2, s1, s2, hE, hA, hB]
  · linarith only [p1, p2, n1, n2, s1, s2, hE, hA, hB]

/-- `sinh`: `(E⁺ - E⁻)/2` with one rounding, where `E⁺ + E⁻ ≤ 8.2·(E⁺ - E⁻)`. -/
theorem sinh_err {P N s A B E : ℝ} (hE : E ≤ 1 / 2 ^ 200) (hAB : 1 / 4 ≤ A - B)
    (hc : A + B ≤ 41 / 5 * (A - B)) (eP : |P - A| ≤ 13 / 2 ^ 55 * A)
    (eN : |N - B| ≤ 13 / 2 ^ 55 * B) (es : |s - (P - N)| ≤ 1 / 9007199254740992 * |P - N| + E) :
    |s / 2 - (A - B) / 2| ≤ 28 / 2 ^ 53 * ((A - B) / 2) ∧
      s ≤ (1 + 28 / 2 ^ 53) * ((A - B) / 2) * 2 ∧ 1 / 8 ≤ s := by
  obtain ⟨p1, p2⟩ := abs_le.1 eP
  obtain ⟨n1, n2⟩ := abs_le.1 eN
  have hPN : 0 ≤ P - N := by linarith only [p1, p2, n1, n2, hAB, hc]
  rw [abs_of_nonneg hPN] at es
  obtain ⟨s1, s2⟩ := abs_le.1 es
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [p1, p2, n1, n2, s1, s2, hE, hAB, hc]
  · linarith only [p1, p2, n1, n2, s1, s2, hE, hAB, hc]
  · linarith only [p1, p2, n1, n2, s1, s2, hE, hAB, hc]

/-! ## The kernels -/

/-- **`cosh`'s kernel**, below the overflow threshold. -/
theorem coshKer_spec {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst S.E c1 c2 c3 c4 c5 n il) {x : Binary32} (hx : F32.Fin32 x)
    (hr : |F32.val x| ≤ 11719932 / 131072) :
    Fin64 (coshKerF S (wordOf x &&& 0x7fffffff#32)) ∧
      |val (coshKerF S (wordOf x &&& 0x7fffffff#32)) - Real.cosh (F32.val x)| ≤
        5 / 2 ^ 53 * Real.cosh (F32.val x) ∧
      val (coshKerF S (wordOf x &&& 0x7fffffff#32)) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
  obtain ⟨⟨fP, eP⟩, ⟨fN, eN⟩⟩ := shE_spec (S := S) hI hx hr
  set ax := wordOf x &&& 0x7fffffff#32
  set a := |F32.val x| with ha
  have hc : Real.cosh (F32.val x) = (Real.exp a + Real.exp (-a)) / 2 := by
    rw [← Real.cosh_abs, Real.cosh_eq]
  have hA : 1 ≤ Real.exp a := Real.one_le_exp (abs_nonneg _)
  have hB := Real.exp_pos (-a)
  have hB1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [abs_nonneg (F32.val x)])
  have hAhi := Mathri.Real.exp_ovf_lo hr
  obtain ⟨p1, p2⟩ := abs_le.1 eP
  obtain ⟨n1, n2⟩ := abs_le.1 eN
  have hbig : |val (shEP S ax) + val (shEN S ax)| ≤ 2 ^ (1023 : ℤ) := by
    have : (2 : ℝ) ^ (131 : ℕ) ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [abs_le]; constructor <;> linarith only [this, p1, p2, n1, n2, hA, hB, hB1, hAhi]
  have fs := add_fin fP fN hbig
  have es := roundAt_err (val (shEP S ax) + val (shEN S ax))
  rw [← add_val fs] at es
  obtain ⟨e1, e2, e3⟩ := cosh_err η_tiny hA hB eP eN (Mathri.Sin.u_eq ▸ es)
  obtain ⟨fh, vh⟩ := half_exact fs (by
    rw [abs_of_pos (by linarith only [e3])]
    linarith only [e3]) (by
    rw [abs_of_pos (by linarith only [e3])]
    linarith only [e2, hAhi, hB1])
  unfold coshKerF
  refine ⟨fh, ?_, ?_⟩
  · rw [vh, hc]; exact e1
  · rw [vh]; linarith only [e2, hAhi, hB1]

/-- **`sinh`'s kernel from `1/8` up**, below the overflow threshold. -/
theorem sinhBig_spec {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst S.E c1 c2 c3 c4 c5 n il) {x : Binary32} (hx : F32.Fin32 x)
    (hr : |F32.val x| ≤ 11719932 / 131072) (h8 : 1 / 8 ≤ |F32.val x|) :
    Fin64 ((shEP S (wordOf x &&& 0x7fffffff#32) - shEN S (wordOf x &&& 0x7fffffff#32)) *
        f64w wHalf) ∧
      |val ((shEP S (wordOf x &&& 0x7fffffff#32) - shEN S (wordOf x &&& 0x7fffffff#32)) *
        f64w wHalf) - Real.sinh (|F32.val x|)| ≤ 28 / 2 ^ 53 * Real.sinh (|F32.val x|) ∧
      val ((shEP S (wordOf x &&& 0x7fffffff#32) - shEN S (wordOf x &&& 0x7fffffff#32)) *
        f64w wHalf) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
  obtain ⟨⟨fP, eP⟩, ⟨fN, eN⟩⟩ := shE_spec (S := S) hI hx hr
  set ax := wordOf x &&& 0x7fffffff#32
  set a := |F32.val x| with ha
  have hs : Real.sinh a = (Real.exp a - Real.exp (-a)) / 2 := Real.sinh_eq a
  have hA : 1 ≤ Real.exp a := Real.one_le_exp (abs_nonneg _)
  have hB := Real.exp_pos (-a)
  have hB1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [abs_nonneg (F32.val x)])
  have hAhi := Mathri.Real.exp_ovf_lo hr
  have hcoth := Mathri.Real.cosh_le_coth8 h8
  have hAB : 1 / 4 ≤ Real.exp a - Real.exp (-a) := by
    have := Real.self_le_sinh_iff.2 (abs_nonneg (F32.val x))
    rw [hs] at this; linarith only [this, h8]
  obtain ⟨p1, p2⟩ := abs_le.1 eP
  obtain ⟨n1, n2⟩ := abs_le.1 eN
  have hbig : |val (shEP S ax) - val (shEN S ax)| ≤ 2 ^ (1023 : ℤ) := by
    have : (2 : ℝ) ^ (131 : ℕ) ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [abs_le]; constructor <;> linarith only [this, p1, p2, n1, n2, hA, hB, hB1, hAhi]
  have fs := sub_fin fP fN hbig
  have es := roundAt_err (val (shEP S ax) - val (shEN S ax))
  rw [← sub_val fs] at es
  obtain ⟨e1, e2, e3⟩ := sinh_err η_tiny hAB hcoth eP eN (Mathri.Sin.u_eq ▸ es)
  obtain ⟨fh, vh⟩ := half_exact fs (by
    rw [abs_of_pos (by linarith only [e3])]
    linarith only [e3]) (by
    rw [abs_of_pos (by linarith only [e3])]
    linarith only [e2, hAhi, hB])
  refine ⟨fh, ?_, ?_⟩
  · rw [vh, hs]; exact e1
  · rw [vh]; linarith only [e2, hAhi, hB]

/-! ## `sinh` and `tanh` -/

/-- A nonzero binary32 is at least `2^-149` in magnitude. -/
theorem f32_min {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val x| := by
  obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val hx
  have hm : m ≠ 0 := by rintro rfl; rw [Int.cast_zero, zero_mul] at hv; exact h hv
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
  rw [hv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ = 1 * 2 ^ e := (one_mul _).symm
    _ ≤ |(m : ℝ)| * 2 ^ e := mul_le_mul_of_nonneg_right hm1 (by positivity)

/-- The obligations of an instance: the `exp` kernel's and the polynomial's. -/
structure ShInst (S : ShWords) (c1 c2 c3 c4 c5 : ℚ) (n : ℕ) (il : ℚ) (d3 d5 d7 d9 : ℚ) :
    Prop where
  exp : EfInst S.E c1 c2 c3 c4 c5 n il
  poly : ShPolyInst S d3 d5 d7 d9

theorem sinh_le_three {a : ℝ} (h1 : a ≤ 1) : Real.sinh a ≤ 3 := by
  have := Real.exp_one_lt_d9
  have h2 : Real.exp a ≤ Real.exp 1 := Real.exp_le_exp.2 h1
  have h3 := Real.exp_pos (-a)
  rw [Real.sinh_eq]; linarith

/-- **`sinh`'s kernel**, on a nonzero `x` below the overflow threshold. -/
theorem sinhKer_spec {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9) {x : Binary32} (hx : F32.Fin32 x)
    (hr : |F32.val x| ≤ 11719932 / 131072) (h0 : F32.val x ≠ 0) :
    Fin64 (sinhKerF S (wordOf x &&& 0x7fffffff#32)) ∧
      |val (sinhKerF S (wordOf x &&& 0x7fffffff#32)) - Real.sinh (|F32.val x|)| ≤
        28 / 2 ^ 53 * Real.sinh (|F32.val x|) ∧
      val (sinhKerF S (wordOf x &&& 0x7fffffff#32)) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
  have h8 : F32.wordAbs32 0x3e000000 = 1 / 8 := by unfold F32.wordAbs32; norm_num
  have hc := F32.word_cmp32 hx (c := 0x3e000000) (by norm_num)
  rw [h8, ← ax_toNat] at hc
  have hs0 : 0 ≤ Real.sinh (|F32.val x|) := Real.sinh_nonneg_iff.2 (abs_nonneg _)
  unfold sinhKerF
  split_ifs with hb
  · have hlt := hc.1 hb
    obtain ⟨fa, va⟩ := Mathri.Atan.ofW_spec hx
    obtain ⟨f, e⟩ := shPoly_spec hI.poly fa (by rw [va]; exact f32_min hx h0) (by rw [va]; exact hlt.le)
    rw [va] at e
    have hu : 2 * u = 2 / 2 ^ 53 := by rw [Mathri.Sin.u_eq]; norm_num
    rw [hu] at e
    have h3 := sinh_le_three (by linarith only [hlt])
    refine ⟨f, e.trans (by linarith only [hs0]), ?_⟩
    have := (abs_le.1 e).2
    linarith only [this, h3, hs0]
  · have h8' : 1 / 8 ≤ |F32.val x| := by
      have : ¬ (wordOf x &&& 0x7fffffff#32).toNat < 0x3e000000 := hb
      rcases Nat.lt_or_ge 0x3e000000 (wordOf x &&& 0x7fffffff#32).toNat with h | h
      · exact (hc.2.2 h).le
      · exact (hc.2.1 (by omega)).ge
    exact sinhBig_spec hI.exp hx hr h8'

theorem exp_ten_le : Real.exp 10 ≤ 2 ^ 15 := by
  have := Real.exp_one_lt_d9
  have e : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc Real.exp 1 ^ 10 ≤ 2.7182818286 ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le this.le 10
    _ ≤ 2 ^ 15 := by norm_num

/-- `tanh` as `S / C` with one rounding. -/
theorem tanh_err {S C T sh ch th E : ℝ} (hsh : 0 < sh) (hch : 1 ≤ ch) (hth : th = sh / ch)
    (eS : |S - sh| ≤ 28 / 2 ^ 53 * sh) (eC : |C - ch| ≤ 5 / 2 ^ 53 * ch)
    (eT : |T - S / C| ≤ 1 / 9007199254740992 * |S / C| + E) (hE : E ≤ th / 2 ^ 700) :
    |T - th| ≤ 36 / 2 ^ 53 * th ∧ 0 < C ∧ |S / C| ≤ 2 * th := by
  have hch0 : 0 < ch := by linarith only [hch]
  obtain ⟨c1, c2⟩ := abs_le.1 eC
  obtain ⟨s1, s2⟩ := abs_le.1 eS
  have hC : (1 - 5 / 2 ^ 53) * ch ≤ C := by linarith only [c1]
  have hC0 : 0 < C := by linarith only [hC, hch0]
  have hth0 : 0 < th := by rw [hth]; positivity
  -- |S·ch - sh·C| ≤ 33u·sh·ch
  have k1 : |S - sh| * ch ≤ 28 / 2 ^ 53 * sh * ch := mul_le_mul_of_nonneg_right eS hch0.le
  have k2 : sh * |C - ch| ≤ sh * (5 / 2 ^ 53 * ch) := mul_le_mul_of_nonneg_left eC hsh.le
  have k3 : sh * ((1 - 5 / 2 ^ 53) * ch) ≤ sh * C := mul_le_mul_of_nonneg_left hC hsh.le
  have hn : |S * ch - sh * C| ≤ |S - sh| * ch + sh * |C - ch| := by
    have : S * ch - sh * C = (S - sh) * ch - sh * (C - ch) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hch0, abs_of_pos hsh]
  have key : |S / C - th| ≤ 34 / 2 ^ 53 * th := by
    have e : S / C - th = (S * ch - sh * C) / (C * ch) := by
      rw [hth]; field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hC0 hch0), div_le_iff₀ (mul_pos hC0 hch0)]
    have : th * (C * ch) = sh * C := by rw [hth]; field_simp
    have e2 : 34 / 2 ^ 53 * th * (C * ch) = 34 / 2 ^ 53 * (sh * C) := by rw [mul_assoc, this]
    rw [e2]
    have e3 : sh * ((1 - 5 / 2 ^ 53) * ch) = (1 - 5 / 2 ^ 53) * (sh * ch) := by ring
    have e4 : 28 / 2 ^ 53 * sh * ch = 28 / 2 ^ 53 * (sh * ch) := by ring
    have e5 : sh * (5 / 2 ^ 53 * ch) = 5 / 2 ^ 53 * (sh * ch) := by ring
    have hp : 0 < sh * ch := mul_pos hsh hch0
    rw [e3] at k3; rw [e4] at k1; rw [e5] at k2
    linarith only [hn, k1, k2, k3, hp]
  obtain ⟨q1, q2⟩ := abs_le.1 key
  have hq : |S / C| ≤ 2 * th := by
    rw [abs_le]; constructor <;> linarith only [q1, q2, hth0]
  refine ⟨?_, hC0, hq⟩
  have hq' : |S / C| ≤ (1 + 34 / 2 ^ 53) * th := by
    rw [abs_le]; constructor <;> linarith only [q1, q2, hth0]
  obtain ⟨t1, t2⟩ := abs_le.1 eT
  rw [abs_le]; constructor <;> linarith only [t1, t2, q1, q2, hq', hE, hth0]

/-- **`tanh`'s kernel**, on a nonzero `x` below `10`. -/
theorem tanhKer_spec {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9) {x : Binary32} (hx : F32.Fin32 x)
    (h10 : (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat) (h0 : F32.val x ≠ 0) :
    Fin64 (tanhKerF S (wordOf x &&& 0x7fffffff#32)) ∧
      |val (tanhKerF S (wordOf x &&& 0x7fffffff#32)) - Real.tanh (|F32.val x|)| ≤
        36 / 2 ^ 53 * Real.tanh (|F32.val x|) := by
  have hw : F32.wordAbs32 0x41200000 = 10 := by unfold F32.wordAbs32; norm_num
  have hlt : |F32.val x| < 10 := by
    have := (F32.word_cmp32 hx (c := 0x41200000) (by norm_num)).1
    rw [hw, ← ax_toNat] at this; exact this h10
  have hr : |F32.val x| ≤ 11719932 / 131072 := by linarith only [hlt]
  obtain ⟨fS, eS, -⟩ := sinhKer_spec hI hx hr h0
  obtain ⟨fC, eC, -⟩ := coshKer_spec hI.exp hx hr
  rw [← Real.cosh_abs] at eC
  set a := |F32.val x| with ha
  have hm := f32_min hx h0
  rw [← ha] at hm
  have hmin : (1 : ℝ) / 2 ^ 149 ≤ a := by
    have : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
    rw [this] at hm; exact hm
  have hsh : a ≤ Real.sinh a := Real.self_le_sinh_iff.2 (abs_nonneg _)
  have hch : 1 ≤ Real.cosh a := Real.one_le_cosh a
  have hchu : Real.cosh a ≤ 2 ^ 15 := by
    have e1 : Real.cosh a ≤ Real.exp a := by
      rw [Real.cosh_eq]
      have := Real.exp_le_exp.2 (show -a ≤ a by linarith only [hmin])
      linarith only [this]
    exact e1.trans ((Real.exp_le_exp.2 hlt.le).trans exp_ten_le)
  have hth : Real.tanh a = Real.sinh a / Real.cosh a := Real.tanh_eq_sinh_div_cosh a
  have hth1 : a / 2 ^ 15 ≤ Real.tanh a := by
    rw [hth, div_le_div_iff₀ (by norm_num) (by linarith only [hch])]
    have h1 : a * Real.cosh a ≤ a * 2 ^ 15 := mul_le_mul_of_nonneg_left hchu (abs_nonneg _)
    have h2 : a * 2 ^ 15 ≤ Real.sinh a * 2 ^ 15 := mul_le_mul_of_nonneg_right hsh (by norm_num)
    linarith only [h1, h2]
  have hC0 : val (coshKerF S (wordOf x &&& 0x7fffffff#32)) ≠ 0 := by
    have := (abs_le.1 eC).1; intro h; rw [h] at this
    linarith only [this, hch]
  have hfd : Fin64 (tanhKerF S (wordOf x &&& 0x7fffffff#32)) := by
    unfold tanhKerF
    refine div_fin fS fC hC0 ?_
    have hT1 : Real.tanh a < 1 := Real.tanh_lt_one a
    obtain ⟨s1, s2⟩ := abs_le.1 eS
    obtain ⟨c1, c2⟩ := abs_le.1 eC
    have hCp : 0 < val (coshKerF S (wordOf x &&& 0x7fffffff#32)) := by linarith only [c1, hch]
    rw [abs_div, abs_of_pos hCp, div_le_iff₀ hCp]
    have hs3 : Real.sinh a ≤ Real.cosh a := (Real.sinh_lt_cosh a).le
    have hb : (2 : ℝ) ^ (1023 : ℤ) ≥ 4 := by
      have : (4 : ℝ) = 2 ^ (2 : ℤ) := by norm_num
      rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hsa : 0 ≤ Real.sinh a := by linarith only [hsh, hmin]
    rw [abs_le] at eS
    have : |val (sinhKerF S (wordOf x &&& 0x7fffffff#32))| ≤ 2 * Real.sinh a := by
      rw [abs_le]; constructor <;> linarith only [s1, s2, hsa]
    have h4 : 4 * val (coshKerF S (wordOf x &&& 0x7fffffff#32)) ≤
        2 ^ (1023 : ℤ) * val (coshKerF S (wordOf x &&& 0x7fffffff#32)) :=
      mul_le_mul_of_nonneg_right hb hCp.le
    linarith only [this, h4, hs3, c1, c2, hch]
  have eT := roundAt_err (val (sinhKerF S (wordOf x &&& 0x7fffffff#32)) /
    val (coshKerF S (wordOf x &&& 0x7fffffff#32)))
  unfold tanhKerF at hfd ⊢
  rw [← div_val fC hfd, Mathri.Sin.u_eq] at eT
  have hE : η ≤ Real.tanh a / 2 ^ 700 := by
    have : η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
    have h1 : (1 : ℝ) / 2 ^ 149 / 2 ^ 15 / 2 ^ 700 ≤ Real.tanh a / 2 ^ 700 := by
      have : (1 : ℝ) / 2 ^ 149 / 2 ^ 15 ≤ Real.tanh a :=
        (div_le_div_of_nonneg_right hmin (by norm_num)).trans hth1
      exact div_le_div_of_nonneg_right this (by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 149 / 2 ^ 15 / 2 ^ 700 := by norm_num
    linarith only [this, h1, h2]
  have hshp : 0 < Real.sinh a := by linarith only [hsh, hmin]
  exact ⟨hfd, (tanh_err hshp hch hth eS eC eT hE).1⟩

end Mathri.Sinh
