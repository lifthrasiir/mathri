/-
The kernel on the cells of `mathri_tanhf_cr` (`Mathri.Sinh.Tanh.cellF`, docs/exptab.md) in any rounding
mode: the word of `|x|` names the row and the centre of the cell, `|x| - c` is exact in binary32
(`cellR_spec`), and the row's polynomial, rounded, is within `15·2^-52` of `tanh`, relatively
(`est8_spec`, `cellF_spec`).
-/
module

public import Mathri.Sinh.F32.CR.TanhKer
public import Mathri.Sinh.F32.CR.TanhRow
import Mathri.Exp2.F32.CR.RedM
import Mathri.Sinh.F32.CR.TanhEst
import Mathri.Exp2.F32.CR.Tail8
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Word
import Mathri.F64.Err
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Sinh.Tanh

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem tanh_mono {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  have h1 := Real.sinh_nonneg_iff.2 (sub_nonneg.2 h)
  rw [Real.sinh_sub] at h1
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  linarith only [h1]

/-! ## The kernel on the cells -/

private theorem d_real (m : Mode) {a0 a1 a2 a3 a4 a5 a6 a7 r : Binary64} (hr : Fin64 r)
    (f0 : Fin64 a0) (f1 : Fin64 a1) (f2 : Fin64 a2) (f3 : Fin64 a3) (f4 : Fin64 a4) (f5 : Fin64 a5)
    (f6 : Fin64 a6) (f7 : Fin64 a7) (hr8 : |val r| ≤ 1 / 8) (hA : 1 / 40 ≤ val a0) (hA1 : val a0 ≤ 1)
    (h1 : |val a1| ≤ 1) (h2 : |val a2| ≤ 1) (h3 : |val a3| ≤ 1) (h4 : |val a4| ≤ 1)
    (h5 : |val a5| ≤ 1) (h6 : |val a6| ≤ 1) (h7 : |val a7| ≤ 1)
    (s1 : |val a1 * val r| ≤ val a0 / 32) (s2 : |val a2 * val r ^ 2| ≤ val a0 / 2000)
    (s3 : |val a3 * val r ^ 3| ≤ val a0 / 100000) (s4 : |val a4 * val r ^ 4| ≤ val a0 / 1000000)
    (s5 : |val a5 * val r ^ 5| ≤ val a0 / 1000000) (s6 : |val a6 * val r ^ 6| ≤ val a0 / 1000000)
    (s7 : |val a7 * val r ^ 7| ≤ val a0 / 1000000) :
    Fin64 (est8F m a0 a1 a2 a3 a4 a5 a6 a7 r) ∧
      |val (est8F m a0 a1 a2 a3 a4 a5 a6 a7 r) - (val a0 + val a1 * val r + val a2 * val r ^ 2 +
        val a3 * val r ^ 3 + val a4 * val r ^ 4 + val a5 * val r ^ 5 + val a6 * val r ^ 6 +
        val a7 * val r ^ 7)| ≤ 321 / 100 / 2 ^ 52 * val a0 := by
  have h0 : |val a0| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hA])]; exact hA1
  obtain ⟨g2, e2, b2⟩ := rm_mul m hr hr hr8 hr8 (by norm_num)
  obtain ⟨g4, e4, b4⟩ := rm_mul m g2 g2 b2 b2 (by norm_num)
  obtain ⟨p0, x0, c0⟩ := rm_fma m hr f1 f0 hr8 h1 h0 (by norm_num)
  obtain ⟨p2, x2, c2⟩ := rm_fma m hr f3 f2 hr8 h3 h2 (by norm_num)
  obtain ⟨p4, x4, c4⟩ := rm_fma m hr f5 f4 hr8 h5 h4 (by norm_num)
  obtain ⟨p6, x6, c6⟩ := rm_fma m hr f7 f6 hr8 h7 h6 (by norm_num)
  obtain ⟨lf, el, cl⟩ := rm_fma m g2 p2 p0 b2 c2 c0 (by norm_num)
  obtain ⟨hf, eh, ch⟩ := rm_fma m g2 p6 p4 b2 c6 c4 (by norm_num)
  obtain ⟨yf, ey, -⟩ := rm_fma m g4 hf lf b4 ch cl (by norm_num)
  rw [two_u] at e2 e4 x0 x2 x4 x6 el eh ey
  exact ⟨yf, est8_real hA hr8 η_nonneg two_η h2 h3 h4 h5 h6 h7 s1 s2 s3 s4 s5 s6 s7 e2 e4 x0 x2 x4
    x6 el eh ey⟩

/-- **A row's kernel**, against `tanh (c + r)`. -/
theorem est8_spec (m : Mode) {T : List (BitVec 64)} {n : ℕ} (hT : ∀ n < 128, rowAt T n)
    (hl : T.length = 1024) {a : BitVec 32} (ha : a.toNat = 8 * n) (hn : n < 128) {r : Binary64}
    (hr : Fin64 r) (hrh : |val r| ≤ 2 ^ (n / 16) / 1024) :
    let y := est8F m (cfT T a 0) (cfT T a 1) (cfT T a 2) (cfT T a 3) (cfT T a 4) (cfT T a 5) (cfT T a 6)
      (cfT T a 7) r
    let t := Real.tanh ((33 + 2 * (n % 16) : ℕ) * (2 ^ (n / 16) / 1024) + val r)
    Fin64 y ∧ |val y - t| ≤ 15 / 2 ^ 52 * t := by
  dsimp only
  have hk := hT n hn
  have hc : ∀ (i : BitVec 32) (k : ℕ), i.toNat = k → k < 8 →
      cfT T a i = ExecFloat.Binary.ofNatBits (T.getD (8 * n + k) 0).toNat := by
    intro i k hi hk
    unfold cfT
    rw [hl, BitVec.toNat_add, ha, hi, Nat.mod_eq_of_lt (by omega : 8 * n + k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega)]
  have hc0 : cfT T a 0 = ExecFloat.Binary.ofNatBits (T.getD (8 * n) 0).toNat := hc 0 0 rfl (by norm_num)
  rw [hc0, hc 1 1 rfl (by norm_num), hc 2 2 rfl (by norm_num),
    hc 3 3 rfl (by norm_num), hc 4 4 rfl (by norm_num), hc 5 5 rfl (by norm_num),
    hc 6 6 rfl (by norm_num), hc 7 7 rfl (by norm_num)]
  obtain ⟨hf, hP⟩ := rowOK_spec hk
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨f0, f1⟩, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩ := hf
  obtain ⟨f0, v0⟩ := finW_spec f0
  obtain ⟨f1, v1⟩ := finW_spec f1
  obtain ⟨f2, v2⟩ := finW_spec f2
  obtain ⟨f3, v3⟩ := finW_spec f3
  obtain ⟨f4, v4⟩ := finW_spec f4
  obtain ⟨f5, v5⟩ := finW_spec f5
  obtain ⟨f6, v6⟩ := finW_spec f6
  obtain ⟨f7, v7⟩ := finW_spec f7
  rw [← v0, ← v1, ← v2, ← v3, ← v4, ← v5, ← v6, ← v7] at hP
  set h : ℝ := 2 ^ (n / 16) / 1024 with hh
  set c : ℝ := (33 + 2 * (n % 16) : ℕ) * h
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh8 : h ≤ 1 / 8 := by
    have : (2 : ℝ) ^ (n / 16) ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hh]; linarith only [this]
  have hTT : Real.tanh (c - h) ≤ Real.tanh (c + val r) :=
    tanh_mono (by have := (abs_le.1 hrh).1; linarith only [this])
  have herr := hP.err (val r) hrh
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩ := hP.one
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hP.sz
  have ms : ∀ (a : ℝ) (k : ℕ) (b : ℝ), |a| * h ^ k ≤ b → |a * val r ^ k| ≤ b := by
    intro a k b hb
    rw [abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hrh k) (abs_nonneg _)).trans hb
  have ms1 := ms _ 1 _ ((pow_one h).symm ▸ s1)
  rw [pow_one] at ms1
  -- `a0` is not small
  have hlow := hP.low
  have hA : 1 / 40 ≤ val (ExecFloat.Binary.ofNatBits (T.getD (8 * n) 0).toNat : Binary64) := by
    have h0 := hP.err 0 (by rw [abs_zero]; exact hh0.le)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h0
    have h1 : Real.tanh (c - h) ≤ Real.tanh c := tanh_mono (by linarith only [hh0])
    have h2 := (abs_le.1 h0).1
    have h3 : Real.tanh (c - h) ≤ 1 := (Real.tanh_lt_one _).le
    have n1 : (116 : ℝ) / 10 / 2 ^ 52 ≤ 1 / 1000 := by norm_num
    have h4 := mul_le_mul_of_nonneg_right n1 (show 0 ≤ Real.tanh (c - h) by linarith only [hlow])
    linarith only [h1, h2, h3, h4, hlow]
  obtain ⟨yf, ye⟩ := d_real m hr f0 f1 f2 f3 f4 f5 f6 f7 (hrh.trans hh8) hA o0 o1 o2 o3 o4 o5 o6 o7 ms1
    (ms _ 2 _ s2) (ms _ 3 _ s3) (ms _ 4 _ s4) (ms _ 5 _ s5) (ms _ 6 _ s6) (ms _ 7 _ s7)
  refine ⟨yf, ?_⟩
  set y := val (est8F m _ _ _ _ _ _ _ _ r)
  have h1 := abs_add_le (y - _) (_ - Real.tanh (c + val r)) |>.trans (add_le_add ye herr)
  rw [sub_add_sub_cancel] at h1
  refine h1.trans ?_
  have h2 := hP.a0T
  linarith only [h2, hTT, hlow]


/-! ## The reduction -/

/-- The words of the row and the centre, by the fields of the magnitude's word `(122 + e)·2^23 + F`. -/
private theorem words {ax : BitVec 32} {W : ℕ} (hW : ax.toNat = W) (h1 : 0x3d000000 ≤ W)
    (h2 : W < 0x41000000) : (rowW ax).toNat = 8 * ((W - 0x3d000000) / 2 ^ 19) ∧
      (midW ax).toNat = W / 2 ^ 19 * 2 ^ 19 + 2 ^ 18 := by
  constructor
  · unfold rowW
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_sub, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, hW]
    have : (0x3d000000#32).toNat = 0x3d000000 := rfl
    rw [this]
    omega
  · have e : ax &&& 0xfff80000#32 = ax >>> 19 <<< 19 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      interval_cases i <;> simp
    unfold midW
    rw [e, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, hW]
    have : (0x40000#32).toNat = 2 ^ 18 := rfl
    rw [this]
    omega

/-- **The exact reduction**: `|x| - c` with `|r| ≤ h`, for the word `W` of `|x|`. -/
private theorem cellR_spec (m : Mode) {x : Binary32} {W n : ℕ}
    (hW : ExecFloat.Binary.toNatBits x % 2 ^ 31 = W) (h1 : 0x3d000000 ≤ W) (h2 : W < 0x41000000)
    (hn : n = (W - 0x3d000000) / 2 ^ 19) (hx : F32.Fin32 x) :
    F32.Fin32 (cellR m (axW x)) ∧ |F32.val (cellR m (axW x))| ≤ 2 ^ (n / 16) / 1024 ∧
      ((33 + 2 * (n % 16) : ℕ) : ℝ) * (2 ^ (n / 16) / 1024) + F32.val (cellR m (axW x)) =
        |F32.val x| := by
  have hax : (axW x).toNat = W := (F32.ax_toNat x).trans hW
  obtain ⟨-, hm⟩ := words hax h1 h2
  have ha : (ExecFloat.Binary.ofNatBits (axW x).toNat : Binary32) = ExecFloat.Binary.abs x := by
    rw [hax, ← hW, ← F32.toNatBits_abs32, ExecFloat.Binary.ofNatBits_toNatBits]
  -- the fields
  obtain ⟨F, hF, hWF⟩ : ∃ F, F < 2 ^ 23 ∧ W = (122 + n / 16) * 2 ^ 23 + F :=
    ⟨W % 2 ^ 23, Nat.mod_lt _ (by norm_num), by omega⟩
  have hFn : F / 2 ^ 19 = n % 16 := by omega
  have hmid : W / 2 ^ 19 * 2 ^ 19 + 2 ^ 18 = (122 + n / 16) * 2 ^ 23 + (n % 16 * 2 ^ 19 + 2 ^ 18) := by
    omega
  have v1 := F32.val32_ofNatBits_normal false (122 + n / 16) F (by omega) (by omega) hF
  have v2 := F32.val32_ofNatBits_normal false (122 + n / 16) (n % 16 * 2 ^ 19 + 2 ^ 18) (by omega)
    (by omega) (by omega)
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add, one_mul] at v1 v2
  rw [← hWF, ← hax, ha] at v1
  rw [← hmid, ← hm] at v2
  have hvx := F32.val_abs hx
  have hp : (2 : ℝ) ^ (((122 + n / 16 : ℕ) : ℤ) - 150) = 2 ^ (n / 16) / 1024 * (1 / 2 ^ 18) := by
    rw [show ((122 + n / 16 : ℕ) : ℤ) - 150 = ((n / 16 : ℕ) : ℤ) + (-28 : ℤ) by push_cast; ring,
      zpow_add₀ (by norm_num), zpow_natCast]
    norm_num
    ring
  set E : ℝ := (2 : ℝ) ^ (((122 + n / 16 : ℕ) : ℤ) - 150) with hE
  have hE0 : 0 < E := by rw [hE]; positivity
  have hE1 : E ≤ 1 := by rw [hE]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  -- the difference, an integer multiple of `E`
  obtain ⟨d, hd, hdF⟩ : ∃ d : ℤ, |d| ≤ 2 ^ 18 ∧ (F : ℤ) = ((n % 16 : ℕ) : ℤ) * 2 ^ 19 + 2 ^ 18 + d :=
    ⟨(F : ℤ) - (((n % 16 : ℕ) : ℤ) * 2 ^ 19 + 2 ^ 18), by rw [abs_le]; constructor <;> omega, by ring⟩
  have hdR : (F : ℝ) = ((n % 16 : ℕ) : ℝ) * 2 ^ 19 + 2 ^ 18 + d := by
    have := congrArg (Int.cast (R := ℝ)) hdF
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at this
    rw [this]; norm_num
  have e : F32.val (ExecFloat.Binary.abs x) - F32.val (ExecFloat.Binary.ofNatBits (midW (axW x)).toNat :
      Binary32) = d * E := by
    rw [v1.2, v2.2]; push_cast; rw [hdR]; ring
  have hda : |(d : ℝ)| ≤ 2 ^ 18 := by rw [← Int.cast_abs]; exact_mod_cast hd
  have hdE : |(d : ℝ) * E| ≤ 2 ^ (n / 16) / 1024 := by
    rw [abs_mul, abs_of_pos hE0]
    have h3 := mul_le_mul_of_nonneg_right hda hE0.le
    refine h3.trans (le_of_eq ?_)
    rw [hp]; field_simp
  obtain ⟨rf, rv⟩ := subM32_spec m v1.1 v2.1 (by
    rw [e, abs_mul, abs_of_pos hE0]
    calc |(d : ℝ)| * E ≤ 2 ^ 18 * 1 := mul_le_mul hda hE1 hE0.le (by norm_num)
      _ ≤ 2 ^ (127 : ℤ) := by norm_num)
  rw [e, roundM32_of_onGrid m (F32.onGrid_of_int _ _ (by
    have := abs_le.1 hd
    rw [abs_lt]; constructor <;> omega) (by omega)), ← ha] at rv
  rw [← ha] at rf
  have rv' : F32.val (cellR m (axW x)) = d * E := rv
  refine ⟨rf, by rw [rv']; exact hdE, ?_⟩
  rw [rv', ← hvx, v1.2, hp]
  push_cast
  rw [hdR]
  ring

/-- **The kernel on the cells.** -/
theorem cellF_spec (m : Mode) {T : List (BitVec 64)} (hT : ∀ n < 128, rowAt T n) (hl : T.length = 1024)
    {x : Binary32} (hx : F32.Fin32 x) (h1 : 0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41000000) :
    Fin64 (cellF T m x) ∧ |val (cellF T m x) - Real.tanh (F32.val x)| ≤
      15 / 2 ^ 52 * |Real.tanh (F32.val x)| := by
  obtain ⟨W, hW⟩ : ∃ W, ExecFloat.Binary.toNatBits x % 2 ^ 31 = W := ⟨_, rfl⟩
  rw [hW] at h1 h2
  have hax : (axW x).toNat = W := (F32.ax_toNat x).trans hW
  obtain ⟨rf, rb, rv⟩ := cellR_spec m hW h1 h2 rfl hx
  obtain ⟨rf', rv'⟩ := extM_spec m rf
  rw [← rv'] at rb rv
  obtain ⟨yf, ye⟩ := est8_spec m hT hl (words hax h1 h2).1 (by omega) rf' rb
  rw [rv] at ye
  obtain ⟨xf, xv⟩ := extM_spec m hx
  unfold cellF
  dsimp only
  generalize est8F m _ _ _ _ _ _ _ _ _ = y at yf ye
  obtain ⟨sp, sn, -, -⟩ := F64.val_word_sign _ xf
  rw [sp64_sgn, xv] at *
  have ht0 : 0 ≤ Real.tanh |F32.val x| := by
    have := tanh_mono (abs_nonneg (F32.val x)); rwa [Real.tanh_zero] at this
  split_ifs with hs
  · have h0 := sp hs
    rw [abs_of_nonneg h0] at ye ht0
    rw [abs_of_nonneg ht0]
    exact ⟨yf, ye⟩
  · have h0 := sn (by omega)
    rw [abs_of_nonpos h0, Real.tanh_neg] at ye ht0
    refine ⟨neg_fin yf, ?_⟩
    rw [val_neg yf, abs_of_nonpos (a := Real.tanh (F32.val x)) (by linarith only [ht0]),
      show -val y - Real.tanh (F32.val x) = -(val y - -Real.tanh (F32.val x)) by ring, abs_neg _]
    exact ye

end Mathri.Sinh.Tanh
