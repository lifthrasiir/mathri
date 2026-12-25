/-
The kernel of the fast paths of the binary64 powers (`Mathri.Pow.F64.Fs`), for any reduction: from a
`y` and a pair `(r, s0, ll)` that stands for a real `L` (`InL`), `2^X = T·(1 + q)·(1 + ε)` for an `X`
next to `y·L`, wherever the range test `fsRangeW` on `th` and `tl` passes.

* `fk_parts`: the scaled table entry `T`, `Tt`, and `rr`, what `fsq_spec` asks for;
* `fk_spec`: with `q = fsq rr tl Tt`, `ε` at most `7.8·2^-53·|tl| + 1.5·2^-62`;
* `fk0_spec`: with `q = fsq0 rr tl Tt`, one operation less, `ε` at most `2^-55` (for `p0`).
-/
module

public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Pow.F64.CR.FastLog
public import Mathri.Pow.F64.CR.DdTable
public import Mathri.Exp2.F64.P0.Table
import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.CR.FastMul
import Mathri.Pow.F64.CR.FastExp
import Mathri.Exp2.F64.P1.Spec
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (tabW p0TabOK p0Tab_spec wP1)
open Mathri.Pow.F64.Dd (ddTabOK ddExpOK ddExp_spec tabAt_ofNat)

set_option exponentiation.threshold 2000

/-! ## The table -/

private theorem fsExp_get {E : List (BitVec 64)} {j : ℕ} (hj : j < 256) :
    (fsExp E).length = 512 ∧ (fsExp E).getD (2 * j) 0 = E.getD (2 * j) 0 - (BitVec.ofNat 64 j <<< 44) ∧
      (fsExp E).getD (2 * j + 1) 0 = E.getD (2 * j + 1) 0 := by
  have g : ∀ i < 512, (fsExp E).getD i 0 =
      if i % 2 = 0 then E.getD i 0 - (BitVec.ofNat 64 (i / 2) <<< 44) else E.getD i 0 := by
    intro i hi
    unfold fsExp
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  refine ⟨by unfold fsExp; rw [List.length_map, List.length_range], ?_, ?_⟩
  · rw [g _ (by omega), ite_eq_left (by omega), show 2 * j / 2 = j by omega]
  · rw [g _ (by omega), ite_eq_right (by omega)]

/-- The shift moves the exponent and undoes the index. -/
private theorem shift_word {b j : ℕ} {n k : ℤ} (hj : j < 256) (hb : b < 2 ^ 64)
    (h : (b : ℤ) % 4503599627370496 = 2251799813685248 + n) (hn : n = 256 * k + j) :
    (BitVec.ofNat 64 b <<< 44) - (BitVec.ofNat 64 j <<< 44) = BitVec.ofInt 64 (k * 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq, BitVec.toNat_ofInt, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  push_cast
  omega

private theorem swap {a c d : BitVec 64} (w : BitVec 64) (h : a - c = d) : a + (w - c) = w + d := by
  subst h; simp only [BitVec.sub_eq_add_neg]; ac_rfl

set_option maxRecDepth 8000 in
/-- `T` and `Tt`: `T = h·2^k` and `h·(1 + Tt) ≈ 2^(j/256)` for `n = 256·k + j`. -/
theorem fsT_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {v : Binary64} {n : ℤ} (hn : |n| ≤ 261376)
    (hb : (ExecFloat.Binary.toNatBits v : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    Fin64 (fsT (fsExp E) v) ∧ Fin64 (fsTt (fsExp E) v) ∧ 0 < val (fsT (fsExp E) v) ∧
      val (fsT (fsExp E) v) ≤ 2 ^ (1022 : ℤ) ∧ |val (fsTt (fsExp E) v)| ≤ 1 / 2 ^ 53 ∧
      |val (fsT (fsExp E) v) * (1 + val (fsTt (fsExp E) v)) - (2 : ℝ) ^ ((n : ℝ) / 256)| ≤
        val (fsT (fsExp E) v) / 2 ^ 89 := by
  have hb64 := toNatBits_lt64 v
  unfold fsT fsTt
  simp only
  generalize ExecFloat.Binary.toNatBits v = b at *
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  obtain ⟨k, j, hj, hnk⟩ : ∃ (k : ℤ) (j : ℕ), j < 256 ∧ n = 256 * k + j :=
    ⟨n / 256, (n % 256).toNat, by omega, by omega⟩
  obtain ⟨hl, g1, g2⟩ := fsExp_get (E := E) hj
  have hi : (BitVec.ofNat 64 b &&& 255#64) <<< 1 = BitVec.ofNat 64 (2 * j) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64,
      show (255#64).toNat = 2 ^ 8 - 1 from rfl, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftLeft_eq]
    omega
  have hi2 : ((BitVec.ofNat 64 (2 * j)).setWidth 32).toNat % (fsExp E).length = 2 * j := by
    rw [hl, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [hi, ← BitVec.ofNat_add, tabAt_ofNat hl (by omega) (by norm_num), hi2, g1,
    show tabW (fsExp E) (2 * j + 1) = tabW E (2 * j + 1) by unfold tabW; rw [g2]]
  obtain ⟨f1, f2, b1, b2, b3, -, -⟩ := (p0Tab_spec hE).2 j hj
  have b4 := ddExp_spec hE' hj
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tabW E (2 * j))) = E.getD (2 * j) 0 := by
    unfold tabW
    rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [swap _ (shift_word hj hb64 hb hnk), ← hw]
  generalize tabW E (2 * j) = H at *
  generalize tabW E (2 * j + 1) = Tt at *
  have gk := two_zpow_pos k
  have k1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have k2 : (2 : ℝ) ^ k ≤ 2 ^ (1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have up : val H * 2 ^ k ≤ 2 ^ (1022 : ℤ) := by
    refine (mul_le_mul (b2.trans (by norm_num : _ ≤ (2 : ℝ))) k2 gk.le (by norm_num)).trans (le_of_eq ?_)
    rw [show (1022 : ℤ) = 1 + 1021 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  obtain ⟨s1, s2⟩ := scale_word f1 k (le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) b1)
    (k1.trans (le_mul_of_one_le_left gk.le b1))
    (up.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨s1, f2, ?_, by rw [s2]; exact up, b3, ?_⟩
  · rw [s2]; exact mul_pos (by linarith only [b1]) gk
  · have e : (2 : ℝ) ^ ((n : ℝ) / 256) = (2 : ℝ) ^ ((j : ℝ) / 256) * 2 ^ k := by
      rw [← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add, hnk]
      congr 1; push_cast; ring
    rw [s2, e, show val H * 2 ^ k * (1 + val Tt) - (2 : ℝ) ^ ((j : ℝ) / 256) * 2 ^ k =
      (val H * (1 + val Tt) - (2 : ℝ) ^ ((j : ℝ) / 256)) * 2 ^ k by ring, abs_mul, abs_of_pos gk,
      mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right (b4.trans ?_) gk.le
    have := mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 b3).2] : 1 + val Tt ≤ 2)
      (by linarith only [b1] : 0 ≤ val H)
    linarith only [this]

/-! ## The range -/

/-- `|th| < a` and `|tl| < b`, on words. Tested before the exponential: elsewhere the word of `T` may
be that of an infinity or a NaN, and its operations would raise flags. -/
def fsRangeW (a b : BitVec 64) (th tl : Binary64) : Bool :=
  decide (((if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th) &&& 0x7fffffffffffffff#64).toNat <
        a.toNat) then 0#64 else 1#64) |||
      (if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits tl) &&& 0x7fffffffffffffff#64).toNat <
        b.toNat) then 0#64 else 1#64)) = 0#64)


theorem or_zero {a b : BitVec 64} (h : (a ||| b) = 0#64) : a = 0#64 ∧ b = 0#64 := by
  constructor <;> (ext i; have hi := congrArg (fun v => v[i]) h; simp only [BitVec.getElem_or,
    BitVec.getElem_zero, Bool.or_eq_false_iff] at hi; simp [hi])

theorem ite_zero {p : Prop} [Decidable p] (h : (if decide p then 0#64 else 1#64) = 0#64) : p := by
  by_contra hc
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hc)] at h
  exact absurd h (by decide)

/-- A word test on `|x|`. -/
theorem fs_lt {x : Binary64} {a : BitVec 64} (ha0 : 2 ^ 52 ≤ a.toNat) (ha : a.toNat < 0x7ff0000000000000)
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < a.toNat) :
    Fin64 x ∧ |val x| < wordAbs a.toNat := by
  rw [word64_abs_toNat] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  exact ⟨hf, (word_cmp hf (c := a.toNat) (by omega)).1 h⟩

theorem fsRangeW_spec {a b : BitVec 64} {th tl : Binary64} (ha0 : 2 ^ 52 ≤ a.toNat)
    (ha : a.toNat < 0x7ff0000000000000) (hb0 : 2 ^ 52 ≤ b.toNat) (hb : b.toNat < 0x7ff0000000000000) (h : fsRangeW a b th tl = true) :
    (Fin64 th ∧ |val th| < wordAbs a.toNat) ∧ Fin64 tl ∧ |val tl| < wordAbs b.toNat := by
  obtain ⟨h1, h2⟩ := or_zero (of_decide_eq_true h)
  exact ⟨fs_lt ha0 ha (ite_zero h1), fs_lt hb0 hb (ite_zero h2)⟩

/-! ## The kernel -/

/-- What the exponential of the kernel gives, for `2^X`. -/
structure Ker (X κ : ℝ) (T q : Binary64) : Prop where
  fT : Fin64 T
  fq : Fin64 q
  t0 : 0 < val T
  t1 : val T ≤ 2 ^ (1022 : ℤ)
  q1 : |val q| ≤ 15 / 10000
  hV : |(2 : ℝ) ^ X - val T * (1 + val q)| ≤ val T * κ

theorem fk_parts {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {y r s0 ll : Binary64} {L X : ℝ} (H : InL L r s0 ll) (fy : Fin64 y) (y1 : 1 / 2 ^ 70 ≤ |val y|)
    (y2 : |val y| ≤ 2 ^ 64) (hX : |X - val y * L| ≤ 1 / 2 ^ 90)
    (a1 : |val (y * fsSh r s0)| < 1012) (a2 : |val (fsTl y (fsSh r s0) (fsLo r s0 ll))| < 1 / 64)
    (fP : Fin64 (y * fsSh r s0)) :
    let v := fsV y (fsM r s0)
    let T := fsT (fsExp E) v
    let Tt := fsTt (fsExp E) v
    let rr := y * fsSh r s0 - (v - d64 Exp2.wSH44)
    let tl := fsTl y (fsSh r s0) (fsLo r s0 ll)
    ∃ N : ℝ, Fin64 rr ∧ Fin64 tl ∧ Fin64 Tt ∧ |val Tt| ≤ 1 / 2 ^ 53 ∧ Fin64 T ∧ 0 < val T ∧
      val T ≤ 2 ^ (1022 : ℤ) ∧
      |val rr - (val (y * fsSh r s0) - N)| ≤
        1 / 9007199254740992 * |val (y * fsSh r s0) - N| + 1 / 2 ^ 200 ∧
      |val (y * fsSh r s0) - N + val tl| ≤ 1 / 501 ∧
      |X - N - (val (y * fsSh r s0) - N + val tl)| ≤ 605 / 100 / 2 ^ 53 * |val tl| + 1 / 2 ^ 68 ∧
      ∀ q κ : ℝ, |q - ((1 + val Tt) * (2 : ℝ) ^ (X - N) - 1)| ≤ κ →
        |(2 : ℝ) ^ X - val T * (1 + q)| ≤ val T * (κ + 1 / 2 ^ 88) := by
  intro v T Tt rr tl
  obtain ⟨g1, g2, g3, s1, s2, l1, l2, l3, l4⟩ := fsLog_spec H
  obtain ⟨ft, fv, m1, n, c1, c2, c3, c4⟩ :=
    fsMul_spec fy g1 g2 g3 y1 y2 s1 s2 l1 l2 l3 l4 hX a1 a2
  obtain ⟨fT, fTt, t0, t1, t2, t3⟩ := fsT_spec hE hE' c1 c4
  obtain ⟨fS, vS⟩ := wSH_spec
  have hnr : |(n : ℝ)| ≤ 261376 := by rw [← Int.cast_abs]; exact_mod_cast c1
  have hn1 : |(n : ℝ) / 256| ≤ 1021 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)]; linarith only [hnr]
  have e1 : val v - val (d64 Exp2.wSH44) = n / 256 := by rw [c2, vS]; ring
  have f1 := sub_fin fv fS (by rw [e1]; exact hn1.trans (by norm_num))
  have v1 : val (v - d64 Exp2.wSH44) = n / 256 := by
    rw [sub_exact f1 ?_, e1]
    rw [e1]
    have := onGrid_of_int n (-8) (c1.trans_lt (by norm_num)) (by norm_num)
    rwa [show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num, mul_one_div] at this
  obtain ⟨fr, er, -⟩ := rn_sub (B := 1021) fP f1 a1.le (by rw [v1]; exact hn1) (by norm_num)
  have er := weaken_η er
  rw [v1] at er
  refine ⟨n / 256, fr, ft, fTt, t2, fT, t0, t1, er, c3, ?_, fun q κ q2 => ?_⟩
  · rw [abs_sub_comm, show val (y * fsSh r s0) - n / 256 + val tl - (X - n / 256) =
      val (y * fsSh r s0) + val tl - X by ring]
    exact m1
  have eX : (2 : ℝ) ^ X = (2 : ℝ) ^ ((n : ℝ) / 256) * (2 : ℝ) ^ (X - n / 256) := by
    rw [← Mathri.Real.two_rpow_add, add_sub_cancel]
  have p0 := Mathri.Real.two_rpow_pos (X - n / 256)
  have hp : (2 : ℝ) ^ (X - n / 256) ≤ 2 := by
    have b := abs_sub (val (y * fsSh r s0) - n / 256 + val tl) (val (y * fsSh r s0) + val tl - X)
    rw [show val (y * fsSh r s0) - n / 256 + val tl - (val (y * fsSh r s0) + val tl - X) =
      X - n / 256 by ring] at b
    have := Mathri.Real.two_rpow_le (x := X - n / 256) (y := 1)
      (le_trans (le_abs_self _) (by linarith only [b, c3, m1, a2]))
    rwa [Real.rpow_one] at this
  have p1 : |(2 : ℝ) ^ (X - n / 256)| ≤ (2 : ℝ) ^ (X - n / 256) := (abs_of_pos p0).le
  have a := pm t3 p1
  have b := mul_le_mul_of_nonneg_left hp (div_nonneg t0.le (by positivity : (0 : ℝ) ≤ 2 ^ 89))
  have p2 : |val T| ≤ val T := (abs_of_pos t0).le
  have c := pm p2 q2
  have d := abs_add_le ((val T * (1 + val Tt) - (2 : ℝ) ^ ((n : ℝ) / 256)) * (2 : ℝ) ^ (X - n / 256))
    (val T * (q - ((1 + val Tt) * (2 : ℝ) ^ (X - n / 256) - 1)))
  rw [show (val T * (1 + val Tt) - (2 : ℝ) ^ ((n : ℝ) / 256)) * (2 : ℝ) ^ (X - n / 256) +
    val T * (q - ((1 + val Tt) * (2 : ℝ) ^ (X - n / 256) - 1)) = -((2 : ℝ) ^ X - val T * (1 + q)) by
    rw [eX]; ring, abs_neg] at d
  linarith only [a, b, c, d]

/-- `|X|` from the range test. -/
theorem fk_X {y r s0 ll : Binary64} {L X : ℝ} (H : InL L r s0 ll) (fy : Fin64 y)
    (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2 ^ 64) (hX : |X - val y * L| ≤ 1 / 2 ^ 90)
    (a1 : |val (y * fsSh r s0)| < 1012) (a2 : |val (fsTl y (fsSh r s0) (fsLo r s0 ll))| < 1 / 64) :
    |X| ≤ |val (y * fsSh r s0)| + 1 / 32 := by
  obtain ⟨g1, g2, g3, s1, s2, l1, l2, l3, l4⟩ := fsLog_spec H
  obtain ⟨-, -, m1, -⟩ := fsMul_spec fy g1 g2 g3 y1 y2 s1 s2 l1 l2 l3 l4 hX a1 a2
  have b := abs_sub (val (y * fsSh r s0) + val (fsTl y (fsSh r s0) (fsLo r s0 ll)))
    (val (y * fsSh r s0) + val (fsTl y (fsSh r s0) (fsLo r s0 ll)) - X)
  rw [sub_sub_cancel] at b
  linarith only [b, abs_add_le (val (y * fsSh r s0)) (val (fsTl y (fsSh r s0) (fsLo r s0 ll))), a2, m1]

/-- **The kernel.** -/
theorem fk_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {y r s0 ll : Binary64} {L X : ℝ} (H : InL L r s0 ll) (fy : Fin64 y) (y1 : 1 / 2 ^ 70 ≤ |val y|)
    (y2 : |val y| ≤ 2 ^ 64) (hX : |X - val y * L| ≤ 1 / 2 ^ 90) (fP : Fin64 (y * fsSh r s0))
    (a1 : |val (y * fsSh r s0)| < 1012) (a2 : |val (fsTl y (fsSh r s0) (fsLo r s0 ll))| < 1 / 64) :
    Ker X (78 / 10 / 2 ^ 53 * |val (fsTl y (fsSh r s0) (fsLo r s0 ll))| + 149 / 100 / 2 ^ 62 + 1 / 2 ^ 88)
      (fsT (fsExp E) (fsV y (fsM r s0)))
      (fsq (y * fsSh r s0 - (fsV y (fsM r s0) - d64 Exp2.wSH44)) (fsTl y (fsSh r s0) (fsLo r s0 ll))
        (fsTt (fsExp E) (fsV y (fsM r s0)))) := by
  obtain ⟨N, fr, ft, fTt, t2, fT, t0, t1, er, c3, hts, hq⟩ := fk_parts hE hE' H fy y1 y2 hX a1 a2 fP
  obtain ⟨fq, q1, q2⟩ := fsq_spec fr ft fTt er c3 a2.le t2 hts
  exact ⟨fT, fq, t0, t1, q1, hq _ _ q2⟩

/-- **The kernel, with the shorter `fsq0`.** -/
theorem fk0_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {y r s0 ll : Binary64} {L X : ℝ} (H : InL L r s0 ll) (fy : Fin64 y) (y1 : 1 / 2 ^ 70 ≤ |val y|)
    (y2 : |val y| ≤ 2 ^ 64) (hX : |X - val y * L| ≤ 1 / 2 ^ 90) (fP : Fin64 (y * fsSh r s0))
    (a1 : |val (y * fsSh r s0)| < 1012) (a2 : |val (fsTl y (fsSh r s0) (fsLo r s0 ll))| < 1 / 64) :
    Ker X (1 / 2 ^ 55) (fsT (fsExp E) (fsV y (fsM r s0)))
      (fsq0 (y * fsSh r s0 - (fsV y (fsM r s0) - d64 Exp2.wSH44)) (fsTl y (fsSh r s0) (fsLo r s0 ll))
        (fsTt (fsExp E) (fsV y (fsM r s0)))) := by
  obtain ⟨N, fr, ft, fTt, t2, fT, t0, t1, er, c3, hts, hq⟩ := fk_parts hE hE' H fy y1 y2 hX a1 a2 fP
  obtain ⟨fq, q1, q2⟩ := fsq0_spec fr ft fTt er c3 a2.le t2 hts
  refine ⟨fT, fq, t0, t1, q1, (hq _ _ q2).trans (mul_le_mul_of_nonneg_left ?_ t0.le)⟩
  linarith only [a2]

/-- `T` below the top of the range. -/
theorem Ker.top {X κ : ℝ} {T q : Binary64} (K : Ker X κ T q) (hκ : κ ≤ 1 / 8) (hX : |X| ≤ 1000 + 1 / 32) :
    val T ≤ 2 ^ (1001 : ℤ) := by
  have p2 := Mathri.Real.two_rpow_le ((abs_le.1 hX).2.trans (by norm_num : (1000 : ℝ) + 1 / 32 ≤ 1000 + 1 / 2))
  rw [Mathri.Real.two_rpow_add, show (1000 : ℝ) = ((1000 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int] at p2
  have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  have h3 := mul_le_mul_of_nonneg_left h2 (two_zpow_pos 1000).le
  have h := K.hV.trans (mul_le_mul_of_nonneg_left hκ K.t0.le)
  have t0 := K.t0
  have hq := mul_le_mul_of_nonneg_left K.q1 t0.le
  rw [← abs_of_pos t0, ← abs_mul, abs_of_pos t0] at hq
  have h1 := (abs_le.1 h).1
  have q1 := (abs_le.1 hq).1
  rw [show (1001 : ℤ) = 1 + 1000 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  generalize (2 : ℝ) ^ (1000 : ℤ) = A at *
  linarith only [h1, q1, p2, h3, t0]

/-- `T` away from the ends of the range. -/
theorem Ker.mid {X κ : ℝ} {T q : Binary64} (K : Ker X κ T q) (hκ : κ ≤ 1 / 8) (hX : |X| ≤ 897) :
    (2 : ℝ) ^ (-900 : ℤ) ≤ val T ∧ val T ≤ 2 ^ (1001 : ℤ) := by
  obtain ⟨x1, x2⟩ := abs_le.1 hX
  have p1 := Mathri.Real.two_rpow_le x1
  have p2 := Mathri.Real.two_rpow_le x2
  rw [show (-897 : ℝ) = ((-897 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int] at p1
  rw [show (897 : ℝ) = ((897 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int] at p2
  have h := K.hV.trans (mul_le_mul_of_nonneg_left hκ K.t0.le)
  have t0 := K.t0
  have hq := mul_le_mul_of_nonneg_left K.q1 t0.le
  rw [← abs_of_pos t0, ← abs_mul, abs_of_pos t0] at hq
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have e1 : (2 : ℝ) ^ (-897 : ℤ) = 8 * 2 ^ (-900 : ℤ) := by
    rw [show (-897 : ℤ) = 3 + -900 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have e2 : (2 : ℝ) ^ (1001 : ℤ) = 2 ^ (104 : ℤ) * 2 ^ (897 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have e3 := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 2 ^ (104 : ℤ)) (two_zpow_pos 897).le
  constructor
  · linarith only [h2, q2, p1, e1, t0]
  · rw [e2]; linarith only [h1, q1, p2, e3, t0]

end Mathri.Pow.F64.Fs
