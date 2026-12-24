/-
**The fast path of `pow_cr` as a `Mathri.Pow.F64.Stage`**, which `Mathri.Pow.F64.CR.LnInst` puts in
front of the double-double stage. Where the flag of `Mathri.Pow.F64.Fs.fsRun` is `0`, `T + T·(q - e)`
and `T + T·(q + e)` lie on both sides of `x^y` and have the same rounding, which is then that of `x^y`,
and of `T + T·q` between them (`fsRun_spec`).
-/
module

public import Mathri.Pow.F64.CR.Stage
public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Pow.F64.CR.DdTable
public import Mathri.Exp2.F64.P0.Table
import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.CR.DdStage
import Mathri.Pow.F64.CR.FastLog
import Mathri.Pow.F64.CR.FastMul
import Mathri.Pow.F64.CR.FastExp
import Mathri.Pow.F64.Core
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
open Mathri.Exp2 (tabW p0TabOK p0Tab_spec p1_cond)
open Mathri.Pow.F64.Dd (ddTabOK ddExpOK ddExp_spec ddIn_spec ddIn tabAt_ofNat rpow_lt_ovf)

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
private theorem T_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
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

/-! ## The test -/

private theorem fse_spec {tl : Binary64} (ft : Fin64 tl) (ht : |val tl| < 1 / 64) :
    Fin64 (fse tl) ∧ 8 / 2 ^ 53 * |val tl| * (1 - 1 / 2 ^ 50) + 2 / 2 ^ 62 * (1 - 1 / 2 ^ 50) ≤ val (fse tl) ∧
      val (fse tl) ≤ 1 / 2 ^ 55 := by
  have h1 : Fin64 (d64 wW1) ∧ val (d64 wW1) = 1 / 2 ^ 50 := by
    have := of_decodes (w := wW1) (q := 1 / 2 ^ 50) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have h2 : Fin64 (d64 wW2) ∧ val (d64 wW2) = 1 / 2 ^ 61 := by
    have := of_decodes (w := wW2) (q := 1 / 2 ^ 61) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have t0 := abs_nonneg (val tl)
  obtain ⟨f, e, -⟩ := rn_fma (abs_fin ft) h1.1 h2.1 (A := 1) (B := 1) (C := 1)
    (by rw [val_abs ft, abs_abs]; linarith only [ht])
    (by rw [h1.2, abs_of_pos (by positivity)]; norm_num)
    (by rw [h2.2, abs_of_pos (by positivity)]; norm_num) (by norm_num)
  have e := weaken_η e
  rw [val_abs ft, h1.2, h2.2, abs_of_nonneg (show 0 ≤ |val tl| * (1 / 2 ^ 50) + 1 / 2 ^ 61 by positivity)] at e
  exact ⟨f, by unfold fse; linarith only [(abs_le.1 e).1, t0], by unfold fse; linarith only [(abs_le.1 e).2, ht]⟩

/-- `T + T·s`, rounded. -/
private theorem end_val {T s : Binary64} (fT : Fin64 T) (fs : Fin64 s) (t0 : 0 < val T)
    (t1 : val T ≤ 2 ^ (1022 : ℤ)) (hs : |val s| ≤ 1 / 2) :
    Fin64 (ExecFloat.Binary.fma T s T) ∧
      val (ExecFloat.Binary.fma T s T) = Model.roundAt fmt (val T * val s + val T) := by
  have f := fma_fin fT fs fT (by
    have a := abs_add_le (val T * val s) (val T)
    have b := pm (abs_of_pos t0).le hs
    rw [abs_of_pos t0] at a
    have c : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
      rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    rw [c]; linarith only [a, b, t0, t1])
  exact ⟨f, fma_val f⟩

private theorem test {T q e : Binary64} {V κ : ℝ} (fT : Fin64 T) (fq : Fin64 q) (fe : Fin64 e)
    (t0 : 0 < val T) (t1 : val T ≤ 2 ^ (1022 : ℤ)) (q1 : |val q| ≤ 15 / 10000) (e1 : 0 ≤ val e)
    (e2 : val e ≤ 1 / 2 ^ 55) (hκ : κ + 1 / 2 ^ 63 ≤ val e)
    (hV : |V - val T * (1 + val q)| ≤ val T * κ)
    (heq : ExecFloat.Binary.fma T (q - e) T = ExecFloat.Binary.fma T (q + e) T) :
    Fin64 (ExecFloat.Binary.fma T q T) ∧ val (ExecFloat.Binary.fma T q T) = Model.roundAt fmt V := by
  obtain ⟨a1, a2⟩ := abs_le.1 q1
  have b1 : |val q - val e| ≤ 1 / 2 ^ 9 := by rw [abs_le]; constructor <;> linarith only [a1, a2, e1, e2]
  have b2 : |val q + val e| ≤ 1 / 2 ^ 9 := by rw [abs_le]; constructor <;> linarith only [a1, a2, e1, e2]
  have big : (1 : ℝ) / 2 ^ 9 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have fm := sub_fin fq fe (b1.trans big)
  have fp := add_fin fq fe (b2.trans big)
  have vm := sub_val fm
  have vp := add_val fp
  have rm := abs_le.1 (rn_small b1)
  have rp := abs_le.1 (rn_small b2)
  rw [← vm] at rm; rw [← vp] at rp
  -- `q - e ≤ q ≤ q + e` after rounding
  have m1 : val (q - e) ≤ val q := by
    have := Model.roundAt_mono fmt (by linarith only [e1] : val q - val e ≤ val q)
    rwa [← vm, roundAt_of_onGrid (onGrid_val fq)] at this
  have m2 : val q ≤ val (q + e) := by
    have := Model.roundAt_mono fmt (by linarith only [e1] : val q ≤ val q + val e)
    rwa [← vp, roundAt_of_onGrid (onGrid_val fq)] at this
  obtain ⟨f0, v0⟩ := end_val fT fq t0 t1 (q1.trans (by norm_num))
  obtain ⟨f1, v1⟩ := end_val fT fm t0 t1 (abs_le.2 ⟨by linarith only [rm.1, a1, e2], by linarith only [m1, a2]⟩)
  obtain ⟨f2, v2⟩ := end_val fT fp t0 t1 (abs_le.2 ⟨by linarith only [m2, a1], by linarith only [rp.2, a2, e2]⟩)
  have w1 := mul_le_mul_of_nonneg_left m1 t0.le
  have w2 := mul_le_mul_of_nonneg_left m2 t0.le
  have w3 := mul_le_mul_of_nonneg_left (by linarith only [rm.2, hκ] : val (q - e) ≤ val q - κ) t0.le
  have w4 := mul_le_mul_of_nonneg_left (by linarith only [rp.1, hκ] : val q + κ ≤ val (q + e)) t0.le
  obtain ⟨h1, h2⟩ := abs_le.1 hV
  have x1 := Model.roundAt_mono fmt (by linarith only [w3, h1] : val T * val (q - e) + val T ≤ V)
  have x2 := Model.roundAt_mono fmt (by linarith only [w4, h2] : V ≤ val T * val (q + e) + val T)
  have x3 := Model.roundAt_mono fmt (by linarith only [w1] : val T * val (q - e) + val T ≤ val T * val q + val T)
  have x4 := Model.roundAt_mono fmt (by linarith only [w2] : val T * val q + val T ≤ val T * val (q + e) + val T)
  rw [← v1, heq, v2] at x1 x3
  exact ⟨f0, by rw [v0]; exact (le_antisymm x4 x3).trans (le_antisymm x1 x2)⟩

/-! ## The stage -/

private theorem or_zero {a b : BitVec 64} (h : (a ||| b) = 0#64) : a = 0#64 ∧ b = 0#64 := by
  constructor <;> (ext i; have hi := congrArg (fun v => v[i]) h; simp only [BitVec.getElem_or,
    BitVec.getElem_zero, Bool.or_eq_false_iff] at hi; simp [hi])

private theorem ite_zero {p : Prop} [Decidable p] (h : (if decide p then 0#64 else 1#64) = 0#64) : p := by
  by_contra hc
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hc)] at h
  exact absurd h (by decide)

private theorem small {tl : Binary64} (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits tl) &&&
    0x7fffffffffffffff#64).toNat < (0x3f90000000000000#64).toNat) : Fin64 tl ∧ |val tl| < 1 / 64 := by
  rw [word64_abs_toNat, show (0x3f90000000000000#64).toNat = 0x3f90000000000000 from rfl] at h
  have hw := toNatBits_lt64 tl
  have hf : Fin64 tl := (fin_iff_word64 tl).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x3f90000000000000) (by norm_num)).1 h
  have e : wordAbs 0x3f90000000000000 = 1 / 64 := by unfold wordAbs; norm_num
  rwa [e] at this

/-- **The fast path.** Where the flag is `0`, the value is `RN(2^(y·log2 x))`. -/
theorem fsRun_spec {T E : List (BitVec 64)} (hT : ddTabOK T = true) (hE : p0TabOK E = true)
    (hE' : ddExpOK E = true) {x y : Binary64} (fx : Fin64 x) (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x)
    (hx1 : val x ≠ 1) (fy : Fin64 y) (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2 ^ 64)
    (h : (fsRun T (fsExp E) x y).2 = 0#64) :
    Fin64 (fsRun T (fsExp E) x y).1 ∧
      val (fsRun T (fsExp E) x y).1 = Model.roundAt fmt ((2 : ℝ) ^ (val y * Real.logb 2 (val x))) ∧
      |val y * Real.logb 2 (val x)| ≤ 1013 := by
  have hL : Real.logb 2 (val x) ≠ 0 :=
    Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) (lt_of_lt_of_le (two_zpow_pos _) hx) hx1
  obtain ⟨g1, g2, g3, s1, s2, l1, l2, l3, l4⟩ := fsLog_spec hL (ddIn_spec hT fx hx)
  unfold fsRun at h ⊢
  simp only at h ⊢
  generalize fsSh (ddIn T x).1 (ddIn T x).2.1 = sh at *
  generalize fsLo (ddIn T x).1 (ddIn T x).2.1 (ddIn T x).2.2 = lo at *
  generalize fsM (ddIn T x).1 (ddIn T x).2.1 = m at *
  by_cases hr : fsRange (y * sh) (fsTl y sh lo) = true
  swap
  · rw [ite_eq_right hr] at h; exact absurd h (by decide)
  rw [ite_eq_left hr] at h ⊢
  obtain ⟨h2, h3⟩ := or_zero (of_decide_eq_true hr)
  clear hr
  unfold fsE fsEnd at h ⊢
  simp only at h ⊢
  have h1 := congrArg BitVec.toNat (ite_zero h)
  obtain ⟨-, a1⟩ := p1_cond (ite_zero h2)
  obtain ⟨-, a2⟩ := small (ite_zero h3)
  obtain ⟨ft, fv, m1, n, c1, c2, c3, c4⟩ := fsMul_spec fy g1 g2 g3 y1 y2 s1 s2 l1 l2 l3 l4 a1 a2
  have fP : Fin64 (y * sh) := (p1_cond (ite_zero h2)).1
  generalize fsTl y sh lo = tl at *
  generalize fsV y m = v at *
  generalize y * sh = th at *
  obtain ⟨fT, fTt, t0, t1, t2, t3⟩ := T_spec hE hE' c1 c4
  generalize fsT (fsExp E) v = Tv at *
  generalize fsTt (fsExp E) v = Tt at *
  set X := val y * Real.logb 2 (val x)
  -- `rr`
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
  obtain ⟨fq, q1, q2⟩ := fsq_spec (ts := X - n / 256) fr ft fTt er c3 a2.le t2 (by
    rw [abs_sub_comm, show val th - n / 256 + val tl - (X - n / 256) = val th + val tl - X by ring]
    exact m1)
  generalize fsq (th - (v - d64 Exp2.wSH44)) tl Tt = q at *
  obtain ⟨fe, e2, e3⟩ := fse_spec ft a2
  generalize fse tl = e at *
  have tl0 := abs_nonneg (val tl)
  have hw : ExecFloat.Binary.fma Tv (q - e) Tv = ExecFloat.Binary.fma Tv (q + e) Tv := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
      Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h1
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.fma Tv (q - e) Tv), h1,
      ExecFloat.Binary.ofNatBits_toNatBits]
  clear h h2 h3 h1
  -- `2^X` against `T·(1 + q)`
  have eX : (2 : ℝ) ^ X = (2 : ℝ) ^ ((n : ℝ) / 256) * (2 : ℝ) ^ (X - n / 256) := by
    rw [← Mathri.Real.two_rpow_add, add_sub_cancel]
  have p0 := Mathri.Real.two_rpow_pos (X - n / 256)
  have hp : (2 : ℝ) ^ (X - n / 256) ≤ 2 := by
    have b := abs_sub (val th - n / 256 + val tl) (val th + val tl - X)
    rw [show val th - n / 256 + val tl - (val th + val tl - X) = X - n / 256 by ring] at b
    have := Mathri.Real.two_rpow_le (x := X - n / 256) (y := 1)
      (le_trans (le_abs_self _) (by linarith only [b, c3, m1, a2]))
    rwa [Real.rpow_one] at this
  have hV : |(2 : ℝ) ^ X - val Tv * (1 + val q)| ≤
      val Tv * (72 / 10 / 2 ^ 53 * |val tl| + 148 / 100 / 2 ^ 62 + 1 / 2 ^ 88) := by
    have p1 : |(2 : ℝ) ^ (X - n / 256)| ≤ (2 : ℝ) ^ (X - n / 256) := (abs_of_pos p0).le
    have a := pm t3 p1
    have b := mul_le_mul_of_nonneg_left hp (div_nonneg t0.le (by positivity : (0 : ℝ) ≤ 2 ^ 89))
    have p2 : |val Tv| ≤ val Tv := (abs_of_pos t0).le
    have c := pm p2 q2
    have d := abs_add_le ((val Tv * (1 + val Tt) - (2 : ℝ) ^ ((n : ℝ) / 256)) * (2 : ℝ) ^ (X - n / 256))
      (val Tv * (val q - ((1 + val Tt) * (2 : ℝ) ^ (X - n / 256) - 1)))
    rw [show (val Tv * (1 + val Tt) - (2 : ℝ) ^ ((n : ℝ) / 256)) * (2 : ℝ) ^ (X - n / 256) +
      val Tv * (val q - ((1 + val Tt) * (2 : ℝ) ^ (X - n / 256) - 1)) = -((2 : ℝ) ^ X - val Tv * (1 + val q)) by
      rw [eX]; ring, abs_neg] at d
    linarith only [a, b, c, d]
  obtain ⟨r1, r2⟩ := test fT fq fe t0 t1 q1 (le_trans (by positivity) e2) e3
    (by linarith only [e2, tl0, a2]) hV hw
  refine ⟨r1, r2, ?_⟩
  have b := abs_sub (val th + val tl) (val th + val tl - X)
  rw [sub_sub_cancel] at b
  linarith only [b, abs_add_le (val th) (val tl), a1, a2, m1]

/-- **The fast path**, on the table `T` of the logarithm and the table `E` of `exp2_p0`. -/
def stage {T E : List (BitVec 64)} (hT : ddTabOK T = true) (hE : p0TabOK E = true)
    (hE' : ddExpOK E = true) : Stage where
  ir := fsIR T (fsExp E)
  run := fsRun T (fsExp E)
  eval x y ρ := fsIR_eval T (fsExp E) x y ρ
  noFail := rfl
  sound x y fx hx hx1 fy y1 y2 h := by
    have hpow : powR (val x) (val y) = (2 : ℝ) ^ (val y * Real.logb 2 (val x)) :=
      pd_rpow (lt_of_lt_of_le (two_zpow_pos _) hx)
    obtain ⟨f, v, hX⟩ := fsRun_spec hT hE hE' fx hx hx1 fy y1 y2 h
    rw [hpow]
    exact ⟨rpow_lt_ovf hX, f, v⟩

end Mathri.Pow.F64.Fs
