/-
The exponential of the fast path of `powf_cr`: where the word of `v = t + 3·2^44` lies between those
of `3·2^44 - 125` and `3·2^44 + 127`, `Mathri.Pow.F32.Fast.fkE` is within `0.67·2^-40` of `2^t`,
relatively, and between `2^-126` and `2^127` (`fkE_spec`).
-/
module

public import Mathri.Pow.F32.CR.Fma.FastFn
public import Mathri.Exp2.F64.P0.Table
import Mathri.Pow.F32.CR.Fma.FastPoly
import Mathri.Pow.F64.CR.DdSL
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (tabW p0TabOK p0Tab_spec)

set_option exponentiation.threshold 2000

/-! ## The reduction -/

private theorem wS_spec : Fin64 (d64 wS) ∧ val (d64 wS) = 52776558133248 := by
  have := of_decodes (w := wS) (q := 52776558133248) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The value of `v` from its word, in a range of `sz` words from `lo`, `a` from the one of `N = 0`. -/
private theorem v_word {v : Binary64} {lo sz : BitVec 64} {a : ℤ} (ha : -20000 ≤ a)
    (hlo : (lo.toNat : ℤ) = 4812096201845374976 + a) (hsz : a + sz.toNat ≤ 20000)
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - lo).toNat < sz.toNat) :
    ∃ N : ℤ, a ≤ N ∧ N < a + sz.toNat ∧ (ExecFloat.Binary.toNatBits v : ℤ) = 4812096201845374976 + N ∧
      Fin64 v ∧ val v = 52776558133248 + N / 128 := by
  have hb := toNatBits_lt64 v
  generalize hbd : ExecFloat.Binary.toNatBits v = b at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at h
  generalize lo.toNat = l at *
  generalize sz.toNat = z at *
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (b : ℤ) = 4812096201845374976 + N := ⟨(b : ℤ) - 4812096201845374976, by ring⟩
  have h1 : a ≤ N ∧ N < a + z := by omega
  clear h hlo
  have fv : Fin64 v := (fin_iff_word64 _).2 (by rw [hbd]; omega)
  refine ⟨N, h1.1, h1.2, hN, fv, ?_⟩
  rw [val_word fv (by rw [hbd]; omega), hbd, show b % 2 ^ 63 = b by omega]
  simp only [show b < 2 ^ 63 by omega, ite_true, one_mul]
  unfold wordAbs
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = 2251799813685248 + N := ⟨(2251799813685248 + N).toNat, by omega⟩
  rw [show b / 2 ^ 52 = 1068 by omega, show b % 2 ^ 52 = m by omega,
    show ((1068 : ℕ) : ℤ) - 1075 = -7 by norm_num]
  have hm' : (m : ℝ) = 2251799813685248 + N := by exact_mod_cast hm
  rw [Nat.cast_add, hm']
  push_cast; norm_num; ring

/-- `t - N/128` is a binary64 when it is at most `2^-8`. -/
private theorem r_grid {X : ℝ} (hX : OnGrid X) (N : ℤ) (h : |X - N / 128| ≤ 1 / 256) :
    OnGrid (X - N / 128) := by
  by_cases h0 : N = 0
  · rw [h0]; simp only [Int.cast_zero, zero_div, sub_zero]; exact hX
  have hXa : 1 / 256 ≤ |X| := by
    have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    have h2 := abs_sub_abs_le_abs_sub (N / 128 : ℝ) X
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128), abs_sub_comm] at h2
    linarith only [h1, h2, h]
  obtain ⟨m, hm⟩ := exists_int_of_le hX (-8) (le_trans (by norm_num) hXa)
  rw [show (-8 : ℤ) - 52 = -60 by norm_num, show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num] at hm
  have e : X - N / 128 = ((m - N * 2 ^ 53 : ℤ) : ℝ) * 2 ^ (-60 : ℤ) := by
    rw [hm, show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; push_cast; ring
  rw [e]
  refine onGrid_of_int _ _ ?_ (by norm_num)
  rw [e, abs_mul, show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 60)] at h
  have : |((m - N * 2 ^ 53 : ℤ) : ℝ)| < 2 ^ 53 := by
    generalize |((m - N * 2 ^ 53 : ℤ) : ℝ)| = y at h
    linarith only [h]
  rw [← Int.cast_abs] at this; exact_mod_cast this

private theorem word_lt_of_word {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (sa : ExecFloat.Binary.toNatBits a < 2 ^ 63) (sb : ExecFloat.Binary.toNatBits b < 2 ^ 63)
    (h : ExecFloat.Binary.toNatBits a < ExecFloat.Binary.toNatBits b) : val a < val b := by
  rw [val_eq_wordVal ha sa, val_eq_wordVal hb sb]; exact wordVal_lt h

/-- The test of a range passes inside it. -/
theorem range_of {t : Binary64} (ft : Fin64 t) {lo sz : BitVec 64} {a : ℤ} (ha : -20000 ≤ a)
    (hlo : (lo.toNat : ℤ) = 4812096201845374976 + a) (hsz : a + sz.toNat ≤ 20000)
    (h1 : (a : ℝ) / 128 + 1 / 256 ≤ val t) (h2 : val t ≤ (a + sz.toNat : ℝ) / 128 - 3 / 256) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + d64 wS)) - lo).toNat < sz.toNat := by
  obtain ⟨fS, vS⟩ := wS_spec
  have a1 : (-20000 : ℝ) ≤ a := by exact_mod_cast ha
  have a2 : (a : ℝ) + sz.toNat ≤ 20000 := by exact_mod_cast hsz
  have fv := add_fin ft fS (by rw [vS, abs_le]; constructor <;> norm_num <;> linarith only [h1, h2, a1, a2])
  have ev := add_val fv
  rw [vS] at ev
  have p0 : 0 ≤ val t + 52776558133248 := by linarith only [h1, a1]
  obtain ⟨r1, N, r2⟩ := round_near (val t + 52776558133248) 45 (by norm_num)
    (by rw [abs_of_nonneg p0]; norm_num; linarith only [h1, a1])
    (by rw [abs_of_nonneg p0]; norm_num; linarith only [h2, a2])
  rw [← ev] at r1 r2
  rw [show (45 : ℤ) - 53 = -8 by norm_num, show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num] at r1
  rw [show (45 : ℤ) - 52 = -7 by norm_num, show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num] at r2
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = N - 6755399441055744 := ⟨_, rfl⟩
  have eM : val (t + d64 wS) = 52776558133248 + M / 128 := by rw [r2, hM]; push_cast; ring
  obtain ⟨q1, q2⟩ := abs_le.1 r1
  rw [eM] at q1 q2
  have m1 : a ≤ M := by exact_mod_cast (by linarith only [q1, q2, h1] : (a : ℝ) ≤ M)
  have m2 : M + 1 ≤ a + sz.toNat := by exact_mod_cast (by linarith only [q1, q2, h2] : (M : ℝ) + 1 ≤ a + sz.toNat)
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (w : ℤ) = 4812096201845374976 + M := ⟨(4812096201845374976 + M).toNat, by omega⟩
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w :=
    toNatBits_ofNatBits_lt w (by omega)
  have key : ∀ n : ℕ, n = w → (BitVec.ofNat 64 n - lo).toNat < sz.toNat := by
    rintro _ rfl
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    generalize lo.toNat = l at *
    generalize sz.toNat = z at *
    omega
  obtain ⟨M', -, -, k3, fc, vc⟩ := v_word (v := ExecFloat.Binary.ofNatBits w) ha hlo hsz (key _ hb)
  rw [hb, hw] at k3
  have hMM : M' = M := by omega
  rw [hMM, ← eM] at vc
  obtain ⟨u1, u2⟩ := word_pos fv (by rw [eM]; linarith only [show (-20000 : ℝ) ≤ M by exact_mod_cast ha.trans m1])
  refine key _ ?_
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits (t + d64 wS)) w with g | g | g
  · have := word_lt_of_word fv fc (by omega) (by rw [hb]; omega) (by rw [hb]; exact g)
    exact absurd vc this.ne'
  · exact g
  · have := word_lt_of_word fc fv (by rw [hb]; omega) (by omega) (by rw [hb]; exact g)
    exact absurd vc this.ne

private theorem red {t : Binary64} (ft : Fin64 t) {N : ℤ} (h1 : -20000 ≤ N) (h2 : N < 20000)
    (fv : Fin64 (t + d64 wS)) (hv : val (t + d64 wS) = 52776558133248 + N / 128) :
    Fin64 (t - (t + d64 wS - d64 wS)) ∧ val (t - (t + d64 wS - d64 wS)) = val t - N / 128 ∧
      |val t - N / 128| ≤ 1 / 256 := by
  obtain ⟨fS, vS⟩ := wS_spec
  have n1 : (-20000 : ℝ) ≤ N := by exact_mod_cast h1
  have n2 : (N : ℝ) < 20000 := by exact_mod_cast h2
  have ev := add_val fv
  rw [vS] at ev
  have p45 : (2 : ℝ) ^ (45 : ℤ) = 35184372088832 := by norm_num
  have p46 : (2 : ℝ) ^ (46 : ℤ) = 70368744177664 := by norm_num
  have g : ∀ e : ℤ, 0 ≤ e → e ≤ 52 → Model.roundAt fmt ((2 : ℝ) ^ e) = 2 ^ e := fun e h h' => by
    have := onGrid_of_int 1 e (by norm_num) (by omega)
    rw [Int.cast_one, one_mul] at this; exact roundAt_of_onGrid this
  have lo : (2 : ℝ) ^ (45 : ℤ) ≤ val t + 52776558133248 := by
    by_contra hc
    have := Model.roundAt_mono fmt (not_le.1 hc).le
    rw [g 45 (by norm_num) (by norm_num), ← ev, hv, p45] at this
    linarith only [this, n1]
  have hi : val t + 52776558133248 < 2 ^ (46 : ℤ) := by
    by_contra hc
    have := Model.roundAt_mono fmt (not_lt.1 hc)
    rw [g 46 (by norm_num) (by norm_num), ← ev, hv, p46] at this
    linarith only [this, n2]
  have p0 : 0 ≤ val t + 52776558133248 := le_trans (by positivity) lo
  have hr : |val t - N / 128| ≤ 1 / 256 := by
    have := (round_near (val t + 52776558133248) 45 (by norm_num) (by rwa [abs_of_nonneg p0])
      (by rw [abs_of_nonneg p0]; exact hi)).1
    rw [← ev, hv, show (45 : ℤ) - 53 = -8 by norm_num, show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num,
      abs_sub_comm] at this
    rwa [show val t + 52776558133248 - (52776558133248 + (N : ℝ) / 128) = val t - N / 128 by ring] at this
  have e : val (t + d64 wS) - val (d64 wS) = N / 128 := by rw [hv, vS]; ring
  have hN : |(N : ℝ) / 128| ≤ 157 := by
    rw [abs_le]; constructor <;> linarith only [n1, n2]
  have f1 := sub_fin fv fS (by rw [e]; exact hN.trans (by norm_num))
  have v1 : val (t + d64 wS - d64 wS) = N / 128 := by
    rw [sub_exact f1 ?_, e]
    rw [e]
    have := onGrid_of_int N (-7) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    rwa [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num, mul_one_div] at this
  have f2 := sub_fin ft f1 (by rw [v1]; exact hr.trans (by norm_num))
  refine ⟨f2, ?_, hr⟩
  rw [sub_exact f2 (by rw [v1]; exact r_grid (onGrid_val ft) N hr), v1]

/-- What the test of a range gives of `t`. -/
theorem range_to {t : Binary64} (ft : Fin64 t) {lo sz : BitVec 64} {a : ℤ} (ha : -20000 ≤ a)
    (hlo : (lo.toNat : ℤ) = 4812096201845374976 + a) (hsz : a + sz.toNat ≤ 20000)
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + d64 wS)) - lo).toNat < sz.toNat) :
    (a : ℝ) / 128 - 1 / 256 ≤ val t ∧ val t ≤ (a + sz.toNat : ℝ) / 128 - 1 / 256 := by
  obtain ⟨N, n1, n2, -, fv, vv⟩ := v_word ha hlo hsz h
  obtain ⟨-, -, hr⟩ := red ft (by omega) (by omega) fv vv
  have n1' : (a : ℝ) ≤ N := by exact_mod_cast n1
  have n2' : (N : ℝ) + 1 ≤ a + sz.toNat := by exact_mod_cast (by omega : N + 1 ≤ a + sz.toNat)
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  exact ⟨by linarith only [r1, n1'], by linarith only [r2, n2']⟩

/-! ## The table -/

private theorem fkExp_get {T : List (BitVec 64)} {i : ℕ} (hi : i < 128) :
    (fkExp T).length = 128 ∧ (fkExp T).getD i 0 = T.getD (4 * i) 0 - (BitVec.ofNat 64 i <<< 45) := by
  unfold fkExp
  refine ⟨by rw [List.length_map, List.length_range], ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The shift moves the exponent and undoes the index. -/
private theorem shift_word {b i : ℕ} {k : ℤ} (hi : i < 128) (hb : b < 2 ^ 64)
    (h : (b : ℤ) = 4812096201845374976 + (128 * k + i)) :
    (BitVec.ofNat 64 b <<< 45) - (BitVec.ofNat 64 i <<< 45) = BitVec.ofInt 64 (k * 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq, BitVec.toNat_ofInt, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  push_cast
  omega

private theorem swap {a c d : BitVec 64} (w e : BitVec 64) (h : a - c = d) (he : e = w := by rfl) :
    a + (w - c) = e + d := by
  subst h; subst he; simp only [BitVec.sub_eq_add_neg]; ac_rfl

private theorem Tn_spec {T : List (BitVec 64)} (hT : p0TabOK T = true) {b : ℕ} (hb : b < 2 ^ 64) {N : ℤ}
    {K : ℤ} (hK : -156 ≤ K) (h1 : 128 * K ≤ N) (h2 : N < 20000) (h : (b : ℤ) = 4812096201845374976 + N) :
    ∃ (k : ℤ) (i : ℕ) (hh : ℝ), K ≤ k ∧ k ≤ 156 ∧ (N : ℝ) / 128 = k + i / 128 ∧ 1 ≤ hh ∧ hh ≤ 2 ∧
      |hh - (2 : ℝ) ^ ((i : ℝ) / 128)| ≤ 101 / 100 / 2 ^ 53 * hh ∧
      Fin64 (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 b <<< 45) + (fkExp T).getD
        (((BitVec.ofNat 64 b &&& 127#64).setWidth 32).toNat % (fkExp T).length) 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 b <<< 45) + (fkExp T).getD
        (((BitVec.ofNat 64 b &&& 127#64).setWidth 32).toNat % (fkExp T).length) 0).toNat : Binary64) =
        hh * 2 ^ k := by
  obtain ⟨k, i, hi, hN⟩ : ∃ (k : ℤ) (i : ℕ), i < 128 ∧ N = 128 * k + i :=
    ⟨N / 128, (N % 128).toNat, by omega, by omega⟩
  obtain ⟨hl, hg⟩ := fkExp_get (T := T) hi
  have e : ((BitVec.ofNat 64 b &&& 127#64).setWidth 32).toNat % (fkExp T).length = i := by
    rw [hl, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
      show (127#64).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  obtain ⟨f, -, b1, b2, b3, -, b4⟩ := (p0Tab_spec hT).2 (2 * i) (by omega)
  rw [show 2 * (2 * i) = 4 * i by ring] at f b1 b2 b3 b4
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tabW T (4 * i))) = T.getD (4 * i) 0 := by
    unfold tabW
    rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsum : (BitVec.ofNat 64 b <<< 45) + (T.getD (4 * i) 0 - (BitVec.ofNat 64 i <<< 45)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tabW T (4 * i))) + BitVec.ofInt 64 (k * 2 ^ 52) := by
    rw [hw]; exact swap _ _ (shift_word hi hb (h.trans (by rw [hN])))
  rw [e, hg, hsum]
  have k1 : K ≤ k := by omega
  have k2 : k ≤ 156 := by omega
  have g1 : (2 : ℝ) ^ (-156 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (hK.trans k1)
  have g2 : (2 : ℝ) ^ k ≤ 2 ^ (156 : ℤ) := zpow_le_zpow_right₀ (by norm_num) k2
  have gk := two_zpow_pos k
  obtain ⟨s1, s2⟩ := scale_word f k (le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) b1)
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -156)).trans
      (g1.trans (le_mul_of_one_le_left gk.le b1)))
    (by
      have m := mul_le_mul b2 g2 gk.le (by norm_num)
      refine m.trans_lt (lt_of_lt_of_le (?_ : _ < (2 : ℝ) ^ (157 : ℤ))
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      norm_num)
  refine ⟨k, i, _, k1, k2, by rw [hN]; push_cast; ring, b1, b2.trans (by norm_num), ?_, s1, s2⟩
  push_cast at b4
  rw [show 2 * (i : ℝ) / 256 = i / 128 by ring] at b4
  have p := pm (le_of_eq (abs_of_pos (by linarith only [b1] : 0 < val (tabW T (4 * i))))) b3
  have p' := (abs_le.1 p)
  have q := abs_sub (val (tabW T (4 * i)) * (1 + val (tabW T (4 * i + 1))) - (2 : ℝ) ^ ((i : ℝ) / 128))
    (val (tabW T (4 * i)) * val (tabW T (4 * i + 1)))
  rw [show val (tabW T (4 * i)) * (1 + val (tabW T (4 * i + 1))) - (2 : ℝ) ^ ((i : ℝ) / 128) -
    val (tabW T (4 * i)) * val (tabW T (4 * i + 1)) =
      val (tabW T (4 * i)) - (2 : ℝ) ^ ((i : ℝ) / 128) by ring] at q
  linarith only [q, b4, p, p'.2, b1]

/-! ## The polynomial -/

/-- `r·(e1 + e2·r + e3·r²)`. -/
def fkOpsE : List SL.Op := sl% [r] {
  q := fma(r, 0x3fac6b095a17a14d, 0x3fcebfbeebe2d1a2);
  s := fma(r, q, 0x3fe62e42fefa39ef);
  p := r * s;
}

private theorem cw (w : ℕ) (q : ℚ) (h : decodes w q = true) : val (SL.word w) = q := (of_decodes h).2

private theorem idealE (xs : List Binary64) (r : ℝ) : (SL.irun fkOpsE xs [r]).getD 0 0 = polyE r := by
  obtain ⟨ps, h⟩ := SL.irun_eq fkOpsE xs [r]
  rw [h]
  simp only [fkOpsE, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fac6b095a17a14d (7998987258274125 / 144115188075855872) (by decide +kernel),
    cw 0x3fcebfbeebe2d1a2 (4327538011760849 / 18014398509481984) (by decide +kernel),
    cw 0x3fe62e42fefa39ef (6243314768165359 / 9007199254740992) (by decide +kernel)]
  unfold polyE
  push_cast
  ring

private def aR : SL.AV := ⟨2 ^ 248, 0, 0, 0, 1074⟩
private def cfg1 : SL.Cfg := ⟨2 ^ 256, 0⟩
private theorem kE : SL.chk cfg1 fkOpsE [aR] 0 0 (3 * 2 ^ 256 / 1000) 0 (2 ^ 198) = true := by
  decide +kernel

private theorem poly {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 1 / 256) :
    Fin64 (r * ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2)) (d64 wE1)) ∧
      |polyE (val r)| ≤ 3 / 1000 ∧
      |val (r * ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2)) (d64 wE1)) -
        polyE (val r)| ≤ 1 / 2 ^ 58 := by
  have ok : cfg1.Ok 1 := ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold cfg1; push_cast; norm_num,
    .inr (by unfold cfg1; norm_num)⟩
  have G : SL.Goods 1 [aR] [r] [val r] :=
    ⟨SL.good_exact fr (by push_cast; exact hr.trans (by norm_num)) (by simp) zero_le_one (by norm_num),
      trivial⟩
  obtain ⟨f, m, -, e⟩ := SL.chk_spec ok G kE
  rw [idealE] at m e
  exact ⟨f, m.trans (by norm_num), e.trans (by norm_num)⟩

/-! ## The result -/

/-- The real-number part, in units of the scaled table value `H`. -/
private theorem real {H G r s e ε β : ℝ} (H0 : 0 < H) (hH : 1 / 2 ^ 200 ≤ β * H) (hβ : β ≤ 1 / 1000) (hG : |H - G| ≤ 101 / 100 / 2 ^ 53 * H)
    (hP : |s| ≤ 31 / 10000) (hε : ε ≤ 1 / 2 ^ 17) (hr : |s - ((2 : ℝ) ^ r - 1)| ≤ ε)
    (he : |e - (H * s + H)| ≤ 102 / 100 / 9007199254740992 * |H * s + H| + 1 / 2 ^ 200) :
    995 / 1000 * H ≤ e ∧ |e - G * (2 : ℝ) ^ r| ≤ (101 / 100 * ε + 3 / 2 ^ 53 + 2 * β) * e := by
  have aH : |H| ≤ H := (abs_of_pos H0).le
  have m1 := pm aH hP
  have m2 : |H * s + H| ≤ 1004 / 1000 * H := by
    have a := abs_add_le (H * s) H
    rw [abs_of_pos H0] at a
    linarith only [a, m1, H0]
  have p : |(2 : ℝ) ^ r| ≤ 1004 / 1000 := by
    have a := abs_sub (s + 1) (s - ((2 : ℝ) ^ r - 1))
    rw [show s + 1 - (s - ((2 : ℝ) ^ r - 1)) = (2 : ℝ) ^ r by ring] at a
    have b := abs_add_le s 1
    rw [abs_one] at b
    linarith only [a, b, hP, hr, hε]
  have m3 := pm hG p
  have m4 := pm aH (show |1 + s - (2 : ℝ) ^ r| ≤ ε by
    rw [show 1 + s - (2 : ℝ) ^ r = s - ((2 : ℝ) ^ r - 1) by ring]; exact hr)
  have T : |e - G * (2 : ℝ) ^ r| ≤ (ε + 25 / 10 / 2 ^ 53 + β) * H := by
    have a := abs_add_le (e - (H * s + H)) (H * (1 + s - (2 : ℝ) ^ r) + (H - G) * (2 : ℝ) ^ r)
    rw [show e - (H * s + H) + (H * (1 + s - (2 : ℝ) ^ r) + (H - G) * (2 : ℝ) ^ r) =
      e - G * (2 : ℝ) ^ r by ring] at a
    have b := abs_add_le (H * (1 + s - (2 : ℝ) ^ r)) ((H - G) * (2 : ℝ) ^ r)
    linarith only [a, b, he, m2, m3, m4, hH, H0]
  have lo : 995 / 1000 * H ≤ e := by
    have a := (abs_le.1 he).1
    have b := (abs_le.1 m1).1
    linarith only [a, b, m2, H0, hH, mul_le_mul_of_nonneg_right hβ H0.le]
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans hr
  have β0 : 0 ≤ β * H := le_trans (by positivity) hH
  have β1 : 0 ≤ β := by
    by_contra hc
    linarith only [β0, mul_neg_of_neg_of_pos (not_le.1 hc) H0]
  have q := mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ 101 / 100 * ε + 3 / 2 ^ 53 + 2 * β)
  have q2 := mul_nonneg ε0 H0.le
  exact ⟨lo, T.trans (by linarith only [q, q2, H0, β0])⟩

/-- `a·b + c`: one FMA, or without it (`nf`) a product and a sum. -/
def ma (nf : Bool) (a b c : Binary64) : Binary64 := match nf with
  | false => ExecFloat.Binary.fma a b c
  | true => a * b + c

/-- `fkE` with the polynomial `r·P(r)` for `2^r - 1`, without FMA for `nf`. -/
def fkEP (P : Binary64 → Binary64) (E : List (BitVec 64)) (t : Binary64) (nf : Bool := false) : Binary64 :=
  let v := t + d64 wS
  let r := t - (v - d64 wS)
  let n := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)
  let Tn : Binary64 := ExecFloat.Binary.ofNatBits
    ((n <<< 45) + E.getD (((n &&& 127#64).setWidth 32).toNat % E.length) 0).toNat
  ma nf Tn (r * P r) Tn

private theorem weaken_η3 {a z : ℝ} (h : |a| ≤ u * |z| + η) :
    |a| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 300 := by
  rw [u_eq] at h
  refine h.trans (add_le_add le_rfl ?_)
  unfold η
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **The exponential**, for a polynomial within `ε`, on a range of `sz` words of `t + 3·2^44` from `lo`. -/
theorem fkEP_gen {T : List (BitVec 64)} (hT : p0TabOK T = true) (nf : Bool := false) {P : Binary64 → Binary64} {ε β : ℝ}
    (hP : ∀ r : Binary64, Fin64 r → |val r| ≤ 1 / 256 → Fin64 (r * P r) ∧ |val (r * P r)| ≤ 31 / 10000 ∧
      |val (r * P r) - ((2 : ℝ) ^ val r - 1)| ≤ ε) (hε : ε ≤ 1 / 2 ^ 17) {t : Binary64} (ft : Fin64 t)
    {lo sz : BitVec 64} {K : ℤ} (hK : -156 ≤ K) (hβ : 1 / 2 ^ 200 ≤ β * (2 : ℝ) ^ K) (hβ1 : β ≤ 1 / 1000) {a : ℤ}
    (ha : 128 * K ≤ a) (hlo : (lo.toNat : ℤ) = 4812096201845374976 + a) (hsz : a + sz.toNat ≤ 20000)
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + d64 wS)) - lo).toNat < sz.toNat) :
    Fin64 (fkEP P (fkExp T) t nf) ∧ 0 < val (fkEP P (fkExp T) t nf) ∧
      (a : ℝ) / 128 - 1 / 256 ≤ val t ∧ val t ≤ (a + sz.toNat : ℝ) / 128 - 1 / 256 ∧
      |val (fkEP P (fkExp T) t nf) - (2 : ℝ) ^ val t| ≤
        (101 / 100 * ε + 3 / 2 ^ 53 + 2 * β) * val (fkEP P (fkExp T) t nf) := by
  obtain ⟨N, n1, n2, hb, fv, vv⟩ := v_word (by omega) hlo hsz h
  obtain ⟨fr, vr, hr⟩ := red ft (by omega) (by omega) fv vv
  obtain ⟨k, i, hh, k1, k2, hN, b1, b2, b3, fT, vT⟩ := Tn_spec hT (toNatBits_lt64 _) hK (ha.trans n1)
    (by omega) hb
  obtain ⟨fp, p1, p3⟩ := hP _ fr (by rw [vr]; exact hr)
  unfold fkEP
  simp only
  set Tn : Binary64 := ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
    (t + d64 wS)) <<< 45) + (fkExp T).getD (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
    (t + d64 wS)) &&& 127#64).setWidth 32).toNat % (fkExp T).length) 0).toNat
  set r := t - (t + d64 wS - d64 wS)
  set p := r * P r
  have gk := two_zpow_pos k
  have g1 : (2 : ℝ) ^ K ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) k1
  have g2 : (2 : ℝ) ^ k ≤ 2 ^ (156 : ℤ) := zpow_le_zpow_right₀ (by norm_num) k2
  have H1 : 2 ^ K ≤ val Tn := by rw [vT]; exact g1.trans (le_mul_of_one_le_left gk.le b1)
  have H2 : val Tn ≤ 2 ^ (157 : ℤ) := by
    rw [vT]; refine (mul_le_mul b2 g2 gk.le (by norm_num)).trans (le_of_eq (by norm_num))
  have H0 : 0 < val Tn := (two_zpow_pos K).trans_le H1
  have β0 : 0 ≤ β := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) (two_zpow_pos K)
    have q : (0 : ℝ) < 1 / 2 ^ 200 := by positivity
    linarith only [hβ, this, q]
  have k0 : |val Tn * val p + val Tn| ≤ 2 * (2 : ℝ) ^ (157 : ℤ) := by
    have a := abs_add_le (val Tn * val p) (val Tn)
    have b := pm (abs_of_pos H0).le (p1.trans (by norm_num : (31 / 10000 : ℝ) ≤ 1))
    rw [abs_of_pos H0] at a
    exact a.trans (by linarith only [b, H2])
  obtain ⟨fE, eE⟩ : Fin64 (ma nf Tn p Tn) ∧ |val (ma nf Tn p Tn) - (val Tn * val p + val Tn)| ≤
      102 / 100 / 9007199254740992 * |val Tn * val p + val Tn| + 1 / 2 ^ 200 := by
    cases nf
    · have fE : Fin64 (ExecFloat.Binary.fma Tn p Tn) := fma_fin fT fp fT (k0.trans (by norm_num))
      have eE := weaken_η (roundAt_err (val Tn * val p + val Tn))
      rw [← fma_val fE] at eE
      exact ⟨fE, eE.trans (by linarith only [abs_nonneg (val Tn * val p + val Tn)])⟩
    · have q1 := pm (abs_of_pos H0).le p1
      have fM : Fin64 (Tn * p) := mul_fin fT fp (q1.trans ((mul_le_mul_of_nonneg_right H2 (by norm_num)).trans
        (by norm_num)))
      have eM := weaken_η3 (roundAt_err (val Tn * val p))
      rw [← mul_val fM] at eM
      have c := abs_le_of_sub eM
      have d := abs_add_le (val (Tn * p) - val Tn * val p) (val Tn * val p + val Tn)
      rw [show val (Tn * p) - val Tn * val p + (val Tn * val p + val Tn) = val (Tn * p) + val Tn by ring] at d
      have fE : Fin64 (Tn * p + Tn) := add_fin fM fT (d.trans (by
        refine (by linarith only [eM, q1, k0, H2, H0, show (1 : ℝ) / 2 ^ 300 ≤ 2 ^ (157 : ℤ) by norm_num] :
          _ ≤ 4 * (2 : ℝ) ^ (157 : ℤ)).trans ?_
        norm_num))
      have eE := weaken_η3 (roundAt_err (val (Tn * p) + val Tn))
      rw [← add_val fE] at eE
      refine ⟨fE, ?_⟩
      have f := abs_add_le (val (Tn * p + Tn) - (val (Tn * p) + val Tn)) (val (Tn * p) - val Tn * val p)
      rw [show val (Tn * p + Tn) - (val (Tn * p) + val Tn) + (val (Tn * p) - val Tn * val p) =
        val (Tn * p + Tn) - (val Tn * val p + val Tn) by ring] at f
      -- `Tn ≤ 1.004·|Tn·p + Tn|`
      have g := abs_sub (val Tn * val p + val Tn) (val Tn * val p)
      rw [add_sub_cancel_left, abs_of_pos H0] at g
      change |val (Tn * p + Tn) - _| ≤ _
      linarith only [d, eM, eE, f, g, q1, H0]
  have hG : |val Tn - 2 ^ k * (2 : ℝ) ^ ((i : ℝ) / 128)| ≤ 101 / 100 / 2 ^ 53 * val Tn := by
    rw [vT, show hh * 2 ^ k - 2 ^ k * (2 : ℝ) ^ ((i : ℝ) / 128) =
      (hh - (2 : ℝ) ^ ((i : ℝ) / 128)) * 2 ^ k by ring, abs_mul, abs_of_pos gk, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right b3 gk.le
  obtain ⟨lo', err⟩ := real H0 (hβ.trans (mul_le_mul_of_nonneg_left H1 β0)) hβ1 hG p1 hε p3 eE
  have e2 : 2 ^ k * (2 : ℝ) ^ ((i : ℝ) / 128) * (2 : ℝ) ^ val r = (2 : ℝ) ^ val t := by
    rw [← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add, ← Mathri.Real.two_rpow_add, vr, hN]
    congr 1; ring
  rw [e2] at err
  have n1' : (a : ℝ) ≤ N := by exact_mod_cast n1
  have n2' : (N : ℝ) + 1 ≤ a + sz.toNat := by exact_mod_cast (by omega : N + 1 ≤ a + sz.toNat)
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  exact ⟨fE, by linarith only [lo', H0], by linarith only [r1, n1'], by linarith only [r2, n2'], err⟩

/-- `2^t` at an end of a range of normal binary32, against an `e` next to it. -/
theorem fkEP_ends {e t : ℝ} (h : |e - (2 : ℝ) ^ t| ≤ 1 / 10000 * e)
    (h1 : -126 + 1 / 256 ≤ t) (h2 : t ≤ 127 - 1 / 256) :
    (2 : ℝ) ^ (-126 : ℤ) ≤ e ∧ e ≤ 2 ^ (127 : ℤ) := by
  obtain ⟨g1, g2⟩ := abs_le.1 h
  have b1 := polyE_spec (r := 1 / 256) (by rw [abs_of_pos (by norm_num)])
  have b2 := polyE_spec (r := -1 / 256) (by rw [abs_of_neg (by norm_num)]; norm_num)
  have c1 : 1002 / 1000 ≤ (2 : ℝ) ^ (1 / 256 : ℝ) := by
    have := (abs_le.1 b1).2
    have q : 25 / 10000 ≤ polyE (1 / 256) := by unfold polyE; norm_num
    linarith only [this, q]
  have c2 : (2 : ℝ) ^ (-1 / 256 : ℝ) ≤ 999 / 1000 := by
    have := (abs_le.1 b2).1
    have q : polyE (-1 / 256) ≤ -2 / 1000 := by unfold polyE; norm_num
    linarith only [this, q]
  have a1 := Mathri.Real.two_rpow_le h1
  have a2 := Mathri.Real.two_rpow_le (h2.trans (le_of_eq (by norm_num : (127 : ℝ) - 1 / 256 = 127 + -1 / 256)))
  rw [Mathri.Real.two_rpow_add, show (-126 : ℝ) = ((-126 : ℤ) : ℝ) by norm_num,
    Mathri.Real.two_rpow_int] at a1
  rw [Mathri.Real.two_rpow_add, show (127 : ℝ) = ((127 : ℤ) : ℝ) by norm_num,
    Mathri.Real.two_rpow_int] at a2
  have p1 := two_zpow_pos (-126)
  have p2 := two_zpow_pos 127
  have d1 := mul_le_mul_of_nonneg_left c1 p1.le
  have d2 := mul_le_mul_of_nonneg_left c2 p2.le
  generalize (2 : ℝ) ^ (-126 : ℤ) = A at *
  generalize (2 : ℝ) ^ (127 : ℤ) = B at *
  constructor
  · by_contra hc
    linarith only [a1, d1, g1, p1, not_le.1 hc]
  · by_contra hc
    linarith only [a2, d2, g2, p2, not_le.1 hc]

/-- `fkEP_gen` for `-125 ≤ t < 127`. -/
theorem fkEP_spec {T : List (BitVec 64)} (hT : p0TabOK T = true) {P : Binary64 → Binary64} {ε : ℝ}
    (hP : ∀ r : Binary64, Fin64 r → |val r| ≤ 1 / 256 → Fin64 (r * P r) ∧ |val (r * P r)| ≤ 31 / 10000 ∧
      |val (r * P r) - ((2 : ℝ) ^ val r - 1)| ≤ ε) (hε : ε ≤ 1 / 2 ^ 17) {t : Binary64} (ft : Fin64 t)
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + d64 wS)) - 0x42c7ffffffffc180#64).toNat <
      (32256#64).toNat) :
    Fin64 (fkEP P (fkExp T) t) ∧ (2 : ℝ) ^ (-126 : ℤ) ≤ val (fkEP P (fkExp T) t) ∧
      val (fkEP P (fkExp T) t) ≤ 2 ^ (127 : ℤ) ∧ |val t| ≤ 127 ∧
      |val (fkEP P (fkExp T) t) - (2 : ℝ) ^ val t| ≤ (101 / 100 * ε + 4 / 2 ^ 53) * val (fkEP P (fkExp T) t) := by
  obtain ⟨f, e0, t1, t2, err⟩ := fkEP_gen hT false hP hε ft (K := -125) (β := 1 / 2 ^ 60) (a := -16000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) h
  rw [show (32256#64).toNat = 32256 from rfl] at t2
  push_cast at t1 t2
  have err' := err.trans (mul_le_mul_of_nonneg_right (by linarith only [hε] : _ ≤ (1 / 10000 : ℝ)) e0.le)
  obtain ⟨b1, b2⟩ := fkEP_ends err' (by linarith only [t1]) (by linarith only [t2])
  exact ⟨f, b1, b2, abs_le.2 ⟨by linarith only [t1], by linarith only [t2]⟩,
    err.trans (mul_le_mul_of_nonneg_right (by linarith only []) e0.le)⟩

/-- `e1 + e2·r + e3·r²`. -/
def fkP (r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2)) (d64 wE1)

theorem fkP_spec (r : Binary64) (fr : Fin64 r) (hr : |val r| ≤ 1 / 256) :
    Fin64 (r * fkP r) ∧ |val (r * fkP r)| ≤ 31 / 10000 ∧
      |val (r * fkP r) - ((2 : ℝ) ^ val r - 1)| ≤ 651 / 1000 / 2 ^ 40 := by
  obtain ⟨f, p1, p2⟩ := poly fr hr
  have p3 := polyE_spec hr
  change |val (r * fkP r) - _| ≤ _ at p2
  have a := abs_le_of_sub p2
  have b := abs_sub_le (val (r * fkP r)) (polyE (val r)) ((2 : ℝ) ^ val r - 1)
  exact ⟨f, by linarith only [a, p1], by linarith only [b, p2, p3]⟩

/-- **The exponential.** -/
theorem fkE_spec {T : List (BitVec 64)} (hT : p0TabOK T = true) {t : Binary64} (ft : Fin64 t)
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + d64 wS)) - 0x42c7ffffffffc180#64).toNat <
      (32256#64).toNat) :
    Fin64 (fkE (fkExp T) t) ∧ (2 : ℝ) ^ (-126 : ℤ) ≤ val (fkE (fkExp T) t) ∧
      val (fkE (fkExp T) t) ≤ 2 ^ (127 : ℤ) ∧ |val t| ≤ 127 ∧
      |val (fkE (fkExp T) t) - (2 : ℝ) ^ val t| ≤ 67 / 100 / 2 ^ 40 * val (fkE (fkExp T) t) := by
  obtain ⟨a, b, c, d, e⟩ := fkEP_spec hT fkP_spec (by norm_num) ft h
  refine ⟨a, b, c, d, e.trans (mul_le_mul_of_nonneg_right (by norm_num) ((two_zpow_pos _).le.trans b))⟩

end Mathri.Pow.F32.Fast
