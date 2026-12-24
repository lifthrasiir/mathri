/-
**The rounding test of the double-double stage** of `pow_cr` (`Mathri.Pow.F64.Dd.ddRun`): where the
flag is `0`, the value is `RN(x^y)` (`ddRun_spec`).

With `hi + l` within `2^-71` of `2^(P + Pe - k)` (`ddExp_err`) and `X = y·log2 x` within
`0.9·min(|y|·2^-75, |P|·2^-67)` of `P + Pe` (`ddLog_spec`, `ddMul_spec`), the width `e` covers the
distance of `hi + l` from `2^(X - k)`. So `lo` and `up` round reals on both sides of it, and where
they agree they are its rounding.
-/
module

public import Mathri.Pow.F64.CR.DdFn
public import Mathri.Pow.F64.CR.DdTable
public import Mathri.Exp2.F64.P0.Table
import Mathri.Pow.F64.CR.DdLog
import Mathri.Pow.F64.CR.DdMul
import Mathri.Pow.F64.CR.DdExp
import Mathri.Exp2.F64.P1.Red
import Mathri.Exp2.F64.P1.Spec
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.Real.Log2
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow.F64.Dd

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (tabW p0TabOK p0Tab_spec p1_red p1_bits p1_cond wSH44)

set_option exponentiation.threshold 2000

/-! ## The last operations

The values before them stay folded (`zs`): written out, they share nothing. -/

private theorem tail_lo (zs : List Binary64) : (SL.run (ddOpsE.drop 26) zs).getD 1 (SL.word 0) =
    zs.getD 7 (SL.word 0) + (zs.getD 0 (SL.word 0) -
      zs.getD 7 (SL.word 0) * (zs.getD 36 (SL.word 0) + d64 0x3b90000000000000)) := rfl
private theorem tail_up (zs : List Binary64) : (SL.run (ddOpsE.drop 26) zs).getD 0 (SL.word 0) =
    zs.getD 7 (SL.word 0) + (zs.getD 0 (SL.word 0) +
      zs.getD 7 (SL.word 0) * (zs.getD 36 (SL.word 0) + d64 0x3b90000000000000)) := rfl
private theorem in_w (t h a b w : Binary64) :
    (SL.run ddOpsE1 [t, h, a, b, w]).getD 36 (SL.word 0) = w := rfl
private theorem splitE (xs : List Binary64) :
    SL.run ddOpsE xs = SL.run (ddOpsE.drop 26) (SL.run ddOpsE1 xs) := by
  rw [← SL.run_append, ddOpsE1, List.take_append_drop]

private theorem tail_P (zs : List Binary64) : (SL.run (ddOps.drop 22) zs).getD 2 (SL.word 0) =
    zs.getD 30 (SL.word 0) * (zs.getD 6 (SL.word 0) + zs.getD 0 (SL.word 0)) := rfl
private theorem tail_Q (zs : List Binary64) : (SL.run (ddOps.drop 22) zs).getD 0 (SL.word 0) =
    ExecFloat.Binary.fma (zs.getD 30 (SL.word 0))
      (zs.getD 0 (SL.word 0) - ((zs.getD 6 (SL.word 0) + zs.getD 0 (SL.word 0)) - zs.getD 6 (SL.word 0)))
      (ExecFloat.Binary.fma (zs.getD 30 (SL.word 0)) (zs.getD 6 (SL.word 0) + zs.getD 0 (SL.word 0))
        (-(zs.getD 30 (SL.word 0) * (zs.getD 6 (SL.word 0) + zs.getD 0 (SL.word 0))))) := rfl
private theorem in_y (tl s0 r y : Binary64) :
    (SL.run ddOps1 [tl, s0, r, y]).getD 30 (SL.word 0) = y := rfl
private theorem splitP (xs : List Binary64) :
    SL.run ddOps xs = SL.run (ddOps.drop 22) (SL.run ddOps1 xs) := by
  rw [← SL.run_append, ddOps1, List.take_append_drop]

attribute [local irreducible] SL.run

/-! ## The two ends -/

/-- `2^-ε` for the small error `ε` of the exponent. -/
private theorem rpow_near {ε : ℝ} (h : |ε| ≤ 1 / 2 ^ 50) : |(2 : ℝ) ^ (-ε) - 1| ≤ 7 / 10 * |ε| := by
  have g1 := Mathri.Real.log2_gt
  have g2 := Mathri.Real.log2_lt
  set L := Real.log 2
  have h0 := abs_nonneg ε
  have e : |-ε * L| = |ε| * L := by rw [abs_mul, abs_neg, abs_of_pos (show 0 < L by linarith only [g1])]
  have hL : |ε| * L ≤ |ε| * (6932 / 10000) := mul_le_mul_of_nonneg_left g2.le h0
  have := Real.abs_exp_sub_one_sub_id_le (x := -ε * L) (by rw [e]; linarith only [hL, h])
  rw [← sq_abs, e] at this
  have h3 : (|ε| * L) ^ 2 ≤ 1 / 2 ^ 50 * (|ε| * (6932 / 10000)) := by
    rw [sq]
    exact mul_le_mul (by linarith only [hL, h, h0]) hL (mul_nonneg h0 (by linarith only [g1]))
      (by positivity)
  rw [Mathri.Real.two_rpow_eq]
  have h4 := abs_add_le (Real.exp (-ε * L) - 1 - -ε * L) (-ε * L)
  rw [sub_add_cancel, e] at h4
  linarith only [h4, this, h3, hL, h0]

/-- **The test**: from `hi + l` within `2^-71` of `V·2^ε`, `V ≈ 1..2`, and `|ε| ≤ 0.95·w`. -/
private theorem test {hi l w lo up : Binary64} (fi : Fin64 hi) (fl : Fin64 l) (fw : Fin64 w)
    (i1 : 98 / 100 ≤ val hi) (i2 : val hi ≤ 4) (hl : |val l| ≤ 1 / 2 ^ 29) (w0 : 0 ≤ val w)
    (w1 : val w ≤ 1 / 2 ^ 55) {U ε : ℝ} (hU : |val hi + val l - U| ≤ 1 / 2 ^ 71)
    (hε : |ε| ≤ 95 / 100 * val w)
    (dlo : hi + (l - hi * (w + d64 0x3b90000000000000)) = lo)
    (dup : hi + (l + hi * (w + d64 0x3b90000000000000)) = up) (heq : val lo = val up) :
    Fin64 lo ∧ val lo = Model.roundAt fmt (U * (2 : ℝ) ^ (-ε)) ∧ 1 / 2 ≤ U * (2 : ℝ) ^ (-ε) ∧
      U * (2 : ℝ) ^ (-ε) ≤ 5 := by
  have fc : Fin64 (d64 0x3b90000000000000) ∧ val (d64 0x3b90000000000000) = 1 / 2 ^ 70 := by
    have := of_decodes (w := 0x3b90000000000000) (q := 1 / 2 ^ 70) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have aw : |val w| ≤ 1 / 2 ^ 55 := by rw [abs_of_nonneg w0]; exact w1
  have ai : |val hi| ≤ 4 := by rw [abs_of_nonneg (by linarith only [i1])]; exact i2
  -- `f = w + 2^-70`, `e = hi·f`
  obtain ⟨ff, ef, -⟩ := rn_add fw fc.1 (B := 1 / 2 ^ 70) aw (by rw [fc.2, abs_of_pos (by positivity)])
    (by norm_num)
  have ef := weaken_η ef
  rw [fc.2, abs_of_nonneg (show 0 ≤ val w + 1 / 2 ^ 70 from add_nonneg w0 (by positivity))] at ef
  set f := w + d64 0x3b90000000000000
  have f1 : (val w + 1 / 2 ^ 70) * (1 - 1 / 2 ^ 50) ≤ val f := by
    linarith only [(abs_le.1 ef).1, w0]
  have f2 : val f ≤ 1 / 2 ^ 54 := by linarith only [(abs_le.1 ef).2, w1]
  have f0 : 0 ≤ val f := by linarith only [f1, w0]
  have af : |val f| ≤ 1 / 2 ^ 54 := by rw [abs_of_nonneg f0]; exact f2
  obtain ⟨fe, ee, -⟩ := rn_mul fi ff ai af (by norm_num)
  have ee := weaken_η ee
  rw [abs_of_nonneg (mul_nonneg (by linarith only [i1]) f0)] at ee
  set e := hi * f
  have p1 : val hi * val f ≤ 4 * (1 / 2 ^ 54) := mul_le_mul i2 f2 f0 (by norm_num)
  have p2 : val hi * ((val w + 1 / 2 ^ 70) * (1 - 1 / 2 ^ 50)) ≤ val hi * val f :=
    mul_le_mul_of_nonneg_left f1 (by linarith only [i1])
  have p3 : 98 / 100 * (val w + 1 / 2 ^ 70) ≤ val hi * (val w + 1 / 2 ^ 70) :=
    mul_le_mul_of_nonneg_right i1 (by linarith only [w0])
  have p4 : val hi * (val w + 1 / 2 ^ 70) ≤ 4 * (1 / 2 ^ 55 + 1 / 2 ^ 70) :=
    mul_le_mul i2 (by linarith only [w1]) (by linarith only [w0]) (by norm_num)
  have e1 : val hi * (val w + 1 / 2 ^ 70) - 1 / 2 ^ 90 ≤ val e := by
    linarith only [(abs_le.1 ee).1, p1, p2, p4]
  have e2 : |val e| ≤ 1 / 2 ^ 51 := by
    have := abs_le_of_sub ee
    rw [abs_of_nonneg (mul_nonneg (by linarith only [i1]) f0)] at this
    linarith only [this, p1]
  -- `l ∓ e`
  obtain ⟨fm, em, -⟩ := rn_sub fl fe hl e2 (by norm_num)
  obtain ⟨fp, ep, -⟩ := rn_add fl fe hl e2 (by norm_num)
  have em := weaken_η em
  have ep := weaken_η ep
  have bm := abs_sub (val l) (val e)
  have bp := abs_add_le (val l) (val e)
  -- `lo` and `up`
  have am := abs_le_of_sub em
  have ap := abs_le_of_sub ep
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have flo := add_fin fi fm (by
    have := abs_add_le (val hi) (val (l - e)); linarith only [this, ai, am, bm, hl, e2, big])
  have fup := add_fin fi fp (by
    have := abs_add_le (val hi) (val (l + e)); linarith only [this, ai, ap, bp, hl, e2, big])
  have vlo := add_val flo
  have vup := add_val fup
  rw [dlo] at flo vlo
  rw [dup] at fup vup
  -- the distance of `U·2^-ε`
  have N := rpow_near (hε.trans (by linarith only [w1]))
  have hUa : |U| ≤ val hi + 1 / 2 ^ 28 := by
    have := abs_sub_abs_le_abs_sub U (val hi + val l)
    rw [abs_sub_comm] at this
    have h2 := abs_add_le (val hi) (val l)
    rw [abs_of_nonneg (by linarith only [i1] : 0 ≤ val hi)] at h2
    linarith only [this, h2, hU, hl]
  have hD : |U * (2 : ℝ) ^ (-ε) - U| ≤ 67 / 100 * (val hi * val w) + 1 / 2 ^ 80 := by
    rw [show U * (2 : ℝ) ^ (-ε) - U = U * ((2 : ℝ) ^ (-ε) - 1) by ring, abs_mul]
    calc |U| * |(2 : ℝ) ^ (-ε) - 1| ≤ (val hi + 1 / 2 ^ 28) * (7 / 10 * (95 / 100 * val w)) :=
          mul_le_mul hUa (N.trans (by linarith only [hε])) (abs_nonneg _) (by linarith only [i1])
      _ = 665 / 1000 * (val hi * val w) + 1 / 2 ^ 28 * (665 / 1000) * val w := by ring
      _ ≤ _ := by
        have := mul_nonneg (by linarith only [i1] : 0 ≤ val hi) w0
        linarith only [this, w1]
  set V := U * (2 : ℝ) ^ (-ε)
  have hwn := mul_nonneg (by linarith only [i1] : 0 ≤ val hi) w0
  have hU' := abs_le.1 hU
  have hD' := abs_le.1 hD
  have em' := abs_le.1 em
  have ep' := abs_le.1 ep
  have hww : val hi * val w ≤ 4 * (1 / 2 ^ 55) := mul_le_mul i2 w1 w0 (by norm_num)
  have m1 : val hi + val (l - e) ≤ V := by
    linarith only [em'.2, bm, hl, e2, e1, hU'.2, hD'.1, hwn, i1]
  have m2 : V ≤ val hi + val (l + e) := by
    linarith only [ep'.1, bp, hl, e2, e1, hU'.1, hD'.2, hwn, i1]
  have r1 := Model.roundAt_mono fmt m1
  have r2 := Model.roundAt_mono fmt m2
  rw [← vlo] at r1
  rw [← vup, ← heq] at r2
  have hl' := abs_le.1 hl
  exact ⟨flo, le_antisymm r1 r2, by linarith only [hU'.2, hD'.1, hww, hl'.1, i1],
    by linarith only [hU'.1, hD'.2, hww, hl'.2, i2]⟩

/-! ## The exponential -/

/-- The index of the table of `2^(j/256)`. -/
private theorem idx {w j : ℕ} (h : ((BitVec.ofNat 64 w).setWidth 32).toNat % 256 = j) :
    ((BitVec.ofNat 64 w) &&& 255#64) <<< 1 = BitVec.ofNat 64 (2 * j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 255 % 2 ^ 64 = 2 ^ 8 - 1 from rfl, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  omega

private theorem wW : (Fin64 (d64 wW1) ∧ val (d64 wW1) = 1 / 2 ^ 75) ∧
    (Fin64 (d64 wW2) ∧ val (d64 wW2) = 1 / 2 ^ 67) := by
  have h1 := of_decodes (w := wW1) (q := 1 / 2 ^ 75) (by decide +kernel)
  have h2 := of_decodes (w := wW2) (q := 1 / 2 ^ 67) (by decide +kernel)
  exact ⟨⟨h1.1, by rw [h1.2]; norm_num⟩, ⟨h2.1, by rw [h2.2]; norm_num⟩⟩

/-- A product `|x|·2^-k`. -/
private theorem scaled {x c : Binary64} (fx : Fin64 x) (fc : Fin64 c) {q : ℝ} (vc : val c = q)
    (q0 : 1 / 2 ^ 80 ≤ q) (q1 : q ≤ 1) (x1 : 1 / 2 ^ 135 ≤ |val x|) (x2 : |val x| ≤ 2 ^ 64) :
    Fin64 (ExecFloat.Binary.abs x * c) ∧
      |val x| * q * (1 - 1 / 2 ^ 52) ≤ val (ExecFloat.Binary.abs x * c) ∧
      val (ExecFloat.Binary.abs x * c) ≤ |val x| * q * (1 + 1 / 2 ^ 52) := by
  have fa := abs_fin fx
  have va := val_abs fx
  have hq : 0 < q := lt_of_lt_of_le (by positivity) q0
  have h0 : 0 ≤ |val x| * q := mul_nonneg (abs_nonneg _) hq.le
  have e : val (ExecFloat.Binary.abs x) * val c = |val x| * q := by rw [va, vc]
  have hb : |val x| * q ≤ 2 ^ 64 * 1 := mul_le_mul x2 q1 hq.le (by norm_num)
  have fm := mul_fin fa fc (by rw [e, abs_of_nonneg h0]; exact big90 (hb.trans (by norm_num)))
  have hz : 1 / 2 ^ 135 * (1 / 2 ^ 80) ≤ |val x| * q := mul_le_mul x1 q0 (by positivity) (abs_nonneg _)
  have er := err_rel (roundAt_err (val (ExecFloat.Binary.abs x) * val c)) (by
    rw [e, abs_of_nonneg h0]; exact le_trans (by
      rw [one_div_mul_one_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hz)
  rw [← mul_val fm, e, abs_of_nonneg h0] at er
  have := abs_le.1 er
  exact ⟨fm, by linarith only [this.1, h0], by linarith only [this.2, h0]⟩

set_option maxRecDepth 100000 in
/-- **The exponential and the test.** -/
private theorem ddE_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {y P Pe : Binary64} (fy : Fin64 y) (fP : Fin64 P) (fQ : Fin64 Pe) (hP : |val P| < 1012)
    (hP0 : 1 / 2 ^ 135 ≤ |val P|) (hQ : |val Pe| ≤ |val P| / 2 ^ 51) (y1 : 1 / 2 ^ 70 ≤ |val y|)
    (y2 : |val y| ≤ 2 ^ 64) {X : ℝ} (d1 : |val P + val Pe - X| ≤ 9 / 10 * (|val y| * (1 / 2 ^ 75)))
    (d2 : |val P + val Pe - X| ≤ 9 / 10 * (|val P| * (1 / 2 ^ 67)))
    (heq : val (ddE E y P Pe).1 = val (ddE E y P Pe).2) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ddE E y P Pe).1) +
        ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (P + d64 wSH44)) >>> 8) <<< 52)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ddE E y P Pe).1) +
        ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (P + d64 wSH44)) >>> 8) <<< 52)).toNat : Binary64) =
        Model.roundAt fmt ((2 : ℝ) ^ X) ∧ |X| ≤ 1013 := by
  -- the reduction and the table
  obtain ⟨n, hn1, hn2, fa, va, hna, hmod⟩ := p1_red fP hP
  obtain ⟨k, j, hj, hn, hidx, hsc⟩ := p1_bits _ (toNatBits_lt64 (P + d64 wSH44)) n hmod
  obtain ⟨hlen, hT⟩ := p0Tab_spec hE
  obtain ⟨fh, ft, h1, h2, h3, -, -⟩ := hT j hj
  have hτ := ddExp_spec hE' hj
  -- the arguments
  have hX : |X| ≤ 1013 := by
    have := abs_sub (val P + val Pe) (val P + val Pe - X)
    rw [sub_sub_cancel] at this
    have h5 := abs_add_le (val P) (val Pe)
    linarith only [this, h5, d2, hP, hQ]
  have ha : |val (P - (P + d64 wSH44 - d64 wSH44))| ≤ 1 / 512 := by rw [va]; exact hna
  have ha0 : val (P - (P + d64 wSH44 - d64 wSH44)) = 0 ∨
      1 / 2 ^ 140 ≤ |val (P - (P + d64 wSH44 - d64 wSH44))| := by
    rcases eq_or_ne n 0 with h0 | h0
    · right; rw [va, h0, Int.cast_zero, zero_div, sub_zero]; exact le_trans (by norm_num) hP0
    · have g : 1 / 512 ≤ |val P| := by
        have : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
        have h4 := abs_sub_abs_le_abs_sub (n / 256 : ℝ) (val P)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256), abs_sub_comm] at h4
        linarith only [this, h4, hna]
      obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fP) (-9) (by
        rw [show (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 by norm_num]; exact g)
      have e : val (P - (P + d64 wSH44 - d64 wSH44)) = ((m - n * 2 ^ 53 : ℤ) : ℝ) / 2 ^ 61 := by
        rw [va, hm, show (-9 : ℤ) - 52 = -61 by norm_num]; push_cast
        rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num]; ring
      rcases eq_or_ne (m - n * 2 ^ 53) 0 with h5 | h5
      · left; rw [e, h5]; simp
      · right
        have : (1 : ℝ) ≤ |((m - n * 2 ^ 53 : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h5
        rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 61), le_div_iff₀ (by positivity)]
        exact le_trans (by norm_num) this
  have hb : |val Pe| ≤ 1 / 2 ^ 41 := by linarith only [hQ, hP]
  -- the width
  obtain ⟨⟨fc1, vc1⟩, ⟨fc2, vc2⟩⟩ := wW
  obtain ⟨fw1, l1, u1⟩ := scaled fy fc1 vc1 (by norm_num) (by norm_num) (le_trans (by norm_num) y1) y2
  obtain ⟨fw2, l2, u2⟩ := scaled fP fc2 vc2 (by norm_num) (by norm_num) hP0 (by linarith only [hP])
  unfold ddE at heq ⊢
  simp only [] at heq ⊢
  rw [idx hidx, ← BitVec.ofNat_add, tabAt_ofNat hlen (by omega) (by norm_num),
    tabAt_ofNat hlen (by omega) (by norm_num)] at heq ⊢
  generalize ExecFloat.Binary.abs y * d64 wW1 = z1 at *
  generalize ExecFloat.Binary.abs P * d64 wW2 = z2 at *
  generalize hw : (if decide (z1 < z2) then z1 else z2) = w at heq ⊢
  have W : Fin64 w ∧ 0 ≤ val w ∧ val w ≤ 1 / 2 ^ 55 ∧ |val P + val Pe - X| ≤ 95 / 100 * val w := by
    have y0 := abs_nonneg (val y)
    have p0 := abs_nonneg (val P)
    have hlt := lt_iff fw1 fw2
    subst hw
    split_ifs with h
    · rw [decide_eq_true_iff, hlt] at h
      exact ⟨fw1, by linarith only [l1, y0], by linarith only [h, u2, hP], by linarith only [l1, d1, y0]⟩
    · exact ⟨fw2, by linarith only [l2, p0], by linarith only [u2, hP], by linarith only [l2, d2, p0]⟩
  obtain ⟨fw, w0, w1, wε⟩ := W
  -- the kernel
  generalize P - (P + d64 wSH44 - d64 wSH44) = a at *
  generalize dh : (SL.run ddOpsE1 [tabW E (2 * j + 1), tabW E (2 * j), a, Pe, w]).getD 7 (SL.word 0) = hi
  generalize dl : (SL.run ddOpsE1 [tabW E (2 * j + 1), tabW E (2 * j), a, Pe, w]).getD 0 (SL.word 0) = l
  obtain ⟨fi, fl, i1, i2, bl, K⟩ := ddExp_err ft fh fa fQ fw h1 h2 h3 hτ ha ha0 hb
    (by rw [abs_of_nonneg w0]; linarith only [w1]) dh dl
  generalize dlo : (SL.run ddOpsE [tabW E (2 * j + 1), tabW E (2 * j), a, Pe, w]).getD 1 (SL.word 0) = lo at *
  generalize dup : (SL.run ddOpsE [tabW E (2 * j + 1), tabW E (2 * j), a, Pe, w]).getD 0 (SL.word 0) = up at *
  have elo : hi + (l - hi * (w + d64 0x3b90000000000000)) = lo := by
    rw [← dlo, splitE, tail_lo, dh, dl, in_w]
  have eup : hi + (l + hi * (w + d64 0x3b90000000000000)) = up := by
    rw [← dup, splitE, tail_up, dh, dl, in_w]
  obtain ⟨flo, vlo, V1, V2⟩ := test fi fl fw i1 i2 bl w0 w1 K wε elo eup heq
  -- `2^X = V·2^k`
  have eV : (2 : ℝ) ^ X = (2 : ℝ) ^ ((j : ℝ) / 256) * ((2 : ℝ) ^ val a * (2 : ℝ) ^ val Pe) *
      (2 : ℝ) ^ (-(val P + val Pe - X)) * 2 ^ k := by
    have e : X = (j : ℝ) / 256 + (val a + val Pe) + -(val P + val Pe - X) + (k : ℝ) := by
      rw [va, hn]; push_cast; ring
    conv_lhs => rw [e]
    rw [Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]
  generalize (2 : ℝ) ^ ((j : ℝ) / 256) * ((2 : ℝ) ^ val a * (2 : ℝ) ^ val Pe) *
    (2 : ℝ) ^ (-(val P + val Pe - X)) = V at *
  have hXl : (2 : ℝ) ^ (-1013 : ℤ) ≤ V * 2 ^ k := by
    rw [← eV, ← Mathri.Real.two_rpow_int]
    exact Mathri.Real.two_rpow_le (by push_cast; linarith only [(abs_le.1 hX).1])
  have hXu : V * 2 ^ k ≤ 2 ^ (1013 : ℤ) := by
    rw [← eV, ← Mathri.Real.two_rpow_int]
    exact Mathri.Real.two_rpow_le (by push_cast; linarith only [(abs_le.1 hX).2])
  have mn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1013 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have s22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have k0 := two_zpow_pos k
  have R := roundAt_mul_two_zpow (v := V) k
    (by rw [abs_of_pos (by linarith only [V1])]; exact s22.trans V1)
    (by rw [abs_of_pos (mul_pos (by linarith only [V1]) k0)]; exact mn.trans hXl)
  rw [← vlo, ← eV] at R
  -- the bounds of `lo·2^k`
  have g1 : (1 : ℝ) / 2 ≤ val lo := by
    have := Model.roundAt_mono fmt V1
    rw [← vlo, roundAt_of_onGrid (x := 1 / 2) (by simpa using onGrid_pow 1 (by norm_num))] at this; exact this
  have g2 : val lo * 2 ^ k ≤ 2 ^ (1013 : ℤ) := by
    rw [← R, eV]
    have := Model.roundAt_mono fmt hXu
    rwa [roundAt_of_onGrid (x := 2 ^ (1013 : ℤ)) (by simpa using onGrid_of_int 1 1013 (by norm_num) (by norm_num))] at this
  have g3 : (2 : ℝ) ^ (-1013 : ℤ) ≤ val lo * 2 ^ k := by
    rw [← R, eV]
    have := Model.roundAt_mono fmt hXl
    rwa [roundAt_of_onGrid (x := 2 ^ (-1013 : ℤ)) (by simpa using onGrid_of_int 1 (-1013) (by norm_num) (by norm_num))] at this
  obtain ⟨fz, vz⟩ := scale_word flo k (s22.trans g1) (mn.trans g3)
    (g2.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  rw [hsc]
  exact ⟨fz, by rw [vz, R], hX⟩

/-! ## The stage -/

private theorem pow_or {a b : BitVec 64} (h : (a ||| b) = 0#64) : a = 0#64 ∧ b = 0#64 := by
  constructor <;> (ext i; have hi := congrArg (fun v => v[i]) h; simp only [BitVec.getElem_or,
    BitVec.getElem_zero, Bool.or_eq_false_iff] at hi; simp [hi])

set_option maxRecDepth 100000 in
/-- **The stage.** Where the flag is `0`, the value is `RN(2^(y·log2 x))`. -/
theorem ddRun_spec {T E : List (BitVec 64)} (hT : ddTabOK T = true) (hE : p0TabOK E = true)
    (hE' : ddExpOK E = true) {x y : Binary64} (fx : Fin64 x) (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x)
    (hx1 : val x ≠ 1) (fy : Fin64 y) (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2 ^ 64)
    (h : (ddRun T E x y).2 = 0#64) :
    Fin64 (ddRun T E x y).1 ∧
      val (ddRun T E x y).1 = Model.roundAt fmt ((2 : ℝ) ^ (val y * Real.logb 2 (val x))) ∧
      |val y * Real.logb 2 (val x)| ≤ 1013 := by
  have hpos : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) hx
  have hL : Real.logb 2 (val x) ≠ 0 :=
    Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) hpos hx1
  have H := ddIn_spec hT fx hx
  unfold ddRun at h ⊢
  simp only [] at h ⊢
  obtain ⟨h1, h2⟩ := pow_or h
  have q1 : ExecFloat.Binary.toNatBits (ddE E y (ddP T x y).1 (ddP T x y).2).1 =
      ExecFloat.Binary.toNatBits (ddE E y (ddP T x y).1 (ddP T x y).2).2 := by
    by_contra hc
    rw [ite_eq_right] at h1
    · exact absurd h1 (by decide)
    · rw [decide_eq_true_iff]; intro h3; apply hc
      have := congrArg BitVec.toNat h3
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
        Nat.mod_eq_of_lt (toNatBits_lt64 _)] at this
  have q2 := p1_cond (x := (ddP T x y).1) (by
    by_contra hc
    rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hc)] at h2
    exact absurd h2 (by decide))
  -- the logarithm and the product
  generalize dt : (SL.run ddOps1 [(ddIn T x).2.2, (ddIn T x).2.1, (ddIn T x).1, y]).getD 6 (SL.word 0) = t
  generalize dl : (SL.run ddOps1 [(ddIn T x).2.2, (ddIn T x).2.1, (ddIn T x).1, y]).getD 0 (SL.word 0) = l
  obtain ⟨ft, fl, bl, t1, t2, E1, E2⟩ := ddLog_spec hL H fy y2 dt dl
  have eP : (ddP T x y).1 = y * (t + l) := by
    unfold ddP; simp only []; rw [splitP, tail_P, dt, dl, in_y]
  have eQ : (ddP T x y).2 = ExecFloat.Binary.fma y (l - ((t + l) - t))
      (ExecFloat.Binary.fma y (t + l) (-(y * (t + l)))) := by
    unfold ddP; simp only []; rw [splitP, tail_Q, dt, dl, in_y]
  obtain ⟨fP, fQ, m1, m2, m3⟩ := ddMul_spec ft fl fy bl t1 t2 y1 y2 rfl rfl eP.symm (by rw [eP]) eQ.symm
  obtain ⟨-, hP⟩ := q2
  generalize (ddP T x y).1 = P at *
  generalize (ddP T x y).2 = Pe at *
  set lx := Real.logb 2 (val x)
  have y0 := abs_nonneg (val y)
  -- the error of the exponent
  have D : |val P + val Pe - val y * lx| ≤ |val P| / 2 ^ 100 + |val y| * |val t + val l - lx| := by
    rw [← abs_mul, show val P + val Pe - val y * lx =
      (val P + val Pe - val y * (val t + val l)) + val y * (val t + val l - lx) by ring]
    exact (abs_add_le _ _).trans (by linarith only [m1])
  have n1 := mul_le_mul_of_nonneg_left E1 y0
  have n2 := mul_le_mul_of_nonneg_left E2 y0
  have n3 : |val y| * (3 / 4 / 2 ^ 67 * |lx|) = 3 / 4 / 2 ^ 67 * |val y * lx| := by rw [abs_mul]; ring
  rw [n3] at n2
  have n4 : |val y * lx| ≤ |val P| + |val Pe| + |val P + val Pe - val y * lx| := by
    have a1 := abs_sub (val P + val Pe) (val P + val Pe - val y * lx)
    rw [sub_sub_cancel] at a1
    linarith only [a1, abs_add_le (val P) (val Pe)]
  have p0 := abs_nonneg (val P)
  -- `|P| ≤ 1200·|y|`
  have n5 : |val P| ≤ 1200 * |val y| := by
    have a1 : |val P + val Pe| ≤ |val P| / 2 ^ 100 + |val y| * |val t + val l| := by
      have := abs_le_of_sub m1; rw [abs_mul] at this; linarith only [this]
    have a2 := abs_sub_abs_le_abs_sub (val P) (-val Pe)
    rw [sub_neg_eq_add, abs_neg] at a2
    have a3 : |val y| * |val t + val l| ≤ |val y| * 1102 :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith only [bl, t1])) y0
    linarith only [a1, a2, a3, m2, p0, y0]
  exact ddE_spec hE hE' fy fP fQ hP m3 m2 y1 y2
    (by linarith only [D, n1, n5, y0])
    (by
      have : |val P + val Pe - val y * lx| ≤ |val P| / 2 ^ 100 + 3 / 4 / 2 ^ 67 * |val y * lx| := by
        linarith only [D, n2]
      linarith only [this, n4, m2, p0])
    (by rw [← ExecFloat.Binary.ofNatBits_toNatBits (ddE E y P Pe).1, q1,
      ExecFloat.Binary.ofNatBits_toNatBits])

end Mathri.Pow.F64.Dd
