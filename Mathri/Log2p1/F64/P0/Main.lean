/-
The main arm of the binary64 `log2p1_p0`, `|x| ≥ 2^-40` (`main_spec`): `h + (l + RN(c·K))` with
`X + T = 1 + x` (`Mathri.Log1p.log1pT_spec`), `c = RN(T/X)` (`0` from `2^1022` on) and `(h, l)` the
kernel of `log2_p0` on `X` (`Mathri.Log2.l64MainB_spec`): within `0.57·2^-54·|log2(1 + x)|`
before its last rounding, as `|log2(1 + x)| ≥ 2^-41`.
-/
module

public import Mathri.Log2p1.F64.P0.Fn
public import Mathri.Log2p1.F64.P0.Err
public import Mathri.Log2p1.Spec
public import Mathri.Log2.F64.Spec
public import Mathri.Log2.F64.Kernel
import Mathri.Log2.F64.P0.Kernel
import Mathri.Log2.F64.P0.NoFma.Kernel
import Mathri.Log1p.F64.P0.Red
import Mathri.Log2p1.F64.Consts
import Mathri.Log2p1.Real
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Atan.F64.CoreW

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The main path -/

/-- A positive normal `X` needs no scaling. -/
theorem pre_norm {X : Binary64} (hX : Fin64 X) (h : 1 / 2 ^ 53 ≤ val X) :
    l64Pre X = (X, d64 w1024, 0#64) := by
  have hw := toNatBits_lt64 X
  have hn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)).toNat =
      ExecFloat.Binary.toNatBits X := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  unfold l64Pre
  split_ifs with hs
  · exfalso
    rw [hn, show wMinN.toNat = 2 ^ 52 from rfl] at hs
    have hs' : ExecFloat.Binary.toNatBits X % 2 ^ 63 < 2 ^ 52 :=
      lt_of_le_of_lt (Nat.mod_le _ _) hs
    have k := sp64_abs_le_of hX (c := 2 ^ 52) (by norm_num) hs'
    have hm : max (wordAbs (2 ^ 52)) (1 / 2 ^ 55) ≤ 1 / 2 ^ 54 := by unfold wordAbs; norm_num
    have := (abs_le.1 (k.trans hm)).2
    linarith only [this, h]
  · rfl

/-- `|log(1 + x)| ≥ 2^-41` for `|x| ≥ 2^-40`. -/
theorem lg_ge {x : ℝ} (hx : -1 < x) (h : 1 / 2 ^ 40 ≤ |x|) :
    1 / 2 ^ 41 ≤ |Real.log (1 + x)| := by
  refine le_trans ?_ (abs_log_one_add_ge hx)
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

set_option maxRecDepth 8000 in
/-- **The main path**, for `-1 + 2^-53 ≤ x` and `|x| ≥ 2^-40`. -/
theorem main_spec (nf : Bool) {W : L64Words}
    (hB : L64BodyOK (lp0Body nf W) (1 / 2 ^ 55) (1 / 256)) (htab : l64TabOK W.R W.Lh W.Ll = true)
    {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h40 : 1 / 2 ^ 40 ≤ |val x|)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (lp0Main nf W x) ∧
      |val (lp0Main nf W x) - log2p1R (val x)| ≤ ulp (log2p1R (val x)) := by
  obtain ⟨fK, vK, -, -, -, -, -, kB, k1, k2⟩ := kConsts
  have cK : |val (d64 wKh)| ≤ 2 := by rw [vK, abs_le]; constructor <;> norm_num
  have hLg := lg_ge (by linarith only [h1]) h40
  obtain ⟨fX, fT, hsum, hX0, hT⟩ := Mathri.Log1p.log1pT_spec hx h1 hn
  unfold lp0Main
  dsimp only
  set X := (Mathri.Log1p.log1pT x).1
  set T := (Mathri.Log1p.log1pT x).2
  have hXp : 0 < val X := lt_of_lt_of_le (by norm_num) hX0
  obtain ⟨g1, g2, e1, e2, -⟩ := l64MainB_spec (by norm_num) (by norm_num) hB htab fX hXp
  have hlam := abs_logb2_le64 fX hXp
  rw [pre_norm fX hX0] at g1 g2 e1 e2
  set h := (l64KerB (lp0Body nf W) W X (d64 w1024)).1
  set l := (l64KerB (lp0Body nf W) W X (d64 w1024)).2
  set lb := Real.logb 2 (val X)
  have hl0 : 0 ≤ |lb| := abs_nonneg _
  have bl : |val l| ≤ |lb| / 2 ^ 7 := by
    have := mul_le_mul_of_nonneg_right
      (show (3 / 2 * (1 / 256) + 1 / 2 ^ 30 : ℝ) ≤ 1 / 2 ^ 7 by norm_num) hl0
    linarith only [this, e2]
  -- `ε = T/X`, `c = RN(ε)`
  set ε := val T / val X with hεd
  have hε : |ε| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hT]
  -- `c = RN(ε)`, or `0` from `2^1022` on
  set T' := if (absW x).toNat < 0x7fd0000000000000 then T else d64 wZero64 with hT'
  have hc : Fin64 (T' / X) ∧ |val (T' / X) - ε| ≤ 1 / 2 ^ 52 / 2 ^ 53 + 1 / 2 ^ 200 := by
    by_cases hb : (absW x).toNat < 0x7fd0000000000000
    · rw [hT', ite_eq_left_of_eq_true _ _ (eq_true hb)]
      obtain ⟨fc, vc⟩ := div_ok fT fX hXp.ne' (by rw [← hεd]; linarith only [hε])
      refine ⟨fc, ?_⟩
      rw [vc]; exact (rnB hε).1
    · rw [hT', ite_eq_right_of_eq_false _ _ (eq_false hb)]
      obtain ⟨f0, v0⟩ := sp64_zero64
      obtain ⟨fc, vc⟩ := div_ok f0 fX hXp.ne' (by rw [v0]; norm_num)
      refine ⟨fc, ?_⟩
      rw [vc, v0, zero_div, Model.roundAt_zero fmt, zero_sub, abs_neg]
      -- `|ε| ≤ 2^-1022`: `X = x ≥ 2^1022`, `T = 1`
      rw [sp64_absW] at hb
      have hb' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000 := by omega
      have hXx : val X = val x := by
        show val (Mathri.Log1p.log1pT x).1 = val x
        unfold Mathri.Log1p.log1pT; simp only [sp64_absW, hb', ↓reduceIte]
      have hT1 : val T = 1 := by
        show val (Mathri.Log1p.log1pT x).2 = 1
        unfold Mathri.Log1p.log1pT; simp only [sp64_absW, hb', ↓reduceIte]
        exact wOne64_spec.2
      have k := word_ge hx (c := 0x7fd0000000000000) (by norm_num) hb
      have hw : wordAbs 0x7fd0000000000000 = 2 ^ 1022 := by unfold wordAbs; norm_num
      rw [hw] at k
      have hxp : 2 ^ 1022 ≤ val x := by
        rcases abs_cases (val x) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at k
        · exact k
        · nlinarith only [k, h1]
      rw [hεd, hT1, hXx, abs_div, abs_one, abs_of_pos (by linarith only [hxp]),
        div_le_iff₀ (by linarith only [hxp])]
      nlinarith only [hxp]
  obtain ⟨fc, ec⟩ := hc
  set c := val (T' / X)
  have bc : |c| ≤ 1 / 2 ^ 52 + (1 / 2 ^ 52 / 2 ^ 53 + 1 / 2 ^ 200) := by
    have := abs_sub_abs_le_abs_sub c ε; linarith only [this, ec, hε]
  have bc' : |c| ≤ 1 / 2 ^ 51 := by linarith only [bc]
  -- `q = RN(c·K)`
  have bq0 : |c * val (d64 wKh)| ≤ 1 / 2 ^ 50 := by
    have := pmc (x := c) rfl cK; linarith only [this, bc']
  obtain ⟨fq, vq⟩ := mul_ok fc fK (by linarith only [bq0])
  obtain ⟨eq, bq⟩ := rnB bq0
  rw [← vq] at eq bq
  set q := val (T' / X * d64 wKh)
  -- `m = RN(l + q)`
  have b5 : |val l + q| ≤ |lb| / 2 ^ 7 + 1 / 2 ^ 49 := by
    have := abs_add_le (val l) q; linarith only [this, bl, bq]
  obtain ⟨fm, vm⟩ := add_ok g2 fq (by linarith only [b5, hlam])
  obtain ⟨em, bm⟩ := rnB b5
  rw [← vm] at em bm
  set m := val (l + T' / X * d64 wKh)
  have bh : |val h| ≤ 2 * |lb| := by
    have k := abs_add_le (val h + val l - lb) (lb - val l)
    rw [show val h + val l - lb + (lb - val l) = val h by ring] at k
    have k3 := abs_sub lb (val l)
    have : (11 / 10 * (1 / 2 ^ 55) + 1 / 2 ^ 80 : ℝ) * |lb| ≤ |lb| / 2 := by
      have := mul_le_mul_of_nonneg_right
        (show (11 / 10 * (1 / 2 ^ 55) + 1 / 2 ^ 80 : ℝ) ≤ 1 / 2 by norm_num) hl0
      linarith only [this]
    linarith only [this, k, k3, bl, e1, hl0]
  obtain ⟨fy, vy⟩ := add_ok g1 fm (by
    have := abs_add_le (val h) m; linarith only [this, bh, bm, hlam])
  refine ⟨fy, ?_⟩
  rw [vy]; apply lp_faith
  -- the real error
  have hε1 : 0 < 1 + ε := by have := abs_le.1 hε; linarith only [this.1]
  have hsplit : Real.log (1 + val x) = Real.log (val X) + Real.log (1 + ε) := by
    rw [← Real.log_mul hXp.ne' hε1.ne']
    congr 1
    rw [hεd, mul_add, mul_one, mul_div_cancel₀ _ hXp.ne', hsum]
  have hlb : lb = Real.log (val X) * iL2 := by unfold lb Real.logb iL2; ring
  have hL : log2p1R (val x) = lb + Real.log (1 + ε) * iL2 := by rw [lp_eq, hsplit, hlb]; ring
  have ht : |Real.log (1 + ε) - (ε - ε ^ 2 / 2)| ≤ |ε| * (1 / 2 ^ 103) :=
    ser2 (x := ε) (by linarith only [hε]) (rem_le (abs_nonneg _) hε (by norm_num))
  have hε2 : ε ^ 2 ≤ 1 / 2 ^ 104 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg ε) hε 2).trans (by norm_num)
  have hd : |Real.log (1 + ε) - ε| ≤ 1 / 2 ^ 104 := by
    have k := abs_le.1 ht
    have := abs_le.1 hε
    rw [abs_le]; constructor <;> linarith only [k.1, k.2, hε2, hε, sq_nonneg ε]
  have iL0 : 0 < iL2 := by linarith only [k1]
  have hl1 : |Real.log (1 + ε) * iL2| ≤ 1 / 2 ^ 50 := by
    rw [abs_mul, abs_of_pos iL0]
    have := abs_sub_abs_le_abs_sub (Real.log (1 + ε)) ε
    have hb : |Real.log (1 + ε)| ≤ 1 / 2 ^ 51 := by linarith only [this, hd, hε]
    have := mul_le_mul hb k2 iL0.le (by norm_num)
    linarith only [this]
  have hlam' : |lb| ≤ |log2p1R (val x)| + 1 / 2 ^ 50 := by
    have := abs_sub (log2p1R (val x)) (Real.log (1 + ε) * iL2)
    rw [show log2p1R (val x) - Real.log (1 + ε) * iL2 = lb by rw [hL]; ring] at this
    linarith only [this, hl1]
  have hL2 : 1 / 2 ^ 41 * (1442 / 1000) ≤ |log2p1R (val x)| := by
    rw [lp_eq, abs_mul, abs_of_pos iL0]
    exact mul_le_mul hLg k1 (by norm_num) (abs_nonneg _)
  have key : val h + m - log2p1R (val x) =
      (m - (val l + q)) + (val h + val l - lb) + (q - c * val (d64 wKh)) +
        c * (6497320848556798 / 2 ^ 52 - iL2) + (c - ε) * iL2 -
        (Real.log (1 + ε) - ε) * iL2 := by
    rw [hL, vK]; ring
  rw [key]
  have t4 : |c * (6497320848556798 / 2 ^ 52 - iL2)| ≤ |c| * (1 / 2 ^ 55) := pmc rfl kB
  have t5 : |(c - ε) * iL2| ≤ (1 / 2 ^ 52 / 2 ^ 53 + 1 / 2 ^ 200) * (1443 / 1000) := by
    rw [abs_mul, abs_of_pos iL0]; exact mul_le_mul ec k2 iL0.le (by positivity)
  have t6 : |(Real.log (1 + ε) - ε) * iL2| ≤ 1 / 2 ^ 104 * (1443 / 1000) := by
    rw [abs_mul, abs_of_pos iL0]; exact mul_le_mul hd k2 iL0.le (by positivity)
  have q1 := abs_le.1 em
  have q2 := abs_le.1 e1
  have q3 := abs_le.1 eq
  have q4 := abs_le.1 t4
  have q5 := abs_le.1 t5
  have q6 := abs_le.1 t6
  rw [abs_le]
  constructor <;>
    linarith only [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, bc',
      hlam', hL2, hl0]

end Mathri.Log2p1
