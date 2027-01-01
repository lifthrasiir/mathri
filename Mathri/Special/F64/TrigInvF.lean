/-
The reciprocal of a double-double in any rounding mode, with FMA, faithful in the directed modes:
`ivF m h l ≈ 1/(h + l)`. With `D = RM(h + l)` and `e` its error, `q = RM(1/D)` and the remainder
`t = ((1 - q·D) - q·e)·q`, `q + t` is within `2^-88` of `1/(D + e)`, relatively (`iv_pair`), and
`Mathri.F64.fixDD` rounds it faithfully (`iv_faithful`). `sec` and `csc` end with it.
-/
module

public import Mathri.F64.ModeDD
public import Mathri.F64.ModeDiv
public import Mathri.F64.ModeOut
public import Mathri.F64.ModeEnds
public import Mathri.IR.Mode64
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1/(h + l)` in the mode `m`. -/
noncomputable def ivF (m : Mode) (h l : Binary64) : Binary64 :=
  let D := ExecFloat.Binary.add h l m
  let e := ExecFloat.Binary.sub l (ExecFloat.Binary.sub D h m) m
  let q := ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) D m
  let r := ExecFloat.Binary.fma (-q) D (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) m
  fixDD m q (ExecFloat.Binary.mul (ExecFloat.Binary.fma (-q) e r m) q m)

/-- `ivF`, on `[l, h, …]`. -/
def ivIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "1/(h + l): D = h + l and its error e, q = 1/D and t the rest of the quotient.") <|
    .let_ "D" (.add64 (v# 1) (v# 0))
  (.let_ "e" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  (.let_ "q" (.div64 (.f64 0x3ff0000000000000) (v# 1))
  (.let_ "nr" (.fma64 (.neg64 (v# 0)) (v# 2) (.f64 0x3ff0000000000000))
  (.let_ "t" (.mul64 (.fma64 (.neg64 (v# 1)) (v# 2) (v# 0)) (v# 1))
  (.let_ "q1" (v# 2) (.let_ "t1" (v# 1) fixDDIR))))))

theorem ivIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (h l : Binary64) (ρ : Env Γ) :
    ivIR.evalM m pool (.cons l (.cons h ρ)) = ivF m h l := by
  simp only [ivIR, Exp.evalM, Env.get, fixDDIR_evalM, ivF]

/-- The errors, on real numbers, all times `D`: `Q = q·D`, `E = e/D`. -/
theorem iv_real {Q E r n T : ℝ} (hQ : |Q - 1| ≤ 1 / 2 ^ 51) (hE : |E| ≤ 1 / 2 ^ 45)
    (hr : |r - (1 - Q)| ≤ 1 / 2 ^ 100) (hn : |n - (r - Q * E)| ≤ 1 / 2 ^ 92) (hT : |T - n * Q| ≤ 1 / 2 ^ 92) :
    |Q + T - 1 / (1 + E)| ≤ 1 / 2 ^ 88 ∧ |T| ≤ 1 / 2 ^ 42 := by
  have hE1 := abs_le.1 hE
  have h1E : (1 : ℝ) / 2 ≤ 1 + E := by linarith only [hE1.1, show (1 : ℝ) / 2 ^ 45 ≤ 1 / 2 by norm_num]
  have e1 : |(Q - 1) * E| ≤ 1 / 2 ^ 51 * (1 / 2 ^ 45) := by
    rw [abs_mul]; exact mul_le_mul hQ hE (abs_nonneg _) (by norm_num)
  have bn : |n| ≤ 1 / 2 ^ 43 := by
    have e : n = (n - (r - Q * E)) + (r - (1 - Q)) - (Q - 1) - (Q - 1) * E - E := by ring
    have a1 := abs_sub ((n - (r - Q * E)) + (r - (1 - Q)) - (Q - 1) - (Q - 1) * E) E
    have a2 := abs_sub ((n - (r - Q * E)) + (r - (1 - Q)) - (Q - 1)) ((Q - 1) * E)
    have a3 := abs_sub ((n - (r - Q * E)) + (r - (1 - Q))) (Q - 1)
    have a4 := abs_add_le (n - (r - Q * E)) (r - (1 - Q))
    rw [← e] at a1
    linarith only [a1, a2, a3, a4, hn, hr, hQ, hE, e1]
  have e2 : |n * (Q - 1)| ≤ 1 / 2 ^ 43 * (1 / 2 ^ 51) := by
    rw [abs_mul]; exact mul_le_mul bn hQ (abs_nonneg _) (by norm_num)
  have e3 : |E * E / (1 + E)| ≤ 1 / 2 ^ 89 := by
    rw [abs_div, abs_of_pos (by linarith only [h1E] : 0 < 1 + E), div_le_iff₀ (by linarith only [h1E]), abs_mul]
    have := mul_le_mul hE hE (abs_nonneg _) (by norm_num)
    linarith only [this, h1E]
  constructor
  · have e : Q + T - 1 / (1 + E) = (T - n * Q) + n * (Q - 1) + (n - (r - Q * E)) + (r - (1 - Q)) -
        (Q - 1) * E - E * E / (1 + E) := by
      have : 1 + E ≠ 0 := by linarith only [h1E]
      field_simp; ring
    rw [e]
    have a1 := abs_sub ((T - n * Q) + n * (Q - 1) + (n - (r - Q * E)) + (r - (1 - Q)) - (Q - 1) * E)
      (E * E / (1 + E))
    have a2 := abs_sub ((T - n * Q) + n * (Q - 1) + (n - (r - Q * E)) + (r - (1 - Q))) ((Q - 1) * E)
    have a3 := abs_add_le ((T - n * Q) + n * (Q - 1) + (n - (r - Q * E))) (r - (1 - Q))
    have a4 := abs_add_three (T - n * Q) (n * (Q - 1)) (n - (r - Q * E))
    linarith only [a1, a2, a3, a4, hT, hn, hr, e1, e2, e3]
  · have e : T = (T - n * Q) + n * (Q - 1) + n := by ring
    have a := abs_add_three (T - n * Q) (n * (Q - 1)) n
    rw [← e] at a
    linarith only [a, hT, e2, bn]

private theorem rel {x z : ℝ} (h : |x - z| ≤ 2 * u * |z| + 2 * η) : |x - z| ≤ 1 / 2 ^ 52 * |z| + 1 / 2 ^ 300 := by
  have h1 : 2 * η ≤ 1 / 2 ^ 300 := by unfold η; norm_num
  rw [u_eq] at h; linarith only [h, h1]

/-- **Faithful in the directed modes**, for `h + l` near `s`. -/
theorem iv_faithful {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {w h l : Binary64} {s e B : ℝ}
    (H : NearDD w h l s e B) (hB : B ≤ 1 / 2 ^ 55 - 1 / 2 ^ 59) (h0 : 1 / 2 ^ 61 ≤ |s|) (h1 : |s| ≤ 1) :
    Fin64 (ivF m h l) ∧ |val (ivF m h l) - 1 / s| ≤ ulp (1 / s) := by
  have hs : 0 < |s| := lt_of_lt_of_le (by positivity) h0
  have big : (2 : ℝ) ^ 200 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big1 : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) big
  have hv := H.hv.trans (mul_le_mul_of_nonneg_right hB hs.le)
  have hl := H.hl
  -- `D` and `e`
  have V1 := abs_le_of_sub hv
  have V0 := abs_sub_abs_le_abs_sub s (val h + val l)
  rw [abs_sub_comm] at V0
  have hh := abs_sub (val h + val l) (val l)
  rw [add_sub_cancel_right] at hh
  have hh' := abs_add_le (val h) (val l)
  obtain ⟨fD, vD⟩ := addM_spec m H.fh H.fl (by linarith only [V1, h1, big1, hs])
  have eD := rel (by rw [vD]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.add h l m) - (val h + val l)| ≤ _)
  have g := onGrid_neg (f2s_first_onGrid m (onGrid_val H.fh) (onGrid_val H.fl)
    (by linarith only [hl, V0, hv, hh', hs]) (le_trans (by
      rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      (by linarith only [hl, V0, hv, hh', hs, h0] : (1 : ℝ) / 2 ^ 62 ≤ |val h|)))
  rw [neg_sub, ← vD] at g
  have bD := abs_le_of_sub eD
  have bD0 := abs_sub_abs_le_abs_sub (val h + val l) (val (ExecFloat.Binary.add h l m))
  rw [abs_sub_comm] at bD0
  unfold ivF
  dsimp only
  generalize ExecFloat.Binary.add h l m = D at fD vD eD g bD bD0 ⊢
  have D1 : |val D| ≤ 2 := by linarith only [bD, V1, h1, hs]
  have D0 : 1 / 2 ^ 62 ≤ |val D| := by linarith only [bD0, eD, V0, hv, h0, hs]
  have Dp : 0 < |val D| := lt_of_lt_of_le (by positivity) D0
  have Dn : val D ≠ 0 := abs_pos.1 Dp
  have Ds : 999 / 1000 * |s| ≤ |val D| := by linarith only [bD0, eD, V0, hv, h0, hs]
  have Ds' : |val D| ≤ 1001 / 1000 * |s| := by linarith only [bD, V1, h0, hs]
  obtain ⟨fd, vd⟩ := subM_exact m fD H.fh (by
    have := abs_sub (val D) (val h); linarith only [this, D1, hh, V1, hl, h1, big1, hs]) g
  have e3 : val l - val (ExecFloat.Binary.sub D h m) = val h + val l - val D := by rw [vd]; ring
  obtain ⟨fe, ve⟩ := subM_err m H.fl fd (by
    rw [e3, abs_sub_comm]; linarith only [eD, V1, h1, big1, hs])
  replace ve := rel ve
  rw [e3, abs_sub_comm (val h + val l)] at ve
  generalize ExecFloat.Binary.sub l (ExecFloat.Binary.sub D h m) m = e' at fe ve ⊢
  have be := abs_le_of_sub ve
  rw [abs_sub_comm (val h + val l)] at be
  have be' : |val e'| ≤ 1 / 2 ^ 46 * |val D| := by linarith only [be, eD, V1, Ds, h0, hs]
  have es : |val D + val e' - s| ≤ 1 / 2 ^ 55 * |s| := by
    have t := abs_add_le (val e' - (val h + val l - val D)) (val h + val l - s)
    rw [show val e' - (val h + val l - val D) + (val h + val l - s) = val D + val e' - s by ring] at t
    linarith only [t, ve, eD, V1, hv, h0, hs]
  -- `q`
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at v1
  have i0 : 1 / 2 ≤ |1 / val D| := by
    rw [abs_div, abs_one, le_div_iff₀ Dp]; linarith only [D1]
  have i1 : |1 / val D| ≤ 2 ^ 62 := by
    rw [abs_div, abs_one, div_le_iff₀ Dp]; linarith only [D0]
  obtain ⟨fq, vq⟩ := divM_relErr m f1 fD Dn (by
    rw [v1]; refine le_trans ?_ i0
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    (by rw [v1]; exact i1.trans (le_trans (by norm_num) big))
  rw [v1, u_eq] at vq
  generalize ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) D m = q at fq vq ⊢
  have bq := abs_le_of_sub vq
  have bq2 : |val q| ≤ 2 ^ 63 := by linarith only [bq, i1, i0]
  have bq0 : 1 / 4 ≤ |val q| := by
    have := abs_sub_abs_le_abs_sub (1 / val D) (val q); rw [abs_sub_comm] at this
    linarith only [this, vq, i0]
  have hQ : |val q * val D - 1| ≤ 1 / 2 ^ 51 := by
    have e : val q * val D - 1 = (val q - 1 / val D) * val D := by rw [sub_mul, div_mul_cancel₀ 1 Dn]
    rw [e, abs_mul]
    refine (mul_le_mul_of_nonneg_right vq (abs_nonneg _)).trans ?_
    rw [mul_assoc, ← abs_mul, div_mul_cancel₀ 1 Dn, abs_one]; norm_num
  have fmq := neg_fin fq
  have vmq := val_neg fq
  -- the remainder
  have er : val (-q) * val D + val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) =
      1 - val q * val D := by rw [vmq, v1]; ring
  have hQ' : |1 - val q * val D| ≤ 1 / 2 ^ 51 := by rw [abs_sub_comm]; exact hQ
  obtain ⟨fr, vr⟩ := fmaM_val m fmq fD f1 (by rw [er]; exact hQ'.trans (le_trans (by norm_num) big1))
  rw [er] at vr
  have hr := rel (by rw [vr]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.fma (-q) D (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) m) - (1 - val q * val D)| ≤ _)
  generalize ExecFloat.Binary.fma (-q) D (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) m = r at fr hr ⊢
  have br := abs_le_of_sub hr
  have hqe : val q * val e' = val q * val D * (val e' / val D) := by field_simp
  have hE : |val e' / val D| ≤ 1 / 2 ^ 46 := by rw [abs_div, div_le_iff₀ Dp]; exact be'
  have bQ : |val q * val D| ≤ 1 + 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub (val q * val D) 1; rw [abs_one] at this; linarith only [this, hQ]
  have bqe : |val q * val e'| ≤ 101 / 100 * (1 / 2 ^ 46) := by
    rw [hqe, abs_mul]
    exact (mul_le_mul bQ hE (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have en : val (-q) * val e' + val r = val r - val q * val e' := by rw [vmq]; ring
  have bn0 : |val r - val q * val e'| ≤ 1 / 2 ^ 45 := (abs_sub _ _).trans (by linarith only [br, hQ', bqe])
  obtain ⟨fn, vn⟩ := fmaM_val m fmq fe fr (by rw [en]; exact bn0.trans (le_trans (by norm_num) big1))
  rw [en] at vn
  have hn := rel (by rw [vn]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.fma (-q) e' r m) - (val r - val q * val e')| ≤ _)
  generalize ExecFloat.Binary.fma (-q) e' r m = n at fn hn ⊢
  have bn := abs_le_of_sub hn
  have bnq : |val n * val q| ≤ 1 / 2 ^ 44 * |val q| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [bn, bn0]) (abs_nonneg _)
  obtain ⟨ft, vt⟩ := mulM_spec m fn fq (by linarith only [bnq, bq2, big])
  have ht := rel (by rw [vt]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.mul n q m) - val n * val q| ≤ _)
  generalize ExecFloat.Binary.mul n q m = t at ft ht ⊢
  -- together, times `D`
  have hT : |val t * val D - val n * (val q * val D)| ≤ 1 / 2 ^ 92 := by
    rw [show val t * val D - val n * (val q * val D) = (val t - val n * val q) * val D by ring, abs_mul]
    have a := mul_le_mul_of_nonneg_right ht (abs_nonneg (val D))
    have b : |val n * val q| * |val D| ≤ 1 / 2 ^ 44 * (1 + 1 / 2 ^ 51) := by
      have c := bQ
      rw [abs_mul] at c
      have := mul_le_mul_of_nonneg_right bnq (abs_nonneg (val D))
      rw [mul_assoc] at this
      exact this.trans (mul_le_mul_of_nonneg_left c (by norm_num))
    linarith only [a, b, D1]
  obtain ⟨r1, r2⟩ := iv_real (Q := val q * val D) (E := val e' / val D) (r := val r) (n := val n)
    (T := val t * val D) hQ (hE.trans (by norm_num)) (by linarith only [hr, hQ'])
    (by rw [← hqe]; linarith only [hn, bn0]) hT
  have Sn : val D + val e' ≠ 0 := by
    intro h; rw [h, zero_sub, abs_neg] at es; linarith only [es, hs]
  have eS : 1 / (1 + val e' / val D) = val D / (val D + val e') := by
    field_simp
  rw [eS] at r1
  have sn : s ≠ 0 := abs_pos.1 hs
  have pair : |val q + val t - 1 / s| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |1 / s| := by
    have a : |val q + val t - 1 / (val D + val e')| ≤ 1 / 2 ^ 88 * (1001 / 999 * |1 / s|) := by
      have e : val q + val t - 1 / (val D + val e') =
          (val q * val D + val t * val D - val D / (val D + val e')) * (1 / val D) := by field_simp
      rw [e, abs_mul]
      refine mul_le_mul r1 ?_ (abs_nonneg _) (by norm_num)
      rw [abs_div, abs_div, abs_one, mul_one_div, div_le_div_iff₀ Dp hs]
      linarith only [Ds, hs]
    have b : |1 / (val D + val e') - 1 / s| ≤ 10001 / 10000 * (1 / 2 ^ 55) * |1 / s| := by
      have e : 1 / (val D + val e') - 1 / s = (s - (val D + val e')) / (val D + val e') * (1 / s) := by
        field_simp
      rw [e, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have c := abs_sub_abs_le_abs_sub s (val D + val e')
      rw [abs_sub_comm] at c
      rw [abs_div, div_le_iff₀ (abs_pos.2 Sn), abs_sub_comm]
      linarith only [c, es, hs]
    have c := abs_sub_le (val q + val t) (1 / (val D + val e')) (1 / s)
    linarith only [a, b, c, abs_nonneg (1 / s)]
  have i2 : 1 ≤ |1 / s| := by rw [abs_div, abs_one, le_div_iff₀ hs]; linarith only [h1]
  have tq : |val t| ≤ |val q| / 4 := by
    have a : |val n| ≤ 1 / 2 ^ 44 := by linarith only [bn, bn0]
    have b := abs_le_of_sub ht
    linarith only [b, bnq, bq0]
  refine fixDD_faithful hm fq ft (le_trans ?_ bq0) (bq2.trans ?_) tq (le_trans ?_ i2) pair
  · rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [show (2 : ℝ) ^ 63 = 2 ^ (63 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)

end Mathri.Special.F64
