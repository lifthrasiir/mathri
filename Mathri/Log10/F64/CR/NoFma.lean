/-
The FMA-free variant of the correctly rounded binary64 `log10`, as `log`'s
(`Mathri.Log.F64.CR.NoFma`): the kernel of `log2` without FMA (`Mathri.Log2.l64dKer`, within
`37·2^-69·|log2 x|` with `|l| ≤ 2^-12·|log2 x|`), the product by `log10 2` without FMA of `log10_p0`
(`Mathri.Log10.F64.NoFma.Err`), kept as a head and a tail, and Ziv's test:

    (h, l) = log2's kernel without FMA
    h1 = hi(h, 27),  rh = h1·c                       exact
    d  = l·LH + (h·cr + (h - h1)·c)
    e  = RN(|rh|·2^-61)
    lb = rh + (d - e),  ub = rh + (d + e)            the same word: lb = RN(log10 x)
    otherwise                                        `cr`'s accurate path

`rh + d` is within `117·2^-69·|log10 x|` of `log10 x` (`Mathri.Log10.lg_sumN`: `37` from the kernel,
`64 + 16` from the roundings of `l·LH` and of the tail), and `|d| ≤ 2^-12·|log2 x|`, so a width of
`2^-61·|rh|` (`256` units) covers the error and the roundings of `d ∓ e` (`Mathri.Sinh.ziv_e`).
With FMA the product and the test share one rounding, and `2^-63` suffices
(`Mathri.Log10.F64.Fn`). Correctly rounded under the axiom `Mathri.TMD.log10_tmd` (`lgnCRFn_spec`).
-/
module

public import Mathri.Log2.F64.CR.NoFma
public import Mathri.Log10.F64.CR.Spec
public import Mathri.Log10.F64.NoFma.Core
import Mathri.Log10.Real
public import Mathri.Sinh.F64.CR.Ziv
public import Mathri.Exp2.F64.IN.Fast

@[expose] public section

namespace Mathri.Log10

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Sin Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sinh (wE61 wE61_spec ziv_e)

set_option exponentiation.threshold 2000

/-! ## The fast path without FMA -/

/-- The two ends of Ziv's test: `rh + (d ∓ e)`, `e = RN(|rh|·2^-61)`. -/
def lgnZivF (h l : Binary64) : Binary64 × Binary64 :=
  let q := lgHeadD h l
  let e := Mathri.Exp2.absF q.1 * d64 wE61
  (q.1 + (q.2 - e), q.1 + (q.2 + e))

/-- `cr`'s main path without FMA, for an accurate path `acc` on a word. -/
def lgnCRMainF (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if lgPowT.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) then
    ExecFloat.Binary.ofNatBits (lgPowK.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat
  else
    let p := l64Pre x
    let r := l64dKer W p.1 p.2.1
    let z := lgnZivF r.1 r.2
    if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z.1) ^^^
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z.2)).toNat then
      acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1) ||| p.2.2)
    else z.1

/-- The real-number side of the test: with `rh + d` within `117·2^-69·|ℓ|` of `ℓ = y·Λ`, `|d|` at
most `2^-12·|y|` and `e` within `u·|rh|·2^-61 + η` of `|rh|·2^-61`, `e` covers the error and the
roundings of `d ∓ e`. -/
private theorem lgn_cover {y Λ rh d e : ℝ} (hΛ1 : 30102 / 100000 < Λ) (hΛ2 : Λ < 30104 / 100000)
    (hy : 1 / 2 ^ 54 ≤ |y|) (hy1 : |y| ≤ 1074)
    (hs : |rh + d - y * Λ| ≤ (37 / 2 ^ 69 + 1 / 2 ^ 12 / 2 ^ 51 + 1 / 2 ^ 65) * |y * Λ|)
    (hd : |d| ≤ 1 / 2 ^ 12 * |y|)
    (he : |e - |rh| * (1 / 2 ^ 61)| ≤ 1 / 9007199254740992 * |(|rh| * (1 / 2 ^ 61))| + 1 / 2 ^ 200) :
    0 ≤ e ∧ e ≤ 1 ∧ |rh| ≤ 2 ^ 41 ∧
      (37 / 2 ^ 69 + 1 / 2 ^ 12 / 2 ^ 51 + 1 / 2 ^ 65) * |y * Λ| + (|d| + e) / 2 ^ 53 +
        1 / 2 ^ 200 ≤ e := by
  set Y := |y| with hYd
  have hY0 : 0 ≤ Y := abs_nonneg y
  have hP : |y * Λ| = Y * Λ := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < Λ by linarith only [hΛ1])]
  rw [hP] at hs ⊢
  have hP1 : 30102 / 100000 * Y ≤ Y * Λ := by nlinarith only [hΛ1, hY0]
  have hP2 : Y * Λ ≤ 30104 / 100000 * Y := by nlinarith only [hΛ2, hY0]
  set P := Y * Λ
  clear_value P Y
  have hr0 : 0 ≤ |rh| := abs_nonneg rh
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |rh| * (1 / 2 ^ 61))] at he
  obtain ⟨he1, he2⟩ := abs_le.1 he
  -- `|rh|` against `P`
  have k1 : |y * Λ - rh| ≤ |rh + d - y * Λ| + |d| := by
    have := abs_sub d (rh + d - y * Λ)
    rwa [show d - (rh + d - y * Λ) = y * Λ - rh by ring, add_comm] at this
  have k2 := abs_sub_abs_le_abs_sub (y * Λ) rh
  have k3 := abs_sub_abs_le_abs_sub rh (y * Λ)
  have k4 : |rh - y * Λ| = |y * Λ - rh| := abs_sub_comm _ _
  have hrh1 : |rh| ≤ P + P / 2 ^ 60 + Y / 2 ^ 12 := by
    linarith only [k1, k3, k4, hP, hs, hd, hP1, hY0]
  have hrh2 : P - P / 2 ^ 60 - Y / 2 ^ 12 ≤ |rh| := by
    linarith only [k1, k2, hP, hs, hd, hP1, hY0]
  refine ⟨by linarith only [he1, hrh2, hy, hP1], by linarith only [he2, hrh1, hy1, hP2],
    by linarith only [hrh1, hy1, hP2], ?_⟩
  have hd0 := abs_nonneg d
  linarith only [he1, he2, hrh1, hrh2, hd, hy, hP1, hY0]

set_option maxRecDepth 8000 in
/-- **Ziv's test without FMA**: when the two ends are the same word, `lb = RN(y·log 2)`. -/
theorem lgnZiv {h l : Binary64} {y : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hk : |val h + val l - y| ≤ 37 / 2 ^ 69 * |y|) (hl : |val l| ≤ 1 / 2 ^ 12 * |y|)
    (hy : y = 0 ∨ 1 / 2 ^ 54 ≤ |y|) (hy1 : |y| ≤ 1074)
    (heq : (lgnZivF h l).1 = (lgnZivF h l).2) :
    Fin64 (lgnZivF h l).1 ∧ val (lgnZivF h l).1 = Model.roundAt fmt (y * Real.logb 10 2) := by
  obtain ⟨fE, vE⟩ := wE61_spec
  unfold lgnZivF at heq ⊢
  dsimp only at heq ⊢
  rcases hy with hy0 | hy
  · -- `y = 0`: every part is zero
    rw [hy0, abs_zero, mul_zero] at hk hl
    have l0 : val l = 0 := abs_nonpos_iff.1 hl
    have h0 : val h = 0 := abs_nonpos_iff.1 (by simpa [l0] using hk)
    obtain ⟨f1, v1, f7, v7⟩ := lgHeadD_zero fh fl h0 l0
    obtain ⟨fab, vab⟩ := Mathri.Exp2.absF_spec f1
    obtain ⟨f8, v8⟩ := z_mul fab fE (by rw [vab, v1, abs_zero, zero_mul])
    obtain ⟨f9, v9⟩ := z_sub f7 f8 (by rw [v7, v8, sub_zero])
    obtain ⟨f10, v10⟩ := z_add f1 f9 (by rw [v1, v9, add_zero])
    exact ⟨f10, by rw [v10, hy0, zero_mul, roundAt_of_onGrid onGrid_zero]⟩
  have hy0 := abs_nonneg y
  obtain ⟨frh, fd, E, hd13, brh⟩ := lgHeadD_spec fh fl hk hl hy hy1
  have hd : |val (lgHeadD h l).2| ≤ 1 / 2 ^ 12 * |y| :=
    hd13.trans (mul_le_mul_of_nonneg_right (by norm_num) hy0)
  -- `e`
  obtain ⟨fab, vab⟩ := Mathri.Exp2.absF_spec frh
  have bab : |val (Mathri.Exp2.absF (lgHeadD h l).1)| ≤ 2000 := by rw [vab, abs_abs]; exact brh
  obtain ⟨fe, ee, -⟩ := rn_mul fab fE bab (by rw [vE, abs_of_pos (by norm_num)]) (by norm_num)
  rw [vab, vE] at ee
  obtain ⟨c0, c1, cH, cm⟩ := lgn_cover Mathri.Log10.lg2_gt Mathri.Log10.lg2_lt hy hy1 E hd
    (weaken_η ee)
  exact ziv_e frh fd fe E c0 c1 (hd.trans (by linarith only [hy1, hy0])) cH cm
    (congrArg val heq)

/-- **`cr`'s main path without FMA is correctly rounded.** -/
private theorem lgnCRMainF_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : LgAccSpec acc) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (lgnCRMainF W acc x) ∧ val (lgnCRMainF W acc x) = Model.roundAt fmt (Real.logb 10 (val x)) := by
  obtain ⟨fh, fl, hrel, hlr, hy0⟩ := l64dMain_ok hI hx hpos
  have hy1 := abs_logb2_le64 hx hpos
  unfold lgnCRMainF
  dsimp only
  split_ifs with hp hb
  · exact lgPow_hit_round hx hpos hp
  · exact hA x hx hpos
  · rw [Mathri.Log10.logb10_eq]
    exact lgnZiv fh fl hrel hlr hy0 hy1 (eq_of_xor hb)

/-! ## The program -/

/-- `cr`'s main path without FMA, for an accurate path program on the word on top of the
context. -/
def lgnCRMainIR (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .f64] .f64 :=
  .note (.rem "x = 10^k (k = 0..22): the result is k, from a table indexed by the exponent") <|
  .note (.rem "field modulo 128.") <|
  .ite (.eq (.table "" lgPowT (.trunc (.shr (v# 0) 52))) (v# 0))
    (.ofBits64 (.table "" lgPowK (.trunc (.shr (v# 0) 52))))
  (.note (.rem "Subnormal x: scale by 2^52 (xp) and adjust the constant a.") <|
   .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
    (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2)
        (.f64 w2p52)) (v# 2))
    -- [x', a, ux, x]
    (.note (.rem "\nh + l ~ log2(x), without FMA.") <|
     .unpack (names := ["h", "l"]) (l64dKerIR W)
    -- [l, h, x', a, ux, x]
    (.note (.rem "Times log10(2) without FMA: rh = h1*c exactly (h1: high part of h; c: high") <|
     .note (.rem "part of log10(2)). d is the rest of the product.") <|
     .let_ "h1" (hiIR (v# 1) 27)
    -- [h1, l, h, x', a, ux, x]
    (.let_ "rh" (.mul64 (v# 0) (.f64 wLgHa))
    -- [rh, h1, l, h, x', a, ux, x]
    (.let_ "d" (.add64 (.mul64 (v# 2) (.f64 wLgH))
        (.add64 (.mul64 (v# 3) (.f64 wLgHb)) (.mul64 (.sub64 (v# 3) (v# 1)) (.f64 wLgHa))))
    -- [d, rh, h1, l, h, x', a, ux, x]
    (.note (.rem "\nZiv's test with e = |rh| * 2^-61: if both ends rh + (d -+ e) round") <|
     .note (.rem "to the same number, it is the result.") <|
     .let_ "e" (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
        (.f64 wE61))
    -- [e, d, rh, h1, l, h, x', a, ux, x]
    (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
    -- [lb, e, d, rh, h1, l, h, x', a, ux, x]
    (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    -- [ub, lb, e, d, rh, h1, l, h, x', a, ux, x]
    (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
      (.note (.rem "Else the accurate path on xp's word, sign bit set if x was scaled.") <|
       .let_ "xw" (.or (.bits64 (v# 8))
          (.ite (.ult (v# 10)
            (.word wMinN)) (.word 0x8000000000000000#64) (.word 0#64)))
        (acc _))
      (v# 1)))))))))))

private theorem lgnCRMainIR_eval (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (x : Binary64) :
    (lgnCRMainIR W acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      lgnCRMainF W accF x := by
  unfold AccIR64 at hacc
  have hT : lgPowT.length = 128 := rfl
  have hK : lgPowK.length = 128 := rfl
  simp only [lgnCRMainIR, lgnCRMainF, lgnZivF, lgHeadD, hiIR, Mathri.Exp2.absF, l64Pre,
    Exp.evalP, l64dKerIR_eval, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq, hacc, hT, hK, lgPowI]
  by_cases hp : lgPowT.getD ((BitVec.setWidth 32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) >>> 52)).toNat
      % 128) 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) <;> simp only [hp, ↓reduceIte]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte] <;> rfl

/-- `cr` without FMA, as a function. -/
def lgnCRFn (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, l64ShellIR (lgnCRMainIR W acc)⟩

/-- **`cr` without FMA is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem lgnCRFn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : LgAccSpec accF) (name : String) :
    Log10Spec64CR (lgnCRFn W acc name).run := by
  rw [show (lgnCRFn W acc name).run = l64Shell (lgnCRMainF W accF) from
    funext (fun x => l64ShellIR_eval (fun x => lgnCRMainIR_eval W hacc x) x)]
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  rw [l64Shell_pos _ hx hpos]
  exact lgnCRMainF_spec hI hA hx hpos

end Mathri.Log10
