/-
`asmCrF`, `acmCrF` and `atmCrF` return NaN or the result rounded in the mode.
-/
module

public import Mathri.Asinh.F64.AnyMode.CrSpec
import Mathri.Asinh.F64.AnyMode.CrSeries
public import Mathri.Log.F64.CR.FastData
public import Mathri.Asinh.F64.AnyMode.CrGen
public import Mathri.Promise.AltDir64
import Mathri.F64.ModeZiv
import Mathri.F64.ModeOut
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.CrAny

open Mathri Mathri.IR Mathri.F64 Mathri.Log Mathri.Asinh Mathri.Log.F64.CR
  Mathri.Asinh.F64.AnyMode.CrGen FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `2^-40`. -/
def wCraTiny : BitVec 64 := 0x3d70000000000000#64
/-- The word of `1 + 2^-16`. -/
def wCraOne : BitVec 64 := 0x3ff0001000000000#64
/-- The word of `1`. -/
def wCraUnit : BitVec 64 := 0x3ff0000000000000#64

/-! ## The programs run the models -/

theorem asmCrFn_runM (P : LFWords) (cE : Nat) (name : String) (m : Mode) (x : Binary64) :
    (asmCrFn P cE name).runM m x = asmCrF m P cE x := by
  unfold asmCrFn asmCrF Fn1D.runM asmCrIR asinhTIR fmsNIR resNIR asmT asmOne craInv craInvIR
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, craLnIR_evalM, craOddIR_evalM,
    decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]

theorem acmCrFn_runM (P : LFWords) (cE : Nat) (name : String) (m : Mode) (x : Binary64) :
    (acmCrFn P cE name).runM m x = acmCrF m P cE x := by
  unfold acmCrFn acmCrF Fn1D.runM acmCrIR acoshTIR fmsNIR resNIR acmT acmR acmTwo craInv craInvIR
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, craLnIR_evalM, decide_eq_true_eq,
    Bool.false_eq_true, ↓reduceIte]
  rfl

theorem atmCrFn_runM (P : LFWords) (cE : Nat) (name : String) (m : Mode) (x : Binary64) :
    (atmCrFn P cE name).runM m x = atmCrF m P cE x := by
  unfold atmCrFn atmCrF Fn1D.runM atmCrIR atanhTIR fnmaNIR resNIR atmT
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, craLnIR_evalM, craOddIR_evalM,
    decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]

/-! ## The tables -/

private theorem hcE : decodes wCE2 (2 * ((33 : ℚ) / 8) / 2 ^ 53) = true := by
  show decodes wCE2 _ = true
  decide +kernel

private theorem lnT (m : Mode) (neg : Bool) {th tl : Binary64} {T : ℝ} (fh : Fin64 th)
    (fl : Fin64 tl) (hT : 0 < T) (h : |val th + val tl - T| ≤ T / 2 ^ 90)
    (htl : |val tl| ≤ val th / 2 ^ 47) (h1 : 1 / 4 ≤ val th) (h2 : val th ≤ 2 ^ 1022)
    (hY : 1 / 2 ^ 9 ≤ |Real.log T|) :
    craLn m FastData.P wCE2 neg th tl = altNaN64 ∨
      IsRound m ((if neg then -1 else 1) * Real.log T) (craLn m FastData.P wCE2 neg th tl) :=
  cra_ln m FastData.all FastData.poly hcE neg fh fl hT h htl h1 h2 hY

/-- A double-double near `T ≥ 1 + 2^-8` meets what `lnT` needs. -/
private theorem lnT' (m : Mode) (neg : Bool) {th tl : Binary64} {T : ℝ} (fh : Fin64 th)
    (fl : Fin64 tl) (h : |val th + val tl - T| ≤ T / 2 ^ 90)
    (htl : |val tl| ≤ val th / 2 ^ 47) (h2 : val th ≤ 2 ^ 1022) (hT : 1 + 1 / 2 ^ 8 ≤ T) :
    craLn m FastData.P wCE2 neg th tl = altNaN64 ∨
      IsRound m ((if neg then -1 else 1) * Real.log T) (craLn m FastData.P wCE2 neg th tl) := by
  have T1 : 1 ≤ T := le_trans (le_add_of_nonneg_right (by positivity)) hT
  have h1 : 1 / 4 ≤ val th := by
    have a := (abs_le.1 h).1
    have b := (abs_le.1 htl).2
    linarith only [a, b, T1]
  have hY : 1 / 2 ^ 9 ≤ |Real.log T| := by
    have a := Real.log_le_log (by norm_num) hT
    have b := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + 1 / 2 ^ 8 by norm_num)
    have c : (1 : ℝ) / 2 ^ 9 ≤ 1 - (1 + 1 / 2 ^ 8)⁻¹ := by norm_num
    exact ((c.trans b).trans a).trans (le_abs_self _)
  exact lnT m neg fh fl (lt_of_lt_of_le one_pos T1) h htl h1 h2 hY

/-! ## Past `2^25` -/

/-- `√(a² + s) - a` against `s/(2a)`, `s = ±1`. -/
private theorem sqrt_far {a s : ℝ} (ha : 2 ≤ a) (hs : |s| = 1) :
    |√(a ^ 2 + s) - a - s / (2 * a)| ≤ 1 / (2 * a ^ 3) := by
  have a0 : 0 < a := by linarith only [ha]
  have s1 := (abs_le.1 hs.le)
  have a4 : 4 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) ha 2; linarith only [this]
  set r := √(a ^ 2 + s) with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r ^ 2 = a ^ 2 + s := Real.sq_sqrt (by linarith only [a4, s1.1])
  have ra : 0 < r + a := by linarith only [r0, a0]
  have key : (r - a) * (r + a) = s := by linear_combination r2
  have d : r - a = s / (r + a) := by rw [eq_div_iff ra.ne']; exact key
  have e : r - a - s / (2 * a) = -(s * (r - a)) / ((r + a) * (2 * a)) := by
    have h1 : r + a ≠ 0 := ra.ne'
    rw [← key]; field_simp; ring
  have db : |r - a| ≤ 1 / a := by
    rw [d, abs_div, hs, abs_of_pos ra]
    exact one_div_le_one_div_of_le a0 (by linarith only [r0])
  rw [e, abs_div, abs_neg, abs_mul, hs, one_mul,
    abs_of_pos (show 0 < (r + a) * (2 * a) by positivity)]
  have den : 2 * a ^ 2 ≤ (r + a) * (2 * a) := by
    have := mul_le_mul_of_nonneg_right (show a ≤ r + a by linarith only [r0])
      (show 0 ≤ 2 * a by positivity)
    linarith only [this, show a * (2 * a) = 2 * a ^ 2 by ring]
  refine (div_le_div₀ (by positivity) db (by positivity) den).trans_eq ?_
  field_simp

/-- `th = 2a` and `q = craInv th`, near `1/(2a)`. -/
private theorem far (m : Mode) {a : Binary64} (fa : Fin64 a) (h1 : 2 ^ 25 ≤ val a)
    (h2 : val a ≤ 2 ^ 1021) :
    Fin64 (ExecFloat.Binary.add a a m) ∧ val (ExecFloat.Binary.add a a m) = 2 * val a ∧
      Fin64 (craInv m (ExecFloat.Binary.add a a m)) ∧
      |val (craInv m (ExecFloat.Binary.add a a m)) - 1 / (2 * val a)| ≤ val a / 2 ^ 92 ∧
      |val (craInv m (ExecFloat.Binary.add a a m))| ≤ 1 / val a := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at v1
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h1
  have e1022 : (2 : ℝ) ^ 1022 = 2 * 2 ^ 1021 := by rw [pow_succ]; ring
  have g : OnGrid (val a + val a) := by
    obtain ⟨n, e, h, hn, he⟩ := onGrid_val fa
    exact ⟨n, e + 1, by rw [h, zpow_add_one₀ (by norm_num)]; ring, hn, by omega⟩
  have big : |val a + val a| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_pos (by linarith only [a0]),
      show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast _ _]
    have : (2 : ℝ) ^ 1022 ≤ 2 ^ 1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [this, h2, e1022]
  obtain ⟨ft, vt⟩ := addM_exact m fa fa big g
  rw [← two_mul] at vt
  have t0 : 0 < 2 * val a := by linarith only [a0]
  have lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |1 / (2 * val a)| := by
    rw [abs_of_pos (by positivity), zpow_neg,
      show (2 : ℝ) ^ (1022 : ℤ) = 2 ^ 1022 from zpow_natCast _ _, one_div]
    exact inv_anti₀ t0 (by linarith only [h2, e1022])
  have hi : |1 / (2 * val a)| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_pos (by positivity)]
    have : 1 / (2 * val a) ≤ 1 := by
      rw [div_le_one t0]
      linarith only [h1, show (1 : ℝ) ≤ 2 ^ 25 by norm_num]
    exact this.trans (one_le_zpow₀ (by norm_num) (by norm_num))
  obtain ⟨fq, vq⟩ := divM_spec m f1 ft (by rw [vt]; exact t0.ne') (by rw [v1, vt]; exact hi)
  rw [v1, vt] at vq
  have e50 : 2 ^ 50 ≤ val a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    exact le_trans (by norm_num) this
  have q0 : 0 < 1 / (2 * val a) := by positivity
  have hsm : 2 ^ 500 ≤ val a → 1 / (2 * val a) ≤ val a / 2 ^ 92 := fun h => by
    rw [div_le_div_iff₀ t0 (by positivity), one_mul]
    have h2 := mul_le_mul h h (by positivity) a0.le
    have e : val a * (2 * val a) = 2 * (val a * val a) := by ring
    rw [e]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left h2 zero_le_two)
  have half : 1 / (2 * val a) + 1 / (2 * val a) = 1 / val a := by field_simp; ring
  refine ⟨ft, vt, ?_⟩
  unfold craInv
  split_ifs
  · have r := roundAtM_relErr m lo
    rw [← vq, abs_of_pos q0,
      show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num] at r
    have c : 1 / 2 ^ 52 * (1 / (2 * val a)) ≤ val a / 2 ^ 92 := by
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have e : val a * (2 ^ 52 * (2 * val a)) = 2 ^ 53 * val a ^ 2 := by ring
      rw [e]
      linarith only [mul_le_mul_of_nonneg_left e50 (show (0 : ℝ) ≤ 2 ^ 53 by norm_num)]
    have d : 1 / 2 ^ 52 * (1 / (2 * val a)) ≤ 1 / (2 * val a) :=
      mul_le_of_le_one_left q0.le (by norm_num)
    refine ⟨fq, r.trans c, ?_⟩
    have b := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.div (d64 wOne64)
      (ExecFloat.Binary.add a a m) m)) (1 / (2 * val a))
    rw [abs_of_pos q0] at b
    linarith only [b, r, d, half]
  · rename_i c
    obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    push_cast at v0
    have big : 2 ^ 500 ≤ val a := by
      have w : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add a a m))).toNat =
          ExecFloat.Binary.toNatBits (ExecFloat.Binary.add a a m) := sp64_bits _
      rw [w] at c
      have tp : 0 < val (ExecFloat.Binary.add a a m) := by rw [vt]; exact t0
      have pos : ExecFloat.Binary.toNatBits (ExecFloat.Binary.add a a m) < 2 ^ 63 := by
        by_contra hn
        have hE : 1 ≤ ExecFloat.Binary.toNatBits (ExecFloat.Binary.add a a m) / 2 ^ 52 % 2048 := by
          by_contra h0
          have s := abs_lt_of_word ft (T := 1) le_rfl (by omega)
          rw [abs_of_pos tp, vt] at s
          have l : (2 : ℝ) ^ (((1 : ℕ) : ℤ) - 1023) ≤ 1 :=
            zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
          have big1 : (1 : ℝ) ≤ 2 ^ 25 := by norm_num
          linarith only [s, l, big1, h1]
        exact absurd ((le_abs_of_word ft le_rfl hE).2.2 (not_lt.1 hn)) (not_le.2 tp)
      have k := word_ge ft (c := wCraCut.toNat) (by decide +kernel)
        (by rw [Nat.mod_eq_of_lt pos]; exact c)
      have e : wordAbs wCraCut.toNat = 2 ^ 501 := by unfold wordAbs wCraCut; norm_num
      rw [e, abs_of_pos (by rw [vt]; exact t0), vt, pow_succ] at k
      linarith only [k]
    refine ⟨f0, ?_, ?_⟩
    · rw [v0, zero_sub, abs_neg, abs_of_pos q0]; exact hsm big
    · rw [v0, abs_zero]; positivity

/-- The logarithm of `a + √(a² + s)` past `2^25`, from `th = 2a` and `tl = s·q`. -/
private theorem lnFar (m : Mode) (neg : Bool) {th tl : Binary64} {a s : ℝ} (fh : Fin64 th)
    (fl : Fin64 tl) (h1 : 2 ^ 25 ≤ a) (h2 : a ≤ 2 ^ 1021) (hs : |s| = 1) (vh : val th = 2 * a)
    (vl : |val tl - s / (2 * a)| ≤ a / 2 ^ 92) (vb : |val tl| ≤ 1 / a) :
    craLn m FastData.P wCE2 neg th tl = altNaN64 ∨
      IsRound m ((if neg then -1 else 1) * Real.log (a + √(a ^ 2 + s)))
        (craLn m FastData.P wCE2 neg th tl) := by
  have a2 : 2 ≤ a := le_trans (by norm_num) h1
  have a0 : 0 < a := by linarith only [a2]
  have f := sqrt_far a2 hs
  have p2 : 2 ^ 50 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    exact le_trans (by norm_num) this
  have p4 : 2 ^ 100 ≤ a ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h1 4
    exact le_trans (by norm_num) this
  have c2 : 1 / (2 * a ^ 3) ≤ a / 2 ^ 92 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : a * (2 * a ^ 3) = 2 * a ^ 4 := by ring
    rw [e]
    linarith only [p4]
  have r0 : a - 1 ≤ √(a ^ 2 + s) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := (abs_le.1 hs.le).1
    linarith only [this, a2, show (a - 1) ^ 2 = a ^ 2 - 2 * a + 1 by ring]
  refine lnT' m neg fh fl ?_ ?_ ?_ ?_
  · rw [vh]
    have e : 2 * a + val tl - (a + √(a ^ 2 + s)) =
        (val tl - s / (2 * a)) - (√(a ^ 2 + s) - a - s / (2 * a)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have : a / 2 ^ 92 + a / 2 ^ 92 ≤ (a + √(a ^ 2 + s)) / 2 ^ 90 := by
      linarith only [r0, a2]
    linarith only [vl, f, c2, this]
  · rw [vh]
    refine vb.trans ?_
    rw [div_le_div_iff₀ a0 (by positivity), one_mul]
    have e : 2 * a * a = 2 * a ^ 2 := by ring
    rw [e]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left p2 zero_le_two)
  · rw [vh, show (2 : ℝ) ^ 1022 = 2 * 2 ^ 1021 by rw [pow_succ]; ring]
    linarith only [h2]
  · linarith only [r0, a2, h1, show (4 : ℝ) ≤ 2 ^ 25 by norm_num,
      show (1 : ℝ) / 2 ^ 8 ≤ 1 by norm_num]

/-! ## The odd arms -/

private theorem odd_bounds {f : ℝ → ℝ} {x S : ℝ} (hx : |x| ≤ 1 / 2 ^ 8)
    (h : |f x - (x + x ^ 3 * S)| ≤ |x| ^ 3 / 2 ^ 52) (hS : |S| ≤ 1 / 2) :
    |x| / 2 ≤ |f x| ∧ |f x| ≤ 2 * |x| := by
  have ax := abs_nonneg x
  have X : |x| ^ 3 ≤ |x| / 2 ^ 16 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ax hx 2) ax
    rw [← pow_succ'] at this
    exact this.trans_eq (by ring)
  have m : |x ^ 3 * S| ≤ |x| ^ 3 * (1 / 2) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left hS (pow_nonneg ax 3)
  have a := abs_sub_abs_le_abs_sub (f x) (x + x ^ 3 * S)
  have b := abs_sub_abs_le_abs_sub (x + x ^ 3 * S) (f x)
  rw [abs_sub_comm] at b
  have c := abs_add_le x (x ^ 3 * S)
  have d := abs_sub_abs_le_abs_sub x (-(x ^ 3 * S))
  rw [abs_neg, sub_neg_eq_add] at d
  exact ⟨by linarith only [b, d, h, m, X, ax], by linarith only [a, c, h, m, X, ax]⟩

/-- `S = q0 + z(q1 + z(q2 + z q3))` is small for `z ≤ 2^-16`. -/
private theorem poly_small {q0 q1 q2 q3 x : ℝ} (hx : |x| ≤ 1 / 2 ^ 8) (h0 : |q0| ≤ 17 / 50)
    (h1 : |q1| ≤ 1 / 4) (h2 : |q2| ≤ 1 / 4) (h3 : |q3| ≤ 1 / 4) :
    |q0 + x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3))| ≤ 1 / 2 := by
  have z : |x ^ 2| ≤ 1 / 2 ^ 16 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans (by norm_num)
  have st : ∀ {c t : ℝ}, |c| ≤ 1 / 4 → |t| ≤ 1 / 2 → |c + x ^ 2 * t| ≤ 1 / 4 + 1 / 2 ^ 17 := by
    intro c t hc ht
    have a := abs_add_le c (x ^ 2 * t)
    rw [abs_mul] at a
    have b := mul_le_mul z ht (abs_nonneg _) (by norm_num)
    linarith only [a, b, hc]
  have a := st h2 (h3.trans (by norm_num))
  have b := st h1 (a.trans (by norm_num))
  have c := abs_add_le q0 (x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3)))
  rw [abs_mul] at c
  have d := mul_le_mul z (b.trans (show (1 : ℝ) / 4 + 1 / 2 ^ 17 ≤ 1 / 2 by norm_num))
    (abs_nonneg _) (by norm_num)
  linarith only [c, d, h0]

private theorem oddOK {C : CraPoly} {f : ℝ → ℝ} (q0 q1 q2 q3 : ℚ) (d0 : decodes C.c0 q0 = true)
    (d1 : decodes C.c1 q1 = true) (d2 : decodes C.c2 q2 = true) (d3 : decodes C.c3 q3 = true)
    (b0 : |(q0 : ℝ)| ≤ 17 / 50) (b1 : |(q1 : ℝ)| ≤ 1 / 4) (b2 : |(q2 : ℝ)| ≤ 1 / 4)
    (b3 : |(q3 : ℝ)| ≤ 1 / 4)
    (h : ∀ x : ℝ, |x| ≤ 1 / 2 ^ 8 →
      |f x - (x + x ^ 3 * (q0 + x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3))))| ≤ |x| ^ 3 / 2 ^ 52) :
    OddOK C f where
  con := ⟨q0, q1, q2, q3, d0, d1, d2, d3, b0, b1, b2, b3, h⟩
  lo x hx := (odd_bounds hx (h x hx) (poly_small hx b0 b1 b2 b3)).1
  hi x hx := (odd_bounds hx (h x hx) (poly_small hx b0 b1 b2 b3)).2

/-- The exact polynomial against the one with the rounded constants. -/
private theorem near_poly {f : ℝ → ℝ} {x c0 c1 c2 c3 q0 q1 q2 q3 : ℝ} (hx : |x| ≤ 1 / 2 ^ 8)
    (hf : |f x - (x + x ^ 3 * (c0 + x ^ 2 * (c1 + x ^ 2 * (c2 + x ^ 2 * c3))))| ≤
      |x| ^ 3 / 2 ^ 60)
    (h0 : |c0 - q0| ≤ 1 / 2 ^ 54) (h1 : |c1 - q1| ≤ 1 / 2 ^ 50) (h2 : |c2 - q2| ≤ 1 / 2 ^ 50)
    (h3 : |c3 - q3| ≤ 1 / 2 ^ 50) :
    |f x - (x + x ^ 3 * (q0 + x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3))))| ≤ |x| ^ 3 / 2 ^ 52 := by
  have z : |x ^ 2| ≤ 1 / 2 ^ 16 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans (by norm_num)
  have st : ∀ {d t : ℝ}, |d| ≤ 1 / 2 ^ 50 → |t| ≤ 1 / 2 ^ 49 → |d + x ^ 2 * t| ≤ 1 / 2 ^ 49 := by
    intro d t hd ht
    have a := abs_add_le d (x ^ 2 * t)
    rw [abs_mul] at a
    have b := mul_le_mul z ht (abs_nonneg _) (by norm_num)
    linarith only [a, b, hd]
  have a := st h2 (h3.trans (by norm_num))
  have b := st h1 a
  have e : |(c0 - q0) + x ^ 2 * ((c1 - q1) + x ^ 2 * ((c2 - q2) + x ^ 2 * (c3 - q3)))| ≤
      1 / 2 ^ 53 := by
    have c := abs_add_le (c0 - q0) (x ^ 2 * ((c1 - q1) + x ^ 2 * ((c2 - q2) + x ^ 2 * (c3 - q3))))
    rw [abs_mul] at c
    have d := mul_le_mul z b (abs_nonneg _) (by norm_num)
    linarith only [c, d, h0]
  have s := abs_sub_le (f x) (x + x ^ 3 * (c0 + x ^ 2 * (c1 + x ^ 2 * (c2 + x ^ 2 * c3))))
    (x + x ^ 3 * (q0 + x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3))))
  have t : x + x ^ 3 * (c0 + x ^ 2 * (c1 + x ^ 2 * (c2 + x ^ 2 * c3))) -
      (x + x ^ 3 * (q0 + x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3)))) =
      x ^ 3 * ((c0 - q0) + x ^ 2 * ((c1 - q1) + x ^ 2 * ((c2 - q2) + x ^ 2 * (c3 - q3)))) := by
    ring
  rw [t, abs_mul, abs_pow] at s
  have m := mul_le_mul_of_nonneg_left e (pow_nonneg (abs_nonneg x) 3)
  linarith only [s, m, hf, pow_nonneg (abs_nonneg x) 3]

theorem asinhOdd : OddOK craAsinhP Real.arsinh := by
  refine oddOK (-6004799503160661 / 36028797018963968) (5404319552844595 / 72057594037927936)
    (-6433713753386423 / 144115188075855872) (8756999275442631 / 288230376151711744)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by push_cast; norm_num [abs_le]) (by push_cast; norm_num [abs_le])
    (by push_cast; norm_num [abs_le]) (by push_cast; norm_num [abs_le]) fun x hx => ?_
  push_cast
  exact near_poly hx (arsinh_series hx) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num [abs_le]) (by norm_num [abs_le])

theorem atanhOdd : OddOK craAtanhP Real.artanh := by
  refine oddOK (6004799503160661 / 18014398509481984) (3602879701896397 / 18014398509481984)
    (2573485501354569 / 18014398509481984) (2001599834386887 / 18014398509481984)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by push_cast; norm_num [abs_le]) (by push_cast; norm_num [abs_le])
    (by push_cast; norm_num [abs_le]) (by push_cast; norm_num [abs_le]) fun x hx => ?_
  push_cast
  exact near_poly hx (artanh_series hx) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num [abs_le]) (by norm_num [abs_le])

/-! ## The three functions -/

private theorem wa_tiny : wordAbs wCraTiny.toNat = 1 / 2 ^ 40 := by
  unfold wordAbs wCraTiny; norm_num
private theorem wa_small : wordAbs wCraSmall.toNat = 1 / 2 ^ 8 := by
  unfold wordAbs wCraSmall; norm_num
private theorem wa_mid : wordAbs wCraMid.toNat = 2 ^ 25 := by unfold wordAbs wCraMid; norm_num
private theorem wa_huge : wordAbs wCraHuge.toNat = 2 ^ 1021 := by
  unfold wordAbs wCraHuge; norm_num
private theorem wa_one : wordAbs wCraOne.toNat = 1 + 1 / 2 ^ 16 := by
  unfold wordAbs wCraOne; norm_num
private theorem wa_unit : wordAbs (wCraUnit.toNat - 1) = 1 - 1 / 2 ^ 53 := by
  unfold wordAbs wCraUnit; norm_num

private theorem sign_eq (x : Binary64) (v : ℝ)
    (h : v = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) * |v|) :
    v = (if decide (¬(BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wCraSign.toNat)
      then -1 else 1) * |v| := by
  have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := sp64_bits x
  have es : wCraSign.toNat = 2 ^ 63 := by decide +kernel
  rw [e, es]
  by_cases c : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left c] at h
    rw [decide_eq_false (not_not.2 c)]; simpa using h
  · rw [ite_eq_right c] at h
    rw [decide_eq_true c]; simpa using h

theorem asm_cr64 (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : ¬alt64Cond wCraTiny x)
    (hb : alt64Cond wCraHuge x) :
    asmCrF m FastData.P wCE2 x = altNaN64 ∨
      IsRound m (Real.arsinh (val x)) (asmCrF m FastData.P wCE2 x) := by
  have eax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  unfold alt64Cond at hlo hb
  rw [eax] at hlo hb
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hw
  have t52 : 2 ^ 52 ≤ wCraTiny.toNat := by decide +kernel
  have wt : wCraTiny.toNat ≤ w := not_lt.1 hlo
  have n52 : 2 ^ 52 ≤ w := t52.trans wt
  obtain ⟨fa, -, va, av⟩ := sp64_abs hx n52
  rw [sp64_absW, ← hw] at fa va
  rw [← hw] at av
  have l40 : 1 / 2 ^ 40 ≤ |val x| := by rw [av, ← wa_tiny]; exact sp64_le t52 wt
  have h1021 : |val x| ≤ 2 ^ 1021 := by rw [av, ← wa_huge]; exact sp64_le n52 hb.le
  have sg := sign_eq x (val x) (by
    have := sp64_val_sign hx (hw ▸ n52)
    rw [← hw, ← av] at this; exact this)
  unfold asmCrF
  dsimp only
  rw [eax]
  split_ifs with c1 c2
  · have s : |val x| ≤ 1 / 2 ^ 8 := by rw [av, ← wa_small]; exact sp64_le n52 c1.le
    exact cra_odd m asinhOdd hx l40 s
  all_goals
    set neg := decide (¬(BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wCraSign.toNat)
      with hneg
    set a := (ExecFloat.Binary.ofNatBits w : Binary64) with ha
    have vax : val a = |val x| := by rw [va, av]
    have l8 : 1 / 2 ^ 8 ≤ val a := by
      rw [va, ← wa_small]; exact sp64_le (by decide +kernel) (not_lt.1 c1)
    have flip : Real.arsinh (val x) = (if neg then -1 else 1) * Real.arsinh (val a) := by
      rw [vax]
      conv_lhs => rw [sg]
      cases neg <;> simp [Real.arsinh_neg]
    rw [flip]
  · have u25 : val a ≤ 2 ^ 25 := by rw [va, ← wa_mid]; exact sp64_le n52 c2.le
    obtain ⟨fh, fl, htl, h⟩ := asmT_spec m fa (le_trans (by norm_num) l8) u25
    have r1 : 1 ≤ √(1 + val a ^ 2) := Real.one_le_sqrt.2 (by
      linarith only [sq_nonneg (val a)])
    have r2 : √(1 + val a ^ 2) ≤ 1 + val a := by
      rw [Real.sqrt_le_iff]
      have a0 : 0 ≤ val a := le_trans (by positivity) l8
      exact ⟨by linarith only [a0], by
        linarith only [a0, show (1 + val a) ^ 2 = 1 + 2 * val a + val a ^ 2 by ring]⟩
    have a0 : 0 ≤ val a := le_trans (by positivity) l8
    refine lnT' m neg fh fl (h.trans (div_le_div_of_nonneg_left (by linarith only [a0, r1])
      (by positivity) (by norm_num))) htl ?_ (by linarith only [r1, l8])
    have b := (abs_le.1 h).2
    have c := (abs_le.1 htl).1
    have T : val a + √(1 + val a ^ 2) ≤ 2 ^ 27 := by
      linarith only [r2, u25, show (1 : ℝ) + 2 * 2 ^ 25 ≤ 2 ^ 27 by norm_num]
    have d : (val a + √(1 + val a ^ 2)) / 2 ^ 94 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact T.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have : val (asmT m a).1 ≤ 2 ^ 29 := by
      linarith only [b, c, T, d, show (2 : ℝ) * (2 ^ 27 + 1) ≤ 2 ^ 29 by norm_num]
    exact this.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · have l25 : 2 ^ 25 ≤ val a := by
      rw [va, ← wa_mid]; exact sp64_le (by decide +kernel) (not_lt.1 c2)
    have u : val a ≤ 2 ^ 1021 := by rw [vax]; exact h1021
    obtain ⟨ft, vt, fq, vq, vb⟩ := far m fa l25 u
    have := lnFar m neg (s := 1) ft fq l25 u abs_one vt vq vb
    rw [add_comm (val a ^ 2)] at this
    exact this

theorem acm_cr64 (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : ¬alt64Cond wCraOne x)
    (hb : alt64Cond wCraHuge x) :
    acmCrF m FastData.P wCE2 x = altNaN64 ∨
      IsRound m (Real.arcosh (val x)) (acmCrF m FastData.P wCE2 x) := by
  have eax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  unfold alt64Cond at hlo hb
  rw [eax] at hlo hb
  have eux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := sp64_bits x
  have es : wCraSign.toNat = 2 ^ 63 := by decide +kernel
  have t52 : 2 ^ 52 ≤ wCraOne.toNat := by decide +kernel
  have msign : wCraMid.toNat ≤ 2 ^ 63 := by decide +kernel
  unfold acmCrF
  dsimp only
  rw [eux, es]
  split_ifs with c1 c2
  pick_goal 3
  · exact .inl rfl
  all_goals
    have pos : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      first
      | exact lt_of_lt_of_le c1 msign
      | exact c2
    have e : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
      Nat.mod_eq_of_lt pos
    rw [e] at hlo hb
    have wt : wCraOne.toNat ≤ ExecFloat.Binary.toNatBits x := not_lt.1 hlo
    have n52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x := t52.trans wt
    have vx : val x = wordAbs (ExecFloat.Binary.toNatBits x) := by
      have := sp64_val_sign hx (e.symm ▸ n52)
      rw [e, ite_eq_left pos, one_mul] at this
      exact this
    have lx : 1 + 1 / 2 ^ 16 ≤ val x := by rw [vx, ← wa_one]; exact sp64_le t52 wt
    have x0 : 0 ≤ val x := le_trans (by positivity) lx
    have x1 : 1 ≤ val x := le_trans (le_add_of_nonneg_right (by positivity)) lx
    have sq : 1 / 2 ^ 15 ≤ val x ^ 2 - 1 := by
      have := pow_le_pow_left₀ (by positivity) lx 2
      have k : (1 : ℝ) + 1 / 2 ^ 15 ≤ (1 + 1 / 2 ^ 16) ^ 2 := by norm_num
      linarith only [this, k]
    have rlo : 1 / 2 ^ 8 ≤ √(val x ^ 2 - 1) := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ sq)
      norm_num
    have ch : Real.arcosh (val x) = (if false then -1 else 1) *
        Real.log (val x + √(val x ^ 2 - 1)) := by
      rw [Real.arcosh, ite_eq_right (by simp), one_mul]
    rw [ch]
  · have u25 : val x ≤ 2 ^ 25 := by rw [vx, ← wa_mid]; exact sp64_le n52 c1.le
    obtain ⟨fh, fl, htl, h⟩ := acmT_spec m hx
      (le_trans (add_le_add_right (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 16 ≤ 52))) 1) lx) u25
    have r2 : √(val x ^ 2 - 1) ≤ val x := by
      rw [Real.sqrt_le_iff]
      exact ⟨x0, by linarith only⟩
    have r0 := Real.sqrt_nonneg (val x ^ 2 - 1)
    refine lnT' m false fh fl (h.trans (div_le_div_of_nonneg_left (by linarith only [x0, r0])
      (by positivity) (by norm_num))) htl ?_ (by linarith only [rlo, x1])
    have b := (abs_le.1 h).2
    have c := (abs_le.1 htl).1
    have T : val x + √(val x ^ 2 - 1) ≤ 2 ^ 27 := by
      linarith only [r2, u25, show (2 : ℝ) * 2 ^ 25 ≤ 2 ^ 27 by norm_num]
    have d : (val x + √(val x ^ 2 - 1)) / 2 ^ 94 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact T.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have : val (acmT m x).1 ≤ 2 ^ 29 := by
      linarith only [b, c, T, d, show (2 : ℝ) * (2 ^ 27 + 1) ≤ 2 ^ 29 by norm_num]
    exact this.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · have l25 : 2 ^ 25 ≤ val x := by
      rw [vx, ← wa_mid]; exact sp64_le (by decide +kernel) (not_lt.1 c1)
    have u : val x ≤ 2 ^ 1021 := by rw [vx, ← wa_huge]; exact sp64_le n52 hb.le
    obtain ⟨ft, vt, fq, vq, vb⟩ := far m hx l25 u
    have nq : val (-(craInv m (ExecFloat.Binary.add x x m))) =
        -val (craInv m (ExecFloat.Binary.add x x m)) := val_neg fq
    have := lnFar m false (s := -1) (th := ExecFloat.Binary.add x x m)
      (tl := -(craInv m (ExecFloat.Binary.add x x m))) ft (neg_fin fq)
      l25 u (by rw [abs_neg, abs_one]) vt (by
        rw [nq, neg_div, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]; exact vq)
      (by rw [nq, abs_neg]; exact vb)
    rw [← sub_eq_add_neg] at this
    exact this

/-- Halving a result rounded in the mode. -/
theorem half (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {r : Binary64}
    {Y : ℝ} (h : r = altNaN64 ∨ IsRound m Y r) (h1 : 1 / 2 ^ 9 ≤ |Y|) (h2 : |Y| ≤ 2 ^ 11) :
    ExecFloat.Binary.mul r (d64 wCraHalf) m = altNaN64 ∨
      IsRound m (Y / 2) (ExecFloat.Binary.mul r (d64 wCraHalf) m) := by
  rcases h with rfl | h
  · left
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  right
  obtain ⟨fw, ww⟩ := of_decodes (w := wCraHalf) (q := 1 / 2) (by decide +kernel)
  push_cast at ww
  have g : OnGrid ((2 : ℝ) ^ 11) := by
    have := onGrid_of_int 1 11 (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul, show (2 : ℝ) ^ (11 : ℤ) = 2 ^ 11 by norm_num] at this
  have mono : ∀ {a b : ℝ}, a ≤ b → Model.roundAt fmt a m ≤ Model.roundAt fmt b m :=
    fun h => Model.roundAt_mono fmt h m
  have rb : |Model.roundAt fmt Y m| ≤ 2 ^ 11 := by
    have a := abs_le.1 h2
    have lo := mono a.1
    have hi := mono a.2
    rw [roundAtM_of_onGrid m (onGrid_neg g)] at lo
    rw [roundAtM_of_onGrid m g] at hi
    exact abs_le.2 ⟨lo, hi⟩
  have mx : |Model.roundAt fmt Y m| ≤ maxR := by
    refine rb.trans ?_
    rw [maxR, posMax_eq]; norm_num
  unfold IsRound at h
  rw [ite_eq_left mx] at h
  obtain ⟨fr, vr, -⟩ := h
  have small : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 10 := by
    rw [show (1 : ℝ) / 2 ^ 10 = 2 ^ (-10 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e1 : ∀ z : ℝ, z * 2 ^ (-1 : ℤ) = z / 2 := fun z => by
    rw [zpow_neg_one, div_eq_mul_inv]
  have sc := roundAtM_mul_two_zpow m (v := Y) (-1)
    (small.trans (le_trans (one_div_le_one_div_of_le (by positivity) (by norm_num)) h1))
    (small.trans (by
      rw [e1, abs_div, abs_two]
      linarith only [h1]))
  rw [e1, e1, ← vr] at sc
  have pr : val r * val (d64 wCraHalf) = val r / 2 := by rw [ww]; ring
  have rb2 : |val r / 2| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_div, abs_two, vr]
    refine le_trans (show |Model.roundAt fmt Y m| / 2 ≤ 2 ^ 11 by
      linarith only [rb, abs_nonneg (Model.roundAt fmt Y m)]) ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast _ _]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fz, vz⟩ := mulM_spec m fr fw (by rw [pr]; exact rb2)
  rw [pr, ← sc] at vz
  have vz' : val (ExecFloat.Binary.mul r (d64 wCraHalf) m) = Model.roundAt fmt (Y / 2) m := by
    rw [vz]
    exact roundAtM_of_onGrid m (onGrid_roundAtM m _)
  refine isRound_mid fz vz' ?_ ?_
  · rw [abs_div, abs_two]
    have a : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-10 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-10 : ℤ) = 1 / 2 ^ 10 by norm_num] at a
    exact a.trans (by linarith only [h1])
  · rw [abs_div, abs_two]
    refine le_trans (show |Y| / 2 ≤ 2 ^ 11 by linarith only [h2, abs_nonneg Y]) ?_
    rw [show (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 from zpow_natCast _ _]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)

theorem atm_cr64 (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (hlo : ¬alt64Cond wCraTiny x) (hb : alt64Cond wCraUnit x) :
    atmCrF m FastData.P wCE2 x = altNaN64 ∨
      IsRound m (Real.artanh (val x)) (atmCrF m FastData.P wCE2 x) := by
  have eax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  unfold alt64Cond at hlo hb
  rw [eax] at hlo hb
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hw
  have t52 : 2 ^ 52 ≤ wCraTiny.toNat := by decide +kernel
  have wt : wCraTiny.toNat ≤ w := not_lt.1 hlo
  have n52 : 2 ^ 52 ≤ w := t52.trans wt
  obtain ⟨fa, -, va, av⟩ := sp64_abs hx n52
  rw [sp64_absW, ← hw] at fa va
  rw [← hw] at av
  have l40 : 1 / 2 ^ 40 ≤ |val x| := by rw [av, ← wa_tiny]; exact sp64_le t52 wt
  have u1 : |val x| ≤ 1 - 1 / 2 ^ 53 := by
    rw [av, ← wa_unit]; exact sp64_le n52 (by omega)
  have sg := sign_eq x (val x) (by
    have := sp64_val_sign hx (hw ▸ n52)
    rw [← hw, ← av] at this; exact this)
  unfold atmCrF
  dsimp only
  rw [eax]
  split_ifs with c1
  · have s : |val x| ≤ 1 / 2 ^ 8 := by rw [av, ← wa_small]; exact sp64_le n52 c1.le
    exact cra_odd m atanhOdd hx l40 s
  set neg := decide (¬(BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wCraSign.toNat)
    with hneg
  set a := (ExecFloat.Binary.ofNatBits w : Binary64) with ha
  have vax : val a = |val x| := by rw [va, av]
  have l8 : 1 / 2 ^ 8 ≤ val a := by
    rw [va, ← wa_small]; exact sp64_le (by decide +kernel) (not_lt.1 c1)
  have ua : val a ≤ 1 - 1 / 2 ^ 53 := by rw [vax]; exact u1
  obtain ⟨fh, fl, q0, htl, h⟩ := atmT_spec m fa (le_trans (by norm_num) l8) ua
  have a0 : 0 ≤ val a := le_trans (by positivity) l8
  have d0 : 0 < 1 - val a := by
    linarith only [ua, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
  set T := (1 + val a) / (1 - val a) with hT
  have T0 : 0 < T := by rw [hT]; exact div_pos (by linarith only [a0]) d0
  have Tlo : 1 + 1 / 2 ^ 8 ≤ T := by
    rw [hT, le_div_iff₀ d0]
    have := mul_nonneg a0 (show (0 : ℝ) ≤ 1 / 2 ^ 8 by positivity)
    linarith only [this, l8]
  have Thi : T ≤ 2 ^ 54 := by
    rw [hT, div_le_iff₀ d0]
    have e : (2 : ℝ) ^ 54 * (1 / 2 ^ 53) = 2 := by norm_num
    have := mul_le_mul_of_nonneg_left (show 1 / 2 ^ 53 ≤ 1 - val a by linarith only [ua])
      (show (0 : ℝ) ≤ 2 ^ 54 by positivity)
    rw [e] at this
    linarith only [this, ua, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
  have thi : val (atmT m a).1 ≤ 2 ^ 1022 := by
    have b := (abs_le.1 h).2
    have c := (abs_le.1 htl).1
    have d : T / 2 ^ 96 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact Thi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have : val (atmT m a).1 ≤ 2 ^ 56 := by
      linarith only [b, c, Thi, d, q0, show (2 : ℝ) * (2 ^ 54 + 1) ≤ 2 ^ 56 by norm_num]
    exact this.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have key := lnT' m neg fh fl (h.trans (div_le_div_of_nonneg_left T0.le
    (by positivity) (by norm_num))) htl thi Tlo
  have asg : |(if neg then -1 else 1 : ℝ)| = 1 := by cases neg <;> simp
  have l1 : 1 / 2 ^ 9 ≤ Real.log T := by
    have a := Real.log_le_log (by norm_num) Tlo
    have b := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + 1 / 2 ^ 8 by norm_num)
    have c : (1 : ℝ) / 2 ^ 9 ≤ 1 - (1 + 1 / 2 ^ 8)⁻¹ := by norm_num
    exact (c.trans b).trans a
  have l2 : Real.log T ≤ 2 ^ 11 := by
    have a := Real.log_le_log T0 Thi
    rw [Real.log_pow] at a
    have b := Real.log_two_lt_d9
    push_cast at a
    linarith only [a, b, show (54 : ℝ) ≤ 2 ^ 11 by norm_num]
  have l0 : 0 ≤ Real.log T := le_trans (by positivity) l1
  have flip : Real.artanh (val x) = (if neg then -1 else 1) * Real.log T / 2 := by
    have m1 : val a ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith only [a0], by linarith only [d0]⟩
    have e : Real.artanh (val a) = Real.log T / 2 := by
      rw [Real.artanh_eq_half_log m1, ← hT]; ring
    conv_lhs => rw [sg, ← vax]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact e
    · simp only [↓reduceIte, neg_one_mul]
      have n : Real.artanh (-val a) = -Real.artanh (val a) := by
        unfold Real.artanh
        rw [show (1 + -val a) / (1 - -val a) = ((1 + val a) / (1 - val a))⁻¹ by
          rw [inv_div]; ring, Real.sqrt_inv, Real.log_inv]
      rw [n, e, neg_div]
  rw [flip]
  refine half m hm key ?_ ?_
  · rw [abs_mul, asg, one_mul, abs_of_nonneg l0]; exact l1
  · rw [abs_mul, asg, one_mul, abs_of_nonneg l0]; exact l2

end Mathri.Asinh.CrAny
