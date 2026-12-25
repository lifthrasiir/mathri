/-
The binary64 `atan_in` outside the first stage's range `2^-27 ≤ |x| < 255` (`Mathri.Atan.atanZInF`), so that
a vector with such lanes needs no scalar call:

    255 ≤ |x| < 2^54   z = -1/a, S = z·z, P the polynomial of the first stage
                       (s, e) = Fast2Sum(RN(π/2), z)
                       L = fma(z·S, P, fma(z, fma(z, a, 1), π/2 - RN(π/2))) + e
                       and the neighbour test on s + L                    (`atanFarK_spec`)
    |x| < 2^-27        endsSF(x, bits(-x)): `x` and its neighbour toward zero, [x, x] at ±0
    |x| ≥ 2^54, ±∞     ±RN(π/2) and its neighbour away from zero
    NaN                slow(x)

The two middle rows are one choice without a branch (`atanEdgeF`): `endsSF` of two selected words.
-/
module

public import Mathri.Atan.F64.IN.Near
public import Mathri.Atan.F64.IN.FnAtan
import Mathri.Atan.F64.IN.SpecAtan
import Mathri.Atan.F64.IN.Spec
import Mathri.Atan.F64.CR.ZKerF
import Mathri.Atan.F64.CR.XKerR
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.SpecKer
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.RedEFT
import Mathri.Atan.F64.CoreW
import Mathri.Atan.F64.FnEval
import Mathri.Real.Atan
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- The word of `-1`. -/
def wNOne64 : Nat := 0xbff0000000000000

/-- `atan a` for `255 ≤ a < 2^54` as `s + L`, from `-1/a`. -/
def atanFarK (W : A64CRWords) (a : Binary64) : Binary64 × Binary64 :=
  let z := d64 wNOne64 / a
  let S := z * z
  let P := a64ZP W S
  let e := ExecFloat.Binary.fma z a (d64 wOne64)
  let s := a64F2S (d64 wPI2h) z
  (s.1, ExecFloat.Binary.fma (z * S) P (ExecFloat.Binary.fma z e (d64 wPI2l)) + s.2)

/-- `RN(π/2)` with the sign of `x`. -/
def atanInf64F (x : Binary64) : Binary64 := if (bits64 x).toNat < 2 ^ 63 then d64 wPI2h else d64 wNPI2h

/-- The ends for `|x| < 2^-27` and `|x| ≥ 2^54`. -/
def atanEdgeF (x : Binary64) : Binary64 × Binary64 :=
  if (absW x).toNat < 0x3e40000000000000 then endsSF x (bits64 (-x))
  else endsSF (atanInf64F x) (bits64 (atanInf64F x))

/-- `atan_in` for `|x|` outside `[2^-27, 255)`. -/
def atanFarF (W : A64CRWords) (slow : Binary64 → Binary64 × Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x - 0x406fe00000000000#64).toNat < 0x02e0200000000000 then
    znSel wNbrAt (znSgn (atanFarK W (d64 (absW x).toNat)) x) (slow x)
  else if (absW x).toNat < 0x7ff0000000000001 then atanEdgeF x
  else slow x

/-! ## The programs -/

/-- The kernel, on `[a, …]`. -/
def atanFarKIR {Γ : List Ty} (W : A64CRWords) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [z, a, …], [S, z, a, …], [P, S, z, a, …], [e, P, S, z, a, …]
  .note (.rem "atan(a) = pi/2 + atan(z), z = -1/a: th + (z + z*S*P + z*e + the low part of pi/2),
      e = a*z + 1 the residual of z.") <|
  .let_ "z" (.div64 (.f64 wNOne64) (v# 0))
  (.let_ "S" (.mul64 (v# 0) (v# 0))
  (.let_ "P" (a64ZPIR W)
  (.let_ "e" (.fma64 (v# 2) (v# 3) (.f64 wOne64))
  -- [th, e, P, S, z, a, …]
  (.let_ "th" (.f64 wPI2h)
  -- [s2, s1, th, e, P, S, z, a, …]
  (.unpack (names := ["s1", "s2"]) (a64F2SIR (v# 0) (v# 4))
  (.tcons (v# 1) (.tcons (.add64
    (.fma64 (.mul64 (v# 6) (v# 5)) (v# 4) (.fma64 (v# 6) (v# 3) (.f64 wPI2l))) (v# 0)) .tnil)))))))

/-- `atanEdgeF`, on `[ax, ux, x]`. -/
def atanEdgeIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  -- [c, ax, ux, x], then [e, c, ax, ux, x]
  .note (.rem "Tiny or huge x: c = x or +-pi/2, and the sign of e says on which side of c the
      value lies.") <|
  .let_ "c" (.ite (.ult (v# 0) (.word 0x3e40000000000000#64)) (v# 2)
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wPI2h) (.f64 wNPI2h)))
  (.let_ "e" (.ite (.ult (v# 1) (.word 0x3e40000000000000#64)) (.bits64 (.neg64 (v# 3))) (.bits64 (v# 0)))
    endsSIR)

/-- `atanFarF`, on `[ax, ux, x]`. -/
def atanFarIR (W : A64CRWords) (slow : Fn1DI) (cold : String) :
    Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (.isub (v# 0) (.word 0x406fe00000000000#64)) (.word 0x02e0200000000000#64))
    (.let_ "a" (.ofBits64 (v# 0)) (.unpack (names := ["s", "L"]) (atanFarKIR W) (znSgnIR wNbrAt slow cold)))
    (.ite (.expect (.ult (v# 0) (.word 0x7ff0000000000001#64)) true) atanEdgeIR (slow.cold cold (v# 2)))

/-! ## The programs compute the models -/

private theorem atanFarKIR_eval {Γ : List Ty} (W : A64CRWords) (a : Binary64) (ρ : Env Γ) :
    (atanFarKIR W).evalP a64XPool (.cons a ρ) = ((atanFarK W a).1, (atanFarK W a).2, ()) := by
  unfold atanFarKIR atanFarK; rfl

private theorem atanEdgeIR_eval (x : Binary64) :
    atanEdgeIR.evalP a64XPool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      ((atanEdgeF x).1, (atanEdgeF x).2, ()) := by
  have key : ∀ (c : Binary64) (e : BitVec 64), c = (if (absW x).toNat < 0x3e40000000000000 then x
      else atanInf64F x) → e = (if (absW x).toNat < 0x3e40000000000000 then bits64 (-x) else bits64 c) →
      endsSF c e = atanEdgeF x := by
    intro c e hc he
    unfold atanEdgeF
    split_ifs at hc he ⊢ <;> subst hc <;> subst he <;> rfl
  unfold atanEdgeIR
  rw [a64note_eval, a64let_eval, a64let_eval]
  refine (endsSIR_eval _ _ _).trans ?_
  rw [key _ _ ?_ ?_]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, atanInf64F]; rfl
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq]; rfl

theorem atanFarIR_eval (W : A64CRWords) (slow : Fn1DI) (cold : String) (x : Binary64) :
    (atanFarIR W slow cold).evalP a64XPool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      ((atanFarF W slow.run x).1, (atanFarF W slow.run x).2, ()) := by
  unfold atanFarIR atanFarF
  by_cases h : (absW x - 0x406fe00000000000#64).toNat < 0x02e0200000000000
  · rw [ite_eq_left h]
    refine (a64ite_T _ (by exact decide_eq_true h)).trans ?_
    rw [a64let_eval]
    exact (unpack2 _ (atanFarKIR_eval W _ _)).trans (znSgnIR_eval _ _ _ _ _ _ _ x)
  · rw [ite_eq_right h]
    refine (a64ite_F _ (by exact decide_eq_false h)).trans ?_
    by_cases h2 : (absW x).toNat < 0x7ff0000000000001
    · rw [ite_eq_left h2]
      exact (a64ite_T _ (by exact decide_eq_true h2)).trans (atanEdgeIR_eval x)
    · rw [ite_eq_right h2]
      exact (a64ite_F _ (by exact decide_eq_false h2)).trans rfl

/-! ## The kernel's error -/

/-- `z + z·e` for `z = RN(-1/Q)` and `e = RN(z·Q + 1)`. -/
private theorem far_quot {Q z e : ℝ} (hQ0 : 255 ≤ Q) (hQ1 : Q ≤ 2 ^ 54)
    (hz : |z - -1 / Q| ≤ 1 / 9007199254740992 * |-1 / Q| + 1 / 2 ^ 200)
    (he : |e - (z * Q + 1)| ≤ 1 / 9007199254740992 * |z * Q + 1| + 1 / 2 ^ 200) :
    |-1 / Q| ≤ 1 / 255 ∧ |z - -1 / Q| ≤ 1 / 2 ^ 60 ∧ |z| ≤ 1 / 254 ∧ |z * e| ≤ 1 / 2 ^ 58 ∧
      |z + z * e - -1 / Q| ≤ 1 / 2 ^ 100 := by
  have hq : 0 < Q := by linarith only [hQ0]
  obtain ⟨H, hH⟩ : ∃ H, H = -1 / Q := ⟨_, rfl⟩
  have hHQ : H * Q = -1 := by rw [hH]; field_simp
  have hHa : |H| ≤ 1 / 255 := by
    rw [hH, abs_div, abs_neg, abs_one, abs_of_pos hq]
    exact one_div_le_one_div_of_le (by norm_num) hQ0
  have hHq : |H| * Q = 1 := by rw [← abs_of_pos hq, ← abs_mul, hHQ, abs_neg, abs_one]
  rw [← hH] at hz ⊢
  obtain ⟨d, hd⟩ : ∃ d, d = z - H := ⟨_, rfl⟩
  rw [← hd] at hz ⊢
  have hd1 : |d| ≤ 1 / 2 ^ 60 := by linarith only [hz, hHa]
  have hdq : |d * Q| ≤ 1 / 2 ^ 52 := by
    rw [abs_mul, abs_of_pos hq]
    have := mul_le_mul_of_nonneg_right hz hq.le
    linarith only [this, hHq, hQ1]
  have ez : z * Q + 1 = d * Q := by rw [hd]; linarith only [hHQ]
  rw [ez] at he
  have hz1 : |z| ≤ 1 / 254 := by
    rw [show z = H + d by rw [hd]; ring]
    have := abs_add_le H d; linarith only [this, hHa, hd1]
  have he1 : |e - d * Q| ≤ 1 / 2 ^ 104 := by linarith only [he, hdq]
  have he2 : |e| ≤ 1 / 2 ^ 51 := by have := abs_le_of_sub he1; linarith only [this, hdq]
  have k1 : |z * e| ≤ 1 / 254 * (1 / 2 ^ 51) := pm hz1 he2
  have k2 : |z * (e - d * Q)| ≤ 1 / 254 * (1 / 2 ^ 104) := pm hz1 he1
  have k3 : |d * (d * Q)| ≤ 1 / 2 ^ 60 * (1 / 2 ^ 52) := pm hd1 hdq
  refine ⟨hHa, hd1, hz1, k1.trans (by norm_num), ?_⟩
  have hE : z + z * e - H = z * (e - d * Q) + d * (d * Q) := by
    have : z = H + d := by rw [hd]; ring
    rw [this]; linear_combination d * hHQ
  rw [hE]
  have := abs_add_le (z * (e - d * Q)) (d * (d * Q))
  linarith only [this, k2, k3]

/-- `arctan Q = π/2 + arctan(-1/Q)`, between `3/2` and `8/5`. -/
private theorem far_atan {Q : ℝ} (hQ0 : 255 ≤ Q) :
    Real.arctan Q = Real.pi / 2 + Real.arctan (-1 / Q) ∧ 3 / 2 ≤ Real.arctan Q ∧ Real.arctan Q ≤ 8 / 5 := by
  have hq : 0 < Q := by linarith only [hQ0]
  have e := Real.arctan_inv_of_pos hq
  have h1 : -1 / Q = -Q⁻¹ := by rw [neg_div, one_div]
  have h2 : Q⁻¹ ≤ 1 / 255 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hQ0
  have h3 := Real.arctan_lt_self (inv_pos.2 hq)
  have h4 := Real.arctan_lt_pi_div_two Q
  have h5 := Real.pi_gt_d2
  have h6 := Real.pi_lt_d2
  refine ⟨by rw [h1, Real.arctan_neg]; linarith only [e], ?_, ?_⟩ <;>
    linarith only [e, h2, h3, h4, h5, h6]

/-- **The error of the kernel**, on real numbers. -/
private theorem far_real {Q Th Tl z e c S1 s2 r1 r2 L : ℝ} (hQ0 : 255 ≤ Q) (hQ1 : Q ≤ 2 ^ 54)
    (hT : |Th + Tl - Real.pi / 2| ≤ 1 / 2 ^ 90) (hTl : |Tl| ≤ 1 / 2 ^ 52)
    (hz : |z - -1 / Q| ≤ 1 / 9007199254740992 * |-1 / Q| + 1 / 2 ^ 200)
    (he : |e - (z * Q + 1)| ≤ 1 / 9007199254740992 * |z * Q + 1| + 1 / 2 ^ 200)
    (hc : |c - (Real.arctan z - z)| ≤ |z| * (z * z) / 2 ^ 51 + 1 / 2 ^ 190)
    (hcb : |c| ≤ |z| * (z * z) * (3335 / 10000) + 1 / 2 ^ 190)
    (hs : S1 + s2 = Th + z) (hs2 : |s2| ≤ 1 / 2 ^ 52)
    (e1 : |r1 - (z * e + Tl)| ≤ 1 / 9007199254740992 * |z * e + Tl| + 1 / 2 ^ 200)
    (e2 : |r2 - (c + r1)| ≤ 1 / 9007199254740992 * |c + r1| + 1 / 2 ^ 200)
    (e3 : |L - (r2 + s2)| ≤ 1 / 9007199254740992 * |r2 + s2| + 1 / 2 ^ 200) :
    |S1 + L - Real.arctan Q| ≤ 1 / 2 ^ 68 * Real.arctan Q ∧ |L| ≤ Real.arctan Q / 2 ^ 8 := by
  obtain ⟨hH, hd, hz1, hze, hq⟩ := far_quot hQ0 hQ1 hz he
  obtain ⟨hA, hA0, -⟩ := far_atan hQ0
  have hX := kx_atan_pert (hz1.trans (by norm_num)) (hH.trans (by norm_num)) (hd.trans (by norm_num))
  have hz3 : |z| * (z * z) ≤ 1 / 2 ^ 23 := by
    have k : z * z ≤ 1 / 254 * (1 / 254) := by
      rw [← abs_mul_abs_self]; exact mul_le_mul hz1 hz1 (abs_nonneg _) (by norm_num)
    exact (mul_le_mul hz1 k (mul_self_nonneg _) (by norm_num)).trans (by norm_num)
  have ka := abs_add_le (z * e) Tl
  have kb := abs_add_le c r1
  have kc := abs_add_le r2 s2
  have hcA : |c| ≤ 1 / 2 ^ 24 := by linarith only [hcb, hz3]
  have hr1 : |r1| ≤ 1 / 2 ^ 50 := by
    have := abs_le_of_sub e1; linarith only [this, ka, hze, hTl]
  have hr2 : |r2| ≤ 1 / 2 ^ 23 := by have := abs_le_of_sub e2; linarith only [this, kb, hcA, hr1]
  have hL : |L| ≤ 1 / 2 ^ 22 := by have := abs_le_of_sub e3; linarith only [this, kc, hr2, hs2]
  refine ⟨?_, by linarith only [hL, hA0]⟩
  obtain ⟨H, hHd⟩ : ∃ H, H = -1 / Q := ⟨_, rfl⟩
  rw [← hHd] at hH hd hq hX hA
  have hE : S1 + L - Real.arctan Q = (L - (r2 + s2)) + (r2 - (c + r1)) + (r1 - (z * e + Tl)) +
      (Th + Tl - Real.pi / 2) + (c - (Real.arctan z - z)) + (Real.arctan z - Real.arctan H - (z - H)) +
      (z + z * e - H) := by
    rw [hA]; linarith only [hs]
  rw [hE]
  have k1 := abs_add_le ((L - (r2 + s2)) + (r2 - (c + r1)) + (r1 - (z * e + Tl)) +
      (Th + Tl - Real.pi / 2) + (c - (Real.arctan z - z)) + (Real.arctan z - Real.arctan H - (z - H)))
      (z + z * e - H)
  have k2 := abs_add_le ((L - (r2 + s2)) + (r2 - (c + r1)) + (r1 - (z * e + Tl)) +
      (Th + Tl - Real.pi / 2) + (c - (Real.arctan z - z))) (Real.arctan z - Real.arctan H - (z - H))
  have k3 := abs_add_le ((L - (r2 + s2)) + (r2 - (c + r1)) + (r1 - (z * e + Tl)) +
      (Th + Tl - Real.pi / 2)) (c - (Real.arctan z - z))
  have k4 := abs_add4 (L - (r2 + s2)) (r2 - (c + r1)) (r1 - (z * e + Tl)) (Th + Tl - Real.pi / 2)
  linarith only [k1, k2, k3, k4, ka, kb, kc, e1, e2, e3, hT, hc, hX, hq, hd, hz3, hs2, hr2, hTl, hr1,
    hze, hcA, hA0]

private theorem wNOne64_spec : Fin64 (d64 wNOne64) ∧ val (d64 wNOne64) = -1 := by
  have := of_decodes (w := wNOne64) (q := -1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- **The kernel**, for `255 ≤ a ≤ 2^54`. -/
theorem atanFarK_spec {W : A64CRWords} (hI : A64CRInst W) {a : Binary64} (fa : Fin64 a)
    (h0 : 255 ≤ val a) (h1 : val a ≤ 2 ^ 54) :
    ZNear (1 / 2 ^ 68) (atanFarK W a).1 (atanFarK W a).2 (Real.arctan (val a)) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fn, vn⟩ := wNOne64_spec
  obtain ⟨fTh, fTl, hTh0, hTh1, hTl, hT⟩ := sp64_PI2_ok
  unfold atanFarK
  dsimp only
  have ha : |val a| ≤ 2 ^ 54 := by rwa [abs_of_nonneg (by linarith only [h0])]
  obtain ⟨fz, ez, -⟩ := rn_div (A := 1) fn fa (by rw [vn]; norm_num) (by linarith only [h0]) (by norm_num)
  rw [vn] at ez
  replace ez := weaken_η ez
  generalize d64 wNOne64 / a = z at *
  have hzb : |val z| ≤ 1 / 254 := by
    have hH : |-1 / val a| ≤ 1 / 255 := by
      rw [abs_div, abs_neg, abs_one, abs_of_nonneg (by linarith only [h0])]
      exact one_div_le_one_div_of_le (by norm_num) h0
    have := abs_le_of_sub ez; linarith only [this, hH]
  have hz1 : |val z| ≤ 1 / 127 := hzb.trans (by norm_num)
  obtain ⟨fe, ee, be⟩ := rn_fma fz fa f1 hzb ha (by rw [v1, abs_one] : |val (d64 wOne64)| ≤ 1)
    (by norm_num)
  rw [v1] at ee
  replace ee := weaken_η ee
  generalize ExecFloat.Binary.fma z a (d64 wOne64) = e at *
  -- the quotient's residual is small
  have be' : |val e| ≤ 1 := by
    have hd : |val z * val a + 1| ≤ 1 / 2 ^ 52 := by
      have ha0 : 0 < val a := by linarith only [h0]
      have k : val z * val a + 1 = (val z - -1 / val a) * val a := by field_simp; ring
      have k2 : |-1 / val a| * val a = 1 := by
        rw [abs_div, abs_neg, abs_one, abs_of_pos ha0]; field_simp
      rw [k, abs_mul, abs_of_pos ha0]
      have := mul_le_mul_of_nonneg_right ez ha0.le
      linarith only [this, k2, h1]
    have := abs_le_of_sub ee; linarith only [this, hd]
  obtain ⟨fP, fT, bP, bT, hc, hcb⟩ := a64ZP_spec hI fz hz1
  generalize a64ZP W (z * z) = P at *
  generalize z * (z * z) = T at *
  have hzT : |val z| ≤ val (d64 wPI2h) / 4 := by linarith only [hzb, hTh0]
  obtain ⟨fs1, fs2, vs1, vsum⟩ := f2s_spec fTh fz (by linarith only [hTh0]) (by linarith only [hTh1]) hzT
  have hTh2 : val (d64 wPI2h) ≤ 8 / 5 := by rw [sp64_PI2h.2]; norm_num
  have hs2 : |val (a64F2S (d64 wPI2h) z).2| ≤ 1 / 2 ^ 52 := by
    have := weaken_η (roundAt_err (val (d64 wPI2h) + val z))
    rw [← vs1] at this
    rw [show val (a64F2S (d64 wPI2h) z).2 = -(val (a64F2S (d64 wPI2h) z).1 -
      (val (d64 wPI2h) + val z)) by linarith only [vsum], abs_neg]
    have k := abs_add_le (val (d64 wPI2h)) (val z)
    rw [abs_of_nonneg (by linarith only [hTh0] : 0 ≤ val (d64 wPI2h))] at k
    linarith only [this, hTh2, hzb, k]
  obtain ⟨fr1, e1, br1⟩ := rn_fma fz fe fTl hzb be' (hTl.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1))
    (by norm_num)
  obtain ⟨fr2, e2, br2⟩ := rn_fma fT fP fr1 bT bP br1 (by norm_num)
  obtain ⟨fL, e3, -⟩ := rn_add fr2 fs2 br2 (hs2.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1))
    (by norm_num)
  obtain ⟨hE, hL⟩ := far_real h0 h1 hT hTl ez ee hc hcb vsum hs2 (weaken_η e1) (weaken_η e2)
    (weaken_η e3)
  obtain ⟨-, hA0, hA1⟩ := far_atan h0
  have hA : |Real.arctan (val a)| = Real.arctan (val a) := abs_of_nonneg (by linarith only [hA0])
  refine ⟨fs1, fL, ?_, ?_, ?_, ?_⟩ <;> rw [hA]
  · exact hE
  · exact hL
  · exact le_trans (by norm_num) hA0
  · linarith only [hA1]

/-! ## The enclosures -/

/-- At `|x| ≥ 2^54` and `±∞`: the ends are those of `±π/2`. -/
private theorem edge_inf (x : Binary64) : endsSF (atanInf64F x) (bits64 (atanInf64F x)) =
    if (bits64 x).toNat < 2 ^ 63 then (d64 wPI2h, d64 wPI2hU) else (d64 wNPI2hU, d64 wNPI2h) := by
  unfold atanInf64F
  split_ifs
  · unfold endsSF bits64
    rw [toNatBits_ofNatBits_lt _ (by unfold wPI2h; norm_num)]; rfl
  · unfold endsSF bits64
    rw [toNatBits_ofNatBits_lt _ (by unfold wNPI2h; norm_num)]; rfl

private theorem far_range {x : Binary64}
    (h : (absW x - 0x406fe00000000000#64).toNat < 0x02e0200000000000) :
    0x406fe00000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4350000000000000 := by
  rw [BitVec.toNat_sub, sp64_absW] at h
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem far_out {x : Binary64}
    (h : ¬ (absW x - 0x406fe00000000000#64).toNat < 0x02e0200000000000) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x406fe00000000000 ∨
      0x4350000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  rw [BitVec.toNat_sub, sp64_absW] at h
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem wa_255 : wordAbs 0x406fe00000000000 = 255 := by unfold wordAbs; norm_num

/-- `|x| ≥ 2^54`. -/
private theorem edge_big {x : Binary64} (hx : Fin64 x)
    (h : 0x4350000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    EnclX (endsSF (atanInf64F x) (bits64 (atanInf64F x))).1 (endsSF (atanInf64F x) (bits64 (atanInf64F x))).2
      (Real.arctan (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hw : 2 ^ 54 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
    rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)
  obtain ⟨e1, e2⟩ := sp64_atan_big hw
  obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
  refine atan_strict_big hx (by rw [hxa]; exact le_trans (by norm_num) hw) ?_
  rw [edge_inf, sp64_val_sign hx hn, sp64_bits]
  split_ifs
  · rw [one_mul]; exact pi2_encl e1 e2
  · refine pi2_encl_neg ?_
    rw [← Real.arctan_neg, neg_one_mul, neg_neg]
    exact pi2_encl e1 e2

/-- **`atan_in` outside the first stage's range**, given a slow path that encloses, with the slow path
in the range, where `atanZInF` does not ask for it. -/
private theorem atanFar_spec {W : A64CRWords} (hI : A64CRInst W) {slow : Binary64 → Binary64 × Binary64}
    (hS : AtanSpec64In slow) : AtanSpec64In (fun x =>
      if 0x3e40000000000000 ≤ (absW x).toNat ∧ (absW x).toNat < 0x406fe00000000000 then slow x
      else atanFarF W slow x) := by
  obtain ⟨hr, h1, h2, h3, h4⟩ := hS
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · dsimp only
    split_ifs with hm
    · exact hr x hx
    rw [sp64_absW] at hm
    unfold atanFarF
    split_ifs with h h5
    · obtain ⟨hlo, hhi⟩ := far_range h
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
      have hk := atanFarK_spec hI fa (by rw [va, ← wa_255]; exact sp64_le (by norm_num) hlo)
        (by rw [va, ← sp64_wa_huge]; exact (sp64_lt hn hhi).le)
      rw [va] at hk
      exact zn_encl (D := 74 * 2 ^ 40) (by decide) (by norm_num) (by norm_num)
        (zn_sgn Real.arctan_neg hx hn hk) (by norm_num) (by norm_num) (by norm_num) (hr x hx)
    · unfold atanEdgeF
      rw [sp64_absW]
      split_ifs with h3
      · have hs' := sp64_abs_le_of hx (c := 0x3e40000000000000) (by norm_num) h3
        rw [sp64_wa_at, max_eq_left (by norm_num)] at hs'
        by_cases h0 : val x = 0
        · rw [endsSF_zero_val x (neg_fin hx) (by rw [val_neg hx, h0, neg_zero]), h0, Real.arctan_zero,
            ← h0]
          exact enclX_self hx
        · exact atan_tiny_encl hx h0 hs'
      · exact edge_big hx (by have := far_out h; omega)
    · exact hr x hx
  · dsimp only
    rw [ite_eq_right (by rw [sp64_absW, sp64_inf_val]; norm_num)]
    unfold atanFarF atanEdgeF
    rw [edge_inf, sp64_absW, sp64_bits, sp64_inf_val, ite_eq_right (fun h => by
      have := (far_range h).2; rw [sp64_inf_val] at this; omega)]
    norm_num; exact ⟨rfl, rfl⟩
  · dsimp only
    rw [ite_eq_right (by rw [sp64_absW, sp64_ninf_val]; norm_num)]
    unfold atanFarF atanEdgeF
    rw [edge_inf, sp64_absW, sp64_bits, sp64_ninf_val, ite_eq_right (fun h => by
      have := (far_range h).2; rw [sp64_ninf_val] at this; omega)]
    norm_num; exact ⟨rfl, rfl⟩
  · have hw := sp64_nan_word hx
    dsimp only
    rw [ite_eq_right (by rw [sp64_absW]; omega)]
    unfold atanFarF
    rw [ite_eq_right (fun h => by have := (far_range h).2; omega),
      ite_eq_right (by rw [sp64_absW]; omega)]
    exact h3 x hx
  · have hw := sp64_zero hx h0
    dsimp only
    rw [ite_eq_right (by rw [sp64_absW]; omega)]
    unfold atanFarF atanEdgeF
    rw [ite_eq_right (fun h => by have := (far_range h).1; omega),
      ite_eq_left (by rw [sp64_absW]; omega), ite_eq_left (by rw [sp64_absW]; omega)]
    exact endsSF_zero_val x (neg_fin hx) (by rw [val_neg hx, h0, neg_zero])

/-- `atan_in` with the first stage, `atanFarIR` outside its range and the slow path `slow`. -/
def atanInFn (W : A64CRWords) (slow : Fn1DI) (cold name : String) : Fn1DI :=
  atanZInFn W slow (atanFarIR W slow cold) cold name

/-- **`atan_in`**, given a slow path that encloses. -/
theorem atanInFn_spec {W : A64CRWords} (hI : A64CRInst W) {slow : Fn1DI} (hS : AtanSpec64In slow.run)
    (cold name : String) : AtanSpec64In (atanInFn W slow cold name).run := by
  unfold atanInFn
  rw [atanZInFn_run W slow cold name (atanFarIR_eval W slow cold)]
  refine cast (congrArg AtanSpec64In (funext fun x => ?_)) (atanZIn_spec hI hS (atanFar_spec hI hS))
  unfold atanZInF
  by_cases h : (absW x - 0x3e40000000000000#64).toNat < 0x022fe00000000000
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    refine ite_eq_right fun hc => h ?_
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega

end Mathri.Atan
