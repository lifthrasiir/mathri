/-
The binary64 `tan` with FMA in any rounding mode within `2^10` ulps, for `mathri_tan_p10` and `mathri_tan_p27` in
the directed modes: the wide reduction (`Mathri.Sin.wRedM`) and the quotient of two rows of the table's high parts
on short polynomials (`tanLowF`), with one division and no double-double. Below `2^-27` it is `x`.
-/
module

public import Mathri.Tan.F64.AnyMode.Wide
public import Mathri.Tan.F64.AnyMode.WideSpec
import Mathri.Tan.F64.Div
import Mathri.Tan.F64.TableRot
import Mathri.Sin.F32.CR.Poly
import Mathri.Cos.F64.Fn
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `1/120`, `-1/6`, `1/24`, `-1/2`, `1`. -/
def wL5 : Nat := 0x3f81111111111111
def wL3 : Nat := 0xbfc5555555555555
def wL4 : Nat := 0x3fa5555555555555
def wL1 : Nat := 0x3ff0000000000000

/-- `sin r` and `cos r`. -/
noncomputable def lowP (m : Mode) (r : Binary64) : Binary64 × Binary64 :=
  let z := ExecFloat.Binary.mul r r m
  (ExecFloat.Binary.fma (ExecFloat.Binary.mul r z m)
      (ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wL5) (ExecFloat.Binary.ofNatBits wL3) m) r m,
    ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wL4)
      (ExecFloat.Binary.ofNatBits wNH) m) (ExecFloat.Binary.ofNatBits wL1) m)

/-- `S·cs + C·sn`. -/
noncomputable def lowRow (m : Mode) (S C sn cs : Binary64) : Binary64 :=
  ExecFloat.Binary.fma S cs (ExecFloat.Binary.mul C sn m) m

/-- The quotient at the table's row `i mod 256`. -/
noncomputable def lowKer (ws : List (BitVec 64)) (m : Mode) (i : BitVec 32) (r : Binary64) : Binary64 :=
  let s : Binary64 := ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat
  let c : Binary64 := ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat
  ExecFloat.Binary.div (lowRow m s c (lowP m r).1 (lowP m r).2) (lowRow m c (-s) (lowP m r).1 (lowP m r).2) m

/-- The function. -/
noncomputable def tanLowF (vec : Bool) (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnLo x then x
  else lowKer ws m (wRedM vec m x).1 (ExecFloat.Binary.add (wRedM vec m x).2.1 (wRedM vec m x).2.2 m)

/-- `lowKer`, in the context `[r, i]`. -/
def lowKerIR (ws : List (BitVec 64)) : Exp [.f64, .u32] .f64 :=
  .note (.rem "Row i mod 256: s ~ sin a and c ~ cos a, a = i*pi/128.") <|
  .let_ "j" (.shl (v# 1) 2)
  (.let_ "s" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "c" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (2#32)))))
  (.let_ "z" (.mul64 (v# 3) (v# 3))
  (.note (.rem "sn ~ sin r and cs ~ cos r; the result is from s*cs + c*sn.") <|
  .let_ "sn" (.fma64 (.mul64 (v# 4) (v# 0)) (.fma64 (v# 0) (.f64 wL5) (.f64 wL3)) (v# 4))
  (.let_ "cs" (.fma64 (v# 1) (.fma64 (v# 1) (.f64 wL4) (.f64 wNH)) (.f64 wL1))
    (.div64 (.fma64 (v# 4) (v# 0) (.mul64 (v# 3) (v# 1)))
      (.fma64 (v# 3) (v# 0) (.mul64 (.neg64 (v# 4)) (v# 1)))))))))

theorem lowKerIR_evalM (ws : List (BitVec 64)) (m : Mode) (i : BitVec 32) (r : Binary64) :
    (lowKerIR ws).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons r (.cons i .nil)) =
      lowKer ws m i r := by
  simp only [lowKerIR, Exp.evalM, Env.get, lowKer, lowRow, lowP]

/-- The program. -/
def tanLowFn (vec : Bool) (ws : List (BitVec 64)) (name : String) : Fn1D :=
  tanWShell name (.unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"])
    (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) (wRedName vec) .hot (wRedIR vec)
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    (.call (ps := [.u32, .f64]) (params := ["i", "r"]) "tan64_any_low_kernel" .hot (lowKerIR ws)
      (.tcons (v# 2) (.tcons (.add64 (v# 1) (v# 0)) .tnil))))

theorem tanLowFn_runM (vec : Bool) (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanLowFn vec ws name).runM m x = tanLowF vec ws m x := by
  have h := wRedIR_evalM vec m x
  unfold tanLowFn tanWShell Fn1D.runM tanLowF alt64Cond wAnLo
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  split_ifs with h1
  · rfl
  · rw [h]
    simp only [lowKerIR_evalM]

/-! ## Its error -/

private theorem low_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wL5 : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits wL5 : Binary64) - 1 / 120| ≤ 1 / 2 ^ 58) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wL3 : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits wL3 : Binary64) - -1 / 6| ≤ 1 / 2 ^ 54) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wL4 : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits wL4 : Binary64) - 1 / 24| ≤ 1 / 2 ^ 56) ∧
    Fin64 (ExecFloat.Binary.ofNatBits wL1 : Binary64) ∧ val (ExecFloat.Binary.ofNatBits wL1 : Binary64) = 1 := by
  obtain ⟨f5, v5⟩ := of_decodes (w := wL5) (q := 4803839602528529 / 2 ^ 59) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := wL3) (q := -6004799503160661 / 2 ^ 55) (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := wL4) (q := 6004799503160661 / 2 ^ 57) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := wL1) (q := 1) (by decide +kernel)
  push_cast at v5 v3 v4 v1
  refine ⟨⟨f5, ?_⟩, ⟨f3, ?_⟩, ⟨f4, ?_⟩, f1, v1⟩
  · rw [v5]; norm_num [abs_le]
  · rw [v3]; norm_num [abs_le]
  · rw [v4]; norm_num [abs_le]

/-- The polynomials, on reals. -/
private theorem lowP_real {ρ X r z r3 p q sn cs c5 c3 c4 : ℝ} (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561)
    (hr : |r - ρ| ≤ 3 / 2 * (1 / 4503599627370496) * |ρ| + 1 / 2 ^ 190)
    (ez : |z - r * r| ≤ 1 / 4503599627370496 * |r * r| + 1 / 2 ^ 200)
    (e3 : |r3 - r * z| ≤ 1 / 4503599627370496 * |r * z| + 1 / 2 ^ 200)
    (h5 : |c5 - 1 / 120| ≤ 1 / 2 ^ 58) (h3 : |c3 - -1 / 6| ≤ 1 / 2 ^ 54) (h4 : |c4 - 1 / 24| ≤ 1 / 2 ^ 56)
    (ep : |p - (z * c5 + c3)| ≤ 1 / 4503599627370496 * |z * c5 + c3| + 1 / 2 ^ 200)
    (eq : |q - (z * c4 + -1 / 2)| ≤ 1 / 4503599627370496 * |z * c4 + -1 / 2| + 1 / 2 ^ 200)
    (es : |sn - (r3 * p + r)| ≤ 1 / 4503599627370496 * |r3 * p + r| + 1 / 2 ^ 200)
    (ec : |cs - (z * q + 1)| ≤ 1 / 4503599627370496 * |z * q + 1| + 1 / 2 ^ 200) :
    |sn - Real.sin ρ| ≤ 2 / 10 ^ 15 * |ρ| + 1 / 2 ^ 180 ∧ |cs - Real.cos ρ| ≤ 6 / 10 ^ 15 := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hρ0 := abs_nonneg ρ
  have hXa : |X| ≤ X := (abs_of_nonneg h0).le
  obtain ⟨hz, hzb, hrb⟩ := qkM_z hX h1 hr ez
  have hzb' : |z| ≤ 1 / 6560 := by linarith only [hzb, h1]
  have hzX : |z - X| ≤ 1 / 2 ^ 61 := by linarith only [hz, h1]
  have hsin := sin_taylor7 ρ
  have hcos := cos_taylor6 ρ
  have hXX : X * X ≤ 1 / 6561 * (1 / 6561) := mul_le_mul h1 h1 h0 (by norm_num)
  have hX3 : X * X * X ≤ 1 / 6561 * (1 / 6561) * (1 / 6561) := mul_le_mul hXX h1 h0 (by norm_num)
  have hX4 : X * X * X * X ≤ 1 / 6561 * (1 / 6561) * (1 / 6561) * (1 / 6561) :=
    mul_le_mul hX3 h1 h0 (by norm_num)
  have b5 : |c5| ≤ 1 / 100 := by have := abs_le_of_sub h5; norm_num at this ⊢; linarith only [this]
  have b3 : |c3| ≤ 1 / 5 := by have := abs_le_of_sub h3; norm_num at this ⊢; linarith only [this]
  have b4 : |c4| ≤ 1 / 23 := by have := abs_le_of_sub h4; norm_num at this ⊢; linarith only [this]
  constructor
  · -- the sine
    have kz := pm hzb' b5
    have m1 : |z * c5 + c3| ≤ 1 / 4 := (abs_add_le _ _).trans (by linarith only [kz, b3])
    have dp : |p - (X / 120 - 1 / 6)| ≤ 1 / 2 ^ 52 := by
      have a1 := pm hzX b5
      have a2 := pm (hXa.trans h1) h5
      rw [show p - (X / 120 - 1 / 6) = (p - (z * c5 + c3)) + (z - X) * c5 + X * (c5 - 1 / 120) +
        (c3 - -1 / 6) by ring]
      refine (Mathri.F64.abs_add4 _ _ _ _).trans ?_
      linarith only [ep, m1, a1, a2, h3]
    have bp : |p| ≤ 1 / 4 := by
      have a := abs_le_of_sub dp
      have b : |X / 120 - 1 / 6| ≤ 1 / 5 := by rw [abs_le]; constructor <;> linarith only [h0, h1]
      linarith only [a, b]
    have hrz : |r * z - ρ * X| ≤ 1 / 2 ^ 60 * |ρ| + 1 / 2 ^ 187 := by
      have k := err_mul hr hzX (le_refl |ρ|) hzb'
      linarith only [k, hρ0]
    have hrzb : |r * z| ≤ 1 / 6000 * |ρ| + 1 / 2 ^ 186 := by
      have k := pm hrb hzb'; linarith only [k, hρ0]
    have hr3 : |r3 - ρ * X| ≤ 1 / 2 ^ 59 * |ρ| + 1 / 2 ^ 186 := by
      rw [show r3 - ρ * X = (r3 - r * z) + (r * z - ρ * X) by ring]
      refine (abs_add_le _ _).trans ?_; linarith only [e3, hrzb, hrz, hρ0]
    have hr3b : |r3| ≤ 1 / 5900 * |ρ| + 1 / 2 ^ 185 := by
      have := abs_le_of_sub e3; linarith only [this, hrzb, hρ0]
    have m2 : |r3 * p + r| ≤ 2 * |ρ| + 1 / 2 ^ 184 := by
      have k := pm hr3b bp
      refine (abs_add_le _ _).trans ?_; linarith only [k, hrb, hρ0]
    have a1 := pm hr3 bp
    have a2 : |ρ * X * (p - (X / 120 - 1 / 6))| ≤ |ρ| * (1 / 6561) * (1 / 2 ^ 52) :=
      pm (pm le_rfl (hXa.trans h1)) dp
    have a3 : |ρ * (X * X * X / 5040)| ≤ |ρ| * (71 / 10 ^ 17) := by
      refine pm le_rfl ?_
      rw [abs_of_nonneg (by positivity)]; linarith only [hX3]
    have h9 : |ρ| ^ 9 = |ρ| * (X * X * X * X) := by
      rw [hX, show |ρ| ^ 9 = |ρ| * (|ρ| * |ρ|) ^ 4 by ring, abs_mul_abs_self]; ring
    rw [h9] at hsin
    have a4 := mul_le_mul_of_nonneg_left hX4 hρ0
    rw [show sn - Real.sin ρ = ((sn - (r3 * p + r)) + (r3 - ρ * X) * p + ρ * X * (p - (X / 120 - 1 / 6)) +
      (r - ρ)) + (ρ * (X * X * X / 5040) -
        (Real.sin ρ - (ρ - ρ ^ 3 / 6 + ρ ^ 5 / 120 - ρ ^ 7 / 5040))) by rw [hX]; ring]
    refine (abs_add_le _ _).trans ((add_le_add (Mathri.F64.abs_add4 _ _ _ _) (abs_sub _ _)).trans ?_)
    linarith only [es, m2, a1, a2, a3, a4, hr, hsin, hρ0]
  · -- the cosine
    have kz := pm hzb' b4
    have m1 : |z * c4 + -1 / 2| ≤ 1 := by
      refine (abs_add_le _ _).trans ?_
      rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith only [kz]
    have bq : |q| ≤ 2 := by have := abs_le_of_sub eq; linarith only [this, m1]
    have dq : |q - (X / 24 + -1 / 2)| ≤ 1 / 2 ^ 51 := by
      have a1 := pm hzX b4
      have a2 := pm (hXa.trans h1) h4
      rw [show q - (X / 24 + -1 / 2) = (q - (z * c4 + -1 / 2)) + (z - X) * c4 + X * (c4 - 1 / 24) by ring]
      refine (abs_add_three _ _ _).trans ?_; linarith only [eq, m1, a1, a2]
    have dzq : |z * q - X * (X / 24 + -1 / 2)| ≤ 1 / 2 ^ 59 := by
      have := err_mul hzX dq (hXa.trans h1) bq; linarith only [this]
    have m2 : |z * q + 1| ≤ 2 := by
      have := pm hzb' bq
      refine (abs_add_le _ _).trans ?_; rw [abs_one]; linarith only [this]
    have h8 : |ρ| ^ 8 = X * X * X * X := by
      rw [hX, show |ρ| ^ 8 = (|ρ| * |ρ|) ^ 4 by ring, abs_mul_abs_self]; ring
    rw [h8] at hcos
    have k3 : |X * X * X / 720| ≤ 492 / 10 ^ 17 := by
      rw [abs_of_nonneg (by positivity)]; linarith only [hX3]
    rw [show cs - Real.cos ρ = (cs - (z * q + 1)) + (z * q - X * (X / 24 + -1 / 2)) +
      (X * X * X / 720 - (Real.cos ρ - (1 - ρ ^ 2 / 2 + ρ ^ 4 / 24 - ρ ^ 6 / 720))) by rw [hX]; ring]
    refine (abs_add_three _ _ _).trans ?_
    have := abs_sub (X * X * X / 720) (Real.cos ρ - (1 - ρ ^ 2 / 2 + ρ ^ 4 / 24 - ρ ^ 6 / 720))
    linarith only [ec, m2, dzq, this, k3, hcos, hX4]

/-- One row, relative to its value `s = sin(Kπ/128 + r)`. -/
private theorem lowRow_real {S C Sr Cr ρ r s sn cs t N : ℝ} (hSr : |S - Sr| ≤ 1 / 2 ^ 51 * |Sr|)
    (hCr : |C - Cr| ≤ 1 / 2 ^ 51) (hC1 : |Cr| ≤ 1) (hsn : |sn - Real.sin ρ| ≤ 2 / 10 ^ 15 * |ρ| + 1 / 2 ^ 180)
    (hcs : |cs - Real.cos ρ| ≤ 6 / 10 ^ 15) (et : |t - C * sn| ≤ 1 / 4503599627370496 * |C * sn| + 1 / 2 ^ 200)
    (eN : |N - (S * cs + t)| ≤ 1 / 4503599627370496 * |S * cs + t| + 1 / 2 ^ 200)
    (hP : |Sr * Real.cos ρ + Cr * Real.sin ρ - s| ≤ |ρ - r|) (hS : |Sr| ≤ |s| + |r|) (hge : 99 / 100 * |r| ≤ |s|)
    (hred : |ρ - r| ≤ 8 / 2 ^ 69 * |s|) (hlow : 1 / 2 ^ 70 ≤ |s|) : |N - s| ≤ 3 / 10 ^ 14 * |s| := by
  have h1 := abs_le_of_sub hred
  have hρb : |ρ| ≤ 1011 / 1000 * |s| := by linarith only [h1, hge, abs_nonneg s]
  have hSb : |Sr| ≤ 2011 / 1000 * |s| := by linarith only [hS, hge, abs_nonneg s]
  have hsρ : |Real.sin ρ| ≤ |ρ| := Real.abs_sin_le_abs
  have bsn : |sn| ≤ 2 * |ρ| + 1 / 2 ^ 180 := by
    have := abs_le_of_sub hsn; linarith only [this, hsρ, abs_nonneg ρ]
  have bcs : |cs| ≤ 2 := by
    have := abs_le_of_sub hcs; linarith only [this, Real.abs_cos_le_one ρ]
  have bC : |C| ≤ 2 := by have := abs_le_of_sub hCr; linarith only [this, hC1]
  have bS : |S| ≤ 2 * |Sr| := by have := abs_le_of_sub hSr; linarith only [this, abs_nonneg Sr]
  have k1 := pm bC bsn
  have k2 := pm bS bcs
  have bt : |t| ≤ 5 * |ρ| + 1 / 2 ^ 175 := by
    have := abs_le_of_sub et; linarith only [this, k1, abs_nonneg ρ]
  have k3 : |S * cs + t| ≤ 4 * |Sr| + 5 * |ρ| + 1 / 2 ^ 175 := (abs_add_le _ _).trans (by linarith only [k2, bt])
  have a1 := pm hSr bcs
  have a2 := pm (le_refl |Sr|) hcs
  have a3 := pm hCr bsn
  have a4 := pm hC1 hsn
  rw [show N - s = ((N - (S * cs + t)) + (t - C * sn) + (S - Sr) * cs + Sr * (cs - Real.cos ρ)) +
    ((C - Cr) * sn + Cr * (sn - Real.sin ρ) + (Sr * Real.cos ρ + Cr * Real.sin ρ - s)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (Mathri.F64.abs_add4 _ _ _ _) (abs_add_three _ _ _)).trans ?_)
  linarith only [eN, k3, et, k1, a1, a2, a3, a4, hP, hred, hρb, hSb, hlow]

/-- The polynomials in the mode `m`. -/
private theorem lowP_spec (m : Mode) {r : Binary64} {ρ : ℝ} (fr : Fin64 r) (hρ1 : |ρ| ≤ 1 / 81)
    (hr : |val r - ρ| ≤ 3 / 2 * (1 / 4503599627370496) * |ρ| + 1 / 2 ^ 190) :
    Fin64 (lowP m r).1 ∧ Fin64 (lowP m r).2 ∧
      |val (lowP m r).1 - Real.sin ρ| ≤ 2 / 10 ^ 15 * |ρ| + 1 / 2 ^ 180 ∧
      |val (lowP m r).2 - Real.cos ρ| ≤ 6 / 10 ^ 15 := by
  obtain ⟨⟨f5, e5⟩, ⟨f3, e3⟩, ⟨f4, e4⟩, f1, v1⟩ := low_consts
  obtain ⟨-, -, -, -, ⟨fNH, vNH⟩⟩ := d1PHF_consts
  replace vNH : val (ExecFloat.Binary.ofNatBits wNH : Binary64) = -1 / 2 := by rw [vNH]; norm_num
  have h1 : ρ * ρ ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have br : |val r| ≤ 1 := by have := abs_le_of_sub hr; linarith only [this, hρ1]
  have b5 : |val (ExecFloat.Binary.ofNatBits wL5 : Binary64)| ≤ 1 := by
    have := abs_le_of_sub e5; norm_num at this ⊢; linarith only [this]
  have b3 : |val (ExecFloat.Binary.ofNatBits wL3 : Binary64)| ≤ 1 := by
    have := abs_le_of_sub e3; norm_num at this ⊢; linarith only [this]
  have b4 : |val (ExecFloat.Binary.ofNatBits wL4 : Binary64)| ≤ 1 := by
    have := abs_le_of_sub e4; norm_num at this ⊢; linarith only [this]
  have bN : |val (ExecFloat.Binary.ofNatBits wNH : Binary64)| ≤ 1 := by rw [vNH]; norm_num
  have b1 : |val (ExecFloat.Binary.ofNatBits wL1 : Binary64)| ≤ 1 := by rw [v1, abs_one]
  obtain ⟨fz, ez, bz⟩ := rm_mul m fr fr br br (by norm_num)
  obtain ⟨f3', e3', g3⟩ := rm_mul m fr fz br bz (by norm_num)
  obtain ⟨fp, ep, bp⟩ := rm_fma m fz f5 f3 bz b5 b3 (by norm_num)
  obtain ⟨fs, es, -⟩ := rm_fma m f3' fp fr g3 bp br (by norm_num)
  obtain ⟨fq, eq, bq⟩ := rm_fma m fz f4 fNH bz b4 bN (by norm_num)
  obtain ⟨fc, ec, -⟩ := rm_fma m fz fq f1 bz bq b1 (by norm_num)
  rw [vNH] at eq; rw [v1] at ec
  exact ⟨fs, fc, lowP_real rfl h1 hr (weakenM ez) (weakenM e3') e5 e3 e4 (weakenM ep) (weakenM eq) (weakenM es)
    (weakenM ec)⟩

/-- A row in the mode `m`. -/
private theorem lowRow_spec (m : Mode) {S C sn cs : Binary64} (fS : Fin64 S) (fC : Fin64 C) (fn : Fin64 sn)
    (fc : Fin64 cs) (bS : |val S| ≤ 1) (bC : |val C| ≤ 1) (bn : |val sn| ≤ 2) (bc : |val cs| ≤ 2) :
    Fin64 (lowRow m S C sn cs) ∧ ∃ t : ℝ,
      |t - val C * val sn| ≤ 1 / 4503599627370496 * |val C * val sn| + 1 / 2 ^ 200 ∧
      |val (lowRow m S C sn cs) - (val S * val cs + t)| ≤
        1 / 4503599627370496 * |val S * val cs + t| + 1 / 2 ^ 200 := by
  obtain ⟨ft, et, bt⟩ := rm_mul m fC fn bC bn (by norm_num)
  obtain ⟨fN, eN, -⟩ := rm_fma m fS fc ft bS bc bt (by norm_num)
  exact ⟨fN, _, weakenM et, weakenM eN⟩

/-- **The quotient**, within `2^10` ulps in any mode, for a reduction `R` near `X - Kπ/128`. -/
theorem lowKer_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) (m : Mode)
    {R : BitVec 32 × Binary64 × Binary64} {X : ℝ} {K : ℤ} (H : WRed R X K)
    (hs1 : 1 / 2 ^ 61 ≤ |Real.sin X|) (hc1 : 1 / 2 ^ 61 ≤ |Real.cos X|)
    (hs2 : |X| < 2 ^ 29 → |X| ≤ 2 ^ 84 * |Real.sin X|) (hc2 : |X| < 2 ^ 29 → |X| ≤ 2 ^ 84 * |Real.cos X|) :
    Fin64 (lowKer T.ws m R.1 (ExecFloat.Binary.add R.2.1 R.2.2 m)) ∧
      |val (lowKer T.ws m R.1 (ExecFloat.Binary.add R.2.1 R.2.2 m)) - Real.tan X| ≤
        1 / 2 ^ 43 * |Real.tan X| := by
  obtain ⟨hidx, frh, frl, hr, hh, hrh0, hρ1, hrel⟩ := H
  obtain ⟨i, rh, rl⟩ := R
  dsimp only at hidx frh frl hh hrh0 hρ1 hrel ⊢
  set r := X - K * Real.pi / 128 with hrd
  have le70 : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61 := by norm_num
  have eS : Real.sin X = Real.sin (K * Real.pi / 128 + r) := by congr 1; rw [hrd]; ring
  have eC : Real.cos X = Real.cos (K * Real.pi / 128 + r) := by congr 1; rw [hrd]; ring
  have e64 : ((K + 64 : ℤ) : ℝ) * Real.pi / 128 = K * Real.pi / 128 + Real.pi / 2 := by push_cast; ring
  have eC' : Real.cos X = Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + r) := by
    rw [e64, show K * Real.pi / 128 + Real.pi / 2 + r = K * Real.pi / 128 + r + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, eC]
  have gS := qk_sin_ge K hr
  rw [← eS] at gS
  have gC := qk_sin_ge (K + 64) hr
  rw [← eC'] at gC
  obtain ⟨sR, -⟩ := hrel _ gS (le70.trans hs1) hs2 (fun _ => hs1)
  obtain ⟨cR, -⟩ := hrel _ gC (le70.trans hc1) hc2 (fun _ => hc1)
  have hi64 := Mathri.Cos.idx_add64 hidx
  obtain ⟨sh, sl, ch, cl, ⟨w0, w1, w2, w3⟩, ⟨f0, f1, f2, f3⟩, ⟨hSH, hSL, -, -⟩, -, tS, -⟩ := qk_row hok hcr hidx
  obtain ⟨sh', sl', _, _, ⟨u0, u1, -, -⟩, -, ⟨hCH, hCL, -, -⟩, -, tC, -⟩ := qk_row hok hcr hi64
  obtain ⟨t0, t1, -, -⟩ := tabRot_get hw i
  rw [t0, w2] at u0; rw [t1, w3] at u1
  rw [e64, Real.sin_add_pi_div_two, ← u0, ← u1] at tC
  rw [← u0] at hCH; rw [← u0, ← u1] at hCL
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  obtain ⟨fr, vr⟩ := addM_err m frh frl (by linarith only [hρ1, big])
  have hrr : |val (ExecFloat.Binary.add rh rl m) - (val rh + val rl)| ≤
      3 / 2 * (1 / 4503599627370496) * |val rh + val rl| + 1 / 2 ^ 190 := by
    have := weakenM vr; linarith only [this, abs_nonneg (val rh + val rl)]
  have hiS := tw_hi hSL tS
  have hiC := tw_hi hCL tC
  have bS := Real.abs_sin_le_one (K * Real.pi / 128)
  have bC := Real.abs_cos_le_one (K * Real.pi / 128)
  obtain ⟨fn, fc, en, ec⟩ := lowP_spec m fr hρ1 hrr
  have bn : |val (lowP m (ExecFloat.Binary.add rh rl m)).1| ≤ 2 := by
    have := abs_le_of_sub en
    linarith only [this, Real.abs_sin_le_one (val rh + val rl), hρ1]
  have bc : |val (lowP m (ExecFloat.Binary.add rh rl m)).2| ≤ 2 := by
    have := abs_le_of_sub ec; linarith only [this, Real.abs_cos_le_one (val rh + val rl)]
  obtain ⟨fN, t, et, eN⟩ := lowRow_spec m f0 f2 fn fc hSH hCH bn bc
  obtain ⟨fD, t', et', eD⟩ := lowRow_spec m f2 (neg_fin f0) fn fc hCH (by rwa [val_neg f0, abs_neg]) bn bc
  have hds := Real.abs_sin_sub_sin_le (K * Real.pi / 128 + (val rh + val rl)) (K * Real.pi / 128 + r)
  have hdc := Real.abs_cos_sub_cos_le (K * Real.pi / 128 + (val rh + val rl)) (K * Real.pi / 128 + r)
  rw [← eS, show K * Real.pi / 128 + (val rh + val rl) - (K * Real.pi / 128 + r) =
    val rh + val rl - r by ring, Real.sin_add] at hds
  rw [← eC, show K * Real.pi / 128 + (val rh + val rl) - (K * Real.pi / 128 + r) =
    val rh + val rl - r by ring, Real.cos_add, sub_eq_add_neg (Real.cos _ * Real.cos _), ← neg_mul] at hdc
  have hSs : |Real.sin (K * Real.pi / 128)| ≤ |Real.sin X| + |r| := by
    have a := Real.abs_sin_sub_sin_le (K * Real.pi / 128) (K * Real.pi / 128 + r)
    rw [← eS, show K * Real.pi / 128 - (K * Real.pi / 128 + r) = -r by ring, abs_neg] at a
    have b := abs_sub_abs_le_abs_sub (Real.sin (K * Real.pi / 128)) (Real.sin X)
    linarith only [a, b]
  have hCc : |Real.cos (K * Real.pi / 128)| ≤ |Real.cos X| + |r| := by
    have a := Real.abs_cos_sub_cos_le (K * Real.pi / 128) (K * Real.pi / 128 + r)
    rw [← eC, show K * Real.pi / 128 - (K * Real.pi / 128 + r) = -r by ring, abs_neg] at a
    have b := abs_sub_abs_le_abs_sub (Real.cos (K * Real.pi / 128)) (Real.cos X)
    linarith only [a, b]
  have nN := lowRow_real hiS (hiC.trans (by linarith only [bC])) bC en ec et eN hds hSs gS sR (le70.trans hs1)
  have nD := lowRow_real (Cr := -Real.sin (K * Real.pi / 128)) hiC (by
      rw [val_neg f0, show -val sh - -Real.sin (K * Real.pi / 128) =
        -(val sh - Real.sin (K * Real.pi / 128)) by ring, abs_neg]
      exact hiS.trans (by linarith only [bS])) (by rwa [abs_neg]) en ec et' eD hdc hCc gC cR (le70.trans hc1)
  -- the quotient
  have hs : 0 < |Real.sin X| := lt_of_lt_of_le (by norm_num) hs1
  have hc : 0 < |Real.cos X| := lt_of_lt_of_le (by norm_num) hc1
  obtain ⟨d0, hq⟩ := quot_rel nN nD (by norm_num) (by norm_num) (abs_pos.1 hc)
  rw [← Real.tan_eq_sin_div_cos] at hq
  have tp : 1 / 2 ^ 61 ≤ |Real.tan X| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ hc]; linarith only [hs1, Real.abs_cos_le_one X]
  have tb : |Real.tan X| ≤ 2 ^ 61 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ hc]; linarith only [hc1, Real.abs_sin_le_one X]
  unfold lowKer
  dsimp only
  rw [w0, w2]
  have bq := abs_le_of_sub hq
  obtain ⟨fq, eq⟩ := divM_err m fN fD d0 (by linarith only [bq, tb, big])
  have eq' := weakenM eq
  refine ⟨fq, ?_⟩
  rw [show val (ExecFloat.Binary.div (lowRow m sh ch (lowP m (ExecFloat.Binary.add rh rl m)).1
      (lowP m (ExecFloat.Binary.add rh rl m)).2) (lowRow m ch (-sh) (lowP m (ExecFloat.Binary.add rh rl m)).1
      (lowP m (ExecFloat.Binary.add rh rl m)).2) m) - Real.tan X =
    (val (ExecFloat.Binary.div (lowRow m sh ch (lowP m (ExecFloat.Binary.add rh rl m)).1
      (lowP m (ExecFloat.Binary.add rh rl m)).2) (lowRow m ch (-sh) (lowP m (ExecFloat.Binary.add rh rl m)).1
      (lowP m (ExecFloat.Binary.add rh rl m)).2) m) - val (lowRow m sh ch (lowP m (ExecFloat.Binary.add rh rl m)).1
      (lowP m (ExecFloat.Binary.add rh rl m)).2) / val (lowRow m ch (-sh) (lowP m (ExecFloat.Binary.add rh rl m)).1
      (lowP m (ExecFloat.Binary.add rh rl m)).2)) + (val (lowRow m sh ch (lowP m (ExecFloat.Binary.add rh rl m)).1
      (lowP m (ExecFloat.Binary.add rh rl m)).2) / val (lowRow m ch (-sh) (lowP m (ExecFloat.Binary.add rh rl m)).1
      (lowP m (ExecFloat.Binary.add rh rl m)).2) - Real.tan X) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [eq', bq, hq, tp]

/-- **Within `2^10` ulps in any mode**; `x` itself at `±0`. -/
theorem tanLowF_spec (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) (m : Mode)
    {x : Binary64} (hx : Fin64 x) :
    Fin64 (tanLowF vec T.ws m x) ∧
      |val (tanLowF vec T.ws m x) - Real.tan (val x)| ≤ 2 ^ (10 : ℤ) * ulp (Real.tan (val x)) ∧
      (val x = 0 → tanLowF vec T.ws m x = x) := by
  unfold tanLowF
  split_ifs with h
  · exact ⟨hx, (tw_tiny hx h).trans (ulp_le_zpow_mul (by norm_num) _), fun _ => rfl⟩
  have hlo := (anLo_cond hx).2 h
  obtain ⟨K, H⟩ := wRedM_ok vec m hx hlo
  have rel := tw_rel (onGrid_val hx) hlo
  obtain ⟨f, e⟩ := lowKer_near hok hcr hw m H (tnSin_low hx hlo)
    (Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)) (fun h => (rel h).1) (fun h => (rel h).2)
  refine ⟨f, e.trans ?_, fun h0 => ?_⟩
  · have hU := mul_le_mul_of_nonneg_left (ulp_ge (Real.tan (val x))) (by norm_num : (0 : ℝ) ≤ 2 ^ (10 : ℤ))
    refine le_trans (le_of_eq ?_) hU
    rw [← mul_assoc]; norm_num
  · rw [h0, abs_zero] at hlo; norm_num at hlo

/-- A program of `tan` within `2^p` ulp, `p ≥ 10`, run outside round-to-nearest as `tanLowFn` on every finite `x`
(`Mathri.AltMode64`). -/
theorem tanLow_alt64_spec (vec : Bool) {f : Fn1D} {p : ℤ} (hp : 10 ≤ p) (hf : TanSpec64 f.run p) {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (hw : tabRot T.ws = true) (name : String) (m : Mode) (hm : m.InC) :
    TanSpec64 (f.runAlt64 (tanLowFn vec T.ws name) wAnInf m) p :=
  tan_alt64_of hf m hm fun _ x hx => by
    rw [tanLowFn_runM]
    obtain ⟨g1, g2, g3⟩ := tanLowF_spec vec hok hcr hw m hx
    exact ⟨g1, g2.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
      ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _))), g3⟩

end Mathri.Tan
