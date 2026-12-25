/-
The fast kernels of the low `pN` tiers of the binary64 `sin`, `cos` and `tan`, for the shell of
`Mathri.Sin.F64.Short`: no low parts of the table, and the higher terms on a step of the reduction
before the last:

    z = r1·r1
    sn = fma(r1·z, fma(z, S5, S3), r2);  cs = fma(z, fma(z, C4, -1/2), 1)       p9, p10
    z = rh·rh
    sn = fma(rh·z, S3, r1);              cs = fma(z, -1/2, 1)                    p26, p27
    sin: fma(s, cs, c·sn)                tan: the same over fma(c, cs, -s·sn)

`rh` is within `4.1e-11` of `ρ` (`ShIn.rh_near`), which moves `cs` by `5e-13`: too much for `p9`.
-/
module

public import Mathri.Sin.F64.Short
public import Mathri.Sin.F64.ShortRow
public import Mathri.Sin.F64.CR.QuickReal
import Mathri.Sin.F64.CR.QuickKernel
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.P9.Kernel

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- `(sn, cs)` of `p9`. -/
def sh9P (kf rh : Binary64) : Binary64 × Binary64 :=
  let r1 := shR1 kf rh
  let z := r1 * r1
  (ExecFloat.Binary.fma (r1 * z)
      (ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wS2) (ExecFloat.Binary.ofNatBits wS1)) (shR2 kf r1),
    ExecFloat.Binary.fma z
      (ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wC2) (ExecFloat.Binary.ofNatBits wNH))
      (ExecFloat.Binary.ofNatBits wONE))

/-- `(sn, cs)` of `p26`. -/
def sh26P (kf rh : Binary64) : Binary64 × Binary64 :=
  let z := rh * rh
  (ExecFloat.Binary.fma (rh * z) (ExecFloat.Binary.ofNatBits wS1) (shR1 kf rh),
    ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wNH) (ExecFloat.Binary.ofNatBits wONE))

/-- One row on `(sn, cs)`. -/
def shLowRow (s c sn cs : Binary64) : Binary64 := ExecFloat.Binary.fma s cs (c * sn)

/-- The `sin` kernel on the polynomials `P`. -/
def shLowKer (P : Binary64 → Binary64 → Binary64 × Binary64) (ws : List (BitVec 64)) (i : BitVec 32)
    (kf rh : Binary64) : Binary64 :=
  shLowRow (shWord ws i 0#32) (shWord ws i 2#32) (P kf rh).1 (P kf rh).2

/-- The `tan` kernel. -/
def shLowTan (P : Binary64 → Binary64 → Binary64 × Binary64) (ws : List (BitVec 64)) (i : BitVec 32)
    (kf rh : Binary64) : Binary64 :=
  shLowRow (shWord ws i 0#32) (shWord ws i 2#32) (P kf rh).1 (P kf rh).2 /
    shLowRow (shWord ws i 2#32) (-shWord ws i 0#32) (P kf rh).1 (P kf rh).2

/-- The context of the end: `[cs, sn, z, c, s, j, …]`. -/
abbrev ShLowCtx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ

/-- The two words of the row and `z`, then the polynomials and `e`. -/
def shLowIR (ws : List (BitVec 64)) {Γ : List Ty}
    (sn : Exp (.f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: Γ) .f64)
    (cs : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: Γ) .f64)
    (e : Exp (ShLowCtx (.f64 :: .f64 :: .u32 :: Γ)) .f64) : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Row i mod 256: s ~ sin a and c ~ cos a, a = i*pi/128. The higher terms are on rh.") <|
  .let_ "j" (.shl (v# 2) 2)
  (.let_ "s" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "c" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (2#32)))))
  (.let_ "z" (.mul64 (v# 3) (v# 3)) (.note (.rem "sn ~ sin r and cs ~ cos r; the result is from s*cs + c*sn.") <|
     .let_ "sn" sn (.let_ "cs" cs e)))))

/-- The ends, `sin` and `tan`. -/
def shLowSinE {Γ : List Ty} : Exp (ShLowCtx Γ) .f64 := .fma64 (v# 4) (v# 0) (.mul64 (v# 3) (v# 1))
def shLowTanE {Γ : List Ty} : Exp (ShLowCtx Γ) .f64 :=
  .div64 (.fma64 (v# 4) (v# 0) (.mul64 (v# 3) (v# 1)))
    (.fma64 (v# 3) (v# 0) (.mul64 (.neg64 (v# 4)) (v# 1)))

/-- The kernel of `p9`: `r1`, the row, `z`, the polynomials, and `e`. -/
def sh9IR (ws : List (BitVec 64)) {Γ : List Ty}
    (e : Exp (ShLowCtx (.f64 :: .f64 :: .f64 :: .u32 :: Γ)) .f64) : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "r = rh - kf*P2, one step before the last of the reduction, for the higher terms.") <|
  .let_ "r" (.fma64 (v# 1) (.f64 wNP2) (v# 0))
  (.note (.rem "Row i mod 256: s ~ sin a and c ~ cos a, a = i*pi/128.") <|
   .let_ "j" (.shl (v# 3) 2)
  (.let_ "s" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "c" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (2#32)))))
  (.let_ "z" (.mul64 (v# 3) (v# 3))
  (.note (.rem "sn ~ sin r and cs ~ cos r; the result is from s*cs + c*sn.") <|
   .let_ "sn" (.fma64 (.mul64 (v# 4) (v# 0)) (.fma64 (v# 0) (.f64 wS2) (.f64 wS1))
    (.fma64 (v# 6) (.f64 wNP3) (v# 4)))
  (.let_ "cs" (.fma64 (v# 1) (.fma64 (v# 1) (.f64 wC2) (.f64 wNH)) (.f64 wONE)) e))))))
/-- `sn` and `cs` of `p26`. -/
def sh26Sn {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .fma64 (.mul64 (v# 4) (v# 0)) (.f64 wS1) (.fma64 (v# 5) (.f64 wNP2) (v# 4))
def sh26Cs {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .fma64 (v# 1) (.f64 wNH) (.f64 wONE)

theorem sh9Sin_eval (ws : List (BitVec 64)) :
    D1KerIR (sh9IR ws shLowSinE) (shLowKer sh9P ws) := by
  intro Γ i kf rh ρ
  simp only [sh9IR, shLowSinE, Exp.evalP, Env.get, shLowKer, sh9P, shLowRow, shWord,
    shR1, shR2, BitVec.add_zero]

theorem sh26Sin_eval (ws : List (BitVec 64)) :
    D1KerIR (shLowIR ws sh26Sn sh26Cs shLowSinE) (shLowKer sh26P ws) := by
  intro Γ i kf rh ρ
  simp only [shLowIR, sh26Sn, sh26Cs, shLowSinE, Exp.evalP, Env.get, shLowKer, sh26P, shLowRow, shWord,
    shR1, BitVec.add_zero]

theorem sh9Tan_eval (ws : List (BitVec 64)) :
    D1KerIR (sh9IR ws shLowTanE) (shLowTan sh9P ws) := by
  intro Γ i kf rh ρ
  simp only [sh9IR, shLowTanE, Exp.evalP, Env.get, shLowTan, sh9P, shLowRow, shWord,
    shR1, shR2, BitVec.add_zero]

theorem sh26Tan_eval (ws : List (BitVec 64)) :
    D1KerIR (shLowIR ws sh26Sn sh26Cs shLowTanE) (shLowTan sh26P ws) := by
  intro Γ i kf rh ρ
  simp only [shLowIR, sh26Sn, sh26Cs, shLowTanE, Exp.evalP, Env.get, shLowTan, sh26P, shLowRow, shWord,
    shR1, BitVec.add_zero]

/-! ## The polynomials -/

/-- What the rows ask of `(sn, cs)`. -/
structure ShLowOK (sn cs : Binary64) (ρ Ec Es Et : ℝ) : Prop where
  fs : Fin64 sn
  fc : Fin64 cs
  ec : |val cs - Real.cos ρ| ≤ Ec
  es : |val sn - Real.sin ρ| ≤ Es * |ρ| + Et

/-- The square of `h` near `ρ`, and `h³`. -/
theorem sh_sq {h ρ z r3 : ℝ} (hρ : |ρ| ≤ 12273 / 1000000) (hh : |h - ρ| ≤ 64 / 10 ^ 14)
    (ez : |z - h * h| ≤ 1 / 9007199254740992 * |h * h| + 1 / 2 ^ 200)
    (e3 : |r3 - h * z| ≤ 1 / 9007199254740992 * |h * z| + 1 / 2 ^ 200) :
    |z - ρ * ρ| ≤ 1573 / 10 ^ 17 ∧ |z| ≤ 1507 / 10 ^ 7 ∧
      |r3 - ρ * (ρ * ρ)| ≤ 25 / 10 ^ 15 * |ρ| + 1 / 10 ^ 36 ∧ |r3| ≤ 1508 / 10 ^ 7 * |ρ| + 1 / 10 ^ 27 := by
  have ha := abs_nonneg ρ
  have hX : ρ * ρ ≤ 15063 / 10 ^ 8 := by
    rw [← abs_mul_abs_self]; exact (mul_le_mul hρ hρ ha (by norm_num)).trans (by norm_num)
  have hX0 := mul_self_nonneg ρ
  have hXa : |ρ * ρ| = ρ * ρ := abs_of_nonneg hX0
  -- `h² - ρ²`, with one factor `|ρ|` kept
  have hd : |h * h - ρ * ρ| ≤ 128 / 10 ^ 14 * |ρ| + 41 / 10 ^ 26 := by
    have e : h * h - ρ * ρ = (h - ρ) * (h - ρ) + 2 * (ρ * (h - ρ)) := by ring
    rw [e]
    have a := pm hh hh
    have b := pm (le_refl |ρ|) hh
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul 2, abs_two]; linarith only [a, b]
  have hhb : |h * h| ≤ 15064 / 10 ^ 8 := by
    have := abs_le_of_sub hd; rw [hXa] at this; linarith only [this, hX, hρ]
  have h0 : |h| ≤ |ρ| + 64 / 10 ^ 14 := abs_le_of_sub hh
  have hz : |z - ρ * ρ| ≤ 1573 / 10 ^ 17 := by
    rw [show z - ρ * ρ = (z - h * h) + (h * h - ρ * ρ) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [ez, hd, hhb, hρ]
  have hzb : |z| ≤ 1507 / 10 ^ 7 := by
    have := abs_le_of_sub hz; rw [hXa] at this; linarith only [this, hX]
  -- `h² - ρ²` again, for `h·z`: relative to `|ρ|`
  have hhz : |h * z| ≤ 1507 / 10 ^ 7 * |ρ| + 1 / 10 ^ 16 := by
    have := pm h0 hzb; linarith only [this]
  have hhh : |h * h| ≤ 1229 / 10 ^ 5 * |ρ| + 41 / 10 ^ 26 := by
    have a := mul_le_mul_of_nonneg_right hρ ha
    rw [abs_mul_abs_self] at a
    have := abs_le_of_sub hd; rw [hXa] at this; linarith only [this, a, ha]
  have hz2 : |z - ρ * ρ| ≤ 1282 / 10 ^ 15 * |ρ| + 42 / 10 ^ 26 := by
    rw [show z - ρ * ρ = (z - h * h) + (h * h - ρ * ρ) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [ez, hd, hhh, ha]
  have hz3 : |h * z - ρ * (ρ * ρ)| ≤ 249 / 10 ^ 16 * |ρ| + 5 / 10 ^ 37 := by
    have e : h * z - ρ * (ρ * ρ) = ρ * (z - ρ * ρ) + (h - ρ) * (z - ρ * ρ) + (h - ρ) * (ρ * ρ) := by ring
    rw [e]
    have a := pm (le_refl |ρ|) hz
    have b := pm hh hz2
    have c := pm hh (hXa.le.trans (show ρ * ρ ≤ 12273 / 1000000 * |ρ| by
      rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hρ ha))
    refine (abs_add_three _ _ _).trans ?_
    linarith only [a, b, c, ha]
  have hρ3 : |ρ * (ρ * ρ)| ≤ 15063 / 10 ^ 8 * |ρ| := by
    rw [abs_mul, hXa, mul_comm]; exact mul_le_mul_of_nonneg_right hX ha
  have hhz' := abs_le_of_sub hz3
  have h3 : |r3 - ρ * (ρ * ρ)| ≤ 25 / 10 ^ 15 * |ρ| + 1 / 10 ^ 36 := by
    rw [show r3 - ρ * (ρ * ρ) = (r3 - h * z) + (h * z - ρ * (ρ * ρ)) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [e3, hz3, hhz', hρ3, ha]
  refine ⟨hz, hzb, h3, ?_⟩
  have := abs_le_of_sub h3; linarith only [this, hρ3, ha]

/-- The same for an `h` farther from `ρ`. -/
private theorem sh_sq26 {h ρ z r3 : ℝ} (hρ : |ρ| ≤ 12273 / 1000000) (hh : |h - ρ| ≤ 41 / 10 ^ 12)
    (ez : |z - h * h| ≤ 1 / 9007199254740992 * |h * h| + 1 / 2 ^ 200)
    (e3 : |r3 - h * z| ≤ 1 / 9007199254740992 * |h * z| + 1 / 2 ^ 200) :
    |z - ρ * ρ| ≤ 101 / 10 ^ 14 ∧ |z| ≤ 1507 / 10 ^ 7 ∧
      |r3 - ρ * (ρ * ρ)| ≤ 153 / 10 ^ 14 * |ρ| + 2 / 10 ^ 30 ∧ |r3| ≤ 1508 / 10 ^ 7 * |ρ| + 1 / 10 ^ 27 := by
  have ha := abs_nonneg ρ
  have hX : ρ * ρ ≤ 15063 / 10 ^ 8 := by
    rw [← abs_mul_abs_self]; exact (mul_le_mul hρ hρ ha (by norm_num)).trans (by norm_num)
  have hX0 := mul_self_nonneg ρ
  have hXa : |ρ * ρ| = ρ * ρ := abs_of_nonneg hX0
  -- `h² - ρ²`, with one factor `|ρ|` kept
  have hd : |h * h - ρ * ρ| ≤ 82 / 10 ^ 12 * |ρ| + 17 / 10 ^ 22 := by
    have e : h * h - ρ * ρ = (h - ρ) * (h - ρ) + 2 * (ρ * (h - ρ)) := by ring
    rw [e]
    have a := pm hh hh
    have b := pm (le_refl |ρ|) hh
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul 2, abs_two]; linarith only [a, b]
  have hhb : |h * h| ≤ 15064 / 10 ^ 8 := by
    have := abs_le_of_sub hd; rw [hXa] at this; linarith only [this, hX, hρ]
  have h0 : |h| ≤ |ρ| + 41 / 10 ^ 12 := abs_le_of_sub hh
  have hz : |z - ρ * ρ| ≤ 101 / 10 ^ 14 := by
    rw [show z - ρ * ρ = (z - h * h) + (h * h - ρ * ρ) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [ez, hd, hhb, hρ]
  have hzb : |z| ≤ 1507 / 10 ^ 7 := by
    have := abs_le_of_sub hz; rw [hXa] at this; linarith only [this, hX]
  -- `h² - ρ²` again, for `h·z`: relative to `|ρ|`
  have hhz : |h * z| ≤ 1507 / 10 ^ 7 * |ρ| + 1 / 10 ^ 14 := by
    have := pm h0 hzb; linarith only [this]
  have hhh : |h * h| ≤ 1229 / 10 ^ 5 * |ρ| + 17 / 10 ^ 22 := by
    have a := mul_le_mul_of_nonneg_right hρ ha
    rw [abs_mul_abs_self] at a
    have := abs_le_of_sub hd; rw [hXa] at this; linarith only [this, a, ha]
  have hz2 : |z - ρ * ρ| ≤ 83 / 10 ^ 12 * |ρ| + 18 / 10 ^ 22 := by
    rw [show z - ρ * ρ = (z - h * h) + (h * h - ρ * ρ) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [ez, hd, hhh, ha]
  have hz3 : |h * z - ρ * (ρ * ρ)| ≤ 152 / 10 ^ 14 * |ρ| + 8 / 10 ^ 32 := by
    have e : h * z - ρ * (ρ * ρ) = ρ * (z - ρ * ρ) + (h - ρ) * (z - ρ * ρ) + (h - ρ) * (ρ * ρ) := by ring
    rw [e]
    have a := pm (le_refl |ρ|) hz
    have b := pm hh hz2
    have c := pm hh (hXa.le.trans (show ρ * ρ ≤ 12273 / 1000000 * |ρ| by
      rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hρ ha))
    refine (abs_add_three _ _ _).trans ?_
    linarith only [a, b, c, ha]
  have hρ3 : |ρ * (ρ * ρ)| ≤ 15063 / 10 ^ 8 * |ρ| := by
    rw [abs_mul, hXa, mul_comm]; exact mul_le_mul_of_nonneg_right hX ha
  have hhz' := abs_le_of_sub hz3
  have h3 : |r3 - ρ * (ρ * ρ)| ≤ 153 / 10 ^ 14 * |ρ| + 2 / 10 ^ 30 := by
    rw [show r3 - ρ * (ρ * ρ) = (r3 - h * z) + (h * z - ρ * (ρ * ρ)) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [e3, hz3, hhz', hρ3, ha]
  refine ⟨hz, hzb, h3, ?_⟩
  have := abs_le_of_sub h3; linarith only [this, hρ3, ha]

theorem sh_low_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wS1 : Binary64) ∧ val (ExecFloat.Binary.ofNatBits wS1 : Binary64) = (qkS3 : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wS2 : Binary64) ∧ val (ExecFloat.Binary.ofNatBits wS2 : Binary64) = (qkS5 : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wC2 : Binary64) ∧ |val (ExecFloat.Binary.ofNatBits wC2 : Binary64) - 1 / 24| ≤ 1 / 2 ^ 50) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wNH : Binary64) ∧ val (ExecFloat.Binary.ofNatBits wNH : Binary64) = -1 / 2) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wONE : Binary64) ∧ val (ExecFloat.Binary.ofNatBits wONE : Binary64) = 1) := by
  obtain ⟨⟨fS1, vS1⟩, ⟨fS2, vS2⟩, -, ⟨fC2, vC2⟩, -⟩ := d1_coeffs
  obtain ⟨-, -, -, -, ⟨fNH, vNH⟩⟩ := d1PHF_consts
  have h1 := of_decodes (w := wONE) (q := 1) (by decide +kernel)
  refine ⟨⟨fS1, ?_⟩, ⟨fS2, ?_⟩, ⟨fC2, ?_⟩, ⟨fNH, by rw [vNH]; norm_num⟩, ⟨h1.1, by rw [h1.2]; norm_num⟩⟩
  · rw [vS1]; unfold d1S1 qkS3; push_cast; norm_num
  · rw [vS2]; unfold d1S2 qkS5; push_cast; norm_num
  · rw [vC2]; unfold d1C2; push_cast; norm_num [abs_le]

/-- `cos ρ` and `sin ρ` by their polynomials, on `|ρ| ≤ 0.012273`. -/
theorem sh_taylor {ρ : ℝ} (hρ : |ρ| ≤ 12273 / 1000000) :
    |Real.cos ρ - (1 - ρ * ρ / 2 + ρ * ρ * (ρ * ρ) / 24)| ≤ 48 / 10 ^ 16 ∧
      |Real.sin ρ - ρ - ρ * (ρ * ρ) * (qkS3 + ρ * ρ * qkS5)| ≤ 7 / 10 ^ 16 * |ρ| := by
  have ha := abs_nonneg ρ
  have hX : ρ * ρ ≤ 15063 / 10 ^ 8 := by
    rw [← abs_mul_abs_self]; exact (mul_le_mul hρ hρ ha (by norm_num)).trans (by norm_num)
  have hX0 := mul_self_nonneg ρ
  obtain ⟨X, hXd⟩ : ∃ X, X = ρ * ρ := ⟨_, rfl⟩
  have h1 : X ≤ 1 / 6561 := by rw [hXd]; exact hX.trans (by norm_num)
  have hc := qk_polyc hXd h1
  have hs := qk_polys hXd h1
  rw [← hXd] at hX hX0 ⊢
  have hXa : |X| ≤ 15063 / 10 ^ 8 := by rwa [abs_of_nonneg hX0]
  have hX2 := pm hXa hXa
  have c4 : |(qkC4 : ℝ) - 1 / 24| ≤ 1 / 10 ^ 12 := by unfold qkC4; push_cast; norm_num [abs_le]
  have c6 : |(qkC6 : ℝ)| ≤ 13889 / 10 ^ 7 := by unfold qkC6; push_cast; norm_num [abs_le]
  have s7 : |(qkS7 : ℝ)| ≤ 1985 / 10 ^ 7 := by unfold qkS7; push_cast; norm_num [abs_le]
  constructor
  · have e : Real.cos ρ - (1 - X / 2 + X * X / 24) =
        (Real.cos ρ - 1 - X * (-1 / 2 + X * qkC4 + X * X * qkC6)) + X * X * (qkC4 - 1 / 24) +
          X * X * X * qkC6 := by ring
    rw [e]
    have a := pm hX2 c4
    have b := pm (pm hX2 hXa) c6
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hc, a, b, hX]
  · have e : Real.sin ρ - ρ - ρ * X * (qkS3 + X * qkS5) =
        (Real.sin ρ - ρ - ρ * X * (qkS3 + X * (qkS5 + X * qkS7))) + ρ * (X * X * X * qkS7) := by ring
    rw [e]
    have b := pm (le_refl |ρ|) (pm (pm hX2 hXa) s7)
    have d := mul_le_mul_of_nonneg_left hX ha
    refine (abs_add_le _ _).trans ?_
    linarith only [hs, b, d, ha]

theorem sh9P_ok {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShIn i kf rh K k ρ) :
    ShLowOK (sh9P kf rh).1 (sh9P kf rh).2 ρ (13 / 10 ^ 15) (6 / 10 ^ 15) (1 / 10 ^ 36) := by
  obtain ⟨⟨fS1, vS1⟩, ⟨fS2, vS2⟩, ⟨fC2, vC2⟩, ⟨fNH, vNH⟩, ⟨fO, vO⟩⟩ := sh_low_consts
  have hρ := h.bρ
  have ha := abs_nonneg ρ
  obtain ⟨f1, -⟩ := h.r1
  have hn : |val (shR1 kf rh) - ρ| ≤ 64 / 10 ^ 14 := h.r1_err.trans (by linarith only [hρ])
  have b0 : |val (shR1 kf rh)| ≤ 1 := by have := abs_le_of_sub hn; linarith only [this, hρ]
  obtain ⟨f2, -⟩ := h.r2
  have e2 := h.r2_err
  have b2 : |val (shR2 kf (shR1 kf rh))| ≤ 1 := by have := abs_le_of_sub e2; linarith only [this, hρ]
  have s3 : |(qkS3 : ℝ)| ≤ 1667 / 10000 := by unfold qkS3; push_cast; norm_num [abs_le]
  have s5 : |(qkS5 : ℝ)| ≤ 84 / 10000 := by unfold qkS5; push_cast; norm_num [abs_le]
  have c4 : |val (ExecFloat.Binary.ofNatBits wC2 : Binary64)| ≤ 42 / 1000 := by
    have := abs_le_of_sub vC2; refine this.trans ?_; norm_num [abs_le]
  have bS1 : |val (ExecFloat.Binary.ofNatBits wS1 : Binary64)| ≤ 1 := by rw [vS1]; linarith only [s3]
  have bS2 : |val (ExecFloat.Binary.ofNatBits wS2 : Binary64)| ≤ 1 := by rw [vS2]; linarith only [s5]
  have bNH : |val (ExecFloat.Binary.ofNatBits wNH : Binary64)| ≤ 1 := by rw [vNH]; norm_num
  have bO : |val (ExecFloat.Binary.ofNatBits wONE : Binary64)| ≤ 1 := by rw [vO]; norm_num
  unfold sh9P
  dsimp only
  generalize shR1 kf rh = r1 at *
  obtain ⟨fz, ez, bz⟩ := rn_mul f1 f1 b0 b0 (by norm_num)
  obtain ⟨f3, e3, b3⟩ := rn_mul f1 fz b0 bz (by norm_num)
  obtain ⟨fp, ep, bp⟩ := rn_fma fz fS2 fS1 bz bS2 bS1 (by norm_num)
  obtain ⟨fs, es, -⟩ := rn_fma f3 fp f2 b3 bp b2 (by norm_num)
  obtain ⟨fq, eq, bq⟩ := rn_fma fz fC2 fNH bz (c4.trans (show _ ≤ (1 : ℝ) by norm_num)) bNH (by norm_num)
  obtain ⟨fc, ec, -⟩ := rn_fma fz fq fO bz bq bO (by norm_num)
  refine ⟨fs, fc, ?_, ?_⟩
  all_goals clear fs fc fq fp f3 fz bz b3 bp bq fS1 fS2 fC2 fNH fO f2 bS1 bS2 bNH bO b0 b2
  · obtain ⟨hz, hzb, -, -⟩ := sh_sq hρ hn (weaken_η ez) (weaken_η e3)
    obtain ⟨ht, -⟩ := sh_taylor hρ
    replace eq := weaken_η eq; replace ec := weaken_η ec
    rw [vNH] at eq; rw [vO] at ec
    generalize val (r1 * r1) = z at *
    generalize val (ExecFloat.Binary.fma (r1 * r1) (ExecFloat.Binary.ofNatBits wC2)
      (ExecFloat.Binary.ofNatBits wNH)) = q at *
    generalize val (ExecFloat.Binary.fma (r1 * r1) _ (ExecFloat.Binary.ofNatBits wONE)) = c at *
    generalize val (ExecFloat.Binary.ofNatBits wC2 : Binary64) = C4 at *
    have hX : |ρ * ρ| ≤ 15063 / 10 ^ 8 := (pm hρ hρ).trans (by norm_num)
    generalize ρ * ρ = X at *
    have a1 := pm hzb c4
    have a2 := pm hz c4
    have a3 := pm hX vC2
    have q1 : |q - (-1 / 2 + X / 24)| ≤ 8 / 10 ^ 16 := by
      have e : q - (-1 / 2 + X / 24) = (q - (z * C4 + -1 / 2)) + (z - X) * C4 + X * (C4 - 1 / 24) := by ring
      have m : |z * C4 + -1 / 2| ≤ 501 / 1000 := (abs_add_le _ _).trans (by
        rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num [abs_of_neg]]; linarith only [a1])
      rw [e]; refine (abs_add_three _ _ _).trans ?_
      linarith only [eq, m, a2, a3]
    have hq : |q| ≤ 501 / 1000 := by
      have := abs_le_of_sub q1
      have m : |-1 / 2 + X / 24| ≤ 1 / 2 + 1 / 10 ^ 5 := by
        rw [abs_le] at hX ⊢; constructor <;> linarith only [hX.1, hX.2]
      linarith only [this, m]
    have b1 := pm hzb hq
    have b2 := pm hz hq
    have b3 := pm hX q1
    have e : c - Real.cos ρ = (c - (z * q + 1)) + (z - X) * q + X * (q - (-1 / 2 + X / 24)) -
        (Real.cos ρ - (1 - X / 2 + X * X / 24)) := by ring
    have m : |z * q + 1| ≤ 10001 / 10000 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [b1])
    rw [e]; refine (abs_sub _ _).trans ?_
    have := abs_add_three (c - (z * q + 1)) ((z - X) * q) (X * (q - (-1 / 2 + X / 24)))
    linarith only [this, ht, ec, m, b2, b3]
  · obtain ⟨hz, hzb, h3, h3b⟩ := sh_sq hρ hn (weaken_η ez) (weaken_η e3)
    obtain ⟨-, ht⟩ := sh_taylor hρ
    replace ep := weaken_η ep; replace es := weaken_η es
    rw [vS1, vS2] at ep
    generalize val (r1 * r1) = z at *
    generalize val (r1 * (r1 * r1)) = r3 at *
    generalize val (ExecFloat.Binary.fma (r1 * r1) (ExecFloat.Binary.ofNatBits wS2)
      (ExecFloat.Binary.ofNatBits wS1)) = p at *
    generalize val (ExecFloat.Binary.fma (r1 * (r1 * r1)) _ _) = s at *
    generalize val (shR2 kf r1) = r at *
    generalize (qkS3 : ℝ) = S3 at *
    generalize (qkS5 : ℝ) = S5 at *
    have hX : |ρ * ρ| ≤ 15063 / 10 ^ 8 := (pm hρ hρ).trans (by norm_num)
    generalize ρ * ρ = X at *
    have a1 := pm hzb s5
    have a2 := pm hz s5
    have p1 : |p - (S3 + X * S5)| ≤ 2 / 10 ^ 16 := by
      have e : p - (S3 + X * S5) = (p - (z * S5 + S3)) + (z - X) * S5 := by ring
      have m := abs_add_le (z * S5) S3
      rw [e]; refine (abs_add_le _ _).trans ?_
      linarith only [ep, m, a1, a2, s3]
    have hp : |p| ≤ 167 / 1000 := by
      have := abs_le_of_sub p1
      have m := abs_add_le S3 (X * S5)
      have := pm hX s5
      linarith only [this, m, s3, ‹|p| ≤ _›]
    have hρX : |ρ * X| ≤ 15063 / 10 ^ 8 * |ρ| := by
      rw [mul_comm ρ X]; exact pm hX le_rfl
    have b1 := pm h3b hp
    have b2 := pm h3 hp
    have b3 := pm hρX p1
    have b4 := abs_le_of_sub e2
    have e : s - Real.sin ρ = (s - (r3 * p + r)) + (r3 - ρ * X) * p + ρ * X * (p - (S3 + X * S5)) +
        (r - ρ) - (Real.sin ρ - ρ - ρ * X * (S3 + X * S5)) := by ring
    have m := abs_add_le (r3 * p) r
    rw [e]; refine (abs_sub _ _).trans ?_
    have := abs_add4 (s - (r3 * p + r)) ((r3 - ρ * X) * p) (ρ * X * (p - (S3 + X * S5))) (r - ρ)
    linarith only [this, ht, es, m, b1, b2, b3, b4, e2, ha]

theorem sh26P_ok {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShIn i kf rh K k ρ) :
    ShLowOK (sh26P kf rh).1 (sh26P kf rh).2 ρ (96 / 10 ^ 11) (2 / 10 ^ 10) (102 / 10 ^ 29) := by
  obtain ⟨⟨fS1, vS1⟩, -, -, ⟨fNH, vNH⟩, ⟨fO, vO⟩⟩ := sh_low_consts
  have hρ := h.bρ
  have hn := h.rh_near
  have ha := abs_nonneg ρ
  have b0 : |val rh| ≤ 1 := by have := abs_le_of_sub hn; linarith only [this, hρ]
  obtain ⟨f2, -⟩ := h.r1
  have e2 := h.r1_err
  have b2 : |val (shR1 kf rh)| ≤ 1 := by have := abs_le_of_sub e2; linarith only [this, hρ]
  have s3 : |(qkS3 : ℝ)| ≤ 1667 / 10000 := by unfold qkS3; push_cast; norm_num [abs_le]
  have s5 : |(qkS5 : ℝ)| ≤ 84 / 10000 := by unfold qkS5; push_cast; norm_num [abs_le]
  have bS1 : |val (ExecFloat.Binary.ofNatBits wS1 : Binary64)| ≤ 1 := by rw [vS1]; linarith only [s3]
  have bNH : |val (ExecFloat.Binary.ofNatBits wNH : Binary64)| ≤ 1 := by rw [vNH]; norm_num
  have bO : |val (ExecFloat.Binary.ofNatBits wONE : Binary64)| ≤ 1 := by rw [vO]; norm_num
  unfold sh26P
  dsimp only
  obtain ⟨fz, ez, bz⟩ := rn_mul h.fr h.fr b0 b0 (by norm_num)
  obtain ⟨f3, e3, b3⟩ := rn_mul h.fr fz b0 bz (by norm_num)
  obtain ⟨fs, es, -⟩ := rn_fma f3 fS1 f2 b3 bS1 b2 (by norm_num)
  obtain ⟨fc, ec, -⟩ := rn_fma fz fNH fO bz bNH bO (by norm_num)
  obtain ⟨hz, hzb, h3, h3b⟩ := sh_sq26 hρ hn (weaken_η ez) (weaken_η e3)
  obtain ⟨hc, hs⟩ := sh_taylor hρ
  refine ⟨fs, fc, ?_, ?_⟩
  all_goals clear fs fc f3 fz bz b3 fS1 fNH fO f2 bS1 bNH bO b0 b2 ez e3
  · replace ec := weaken_η ec
    rw [vNH, vO] at ec
    generalize val (rh * rh) = z at *
    generalize val (ExecFloat.Binary.fma (rh * rh) _ (ExecFloat.Binary.ofNatBits wONE)) = c at *
    have hX : |ρ * ρ| ≤ 15063 / 10 ^ 8 := (pm hρ hρ).trans (by norm_num)
    generalize ρ * ρ = X at *
    have hX2 := pm hX hX
    have e : c - Real.cos ρ = (c - (z * (-1 / 2) + 1)) + (z - X) * (-1 / 2) + X * X * (-1 / 24) -
        (Real.cos ρ - (1 - X / 2 + X * X / 24)) := by ring
    have m : |z * (-1 / 2) + 1| ≤ 10001 / 10000 := by
      rw [abs_le] at hzb ⊢; constructor <;> linarith only [hzb.1, hzb.2]
    have a : |(z - X) * (-1 / 2)| ≤ 101 / 10 ^ 14 := by
      have := pm hz (show |(-1 / 2 : ℝ)| ≤ 1 by norm_num); linarith only [this]
    have b := pm hX2 (show |(-1 / 24 : ℝ)| ≤ 1 / 24 by norm_num [abs_le])
    rw [e]; refine (abs_sub _ _).trans ?_
    have := abs_add_three (c - (z * (-1 / 2) + 1)) ((z - X) * (-1 / 2)) (X * X * (-1 / 24))
    linarith only [this, hc, ec, m, a, b]
  · replace es := weaken_η es
    rw [vS1] at es
    generalize val (rh * (rh * rh)) = r3 at *
    generalize val (ExecFloat.Binary.fma (rh * (rh * rh)) _ _) = s at *
    generalize val (shR1 kf rh) = r at *
    generalize (qkS3 : ℝ) = S3 at *
    generalize (qkS5 : ℝ) = S5 at *
    have hX : |ρ * ρ| ≤ 15063 / 10 ^ 8 := (pm hρ hρ).trans (by norm_num)
    generalize ρ * ρ = X at *
    have b1 := pm h3b s3
    have b2 := pm h3 s3
    have b3 := pm (le_refl |ρ|) (pm (pm hX hX) s5)
    have b4 := abs_le_of_sub e2
    have e : s - Real.sin ρ = (s - (r3 * S3 + r)) + (r3 - ρ * X) * S3 - ρ * (X * X * S5) +
        (r - ρ) - (Real.sin ρ - ρ - ρ * X * (S3 + X * S5)) := by ring
    have m := abs_add_le (r3 * S3) r
    rw [e]; refine (abs_sub _ _).trans ?_
    have t1 := abs_add_le ((s - (r3 * S3 + r)) + (r3 - ρ * X) * S3 - ρ * (X * X * S5)) (r - ρ)
    have t2 := abs_sub ((s - (r3 * S3 + r)) + (r3 - ρ * X) * S3) (ρ * (X * X * S5))
    have t3 := abs_add_le (s - (r3 * S3 + r)) ((r3 - ρ * X) * S3)
    linarith only [t1, t2, t3, hs, es, m, b1, b2, b3, b4, e2, ha]

/-! ## A row -/

/-- **A row**, against `S·cos ρ + C·sin ρ`. -/
theorem shLowRow_spec {s c sn cs : Binary64} {S C ρ Ec Es Et : ℝ} (fs : Fin64 s) (fc : Fin64 c)
    (hC : |C| ≤ 1) (hρ : |ρ| ≤ 12273 / 1000000) (bs : |val s| ≤ 1) (bc : |val c| ≤ 1)
    (es : |val s - S| ≤ 3 / 10 ^ 15 * |S|) (ec : |val c - C| ≤ 23 / 10 ^ 17)
    (hEc : Ec ≤ 1 / 1000) (hEs : Es ≤ 1 / 1000)
    (hEt0 : 1 / 10 ^ 40 ≤ Et) (hEt : Et ≤ 1 / 10 ^ 20) (h : ShLowOK sn cs ρ Ec Es Et) :
    Fin64 (shLowRow s c sn cs) ∧ |val (shLowRow s c sn cs) - (S * Real.cos ρ + C * Real.sin ρ)| ≤
      (Ec + 5 / 10 ^ 15) * |S| + (Es + 1 / 10 ^ 15) * |ρ| + 2 * Et := by
  obtain ⟨fsn, fcs, hc, hs⟩ := h
  have ha := abs_nonneg ρ
  have hS0 := abs_nonneg S
  have hsρ : |Real.sin ρ| ≤ |ρ| := Real.abs_sin_le_abs
  have hcρ := Real.abs_cos_le_one ρ
  have hEsρ := mul_le_mul_of_nonneg_right hEs ha
  have hEcS := mul_le_mul_of_nonneg_right hEc hS0
  have bcs : |val cs| ≤ 1002 / 1000 := by have := abs_le_of_sub hc; linarith only [this, hcρ, hEc]
  have bsn : |val sn| ≤ 1002 / 1000 * |ρ| + Et := by
    have := abs_le_of_sub hs; linarith only [this, hsρ, hEsρ, ha]
  obtain ⟨f1, e1, b1⟩ := rn_mul fc fsn bc (bsn.trans (show _ ≤ (1 : ℝ) by linarith only [hρ, hEt])) (by norm_num)
  obtain ⟨f2, e2, -⟩ := rn_fma fs fcs f1 bs (bcs.trans (show _ ≤ (2 : ℝ) by norm_num)) b1 (by norm_num)
  refine ⟨f2, ?_⟩
  unfold shLowRow
  replace e1 := weaken_η e1; replace e2 := weaken_η e2
  have t1 : |val c * val sn| ≤ 1002 / 1000 * |ρ| + Et := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) bc).trans bsn
  have t2 : |val s| ≤ 1001 / 1000 * |S| := by have := abs_le_of_sub es; linarith only [this, hS0]
  have t3 := pm t2 bcs
  have t4 := pm es bcs
  have t5 := pm (le_refl |S|) hc
  have t6 := pm ec bsn
  have t7 : |C * (val sn - Real.sin ρ)| ≤ Es * |ρ| + Et := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans hs
  have t8 := abs_le_of_sub e1
  have t9 := abs_add_le (val s * val cs) (val (c * sn))
  have e : val (ExecFloat.Binary.fma s cs (c * sn)) - (S * Real.cos ρ + C * Real.sin ρ) =
      (val (ExecFloat.Binary.fma s cs (c * sn)) - (val s * val cs + val (c * sn))) +
        (val (c * sn) - val c * val sn) + (val s - S) * val cs + S * (val cs - Real.cos ρ) +
        ((val c - C) * val sn + C * (val sn - Real.sin ρ)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have u1 := abs_add4 (val (ExecFloat.Binary.fma s cs (c * sn)) - (val s * val cs + val (c * sn)))
        (val (c * sn) - val c * val sn) ((val s - S) * val cs) (S * (val cs - Real.cos ρ))
  have u2 := abs_add_le ((val c - C) * val sn) (C * (val sn - Real.sin ρ))
  linarith only [u1, u2, e1, e2, t1, t3, t4, t5, t6, t7, t8, t9, ha, hS0, hEt0]

/-- `sin a` and `ρ` against `sin(a + ρ)`. -/
theorem sh_rel (K : ℤ) {ρ : ℝ} (hρ : |ρ| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) :
    99 / 100 * |ρ| ≤ |Real.sin (K * Real.pi / 128 + ρ)| ∧
      |Real.sin (K * Real.pi / 128)| ≤ 2011 / 1000 * |Real.sin (K * Real.pi / 128 + ρ)| := by
  have hge := qk_sin_ge K hρ
  refine ⟨hge, ?_⟩
  have h1 := Real.abs_sin_sub_sin_le (K * Real.pi / 128) (K * Real.pi / 128 + ρ)
  rw [show K * Real.pi / 128 - (K * Real.pi / 128 + ρ) = -ρ by ring, abs_neg] at h1
  have h2 := abs_sub_abs_le_abs_sub (Real.sin (K * Real.pi / 128)) (Real.sin (K * Real.pi / 128 + ρ))
  linarith only [h1, h2, hge, abs_nonneg ρ]

/-- The table's leading words against the row's values. -/
theorem ShRow.lead {sh sl ch cl : Binary64} {S C : ℝ} (h : ShRow sh sl ch cl S C) :
    |val sh - S| ≤ 23 / 10 ^ 17 * |S| ∧ |val ch - C| ≤ 23 / 10 ^ 17 := by
  have h1 := h.rsl
  have h2 := h.tS
  have h3 := h.bcl
  have h4 := h.tCa
  have h0 := abs_nonneg S
  constructor
  · have a := abs_sub (val sh + val sl - S) (val sl)
    rw [show val sh + val sl - S - val sl = val sh - S by ring] at a
    have b := abs_le_of_sub (show |val sh - S| ≤ _ from a)
    have c := abs_nonneg (val sh)
    linarith only [a, b, h1, h2, h0, c]
  · have a := abs_sub (val ch + val cl - C) (val cl)
    rw [show val ch + val cl - C - val cl = val ch - C by ring] at a
    linarith only [a, h3, h4]

/-- The relative error of a row, from `ShLowOK`'s constants. -/
theorem sh_low_rel {S ρ Y v Ec Es Et E : ℝ} (hS : |S| ≤ 2011 / 1000 * |Y|) (hρ : 99 / 100 * |ρ| ≤ |Y|)
    (hY : 1 / 2 ^ 61 ≤ |Y|) (hEc : 0 ≤ Ec) (hEs : 0 ≤ Es) (hEt : 0 ≤ Et)
    (h : |v - Y| ≤ (Ec + 5 / 10 ^ 15) * |S| + (Es + 1 / 10 ^ 15) * |ρ| + 2 * Et)
    (hE : 2011 / 1000 * (Ec + 5 / 10 ^ 15) + 102 / 100 * (Es + 1 / 10 ^ 15) + 2 ^ 62 * Et ≤ E) :
    |v - Y| ≤ E * |Y| := by
  have h0 := abs_nonneg Y
  have a := mul_le_mul_of_nonneg_left hS (show 0 ≤ Ec + 5 / 10 ^ 15 by linarith only [hEc])
  have b := mul_le_mul_of_nonneg_left (show |ρ| ≤ 102 / 100 * |Y| by linarith only [hρ, h0])
    (show 0 ≤ Es + 1 / 10 ^ 15 by linarith only [hEs])
  have c := mul_le_mul_of_nonneg_left hY hEt
  have d := mul_le_mul_of_nonneg_right hE h0
  linarith only [a, b, c, d, h]

/-- The polynomials' promise on every reduction. -/
def ShPolyOK (P : Binary64 → Binary64 → Binary64 × Binary64) (Ec Es Et : ℝ) : Prop :=
  ∀ {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ}, ShIn i kf rh K k ρ →
    ShLowOK (P kf rh).1 (P kf rh).2 ρ Ec Es Et

/-- **The `sin` kernel**, relatively. -/
theorem shLowKer_rel {P : Binary64 → Binary64 → Binary64 × Binary64} {Ec Es Et E : ℝ}
    (hP : ShPolyOK P Ec Es Et) (hEc0 : 0 ≤ Ec) (hEs0 : 0 ≤ Es) (hEc : Ec ≤ 1 / 1000)
    (hEs : Es ≤ 1 / 1000) (hEt0 : 1 / 10 ^ 40 ≤ Et) (hEt : Et ≤ 1 / 10 ^ 20)
    (hE : 2011 / 1000 * (Ec + 5 / 10 ^ 15) + 102 / 100 * (Es + 1 / 10 ^ 15) + 2 ^ 62 * Et ≤ E)
    {T : D1Tab} (hT : ShTab T)
    {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShIn i kf rh K k ρ)
    (hY : 1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + ρ)|) :
    Fin64 (shLowKer P T.ws i kf rh) ∧
      |val (shLowKer P T.ws i kf rh) - Real.sin (K * Real.pi / 128 + ρ)| ≤
        E * |Real.sin (K * Real.pi / 128 + ρ)| := by
  have R := sh_row hT h.idx
  obtain ⟨l1, l2⟩ := R.lead
  obtain ⟨g1, g2⟩ := sh_rel K h.hρ
  obtain ⟨f, e⟩ := shLowRow_spec R.f0 R.f2 R.bC h.bρ R.bs R.bc (l1.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) l2 hEc hEs hEt0 hEt (hP h)
  rw [← Real.sin_add] at e
  exact ⟨f, sh_low_rel g2 g1 hY hEc0 hEs0 ((by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 40).trans hEt0) e hE⟩

/-- **`p9`**: within `2^9` ulps. -/
theorem sh9Ker_ok {T : D1Tab} (hT : ShTab T) :
    ShKerOK (shLowKer sh9P T.ws) 9 := fun h hY => by
  obtain ⟨f, e⟩ := shLowKer_rel (E := 1 / 2 ^ 44) (Et := 1 / 10 ^ 36) (fun h => sh9P_ok h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hT h hY
  exact ⟨f, ulp_of_rel64 e (by norm_num)⟩

/-- **`p26`**: within `2^26` ulps. -/
theorem sh26Ker_ok {T : D1Tab} (hT : ShTab T) :
    ShKerOK (shLowKer sh26P T.ws) 26 := fun h hY => by
  obtain ⟨f, e⟩ := shLowKer_rel (E := 1 / 2 ^ 27) (Et := 102 / 10 ^ 29) (fun h => sh26P_ok h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hT h hY
  exact ⟨f, ulp_of_rel64 e (by norm_num)⟩

end Mathri.Sin
