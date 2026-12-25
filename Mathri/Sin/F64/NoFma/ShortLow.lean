/-
The fast kernels of the low `pN` tiers of the binary64 `sin`, `cos` and `tan` without FMA, for the shell of
`Mathri.Sin.F64.NoFma.Short`: those of `Mathri.Sin.F64.ShortLow` in products and sums, both on

    r = r1 - k·M2;  z = r·r;  r' = r - k·M3
    sn = (r·z)·(z·S5 + S3) + r';   cs = z·(z·C4 - 1/2) + 1       p9, p10
    sn = (r·z)·S3 + r';            cs = z·(-1/2) + 1             p26, p27
    sin: s·cs + c·sn               tan: the same over c·cs - s·sn
-/
module

public import Mathri.Sin.F64.NoFma.Short
public import Mathri.Sin.F64.ShortLow
public import Mathri.Sin.F64.ShortRow
import Mathri.Sin.F64.CR.QuickReal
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
def shn9P (kf r1 : Binary64) : Binary64 × Binary64 :=
  let r := shnR kf r1
  let z := r * r
  (r * z * (z * ExecFloat.Binary.ofNatBits wS2 + ExecFloat.Binary.ofNatBits wS1) + shnR' kf r,
    z * (z * ExecFloat.Binary.ofNatBits wC2 + ExecFloat.Binary.ofNatBits wNH) + ExecFloat.Binary.ofNatBits wONE)

/-- `(sn, cs)` of `p26`. -/
def shn26P (kf r1 : Binary64) : Binary64 × Binary64 :=
  let r := shnR kf r1
  let z := r * r
  (r * z * ExecFloat.Binary.ofNatBits wS1 + shnR' kf r,
    z * ExecFloat.Binary.ofNatBits wNH + ExecFloat.Binary.ofNatBits wONE)

/-- One row on `(sn, cs)`. -/
def shnLowRow (s c sn cs : Binary64) : Binary64 := s * cs + c * sn

/-- The `sin` kernel on the polynomials `P`. -/
def shnLowKer (P : Binary64 → Binary64 → Binary64 × Binary64) (ws : List (BitVec 64)) (i : BitVec 32)
    (kf r1 : Binary64) : Binary64 :=
  shnLowRow (shWord ws i 0#32) (shWord ws i 2#32) (P kf r1).1 (P kf r1).2

/-- The `tan` kernel. -/
def shnLowTan (P : Binary64 → Binary64 → Binary64 × Binary64) (ws : List (BitVec 64)) (i : BitVec 32)
    (kf r1 : Binary64) : Binary64 :=
  shnLowRow (shWord ws i 0#32) (shWord ws i 2#32) (P kf r1).1 (P kf r1).2 /
    shnLowRow (shWord ws i 2#32) (-shWord ws i 0#32) (P kf r1).1 (P kf r1).2

/-- The context of the end: `[cs, sn, z, r, c, s, j, …]`. -/
abbrev ShnLowCtx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ

/-- The two words of the row, `r` and `z`, then the polynomials and `e`. -/
def shnLowIR (ws : List (BitVec 64)) {Γ : List Ty}
    (sn : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: Γ) .f64)
    (cs : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: Γ) .f64)
    (e : Exp (ShnLowCtx (.f64 :: .f64 :: .u32 :: Γ)) .f64) : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Row i mod 256: s ~ sin a and c ~ cos a, a = i*pi/128.") <|
  .let_ "j" (.shl (v# 2) 2)
  (.let_ "s" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "c" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (2#32)))))
  (.note (.rem "r = rh - kf*M2, one step before the last of the reduction, for the higher terms.") <|
   .let_ "r" (.sub64 (v# 3) (.mul64 (v# 4) (.f64 wM2)))
  (.let_ "z" (.mul64 (v# 0) (v# 0)) (.note (.rem "sn ~ sin r and cs ~ cos r; the result is from s*cs + c*sn.") <|
     .let_ "sn" sn (.let_ "cs" cs e))))))

/-- The ends, `sin` and `tan`. -/
def shnLowSinE {Γ : List Ty} : Exp (ShnLowCtx Γ) .f64 :=
  .add64 (.mul64 (v# 5) (v# 0)) (.mul64 (v# 4) (v# 1))
def shnLowTanE {Γ : List Ty} : Exp (ShnLowCtx Γ) .f64 :=
  .div64 shnLowSinE (.add64 (.mul64 (v# 4) (v# 0)) (.mul64 (.neg64 (v# 5)) (v# 1)))

/-- `sn` and `cs` of `p9`, in the contexts `[z, r, c, s, j, r1, kf, …]` and `[sn, z, r, …]`. -/
def shn9Sn {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .add64 (.mul64 (.mul64 (v# 1) (v# 0)) (.add64 (.mul64 (v# 0) (.f64 wS2)) (.f64 wS1)))
    (.sub64 (v# 1) (.mul64 (v# 6) (.f64 wM3)))
def shn9Cs {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .add64 (.mul64 (v# 1) (.add64 (.mul64 (v# 1) (.f64 wC2)) (.f64 wNH))) (.f64 wONE)

/-- `sn` and `cs` of `p26`. -/
def shn26Sn {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .add64 (.mul64 (.mul64 (v# 1) (v# 0)) (.f64 wS1)) (.sub64 (v# 1) (.mul64 (v# 6) (.f64 wM3)))
def shn26Cs {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .add64 (.mul64 (v# 1) (.f64 wNH)) (.f64 wONE)

theorem shn9Sin_eval (ws : List (BitVec 64)) :
    D1KerIR (shnLowIR ws shn9Sn shn9Cs shnLowSinE) (shnLowKer shn9P ws) := by
  intro Γ i kf r1 ρ
  simp only [shnLowIR, shn9Sn, shn9Cs, shnLowSinE, Exp.evalP, Env.get, shnLowKer, shn9P, shnLowRow, shWord,
    shnR, shnR', BitVec.add_zero]

theorem shn26Sin_eval (ws : List (BitVec 64)) :
    D1KerIR (shnLowIR ws shn26Sn shn26Cs shnLowSinE) (shnLowKer shn26P ws) := by
  intro Γ i kf r1 ρ
  simp only [shnLowIR, shn26Sn, shn26Cs, shnLowSinE, Exp.evalP, Env.get, shnLowKer, shn26P, shnLowRow, shWord,
    shnR, shnR', BitVec.add_zero]

theorem shn9Tan_eval (ws : List (BitVec 64)) :
    D1KerIR (shnLowIR ws shn9Sn shn9Cs shnLowTanE) (shnLowTan shn9P ws) := by
  intro Γ i kf r1 ρ
  simp only [shnLowIR, shn9Sn, shn9Cs, shnLowSinE, shnLowTanE, Exp.evalP, Env.get, shnLowTan, shn9P, shnLowRow,
    shWord, shnR, shnR', BitVec.add_zero]

theorem shn26Tan_eval (ws : List (BitVec 64)) :
    D1KerIR (shnLowIR ws shn26Sn shn26Cs shnLowTanE) (shnLowTan shn26P ws) := by
  intro Γ i kf r1 ρ
  simp only [shnLowIR, shn26Sn, shn26Cs, shnLowSinE, shnLowTanE, Exp.evalP, Env.get, shnLowTan, shn26P, shnLowRow,
    shWord, shnR, shnR', BitVec.add_zero]

/-! ## The polynomials -/

/-- `a·b + c` in two roundings. -/
theorem rn_ma {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hAB : A * B + C ≤ 2 ^ 60) :
    Fin64 (a * b + c) ∧ |val (a * b + c) - (val a * val b + val c)| ≤
      1 / 9007199254740992 * |val a * val b + val c| + 1001 / 1000 / 9007199254740992 * |val a * val b| +
        3 / 2 ^ 200 ∧ |val (a * b + c)| ≤ 4 * (A * B + C) + 3 := by
  have hp := pm hA hB
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have hp0 : 0 ≤ A * B := (abs_nonneg _).trans hp
  obtain ⟨f1, e1, b1⟩ := rn_mul ha hb hA hB (by linarith only [hAB, hC0])
  obtain ⟨f2, e2, b2⟩ := rn_add f1 hc b1 hC (by linarith only [hAB, hC0, hp0])
  replace e1 := weaken_η e1; replace e2 := weaken_η e2
  refine ⟨f2, ?_, by linarith only [b2, hC0, hp0]⟩
  have t1 := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
  rw [show val (a * b + c) - (val (a * b) + val c) + (val (a * b) - val a * val b) =
    val (a * b + c) - (val a * val b + val c) by ring] at t1
  have t2 := abs_add_le (val a * val b + val c) (val (a * b) - val a * val b)
  rw [show val a * val b + val c + (val (a * b) - val a * val b) = val (a * b) + val c by ring] at t2
  linarith only [t1, t2, e1, e2, abs_nonneg (val a * val b)]

theorem shn9P_ok {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShInN i kf rh K k ρ) :
    ShLowOK (shn9P kf rh).1 (shn9P kf rh).2 ρ (14 / 10 ^ 15) (7 / 10 ^ 15) (1 / 10 ^ 35) := by
  obtain ⟨⟨fS1, vS1⟩, ⟨fS2, vS2⟩, ⟨fC2, vC2⟩, ⟨fNH, vNH⟩, ⟨fO, vO⟩⟩ := sh_low_consts
  have hρ := h.bρ
  have ha := abs_nonneg ρ
  obtain ⟨-, -, f1, -⟩ := h.r
  have hk := h.bk
  obtain ⟨hn0, hrb⟩ := h.r_err
  have hn : |val (shnR kf rh) - ρ| ≤ 64 / 10 ^ 14 := by unfold ShNear at hn0; linarith only [hn0, hρ]
  have b0 : |val (shnR kf rh)| ≤ 1 := by linarith only [hrb]
  obtain ⟨-, -, f2, e2', -⟩ := h.r'
  have e2 : |val (shnR' kf (shnR kf rh)) - ρ| ≤ 201 / 100 * (1 / 9007199254740992) * |ρ| + 4 / 10 ^ 36 := by
    linarith only [e2', hk]
  clear e2' hk hrb hn0
  have b2 : |val (shnR' kf (shnR kf rh))| ≤ 1 := by have := abs_le_of_sub e2; linarith only [this, hρ]
  have s3 : |(qkS3 : ℝ)| ≤ 1667 / 10000 := by unfold qkS3; push_cast; norm_num [abs_le]
  have s5 : |(qkS5 : ℝ)| ≤ 84 / 10000 := by unfold qkS5; push_cast; norm_num [abs_le]
  have c4 : |val (ExecFloat.Binary.ofNatBits wC2 : Binary64)| ≤ 42 / 1000 := by
    have := abs_le_of_sub vC2; refine this.trans ?_; norm_num [abs_le]
  have bS1 : |val (ExecFloat.Binary.ofNatBits wS1 : Binary64)| ≤ 1 := by rw [vS1]; linarith only [s3]
  have bS2 : |val (ExecFloat.Binary.ofNatBits wS2 : Binary64)| ≤ 1 := by rw [vS2]; linarith only [s5]
  have bNH : |val (ExecFloat.Binary.ofNatBits wNH : Binary64)| ≤ 1 := by rw [vNH]; norm_num
  have bO : |val (ExecFloat.Binary.ofNatBits wONE : Binary64)| ≤ 1 := by rw [vO]; norm_num
  unfold shn9P
  dsimp only
  generalize shnR kf rh = r1 at *
  obtain ⟨fz, ez, bz⟩ := rn_mul f1 f1 b0 b0 (by norm_num)
  obtain ⟨f3, e3, b3⟩ := rn_mul f1 fz b0 bz (by norm_num)
  obtain ⟨fp, ep, bp⟩ := rn_ma fz fS2 fS1 bz bS2 bS1 (by norm_num)
  obtain ⟨fs, es, -⟩ := rn_ma f3 fp f2 b3 bp b2 (by norm_num)
  obtain ⟨fq, eq, bq⟩ := rn_ma fz fC2 fNH bz (c4.trans (show _ ≤ (1 : ℝ) by norm_num)) bNH (by norm_num)
  obtain ⟨fc, ec, -⟩ := rn_ma fz fq fO bz bq bO (by norm_num)
  refine ⟨fs, fc, ?_, ?_⟩
  all_goals clear fs fc fq fp f3 fz bz b3 bp bq fS1 fS2 fC2 fNH fO f2 bS1 bS2 bNH bO b0 b2
  · obtain ⟨hz, hzb, -, -⟩ := sh_sq hρ hn (weaken_η ez) (weaken_η e3)
    obtain ⟨ht, -⟩ := sh_taylor hρ
    rw [vNH] at eq; rw [vO] at ec
    generalize val (r1 * r1) = z at *
    generalize val (r1 * r1 * ExecFloat.Binary.ofNatBits wC2 + ExecFloat.Binary.ofNatBits wNH) = q at *
    generalize val (r1 * r1 * _ + ExecFloat.Binary.ofNatBits wONE) = c at *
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
      linarith only [eq, m, a1, a2, a3]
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
    linarith only [this, ht, ec, m, b1, b2, b3]
  · obtain ⟨hz, hzb, h3, h3b⟩ := sh_sq hρ hn (weaken_η ez) (weaken_η e3)
    obtain ⟨-, ht⟩ := sh_taylor hρ
    rw [vS1, vS2] at ep
    generalize val (r1 * r1) = z at *
    generalize val (r1 * (r1 * r1)) = r3 at *
    generalize val (r1 * r1 * ExecFloat.Binary.ofNatBits wS2 + ExecFloat.Binary.ofNatBits wS1) = p at *
    generalize val (r1 * (r1 * r1) * _ + _) = s at *
    generalize val (shnR' kf r1) = r at *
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
      linarith only [ep, m, a1, a2, s3, abs_nonneg (z * S5)]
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

theorem shn26P_ok {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShInN i kf rh K k ρ) :
    ShLowOK (shn26P kf rh).1 (shn26P kf rh).2 ρ (96 / 10 ^ 11) (2 / 10 ^ 10) (1 / 10 ^ 35) := by
  obtain ⟨⟨fS1, vS1⟩, -, -, ⟨fNH, vNH⟩, ⟨fO, vO⟩⟩ := sh_low_consts
  have hρ := h.bρ
  have ha := abs_nonneg ρ
  obtain ⟨-, -, f1, -⟩ := h.r
  have hk := h.bk
  obtain ⟨hn0, hrb⟩ := h.r_err
  have hn : |val (shnR kf rh) - ρ| ≤ 64 / 10 ^ 14 := by unfold ShNear at hn0; linarith only [hn0, hρ]
  have b0 : |val (shnR kf rh)| ≤ 1 := by linarith only [hrb]
  obtain ⟨-, -, f2, e2', -⟩ := h.r'
  have e2 : |val (shnR' kf (shnR kf rh)) - ρ| ≤ 201 / 100 * (1 / 9007199254740992) * |ρ| + 4 / 10 ^ 36 := by
    linarith only [e2', hk]
  clear e2' hk hrb hn0
  have b2 : |val (shnR' kf (shnR kf rh))| ≤ 1 := by have := abs_le_of_sub e2; linarith only [this, hρ]
  have s3 : |(qkS3 : ℝ)| ≤ 1667 / 10000 := by unfold qkS3; push_cast; norm_num [abs_le]
  have s5 : |(qkS5 : ℝ)| ≤ 84 / 10000 := by unfold qkS5; push_cast; norm_num [abs_le]
  have bS1 : |val (ExecFloat.Binary.ofNatBits wS1 : Binary64)| ≤ 1 := by rw [vS1]; linarith only [s3]
  have bNH : |val (ExecFloat.Binary.ofNatBits wNH : Binary64)| ≤ 1 := by rw [vNH]; norm_num
  have bO : |val (ExecFloat.Binary.ofNatBits wONE : Binary64)| ≤ 1 := by rw [vO]; norm_num
  unfold shn26P
  dsimp only
  generalize shnR kf rh = r1 at *
  obtain ⟨fz, ez, bz⟩ := rn_mul f1 f1 b0 b0 (by norm_num)
  obtain ⟨f3, e3, b3⟩ := rn_mul f1 fz b0 bz (by norm_num)
  obtain ⟨fs, es, -⟩ := rn_ma f3 fS1 f2 b3 bS1 b2 (by norm_num)
  obtain ⟨fc, ec, -⟩ := rn_ma fz fNH fO bz bNH bO (by norm_num)
  obtain ⟨hz, hzb, h3, h3b⟩ := sh_sq hρ hn (weaken_η ez) (weaken_η e3)
  obtain ⟨hc, hs⟩ := sh_taylor hρ
  refine ⟨fs, fc, ?_, ?_⟩
  all_goals clear fs fc f3 fz bz b3 fS1 fNH fO f2 bS1 bNH bO b0 b2 ez e3
  · rw [vNH, vO] at ec
    generalize val (r1 * r1) = z at *
    generalize val (r1 * r1 * _ + ExecFloat.Binary.ofNatBits wONE) = c at *
    have hX : |ρ * ρ| ≤ 15063 / 10 ^ 8 := (pm hρ hρ).trans (by norm_num)
    generalize ρ * ρ = X at *
    have hX2 := pm hX hX
    have e : c - Real.cos ρ = (c - (z * (-1 / 2) + 1)) + (z - X) * (-1 / 2) + X * X * (-1 / 24) -
        (Real.cos ρ - (1 - X / 2 + X * X / 24)) := by ring
    have m : |z * (-1 / 2) + 1| ≤ 10001 / 10000 := by
      rw [abs_le] at hzb ⊢; constructor <;> linarith only [hzb.1, hzb.2]
    have a : |(z - X) * (-1 / 2)| ≤ 2 / 10 ^ 14 := by
      have := pm hz (show |(-1 / 2 : ℝ)| ≤ 1 by norm_num); linarith only [this]
    have a' := pm hzb (show |(-1 / 2 : ℝ)| ≤ 1 by norm_num)
    have b := pm hX2 (show |(-1 / 24 : ℝ)| ≤ 1 / 24 by norm_num [abs_le])
    rw [e]; refine (abs_sub _ _).trans ?_
    have := abs_add_three (c - (z * (-1 / 2) + 1)) ((z - X) * (-1 / 2)) (X * X * (-1 / 24))
    linarith only [this, hc, ec, m, a, a', b]
  · rw [vS1] at es
    generalize val (r1 * (r1 * r1)) = r3 at *
    generalize val (r1 * (r1 * r1) * _ + _) = s at *
    generalize val (shnR' kf r1) = r at *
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
theorem shnLowRow_spec {s c sn cs : Binary64} {S C ρ Ec Es Et : ℝ} (fs : Fin64 s) (fc : Fin64 c)
    (hC : |C| ≤ 1) (hρ : |ρ| ≤ 12273 / 1000000) (bs : |val s| ≤ 1) (bc : |val c| ≤ 1)
    (es : |val s - S| ≤ 3 / 10 ^ 15 * |S|) (ec : |val c - C| ≤ 23 / 10 ^ 17)
    (hEc : Ec ≤ 1 / 1000) (hEs : Es ≤ 1 / 1000)
    (hEt0 : 1 / 10 ^ 40 ≤ Et) (hEt : Et ≤ 1 / 10 ^ 20) (h : ShLowOK sn cs ρ Ec Es Et) :
    Fin64 (shnLowRow s c sn cs) ∧ |val (shnLowRow s c sn cs) - (S * Real.cos ρ + C * Real.sin ρ)| ≤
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
  obtain ⟨f3, e3, b3⟩ := rn_mul fs fcs bs (bcs.trans (show _ ≤ (2 : ℝ) by norm_num)) (by norm_num)
  obtain ⟨f2, e2, -⟩ := rn_add f3 f1 b3 b1 (by norm_num)
  refine ⟨f2, ?_⟩
  unfold shnLowRow
  replace e1 := weaken_η e1; replace e2 := weaken_η e2; replace e3 := weaken_η e3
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
  have t9 := abs_add_le (val (s * cs)) (val (c * sn))
  have t10 := abs_le_of_sub e3
  have e : val (s * cs + c * sn) - (S * Real.cos ρ + C * Real.sin ρ) =
      (val (s * cs + c * sn) - (val (s * cs) + val (c * sn))) + (val (s * cs) - val s * val cs) +
        (val (c * sn) - val c * val sn) + (val s - S) * val cs + S * (val cs - Real.cos ρ) +
        ((val c - C) * val sn + C * (val sn - Real.sin ρ)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have u0 := abs_add_le (val (s * cs + c * sn) - (val (s * cs) + val (c * sn))) (val (s * cs) - val s * val cs)
  have u1 := abs_add4 ((val (s * cs + c * sn) - (val (s * cs) + val (c * sn))) + (val (s * cs) - val s * val cs))
        (val (c * sn) - val c * val sn) ((val s - S) * val cs) (S * (val cs - Real.cos ρ))
  have u2 := abs_add_le ((val c - C) * val sn) (C * (val sn - Real.sin ρ))
  linarith only [u0, u1, u2, e1, e2, e3, t10, t1, t3, t4, t5, t6, t7, t8, t9, ha, hS0, hEt0]

/-- The polynomials' promise on every reduction. -/
def ShnPolyOK (P : Binary64 → Binary64 → Binary64 × Binary64) (Ec Es Et : ℝ) : Prop :=
  ∀ {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ}, ShInN i kf rh K k ρ →
    ShLowOK (P kf rh).1 (P kf rh).2 ρ Ec Es Et

/-- **The `sin` kernel**, relatively. -/
theorem shnLowKer_rel {P : Binary64 → Binary64 → Binary64 × Binary64} {Ec Es Et E : ℝ}
    (hP : ShnPolyOK P Ec Es Et) (hEc0 : 0 ≤ Ec) (hEs0 : 0 ≤ Es) (hEc : Ec ≤ 1 / 1000)
    (hEs : Es ≤ 1 / 1000) (hEt0 : 1 / 10 ^ 40 ≤ Et) (hEt : Et ≤ 1 / 10 ^ 20)
    (hE : 2011 / 1000 * (Ec + 5 / 10 ^ 15) + 102 / 100 * (Es + 1 / 10 ^ 15) + 2 ^ 62 * Et ≤ E)
    {T : D1Tab} (hT : ShTab T)
    {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShInN i kf rh K k ρ)
    (hY : 1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + ρ)|) :
    Fin64 (shnLowKer P T.ws i kf rh) ∧
      |val (shnLowKer P T.ws i kf rh) - Real.sin (K * Real.pi / 128 + ρ)| ≤
        E * |Real.sin (K * Real.pi / 128 + ρ)| := by
  have R := sh_row hT h.idx
  obtain ⟨l1, l2⟩ := R.lead
  obtain ⟨g1, g2⟩ := sh_rel K h.hρ
  obtain ⟨f, e⟩ := shnLowRow_spec R.f0 R.f2 R.bC h.bρ R.bs R.bc (l1.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) l2 hEc hEs hEt0 hEt (hP h)
  rw [← Real.sin_add] at e
  exact ⟨f, sh_low_rel g2 g1 hY hEc0 hEs0 ((by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 40).trans hEt0) e hE⟩

/-- **`p9`**: within `2^9` ulps. -/
theorem shn9Ker_ok {T : D1Tab} (hT : ShTab T) :
    ShnKerOK (shnLowKer shn9P T.ws) 9 := fun h hY => by
  obtain ⟨f, e⟩ := shnLowKer_rel (E := 1 / 2 ^ 44) (Et := 1 / 10 ^ 35) (fun h => shn9P_ok h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hT h hY
  exact ⟨f, ulp_of_rel64 e (by norm_num)⟩

/-- **`p26`**: within `2^26` ulps. -/
theorem shn26Ker_ok {T : D1Tab} (hT : ShTab T) :
    ShnKerOK (shnLowKer shn26P T.ws) 26 := fun h hY => by
  obtain ⟨f, e⟩ := shnLowKer_rel (E := 1 / 2 ^ 27) (Et := 1 / 10 ^ 35) (fun h => shn26P_ok h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hT h hY
  exact ⟨f, ulp_of_rel64 e (by norm_num)⟩

end Mathri.Sin
