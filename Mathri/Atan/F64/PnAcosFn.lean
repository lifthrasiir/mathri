/-
The binary64 `acos` pN programs around a polynomial evaluation `pe` (`pnAcosF`): for
`2^-55 ≤ a = |x| < 1`, one path with selects (the reduction of `acos_p0` without its correction),
`w`, `zh` as in `Mathri.Atan.pnAsinK`:

    a < 1/2:   ku = ∓a,      (ch, cl) = π/2            arccos x = π/2 ∓ arcsin a
    x ≥ 1/2:   ku = 2zh,     (ch, cl) = 0              arccos x = 2·arcsin √w
    x ≤ -1/2:  ku = -2zh,    (ch, cl) = π              arccos x = π - 2·arcsin √w

`pn_acosK`: the core is within `2^p` ulp under the conditions of `Mathri.Atan.pn_asinK`.
-/
module

public import Mathri.Atan.F64.PnAsinFn
import Mathri.Atan.F64.P0.SqAcos
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model and the program -/

/-- `arccos x` for `2^-55 ≤ a = |x| < 1`, `ux` the word of `x`. -/
def pnAcosKG (nf : Bool) (pe : Binary64 → Binary64) (a : Binary64) (ux : BitVec 64) :
    Binary64 :=
  let pos := decide (ux.toNat < (0x8000000000000000#64).toNat)
  let lo := decide ((bits64 a).toNat < (0x3fe0000000000000#64).toNat)
  let wA := a * a
  let wB := (d64 wOne64 - a) * d64 wHalf64
  let w := if lo = true then wA else wB
  let zh := ExecFloat.Binary.sqrt wB
  let z2 := zh * d64 wTwo64
  let nz2 := -z2
  let na := -a
  let kuA := if pos = true then na else a
  let kuB := if pos = true then z2 else nz2
  let ku := if lo = true then kuA else kuB
  let chB := if pos = true then d64 wZero64 else d64 wPIh
  let ch := if lo = true then d64 wPI2h else chB
  let clB := if pos = true then d64 wZero64 else d64 wPIl
  let cl := if lo = true then d64 wPI2l else clB
  pnTailG nf pe w ku ch cl

/-- `arccos x` with FMA. -/
abbrev pnAcosK : (Binary64 → Binary64) → Binary64 → BitVec 64 → Binary64 := pnAcosKG false

/-- `acos`. -/
def pnAcosFG (nf : Bool) (pe : Binary64 → Binary64) : Binary64 → Binary64 := acosGF (pnAcosKG nf pe)

/-- `acos` with FMA. -/
abbrev pnAcosF : (Binary64 → Binary64) → Binary64 → Binary64 := pnAcosFG false

section
variable {Γ : List Ty}

/-- `arccos x`, on `[a, ux, …]`; the tail a call `name`, the polynomial a call `pname`. -/
def pnAcosKGIR (nf : Bool) (name pname : String) (pB : Exp [.f64] .f64) : Exp (.f64 :: .u64 :: Γ)
    .f64 :=
  -- [pos, a, ux]
  .note (.rem "arccos x with a = |x|, pos: x >= 0. Below 1/2: pi/2 -+ arcsin a. From 1/2 up:") <|
  .note (.rem "2*arcsin(sqrt(w)) for x > 0 and pi - 2*arcsin(sqrt(w)) for x < 0, where w = (1") <|
  .note (.rem "- a)/2 (exact). All arms are selected, not branched.") <|
  .let_ "pos" (.ult (v# 1) (.word 0x8000000000000000#64))
  -- [lo, pos, a, ux]
  (.let_ "lo" (.ult (.bits64 (v# 1)) (.word 0x3fe0000000000000#64))
  -- [wA, lo, pos, a, ux]
  (.let_ "wA" (.mul64 (v# 2) (v# 2))
  -- [wB, wA, lo, pos, a, ux]
  (.let_ "wB" (.mul64 (.sub64 (.f64 wOne64) (v# 3)) (.f64 wHalf64))
  -- [w, wB, wA, lo, pos, a, ux]
  (.let_ "w" (.ite (v# 2) (v# 1) (v# 0))
  -- [zh, w, wB, wA, lo, pos, a, ux]
  (.note (.rem "zh: the square root of (1 - a)/2, used only from 1/2 up.") <|
  .let_ "zh" (.sqrt64 (v# 1))
  -- [z2, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "z2" (.mul64 (v# 0) (.f64 wTwo64))
  -- [nz2, z2, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "nz2" (.neg64 (v# 0))
  -- [na, nz2, z2, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "na" (.neg64 (v# 8))
  -- [kuA, na, nz2, z2, zh, w, wB, wA, lo, pos, a, ux]
  (.note (.rem "\nSelect ku = +-a or +-2*zh and the constant ch + cl (pi/2, 0 or pi) by the two") <|
   .note (.rem "conditions; the shared tail then gives the result.") <|
  .let_ "kuA" (.ite (v# 8) (v# 0) (v# 9))
  -- [kuB, kuA, na, nz2, z2, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "kuB" (.ite (v# 9) (v# 3) (v# 2))
  -- [ku, kuB, kuA, na, nz2, z2, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "ku" (.ite (v# 9) (v# 1) (v# 0))
  -- [chB, ku, …, lo (10), pos (11), …]
  (.let_ "chB" (.ite (v# 11) (.f64 wZero64) (.f64 wPIh))
  -- [ch, chB, ku, …, lo (11), pos (12), …]
  (.let_ "ch" (.ite (v# 11) (.f64 wPI2h) (v# 0))
  -- [clB, ch, chB, ku, …, lo (12), pos (13), …]
  (.let_ "clB" (.ite (v# 13) (.f64 wZero64) (.f64 wPIl))
  -- [cl, clB, ch, chB, ku, kuB, kuA, na, nz2, z2, zh, w, …, lo (13), …]
  (.let_ "cl" (.ite (v# 13) (.f64 wPI2l) (v# 0))
  (pnTailGIR nf name pname pB (v# 11) (v# 4) (v# 2) (v# 0)))))))))))))))))

end

/-- `acos`, the program (scalar and SPMD). -/
def pnAcosGIR (nf : Bool) (name pname : String) (pB : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  acos64IRk fun _ => pnAcosKGIR nf name pname pB

/-- `acos`, the program with FMA. -/
abbrev pnAcosIR (name pname : String) (pB : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  pnAcosGIR false name pname pB

set_option maxRecDepth 20000 in
theorem pnAcosKGIR_eval (pool : Nat → Binary32) {Γ : List Ty} {nf : Bool} {name pname : String}
    {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ w, pB.evalP pool (.cons w .nil) = pe w) (a : Binary64) (ux : BitVec 64) (ρ : Env Γ) :
    (pnAcosKGIR (Γ := Γ) nf name pname pB).evalP pool (.cons a (.cons ux ρ)) =
      pnAcosKG nf pe a ux := by
  simp only [pnAcosKGIR, pnAcosKG, Exp.evalP, Env.get, pnTailGIR_eval pool hp]

theorem pnAcosGIR_eval {nf : Bool} {name pname : String} {pB : Exp [.f64] .f64}
    {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (x : Binary64) :
    (pnAcosGIR nf name pname pB).eval (.cons x .nil) = pnAcosFG nf pe x :=
  acos64IRk_evalG _ (fun _ a ux ρ => pnAcosKGIR_eval _ (hp _) a ux ρ) x

/-- `arccos`, the kernel's program with FMA. -/
abbrev pnAcosKIR {Γ : List Ty} (name pname : String) (pB : Exp [.f64] .f64) : Exp (.f64 :: .u64 ::
    Γ) .f64 :=
  pnAcosKGIR (Γ := Γ) false name pname pB

theorem pnAcosKIR_eval (pool : Nat → Binary32) {Γ : List Ty} {name pname : String}
    {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ w, pB.evalP pool (.cons w .nil) = pe w) (a : Binary64) (ux : BitVec 64) (ρ : Env Γ) :
    (pnAcosKIR (Γ := Γ) name pname pB).evalP pool (.cons a (.cons ux ρ)) =
      pnAcosK pe a ux :=
  pnAcosKGIR_eval pool hp a ux ρ

theorem pnAcosIR_eval {name pname : String} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (x : Binary64) :
    (pnAcosIR name pname pB).eval (.cons x .nil) = pnAcosF pe x :=
  pnAcosGIR_eval hp x

/-! ## The error -/

/-- Below `1/2`: `π/2 - σ·arcsin a`, `ku = -σ·a`. -/
private theorem pn_acos_lo {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} 
    {p : ℤ}
    (ok : AsinPolyOK pe P ε L EP MP nf)
    (h2 : pnAsinD ε L EP MP + (2 + pnAsinD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53)
    {a k : Binary64} (fa : Fin64 a) (fk : Fin64 k) {σ : ℝ} (hσ : |σ| = 1)
    (hk : val k = -σ * val a) (ha0 : 0 ≤ val a) (hl : val a < 1 / 2) :
    Fin64 (pnTailG nf pe (a * a) k (d64 wPI2h) (d64 wPI2l)) ∧
    |val (pnTailG nf pe (a * a) k (d64 wPI2h) (d64 wPI2l)) - (Real.pi / 2 - σ * Real.arcsin (val
        a))| ≤
      2 ^ p * ulp (Real.pi / 2 - σ * Real.arcsin (val a)) := by
  obtain ⟨f2h, v2h⟩ := sp64_PI2h
  obtain ⟨f2l, v2l⟩ := sp64_PI2l
  obtain ⟨fw, hw0, hw1, ew, -, -⟩ := sq_wA fa ha0 hl
  have hka : |val k| = val a := by rw [hk, abs_mul, abs_neg, hσ, one_mul, abs_of_nonneg ha0]
  have hku : |val k| ≤ 1 := by rw [hka]; linarith only [hl]
  have hsub := sq_sub1 f2h fk (by rw [v2h]; norm_num) (by rw [v2h]; norm_num) sq_PI2h_grid.1
    sq_PI2h_grid.2 hku
  obtain ⟨hε, hL0, hEP0, hMP0, hK0⟩ := ok.nonneg
  obtain ⟨-, -, hpe, hP, -, -, -, hEP, hMP⟩ := id ok
  obtain ⟨fp, ep⟩ := hpe _ fw hw0 hw1
  obtain ⟨fy, v, hv, hvb⟩ := pnTailG_err nf fw fk f2h f2l
    (by rw [abs_of_nonneg hw0]; linarith only [hw1]) hku (by rw [v2h]; norm_num)
    (by rw [v2l]; norm_num) hsub fp ep (hP _ hw0 hw1) hEP hMP
  refine ⟨fy, ?_⟩
  have hc := pn_asin_poly ok ha0 hl.le hw0 hw1 ew
  have hp := sp64_pi2.1
  have hθ0 := Real.arcsin_nonneg.2 ha0
  have hθ1 := sq_asin_le ha0 hl.le
  have hpi : (157 : ℝ) / 50 < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; exact this
  have hsθ : |σ * Real.arcsin (val a)| ≤ 53 / 100 := by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg hθ0]; exact hθ1
  have hf1 : 1 ≤ Real.pi / 2 - σ * Real.arcsin (val a) := by
    linarith only [hpi, (abs_le.1 hsθ).2]
  have hV : |val k * val (a * a)| ≤ 1 / 8 := by
    rw [abs_mul, hka, abs_of_nonneg hw0]
    nlinarith only [ha0, hl, hw0, hw1]
  have hK := mul_le_mul_of_nonneg_left hV hK0
  have hca : (ε + L / 2 ^ 54) * val a ≤ (ε + L / 2 ^ 54) * (1 / 2) :=
    mul_le_mul_of_nonneg_left hl.le (by positivity)
  set D := pnAsinD ε L EP MP
  set B := pnK EP MP * (1 / 8) + 1 / 2 ^ 98 + 1 / 2 ^ 90 + (ε + L / 2 ^ 54) * (1 / 2)
  have hBD : B + 1 / 2 ^ 200 ≤ D := by
    simp only [B, D, pnAsinD]
    have q1 : 0 ≤ pnK EP MP / 2 ^ 52 := by positivity
    have q2 : 0 ≤ L / 2 ^ 54 := by positivity
    have q3 : 0 ≤ MP / 2 ^ 55 := by positivity
    have q4 := ok.nonneg
    linarith only [q1, q2, q3, q4.1, q4.2.2.2.2]
  have hB : |v - (Real.pi / 2 - σ * Real.arcsin (val a))| ≤ B := by
    have e : v - (Real.pi / 2 - σ * Real.arcsin (val a)) =
        (v - (val (d64 wPI2h) + val (d64 wPI2l) + val k + val k * val (a * a) * P (val (a * a)))) +
        (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2) -
        σ * (val a + val a * val (a * a) * P (val (a * a)) - Real.arcsin (val a)) := by
      rw [hk]; ring
    rw [e]
    have hσc : |σ * (val a + val a * val (a * a) * P (val (a * a)) - Real.arcsin (val a))| ≤
        (ε + L / 2 ^ 54) * val a := by rw [abs_mul, hσ, one_mul]; exact hc
    have s1 := abs_sub ((v - (val (d64 wPI2h) + val (d64 wPI2l) + val k +
        val k * val (a * a) * P (val (a * a)))) + (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2))
      (σ * (val a + val a * val (a * a) * P (val (a * a)) - Real.arcsin (val a)))
    have s2 := abs_add_le (v - (val (d64 wPI2h) + val (d64 wPI2l) + val k +
        val k * val (a * a) * P (val (a * a)))) (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2)
    simp only [B]
    linarith only [s1, s2, hvb, hK, hp, hσc, hca]
  have hu := ulp_ge_pow (v := Real.pi / 2 - σ * Real.arcsin (val a)) (E := 0) (by
    rw [abs_of_pos (by linarith only [hf1])]; norm_num; exact hf1)
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
  have hF : |Real.pi / 2 - σ * Real.arcsin (val a)| ≤ 3 := by
    rw [abs_of_pos (by linarith only [hf1])]
    linarith only [Real.pi_lt_d2, (abs_le.1 hsθ).1]
  refine pn_fin_abs hv hB hu hF ?_
  rw [show (2 : ℝ) ^ p * (1 / 2 ^ 52) = 2 * (2 ^ p / 2 ^ 53) by ring]
  have : (3 + B) / 2 ^ 53 ≤ (2 + D) / 2 ^ 53 + 1 / 2 ^ 53 :=
    by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hBD]) (by norm_num)
  have hD0 : 0 ≤ D := by
    have : 0 ≤ B := by simp only [B]; positivity
    linarith only [this, hBD]
  have : (1 : ℝ) / 2 ^ 53 ≤ D + (2 + D) / 2 ^ 53 := by
    have : (2 : ℝ) / 2 ^ 53 ≤ (2 + D) / 2 ^ 53 :=
      div_le_div_of_nonneg_right (by linarith only [hD0]) (by norm_num)
    linarith only [this, hD0]
  linarith only [h2, hBD, ‹(3 + B) / 2 ^ 53 ≤ (2 + D) / 2 ^ 53 + 1 / 2 ^ 53›, this]

/-- From `1/2` up, `x ≥ 0`: `2·arcsin √w`. -/
private theorem pn_acos_hip {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} 
    {p : ℤ}
    (ok : AsinPolyOK pe P ε L EP MP nf) (hD : pnAsinD ε L EP MP ≤ 1 / 2 ^ 20)
    (h1 : pnAsinD ε L EP MP + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    {a : Binary64} (fa : Fin64 a) (hl : 1 / 2 ≤ val a) (ha1 : val a < 1) :
    Fin64 (pnTailG nf pe ((d64 wOne64 - a) * d64 wHalf64)
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wTwo64) (d64 wZero64)
      (d64 wZero64)) ∧
    |val (pnTailG nf pe ((d64 wOne64 - a) * d64 wHalf64)
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wTwo64) (d64 wZero64)
      (d64 wZero64)) - Real.arccos (val a)| ≤ 2 ^ p * ulp (Real.arccos (val a)) := by
  set wb := (d64 wOne64 - a) * d64 wHalf64
  obtain ⟨fw, vw, hw54⟩ := sq_wB fa hl ha1
  have hw0 : 1 / 2 ^ 54 ≤ val wb := by rw [vw]; exact hw54
  have hw1 : val wb ≤ 1 / 4 := by rw [vw]; linarith only [hl]
  have hw0' : 0 ≤ val wb := le_trans (by norm_num) hw0
  obtain ⟨fzh, -, hz0, hz1, ez, -⟩ := sq_zhq fw hw0 hw1
  set zh := ExecFloat.Binary.sqrt wb
  have hzh : |val zh| ≤ 1 := by rw [abs_of_nonneg hz0]; linarith only [hz1]
  obtain ⟨fk, vk⟩ := sq_mul2 fzh sq_two.1 hzh (Or.inl sq_two.2)
  rw [sq_two.2] at vk
  have hku : |val (zh * d64 wTwo64)| ≤ 1 := by
    rw [vk, abs_mul, abs_of_nonneg hz0]; norm_num; linarith only [hz1]
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨hε, hL0, hEP0, hMP0, hK0⟩ := ok.nonneg
  obtain ⟨-, -, hpe, hP, -, -, -, hEP, hMP⟩ := id ok
  obtain ⟨fp, ep⟩ := hpe _ fw hw0' hw1
  obtain ⟨fy, v, hv, hvb⟩ := pnTailG_err nf fw fk fz fz
    (by rw [abs_of_nonneg hw0']; linarith only [hw1]) hku (by rw [vz]; norm_num)
    (by rw [vz]; norm_num) (sq_sub0 fz fk vz hku) fp ep (hP _ hw0' hw1) hEP hMP
  rw [vk, vz, zero_add, zero_add] at hvb
  refine ⟨fy, ?_⟩
  have hc := pn_asin_sqrt ok hw0' hw1 ez
  have hz27 : 1 / 2 ^ 27 ≤ √(val wb) := by
    rw [show (1 : ℝ) / 2 ^ 27 = √(1 / 2 ^ 54) by
      rw [show (1 : ℝ) / 2 ^ 54 = (1 / 2 ^ 27) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hw0
  have hz := sq_sqrt_le hw0' hw1
  have hf : Real.arccos (val a) = 2 * Real.arcsin √(val wb) := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, vw, sq_halve hl ha1.le]; ring
  have hfz : √(val wb) ≤ Real.arcsin √(val wb) := by
    have := Real.sin_le (Real.arcsin_nonneg.2 (Real.sqrt_nonneg (val wb)))
    rwa [Real.sin_arcsin (by linarith only [hz27]) (by linarith only [hz])] at this
  have hzr : val zh ≤ √(val wb) + 1 / 2 ^ 52 * √(val wb) := by
    have := (abs_le.1 ez).2; linarith only [this, hz27]
  set s := √(val wb)
  have hV : |val zh * 2 * val wb| ≤ (1 + 1 / 2 ^ 52) / 2 * s := by
    rw [abs_mul, abs_mul, abs_of_nonneg hz0, abs_two, abs_of_nonneg hw0']
    have := mul_le_mul (mul_le_mul_of_nonneg_right hzr (by norm_num : (0 : ℝ) ≤ 2)) hw1 hw0'
      (by positivity)
    linarith only [this]
  have hK := mul_le_mul_of_nonneg_left hV hK0
  set D := pnAsinD ε L EP MP
  set X := ε + (1 + MP / 4) / 2 ^ 53
  have hcoef : 2 * X + pnK EP MP * ((1 + 1 / 2 ^ 52) / 2) ≤ 2 * D := by
    simp only [X, D, pnAsinD]
    have q1 : 0 ≤ pnK EP MP / 2 ^ 52 := by positivity
    have q2 : 0 ≤ L / 2 ^ 54 := by positivity
    linarith only [q1, q2]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hcs := mul_le_mul_of_nonneg_right hcoef hs0
  have hD0 : 0 ≤ D := by simp only [D, pnAsinD]; positivity
  have hDf : D * (2 * s) ≤ D * Real.arccos (val a) := by
    rw [hf]; exact mul_le_mul_of_nonneg_left (by linarith only [hfz]) hD0
  refine pn_fin_rel hv ?_ (by rw [hf]; linarith only [hfz, hz27]) hD h1
  have e : v - Real.arccos (val a) =
      (v - (val zh * 2 + val zh * 2 * val wb * P (val wb))) +
      (2 * val zh + 2 * val zh * val wb * P (val wb) - 2 * Real.arcsin s) := by
    rw [hf]; ring
  rw [e]
  have s1 := abs_add_le (v - (val zh * 2 + val zh * 2 * val wb * P (val wb)))
    (2 * val zh + 2 * val zh * val wb * P (val wb) - 2 * Real.arcsin s)
  have e2 : (2 * X + pnK EP MP * ((1 + 1 / 2 ^ 52) / 2)) * s =
      2 * s * X + pnK EP MP * ((1 + 1 / 2 ^ 52) / 2 * s) := by ring
  have e3 : 2 * D * s = D * (2 * s) := by ring
  linarith only [s1, hvb, hK, hc, hcs, hDf, e2, e3]

/-- From `1/2` up, `x < 0`: `π - 2·arcsin √w`. -/
private theorem pn_acos_hin {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} 
    {p : ℤ}
    (ok : AsinPolyOK pe P ε L EP MP nf)
    (h2 : pnAsinD ε L EP MP + (2 + pnAsinD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53)
    {a : Binary64} (fa : Fin64 a) (hl : 1 / 2 ≤ val a) (ha1 : val a < 1) :
    Fin64 (pnTailG nf pe ((d64 wOne64 - a) * d64 wHalf64)
      (-(ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wTwo64)) (d64 wPIh)
      (d64 wPIl)) ∧
    |val (pnTailG nf pe ((d64 wOne64 - a) * d64 wHalf64)
      (-(ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wTwo64)) (d64 wPIh)
      (d64 wPIl)) - Real.arccos (-val a)| ≤ 2 ^ p * ulp (Real.arccos (-val a)) := by
  set wb := (d64 wOne64 - a) * d64 wHalf64
  obtain ⟨fw, vw, hw54⟩ := sq_wB fa hl ha1
  have hw0 : 1 / 2 ^ 54 ≤ val wb := by rw [vw]; exact hw54
  have hw1 : val wb ≤ 1 / 4 := by rw [vw]; linarith only [hl]
  have hw0' : 0 ≤ val wb := le_trans (by norm_num) hw0
  obtain ⟨fzh, -, hz0, hz1, ez, -⟩ := sq_zhq fw hw0 hw1
  set zh := ExecFloat.Binary.sqrt wb
  have hzh : |val zh| ≤ 1 := by rw [abs_of_nonneg hz0]; linarith only [hz1]
  obtain ⟨fk', vk'⟩ := sq_mul2 fzh sq_two.1 hzh (Or.inl sq_two.2)
  have fk := neg_fin fk'
  have vk : val (-(zh * d64 wTwo64)) = val zh * -2 := by
    rw [val_neg fk', vk', sq_two.2]; ring
  have hku : |val (-(zh * d64 wTwo64))| ≤ 1 := by
    rw [vk, abs_mul, abs_of_nonneg hz0]; norm_num; linarith only [hz1]
  obtain ⟨fph, vph⟩ := sp64_PIh
  obtain ⟨fpl, vpl⟩ := sp64_PIl
  have hsub := sq_sub1 fph fk (by rw [vph]; norm_num) (by rw [vph]; norm_num) sq_PIh_grid.1
    sq_PIh_grid.2 hku
  obtain ⟨hε, hL0, hEP0, hMP0, hK0⟩ := ok.nonneg
  obtain ⟨-, -, hpe, hP, -, -, -, hEP, hMP⟩ := id ok
  obtain ⟨fp, ep⟩ := hpe _ fw hw0' hw1
  obtain ⟨fy, v, hv, hvb⟩ := pnTailG_err nf fw fk fph fpl
    (by rw [abs_of_nonneg hw0']; linarith only [hw1]) hku (by rw [vph]; norm_num)
    (by rw [vpl]; norm_num) hsub fp ep (hP _ hw0' hw1) hEP hMP
  rw [vk] at hvb
  refine ⟨fy, ?_⟩
  have hc := pn_asin_sqrt ok hw0' hw1 ez
  have hp := sp64_pi.1
  have hz := sq_sqrt_le hw0' hw1
  have hθ0 := Real.arcsin_nonneg.2 (Real.sqrt_nonneg (val wb))
  have hθ1 := sq_asin_le (Real.sqrt_nonneg (val wb)) hz
  have hf : Real.arccos (-val a) = Real.pi - 2 * Real.arcsin √(val wb) := by
    rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin, vw, sq_halve hl ha1.le]; ring
  have hpi : (157 : ℝ) / 50 < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; exact this
  have hf2 : 2 ≤ Real.arccos (-val a) := by rw [hf]; linarith only [hpi, hθ1]
  have hV : |val zh * -2 * val wb| ≤ 1 / 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hz0, abs_of_nonneg hw0']
    norm_num
    nlinarith only [hz0, hz1, hw0', hw1]
  have hK := mul_le_mul_of_nonneg_left hV hK0
  set X := ε + (1 + MP / 4) / 2 ^ 53
  have hX : 0 ≤ X := by positivity
  have hzX := mul_le_mul_of_nonneg_right hz hX
  set D := pnAsinD ε L EP MP
  set B := pnK EP MP * (1 / 4) + 1 / 2 ^ 98 + 1 / 2 ^ 90 + X + 1 / 2 ^ 190
  have hBD : B + 1 / 2 ^ 200 ≤ D := by
    simp only [B, D, X, pnAsinD]
    have q1 : 0 ≤ pnK EP MP / 2 ^ 52 := by positivity
    have q2 : 0 ≤ L / 2 ^ 54 := by positivity
    linarith only [q1, q2]
  have hB : |v - Real.arccos (-val a)| ≤ B := by
    have e : v - Real.arccos (-val a) =
        (v - (val (d64 wPIh) + val (d64 wPIl) + val zh * -2 + val zh * -2 * val wb * P (val wb))) +
        (val (d64 wPIh) + val (d64 wPIl) - Real.pi) -
        (2 * val zh + 2 * val zh * val wb * P (val wb) - 2 * Real.arcsin √(val wb)) := by
      rw [hf]; ring
    rw [e]
    have s1 := abs_sub ((v - (val (d64 wPIh) + val (d64 wPIl) + val zh * -2 +
        val zh * -2 * val wb * P (val wb))) + (val (d64 wPIh) + val (d64 wPIl) - Real.pi))
      (2 * val zh + 2 * val zh * val wb * P (val wb) - 2 * Real.arcsin √(val wb))
    have s2 := abs_add_le (v - (val (d64 wPIh) + val (d64 wPIl) + val zh * -2 +
        val zh * -2 * val wb * P (val wb))) (val (d64 wPIh) + val (d64 wPIl) - Real.pi)
    simp only [B]
    linarith only [s1, s2, hvb, hK, hp, hc, hzX]
  have hu := ulp_ge_pow (v := Real.arccos (-val a)) (E := 1) (by
    rw [abs_of_pos (by linarith only [hf2])]; norm_num; linarith only [hf2])
  rw [show (2 : ℝ) ^ ((1 : ℤ) - 52) = 1 / 2 ^ 51 by norm_num] at hu
  have hF : |Real.arccos (-val a)| ≤ 4 := by
    rw [abs_of_pos (by linarith only [hf2])]
    linarith only [Real.arccos_le_pi (-val a), Real.pi_lt_d2]
  refine pn_fin_abs hv hB hu hF ?_
  rw [show (2 : ℝ) ^ p * (1 / 2 ^ 51) = 4 * (2 ^ p / 2 ^ 53) by ring]
  have hD0 : 0 ≤ D := by
    have : 0 ≤ B := by simp only [B]; positivity
    linarith only [this, hBD]
  have : (4 + B) / 2 ^ 53 ≤ 4 * ((2 + D) / 2 ^ 53) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by norm_num)]; linarith only [hBD, hD0]
  linarith only [h2, hBD, this, hD0]

/-- **The core of `acos`** within `2^p` ulp. -/
theorem pn_acosK {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} {p : ℤ}
    (ok : AsinPolyOK pe P ε L EP MP nf) (hD : pnAsinD ε L EP MP ≤ 1 / 2 ^ 20)
    (h1 : pnAsinD ε L EP MP + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    (h2 : pnAsinD ε L EP MP + (2 + pnAsinD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53) :
    AcosCoreOK (pnAcosKG nf pe) p := by
  intro a w ux X fa ta hw0 hw1 va hpX hnX
  have ha0 : 0 ≤ val a := by
    have := sp64_le (by norm_num) hw0
    rw [sp64_wa_ac] at this; rw [va]; exact le_trans (by norm_num) this
  have ha1 : val a < 1 := by rw [va, ← sp64_wa_one]; exact sp64_lt (by omega) hw1
  have hb : (bits64 a).toNat = w := by rw [sp64_bits, ta]
  have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
  have hc' : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
  by_cases h : (bits64 a).toNat < (0x3fe0000000000000#64).toNat
  · have hl : val a < 1 / 2 := by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_lt (by omega) h
    by_cases hs : ux.toNat < (0x8000000000000000#64).toNat
    · have e : pnAcosKG nf pe a ux = pnTailG nf pe (a * a) (-a) (d64 wPI2h) (d64 wPI2l) := by
        simp only [pnAcosKG, h, hs, decide_true, ↓reduceIte]
      rw [e, hpX (by rw [hc'] at hs; exact hs), Real.arccos_eq_pi_div_two_sub_arcsin]
      have k := pn_acos_lo (σ := 1) ok h2 fa (neg_fin fa) (by norm_num)
        (by rw [val_neg fa]; ring) ha0 hl
      simpa only [one_mul] using k
    · have e : pnAcosKG nf pe a ux = pnTailG nf pe (a * a) a (d64 wPI2h) (d64 wPI2l) := by
        simp only [pnAcosKG, h, hs, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [e, hnX (by rw [hc'] at hs; exact hs), Real.arccos_eq_pi_div_two_sub_arcsin,
        Real.arcsin_neg]
      have k := pn_acos_lo (σ := -1) ok h2 fa fa (by norm_num) (by ring) ha0 hl
      simpa only [neg_one_mul] using k
  · have hl : 1 / 2 ≤ val a := by
      rw [hb, hc] at h; rw [va, ← hw]; exact sp64_le (by norm_num) (not_lt.1 h)
    by_cases hs : ux.toNat < (0x8000000000000000#64).toNat
    · have e : pnAcosKG nf pe a ux = pnTailG nf pe ((d64 wOne64 - a) * d64 wHalf64)
          (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wTwo64) (d64 wZero64)
          (d64 wZero64) := by
        simp only [pnAcosKG, h, hs, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [e, hpX (by rw [hc'] at hs; exact hs)]
      exact pn_acos_hip ok hD h1 fa hl ha1
    · have e : pnAcosKG nf pe a ux = pnTailG nf pe ((d64 wOne64 - a) * d64 wHalf64)
          (-(ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wTwo64)) (d64 wPIh)
          (d64 wPIl) := by
        simp only [pnAcosKG, h, hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [e, hnX (by rw [hc'] at hs; exact hs)]
      exact pn_acos_hin ok h2 fa hl ha1

/-- **`acos` around the polynomial** within `2^p` ulp, `p ≥ 0`. -/
theorem pnAcosF_spec {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} {p : ℤ} (hp
    : 0 ≤ p)
    (ok : AsinPolyOK pe P ε L EP MP nf) (hD : pnAsinD ε L EP MP ≤ 1 / 2 ^ 20)
    (h1 : pnAsinD ε L EP MP + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    (h2 : pnAsinD ε L EP MP + (2 + pnAsinD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53) :
    AcosSpec64 (pnAcosFG nf pe) p :=
  acosGF_spec hp (pn_acosK ok hD h1 h2)

end Mathri.Atan
