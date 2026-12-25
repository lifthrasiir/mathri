/-
The binary64 `asin` pN programs around a polynomial evaluation `pe` (`pnAsinF`): for
`2^-26 ≤ a = |x| < 1`, one path with selects (the reduction of `asin_p0` without its correction):

    lo = a < 1/2,  w = lo ? RN(a·a) : (1 - a)·1/2,  zh = RN(√((1 - a)·1/2))
    ku = lo ? a : -2·zh,  (ch, cl) = lo ? (0, 0) : (π/2),  the tail `pnTail` on (w, ku, ch, cl)

(`arcsin a = π/2 - 2·arcsin √((1 - a)/2)` from `1/2` up). `pn_asinK`: the core is within `2^p` ulp
when the bound `D` (`Mathri.Atan.pnAsinD`) satisfies `D + 2^-52 ≤ 2^p·2^-53` (below `1/2`, relative)
and `D + (2 + D)·2^-53 ≤ 2^p·2^-53` (above, `arcsin a ≥ 1/2`).
-/
module

public import Mathri.Atan.F64.PnAsinCore
public import Mathri.Atan.F64.PnShell
public import Mathri.Atan.F64.P0.SqFn
import Mathri.Atan.F64.P0.SqAsin
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model and the program -/

/-- `arcsin a` for `2^-26 ≤ a < 1`. -/
def pnAsinKG (nf : Bool) (pe : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  let lo := decide ((bits64 a).toNat < (0x3fe0000000000000#64).toNat)
  let wA := a * a
  let wB := (d64 wOne64 - a) * d64 wHalf64
  let w := if lo = true then wA else wB
  let zh := ExecFloat.Binary.sqrt wB
  let k2 := zh * d64 wMTwo64
  let ku := if lo = true then a else k2
  let ch := if lo = true then d64 wZero64 else d64 wPI2h
  let cl := if lo = true then d64 wZero64 else d64 wPI2l
  pnTailG nf pe w ku ch cl

/-- `arcsin a` with FMA. -/
abbrev pnAsinK : (Binary64 → Binary64) → Binary64 → Binary64 := pnAsinKG false

/-- `asin`. -/
def pnAsinFG (nf : Bool) (pe : Binary64 → Binary64) : Binary64 → Binary64 := asinGF (pnAsinKG nf pe)

/-- `asin` with FMA. -/
abbrev pnAsinF : (Binary64 → Binary64) → Binary64 → Binary64 := pnAsinFG false

section
variable {Γ : List Ty}

/-- `arcsin a`, on `[a, …]`; the tail a call `name`, the polynomial a call `pname`. -/
def pnAsinKGIR (nf : Bool) (name pname : String) (pB : Exp [.f64] .f64) : Exp (.f64 :: Γ) .f64 :=
  -- [lo, a]
  .note (.rem "arcsin a for 2^-26 <= a < 1. Below 1/2: w = a^2 and ku = a. From 1/2 up: arcsin") <|
  .note (.rem "a = pi/2 - 2*arcsin(sqrt(w)) with w = (1 - a)/2 (exact), ku = -2*sqrt(w). Arms") <|
  .note (.rem "are selected.") <|
  .let_ "lo" (.ult (.bits64 (v# 0)) (.word 0x3fe0000000000000#64))
  -- [wA, lo, a]
  (.let_ "wA" (.mul64 (v# 1) (v# 1))
  -- [wB, wA, lo, a]
  (.let_ "wB" (.mul64 (.sub64 (.f64 wOne64) (v# 2)) (.f64 wHalf64))
  -- [w, wB, wA, lo, a]
  (.let_ "w" (.ite (v# 2) (v# 1) (v# 0))
  -- [zh, w, wB, wA, lo, a]
  (.let_ "zh" (.sqrt64 (v# 1))
  -- [k2, zh, w, wB, wA, lo, a]
  (.let_ "k2" (.mul64 (v# 0) (.f64 wMTwo64))
  -- [ku, k2, zh, w, wB, wA, lo, a]
  (.note (.rem "Select ku and the constant ch + cl (0 or pi/2) for the shared tail.") <|
  .let_ "ku" (.ite (v# 5) (v# 6) (v# 0))
  -- [ch, ku, k2, zh, w, wB, wA, lo, a]
  (.let_ "ch" (.ite (v# 6) (.f64 wZero64) (.f64 wPI2h))
  -- [cl, ch, ku, k2, zh, w, wB, wA, lo, a]
  (.let_ "cl" (.ite (v# 7) (.f64 wZero64) (.f64 wPI2l))
  (pnTailGIR nf name pname pB (v# 5) (v# 2) (v# 1) (v# 0))))))))))

end

/-- `asin`, the program (scalar and SPMD). -/
def pnAsinGIR (nf : Bool) (name pname : String) (pB : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  asin64IRk fun _ => pnAsinKGIR nf name pname pB

/-- `asin`, the program with FMA. -/
abbrev pnAsinIR (name pname : String) (pB : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  pnAsinGIR false name pname pB

set_option maxRecDepth 20000 in
theorem pnAsinKGIR_eval (pool : Nat → Binary32) {Γ : List Ty} {nf : Bool} {name pname : String}
    {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ w, pB.evalP pool (.cons w .nil) = pe w) (a : Binary64) (ρ : Env Γ) :
    (pnAsinKGIR (Γ := Γ) nf name pname pB).evalP pool (.cons a ρ) = pnAsinKG nf pe a := by
  simp only [pnAsinKGIR, pnAsinKG, Exp.evalP, Env.get, pnTailGIR_eval pool hp]

theorem pnAsinGIR_eval {nf : Bool} {name pname : String} {pB : Exp [.f64] .f64}
    {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (x : Binary64) :
    (pnAsinGIR nf name pname pB).eval (.cons x .nil) = pnAsinFG nf pe x :=
  asin64IRk_evalG _ (fun _ a ρ => pnAsinKGIR_eval _ (hp _) a ρ) x

/-- `arcsin`, the kernel's program with FMA. -/
abbrev pnAsinKIR {Γ : List Ty} (name pname : String) (pB : Exp [.f64] .f64) :
    Exp (.f64 :: Γ) .f64 :=
  pnAsinKGIR (Γ := Γ) false name pname pB

theorem pnAsinKIR_eval (pool : Nat → Binary32) {Γ : List Ty} {name pname : String}
    {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ w, pB.evalP pool (.cons w .nil) = pe w) (a : Binary64) (ρ : Env Γ) :
    (pnAsinKIR (Γ := Γ) name pname pB).evalP pool (.cons a ρ) =
      pnAsinK pe a :=
  pnAsinKGIR_eval pool hp a ρ

theorem pnAsinIR_eval {name pname : String} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (x : Binary64) :
    (pnAsinIR name pname pB).eval (.cons x .nil) = pnAsinF pe x :=
  pnAsinGIR_eval hp x

/-! ## The error -/

/-- Below `1/2`: `a + a·w·P(w)`. -/
private theorem pn_asin_lo {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} 
    {p : ℤ}
    (ok : AsinPolyOK pe P ε L EP MP nf) (hD : pnAsinD ε L EP MP ≤ 1 / 2 ^ 20)
    (h1 : pnAsinD ε L EP MP + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 26 ≤ val a) (hl : val a < 1 / 2) :
    Fin64 (pnTailG nf pe (a * a) a (d64 wZero64) (d64 wZero64)) ∧
    |val (pnTailG nf pe (a * a) a (d64 wZero64) (d64 wZero64)) - Real.arcsin (val a)| ≤
      2 ^ p * ulp (Real.arcsin (val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fw, hw0, hw1, ew, -, -⟩ := sq_wA fa hA.le hl
  have ha : |val a| ≤ 1 := by rw [abs_of_pos hA]; linarith only [hl]
  obtain ⟨hε, hL0, hEP0, hMP0, hK0⟩ := ok.nonneg
  obtain ⟨-, -, hpe, hP, -, -, -, hEP, hMP⟩ := id ok
  obtain ⟨fp, ep⟩ := hpe _ fw hw0 hw1
  obtain ⟨fy, v, hv, hvb⟩ := pnTailG_err nf fw fa fz fz
    (by rw [abs_of_nonneg hw0]; linarith only [hw1]) ha (by rw [vz]; norm_num)
    (by rw [vz]; norm_num)
    (sq_sub0 fz fa vz ha) fp ep (hP _ hw0 hw1) hEP hMP
  rw [vz, zero_add, zero_add] at hvb
  refine ⟨fy, ?_⟩
  have hc := pn_asin_poly ok hA.le hl.le hw0 hw1 ew
  have hfa : val a ≤ Real.arcsin (val a) := by
    have := Real.sin_le (Real.arcsin_nonneg.2 hA.le)
    rwa [Real.sin_arcsin (by linarith only [hA]) (by linarith only [hl])] at this
  set D := pnAsinD ε L EP MP
  have hD0 : 0 ≤ D := by simp only [D, pnAsinD]; positivity
  have hV : |val a * val (a * a)| ≤ 1 / 4 * val a := by
    rw [abs_mul, abs_of_pos hA, abs_of_nonneg hw0, mul_comm]
    exact mul_le_mul_of_nonneg_right hw1 hA.le
  have hK := mul_le_mul_of_nonneg_left hV hK0
  have hDa : (ε + L / 2 ^ 54 + pnK EP MP / 4) * val a ≤ D * val a := by
    refine mul_le_mul_of_nonneg_right ?_ hA.le
    simp only [D, pnAsinD]
    have q1 : 0 ≤ pnK EP MP / 2 ^ 52 := by positivity
    have q2 : 0 ≤ MP / 2 ^ 55 := by positivity
    linarith only [q1, q2]
  have hDf := mul_le_mul_of_nonneg_left hfa hD0
  refine pn_fin_rel hv ?_ (by linarith only [ha0, hfa]) hD h1
  have s := abs_add_le (v - (val a + val a * val (a * a) * P (val (a * a))))
    (val a + val a * val (a * a) * P (val (a * a)) - Real.arcsin (val a))
  rw [show v - (val a + val a * val (a * a) * P (val (a * a))) +
    (val a + val a * val (a * a) * P (val (a * a)) - Real.arcsin (val a)) =
    v - Real.arcsin (val a) by ring] at s
  have e1 : (ε + L / 2 ^ 54 + pnK EP MP / 4) * val a =
      (ε + L / 2 ^ 54) * val a + pnK EP MP * (1 / 4 * val a) := by ring
  linarith only [s, hvb, hc, hK, hDa, hDf, e1]

/-- From `1/2` up: `π/2 - 2·arcsin √((1 - a)/2)`. -/
private theorem pn_asin_hi {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} 
    {p : ℤ}
    (ok : AsinPolyOK pe P ε L EP MP nf)
    (h2 : pnAsinD ε L EP MP + (2 + pnAsinD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53)
    {a : Binary64} (fa : Fin64 a) (hl : 1 / 2 ≤ val a) (ha1 : val a < 1) :
    Fin64 (pnTailG nf pe ((d64 wOne64 - a) * d64 wHalf64)
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wMTwo64) (d64 wPI2h)
      (d64 wPI2l)) ∧
    |val (pnTailG nf pe ((d64 wOne64 - a) * d64 wHalf64)
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wMTwo64) (d64 wPI2h)
      (d64 wPI2l)) - Real.arcsin (val a)| ≤ 2 ^ p * ulp (Real.arcsin (val a)) := by
  set wb := (d64 wOne64 - a) * d64 wHalf64
  obtain ⟨fw, vw, hw54⟩ := sq_wB fa hl ha1
  have hw0 : 1 / 2 ^ 54 ≤ val wb := by rw [vw]; exact hw54
  have hw1 : val wb ≤ 1 / 4 := by rw [vw]; linarith only [hl]
  have hw0' : 0 ≤ val wb := le_trans (by norm_num) hw0
  obtain ⟨fzh, -, hz0, hz1, ez, -⟩ := sq_zhq fw hw0 hw1
  set zh := ExecFloat.Binary.sqrt wb
  have hzh : |val zh| ≤ 1 := by rw [abs_of_nonneg hz0]; linarith only [hz1]
  obtain ⟨fk, vk⟩ := sq_mul2 fzh sq_mtwo.1 hzh (Or.inr sq_mtwo.2)
  rw [sq_mtwo.2] at vk
  have hku : |val (zh * d64 wMTwo64)| ≤ 1 := by
    rw [vk, abs_mul, abs_of_nonneg hz0]; norm_num; linarith only [hz1]
  obtain ⟨f2h, v2h⟩ := sp64_PI2h
  obtain ⟨f2l, v2l⟩ := sp64_PI2l
  have hsub := sq_sub1 f2h fk (by rw [v2h]; norm_num) (by rw [v2h]; norm_num) sq_PI2h_grid.1
    sq_PI2h_grid.2 hku
  obtain ⟨hε, hL0, hEP0, hMP0, hK0⟩ := ok.nonneg
  obtain ⟨-, -, hpe, hP, -, -, -, hEP, hMP⟩ := id ok
  obtain ⟨fp, ep⟩ := hpe _ fw hw0' hw1
  obtain ⟨fy, v, hv, hvb⟩ := pnTailG_err nf fw fk f2h f2l
    (by rw [abs_of_nonneg hw0']; linarith only [hw1]) hku (by rw [v2h]; norm_num)
    (by rw [v2l]; norm_num) hsub fp ep (hP _ hw0' hw1) hEP hMP
  rw [vk] at hvb
  refine ⟨fy, ?_⟩
  have hc := pn_asin_sqrt ok hw0' hw1 ez
  have hp := sp64_pi2.1
  have hz := sq_sqrt_le hw0' hw1
  have hθ1 := sq_asin_le (Real.sqrt_nonneg (val wb)) hz
  have hf : Real.arcsin (val a) = Real.pi / 2 - 2 * Real.arcsin √(val wb) := by
    rw [vw]; exact sq_halve hl ha1.le
  have hpi : (157 : ℝ) / 50 < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; exact this
  have hf2 : 1 / 2 ≤ Real.arcsin (val a) := by rw [hf]; linarith only [hpi, hθ1]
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
  have hB : |v - Real.arcsin (val a)| ≤ B := by
    have e : v - Real.arcsin (val a) =
        (v - (val (d64 wPI2h) + val (d64 wPI2l) + val zh * -2 + val zh * -2 * val wb * P (val wb)))
            +
        (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2) -
        (2 * val zh + 2 * val zh * val wb * P (val wb) - 2 * Real.arcsin √(val wb)) := by
      rw [hf]; ring
    rw [e]
    have s1 := abs_sub ((v - (val (d64 wPI2h) + val (d64 wPI2l) + val zh * -2 +
        val zh * -2 * val wb * P (val wb))) + (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2))
      (2 * val zh + 2 * val zh * val wb * P (val wb) - 2 * Real.arcsin √(val wb))
    have s2 := abs_add_le (v - (val (d64 wPI2h) + val (d64 wPI2l) + val zh * -2 +
        val zh * -2 * val wb * P (val wb))) (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2)
    simp only [B]
    linarith only [s1, s2, hvb, hK, hp, hc, hzX]
  have hu := ulp_ge_pow (v := Real.arcsin (val a)) (E := -1) (by
    rw [abs_of_pos (by linarith only [hf2])]; norm_num; linarith only [hf2])
  rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hu
  have hF : |Real.arcsin (val a)| ≤ 2 := by
    rw [abs_le]; constructor
    · linarith only [hf2]
    · have := Real.arcsin_le_pi_div_two (val a); linarith only [this, Real.pi_lt_d2]
  refine pn_fin_abs hv hB hu hF ?_
  rw [show (2 : ℝ) ^ p * (1 / 2 ^ 53) = 2 ^ p / 2 ^ 53 by ring]
  have : (2 + B) / 2 ^ 53 ≤ (2 + D) / 2 ^ 53 :=
    div_le_div_of_nonneg_right (by linarith only [hBD]) (by norm_num)
  linarith only [h2, hBD, this]

/-- **The core of `asin`** within `2^p` ulp. -/
theorem pn_asinK {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} {p : ℤ}
    (ok : AsinPolyOK pe P ε L EP MP nf) (hD : pnAsinD ε L EP MP ≤ 1 / 2 ^ 20)
    (h1 : pnAsinD ε L EP MP + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    (h2 : pnAsinD ε L EP MP + (2 + pnAsinD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53) :
    AsinCoreOK (pnAsinKG nf pe) p := by
  intro a w fa ta hw0 hw1 va
  have ha0 : 1 / 2 ^ 26 ≤ val a := by
    rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) hw0
  have ha1 : val a < 1 := by rw [va, ← sp64_wa_one]; exact sp64_lt (by omega) hw1
  have hb : (bits64 a).toNat = w := by rw [sp64_bits, ta]
  have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
  have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
  by_cases h : (bits64 a).toNat < (0x3fe0000000000000#64).toNat
  · have e : pnAsinKG nf pe a = pnTailG nf pe (a * a) a (d64 wZero64) (d64 wZero64) := by
      simp only [pnAsinKG, h, decide_true, ↓reduceIte]
    rw [e]
    rw [hb, hc] at h
    have hl : val a < 1 / 2 := by rw [va, ← hw]; exact sp64_lt (by omega) h
    exact pn_asin_lo ok hD h1 fa ha0 hl
  · have e : pnAsinKG nf pe a = pnTailG nf pe ((d64 wOne64 - a) * d64 wHalf64)
        (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wMTwo64) (d64 wPI2h)
        (d64 wPI2l) := by
      simp only [pnAsinKG, h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    rw [hb, hc] at h
    have hl : 1 / 2 ≤ val a := by rw [va, ← hw]; exact sp64_le (by norm_num) (not_lt.1 h)
    exact pn_asin_hi ok h2 fa hl ha1

/-- **`asin` around the polynomial** within `2^p` ulp, `p ≥ 0`. -/
theorem pnAsinF_spec {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} {p : ℤ} (hp
    : 0 ≤ p)
    (ok : AsinPolyOK pe P ε L EP MP nf) (hD : pnAsinD ε L EP MP ≤ 1 / 2 ^ 20)
    (h1 : pnAsinD ε L EP MP + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    (h2 : pnAsinD ε L EP MP + (2 + pnAsinD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53) :
    AsinSpec64 (pnAsinFG nf pe) p :=
  asinGF_spec hp (pn_asinK ok hD h1 h2)

end Mathri.Atan
