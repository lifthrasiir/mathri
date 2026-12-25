/-
The `cos` program of `Mathri.Cos.F32.CW` with the odd polynomial kernel of `sin`, as a MathriIR
term, and its correctness theorem in the form an instance discharges, as `Mathri.Sin.F32.CWFn`
for `sin`: one `Bool` of rational checks (`decide +kernel`), Mathlib's bounds on π, and the
kernel's inequality in `S = r²` for `interval`.

The distance from binary32 values to the odd multiples of π/2 is half that of `2x` to the odd
multiples of π (`dist_half_of_binades`), so the binade rows cover `2M` and the reduction's
relative error is taken against `δ/2`.
-/
module

public import Mathri.Cos.F32.CW
import Mathri.Cos.F32.P0.CW
public import Mathri.Cos.Spec
public import Mathri.Sin.F32.CWFn

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The program, on the input `x` (variable 0):

    let v  = fma(x, IP, H)
    let t  = v + SH
    let kf = t - SH
    let mf = fma(kf, TWO, NONE)
    let r  = fma(mf, NQ3, fma(mf, NQ2, fma(mf, NQ1, x)))
    let y  = K(r)
    ofBits(bits(y) ^ (bits(t) << 31))
-/
def cosCWIR (wIP wH wSH wTWO wNONE wQ1 wQ2 wQ3 c : Nat) (cs : List Nat) : Exp [.f32] .f32 :=
  .note (.rem
      "cos x = (-1)^k sin r with r = x - (2k - 1)*pi/2.\nv is about x/pi + 1/2; adding SH = \
          1.5*2^23 rounds it to k, kept in the low bits of t.") <|
  .let_ "v" (.fma (v# 0) (.f32 wIP) (.f32 wH))
  (.let_ "t" (.add (v# 0) (.f32 wSH))
  (.let_ "kf" (.sub (v# 0) (.f32 wSH))
  (.note (.rem "\nmf = 2k - 1, the odd multiple of pi/2") <|
   .let_ "mf" (.fma (v# 0) (.f32 wTWO) (.f32 wNONE))
  (.note (.rem
      "\nCody-Waite reduction: r = x - mf*pi/2, with pi/2 split into three parts, one FMA \
          each") <|
   .let_ "r" (.fma (v# 0) (.f32 wQ3)
            (.fma (v# 0) (.f32 wQ2)
              (.fma (v# 0) (.f32 wQ1) (v# 4))))
  (.note (.rem "\nsin r by an odd polynomial, then the sign (-1)^k from the low bit of t") <|
   .let_ "y" (oddPolyIR c cs)
    (.ofBits (.xor (.bits (v# 0))
      (.shl (.bits (v# 4)) 31))))))))

private theorem cosCWIR_eval (pool : Nat → Binary32) (wIP wH wSH wTWO wNONE wQ1 wQ2 wQ3 c : Nat)
    (cs : List Nat) (x : Binary32) :
    (cosCWIR wIP wH wSH wTWO wNONE wQ1 wQ2 wQ3 c cs).evalP pool (.cons x .nil) =
      cosCWF (pool wIP) (pool wH) (pool wSH) (pool wTWO) (pool wNONE) (pool wQ1) (pool wQ2)
        (pool wQ3) (oddPolyF (pool c) (cs.map pool)) x := by
  simp only [cosCWIR, Exp.evalP, Env.get, oddPolyIR_eval, cosCWF, flipSign]

/-- Everything an instance fixes. Names follow `cosCW_spec`; the binade rows bound the distance
from `2x` to the odd multiples of π by `δ`, for `|2x| < 2^(Emin + rows.length)`. -/
structure CosCWParams where
  wIP : Nat
  wH : Nat
  wSH : Nat
  wTWO : Nat
  wNONE : Nat
  wQ1 : Nat
  wQ2 : Nat
  wQ3 : Nat
  ip : ℚ
  q1 : ℚ
  q2 : ℚ
  q3 : ℚ
  m1 : ℤ
  M : ℚ
  Kmax : ℕ
  Emin : ℤ
  rows : List (ℤ × ℤ × ℤ × ℤ × ℤ)
  lo : ℚ
  hi : ℚ
  δ : ℚ
  ev : ℚ
  τ1 : ℚ
  τ2 : ℚ
  τ : ℚ
  εred : ℚ
  B0 : ℚ
  B : ℚ
  rlo : ℚ
  εk : ℚ
  p : ℤ

def CosCWParams.ok (P : CosCWParams) : Bool :=
  decodes P.wIP P.ip && decodes P.wH (1 / 2) && decodes P.wSH 12582912 && decodes P.wTWO 2 &&
  decodes P.wNONE (-1) &&
  decodes P.wQ1 (-P.q1) && decodes P.wQ2 (-P.q2) && decodes P.wQ3 (-P.q3) &&
  decide (P.q1 = P.m1 * pow2Q (-23)) &&
  decide (P.rows.map (·.1) = (List.range P.rows.length).map (fun i : ℕ => P.Emin + (i : ℤ))) &&
  P.rows.all (binadeOK P.lo P.hi P.δ) && decide (pow2Q P.Emin + P.δ ≤ P.lo) &&
  decide (2 * P.M < pow2Q (P.Emin + P.rows.length)) &&
  decide (P.M * |P.ip| ≤ 1048576) && decide (|P.ip| ≤ 1 / 2) &&
  decide (uQ * (P.M * |P.ip| + 1 / 2) + ηQ ≤ P.ev) && decide (P.ev ≤ 1 / 4) &&
  decide (2 * (P.M * |P.ip|) + 1 + 2 * P.ev ≤ P.Kmax) && decide (P.Kmax < 2 ^ 23) &&
  decide (0 < P.lo) &&
  decide (P.hi * (1 / 2 + P.ev + P.M * absDist (1 / P.hi) (1 / P.lo) P.ip) ≤ P.B0) &&
  decide (P.B0 + P.Kmax * P.τ1 < 2) &&
  decide (absDist (P.lo / 2) (P.hi / 2) P.q1 ≤ P.τ1) && decide (P.τ1 ≤ 1 / 4) &&
  decide (absDist (P.lo / 2) (P.hi / 2) (P.q1 + P.q2) ≤ P.τ2) && decide (P.Kmax * P.τ2 ≤ 1) &&
  decide (absDist (P.lo / 2) (P.hi / 2) (P.q1 + P.q2 + P.q3) ≤ P.τ) &&
  decide (P.Kmax * P.τ ≤ 1) &&
  decide (0 < P.δ) &&
  decide (uQ * (2 + uQ) + (uQ + 2 * (uQ * P.τ1 + ηQ)) * (1 + uQ) ^ 2 +
    ((1 + uQ) * (uQ * P.Kmax * P.τ2 + P.Kmax * P.τ + ηQ) + ηQ) / (P.δ / 2) ≤ P.εred) &&
  decide (P.rlo ≤ P.δ / 2 * (1 - P.εred)) && decide (0 < P.rlo) &&
  decide (P.B0 * (1 + P.εred) ≤ P.B) && decide (P.B ≤ 4) && decide (P.B ^ 2 ≤ 16) &&
  decide (P.B0 ^ 2 ≤ 42) && decide (0 < lminQ P.B0) && decide (0 ≤ P.εk) &&
  decide (P.εk + (1 + P.εk) * P.εred / lminQ P.B0 ≤ pow2Q (P.p - 24))

/-- The function an instance names. -/
def cosCWFn (P : CosCWParams) (K : KParams) (name : String) : Fn1 :=
  ⟨name, cosCWIR P.wIP P.wH P.wSH P.wTWO P.wNONE P.wQ1 P.wQ2 P.wQ3 K.c K.cs⟩

set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
/-- The reduction and kernel of `cosCWG_spec`, from an instance's rational checks: the quotient `tv`
within `P.ev` and steps `st` that are exact products plus one rounding. -/
theorem cosCWG_ok_spec (P : CosCWParams) {Kf tv : Binary32 → Binary32}
    {st : Binary32 → Binary32 → Binary32 → Binary32} (hP : P.ok = true)
    (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hKr : ∀ r : Binary32, Fin32 r → (P.rlo : ℝ) ≤ |val r| → |val r| ≤ P.B →
      Fin32 (Kf r) ∧ |val (Kf r) - Real.sin (val r)| ≤ P.εk * |Real.sin (val r)|)
    (htv : ∀ y : Binary32, Fin32 y → |val y| ≤ P.M →
      Fin32 (tv y) ∧ |val (tv y) - (val y * P.ip + 1 / 2)| ≤ P.ev)
    (hst : ∀ (n : ℤ) (a b c : Binary32), val a = n → |n| ≤ (P.Kmax : ℤ) →
      (b = ExecFloat.Binary.ofNatBits P.wTWO ∨ b = ExecFloat.Binary.ofNatBits P.wQ1 ∨
        b = ExecFloat.Binary.ofNatBits P.wQ2 ∨ b = ExecFloat.Binary.ofNatBits P.wQ3) →
      Fin32 a → Fin32 b → Fin32 c → |val a * val b + val c| ≤ 2 ^ (127 : ℤ) →
      Fin32 (st a b c) ∧ val (st a b c) = Model.roundAt fmt (val a * val b + val c))
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ P.M) :
    Fin32 (cosCWG tv st (ExecFloat.Binary.ofNatBits P.wSH) (ExecFloat.Binary.ofNatBits P.wTWO)
        (ExecFloat.Binary.ofNatBits P.wNONE) (ExecFloat.Binary.ofNatBits P.wQ1)
        (ExecFloat.Binary.ofNatBits P.wQ2) (ExecFloat.Binary.ofNatBits P.wQ3) Kf x) ∧
      |val (cosCWG tv st (ExecFloat.Binary.ofNatBits P.wSH) (ExecFloat.Binary.ofNatBits P.wTWO)
        (ExecFloat.Binary.ofNatBits P.wNONE) (ExecFloat.Binary.ofNatBits P.wQ1)
        (ExecFloat.Binary.ofNatBits P.wQ2) (ExecFloat.Binary.ofNatBits P.wQ3) Kf x) -
          Real.cos (val x)| ≤ ((pow2Q (P.p - 24) : ℚ) : ℝ) * |Real.cos (val x)| := by
  simp only [CosCWParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP
  obtain ⟨-, -, hdSH, hdTWO, hdNONE, hdQ1, hdQ2, hdQ3, hm1, hcover, hrows, hsmall, hMbin,
    hMip, hip2, hev, hev4, hKmax, hK24, hlo0, hB0, h2, hτ1, hτ11, hτ2, hKτ2, hτ, hKτ, hδ, hεred,
    hrlo, -, hB, -, -, hB042, hL0, hεk, hmain⟩ := hP
  obtain ⟨hSHf, hSHv⟩ := of_decodes hdSH
  obtain ⟨hTWOf, hTWOv⟩ := of_decodes hdTWO
  obtain ⟨hNONEf, hNONEv⟩ := of_decodes hdNONE
  obtain ⟨hQ1f, hQ1v⟩ := of_decodes hdQ1
  obtain ⟨hQ2f, hQ2v⟩ := of_decodes hdQ2
  obtain ⟨hQ3f, hQ3v⟩ := of_decodes hdQ3
  -- real forms of the rational checks
  have hπ0 : (0 : ℝ) < P.lo := by exact_mod_cast hlo0
  have hipπ : |1 / Real.pi - (P.ip : ℝ)| ≤ (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ) := by
    apply abs_sub_le_absDist
    · push_cast; exact one_div_lt_one_div_of_lt (by linarith) hhi
    · push_cast; exact one_div_lt_one_div_of_lt hπ0 hlo
  have hlo2 : (((P.lo / 2 : ℚ)) : ℝ) < Real.pi / 2 := by push_cast; linarith
  have hhi2 : Real.pi / 2 < (((P.hi / 2 : ℚ)) : ℝ) := by push_cast; linarith
  have hq1π := abs_sub_le_absDist P.q1 hlo2 hhi2
  have hq2π := abs_sub_le_absDist (P.q1 + P.q2) hlo2 hhi2
  have hq3π := abs_sub_le_absDist (P.q1 + P.q2 + P.q3) hlo2 hhi2
  push_cast at hq2π hq3π
  have hεkr : (0 : ℝ) ≤ P.εk := by exact_mod_cast hεk
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have hK0 : (0 : ℝ) ≤ ((P.Kmax : ℤ) : ℝ) := by positivity
  refine cosCWG_spec (tv := tv) (st := st)
    (SH := ExecFloat.Binary.ofNatBits P.wSH) (TWO := ExecFloat.Binary.ofNatBits P.wTWO)
    (NONE := ExecFloat.Binary.ofNatBits P.wNONE) (NQ1 := ExecFloat.Binary.ofNatBits P.wQ1)
    (NQ2 := ExecFloat.Binary.ofNatBits P.wQ2) (NQ3 := ExecFloat.Binary.ofNatBits P.wQ3)
    (K := Kf)
    (ε := ((pow2Q (P.p - 24) : ℚ) : ℝ)) (ip := P.ip) (q1 := P.q1) (q2 := P.q2) (q3 := P.q3)
    (M := P.M) (B0 := P.B0) (B := P.B) (rlo := P.rlo) (δ := ((P.δ / 2 : ℚ) : ℝ))
    (τ1 := P.τ1) (τ2 := P.τ2) (τ := P.τ) (ev := P.ev) (εk := P.εk) (εred := P.εred)
    (m1 := P.m1) (Kmax := P.Kmax) (Lmin := (lminQ P.B0 : ℝ))
    hSHf hTWOf hNONEf hQ1f hQ2f hQ3f htv hst (by rw [hSHv]; norm_num) (by rw [hTWOv]; norm_num)
    (by rw [hNONEv]; norm_num)
    (by rw [hQ1v]; push_cast; ring) (by rw [hQ2v]; push_cast; ring) (by rw [hQ3v]; push_cast; ring)
    (by rw [← pow2Q_cast]; exact_mod_cast hm1)
    hKr
    (fun y hy hyM m hm _ => by
      have h := dist_half_of_binades hlo hhi P.Emin P.rows hcover hrows hsmall (onGrid_val hy)
        (lt_of_le_of_lt (b := 2 * ((P.M : ℚ) : ℝ)) (by linarith) (by
          have : ((2 * P.M : ℚ) : ℝ) < ((pow2Q (P.Emin + P.rows.length) : ℚ) : ℝ) := by
            exact_mod_cast hMbin
          rwa [pow2Q_cast, Rat.cast_mul, Rat.cast_ofNat] at this)) m hm
      push_cast; exact h)
    (by exact_mod_cast hMip) (by have h := cq hip2; push_cast at h ⊢; exact h)
    (by have h := cq hev; push_cast [uQ_cast, ηQ_cast] at h; exact h)
    (by have h := cq hev4; push_cast at h ⊢; exact h)
    (by have h := cq hKmax; push_cast at h ⊢; linarith)
    (by exact_mod_cast hK24)
    ?_ ?_ (hq1π.trans (cq hτ1)) (by have h := cq hτ11; push_cast at h ⊢; exact h)
    (by rw [sub_sub]; exact hq2π.trans (cq hτ2)) (by push_cast; exact_mod_cast hKτ2)
    (by rw [sub_sub, sub_sub, ← add_assoc]; exact hq3π.trans (cq hτ))
    (by push_cast; exact_mod_cast hKτ)
    (by have : (0 : ℝ) < P.δ := by exact_mod_cast hδ
        push_cast; linarith) ?_
    (by exact_mod_cast hrlo) (by exact_mod_cast hB) ?_ (by exact_mod_cast hL0) hεkr
    (by exact_mod_cast hmain) x hx hM
  · -- `hB0`
    have hd : (0 : ℝ) ≤ (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ) := (abs_nonneg _).trans hipπ
    have hB0r : (P.hi : ℝ) * (1 / 2 + P.ev + P.M * (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ)) ≤
        P.B0 := by
      have h := cq hB0; push_cast at h ⊢; linarith
    have hev0 : (0 : ℝ) ≤ P.ev := by
      have h := cq hev; push_cast [uQ_cast, ηQ_cast] at h
      have : (0 : ℝ) ≤ u * (P.M * |(P.ip : ℝ)| + 1 / 2) + η := by
        have hM0 : (0 : ℝ) ≤ P.M := (abs_nonneg _).trans hM
        positivity
      linarith
    calc Real.pi * (1 / 2 + P.ev + P.M * |1 / Real.pi - (P.ip : ℝ)|)
        ≤ Real.pi * (1 / 2 + P.ev + P.M * (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ)) := by
          have hM0 : (0 : ℝ) ≤ P.M := (abs_nonneg _).trans hM
          gcongr
      _ ≤ P.hi * (1 / 2 + P.ev + P.M * (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ)) := by
          have hM0 : (0 : ℝ) ≤ P.M := (abs_nonneg _).trans hM
          gcongr
      _ ≤ P.B0 := hB0r
  · -- `h2`
    have h2r : (P.B0 : ℝ) + ((P.Kmax : ℕ) : ℝ) * (P.τ1 : ℝ) < 2 := by exact_mod_cast h2
    push_cast at h2r ⊢
    exact h2r
  · -- `hεred`
    have h' : (((uQ * (2 + uQ) + (uQ + 2 * (uQ * P.τ1 + ηQ)) * (1 + uQ) ^ 2 +
        ((1 + uQ) * (uQ * P.Kmax * P.τ2 + P.Kmax * P.τ + ηQ) + ηQ) / (P.δ / 2) : ℚ)) : ℝ) ≤
        P.εred := by exact_mod_cast hεred
    push_cast [uQ_cast, ηQ_cast] at h' ⊢
    exact h'
  · -- `hL`
    intro t ht
    have := sinL_anti ht.2
    have e : ((lminQ P.B0 : ℚ) : ℝ) = sinL ((P.B0 : ℝ) ^ 2) := by unfold lminQ sinL; push_cast; ring
    rw [e]; exact this


set_option maxHeartbeats 1000000 in
theorem cosCWIR_spec (P : CosCWParams) (K : KParams) (name : String)
    (hP : P.ok = true) (hK : K.okB P.B = true)
    (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hq : ∀ t : ℝ, oddResid K.qc (K.qcs.map (↑)) K.N t = K.resid t)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) ((P.B : ℝ) ^ 2),
      kA K.qc (K.qcs.map (↑)) S + kB K.qc (K.qcs.map (↑)) S / P.rlo + (|K.resid S| + K.tay) ≤
        P.εk * sinL S) :
    CosSpec (cosCWFn P K name).run P.M P.p := by
  have hP' := hP
  simp only [CosCWParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP'
  obtain ⟨hdIP, hdH, -, -, -, -, -, -, -, -, -, -, -, hMip, -, hev, hev4, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hrlo0, -, hB4, hB16, -, -, hεk, -⟩ := hP'
  have hKr := kernel_of_okB K P.rlo P.B P.εk hK hrlo0 hB4 hB16 hεk hq hnum
  obtain ⟨hIPf, hIPv⟩ := of_decodes hdIP
  obtain ⟨hHf, hHv⟩ := of_decodes hdH
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have hε : ((pow2Q (P.p - 24) : ℚ) : ℝ) = 2 ^ (P.p - 24) := pow2Q_cast _
  apply cosSpec_of_rel
  intro x hx hM
  have e := cosCWIR_eval (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) P.wIP P.wH P.wSH
    P.wTWO P.wNONE P.wQ1 P.wQ2 P.wQ3 K.c K.cs x
  beta_reduce at e
  have e' : (cosCWFn P K name).run x = _ := e
  rw [e', ← hε]
  have e2 : cosCWF (ExecFloat.Binary.ofNatBits P.wIP) (ExecFloat.Binary.ofNatBits P.wH)
      (ExecFloat.Binary.ofNatBits P.wSH) (ExecFloat.Binary.ofNatBits P.wTWO)
      (ExecFloat.Binary.ofNatBits P.wNONE) (ExecFloat.Binary.ofNatBits P.wQ1)
      (ExecFloat.Binary.ofNatBits P.wQ2) (ExecFloat.Binary.ofNatBits P.wQ3)
      (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
        (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))) x =
      cosCWG (fun y => ExecFloat.Binary.fma y (ExecFloat.Binary.ofNatBits P.wIP)
          (ExecFloat.Binary.ofNatBits P.wH)) (fun a b c => ExecFloat.Binary.fma a b c)
        (ExecFloat.Binary.ofNatBits P.wSH) (ExecFloat.Binary.ofNatBits P.wTWO)
        (ExecFloat.Binary.ofNatBits P.wNONE) (ExecFloat.Binary.ofNatBits P.wQ1)
        (ExecFloat.Binary.ofNatBits P.wQ2) (ExecFloat.Binary.ofNatBits P.wQ3)
        (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
          (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))) x := rfl
  rw [e2]
  refine cosCWG_ok_spec P hP hlo hhi hKr ?_ ?_ x hx hM
  · intro y hy hyM
    have hxip : |val y * (P.ip : ℝ)| ≤ P.M * |(P.ip : ℝ)| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hyM (abs_nonneg _)
    have hev' : u * (P.M * |(P.ip : ℝ)| + 1 / 2) + η ≤ P.ev := by
      have h := cq hev; push_cast [uQ_cast, ηQ_cast] at h; exact h
    have hev4' : (P.ev : ℝ) ≤ 1 / 4 := by have h := cq hev4; push_cast at h ⊢; exact h
    have hvf : Fin32 (ExecFloat.Binary.fma y (ExecFloat.Binary.ofNatBits P.wIP)
        (ExecFloat.Binary.ofNatBits P.wH)) := fma_fin hy hIPf hHf (by
      rw [hIPv, hHv, two_127]
      have := abs_add_le (val y * (P.ip : ℝ)) (1 / 2)
      push_cast
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      linarith only [hev', hev4', hxip, this])
    refine ⟨hvf, ?_⟩
    have h := fma_err hvf
    rw [hIPv, hHv] at h
    push_cast at h
    refine h.trans (le_trans ?_ hev')
    gcongr
    have := abs_add_le (val y * (P.ip : ℝ)) (1 / 2)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith only [hxip, this]
  · intro n a b c _ _ _ hkff hbf hcf hr
    exact ⟨fma_fin hkff hbf hcf hr, fma_val (fma_fin hkff hbf hcf hr)⟩

end Mathri.Cos
