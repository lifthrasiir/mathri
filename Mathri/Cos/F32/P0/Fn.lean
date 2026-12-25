/-
The faithful binary32 `cos` programs as MathriIR terms, and their correctness in the form an
instance discharges: the `sin` instance's parameters (`QParams`, `QPHParams`) and obligations, plus
one more check each (`QParams.cosOK`, `QPHParams.cosOK`): the binade rows cover `2x`, and the
budget `h0` fits in half their distance `δ`.

The programs are those of `Mathri.Sin.F32.P0.CWFn` and `Mathri.Sin.F32.P0.Fn` with the quadrant word
of `k + 1` (the shift `1.5·2^23 + 1`, `0x4B400001`, on Cody–Waite; `(G >> 62) + 1` on Payne–Hanek),
no tiny branch, and no sign on the Payne–Hanek path.
-/
module

public import Mathri.Cos.F32.P0.CW
public import Mathri.Sin.F32.P0.Fn
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats

/-- The Cody–Waite program, on the input `x` (variable 0):

    t = fma(x, IP, SH1); j = t - SH1; r1 = fma(j, NP1, x); ph = j·P2       (SH1 = 1.5·2^23 + 1)
    m = fma(j, P3, fma(j, P2, -ph)); hi = r1 - ph; lo = ((r1 - hi) - ph) - m
    the kernel (`sinQKIR`) on hi, lo and bits(t)
-/
def cosQIR (wIP wP1 wP2 wP3 wMH wONE sc : Nat) (scs : List Nat) (cc : Nat)
    (ccs : List Nat) : Exp [.f32] .f32 :=
  let wSH := 0x4B400001
  .note (.rem
      "cos x = sin(x + pi/2). j = x*2/pi rounded to an integer; with SH = 1.5*2^23 + 1 the \
          low\nbits of t hold j + 1, the quadrant of the cosine.") <|
  .let_ "t" (.fma (v# 0) (.f32 wIP) (.f32 wSH))
  (.let_ "j" (.sub (v# 0) (.f32 wSH))
  (.note (.rem "\nCody-Waite reduction: hi + lo = x - j*pi/2, with pi/2 split into three \
      parts") <|
   .let_ "r1" (.fma (v# 0) (.f32 wP1) (v# 2))
  (.let_ "ph" (.mul (v# 1) (.f32 wP2))
  (.note (.rem "m = j*P3 plus the rounding error of ph = j*P2") <|
   .let_ "m" (.fma (v# 2) (.f32 wP3) (.fma (v# 2) (.f32 wP2) (.neg (v# 0))))
  (.let_ "hi" (.sub (v# 2) (v# 1))
  (.let_ "lo" (.sub (.sub (.sub (v# 3) (v# 0)) (v# 2)) (v# 1))
  (.note (.rem "\nKernel: the sine or cosine of hi + lo, as the quadrant word q says") <|
   .let_ "q" (.bits (v# 6))
    (sinQKIR wMH wONE sc scs cc ccs))))))))

private theorem cosQIR_eval (pool : Nat → Binary32) (wIP wP1 wP2 wP3 wMH wONE sc : Nat)
    (scs : List Nat) (cc : Nat) (ccs : List Nat) (x : Binary32) :
    (cosQIR wIP wP1 wP2 wP3 wMH wONE sc scs cc ccs).evalP pool (.cons x .nil) =
      cosQF (pool wIP) (pool 0x4B400001) (pool wP1) (pool wP2) (pool wP3) (pool wMH)
        (pool wONE) (pool sc) (scs.map pool) (pool cc) (ccs.map pool) x := by
  simp only [cosQIR, Exp.evalP, Env.get, sinQKIR_eval, cosQF, redQ]

/-- What `cos` asks of a `sin` instance beyond `QParams.ok`: rows through `2M`, and `h0` within half
their distance. -/
def _root_.Mathri.Sin.QParams.cosOK (P : QParams) : Bool :=
  decide (2 * P.M < pow2Q (P.Emin + P.rows.length)) &&
  decide (P.h0 * (1 + cAQ + cLQ) + redA0Q P.Kmax P.p2 P.p3 P.τ + redL0Q P.Kmax P.p2 P.p3 ≤ P.δ / 2)

/-- The function an instance names. -/
def cosQFn (P : QParams) (name : String) : Fn1 :=
  ⟨name, cosQIR P.wIP P.wP1 P.wP2 P.wP3 P.wMH P.wONE P.sc P.scs P.cc P.ccs⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem cosQIR_spec (P : QParams) (name : String) (hP : P.ok = true) (hC : P.cosOK = true)
    (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hrel : ∀ S ∈ Set.Icc (0 : ℝ) ((P.h1 : ℝ) ^ 2),
      sTot (P.qsc : ℝ) (P.qscs.map (↑)) P.Ns S P.lam (η / P.h0) P.tays P.lm P.Bh P.mu ≤
        2 ^ (-25 : ℤ) * (sinL S - P.lam - P.mu))
    (habs : ∀ h ∈ Set.Icc (P.h1 : ℝ) P.Bh,
      h * sTot (P.qsc : ℝ) (P.qscs.map (↑)) P.Ns (h ^ 2) P.lam (η / P.h0) P.tays P.lm P.Bh P.mu ≤
        2 ^ (-25 : ℤ))
    (habs2 : ∀ h ∈ Set.Icc (P.h1 : ℝ) P.Bh, 1 / 2 ≤ h * sinL (h ^ 2) - P.lm - P.mu * h)
    (hnum : ∀ h ∈ Set.Icc (0 : ℝ) P.Bh,
      cTot (P.qcc : ℝ) (P.qccs.map (↑)) P.Nc h (redL0Q P.Kmax P.p2 P.p3) cLQ
        (redA0Q P.Kmax P.p2 P.p3 P.τ) cAQ P.tayc ≤ 2 ^ (-25 : ℤ)) :
    CosSpec (cosQFn P name).run P.M 0 := by
  simp only [QParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP
  obtain ⟨-, hdIP, -, hdP1, hdP2, hdP3, hdMH, hdONE, hm1, hm2, hm2', he2, hcover, hrows,
    hsmall, -, hMip, hip1, hKmax, hK24, hlo0, hB0, hB1, hp2, hp3, hτ, hh0, hη0, -, -,
    hlam, hlamc, hlam1, hmu, hmuc, hBh, hBh1, hB01, hlm, hlm1, htays, htayc, -, -,
    hsk, hck⟩ := hP
  simp only [QParams.cosOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨h2M, hh0δ⟩ := hC
  obtain ⟨hIPf, hIPv⟩ := of_decodes hdIP
  obtain ⟨hSHf, hSHv⟩ := of_decodes (show decodes 0x4B400001 12582913 = true by decide +kernel)
  obtain ⟨hP1f, hP1v⟩ := of_decodes hdP1
  obtain ⟨hP2f, hP2v⟩ := of_decodes hdP2
  obtain ⟨hP3f, hP3v⟩ := of_decodes hdP3
  obtain ⟨hMHf, hMHv⟩ := of_decodes hdMH
  obtain ⟨hONEf, hONEv⟩ := of_decodes hdONE
  obtain ⟨hscf, hscv, hscsf, hscsv, hsc1, hscs1, hslen⟩ := of_coeffsOK hsk
  obtain ⟨hccf, hccv, hccsf, hccsv, hcc1, hccs1, hclen⟩ := of_coeffsOK hck
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have cqlt : ∀ {a b : ℚ}, a < b → (a : ℝ) < b := fun h => Rat.cast_lt.2 h
  have hπ0 : (0 : ℝ) < P.lo := by exact_mod_cast hlo0
  -- the constants against π/2
  have hip : |2 / Real.pi - (P.ip : ℝ)| ≤ (absDist (2 / P.hi) (2 / P.lo) P.ip : ℝ) := by
    apply abs_sub_le_absDist
    · push_cast; exact div_lt_div_of_pos_left (by norm_num) Real.pi_pos hhi
    · push_cast; exact div_lt_div_of_pos_left (by norm_num) hπ0 hlo
  have hp1 : |Real.pi / 2 - (P.p1 : ℝ)| ≤ (absDist (P.lo / 2) (P.hi / 2) P.p1 : ℝ) := by
    apply abs_sub_le_absDist
    · push_cast; linarith
    · push_cast; linarith
  have hp123 : |Real.pi / 2 - (P.p1 : ℝ) - P.p2 - P.p3| ≤
      (absDist (P.lo / 2) (P.hi / 2) (P.p1 + P.p2 + P.p3) : ℝ) := by
    have := abs_sub_le_absDist (a := Real.pi / 2) (lo := P.lo / 2) (hi := P.hi / 2)
      (P.p1 + P.p2 + P.p3) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this; rw [sub_sub, sub_sub, ← add_assoc]; exact this
  have hK0 : (0 : ℝ) ≤ (P.Kmax : ℝ) := by positivity
  apply (show ∀ f : Binary32 → Binary32, (∀ x : Binary32, Fin32 x → |val x| ≤ P.M →
      Fin32 (f x) ∧ |val (f x) - Real.cos (val x)| ≤ ulp (Real.cos (val x))) →
      CosSpec f P.M 0 from fun f h x hx hM => by simpa using h x hx hM)
  intro x hx hM
  have e := cosQIR_eval (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) P.wIP
    P.wP1 P.wP2 P.wP3 P.wMH P.wONE P.sc P.scs P.cc P.ccs x
  have e' : (cosQFn P name).run x = _ := e
  rw [e']
  refine cosQ_spec (ip := P.ip) (p1 := P.p1) (p2 := P.p2) (p3 := P.p3) (M := P.M)
    (B0 := P.B0) (τ := P.τ) (δ := (P.δ : ℝ) / 2) (h0 := P.h0) (lam := P.lam) (lm := P.lm)
    (mu := P.mu) (Bh := P.Bh) (h1 := P.h1) (tays := P.tays) (tayc := P.tayc) (m1 := P.m1)
    (m2 := P.m2) (e2 := P.e2) (Kmax := (P.Kmax : ℝ)) (Ns := P.Ns) (Nc := P.Nc)
    hIPf hSHf hP1f hP2f hP3f hMHf hONEf hIPv (by rw [hSHv]; norm_num)
    (by rw [hP1v]; push_cast; ring) hP2v hP3v (by rw [hMHv]; norm_num) (by rw [hONEv]; norm_num)
    (by rw [← pow2Q_cast]; exact_mod_cast hm1) (by rw [← pow2Q_cast]; exact_mod_cast hm2)
    hm2' he2 (by exact_mod_cast hMip) (by exact_mod_cast hip1)
    (by have h := cq hKmax; push_cast at h ⊢; linarith) (by exact_mod_cast hK24) ?_ ?_
    (by have h := cq hp2; push_cast at h ⊢; exact h) (by exact_mod_cast hp3)
    (hp123.trans (cq hτ)) hscf hscsf (by rw [hscv]; exact hsc1) (by rw [← hscsv] at hscs1; simpa using hscs1)
    (by simpa using hslen) hccf hccsf (by rw [hccv]; exact hcc1)
    (by rw [← hccsv] at hccs1; simpa using hccs1) (by simpa using hclen)
    (fun y hy hyM k hk => dist_half_of_binades hlo hhi P.Emin P.rows hcover hrows hsmall
      (onGrid_val hy) (lt_of_le_of_lt (b := 2 * ((P.M : ℚ) : ℝ)) (by linarith) (by
        have : ((2 * P.M : ℚ) : ℝ) < ((pow2Q (P.Emin + P.rows.length) : ℚ) : ℝ) := by
          exact_mod_cast h2M
        rw [pow2Q_cast] at this; push_cast at this; exact this)) k hk)
    (by exact_mod_cast hh0) (by rw [← ηQ_cast]; exact_mod_cast hη0)
    ?_ ?_ ?_ (by exact_mod_cast hlam1) ?_ ?_ ?_ (by have h := cq hBh1; push_cast at h; exact h)
    (by exact_mod_cast hB01) ?_ (by exact_mod_cast hlm1) (by exact_mod_cast htays)
    (by exact_mod_cast htayc) ?_ ?_ habs2 ?_ x hx hM
  · -- `hB0`
    have hM0 : (0 : ℝ) ≤ P.M := (abs_nonneg _).trans hM
    have hd : (0 : ℝ) ≤ (absDist (2 / P.hi) (2 / P.lo) P.ip : ℝ) := (abs_nonneg _).trans hip
    have hB0r : (P.hi : ℝ) / 2 * (1 / 2 + P.M * (absDist (2 / P.hi) (2 / P.lo) P.ip : ℝ)) ≤ P.B0 := by
      have h := cq hB0; push_cast at h ⊢; linarith
    calc Real.pi / 2 * (1 / 2 + P.M * |2 / Real.pi - (P.ip : ℝ)|)
        ≤ Real.pi / 2 * (1 / 2 + P.M * (absDist (2 / P.hi) (2 / P.lo) P.ip : ℝ)) := by gcongr
      _ ≤ (P.hi : ℝ) / 2 * (1 / 2 + P.M * (absDist (2 / P.hi) (2 / P.lo) P.ip : ℝ)) := by gcongr
      _ ≤ P.B0 := hB0r
  · -- `hB1`
    have h := cqlt hB1
    have := mul_le_mul_of_nonneg_left hp1 hK0
    push_cast at h ⊢
    linarith
  · have h := cq hh0δ; push_cast [redA0Q_cast, redL0Q_cast, cAQ_cast, cLQ_cast] at h; exact h
  · have h := cq hlam; push_cast [redL0Q_cast, cLQ_cast] at h; exact h
  · have h := cq hlamc; push_cast [cLQ_cast] at h; exact h
  · have h := cq hmu; push_cast [redA0Q_cast, cAQ_cast] at h; exact h
  · have h := cq hmuc; push_cast [cAQ_cast] at h; exact h
  · have h := cq hBh; push_cast [redA0Q_cast, redL0Q_cast, cAQ_cast, cLQ_cast] at h; exact h
  · have h := cq hlm; push_cast [redL0Q_cast, cLQ_cast] at h; exact h
  · rw [hscv, hscsv]; exact hrel
  · rw [hscv, hscsv]; exact habs
  · intro h hh
    have := hnum h hh
    rw [redA0Q_cast, redL0Q_cast, cAQ_cast, cLQ_cast] at this
    rw [hccv, hccsv]
    simpa using this

/-! ## Every input -/

/-- The Payne–Hanek path on `x` (variable 0): that of `sinQPHIR`, with the quadrant word
`(G >> 62) + 1` in place of the one that carries the sign of `x`. -/
def cosQPHIR (HI MID : List (BitVec 64)) (wCh wCl wMH wONE sc : Nat) (scs : List Nat) (cc : Nat)
    (ccs : List Nat) : Exp [.f32] .f32 :=
  .note (.rem "Payne-Hanek reduction for large |x|") <|
  .let_ "ux" (.bits (v# 0))
  (.note (.rem
      "G = |x|*2/pi mod 4 with 62 fraction bits, from a table of the bits of 2/pi, plus 1/2") <|
   .let_ "G" (.isub (phGIR HI MID) (.word 0x2000000000000000#64))
  (.note (.rem "F = the signed fraction: |x| = k*pi/2 + F*pi/2^63") <|
   .let_ "F" (.isub (.and (v# 0) (.word 0x3fffffffffffffff#64)) (.word 0x2000000000000000#64))
  (.note (.rem
      "\nSplit F into three floats a + b + c that are exact, and normalize them into s + l") <|
   .let_ "lw" (.and (v# 0) (.word 0x1fffffffff#64))
  (.let_ "a" (.cvt (.isub (v# 1) (v# 0)))
  (.let_ "b" (.cvt (.isub (v# 1) (.and (v# 2) (.word 0x1fff#64))))
  (.let_ "c" (.cvt (.and (v# 3) (.word 0x1fff#64)))
  (.let_ "s" (.add (v# 2) (v# 1))
  (.let_ "l" (.add (.sub (v# 2) (.sub (v# 0) (v# 3))) (v# 1))
  (.note (.rem "\nhi + lo = (s + l)*pi/2^63, with pi/2^63 = Ch + Cl") <|
   .let_ "l0" (.fma (v# 1) (.f32 wCl) (.mul (v# 0) (.f32 wCh)))
  (.let_ "hi" (.fma (v# 2) (.f32 wCh) (v# 0))
  (.let_ "lo" (.add (.fma (v# 3) (.f32 wCh) (.neg (v# 0))) (v# 1))
  (.note (.rem "\nQuadrant of cos x = sin(x + pi/2); no sign of x, cos is even") <|
   .let_ "q" (.iadd (.trunc (.shr (v# 10) 62)) (.word 1#32))
    (sinQKIR wMH wONE sc scs cc ccs)))))))))))))

private theorem cosQPHIR_eval (pool : Nat → Binary32) (HI MID : List (BitVec 64))
    (wCh wCl wMH wONE sc : Nat) (scs : List Nat) (cc : Nat) (ccs : List Nat) (x : Binary32) :
    (cosQPHIR HI MID wCh wCl wMH wONE sc scs cc ccs).evalP pool (.cons x .nil) =
      cosQPF HI MID (pool wCh) (pool wCl) (pool wMH) (pool wONE) (pool sc) (scs.map pool)
        (pool cc) (ccs.map pool) x := by
  simp only [cosQPHIR, Exp.evalP, Env.get, phGIR_eval, sinQKIR_eval, cosQPF, phHiLo, phG4, phF4]
  rfl

/-- What `cos` asks of the Payne–Hanek parameters beyond `QPHParams.ok`: rows through `2^128`
(for `2x`), and `h0` within half their distance. -/
def _root_.Mathri.Sin.QPHParams.cosOK (R : QPHParams) : Bool :=
  decide (129 ≤ R.Emin + R.rows.length) &&
  decide (R.h0 * (1 + phcA + phcL) + phA0 R.κ + phL0 ≤ R.δ / 2)

/-- The whole program. -/
def cosQFullIR (P : QParams) (R : QPHParams) : Exp [.f32] .f32 :=
  .note (.rem
      "Finite x: Cody-Waite below the bound, else Payne-Hanek. NaN and infinities give NaN.") <|
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (.abs (v# 0)) (.f32 R.wM))
      (cosQIR P.wIP P.wP1 P.wP2 P.wP3 P.wMH P.wONE P.sc P.scs P.cc P.ccs)
      (cosQPHIR (phHI P.lo R.bmin) (phMID P.lo R.bmin) R.wCh R.wCl P.wMH P.wONE P.sc P.scs P.cc
        P.ccs))
    (.flag .invalid (v# 0) (.ofBits (.word 0x7fc00000#32)))

/-- The function an instance names. -/
def cosQFullFn (P : QParams) (R : QPHParams) (name : String) : Fn1 :=
  ⟨name, cosQFullIR P R⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cosQFullIR_spec (P : QParams) (R : QPHParams) (name : String) (hP : P.ok = true)
    (hC : P.cosOK = true) (hR : R.ok P = true) (hRC : R.cosOK = true)
    (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hrel : ∀ S ∈ Set.Icc (0 : ℝ) ((P.h1 : ℝ) ^ 2),
      sTot (P.qsc : ℝ) (P.qscs.map (↑)) P.Ns S P.lam (η / P.h0) P.tays P.lm P.Bh P.mu ≤
        2 ^ (-25 : ℤ) * (sinL S - P.lam - P.mu))
    (habs : ∀ h ∈ Set.Icc (P.h1 : ℝ) P.Bh,
      h * sTot (P.qsc : ℝ) (P.qscs.map (↑)) P.Ns (h ^ 2) P.lam (η / P.h0) P.tays P.lm P.Bh P.mu ≤
        2 ^ (-25 : ℤ))
    (habs2 : ∀ h ∈ Set.Icc (P.h1 : ℝ) P.Bh, 1 / 2 ≤ h * sinL (h ^ 2) - P.lm - P.mu * h)
    (hnum : ∀ h ∈ Set.Icc (0 : ℝ) P.Bh,
      cTot (P.qcc : ℝ) (P.qccs.map (↑)) P.Nc h (redL0Q P.Kmax P.p2 P.p3) cLQ
        (redA0Q P.Kmax P.p2 P.p3 P.τ) cAQ P.tayc ≤ 2 ^ (-25 : ℤ))
    (hrel' : ∀ S ∈ Set.Icc (0 : ℝ) ((P.h1 : ℝ) ^ 2),
      sTot (P.qsc : ℝ) (P.qscs.map (↑)) P.Ns S R.lam (η / R.h0) P.tays R.lm P.Bh R.mu ≤
        2 ^ (-25 : ℤ) * (sinL S - R.lam - R.mu))
    (habs' : ∀ h ∈ Set.Icc (P.h1 : ℝ) P.Bh,
      h * sTot (P.qsc : ℝ) (P.qscs.map (↑)) P.Ns (h ^ 2) R.lam (η / R.h0) P.tays R.lm P.Bh R.mu ≤
        2 ^ (-25 : ℤ))
    (habs2' : ∀ h ∈ Set.Icc (P.h1 : ℝ) P.Bh, 1 / 2 ≤ h * sinL (h ^ 2) - R.lm - R.mu * h)
    (hnum' : ∀ h ∈ Set.Icc (0 : ℝ) P.Bh,
      cTot (P.qcc : ℝ) (P.qccs.map (↑)) P.Nc h phL0 phcL (phA0 R.κ) phcA P.tayc ≤
        2 ^ (-25 : ℤ)) :
    CosSpecFull (cosQFullFn P R name).run 0 := by
  have hCW := cosQIR_spec P name hP hC hlo hhi hrel habs habs2 hnum
  have hP' := hP
  simp only [QParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP'
  obtain ⟨-, -, -, -, -, -, hdMH, hdONE, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, hBh1, -, -, -, htays, htayc, -, -, hsk, hck⟩ := hP'
  simp only [QPHParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hR
  obtain ⟨hdM, hb1, hbM, hrows, hdCh, hdCl, hγ, hκ, hcover, hbrows, hsmall, -, -, hRh0,
    hRη, -, hRlam, hRlamc, hRlam1, hRmu, hRmuc, hRB0, hRBh, hRB01, hRlm, hRlm1⟩ := hR
  simp only [QPHParams.cosOK, Bool.and_eq_true, decide_eq_true_eq] at hRC
  obtain ⟨h129, hRh0δ⟩ := hRC
  obtain ⟨hMf, hMv⟩ := of_decodes hdM
  obtain ⟨hMHf, hMHv⟩ := of_decodes hdMH
  obtain ⟨hONEf, hONEv⟩ := of_decodes hdONE
  obtain ⟨hscf, hscv, hscsf, hscsv, hsc1, hscs1, hslen⟩ := of_coeffsOK hsk
  obtain ⟨hccf, hccv, hccsf, hccsv, hcc1, hccs1, hclen⟩ := of_coeffsOK hck
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have hM : ((P.M : ℚ) : ℝ) = 2 ^ ((R.bmin : ℤ) - 127) := by rw [← hbM, pow2Q_cast]
  -- the program, one branch at a time
  have e : ∀ x : Binary32, (cosQFullFn P R name).run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat then
        (if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wM : Binary32) then
          (cosQFn P name).run x
        else cosQPF (phHI P.lo R.bmin) (phMID P.lo R.bmin) (ExecFloat.Binary.ofNatBits R.wCh)
          (ExecFloat.Binary.ofNatBits R.wCl) (ExecFloat.Binary.ofNatBits P.wMH)
          (ExecFloat.Binary.ofNatBits P.wONE) (ExecFloat.Binary.ofNatBits P.sc)
          (P.scs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
          (ExecFloat.Binary.ofNatBits P.cc)
          (P.ccs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x)
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
    intro x
    unfold cosQFullFn Fn1.run Exp.eval cosQFullIR
    simp only [Exp.evalP, Env.get, cosQPHIR_eval, decide_eq_true_eq]
    rfl
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  refine ⟨?_, ?_⟩
  · -- finite inputs
    intro x hx
    rw [zpow_zero, one_mul]
    have hfw := (fin_iff_word x).1 hx
    have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    rw [e x, word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_true]
    by_cases hc : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wM : Binary32)
    · simp only [hc, ite_true]
      have : |val x| < P.M := by
        rw [← hMv, ← val_abs hx]; exact (lt_iff (abs_fin hx) hMf).1 hc
      have h := hCW x hx this.le
      rw [zpow_zero, one_mul] at h
      exact h
    simp only [hc, ite_false]
    have hE : (2 : ℝ) ^ ((R.bmin : ℤ) - 127) ≤ |val x| := by
      rw [← hM, ← hMv, ← val_abs hx]
      exact not_lt.1 (fun h => hc ((lt_iff (abs_fin hx) hMf).2 h))
    obtain ⟨hChf, hChv⟩ := of_decodes hdCh
    obtain ⟨hClf, hClv⟩ := of_decodes hdCl
    have hrows' : ∀ b, R.bmin ≤ b → b ≤ 254 → phRowOK P.lo P.hi b = true := by
      intro b h1 h2
      have := List.all_eq_true.1 hrows b (List.mem_range.2 (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with (h | h) | h
      · omega
      · omega
      · exact h
    have hγr : |13176795 / 2 ^ 85 + -6151831 / 2 ^ 109 - Real.pi / 2 ^ 63| ≤ (1 : ℝ) / 2 ^ 110 := by
      have h := abs_sub_le_absDist (a := Real.pi / 2 ^ 63) (lo := P.lo / 2 ^ 63)
        (hi := P.hi / 2 ^ 63) (chQ + clQ)
        (by push_cast; exact div_lt_div_of_pos_right hlo (by positivity))
        (by push_cast; exact div_lt_div_of_pos_right hhi (by positivity))
      rw [abs_sub_comm] at h
      have := h.trans (cq hγ)
      simp only [chQ, clQ] at this; push_cast at this; exact this
    have hκr : Real.pi * (2 ^ 32 + 2 ^ 24) / 2 ^ 95 ≤ (R.κ : ℝ) := by
      have := cq hκ; push_cast at this
      refine le_trans ?_ this
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hhi.le (by positivity)
    have hdist : ∀ y : Binary32, Fin32 y → (2 : ℝ) ^ ((R.bmin : ℤ) - 127) ≤ |val y| →
        ∀ k : ℤ, k % 2 = 1 → (R.δ : ℝ) / 2 ≤ |val y - k * (Real.pi / 2)| := by
      intro y hy _ k hk
      refine dist_half_of_binades hlo hhi R.Emin R.rows hcover hbrows hsmall (onGrid_val hy) ?_ k hk
      have h1 := abs_val_lt y hy
      have h2 : (2 : ℝ) ^ (129 : ℤ) ≤ 2 ^ (R.Emin + R.rows.length) :=
        zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast h129)
      have h3 : (2 : ℝ) ^ (129 : ℤ) = 2 * 2 ^ (128 : ℤ) := by norm_num
      linarith
    have hB0r : Real.pi / 4 + (R.κ : ℝ) ≤ R.B0 := by
      have := cq hRB0; push_cast at this; linarith
    have c1 : ((phA0 R.κ : ℚ) : ℝ) = 1 / 2 ^ 68 + R.κ := by simp [phA0]
    have c2 : ((phL0 : ℚ) : ℝ) = 1 / 2 ^ 68 := by simp [phL0]
    have c3 : ((phcA : ℚ) : ℝ) = 1 / 2 ^ 43 := by simp [phcA]
    have c4 : ((phcL : ℚ) : ℝ) = 1 / 2 ^ 24 + 1 / 2 ^ 43 := by simp [phcL]
    exact cosQP_spec (δ := (R.δ : ℝ) / 2) (h0 := R.h0) (lam := R.lam) (lm := R.lm) (mu := R.mu)
      (Bh := P.Bh) (h1 := P.h1) (tays := P.tays) (tayc := P.tayc) (κ := R.κ) (B0 := R.B0)
      (Ns := P.Ns) (Nc := P.Nc)
      hlo hhi hb1 hrows' hChf hClf (by rw [hChv]; simp [chQ]) (by rw [hClv]; simp [clQ]) hγr
      hMHf hONEf (by rw [hMHv]; norm_num) (by rw [hONEv]; norm_num) hscf hscsf
      (by rw [hscv]; exact hsc1) (by rw [← hscsv] at hscs1; simpa using hscs1) (by simpa using hslen)
      hccf hccsf (by rw [hccv]; exact hcc1) (by rw [← hccsv] at hccs1; simpa using hccs1)
      (by simpa using hclen) hκr hdist
      (by exact_mod_cast hRh0) (by rw [← ηQ_cast]; exact_mod_cast hRη)
      (by have := cq hRh0δ; push_cast [c1, c2, c3, c4] at this; exact this)
      (by have := cq hRlam; push_cast [c2, c4] at this; exact this)
      (by have := cq hRlamc; push_cast [c4] at this; exact this) (by exact_mod_cast hRlam1)
      (by have := cq hRmu; push_cast [c1, c3] at this; linarith)
      (by have := cq hRmuc; push_cast [c3] at this; exact this) hB0r
      (by have := cq hRBh; push_cast [c1, c2, c3, c4] at this; exact this)
      (by have h := cq hBh1; push_cast at h; exact h) (by exact_mod_cast hRB01)
      (by have := cq hRlm; push_cast [c2, c4] at this; exact this) (by exact_mod_cast hRlm1)
      (by exact_mod_cast htays) (by exact_mod_cast htayc)
      (by rw [hscv, hscsv]; exact hrel') (by rw [hscv, hscsv]; exact habs') habs2'
      (by
        intro h hh
        have := hnum' h hh
        rw [c1, c2, c3, c4] at this
        rw [hccv, hccsv]
        simpa using this)
      x hx hE
  · -- NaN and infinities
    intro x hx
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    rw [e x, word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide

end Mathri.Cos
