/-
The faithful `sin` program of `Mathri.Sin.F32.P0.CW` as a MathriIR term, its parameters, and its correctness
theorem in the form an instance discharges: one `Bool` of rational checks (`decide +kernel`),
Mathlib's bounds on π, two residual identities, and four inequalities for `interval`.
-/
import Mathri.Sin.F32.P0.CW
import Mathri.Sin.F32.CWFn

namespace Mathri.Sin

open Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats

/-- The kernel on `hi`, `lo` and the quadrant word `q` (variables 2, 1, 0):

    z = hi·hi
    s = hi + fma(hi·z, P(z), fma(MH·lo, z, lo))
    c = (H = fma(z, MH, 1); H + fma(z·z, Q(z), fma(-hi, lo, fma(z, MH, 1 - H))))
    y = (q & 1) < 1 ? s : c
    ofBits(bits(y) ^ ((q >> 1) << 31))

Both arms are computed and `y` chooses between two names, which the C printer writes as `?:`: the
compiler then selects rather than branches on a quadrant bit, which is random.
-/
def sinQKIR {Γ : List Ty} (wMH wONE sc : Nat) (scs : List Nat) (cc : Nat) (ccs : List Nat) :
    Exp (.u32 :: .f32 :: .f32 :: Γ) .f32 :=
  .let_ (.mul (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero))))
  (.let_ (.add (.var (.succ (.succ (.succ .zero)))) (.fma (.mul (.var (.succ (.succ (.succ .zero)))) (.var .zero)) (hornerIR sc scs)
      (.fma (.mul (.f32 wMH) (.var (.succ (.succ .zero)))) (.var .zero) (.var (.succ (.succ .zero))))))
  (.let_ (.let_ (.fma (.var (.succ .zero)) (.f32 wMH) (.f32 wONE))
      (.add (.var .zero) (.fma (.mul (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero)))) (.let_ (.var (.succ (.succ .zero))) (hornerIR cc ccs))
        (.fma (.neg (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ (.succ (.succ .zero))))) (.fma (.var (.succ (.succ .zero))) (.f32 wMH) (.sub (.f32 wONE) (.var .zero)))))))
  (.let_ (.ite (.ult (.and (.var (.succ (.succ (.succ .zero)))) (.word 1#32)) (.word 1#32)) (.var (.succ .zero)) (.var .zero))
    (.ofBits (.xor (.bits (.var .zero)) (.shl (.shr (.var (.succ (.succ (.succ (.succ .zero))))) 1) 31))))))

theorem sinQKIR_eval {Γ : List Ty} (pool : Nat → Binary32) (wMH wONE sc : Nat) (scs : List Nat)
    (cc : Nat) (ccs : List Nat) (q : BitVec 32) (lo hi : Binary32) (ρ : Env Γ) :
    (sinQKIR wMH wONE sc scs cc ccs).evalP pool (.cons q (.cons lo (.cons hi ρ))) =
      sinQK (pool wMH) (pool wONE) (pool sc) (scs.map pool) (pool cc) (ccs.map pool) hi lo q := by
  simp only [sinQKIR, Exp.evalP, Env.get, hornerIR_eval, sinQK, flipBy, sinLoF, cosLoH, cosLoT]

/-- The program, on the input `x` (variable 0):

    if |x| < T then x else
      t = fma(x, IP, SH); j = t - SH; r1 = fma(j, NP1, x); ph = j·P2
      m = fma(j, P3, fma(j, P2, -ph)); hi = r1 - ph; lo = ((r1 - hi) - ph) - m
      the kernel (`sinQKIR`) on hi, lo and bits(t)
-/
def sinQIR (wT wIP wSH wP1 wP2 wP3 wMH wONE sc : Nat) (scs : List Nat) (cc : Nat)
    (ccs : List Nat) : Exp [.f32] .f32 :=
  .ite (.lt (.abs (.var .zero)) (.f32 wT)) (.var .zero)
    (.let_ (.fma (.var .zero) (.f32 wIP) (.f32 wSH))
    (.let_ (.sub (.var .zero) (.f32 wSH))
    (.let_ (.fma (.var .zero) (.f32 wP1) (.var (.succ (.succ .zero))))
    (.let_ (.mul (.var (.succ .zero)) (.f32 wP2))
    (.let_ (.fma (.var (.succ (.succ .zero))) (.f32 wP3) (.fma (.var (.succ (.succ .zero))) (.f32 wP2) (.neg (.var .zero))))
    (.let_ (.sub (.var (.succ (.succ .zero))) (.var (.succ .zero)))
    (.let_ (.sub (.sub (.sub (.var (.succ (.succ (.succ .zero)))) (.var .zero)) (.var (.succ (.succ .zero)))) (.var (.succ .zero)))
    (.let_ (.bits (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (sinQKIR wMH wONE sc scs cc ccs)))))))))

theorem sinQIR_eval (pool : Nat → Binary32) (wT wIP wSH wP1 wP2 wP3 wMH wONE sc : Nat)
    (scs : List Nat) (cc : Nat) (ccs : List Nat) (x : Binary32) :
    (sinQIR wT wIP wSH wP1 wP2 wP3 wMH wONE sc scs cc ccs).evalP pool (.cons x .nil) =
      sinQF (pool wT) (pool wIP) (pool wSH) (pool wP1) (pool wP2) (pool wP3) (pool wMH)
        (pool wONE) (pool sc) (scs.map pool) (pool cc) (ccs.map pool) x := by
  simp only [sinQIR, Exp.evalP, Env.get, sinQKIR_eval, sinQF, redQ]

/-! ## Parameters and rational checks -/

def redMQ (K p2 p3 : ℚ) : ℚ := (1 + uQ) * (K * |p3| + uQ * K * |p2| + ηQ) + ηQ
def redA0Q (K p2 p3 τ : ℚ) : ℚ :=
  K * τ + uQ * (K * |p3| + uQ * K * |p2| + ηQ) + ηQ + uQ * (2 * ηQ + redMQ K p2 p3) + ηQ
def redL0Q (K p2 p3 : ℚ) : ℚ := (1 + uQ) * (2 * ηQ + redMQ K p2 p3) + ηQ
def cAQ : ℚ := uQ ^ 2 * (1 + 2 * uQ)
def cLQ : ℚ := uQ * (1 + 2 * uQ) * (1 + uQ)

theorem redA0Q_cast (K p2 p3 τ : ℚ) :
    ((redA0Q K p2 p3 τ : ℚ) : ℝ) = redA0 (K : ℝ) (p2 : ℝ) (p3 : ℝ) (τ : ℝ) := by
  unfold redA0Q redA0 redMQ redM; push_cast [uQ_cast, ηQ_cast]; ring
theorem redL0Q_cast (K p2 p3 : ℚ) :
    ((redL0Q K p2 p3 : ℚ) : ℝ) = redL0 (K : ℝ) (p2 : ℝ) (p3 : ℝ) := by
  unfold redL0Q redL0 redMQ redM; push_cast [uQ_cast, ηQ_cast]; ring
theorem cAQ_cast : ((cAQ : ℚ) : ℝ) = u ^ 2 * (1 + 2 * u) := by
  unfold cAQ; push_cast [uQ_cast]; ring
theorem cLQ_cast : ((cLQ : ℚ) : ℝ) = u * (1 + 2 * u) * (1 + u) := by
  unfold cLQ; push_cast [uQ_cast]; ring

/-- Everything an instance fixes. Names follow `sinQ_spec`; `wP1` decodes to `-p1`, `wP2` and
`wP3` to `p2` and `p3`; the kernels are `sc :: scs` (sine tail) and `cc :: ccs` (cosine). -/
structure QParams where
  wT : Nat
  wIP : Nat
  wSH : Nat
  wP1 : Nat
  wP2 : Nat
  wP3 : Nat
  wMH : Nat
  wONE : Nat
  tT : ℚ
  ip : ℚ
  p1 : ℚ
  p2 : ℚ
  p3 : ℚ
  m1 : ℤ
  m2 : ℤ
  e2 : ℤ
  M : ℚ
  Kmax : ℕ
  Emin : ℤ
  rows : List (ℤ × ℤ × ℤ × ℤ × ℤ)
  lo : ℚ
  hi : ℚ
  δ : ℚ
  B0 : ℚ
  τ : ℚ
  h0 : ℚ
  lam : ℚ
  mu : ℚ
  Bh : ℚ
  lm : ℚ
  h1 : ℚ
  tays : ℚ
  tayc : ℚ
  sc : Nat
  scs : List Nat
  qsc : ℚ
  qscs : List ℚ
  Ns : ℕ
  cc : Nat
  ccs : List Nat
  qcc : ℚ
  qccs : List ℚ
  Nc : ℕ

/-- The coefficient checks of one kernel. -/
def coeffsOK (c : Nat) (cs : List Nat) (qc : ℚ) (qcs : List ℚ) : Bool :=
  decodes c qc && decide (cs.length = qcs.length) && (cs.zip qcs).all (fun wq => decodes wq.1 wq.2) &&
  decide (|qc| ≤ 1) && qcs.all (fun q => decide (|q| ≤ 1)) && decide (qcs.length ≤ 18)

def QParams.ok (P : QParams) : Bool :=
  decodes P.wT P.tT && decodes P.wIP P.ip && decodes P.wSH 12582912 &&
  decodes P.wP1 (-P.p1) && decodes P.wP2 P.p2 && decodes P.wP3 P.p3 &&
  decodes P.wMH (-1 / 2) && decodes P.wONE 1 &&
  decide (P.p1 = P.m1 * pow2Q (-23)) && decide (P.p2 = P.m2 * pow2Q P.e2) &&
  decide (|P.m2| < 2 ^ 24) && decide (-149 ≤ P.e2) &&
  decide (P.rows.map (·.1) = (List.range P.rows.length).map (fun i : ℕ => P.Emin + (i : ℤ))) &&
  P.rows.all (binadeOK P.lo P.hi P.δ) && decide (pow2Q P.Emin + P.δ ≤ P.lo) &&
  decide (P.M < pow2Q (P.Emin + P.rows.length)) &&
  decide (P.M * |P.ip| ≤ 2097152) && decide (|P.ip| ≤ 1) &&
  decide (P.M * |P.ip| + 1 / 2 ≤ P.Kmax) && decide ((P.Kmax : ℚ) < 2 ^ 24) && decide (0 < P.lo) &&
  decide (P.hi / 2 * (1 / 2 + P.M * absDist (2 / P.hi) (2 / P.lo) P.ip) ≤ P.B0) &&
  decide (P.B0 + P.Kmax * absDist (P.lo / 2) (P.hi / 2) P.p1 + 2 * P.Kmax * |P.p2| + 1 / 16 < 1) &&
  decide (1 / 2 ^ 100 ≤ |P.p2|) && decide (P.Kmax * |P.p3| ≤ 1) &&
  decide (absDist (P.lo / 2) (P.hi / 2) (P.p1 + P.p2 + P.p3) ≤ P.τ) &&
  decide (0 < P.h0) && decide (ηQ ≤ P.h0) && decide (P.h0 ≤ P.tT) &&
  decide (P.h0 * (1 + cAQ + cLQ) + redA0Q P.Kmax P.p2 P.p3 P.τ + redL0Q P.Kmax P.p2 P.p3 ≤ P.δ) &&
  decide (redL0Q P.Kmax P.p2 P.p3 + cLQ * P.h0 ≤ P.lam * P.h0) && decide (cLQ ≤ P.lam) &&
  decide (P.lam ≤ 1) &&
  decide (redA0Q P.Kmax P.p2 P.p3 P.τ + cAQ * P.h0 ≤ P.mu * P.h0) && decide (cAQ ≤ P.mu) &&
  decide (P.B0 + redA0Q P.Kmax P.p2 P.p3 P.τ + redL0Q P.Kmax P.p2 P.p3 ≤
    P.Bh * (1 - cAQ - cLQ)) &&
  decide (P.Bh ≤ 7 / 8) && decide (P.B0 ≤ 1) &&
  decide (redL0Q P.Kmax P.p2 P.p3 + cLQ * P.Bh ≤ P.lm) && decide (P.lm ≤ 1) &&
  decide (P.Bh ^ (2 * P.Ns + 2) / ((2 * P.Ns + 3).factorial : ℚ) ≤ P.tays) &&
  decide (P.Bh ^ (2 * P.Nc + 4) / ((2 * P.Nc + 4).factorial : ℚ) ≤ P.tayc) &&
  decide (P.tT ^ 2 ≤ 42) && decide (P.tT ^ 2 / 6 ≤ pow2Q (-24) * (1 - P.tT ^ 2 / 6)) &&
  coeffsOK P.sc P.scs P.qsc P.qscs && coeffsOK P.cc P.ccs P.qcc P.qccs

/-- The function an instance names. -/
def sinQFn (P : QParams) (name : String) : Fn1 :=
  ⟨name, sinQIR P.wT P.wIP P.wSH P.wP1 P.wP2 P.wP3 P.wMH P.wONE P.sc P.scs P.cc P.ccs⟩

theorem of_coeffsOK {c : Nat} {cs : List Nat} {qc : ℚ} {qcs : List ℚ}
    (h : coeffsOK c cs qc qcs = true) :
    Fin32 (ExecFloat.Binary.ofNatBits c : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits c : Binary32) = qc ∧
      (∀ d ∈ cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)), Fin32 d) ∧
      (cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))).map val = qcs.map (↑) ∧
      |(qc : ℝ)| ≤ 1 ∧ (∀ d ∈ qcs.map (fun q : ℚ => (q : ℝ)), |d| ≤ 1) ∧ cs.length ≤ 18 := by
  simp only [coeffsOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hc, hlen⟩, hcs⟩, hc1⟩, hcs1⟩, hl⟩ := h
  obtain ⟨hcf, hcv⟩ := of_decodes hc
  obtain ⟨hcsf, hcsv⟩ := of_decodes_list hlen hcs
  refine ⟨hcf, hcv, hcsf, hcsv, by exact_mod_cast hc1, ?_, by omega⟩
  intro d hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
  have := List.all_eq_true.1 hcs1 q hq
  simp only [decide_eq_true_eq] at this
  exact_mod_cast this

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem sinQIR_spec (P : QParams) (name : String) (hP : P.ok = true)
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
    SinSpec (sinQFn P name).run P.M 0 := by
  simp only [QParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP
  obtain ⟨hdT, hdIP, hdSH, hdP1, hdP2, hdP3, hdMH, hdONE, hm1, hm2, hm2', he2, hcover, hrows,
    hsmall, hMbin, hMip, hip1, hKmax, hK24, hlo0, hB0, hB1, hp2, hp3, hτ, hh0, hη0, hh0T, hh0δ,
    hlam, hlamc, hlam1, hmu, hmuc, hBh, hBh1, hB01, hlm, hlm1, htays, htayc, htT42, htiny,
    hsk, hck⟩ := hP
  obtain ⟨hTf, hTv⟩ := of_decodes hdT
  obtain ⟨hIPf, hIPv⟩ := of_decodes hdIP
  obtain ⟨hSHf, hSHv⟩ := of_decodes hdSH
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
      Fin32 (f x) ∧ |val (f x) - Real.sin (val x)| ≤ ulp (Real.sin (val x))) →
      SinSpec f P.M 0 from fun f h x hx hM => by simpa using h x hx hM)
  intro x hx hM
  have e := sinQIR_eval (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) P.wT P.wIP P.wSH
    P.wP1 P.wP2 P.wP3 P.wMH P.wONE P.sc P.scs P.cc P.ccs x
  have e' : (sinQFn P name).run x = _ := e
  rw [e']
  refine sinQ_spec (tT := P.tT) (ip := P.ip) (p1 := P.p1) (p2 := P.p2) (p3 := P.p3) (M := P.M)
    (B0 := P.B0) (τ := P.τ) (δ := P.δ) (h0 := P.h0) (lam := P.lam) (lm := P.lm) (mu := P.mu)
    (Bh := P.Bh) (h1 := P.h1) (tays := P.tays) (tayc := P.tayc) (m1 := P.m1) (m2 := P.m2)
    (e2 := P.e2) (Kmax := (P.Kmax : ℝ)) (Ns := P.Ns) (Nc := P.Nc)
    hTf hIPf hSHf hP1f hP2f hP3f hMHf hONEf hTv hIPv (by rw [hSHv]; norm_num)
    (by rw [hP1v]; push_cast; ring) hP2v hP3v (by rw [hMHv]; norm_num) (by rw [hONEv]; norm_num)
    (by rw [← pow2Q_cast]; exact_mod_cast hm1) (by rw [← pow2Q_cast]; exact_mod_cast hm2)
    hm2' he2 (by exact_mod_cast hMip) (by exact_mod_cast hip1)
    (by have h := cq hKmax; push_cast at h ⊢; linarith) (by exact_mod_cast hK24) ?_ ?_
    (by have h := cq hp2; push_cast at h ⊢; exact h) (by exact_mod_cast hp3)
    (hp123.trans (cq hτ)) hscf hscsf (by rw [hscv]; exact hsc1) (by rw [← hscsv] at hscs1; simpa using hscs1)
    (by simpa using hslen) hccf hccsf (by rw [hccv]; exact hcc1)
    (by rw [← hccsv] at hccs1; simpa using hccs1) (by simpa using hclen)
    (fun y hy hyM m hm0 => dist_of_binades hlo hhi P.Emin P.rows hcover hrows hsmall
      (onGrid_val hy) (lt_of_le_of_lt hyM (by
        have : ((P.M : ℚ) : ℝ) < ((pow2Q (P.Emin + P.rows.length) : ℚ) : ℝ) := by
          exact_mod_cast hMbin
        rwa [pow2Q_cast] at this)) m hm0)
    (by exact_mod_cast hh0) (by rw [← ηQ_cast]; exact_mod_cast hη0) (by exact_mod_cast hh0T)
    ?_ ?_ ?_ (by exact_mod_cast hlam1) ?_ ?_ ?_ (by have h := cq hBh1; push_cast at h; exact h) (by exact_mod_cast hB01)
    ?_ (by exact_mod_cast hlm1) (by exact_mod_cast htays) (by exact_mod_cast htayc) ?_ ?_ habs2 ?_ ?_
    x hx hM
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
  · -- `htiny`
    intro t ht
    have h42 : (P.tT : ℝ) ^ 2 ≤ 42 := by exact_mod_cast htT42
    have h1 := sinL_ge (t := t) (by linarith [ht.2])
    have h2 : (P.tT : ℝ) ^ 2 / 6 ≤ ((pow2Q (-24) : ℚ) : ℝ) * (1 - (P.tT : ℝ) ^ 2 / 6) := by
      exact_mod_cast htiny
    rw [pow2Q_cast] at h2
    have h3 : (0 : ℝ) ≤ 2 ^ (-24 : ℤ) := by positivity
    calc (P.tT : ℝ) ^ 2 / 6 ≤ 2 ^ (-24 : ℤ) * (1 - (P.tT : ℝ) ^ 2 / 6) := h2
      _ ≤ 2 ^ (-24 : ℤ) * sinL t := by
          apply mul_le_mul_of_nonneg_left _ h3; linarith [ht.2]

end Mathri.Sin
