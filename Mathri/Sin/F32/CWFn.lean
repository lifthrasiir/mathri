/-
The `sin` program of `Mathri.Sin.F32.CW` with the odd polynomial kernel, as a MathriIR term, and its
correctness theorem in the form an instance discharges: one `Bool` of rational checks
(`decide +kernel`), Mathlib's bounds on π, and three inequalities in `S = r²` or `t = x²` for
`interval`.
-/
module

public import Mathri.Sin.F32.CW
public import Mathri.Sin.Spec
public import Mathri.F32.PiDist
public import Mathri.Sin.OddPolyApprox
public import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Sin

open Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The program, on the input `x` (variable 0):

    if |x| < T then x else
      let t  = fma(x, IP, SH)
      let kf = t - SH
      let r  = fma(kf, NP3, fma(kf, NP2, fma(kf, NP1, x)))
      let y  = K(r)
      ofBits(bits(y) ^ (bits(t) << 31))
-/
def sinCWIR (wT wIP wSH wP1 wP2 wP3 c : Nat) (cs : List Nat) : Exp [.f32] .f32 :=
  .note (.rem "Tiny |x|: sin x rounds to x.") <|
  .ite (.lt (.abs (v# 0)) (.f32 wT)) (.flag .underflow (v# 0) (v# 0))
    (.note (.rem "\nReduction: kf = x/pi rounded to an integer; t = kf + shifter holds it.") <|
    .let_ "t" (.fma (v# 0) (.f32 wIP) (.f32 wSH))
    (.let_ "kf" (.sub (v# 0) (.f32 wSH))
    (.note (.rem "r = x - kf*pi, pi split in three floats (Cody-Waite).") <|
    .let_ "r" (.fma (v# 0) (.f32 wP3)
              (.fma (v# 0) (.f32 wP2)
                (.fma (v# 0) (.f32 wP1) (v# 2))))
    (.note (.rem "\nsin x = (-1)^kf * sin r: flip the sign by the low bit of t.") <|
    .let_ "y" (oddPolyIR c cs)
      (.ofBits (.xor (.bits (v# 0)) (.shl (.bits (v# 3)) 31)))))))

theorem sinCWIR_eval (pool : Nat → Binary32) (wT wIP wSH wP1 wP2 wP3 c : Nat) (cs : List Nat)
    (x : Binary32) :
    (sinCWIR wT wIP wSH wP1 wP2 wP3 c cs).evalP pool (.cons x .nil) =
      sinCWF (pool wT) (pool wIP) (pool wSH) (pool wP1) (pool wP2) (pool wP3)
        (oddPolyF (pool c) (cs.map pool)) x := by
  simp only [sinCWIR, Exp.evalP, Env.get, oddPolyIR_eval, sinCWF, flipSign]

/-! ## Rational checks -/

/-- A bound on `|a - c|` for `a ∈ (lo, hi)`. -/
def absDist (lo hi c : ℚ) : ℚ := max (hi - c) (c - lo)

theorem abs_sub_le_absDist {a : ℝ} {lo hi : ℚ} (c : ℚ) (h1 : (lo : ℝ) < a) (h2 : a < hi) :
    |a - c| ≤ (absDist lo hi c : ℝ) := by
  unfold absDist
  push_cast
  rw [abs_le]
  constructor
  · have := le_max_right ((hi : ℝ) - c) (c - lo); linarith
  · have := le_max_left ((hi : ℝ) - c) (c - lo); linarith

def uQ : ℚ := 1 / 16777216
def ηQ : ℚ := 1 / 1427247692705959881058285969449495136382746624

theorem uQ_cast : ((uQ : ℚ) : ℝ) = u := by rw [u_eq]; unfold uQ; push_cast; rfl
theorem ηQ_cast : ((ηQ : ℚ) : ℝ) = η := by rw [η_eq]; unfold ηQ; push_cast; rfl

/-- Everything an instance fixes: constant words and values, the domain, the distance table and
the error budget. Names follow `sinCW_spec`. -/
structure CWParams where
  wT : Nat
  wIP : Nat
  wSH : Nat
  wP1 : Nat
  wP2 : Nat
  wP3 : Nat
  tT : ℚ
  ip : ℚ
  p1 : ℚ
  p2 : ℚ
  p3 : ℚ
  m1 : ℤ
  M : ℚ
  Kmax : ℕ
  /-- Binade rows for `dist_of_binades`: the first binade, then `(E, p₁, q₁, p₂, q₂)` per binade. -/
  Emin : ℤ
  rows : List (ℤ × ℤ × ℤ × ℤ × ℤ)
  lo : ℚ
  hi : ℚ
  δ : ℚ
  τ2 : ℚ
  τ : ℚ
  εred : ℚ
  B0 : ℚ
  B : ℚ
  rlo : ℚ
  εk : ℚ
  p : ℤ

/-- The kernel: coefficient words and values, the Taylor order, the residual polynomial
`q(t) = (P(x) - T(x))/x` in `t = x²`, and a bound on the Taylor remainder. -/
structure KParams where
  c : Nat
  cs : List Nat
  qc : ℚ
  qcs : List ℚ
  N : ℕ
  q : List ℚ
  tay : ℚ

/-- The residual polynomial of a kernel, as an instance writes it. -/
noncomputable def KParams.resid (K : KParams) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K.q.length, (K.q.getD k 0 : ℝ) * t ^ k

/-- `sinL (B0²)`, the least value of `sinL` on `[0, B0²]` (`sinL` decreases). -/
def lminQ (B0 : ℚ) : ℚ := 1 - B0 ^ 2 / 6 + (B0 ^ 2) ^ 2 / 120 - (B0 ^ 2) ^ 3 / 5040

def CWParams.ok (P : CWParams) : Bool :=
  decodes P.wT P.tT && decodes P.wIP P.ip && decodes P.wSH 12582912 &&
  decodes P.wP1 (-P.p1) && decodes P.wP2 (-P.p2) && decodes P.wP3 (-P.p3) &&
  decide (P.p1 = P.m1 * pow2Q (-22)) &&
  decide (P.rows.map (·.1) = (List.range P.rows.length).map (fun i : ℕ => P.Emin + (i : ℤ))) &&
  P.rows.all (binadeOK P.lo P.hi P.δ) && decide (pow2Q P.Emin + P.δ ≤ P.lo) &&
  decide (P.M < pow2Q (P.Emin + P.rows.length)) &&
  decide (P.M * |P.ip| ≤ 2097152) && decide (|P.ip| ≤ 1 / 2) &&
  decide (P.M * |P.ip| + 1 / 2 ≤ P.Kmax) && decide (0 < P.lo) &&
  decide (P.hi * (1 / 2 + P.M * absDist (1 / P.hi) (1 / P.lo) P.ip) ≤ P.B0) &&
  decide (P.B0 + P.Kmax * absDist P.lo P.hi P.p1 < 2) &&
  decide (absDist P.lo P.hi (P.p1 + P.p2) ≤ P.τ2) && decide (P.Kmax * P.τ2 ≤ 1) &&
  decide (absDist P.lo P.hi (P.p1 + P.p2 + P.p3) ≤ P.τ) && decide (P.Kmax * P.τ ≤ 1) &&
  decide (0 < P.δ) && decide (P.δ ≤ P.tT) &&
  decide (uQ * (2 + uQ) + ((1 + uQ) * (uQ * P.Kmax * P.τ2 + P.Kmax * P.τ + ηQ) + ηQ) / P.δ ≤
    P.εred) &&
  decide (P.rlo ≤ P.δ * (1 - P.εred)) && decide (0 < P.rlo) &&
  decide (P.B0 * (1 + P.εred) ≤ P.B) && decide (P.B ≤ 4) && decide (P.B ^ 2 ≤ 16) &&
  decide (P.B0 ^ 2 ≤ 42) && decide (0 < lminQ P.B0) && decide (0 ≤ P.εk) &&
  decide (P.εk + (1 + P.εk) * P.εred / lminQ P.B0 ≤ pow2Q (P.p - 24)) &&
  decide (P.tT ^ 2 ≤ 42) &&
  decide (P.tT ^ 2 / 6 ≤ pow2Q (P.p - 24) * (1 - P.tT ^ 2 / 6))

/-- The kernel's checks for the input bound `B`. -/
def KParams.okB (K : KParams) (B : ℚ) : Bool :=
  decodes K.c K.qc && decide (K.cs.length = K.qcs.length) &&
  (K.cs.zip K.qcs).all (fun wq => decodes wq.1 wq.2) &&
  decide (B ^ (2 * K.N + 2) / ((2 * K.N + 3).factorial : ℚ) ≤ K.tay) &&
  decide (|K.qc| ≤ 1) && K.qcs.all (fun q => decide (|q| ≤ 1)) && decide (K.qcs.length ≤ 18)

def KParams.ok (K : KParams) (P : CWParams) : Bool := K.okB P.B

theorem sinL_ge {t : ℝ} (h1 : t ≤ 42) : 1 - t / 6 ≤ sinL t := by
  unfold sinL
  nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 42 - t)]

/-- `sinL` decreases on all of `ℝ` (its derivative has no real root). -/
theorem sinL_anti {s t : ℝ} (h : s ≤ t) : sinL t ≤ sinL s := by
  unfold sinL
  have e : (1 - s / 6 + s ^ 2 / 120 - s ^ 3 / 5040) - (1 - t / 6 + t ^ 2 / 120 - t ^ 3 / 5040) =
      (t - s) * (1 / 6 - (s + t) / 120 + (s ^ 2 + s * t + t ^ 2) / 5040) := by ring
  have hg : 0 < 1 / 6 - (s + t) / 120 + (s ^ 2 + s * t + t ^ 2) / 5040 := by
    nlinarith [sq_nonneg (s + t - 28), sq_nonneg (s - t)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) hg.le]

/-- The function an instance names. -/
def sinCWFn (P : CWParams) (K : KParams) (name : String) : Fn1 :=
  ⟨name, sinCWIR P.wT P.wIP P.wSH P.wP1 P.wP2 P.wP3 K.c K.cs⟩

/-- The kernel's relative error on `[rlo, B]`, from its checks. -/
theorem kernel_of_okB (K : KParams) (rlo B εk : ℚ) (hK : K.okB B = true) (hrlo0 : 0 < rlo)
    (hB4 : B ≤ 4) (hB16 : B ^ 2 ≤ 16) (hεk : 0 ≤ εk)
    (hq : ∀ t : ℝ, oddResid K.qc (K.qcs.map (↑)) K.N t = K.resid t)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) ((B : ℝ) ^ 2),
      kA K.qc (K.qcs.map (↑)) S + kB K.qc (K.qcs.map (↑)) S / rlo + (|K.resid S| + K.tay) ≤
        εk * sinL S) :
    ∀ r : Binary32, Fin32 r → (rlo : ℝ) ≤ |val r| → |val r| ≤ B →
      Fin32 (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
          (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) r) ∧
        |val (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
          (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) r) - Real.sin (val r)| ≤
          εk * |Real.sin (val r)| := by
  simp only [KParams.okB, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hK
  obtain ⟨hdc, hlen, hdcs, hεa, hqc1, hqcs1, hqlen⟩ := hK
  obtain ⟨hcf, hcv⟩ := of_decodes hdc
  obtain ⟨hcsf, hcsv⟩ := of_decodes_list hlen hdcs
  have hBr4 : (B : ℝ) ≤ 4 := by exact_mod_cast hB4
  have hrlo0r : (0 : ℝ) < rlo := by exact_mod_cast hrlo0
  have hεkr : (0 : ℝ) ≤ εk := by exact_mod_cast hεk
  have htay : (B : ℝ) ^ (2 * K.N + 2) / ((2 * K.N + 3).factorial : ℝ) ≤ K.tay := by
    exact_mod_cast hεa
  have hsafe : ∀ S ∈ Set.Icc (0 : ℝ) ((B : ℝ) ^ 2), kSafe K.qc (K.qcs.map (↑)) S := by
    intro S hS
    refine kSafe_of_small (by exact_mod_cast hqc1) ?_ (by simpa using hqlen) hS.1
      (hS.2.trans (by exact_mod_cast hB16))
    intro d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
    have := List.all_eq_true.1 hqcs1 q hq
    simp only [decide_eq_true_eq] at this
    exact_mod_cast this
  have hKr := oddPoly_rel (ExecFloat.Binary.ofNatBits K.c)
    (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) hcf hcsf hBr4 hrlo0r hεkr
    (εa := fun S => |K.resid S| + K.tay)
    (by
      rw [hcv, hcsv]
      intro x hx
      refine (oddPoly_approx _ _ K.N x hx).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg x))
      rw [hq]
      exact add_le_add (le_refl _) htay)
    (by rw [hcv, hcsv]; exact hsafe) (by rw [hcv, hcsv]; exact hnum)
  exact hKr

/-- The kernel's relative error on `[rlo, B]`, from the instance checks. -/
theorem kernel_of_ok (P : CWParams) (K : KParams) (hP : P.ok = true) (hK : K.ok P = true)
    (hq : ∀ t : ℝ, oddResid K.qc (K.qcs.map (↑)) K.N t = K.resid t)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) ((P.B : ℝ) ^ 2),
      kA K.qc (K.qcs.map (↑)) S + kB K.qc (K.qcs.map (↑)) S / P.rlo + (|K.resid S| + K.tay) ≤
        P.εk * sinL S) :
    ∀ r : Binary32, Fin32 r → (P.rlo : ℝ) ≤ |val r| → |val r| ≤ P.B →
      Fin32 (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
          (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) r) ∧
        |val (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
          (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) r) - Real.sin (val r)| ≤
          P.εk * |Real.sin (val r)| := by
  simp only [CWParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrlo0, -, hB4,
    hB16, -, -, hεk, -⟩ := hP
  exact kernel_of_okB K P.rlo P.B P.εk hK hrlo0 hB4 hB16 hεk hq hnum

set_option maxHeartbeats 1000000 in
theorem sinCWG_ok_spec (P : CWParams) {Kf : Binary32 → Binary32} {tf : Binary32 → Binary32}
    {st : Binary32 → Binary32 → Binary32 → Binary32} {κ : ℝ}
    (hP : P.ok = true) (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hKr : ∀ r : Binary32, Fin32 r → (P.rlo : ℝ) ≤ |val r| → |val r| ≤ P.B →
      Fin32 (Kf r) ∧ |val (Kf r) - Real.sin (val r)| ≤ P.εk * |Real.sin (val r)|)
    (hκ : 0 ≤ κ) (hip2κ : |(P.ip : ℝ)| ≤ 1 / 2 - κ) (hκ2 : κ < 1 / 2)
    (htf : ∀ x : Binary32, Fin32 x → |val x| ≤ P.M → Fin32 (tf x) ∧ ∃ n : ℤ, val (tf x) = n ∧
      |(n : ℝ) - (val x * P.ip + 12582912)| ≤ 1 / 2 + κ ∧ 8388608 ≤ n ∧ n < 16777216)
    (hst : ∀ (k : ℤ) (kf b c : Binary32), val kf = k → |k| ≤ (P.Kmax : ℤ) →
      (b = ExecFloat.Binary.ofNatBits P.wP1 ∨ b = ExecFloat.Binary.ofNatBits P.wP2 ∨
        b = ExecFloat.Binary.ofNatBits P.wP3) → Fin32 kf → Fin32 b → Fin32 c →
      |val kf * val b + val c| ≤ 2 ^ (127 : ℤ) →
      Fin32 (st kf b c) ∧ val (st kf b c) = Model.roundAt fmt (val kf * val b + val c))
    (hKmaxκ : (P.M : ℝ) * |(P.ip : ℝ)| + (1 / 2 + κ) ≤ ((P.Kmax : ℕ) : ℝ))
    (hB0κ : Real.pi * (1 / 2 + κ + (P.M : ℝ) * |1 / Real.pi - (P.ip : ℝ)|) ≤ P.B0)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ P.M) :
    Fin32 (sinCWG tf st (ExecFloat.Binary.ofNatBits P.wT) (ExecFloat.Binary.ofNatBits P.wSH)
        (ExecFloat.Binary.ofNatBits P.wP1) (ExecFloat.Binary.ofNatBits P.wP2)
        (ExecFloat.Binary.ofNatBits P.wP3) Kf x) ∧
      |val (sinCWG tf st (ExecFloat.Binary.ofNatBits P.wT) (ExecFloat.Binary.ofNatBits P.wSH)
        (ExecFloat.Binary.ofNatBits P.wP1) (ExecFloat.Binary.ofNatBits P.wP2)
        (ExecFloat.Binary.ofNatBits P.wP3) Kf x) - Real.sin (val x)| ≤
        ((pow2Q (P.p - 24) : ℚ) : ℝ) * |Real.sin (val x)| := by
  simp only [CWParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP
  obtain ⟨hdT, -, hdSH, hdP1, hdP2, hdP3, hm1, hcover, hrows, hsmall, hMbin, -, -, -, hlo0, -,
    h2, hτ2, hKτ2, hτ, hKτ, hδ, hδT, hεred, hrlo, hrlo0, hB, hB4, hB16, hB042, hL0, hεk, hmain,
    htT42, htiny⟩ := hP
  obtain ⟨hTf, hTv⟩ := of_decodes hdT
  obtain ⟨hSHf, hSHv⟩ := of_decodes hdSH
  obtain ⟨hP1f, hP1v⟩ := of_decodes hdP1
  obtain ⟨hP2f, hP2v⟩ := of_decodes hdP2
  obtain ⟨hP3f, hP3v⟩ := of_decodes hdP3
  -- real forms of the rational checks
  have hπ0 : (0 : ℝ) < P.lo := by exact_mod_cast hlo0
  have hipπ : |1 / Real.pi - (P.ip : ℝ)| ≤ (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ) := by
    apply abs_sub_le_absDist
    · push_cast; exact one_div_lt_one_div_of_lt (by linarith) hhi
    · push_cast; exact one_div_lt_one_div_of_lt hπ0 hlo
  have hp1π := abs_sub_le_absDist P.p1 hlo hhi
  have hp2π := abs_sub_le_absDist (P.p1 + P.p2) hlo hhi
  have hp3π := abs_sub_le_absDist (P.p1 + P.p2 + P.p3) hlo hhi
  push_cast at hp2π hp3π
  have hεkr : (0 : ℝ) ≤ P.εk := by exact_mod_cast hεk
  -- the program
  have hM0 : (0 : ℝ) ≤ P.M := (abs_nonneg _).trans hM
  have hK0 : (0 : ℝ) ≤ ((P.Kmax : ℤ) : ℝ) := by positivity
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have hp1r : |Real.pi - (P.p1 : ℝ)| ≤ (absDist P.lo P.hi P.p1 : ℝ) := hp1π
  refine sinCWG_spec (T := ExecFloat.Binary.ofNatBits P.wT)
    (SH := ExecFloat.Binary.ofNatBits P.wSH) (NP1 := ExecFloat.Binary.ofNatBits P.wP1)
    (NP2 := ExecFloat.Binary.ofNatBits P.wP2) (NP3 := ExecFloat.Binary.ofNatBits P.wP3)
    (K := Kf) (κ := κ)
    (ε := ((pow2Q (P.p - 24) : ℚ) : ℝ)) (tT := P.tT) (ip := P.ip) (p1 := P.p1) (p2 := P.p2)
    (p3 := P.p3) (M := P.M) (B0 := P.B0) (B := P.B) (rlo := P.rlo) (δ := P.δ) (τ2 := P.τ2)
    (τ := P.τ) (εk := P.εk) (εred := P.εred)
    (m1 := P.m1) (Kmax := P.Kmax) (Lmin := (lminQ P.B0 : ℝ))
    hTf hSHf hP1f hP2f hP3f hTv
    (by rw [hSHv]; norm_num) hκ htf (fun k kf b c h1 h2 h3 => hst k kf b c h1 h2 h3)
    (by rw [hP1v]; push_cast; ring) (by rw [hP2v]; push_cast; ring)
    (by rw [hP3v]; push_cast; ring)
    (by rw [← pow2Q_cast]; exact_mod_cast hm1)
    hKr
    (fun y hy hyM k hk0 _ => dist_of_binades hlo hhi P.Emin P.rows hcover hrows hsmall
      (onGrid_val hy) (lt_of_le_of_lt hyM (by
        have : ((P.M : ℚ) : ℝ) < ((pow2Q (P.Emin + P.rows.length) : ℚ) : ℝ) := by
          exact_mod_cast hMbin
        rwa [pow2Q_cast] at this)) k hk0)
    hip2κ hκ2 hKmaxκ hB0κ
    ?_ ?_ (by push_cast; exact_mod_cast hKτ2) ?_ (by push_cast; exact_mod_cast hKτ)
    (by exact_mod_cast hδ) (by exact_mod_cast hδT) ?_
    (by exact_mod_cast hrlo) (by exact_mod_cast hB) ?_ (by exact_mod_cast hL0) hεkr
    (by exact_mod_cast hmain) ?_ x hx hM
  · -- `h2`
    have h2r : (P.B0 : ℝ) + ((P.Kmax : ℕ) : ℝ) * (absDist P.lo P.hi P.p1 : ℝ) < 2 := by
      exact_mod_cast h2
    have := mul_le_mul_of_nonneg_left hp1r hK0
    push_cast at this ⊢
    linarith
  · rw [sub_sub]; exact hp2π.trans (cq hτ2)
  · rw [sub_sub, sub_sub, ← add_assoc]; exact hp3π.trans (cq hτ)
  · -- `hεred`
    have h' : (((uQ * (2 + uQ) + ((1 + uQ) * (uQ * P.Kmax * P.τ2 + P.Kmax * P.τ + ηQ) + ηQ) /
        P.δ : ℚ)) : ℝ) ≤ P.εred := by exact_mod_cast hεred
    push_cast [uQ_cast, ηQ_cast] at h' ⊢
    exact h'
  · -- `hL`
    intro t ht
    have := sinL_anti ht.2
    have e : ((lminQ P.B0 : ℚ) : ℝ) = sinL ((P.B0 : ℝ) ^ 2) := by unfold lminQ sinL; push_cast; ring
    rw [e]; exact this
  · -- `htiny`
    intro t ht
    have h42 : (P.tT : ℝ) ^ 2 ≤ 42 := by exact_mod_cast htT42
    have h1 := sinL_ge (t := t) (by linarith [ht.2])
    have h2 : (P.tT : ℝ) ^ 2 / 6 ≤ ((pow2Q (P.p - 24) : ℚ) : ℝ) * (1 - (P.tT : ℝ) ^ 2 / 6) := by
      exact_mod_cast htiny
    have h3 : (0 : ℝ) ≤ ((pow2Q (P.p - 24) : ℚ) : ℝ) := by rw [pow2Q_cast]; positivity
    calc (P.tT : ℝ) ^ 2 / 6 ≤ ((pow2Q (P.p - 24) : ℚ) : ℝ) * (1 - (P.tT : ℝ) ^ 2 / 6) := h2
      _ ≤ ((pow2Q (P.p - 24) : ℚ) : ℝ) * sinL t := by
          apply mul_le_mul_of_nonneg_left _ h3; linarith [ht.2]

set_option maxHeartbeats 1000000 in
theorem sinCWIR_spec (P : CWParams) (K : KParams) (name : String)
    (hP : P.ok = true) (hK : K.ok P = true)
    (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hq : ∀ t : ℝ, oddResid K.qc (K.qcs.map (↑)) K.N t = K.resid t)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) ((P.B : ℝ) ^ 2),
      kA K.qc (K.qcs.map (↑)) S + kB K.qc (K.qcs.map (↑)) S / P.rlo + (|K.resid S| + K.tay) ≤
        P.εk * sinL S) :
    SinSpec (sinCWFn P K name).run P.M P.p := by
  have hKr := kernel_of_ok P K hP hK hq hnum
  have hP' := hP
  simp only [CWParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP'
  obtain ⟨-, hdIP, hdSH, -, -, -, -, -, -, -, -, hMip, hip2, hKmax, hlo0, hB0, -⟩ := hP'
  obtain ⟨hIPf, hIPv⟩ := of_decodes hdIP
  obtain ⟨hSHf, hSHv⟩ := of_decodes hdSH
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have hπ0 : (0 : ℝ) < P.lo := by exact_mod_cast hlo0
  have hipπ : |1 / Real.pi - (P.ip : ℝ)| ≤ (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ) := by
    apply abs_sub_le_absDist
    · push_cast; exact one_div_lt_one_div_of_lt (by linarith) hhi
    · push_cast; exact one_div_lt_one_div_of_lt hπ0 hlo
  apply sinSpec_of_rel
  intro x hx hM
  have hM0 : (0 : ℝ) ≤ P.M := (abs_nonneg _).trans hM
  have e := sinCWIR_eval (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) P.wT P.wIP P.wSH
    P.wP1 P.wP2 P.wP3 K.c K.cs x
  beta_reduce at e
  have e' : (sinCWFn P K name).run x = _ := e
  rw [e', ← pow2Q_cast]
  refine sinCWG_ok_spec P hP hlo hhi (Kf := oddPolyF (ExecFloat.Binary.ofNatBits K.c)
    (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))) hKr (κ := 0)
    (tf := fun y => ExecFloat.Binary.fma y (ExecFloat.Binary.ofNatBits P.wIP)
      (ExecFloat.Binary.ofNatBits P.wSH))
    (st := fun a b c => ExecFloat.Binary.fma a b c) le_rfl (by have h := cq hip2; push_cast at h ⊢; linarith)
    (by norm_num) ?_ ?_ (by
      have h := cq hKmax; push_cast at h ⊢; linarith) ?_ x hx hM
  · intro y hy hyM
    have hsm : |val y * val (ExecFloat.Binary.ofNatBits P.wIP : Binary32)| ≤ 2097152 := by
      rw [abs_mul, hIPv]
      exact (mul_le_mul_of_nonneg_right hyM (abs_nonneg _)).trans (by exact_mod_cast hMip)
    obtain ⟨h1, n, h2, h3, h4, h5⟩ := shift_round hy hIPf hSHf (by rw [hSHv]; norm_num) hsm
    rw [hIPv] at h3
    exact ⟨h1, n, h2, by linarith only [h3], h4, h5⟩
  · intro k kf b c _ _ _ hkff hbf hcf hr
    exact ⟨fma_fin hkff hbf hcf hr, fma_val (fma_fin hkff hbf hcf hr)⟩
  · have hB0r : (P.hi : ℝ) * (1 / 2 + P.M * (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ)) ≤ P.B0 := by
      have h := cq hB0; push_cast at h ⊢; linarith
    calc Real.pi * (1 / 2 + 0 + P.M * |1 / Real.pi - (P.ip : ℝ)|)
        ≤ Real.pi * (1 / 2 + P.M * (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ)) := by
          rw [add_zero]; gcongr
      _ ≤ P.hi * (1 / 2 + P.M * (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ)) := by
          gcongr
          exact add_nonneg (by norm_num) (mul_nonneg hM0 ((abs_nonneg _).trans hipπ))
      _ ≤ P.B0 := hB0r

end Mathri.Sin
