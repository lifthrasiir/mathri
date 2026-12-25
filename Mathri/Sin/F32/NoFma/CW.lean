/-
`sin` on binary32 for `|x| ≤ M` without FMA: the program of `Mathri.Sin.F32.CW` with the quotient
`t = x·ip + 1.5·2^23` (the product rounded first) and every Cody–Waite step `acc + kf·p` a product
and a sum, then the kernel without FMA (`Mathri.Sinh.NoFma.oddPolyM`).

* The products `kf·p` are exact: the integer `kf` (`|kf| ≤ Kmax`) times a constant `p` of at most
  `24 - bits(Kmax)` bits, so each step is the one rounding of the FMA step and the reduction's proof
  is that of `Mathri.Sin.sinCWG_spec` (`NfExtra.ok`).
* The quotient is within `κ = u·M·|ip| + η` of the FMA program's: the nearest integer to
  `x·ip + 1.5·2^23` up to `1/2 + κ`, which `sinCWG_spec` allows for.
* The kernel's error is that of `oddPolyM_spec` (`mkA`, `mkB`), and its relative error against
  `sin` (`oddPolyM_rel`) is checked as for the FMA kernel.

`sinCWNf_spec` is `Mathri.Sin.sinCWIR_spec`'s for these programs.
-/
module

public import Mathri.Sin.F32.CWFn
public import Mathri.Sinh.F32.NoFma.OddPolyKer

@[expose] public section

namespace Mathri.Sin.Nf

open Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats Mathri.Sinh.NoFma Mathri.Sin
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The programs -/

/-- The quotient: `x·IP + SH` with the product rounded. -/
def tfNf (IP SH : Binary32) (x : Binary32) : Binary32 := x * IP + SH

/-- A reduction step: `kf·b + c`, the product rounded (exact for the constants of an instance). -/
def stNf (a b c : Binary32) : Binary32 := a * b + c

/-- The Cody–Waite program without FMA, as a function of its constants and its kernel. -/
def sinCWNf (T IP SH NP1 NP2 NP3 : Binary32) (K : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  sinCWG (tfNf IP SH) stNf T SH NP1 NP2 NP3 K x

/-- The program: `sinCWIR` with a product and a sum for each FMA, and the kernel without FMA. -/
def sinCWNfIR (wT wIP wSH wP1 wP2 wP3 c : Nat) (cs : List Nat) : Exp [.f32] .f32 :=
  .note (.rem "Tiny |x|: sin x rounds to x.") <|
  .ite (.lt (.abs (v# 0)) (.f32 wT)) (.flag .underflow (v# 0) (v# 0))
    (.note (.rem "\nReduction: kf = x/pi rounded to an integer; t = kf + shifter holds it.") <|
    .let_ "t" (.add (.mul (v# 0) (.f32 wIP)) (.f32 wSH))
    (.let_ "kf" (.sub (v# 0) (.f32 wSH))
    (.note (.rem "r = x - kf*pi, pi split in three floats (Cody-Waite); kf*part is exact.") <|
    .let_ "r" (.add (.mul (v# 0) (.f32 wP3))
              (.add (.mul (v# 0) (.f32 wP2))
                (.add (.mul (v# 0) (.f32 wP1)) (v# 2))))
    (.note (.rem "\nsin x = (-1)^kf * sin r: flip the sign by the low bit of t.") <|
    .let_ "y" (oddPolyMIR c cs)
      (.ofBits (.xor (.bits (v# 0)) (.shl (.bits (v# 3)) 31)))))))

theorem sinCWNfIR_eval (pool : Nat → Binary32) (wT wIP wSH wP1 wP2 wP3 c : Nat) (cs : List Nat)
    (x : Binary32) :
    (sinCWNfIR wT wIP wSH wP1 wP2 wP3 c cs).evalP pool (.cons x .nil) =
      sinCWNf (pool wT) (pool wIP) (pool wSH) (pool wP1) (pool wP2) (pool wP3)
        (oddPolyM (pool c) (cs.map pool)) x := by
  simp only [sinCWNfIR, Exp.evalP, Env.get, oddPolyMIR_eval, sinCWNf, sinCWG, flipSign, tfNf,
    stNf]

/-! ## The kernel's relative error -/

/-- The kernel's relative error against `sin`, as `Mathri.Kernel.oddPoly_rel`. -/
theorem oddPolyM_rel (c : Binary32) (cs : List Binary32) (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d)
    {B rlo εk : ℝ} {εa : ℝ → ℝ} (hB4 : B ≤ 4) (hrlo : 0 < rlo) (hεk : 0 ≤ εk)
    (happrox : ∀ x : ℝ, |x| ≤ B →
      |oddPolyR (val c) (cs.map val) x - Real.sin x| ≤ |x| * εa (x ^ 2))
    (hsafe : ∀ S ∈ Set.Icc 0 (B ^ 2), mkSafe (val c) (cs.map val) S)
    (hnum : ∀ S ∈ Set.Icc 0 (B ^ 2),
      mkA (val c) (cs.map val) S + mkB (val c) (cs.map val) S / rlo + εa S ≤ εk * Real.sinL S)
    (r : Binary32) (hr : Fin32 r) (hlo : rlo ≤ |val r|) (hhi : |val r| ≤ B) :
    Fin32 (oddPolyM c cs r) ∧
      |val (oddPolyM c cs r) - Real.sin (val r)| ≤ εk * |Real.sin (val r)| := by
  have hS : val r ^ 2 ∈ Set.Icc 0 (B ^ 2) :=
    ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hhi 2⟩
  obtain ⟨hfin, herr⟩ := oddPolyM_spec c cs hc hcs r hr (hhi.trans hB4) (hsafe _ hS)
  refine ⟨hfin, ?_⟩
  have ha := happrox (val r) hhi
  have hn := hnum _ hS
  have hL := Real.abs_sin_ge' (val r)
  have hB0 : 0 ≤ mkB (val c) (cs.map val) (val r ^ 2) := by
    have hE := hornerME_nonneg (val r ^ 2) (kEs (val r ^ 2)) (by unfold kEs; positivity) (val c)
      (cs.map val)
    have : (0 : ℝ) ≤ η := by positivity
    have : (0 : ℝ) ≤ u := by positivity
    unfold mkB mβ mE
    positivity
  generalize mkA (val c) (cs.map val) (val r ^ 2) = A at herr hn
  generalize mkB (val c) (cs.map val) (val r ^ 2) = Bk at herr hn hB0
  have hx0 : 0 < |val r| := lt_of_lt_of_le hrlo hlo
  have hkb : Bk ≤ |val r| * (Bk / rlo) := by
    rw [mul_div_assoc', le_div_iff₀ hrlo]; nlinarith [mul_le_mul_of_nonneg_left hlo hB0]
  calc |val (oddPolyM c cs r) - Real.sin (val r)|
      ≤ |val (oddPolyM c cs r) - oddPolyR (val c) (cs.map val) (val r)| +
          |oddPolyR (val c) (cs.map val) (val r) - Real.sin (val r)| := abs_sub_le _ _ _
    _ ≤ (|val r| * A + |val r| * (Bk / rlo)) + |val r| * εa (val r ^ 2) :=
        add_le_add (herr.trans (add_le_add (le_refl _) hkb)) ha
    _ = |val r| * (A + Bk / rlo + εa (val r ^ 2)) := by ring
    _ ≤ |val r| * (εk * Real.sinL (val r ^ 2)) := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    _ = εk * (|val r| * Real.sinL (val r ^ 2)) := by ring
    _ ≤ εk * |Real.sin (val r)| := mul_le_mul_of_nonneg_left hL hεk

/-- The kernel's relative error on `[rlo, B]`, from its checks: `Mathri.Sin.kernel_of_okB` for the
kernel without FMA. -/
theorem kernel_of_okB_nf (K : KParams) (rlo B εk : ℚ) (hK : K.okB B = true) (hrlo0 : 0 < rlo)
    (hB4 : B ≤ 4) (hεk : 0 ≤ εk)
    (hq : ∀ t : ℝ, oddResid K.qc (K.qcs.map (↑)) K.N t = K.resid t)
    (hsafe : ∀ S ∈ Set.Icc (0 : ℝ) ((B : ℝ) ^ 2), mkSafe K.qc (K.qcs.map (↑)) S)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) ((B : ℝ) ^ 2),
      mkA K.qc (K.qcs.map (↑)) S + mkB K.qc (K.qcs.map (↑)) S / rlo + (|K.resid S| + K.tay) ≤
        εk * sinL S) :
    ∀ r : Binary32, Fin32 r → (rlo : ℝ) ≤ |val r| → |val r| ≤ B →
      Fin32 (oddPolyM (ExecFloat.Binary.ofNatBits K.c)
          (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) r) ∧
        |val (oddPolyM (ExecFloat.Binary.ofNatBits K.c)
          (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) r) -
            Real.sin (val r)| ≤ εk * |Real.sin (val r)| := by
  simp only [KParams.okB, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hK
  obtain ⟨hdc, hlen, hdcs, hεa, -, -, -⟩ := hK
  obtain ⟨hcf, hcv⟩ := of_decodes hdc
  obtain ⟨hcsf, hcsv⟩ := of_decodes_list hlen hdcs
  have hBr4 : (B : ℝ) ≤ 4 := by exact_mod_cast hB4
  have hrlo0r : (0 : ℝ) < rlo := by exact_mod_cast hrlo0
  have hεkr : (0 : ℝ) ≤ εk := by exact_mod_cast hεk
  have htay : (B : ℝ) ^ (2 * K.N + 2) / ((2 * K.N + 3).factorial : ℝ) ≤ K.tay := by
    exact_mod_cast hεa
  exact oddPolyM_rel (ExecFloat.Binary.ofNatBits K.c)
    (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) hcf hcsf hBr4 hrlo0r hεkr
    (εa := fun S => |K.resid S| + K.tay)
    (by
      rw [hcv, hcsv]
      intro x hx
      refine (oddPoly_approx _ _ K.N x hx).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg x))
      rw [hq]
      exact add_le_add (le_refl _) htay)
    (by rw [hcv, hcsv]; exact hsafe) (by rw [hcv, hcsv]; exact hnum)

/-! ## The reduction's extra facts -/

/-- What the program without FMA needs besides `CWParams.ok`: the constants `p2 = m2·2^g2`,
`p3 = m3·2^g3` and `p1 = m1·2^-22` with `Kmax·|m| < 2^24` (the products are exact), and the slack
`κ` of the quotient in `Kmax` and `B0`. -/
structure NfExtra where
  m1 : ℤ
  g1 : ℤ
  m2 : ℤ
  g2 : ℤ
  m3 : ℤ
  g3 : ℤ
  κ : ℚ

def NfExtra.ok (X : NfExtra) (P : CWParams) : Bool :=
  decide (P.p1 = X.m1 * pow2Q X.g1) && decide (P.p2 = X.m2 * pow2Q X.g2) && decide (P.p3 = X.m3 * pow2Q X.g3) &&
  decide ((P.Kmax : ℚ) * |(X.m1 : ℚ)| < 2 ^ 24) && decide ((P.Kmax : ℚ) * |(X.m2 : ℚ)| < 2 ^ 24) &&
  decide ((P.Kmax : ℚ) * |(X.m3 : ℚ)| < 2 ^ 24) && decide (-149 ≤ X.g1) && decide (X.g1 ≤ 100) && decide (X.g2 ≤ 100) && decide (X.g3 ≤ 100) &&
  decide (-149 ≤ X.g2) && decide (-149 ≤ X.g3) &&
  decide (uQ * (P.M * |P.ip|) + ηQ ≤ X.κ) && decide (0 ≤ X.κ) && decide (|P.ip| ≤ 1 / 2 - X.κ) && decide (X.κ < 1 / 2) && decide (P.M * |P.ip| ≤ 2097150) &&
  decide (P.M * |P.ip| + (1 / 2 + X.κ) ≤ P.Kmax) &&
  decide (P.hi * (1 / 2 + X.κ + P.M * absDist (1 / P.hi) (1 / P.lo) P.ip) ≤ P.B0)


/-- A step whose product is exact: `kf·b = n·2^e` with `|n| < 2^24` is one rounding of the sum, as
the step with FMA. -/
theorem stNf_spec {a b c : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hc : Fin32 c) {n e : ℤ}
    (hab : val a * val b = n * 2 ^ e) (hn : |n| < 2 ^ 24) (he : -149 ≤ e) (he2 : e ≤ 100)
    (hr : |val a * val b + val c| ≤ 2 ^ (127 : ℤ)) :
    Fin32 (stNf a b c) ∧ val (stNf a b c) = Model.roundAt fmt (val a * val b + val c) := by
  have hg : OnGrid (val a * val b) := by rw [hab]; exact onGrid_of_int n e hn he
  have hp : |val a * val b| ≤ 2 ^ (127 : ℤ) := by
    rw [hab, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
    have h1 : |(n : ℝ)| ≤ 2 ^ 24 := by
      have : |n| ≤ 2 ^ 24 := hn.le
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ e ≤ 2 ^ (100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he2
    calc |(n : ℝ)| * 2 ^ e ≤ 2 ^ 24 * 2 ^ (100 : ℤ) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ 2 ^ (127 : ℤ) := by norm_num
  have hmf : Fin32 (a * b) := mul_fin ha hb hp
  have hv : val (a * b) = val a * val b := by
    rw [mul_val hmf]; exact roundAt_of_onGrid hg
  have hf : Fin32 (a * b + c) := add_fin hmf hc (by rw [hv]; exact hr)
  exact ⟨hf, by rw [stNf, add_val hf, hv]⟩

/-- The program's relative error: `Mathri.Sin.sinCWIR_spec` for the program without FMA. -/
def sinCWNfFn (P : CWParams) (K : KParams) (name : String) : Fn1 :=
  ⟨name, sinCWNfIR P.wT P.wIP P.wSH P.wP1 P.wP2 P.wP3 K.c K.cs⟩


set_option maxHeartbeats 1000000 in
theorem sinCWNf_spec (P : CWParams) (X : NfExtra) (K : KParams) (name : String)
    (hP : P.ok = true) (hX : X.ok P = true) (hK : K.ok P = true)
    (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hq : ∀ t : ℝ, oddResid K.qc (K.qcs.map (↑)) K.N t = K.resid t)
    (hsafe : ∀ S ∈ Set.Icc (0 : ℝ) ((P.B : ℝ) ^ 2), mkSafe K.qc (K.qcs.map (↑)) S)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) ((P.B : ℝ) ^ 2),
      mkA K.qc (K.qcs.map (↑)) S + mkB K.qc (K.qcs.map (↑)) S / P.rlo + (|K.resid S| + K.tay) ≤
        P.εk * sinL S) :
    SinSpec (sinCWNfFn P K name).run P.M P.p := by
  have hP' := hP
  simp only [CWParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP'
  obtain ⟨-, hdIP, hdSH, hdP1, hdP2, hdP3, -, -, -, -, -, -, -, -, hlo0, -, -, -, -, -, -, -,
    -, -, -, hrlo0, -, hB4, -, -, -, hεk, -⟩ := hP'
  have hKr := kernel_of_okB_nf K P.rlo P.B P.εk hK hrlo0 hB4 hεk hq hsafe hnum
  simp only [NfExtra.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hX
  obtain ⟨hp1, hp2, hp3, hm1K, hm2K, hm3K, hg1, hg1', hg2', hg3', hg2, hg3, hκu, hκ0, hip2κ, hκ2, hMip2, hKmaxκ, hB0κ⟩ := hX
  obtain ⟨hIPf, hIPv⟩ := of_decodes hdIP
  obtain ⟨hSHf, hSHv⟩ := of_decodes hdSH
  obtain ⟨hP1f, hP1v⟩ := of_decodes hdP1
  obtain ⟨hP2f, hP2v⟩ := of_decodes hdP2
  obtain ⟨hP3f, hP3v⟩ := of_decodes hdP3
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have hπ0 : (0 : ℝ) < P.lo := by exact_mod_cast hlo0
  have hipπ : |1 / Real.pi - (P.ip : ℝ)| ≤ (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ) := by
    apply abs_sub_le_absDist
    · push_cast; exact one_div_lt_one_div_of_lt (by linarith) hhi
    · push_cast; exact one_div_lt_one_div_of_lt hπ0 hlo
  have hκ0r : (0 : ℝ) ≤ X.κ := by exact_mod_cast hκ0
  apply sinSpec_of_rel
  intro x hx hM
  have hM0 : (0 : ℝ) ≤ P.M := (abs_nonneg _).trans hM
  have e := sinCWNfIR_eval (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) P.wT P.wIP P.wSH
    P.wP1 P.wP2 P.wP3 K.c K.cs x
  beta_reduce at e
  have e' : (sinCWNfFn P K name).run x = _ := e
  rw [e', ← pow2Q_cast]
  refine sinCWG_ok_spec P hP hlo hhi (Kf := oddPolyM (ExecFloat.Binary.ofNatBits K.c)
    (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))) hKr (κ := (X.κ : ℝ))
    (tf := tfNf (ExecFloat.Binary.ofNatBits P.wIP) (ExecFloat.Binary.ofNatBits P.wSH))
    (st := stNf) hκ0r (by have h := cq hip2κ; push_cast at h ⊢; linarith)
    (by have h : ((X.κ : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.2 hκ2;
        push_cast at h; exact h) ?_ ?_ (by have h := cq hKmaxκ; push_cast at h ⊢; linarith) ?_ x hx hM
  · intro y hy hyM
    have hsm : |val y * val (ExecFloat.Binary.ofNatBits P.wIP : Binary32)| ≤ 2097150 := by
      rw [abs_mul, hIPv]
      exact (mul_le_mul_of_nonneg_right hyM (abs_nonneg _)).trans (by exact_mod_cast hMip2)
    obtain ⟨h1, n, h2, h3, h4, h5⟩ := shift_round_add hy hIPf hSHf (by rw [hSHv]; norm_num) hsm
    refine ⟨h1, n, h2, ?_, h4, h5⟩
    have hu1 : u * |val y * val (ExecFloat.Binary.ofNatBits P.wIP : Binary32)| ≤
        u * (P.M * |(P.ip : ℝ)|) := by
      rw [abs_mul, hIPv]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyM (abs_nonneg _))
        (by positivity)
    have hκ' : u * (P.M * |(P.ip : ℝ)|) + η ≤ X.κ := by
      have h := cq hκu; push_cast [uQ_cast, ηQ_cast] at h; exact h
    rw [hIPv] at h3 hu1
    have hh := (add_le_add hu1 (le_refl η)).trans hκ'
    exact h3.trans (add_le_add (le_refl _) hh)
  · intro k kf b c hkf hk hb hkff hbf hcf hr
    have hbd : ∀ (m : ℤ) (g : ℤ) (p : ℚ), p = m * pow2Q g → val b = -(p : ℝ) →
        (P.Kmax : ℚ) * |(m : ℚ)| < 2 ^ 24 → -149 ≤ g → g ≤ 100 →
        Fin32 (stNf kf b c) ∧ val (stNf kf b c) = Model.roundAt fmt (val kf * val b + val c) := by
      intro m g p hp hv hmk hg hg'
      have hpr : (p : ℝ) = m * 2 ^ g := by
        rw [hp]; push_cast; rw [pow2Q_cast]
      refine stNf_spec hkff hbf hcf (n := -(k * m)) (e := g) ?_ ?_ hg hg' hr
      · rw [hkf, hv, hpr]; push_cast; ring
      · have h1 : |k * m| ≤ (P.Kmax : ℤ) * |m| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
        have h2 : ((P.Kmax : ℤ) : ℚ) * |(m : ℚ)| < 2 ^ 24 := by exact_mod_cast hmk
        have h3 : (((P.Kmax : ℤ) * |m| : ℤ) : ℚ) < 2 ^ 24 := by push_cast; exact h2
        rw [abs_neg]
        have h4 : (P.Kmax : ℤ) * |m| < 2 ^ 24 := by exact_mod_cast h3
        exact lt_of_le_of_lt h1 h4
    rcases hb with rfl | rfl | rfl
    · exact hbd X.m1 X.g1 P.p1 hp1 (by rw [hP1v]; push_cast; ring) hm1K hg1 hg1'
    · exact hbd X.m2 X.g2 P.p2 hp2 (by rw [hP2v]; push_cast; ring) hm2K hg2 hg2'
    · exact hbd X.m3 X.g3 P.p3 hp3 (by rw [hP3v]; push_cast; ring) hm3K hg3 hg3'
  · have hB0r : (P.hi : ℝ) * (1 / 2 + X.κ + P.M * (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ)) ≤
        P.B0 := by
      have h := cq hB0κ; push_cast at h ⊢; linarith
    calc Real.pi * (1 / 2 + (X.κ : ℝ) + P.M * |1 / Real.pi - (P.ip : ℝ)|)
        ≤ Real.pi * (1 / 2 + X.κ + P.M * (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ)) := by
          gcongr
      _ ≤ P.hi * (1 / 2 + X.κ + P.M * (absDist (1 / P.hi) (1 / P.lo) P.ip : ℝ)) := by
          gcongr
          exact add_nonneg (by linarith only [hκ0r]) (mul_nonneg hM0 ((abs_nonneg _).trans hipπ))
      _ ≤ P.B0 := hB0r


/-- Zeros come back as they are: below `T` the program returns its argument. -/
theorem sinCWNfFn_zero (P : CWParams) (K : KParams) (name : String) (hP : P.ok = true) :
    ∀ x : Binary32, Fin32 x → val x = 0 → (sinCWNfFn P K name).run x = x := by
  simp only [CWParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP
  obtain ⟨hdT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hδ, hδT, -⟩ := hP
  obtain ⟨hTf, hTv⟩ := of_decodes hdT
  intro x hx h0
  have e := sinCWNfIR_eval (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) P.wT P.wIP P.wSH
    P.wP1 P.wP2 P.wP3 K.c K.cs x
  beta_reduce at e
  have e' : (sinCWNfFn P K name).run x = _ := e
  rw [e']
  unfold sinCWNf sinCWG
  have hδr : (0 : ℝ) < P.δ := by exact_mod_cast hδ
  have hT : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits P.wT : Binary32) := by
    rw [lt_iff (abs_fin hx) hTf, val_abs hx, h0, abs_zero, hTv]
    exact lt_of_lt_of_le hδr (by exact_mod_cast hδT)
  simp only [hT, decide_true, ite_true]

end Mathri.Sin.Nf
