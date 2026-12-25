/-
`cos` on binary32 for `|x| ≤ M` without FMA: the program of `Mathri.Cos.F32.CW` with the quotient
`v = x·ip + 1/2` rounded twice and every Cody–Waite step `acc + mf·q` a product and a sum, then the
kernel without FMA (`Mathri.Sinh.NoFma.oddPolyM`).

* The products `mf·q` are exact: the odd integer `mf` (`|mf| ≤ Kmax`) times a constant `q` of at most
  `24 - bits(Kmax)` bits, so each step is the one rounding of the FMA step (`Mathri.Sin.Nf.stNf_spec`)
  and the reduction's proof is that of `Mathri.Cos.cosCWG_spec`.
* The quotient `v` is within `ev` of `x·ip + 1/2` as for the program with FMA, with the larger `ev`
  of the two roundings (`CosNfExtra.ok`).
-/
module

public import Mathri.Cos.F32.CWFn
public import Mathri.Sin.F32.NoFma.CW

@[expose] public section

namespace Mathri.Cos.Nf

open Mathri.Sin Mathri.Sin.Nf Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats
  Mathri.Sinh.NoFma
open FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient: `x·IP + H` with the product rounded. -/
def tvNf (IP H : Binary32) (x : Binary32) : Binary32 := x * IP + H

/-- The Cody–Waite program without FMA, as a function of its constants and its kernel. -/
def cosCWNf (IP H SH TWO NONE NQ1 NQ2 NQ3 : Binary32) (K : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  cosCWG (tvNf IP H) stNf SH TWO NONE NQ1 NQ2 NQ3 K x

/-- The program: `cosCWIR` with a product and a sum for each FMA, and the kernel without FMA. -/
def cosCWNfIR (wIP wH wSH wTWO wNONE wQ1 wQ2 wQ3 c : Nat) (cs : List Nat) : Exp [.f32] .f32 :=
  .note (.rem
      "cos x = (-1)^k sin r with r = x - (2k - 1)*pi/2.\nv is about x/pi + 1/2; adding SH = \
          1.5*2^23 rounds it to k, kept in the low bits of t.") <|
  .let_ "v" (.add (.mul (v# 0) (.f32 wIP)) (.f32 wH))
  (.let_ "t" (.add (v# 0) (.f32 wSH))
  (.let_ "kf" (.sub (v# 0) (.f32 wSH))
  (.note (.rem "\nmf = 2k - 1, the odd multiple of pi/2") <|
   .let_ "mf" (.add (.mul (v# 0) (.f32 wTWO)) (.f32 wNONE))
  (.note (.rem
      "\nCody-Waite reduction: r = x - mf*pi/2, with pi/2 split into three parts, each product \
          exact, so a step rounds once") <|
   .let_ "r" (.add (.mul (v# 0) (.f32 wQ3))
            (.add (.mul (v# 0) (.f32 wQ2))
              (.add (.mul (v# 0) (.f32 wQ1)) (v# 4))))
  (.note (.rem "\nsin r by an odd polynomial, then the sign (-1)^k from the low bit of t") <|
   .let_ "y" (oddPolyMIR c cs)
    (.ofBits (.xor (.bits (v# 0))
      (.shl (.bits (v# 4)) 31))))))))

theorem cosCWNfIR_eval (pool : Nat → Binary32) (wIP wH wSH wTWO wNONE wQ1 wQ2 wQ3 c : Nat)
    (cs : List Nat) (x : Binary32) :
    (cosCWNfIR wIP wH wSH wTWO wNONE wQ1 wQ2 wQ3 c cs).evalP pool (.cons x .nil) =
      cosCWNf (pool wIP) (pool wH) (pool wSH) (pool wTWO) (pool wNONE) (pool wQ1) (pool wQ2)
        (pool wQ3) (oddPolyM (pool c) (cs.map pool)) x := by
  simp only [cosCWNfIR, Exp.evalP, Env.get, oddPolyMIR_eval, cosCWNf, cosCWG, flipSign, tvNf,
    stNf]

/-- What the program without FMA needs besides `CosCWParams.ok`: the constants `q = m·2^g` of the
three steps with `Kmax·|m| < 2^24` (the products are exact), and the bound `ev` of the quotient's
two roundings. -/
structure CosNfExtra where
  m1 : ℤ
  g1 : ℤ
  m2 : ℤ
  g2 : ℤ
  m3 : ℤ
  g3 : ℤ

def CosNfExtra.ok (X : CosNfExtra) (P : CosCWParams) : Bool :=
  decide (P.q1 = X.m1 * pow2Q X.g1) && decide (-149 ≤ X.g1) && decide (X.g1 ≤ 100) &&
  decide (P.q2 = X.m2 * pow2Q X.g2) && decide (P.q3 = X.m3 * pow2Q X.g3) &&
  decide ((P.Kmax : ℚ) * |(X.m1 : ℚ)| < 2 ^ 24) && decide ((P.Kmax : ℚ) * |(X.m2 : ℚ)| < 2 ^ 24) &&
  decide ((P.Kmax : ℚ) * |(X.m3 : ℚ)| < 2 ^ 24) &&
  decide (-149 ≤ X.g2) && decide (X.g2 ≤ 100) && decide (-149 ≤ X.g3) && decide (X.g3 ≤ 100) &&
  decide (uQ * (P.M * |P.ip|) + ηQ + uQ * ((1 + uQ) * (P.M * |P.ip|) + ηQ + 1 / 2) + ηQ ≤ P.ev)

/-- The quotient without FMA is within `ev` of `x·ip + 1/2`. -/
theorem tvNf_spec {y IP H : Binary32} {ip A ev : ℝ} (hy : Fin32 y) (hIPf : Fin32 IP)
    (hHf : Fin32 H) (hIP : val IP = ip) (hH : val H = 1 / 2) (hA : |val y * ip| ≤ A)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1048576)
    (hev : u * A + η + (u * ((1 + u) * A + η + 1 / 2) + η) ≤ ev) :
    Fin32 (tvNf IP H y) ∧ |val (tvNf IP H y) - (val y * ip + 1 / 2)| ≤ ev := by
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hu1 : u ≤ 1 / 2 ^ 24 := by unfold u; norm_num
  have hη1 : η ≤ 1 / 2 ^ 150 := by unfold η; norm_num
  have hmf : Fin32 (y * IP) := mul_fin hy hIPf (by
    rw [hIP, two_127]
    exact (hA.trans hA1).trans (by norm_num))
  have hme := mul_err hmf
  rw [hIP] at hme
  have hp : |val (y * IP)| ≤ (1 + u) * A + η := by
    have h1 := abs_sub_abs_le_abs_sub (val (y * IP)) (val y * ip)
    have h2 : u * |val y * ip| ≤ u * A := mul_le_mul_of_nonneg_left hA hu0
    linarith only [h1, hme, hA, h2]
  have hsum : |val (y * IP) + val H| ≤ (1 + u) * A + η + 1 / 2 := by
    rw [hH]
    have := abs_add_le (val (y * IP)) (1 / 2 : ℝ)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    exact this.trans (add_le_add hp le_rfl)
  have hf : Fin32 (y * IP + H) := add_fin hmf hHf (by
    rw [two_127]
    have : (1 + u) * A + η + 1 / 2 ≤ 2 ^ 21 := by
      have : u * A ≤ 1 := by
        have := mul_le_mul hu1 hA1 hA0 (by norm_num)
        norm_num at this ⊢; linarith only [this]
      linarith only [hA1, hη1, this]
    have h127 : (2 : ℝ) ^ 21 ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [hsum, this, h127])
  refine ⟨hf, ?_⟩
  have herr : |val (y * IP + H) - (val (y * IP) + val H)| ≤ u * |val (y * IP) + val H| + η := by
    rw [add_val hf]; exact round_err _
  have e : val (y * IP + H) - (val y * ip + 1 / 2) =
      (val (y * IP + H) - (val (y * IP) + val H)) + (val (y * IP) - val y * ip) := by
    rw [hH]; ring
  have h3 : u * |val (y * IP) + val H| ≤ u * ((1 + u) * A + η + 1 / 2) :=
    mul_le_mul_of_nonneg_left hsum hu0
  have h4 : u * |val y * ip| ≤ u * A := mul_le_mul_of_nonneg_left hA hu0
  show |val (y * IP + H) - (val y * ip + 1 / 2)| ≤ ev
  rw [e]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add (herr.trans (add_le_add h3 le_rfl))
    (hme.trans (add_le_add h4 le_rfl))).trans (le_trans (le_of_eq (by ring)) hev)

/-- The program's function. -/
def cosCWNfFn (P : CosCWParams) (K : KParams) (name : String) : Fn1 :=
  ⟨name, cosCWNfIR P.wIP P.wH P.wSH P.wTWO P.wNONE P.wQ1 P.wQ2 P.wQ3 K.c K.cs⟩

set_option maxHeartbeats 1000000 in
/-- **The program without FMA keeps the promise of `Mathri.Cos.cosCWIR_spec`.** -/
theorem cosCWNf_spec (P : CosCWParams) (X : CosNfExtra) (K : KParams) (name : String)
    (hP : P.ok = true) (hX : X.ok P = true) (hK : K.okB P.B = true)
    (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hq : ∀ t : ℝ, oddResid K.qc (K.qcs.map (↑)) K.N t = K.resid t)
    (hsafe : ∀ S ∈ Set.Icc (0 : ℝ) ((P.B : ℝ) ^ 2), mkSafe K.qc (K.qcs.map (↑)) S)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) ((P.B : ℝ) ^ 2),
      mkA K.qc (K.qcs.map (↑)) S + mkB K.qc (K.qcs.map (↑)) S / P.rlo + (|K.resid S| + K.tay) ≤
        P.εk * sinL S) :
    CosSpec (cosCWNfFn P K name).run P.M P.p := by
  have hP' := hP
  simp only [CosCWParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP'
  obtain ⟨hdIP, hdH, -, hdTWO, hdNONE, hdQ1, hdQ2, hdQ3, -, -, -, -, -, hMip, -, -, -, -, hK24,
    -, -, -, -, -, -, -, -, -, -, -, -, hrlo0, -, hB4, -, -, -, hεk, -⟩ := hP'
  have hKr := kernel_of_okB_nf K P.rlo P.B P.εk hK hrlo0 hB4 hεk hq hsafe hnum
  simp only [CosNfExtra.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hX
  obtain ⟨hp1, hg1, hg1', hp2, hp3, hm1K, hm2K, hm3K, hg2, hg2', hg3, hg3', hevnf⟩ := hX
  obtain ⟨hIPf, hIPv⟩ := of_decodes hdIP
  obtain ⟨hHf, hHv⟩ := of_decodes hdH
  obtain ⟨hTWOf, hTWOv⟩ := of_decodes hdTWO
  obtain ⟨hNONEf, hNONEv⟩ := of_decodes hdNONE
  obtain ⟨hQ1f, hQ1v⟩ := of_decodes hdQ1
  obtain ⟨hQ2f, hQ2v⟩ := of_decodes hdQ2
  obtain ⟨hQ3f, hQ3v⟩ := of_decodes hdQ3
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have hε : ((pow2Q (P.p - 24) : ℚ) : ℝ) = 2 ^ (P.p - 24) := pow2Q_cast _
  apply cosSpec_of_rel
  intro x hx hM
  have hM0 : (0 : ℝ) ≤ P.M := (abs_nonneg _).trans hM
  have e := cosCWNfIR_eval (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) P.wIP P.wH P.wSH
    P.wTWO P.wNONE P.wQ1 P.wQ2 P.wQ3 K.c K.cs x
  beta_reduce at e
  have e' : (cosCWNfFn P K name).run x = _ := e
  rw [e', ← hε]
  refine cosCWG_ok_spec P hP hlo hhi (Kf := oddPolyM (ExecFloat.Binary.ofNatBits K.c)
    (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))) hKr
    (tv := tvNf (ExecFloat.Binary.ofNatBits P.wIP) (ExecFloat.Binary.ofNatBits P.wH))
    (st := stNf) ?_ ?_ x hx hM
  · intro y hy hyM
    have hxip : |val y * (P.ip : ℝ)| ≤ P.M * |(P.ip : ℝ)| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hyM (abs_nonneg _)
    refine tvNf_spec hy hIPf hHf hIPv (by rw [hHv]; norm_num) hxip
      (mul_nonneg hM0 (abs_nonneg _)) (by exact_mod_cast hMip) ?_
    have h := cq hevnf
    push_cast [uQ_cast, ηQ_cast] at h
    linarith only [h]
  · intro n a b c ha hn hb hkff hbf hcf hr
    have hbd : ∀ (m g : ℤ) (q : ℚ), q = m * pow2Q g → val b = -(q : ℝ) →
        (P.Kmax : ℚ) * |(m : ℚ)| < 2 ^ 24 → -149 ≤ g → g ≤ 100 →
        Fin32 (stNf a b c) ∧ val (stNf a b c) = Model.roundAt fmt (val a * val b + val c) := by
      intro m g q hq' hv hmk hg hg'
      have hqr : (q : ℝ) = m * 2 ^ g := by
        rw [hq']; push_cast; rw [pow2Q_cast]
      refine stNf_spec hkff hbf hcf (n := -(n * m)) (e := g) ?_ ?_ hg hg' hr
      · rw [ha, hv, hqr]; push_cast; ring
      · have h1 : |n * m| ≤ (P.Kmax : ℤ) * |m| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)
        have h2 : ((P.Kmax : ℤ) : ℚ) * |(m : ℚ)| < 2 ^ 24 := by exact_mod_cast hmk
        have h3 : (((P.Kmax : ℤ) * |m| : ℤ) : ℚ) < 2 ^ 24 := by push_cast; exact h2
        rw [abs_neg]
        have h4 : (P.Kmax : ℤ) * |m| < 2 ^ 24 := by exact_mod_cast h3
        exact lt_of_le_of_lt h1 h4
    rcases hb with rfl | rfl | rfl | rfl
    · refine stNf_spec hkff hbf hcf (n := 2 * n) (e := 0) ?_ ?_ (by norm_num) (by norm_num) hr
      · rw [ha, hTWOv, zpow_zero]; push_cast; ring
      · have : |n| ≤ (P.Kmax : ℤ) := hn
        rw [abs_mul]
        have h5 : (P.Kmax : ℤ) < 2 ^ 23 := by exact_mod_cast hK24
        have h6 : |n| < 2 ^ 23 := lt_of_le_of_lt this h5
        norm_num at h6 ⊢
        omega
    · exact hbd X.m1 X.g1 P.q1 hp1 (by rw [hQ1v]; push_cast; ring) hm1K hg1 hg1'
    · exact hbd X.m2 X.g2 P.q2 hp2 (by rw [hQ2v]; push_cast; ring) hm2K hg2 hg2'
    · exact hbd X.m3 X.g3 P.q3 hp3 (by rw [hQ3v]; push_cast; ring) hm3K hg3 hg3'

end Mathri.Cos.Nf
