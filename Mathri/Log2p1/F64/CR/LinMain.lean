/-
The main accurate path of the correctly rounded binary64 `log2p1` as one straight-line word program
(`gAccM`): from the words of `X` and `T` (`Mathri.Log1p.log1pT`), the word `lpAccM D wX wT`. It runs
log2's reduction on `X` (`Mathri.Log2.gRed`), `(a, neg)` (`gWT`), log2's kernel from there
(`gKerA`, as `Mathri.Log2.gKer` after its `gW`) and log2's output (`Mathri.Log2.gFin`).
-/
module

public import Mathri.Log2p1.F64.CR.LinW
public import Mathri.Log2.F64.CR.LinOut
public import Mathri.Log2.F64.CR.LinKernel

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.IR.Lin Mathri.Log2 Mathri.Exp2

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `S1` and `S2` of `lpS` from the words of `K`, `j`, the 4 limbs of `a` and the word of `neg`,
each in 9 limbs. -/
def gKerA (D : L64AccData) (c : ℕ × ℕ × ℕ) (Kw j : ℕ) (a : List ℕ) (neg : ℕ) :
    Gen (List ℕ × List ℕ) := do
  let H ⇐ Gen.noted "H ~ log2(1 + w)/w by Horner, on a = |w| * 2^128."
    (gHorL c.1 c.2.1 neg a D.C)
  let aq ⇐ Gen.noted "M = 2*a*H ~ |log2(1 + w)| * 2^256."
    (mulLimbs c.1 a H)
  let M ⇐ addRow c.1 none aq aq
  let c9 ⇐ Gen.noted "\nX = table entry j (9 limbs, log2 of 1/R) + K * 2^256."
    (Gen.emit (.const (ow 9)))
  let b ⇐ Gen.emit (.mul j c9)
  let L ⇐ tabLimbs "" (limbTab D.Lam 9 2048) b 0 9
  let X ⇐ addRow c.1 none L (List.replicate 8 c.2.2 ++ [Kw])
  let Mp ⇐ Gen.noted "S1 - S2 = log2 * 2^256, M added to the side its sign says."
    (selLimbs neg (List.replicate 9 c.2.2) (M.take 9))
  let Mn ⇐ selLimbs neg (M.take 9) (List.replicate 9 c.2.2)
  let S1 ⇐ addRow c.1 none (X.take 9) Mp
  let C ⇐ Gen.noted "S2 = 2049 * 2^256, plus M if w < 0."
    (constLimbs (2049 * 2 ^ 256) 9)
  let S2 ⇐ addRow c.1 none C Mn
  return (S1.take 9, S2.take 9)

private theorem bnd_M' {A H : ℕ} (ha : A ≤ 2 ^ 120) (hH : H < 2 ^ 128) : 2 * (A * H) < 2 ^ 249 := by
  have : A * H < 2 ^ 248 := by
    calc A * H ≤ 2 ^ 120 * H := Nat.mul_le_mul_right H ha
      _ < 2 ^ 120 * 2 ^ 128 := Nat.mul_lt_mul_of_pos_left hH (by positivity)
      _ = 2 ^ 248 := by norm_num
  omega

/-- **The kernel from `(a, neg)` as a word program.** -/
theorem gKerA_spec (ρ₀ : Env Γ₀) {D : L64AccData} (hD : L64LinOK D = true) (hH : l64HorOK D.C = true)
    {c : ℕ × ℕ × ℕ} {Kw j : ℕ} {a : List ℕ} {neg Kv J AV : ℕ} {nb : Bool} (hK : Kv < 2 ^ 13)
    (hJ : J < 128) (ha : AV ≤ 2 ^ 120) :
    Spec ρ₀ (gKerA D c Kw j a neg)
      (fun vs => Cst vs c ∧ Has vs Kw (ow Kv) ∧ Has vs j (ow J) ∧ LV vs a 4 AV ∧
        Has vs neg (ow (if nb then 1 else 0)))
      (fun o vs => LV vs o.1 9 (lpS D Kv J (AV, nb)).1 ∧ LV vs o.2 9 (lpS D Kv J (AV, nb)).2) := by
  obtain ⟨hT, hHL⟩ := L64LinOK_spec hD
  obtain ⟨-, hLam⟩ := hT J hJ
  unfold gKerA
  refine Spec.start fun vs0 ⟨hc, hKw, hj, ha', hneg⟩ => ?_
  obtain ⟨ha1, ha2, ha3⟩ := ha'
  have hmask := hc.1
  have hone := hc.2.1
  refine Spec.gen_step (gHorL_spec ρ₀ (mask := c.1) (one := c.2.1) (neg := neg) (nb := nb) a ha2 D.C hH hHL)
    (fun vs hv => ⟨hmask.mono hv, hone.mono hv, hneg.mono hv, Limbs.mono ha1 hv,
      by rw [lval_mono ha1 hv, ha3]; exact ha⟩)
    fun H vs4 e4 ⟨hH1, hH2, hH3⟩ => ?_
  rw [lval_mono ha1 e4, ha3] at hH3
  set HV := l64Hor nb AV D.C with hHV
  have hHb : HV < 2 ^ 128 := by
    have := lval_lt hH1; rw [hH2, hH3] at this; exact this
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := c.1) a H (by rw [ha2, hH2]; norm_num))
    (fun vs hv => ⟨hmask.mono (by ext_tac), Limbs.mono ha1 (by ext_tac), Limbs.mono hH1 hv⟩)
    fun aq vs5 e5 ⟨haq1, haq2, haq3⟩ => ?_
  rw [lval_mono ha1 (by ext_tac), ha3, lval_mono hH1 e5, hH3] at haq3
  rw [ha2, hH2] at haq2
  refine Spec.gen_step (addRow_spec ρ₀ (mask := c.1) none (C := 0) (by decide) aq aq rfl)
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono haq1 hv, Limbs.mono haq1 hv⟩)
    fun M vs6 e6 ⟨hM1, hM2, hM3⟩ => ?_
  rw [lval_mono haq1 e6, haq3, show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hM3
  rw [haq2] at hM2
  set MV := 2 * (AV * HV) with hMV
  have hMV' : lval vs6 M = MV := by rw [hM3, hMV]; ring
  have hMlt' : MV < 2 ^ 249 := bnd_M' ha hHb
  have hMlt : MV < 2 ^ (32 * 9) := lt_of_lt_of_le hMlt' (by norm_num)
  refine Spec.emit_step (w := ow 9) (fun _ _ => rfl) fun c9 vs7 e7 hc9 => ?_
  refine Spec.emit_step (w := ow (J * 9))
    (fun vs hv => by rw [sem_mul (hj.mono (by ext_tac)) (hc9.mono (by ext_tac)), ow_mul])
    fun b vs8 e8 hb => ?_
  have vb : (ow (J * 9)).toNat = 9 * J := by rw [ow_toNat (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab D.Lam 9 2048) (base := b) (b := ow (J * 9))
    (limbTab_lt D.Lam 9 2048) 0 9 (by rw [vb, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun L vs9 e9 ⟨hL1, hL2, hL3⟩ => ?_
  rw [vb, Nat.add_zero, limbTab_val _ hJ (by norm_num), Nat.mod_eq_of_lt (lt_of_lt_of_le hLam (by norm_num))] at hL3
  have hzr : ∀ vs, Ext vs0 vs → Has vs c.2.2 0 := fun vs hv => hc.2.2.mono hv
  have hz0 : ∀ vs, Ext vs0 vs → (vs.getD c.2.2 0).toNat = 0 := fun vs hv => by
    rw [(hzr vs hv).2]; rfl
  have hKl : Limbs vs9 (List.replicate 8 c.2.2 ++ [Kw]) :=
    Limbs.append (Limbs.rep (hzr _ (by ext_tac)) 8)
      (Limbs.of_has (hKw.mono (by ext_tac)) (by rw [ow_toNat (by omega)]; omega))
  have vK : lval vs9 (List.replicate 8 c.2.2 ++ [Kw]) = Kv * 2 ^ 256 := by
    rw [lval_append, lval_rep (hz0 _ (by ext_tac)), lval_single, (hKw.mono (by ext_tac)).2,
      ow_toNat (by omega)]
    simp; ring
  refine Spec.gen_step (addRow_spec ρ₀ (mask := c.1) none (C := 0) (by decide) L
      (List.replicate 8 c.2.2 ++ [Kw]) (by simp [hL2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono hL1 hv, Limbs.mono hKl hv⟩)
    fun X vs11 e11 ⟨hX1, hX2, hX3⟩ => ?_
  rw [lval_mono hL1 e11, hL3, lval_mono hKl e11, vK, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
    Nat.add_zero] at hX3
  have hXlt : D.Lam.getD J 0 + Kv * 2 ^ 256 < 2 ^ (32 * 9) := by
    have := bnd_sum hLam hK (M := 0) (by norm_num); rwa [Nat.add_zero] at this
  have hzr9 : Limbs vs11 (List.replicate 9 c.2.2) := Limbs.rep (hzr _ (by ext_tac)) 9
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := neg) (w := ow (if nb then 1 else 0)) (List.replicate 9 c.2.2)
      (M.take 9) (by simp [hM2]))
    (fun vs hv => ⟨hneg.mono (by ext_tac), hzr9.mono hv, Limbs.mono (Limbs.take hM1 9) (by ext_tac)⟩)
    fun Mp vs12 e12 ⟨hMp1, hMp2, hMp3⟩ => ?_
  rw [ow_sel (c := if nb then 1 else 0) (by split_ifs <;> norm_num), ite_pos01,
    lval_rep (hz0 _ (by ext_tac)), lval_mono (Limbs.take hM1 9) (by ext_tac), lval_take hM1, hMV',
    Nat.mod_eq_of_lt hMlt] at hMp3
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := neg) (w := ow (if nb then 1 else 0)) (M.take 9)
      (List.replicate 9 c.2.2) (by simp [hM2]))
    (fun vs hv => ⟨hneg.mono (by ext_tac), Limbs.mono (Limbs.take hM1 9) (by ext_tac),
      hzr9.mono (by ext_tac)⟩)
    fun Mn vs13 e13 ⟨hMn1, hMn2, hMn3⟩ => ?_
  rw [ow_sel (c := if nb then 1 else 0) (by split_ifs <;> norm_num), ite_pos01,
    lval_rep (hz0 _ (by ext_tac)), lval_mono (Limbs.take hM1 9) (by ext_tac), lval_take hM1, hMV',
    Nat.mod_eq_of_lt hMlt] at hMn3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := c.1) none (C := 0) (by decide) (X.take 9) Mp
      (by simp [hX2, hL2, hMp2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono (Limbs.take hX1 9) (by ext_tac),
      Limbs.mono hMp1 (by ext_tac)⟩)
    fun S1 vs14 e14 ⟨hS11, hS12, hS13⟩ => ?_
  rw [lval_mono (Limbs.take hX1 9) (by ext_tac), lval_take hX1, hX3, Nat.mod_eq_of_lt hXlt,
    lval_mono hMp1 (by ext_tac), hMp3, show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hS13
  refine Spec.gen_step (constLimbs_spec ρ₀ (2049 * 2 ^ 256) 9) (fun _ _ => trivial)
    fun C vs15 e15 ⟨hC1, hC2, hC3⟩ => ?_
  rw [Nat.mod_eq_of_lt (by norm_num)] at hC3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := c.1) none (C := 0) (by decide) C Mn
      (by rw [hC2, hMn2]; simp [hM2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono hC1 hv, Limbs.mono hMn1 (by ext_tac)⟩)
    fun S2 vs16 e16 ⟨hS21, hS22, hS23⟩ => ?_
  rw [lval_mono hC1 e16, hC3, lval_mono hMn1 (by ext_tac), hMn3,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hS23
  refine Spec.ret fun vs hv => ?_
  have hS1lt : lval vs14 S1 < 2 ^ (32 * 9) := by
    rw [hS13]; split_ifs
    · exact bnd_sum hLam hK (M := 0) (by norm_num)
    · exact bnd_sum hLam hK hMlt'
  have hS2lt : lval vs16 S2 < 2 ^ (32 * 9) := by
    rw [hS23]; split_ifs
    · exact bnd_S2 hMlt'
    · exact bnd_S2 (M := 0) (by norm_num)
  refine ⟨⟨Limbs.mono (Limbs.take hS11 9) (by ext_tac), by simp [hS12, hX2, hL2], ?_⟩,
    ⟨Limbs.mono (Limbs.take hS21 9) hv, by simp [hS22, hC2], ?_⟩⟩
  · rw [lval_mono (Limbs.take hS11 9) (by ext_tac), lval_take hS11, Nat.mod_eq_of_lt hS1lt, hS13]
    simp only [lpS, ← hHV, ← hMV]
    rw [Nat.add_comm (D.Lam.getD J 0)]
  · rw [lval_mono (Limbs.take hS21 9) hv, lval_take hS21, Nat.mod_eq_of_lt hS2lt, hS23]
    simp only [lpS, ← hHV, ← hMV]

/-- The main accurate path, from the words `xb` of `X` and `tb` of `T`. -/
def gAccM (D : L64AccData) (xb tb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Reduce X as log2 does: exponent K, table index j, mantissa Z."
    (gRed xb)
  let c ⇐ gCst
  let w ⇐ Gen.noted "\n(a, neg) = |w| * 2^128 and its sign, w the reduced argument with T."
    (gWT c D.Rn r.1 r.2.1 r.2.2 tb)
  let k ⇐ Gen.noted "\nThe log2 polynomial and table: S1 - S2 ~ log2(1 + x) * 2^256."
    (gKerA D c r.1 r.2.1 w.1 w.2)
  gFin c.1 c.2.1 k.1 k.2

/-- What the word program needs of the words of `X` and `T`. -/
def LpMPre (D : L64AccData) (wX wT : ℕ) : Prop :=
  (lpAW D wX wT).1 ≤ 2 ^ 120 ∧ wT / 2 ^ 52 % 2048 + 1155 < (l64AccRed wX).1 + 79 ∧
    D.Rn.getD (l64AccRed wX).2.1 0 < 2 ^ 45 ∧
    ((lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).1 =
        (lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).2 ∨
      2 ^ 194 + (lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).2 ≤
        (lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).1 ∨
      2 ^ 194 + (lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).1 ≤
        (lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).2)

/-- **The main accurate path as a word program.** -/
theorem gAccM_spec (ρ₀ : Env Γ₀) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {xb tb WX WT : ℕ} (hWX : WX < 2 ^ 64) (hWT : WT < 2 ^ 64)
    (hP : LpMPre D WX WT) :
    Spec ρ₀ (gAccM D xb tb) (fun vs => Has vs xb (ow WX) ∧ Has vs tb (ow WT))
      (fun o vs => Has vs o (ow (lpAccM D WX WT)) ∧ lpAccM D WX WT < 2 ^ 64) := by
  obtain ⟨ha, hE, hRn, hT⟩ := hP
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds WX
  have hA : lpAccM D WX WT = l64Out (lpS D (l64AccRed WX).1 (l64AccRed WX).2.1 (lpAW D WX WT)).1
      (lpS D (l64AccRed WX).1 (l64AccRed WX).2.1 (lpAW D WX WT)).2 := by unfold lpAccM; rfl
  have hAWe : lpAW D WX WT = lpW64 ((l64AccRed WX).2.2 * D.Rn.getD (l64AccRed WX).2.1 0)
      (lpTq (D.Rn.getD (l64AccRed WX).2.1 0) (l64AccRed WX).1 WT) (decide (WT / 2 ^ 63 = 1)) := by
    unfold lpAW; rfl
  rw [hA, hAWe]
  rw [hAWe] at ha hT
  unfold gAccM
  refine Spec.start fun vs0 ⟨hx, ht⟩ => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hWX) (fun vs hv => hx.mono hv)
    fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs2 e2 hc => ?_
  refine Spec.gen_step (gWT_spec ρ₀ (c := c) (Rn := D.Rn) hJ hZ hRn hK hWT hE ha)
    (fun vs hv => ⟨hc.mono hv, hr1.mono (by ext_tac), hr2.mono (by ext_tac), hr3.mono (by ext_tac),
      ht.mono (by ext_tac)⟩)
    fun w vs3 e3 ⟨hw1, hw2⟩ => ?_
  revert ha hT hw1 hw2
  generalize lpW64 ((l64AccRed WX).2.2 * D.Rn.getD (l64AccRed WX).2.1 0)
      (lpTq (D.Rn.getD (l64AccRed WX).2.1 0) (l64AccRed WX).1 WT) (decide (WT / 2 ^ 63 = 1)) = q
  obtain ⟨AV, nb⟩ := q
  intro ha hT hw1 hw2
  refine Spec.gen_step (gKerA_spec ρ₀ hD hH (c := c) (AV := AV) (nb := nb) hK hJ ha)
    (fun vs hv => ⟨hc.mono (by ext_tac), hr1.mono (by ext_tac), hr2.mono (by ext_tac), hw1.mono hv,
      hw2.mono hv⟩)
    fun k vs4 e4 ⟨hk1, hk2⟩ => ?_
  have hlt := l64Out_lt hk1.lt hk2.lt hT
  refine Spec.last (gFin_spec ρ₀ hk1.2.1 hk2.2.1 hT)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hk1.1 hv,
      by rw [lval_mono hk1.1 hv, hk1.2.2], Limbs.mono hk2.1 hv, by rw [lval_mono hk2.1 hv, hk2.2.2]⟩)
    fun o vs hv h => ⟨h, hlt⟩

end Mathri.Log2p1
