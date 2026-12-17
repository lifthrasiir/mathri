/-
The accurate path of `exp10_in`: the truncating output of `mathri_exp2_in`'s accurate path
(`Mathri.Exp2.accInCallG`, `a64AccInY`) on the reduction `x·log2 10` of `mathri_exp10_cr`
(`Mathri.Exp.gRedEY` with `I ≈ 2^148·log2 10`), printed as the cold C function
`exp10_accurate_in`, behind the three inputs that the axiom lists apart (`accInE10`): there it
returns `-c`, which `accSplit` reads as `c` with `10^x` above it.

`accInE10_spec`: it keeps `E10InAccSpec`, by `a64AccInY_spec` under `Mathri.TMD.exp10_in_tmd`
(`ae10AccIn_spec`), and by the axiom's enclosure at the listed inputs (`hard_encl`).
-/
module

public import Mathri.Exp10.F64.IN.Spec
public import Mathri.Exp10.F64.CR.AccRed
public import Mathri.Exp2.F64.IN.LinAcc
public import Mathri.Exp.F64.CR.LinRed
import Mathri.Exp10.F64.CR.LinRed
import Mathri.Exp2.F64.IN.Acc
import Mathri.F64.Ends
import Mathri.F64.Next
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 100000

/-! ## The accurate path off the listed inputs -/

/-- **The accurate path of `exp10_in` encloses `10^x` strictly**, under the strict axiom, off the
integers `1 … 22` and the listed inputs: `ie'` of `Y = ae64Red I w` lies in `[973, 3071]`, and the
ends of `a64AccInY D Y` enclose. -/
theorem ae10AccIn_spec {D : A64Data} (hD : A64DataOK D = true) {I : ℕ} (hI : AE10Inst I)
    (htmd : Mathri.TMD.Exp10InTMD) {x : Binary64} (hx : Fin64 x)
    (hl : -1074 ≤ val x * (Real.log 10 / Real.log 2))
    (hX : val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45) (ht : 1 / 2 ^ 56 ≤ |val x|)
    (hex : Mathri.TMD.exp10Exact64.contains (ExecFloat.Binary.toNatBits x) = false)
    (hhard : (Mathri.TMD.exp10InHard.map (·.1)).contains (ExecFloat.Binary.toNatBits x) = false) :
    967 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 1031 ∧
      973 ≤ Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x) / 2 ^ 128 ∧
      Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x) / 2 ^ 128 ≤ 3071 ∧
      a64AccInY D (Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x)) < 2 ^ 64 ∧
      EnclX (endsF (accSplit (d64 (a64AccInY D (Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x))))).1
          (accSplit (d64 (a64AccInY D (Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x))))).2).1
        (endsF (accSplit (d64 (a64AccInY D (Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x))))).1
          (accSplit (d64 (a64AccInY D (Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x))))).2).2
        ((10 : ℝ) ^ val x) := by
  set X := val x * (Real.log 10 / Real.log 2) with hXd
  have hab : |X| < 1075 := abs_lt.2 ⟨by linarith only [hl], by linarith only [hX]⟩
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae10Red_spec hI hx hab ht
  set Y := Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x)
  have hie1 : 973 ≤ Y / 2 ^ 128 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : ((973 * 2 ^ 128 : ℕ) : ℝ) ≤ Y := by push_cast; nlinarith only [hY2, hl]
    exact_mod_cast this
  have hie2 : Y / 2 ^ 128 ≤ 3071 := by
    have : (Y : ℝ) < ((3072 * 2 ^ 128 : ℕ) : ℝ) := by push_cast; nlinarith only [hY1, hX]
    have : Y < 3072 * 2 ^ 128 := by exact_mod_cast this
    omega
  have hax : ∀ f : Binary64, Fin64 f → (2 : ℝ) ^ X / 2 ^ 118 < |val f - (2 : ℝ) ^ X| := by
    intro f hf
    have := htmd.1 x hx hl (by linarith only [hX]) ht hex hhard f hf
    rwa [exp10_eq_two_rpow] at this
  rw [exp10_eq_two_rpow]
  have hA := a64AccInY_spec hD hY1 hY2 hie1 hie2 hl (.inl hax)
  exact ⟨hE1, hE2, hie1, hie2, hA.1, hA.2⟩

/-- The accurate path of `exp10_in` as a cold C function. -/
abbrev accInCallE10 (I : ℕ) (D : A64Data) : (Γ : List Ty) → Exp (.u64 :: Γ) .f64 :=
  accInCallG "exp10_accurate_in" (Mathri.Exp.gRedEY I) D

/-- The accurate path, as a function of the word. -/
def accInFE10 (I : ℕ) (D : A64Data) (w : BitVec 64) : Binary64 :=
  (accInCallE10 I D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

/-- The model of the call off the listed inputs: `ae10AccIn_spec`'s ends. -/
private theorem accInFE10_spec {I : ℕ} {D : A64Data} (hI : AE10Inst I) (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) (htmd : Mathri.TMD.Exp10InTMD) {x : Binary64} (hx : Fin64 x)
    (hl : -1074 ≤ val x * (Real.log 10 / Real.log 2))
    (hX : val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45) (ht : 1 / 2 ^ 56 ≤ |val x|)
    (hex : Mathri.TMD.exp10Exact64.contains (ExecFloat.Binary.toNatBits x) = false)
    (hhard : (Mathri.TMD.exp10InHard.map (·.1)).contains (ExecFloat.Binary.toNatBits x) = false) :
    Encl (endsF (accSplit (accInFE10 I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
        (accSplit (accInFE10 I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2).1
      (endsF (accSplit (accInFE10 I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
        (accSplit (accInFE10 I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2).2
      ((10 : ℝ) ^ val x) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  obtain ⟨hE1, hE2, hie1, hie2, hlt, he⟩ := ae10AccIn_spec hD hI htmd hx hl hX ht hex hhard
  have hm := accInCallG_model "exp10_accurate_in" hL hD
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (YV := Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x))
    (fun ρ₀ xb => by
      have := gRedE10Y_spec ρ₀ (xb := xb) (W := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) hI
        (by rw [hw]; exact hE1) (by rw [hw]; exact hE2)
      rwa [hw] at this) hie1 hie2
  unfold accInFE10
  rw [hm, Nat.mod_eq_of_lt hlt]
  exact he.1

/-! ## The listed inputs -/

/-- The listed inputs on the word `w`: `-c` at the word of a listed `x`, `r` elsewhere. -/
def hardM : List (ℕ × ℕ × ℤ) → BitVec 64 → Binary64 → Binary64
  | [], _, r => r
  | (a, c, _) :: t, w, r => if w = BitVec.ofNat 64 a then d64 (c + 2 ^ 63) else hardM t w r

/-- The listed inputs, before the accurate path `acc`. -/
def hardIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    List (ℕ × ℕ × ℤ) → (Γ : List Ty) → Exp (.u64 :: Γ) .f64
  | [], Γ => acc Γ
  | (a, c, _) :: t, Γ => .ite (.eq (v# 0) (.word (BitVec.ofNat 64 a))) (.f64 (c + 2 ^ 63)) (hardIR acc t Γ)

theorem hardIR_ir {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR acc accF) (l : List (ℕ × ℕ × ℤ)) : AccIR (hardIR acc l) (fun w => hardM l w (accF w)) := by
  induction l with
  | nil => exact hacc
  | cons p t ih =>
    obtain ⟨a, c, E⟩ := p
    intro Γ ρ w
    by_cases h : w = BitVec.ofNat 64 a
    · simp only [hardIR, hardM, Exp.evalP, Env.get, h, decide_true, ite_true]
    · simp only [hardIR, hardM, Exp.evalP, Env.get, h, decide_false, ite_false]
      exact ih Γ ρ w

/-- `hardM` either hits a listed input or returns `r`. -/
private theorem hardM_spec (l : List (ℕ × ℕ × ℤ)) (w : BitVec 64) (r : Binary64) :
    (∃ p ∈ l, w = BitVec.ofNat 64 p.1 ∧ hardM l w r = d64 (p.2.1 + 2 ^ 63)) ∨
      ((∀ p ∈ l, w ≠ BitVec.ofNat 64 p.1) ∧ hardM l w r = r) := by
  induction l with
  | nil => right; exact ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | cons p t ih =>
    obtain ⟨a, c, E⟩ := p
    by_cases h : w = BitVec.ofNat 64 a
    · left; exact ⟨(a, c, E), List.mem_cons_self, h, by simp only [hardM, h, ite_true]⟩
    · rcases ih with ⟨q, hq, hu, he⟩ | ⟨hn, he⟩
      · left; exact ⟨q, List.mem_cons_of_mem _ hq, hu, by simp only [hardM, h, ite_false, he]⟩
      · right
        refine ⟨fun q hq => ?_, by simp only [hardM, h, ite_false, he]⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact h
        · exact hn q hq

/-- `-c` splits as `c` and a positive sign word, and the word of a listed `x` is below `2^64`. -/
private theorem hard_split {p : ℕ × ℕ × ℤ} (hp : p ∈ Mathri.TMD.exp10InHard) :
    accSplit (d64 (p.2.1 + 2 ^ 63)) = (d64 p.2.1, 1#64) ∧ p.1 < 2 ^ 64 := by
  simp only [Mathri.TMD.exp10InHard, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨by decide +kernel, by norm_num⟩

/-- **At a listed input, `[c, next]` encloses `10^x`**, by the axiom. -/
private theorem hard_encl (htmd : Mathri.TMD.Exp10InTMD) {x : Binary64} {p : ℕ × ℕ × ℤ}
    (hp : p ∈ Mathri.TMD.exp10InHard)
    (hu : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 64 p.1) :
    Encl (endsF (accSplit (d64 (p.2.1 + 2 ^ 63))).1 (accSplit (d64 (p.2.1 + 2 ^ 63))).2).1
      (endsF (accSplit (d64 (p.2.1 + 2 ^ 63))).1 (accSplit (d64 (p.2.1 + 2 ^ 63))).2).2
      ((10 : ℝ) ^ val x) := by
  obtain ⟨hs, ha⟩ := hard_split hp
  have hx : x = d64 p.1 := by
    have hw := toNatBits_lt64 x
    have := congrArg BitVec.toNat hu
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt ha] at this
    rw [← this]; exact (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  obtain ⟨h1, h2⟩ := htmd.2 p hp
  obtain ⟨fc, hE⟩ := hard_c hp
  rw [← hx] at h1 h2
  rw [hs]
  dsimp only
  have c0 : 0 < val (d64 p.2.1) := lt_of_lt_of_le (two_zpow_pos _) hE
  refine ends_encl_gap fc c0 ⟨fun h => absurd h (by decide), fun _ _ => sub_pos.2 h1,
    fun _ h => absurd (by decide) h⟩ (fun z hz => ⟨fun hcz => ?_, fun hzc => by linarith only [hzc, h1]⟩)
  have := next_ge (onGrid_val fc) hE (onGrid_val hz) hcz
  linarith only [this, h2]

/-! ## The accurate path with the listed inputs -/

/-- The accurate path of `exp10_in`: the listed inputs, then the call. -/
abbrev accInE10 (I : ℕ) (D : A64Data) : (Γ : List Ty) → Exp (.u64 :: Γ) .f64 :=
  hardIR (accInCallE10 I D) Mathri.TMD.exp10InHard

/-- `accInE10` as a function of the word. -/
def accInFE10' (I : ℕ) (D : A64Data) (w : BitVec 64) : Binary64 :=
  hardM Mathri.TMD.exp10InHard w (accInFE10 I D w)

theorem accInE10_ir (I : ℕ) (D : A64Data) : AccIR (accInE10 I D) (accInFE10' I D) :=
  hardIR_ir (accInCallG_ir _ _ D) _

/-- **The accurate path of `exp10_in` keeps its promise**, under the strict axiom. -/
theorem accInE10_spec {I : ℕ} {D : A64Data} (hI : AE10Inst I) (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) (htmd : Mathri.TMD.Exp10InTMD) : E10InAccSpec (accInFE10' I D) := by
  intro x hx hl hX ht hex
  unfold accInFE10'
  rcases hardM_spec Mathri.TMD.exp10InHard (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
      (accInFE10 I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) with ⟨p, hp, hu, he⟩ | ⟨hn, he⟩
  · rw [he]; exact hard_encl htmd hp hu
  · rw [he]
    refine accInFE10_spec hI hD hL htmd hx hl hX ht hex ?_
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 (List.contains_iff_mem.1 h)
    exact hn p hp (by rw [hpe])

end Mathri.Exp10
