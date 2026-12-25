/-
Horner's schemes of `pow`'s accurate logarithm and exponential (`Mathri.Pow.gHorN`, `gHorE`) with
each step a call of a C function, `lg_lstep` and `lg_estep`: the same values in a fraction of the
C, for the accurate path of `lgamma` and `tgamma`.
-/
module

public import Mathri.Lgamma.F64.CR.LinArith
public import Mathri.Pow.F64.CR.LinAcc
import all Mathri.Pow.F64.CR.LinExp
import all Mathri.Pow.F64.CR.LinLog

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin Mathri.Pow
open Mathri.Exp2 (a64Mul)
open Mathri.Log2 (l64Hor l64HorOK horB l64Hor_le a64Mul_le256)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The exponential -/

/-- The body of `lg_estep`, on the words of `v`, `h` and `k`. -/
def gEStepB : Gen (List ℕ) := do
  let c ⇐ Gen.noted "k + v*h/2^256, a step of Horner's scheme for 2^v" gCst
  let m ⇐ mulLimbs c.1 (List.range' 0 8) (List.range' 8 8)
  let s ⇐ gAdd c (List.range' 16 8) (m.drop 8)
  return s.take 8

/-- `k + ⌊v·h/2^256⌋` in 8 limbs, as the C function `lg_estep`. -/
def gEStepC (v h k : List ℕ) : Gen (List ℕ) :=
  Gen.call "lg_estep" .cold 24 gEStepB (v ++ h ++ k)
    (params := ["v", "h", "k"].flatMap limbNames)

private theorem mem3 {vs : List (BitVec 64)} {x y z : List ℕ} {n m k a b c : ℕ}
    (h1 : LV vs x n a) (h2 : LV vs y m b) (h3 : LV vs z k c) :
    ∀ i ∈ x ++ y ++ z, i < vs.length := fun i hi => by
  simp only [List.mem_append] at hi
  rcases hi with (h | h) | h
  · exact (h1.1 i h).1
  · exact (h2.1 i h).1
  · exact (h3.1 i h).1

theorem gEStepC_spec (ρ₀ : Env Γ₀) {v h k : List ℕ} {V H K : ℕ}
    (hb : K + V * H / 2 ^ 256 < 2 ^ 256) :
    Spec ρ₀ (gEStepC v h k) (fun vs => LV vs v 8 V ∧ LV vs h 8 H ∧ LV vs k 8 K)
      (fun o vs => LV vs o 8 (K + V * H / 2 ^ 256)) := by
  have hbody : Spec (Γ₀ := []) .nil gEStepB
      (fun vs => LV vs (List.range' 0 8) 8 V ∧ LV vs (List.range' 8 8) 8 H ∧
        LV vs (List.range' 16 8) 8 K)
      (fun o vs => LV vs o 8 (K + V * H / 2 ^ 256)) := by
    unfold gEStepB
    refine Spec.start fun vs0 ⟨h1, h2, h3⟩ => ?_
    refine Spec.gen_step (gCst_spec (Γ₀ := []) .nil) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gMulLV_spec (Γ₀ := []) .nil (c := c) (va := V) (vb := H) (by norm_num))
      (fun vs hx => ⟨hc.mono hx, h1.mono (by ext_tac), h2.mono (by ext_tac)⟩) fun m vs2 e2 hm => ?_
    refine Spec.gen_step (gAdd_spec (Γ₀ := []) .nil (c := c) (n := 8) (vx := K)
        (vy := V * H / 2 ^ (32 * 8)))
      (fun vs hx => ⟨hc.mono (by ext_tac), h3.mono (by ext_tac), (LV.dropDiv hm 8).mono hx⟩)
      fun s vs3 e3 hs => ?_
    exact Spec.ret fun vs hx => ((LV.takeMod hs 8 (by norm_num)).mono hx).eq (Nat.mod_eq_of_lt hb)
  unfold gEStepC
  refine Spec.intro fun vs0 ⟨h1, h2, h3⟩ => ?_
  have l1 := h1.2.1
  have l2 := h2.2.1
  have l3 := h3.2.1
  have hl : (v ++ h ++ k).length = 24 := by simp [l1, l2, l3]
  have t1 : ((v ++ h ++ k).drop 0).take 8 = v := by
    rw [List.drop_zero, List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have t2 : ((v ++ h ++ k).drop 8).take 8 = h := by
    rw [List.append_assoc, show 8 = v.length by omega, List.drop_left, l1,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have t3 : ((v ++ h ++ k).drop 16).take 8 = k := by
    rw [show 16 = (v ++ h).length by simp [l1, l2], List.drop_left, List.take_of_length_le (by omega)]
  refine (callLV_spec ρ₀ (name := "lg_estep") (hint := .cold) hbody hl).conseq
    (fun vs e => ?_) (fun _ _ h => h)
  subst e
  exact ⟨mem3 h1 h2 h3, LV.args h1 (by omega) t1, LV.args h2 (by omega) t2, LV.args h3 (by omega) t3⟩

/-- `Mathri.Pow.gHorE` by calls. -/
def gHorEC (v : List ℕ) : List ℕ → Gen (List ℕ)
  | [] => constLimbs 0 8
  | [c] => constLimbs c 8
  | c :: c' :: cs => do
      let h ⇐ gHorEC v (c' :: cs)
      let k ⇐ constLimbs c 8
      gEStepC v h k

theorem gHorEC_spec (ρ₀ : Env Γ₀) {mask : ℕ} (v : List ℕ) (hv8 : v.length = 8) :
    ∀ (cs : List ℕ), paHorELinOK cs = true →
      Spec ρ₀ (gHorEC v cs)
        (fun vs => Has vs mask 0xffffffff ∧ Limbs vs v ∧ lval vs v < 2 ^ 244)
        (fun r vs => Limbs vs r ∧ r.length = 8 ∧ lval vs r = paHor (lval vs v) cs)
  | [], _ => by
      unfold gHorEC
      refine Spec.conseq (constLimbs_spec ρ₀ 0 8) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3]; rfl⟩
  | [c], hl => by
      unfold gHorEC
      have hc : c < 2 ^ 256 := by
        simp only [paHorELinOK, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1
      refine Spec.conseq (constLimbs_spec ρ₀ c 8) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3, paHor, Nat.mod_eq_of_lt (a := c) (by norm_num; omega)]⟩
  | c :: c' :: cs, hl => by
      unfold gHorEC
      obtain ⟨hb, hl'⟩ := paHorELinOK_cons.1 hl
      refine Spec.start fun vs0 ⟨hm, hzl, hzv⟩ => ?_
      refine Spec.gen_step (gHorEC_spec ρ₀ (mask := mask) v hv8 (c' :: cs) hl')
        (fun vs hv => ⟨hm.mono hv, Limbs.mono hzl hv, by rwa [lval_mono hzl hv]⟩)
        fun h vs1 e1 ⟨hh1, hh2, hh3⟩ => ?_
      rw [lval_mono hzl e1] at hh3
      have hc : c < 2 ^ (32 * 8) := by simp only [eB] at hb; norm_num; omega
      refine Spec.gen_step (gConst_spec ρ₀ (c := c) (n := 8) hc) (fun _ _ => trivial)
        fun k vs2 e2 hk => ?_
      set A := lval vs0 v with hA
      have hlt : c + A * paHor A (c' :: cs) / 2 ^ 256 < 2 ^ 256 := by
        have hHb : paHor A (c' :: cs) ≤ eB (c' :: cs) := paHor_le_eB hzv _
        have hp := paMul_le4096 (paHor A (c' :: cs)) hzv
        have h3 := Nat.div_le_div_right (c := 2 ^ 12) hHb
        unfold paMul at hp
        simp only [eB] at hb; omega
      refine Spec.last (gEStepC_spec ρ₀ (V := A) (H := paHor A (c' :: cs)) (K := c) hlt)
        (fun vs hv => ⟨⟨Limbs.mono hzl (by ext_tac), hv8, lval_mono hzl (by ext_tac)⟩,
          ⟨Limbs.mono hh1 (by ext_tac), hh2, by rw [lval_mono hh1 (by ext_tac), hh3]⟩, hk.mono hv⟩)
        fun o vs hv ho => ⟨ho.1, ho.2.1, ?_⟩
      rw [ho.2.2, lval_mono hzl (show Ext vs0 vs by ext_tac)]
      rfl

/-! ## The logarithm -/

/-- The body of `lg_lstep`, on the words of `a`, `h`, `k` and `neg`. -/
def gLStepB : Gen (List ℕ) := do
  let c ⇐ Gen.noted "k + a*h/2^128 if neg = 1, else k - a*h/2^128: a step for the logarithm" gCst
  let m ⇐ mulLimbs c.1 (List.range' 0 4) (List.range' 4 10)
  let s ⇐ gAdd c (List.range' 14 10) (m.drop 4)
  let t ⇐ subLimbs c.1 c.2.1 (List.range' 14 10) (m.drop 4)
  selLimbs 24 (s.take 10) (t.take 10)

/-- `k ± ⌊a·h/2^128⌋` in 10 limbs (`+` for the word `neg = 1`), as the C function `lg_lstep`. -/
def gLStepC (neg : ℕ) (a h k : List ℕ) : Gen (List ℕ) :=
  Gen.call "lg_lstep" .cold 25 gLStepB (a ++ h ++ k ++ [neg])
    (params := limbNames "a" 4 ++ limbNames "h" 10 ++ limbNames "k" 10 ++ ["neg"])

theorem gLStepC_spec (ρ₀ : Env Γ₀) {neg : ℕ} {nb : Bool} {a h k : List ℕ} {A H K : ℕ}
    (hc : K + A * H / 2 ^ 128 < 2 ^ (32 * 10)) (hp : nb = false → A * H / 2 ^ 128 ≤ K) :
    Spec ρ₀ (gLStepC neg a h k)
      (fun vs => LV vs a 4 A ∧ LV vs h 10 H ∧ LV vs k 10 K ∧ Has vs neg (ow (if nb then 1 else 0)))
      (fun o vs => LV vs o 10 (if nb then K + A * H / 2 ^ 128 else K - A * H / 2 ^ 128)) := by
  have hbody : Spec (Γ₀ := []) .nil gLStepB
      (fun vs => LV vs (List.range' 0 4) 4 A ∧ LV vs (List.range' 4 10) 10 H ∧
        LV vs (List.range' 14 10) 10 K ∧ Has vs 24 (ow (if nb then 1 else 0)))
      (fun o vs => LV vs o 10 (if nb then K + A * H / 2 ^ 128 else K - A * H / 2 ^ 128)) := by
    unfold gLStepB
    refine Spec.start fun vs0 ⟨h1, h2, h3, h4⟩ => ?_
    refine Spec.gen_step (gCst_spec (Γ₀ := []) .nil) (fun _ _ => trivial) fun c vs1 e1 hc' => ?_
    refine Spec.gen_step (gMulLV_spec (Γ₀ := []) .nil (c := c) (va := A) (vb := H) (by norm_num))
      (fun vs hx => ⟨hc'.mono hx, h1.mono (by ext_tac), h2.mono (by ext_tac)⟩) fun m vs2 e2 hm => ?_
    have hm4 := LV.dropDiv hm 4
    refine Spec.gen_step (gAdd_spec (Γ₀ := []) .nil (c := c) (n := 10) (vx := K)
        (vy := A * H / 2 ^ (32 * 4)))
      (fun vs hx => ⟨hc'.mono (by ext_tac), h3.mono (by ext_tac), hm4.mono hx⟩)
      fun s vs3 e3 hs => ?_
    refine Spec.gen_step (gSubL_spec (Γ₀ := []) .nil (c := c) (n := 10) (vx := K)
        (vy := A * H / 2 ^ (32 * 4)))
      (fun vs hx => ⟨hc'.mono (by ext_tac), h3.mono (by ext_tac), hm4.mono (by ext_tac)⟩)
      fun t vs4 e4 ht => ?_
    refine Spec.last (gSel_spec (Γ₀ := []) .nil (s := 24) (w := ow (if nb then 1 else 0)) (n := 10))
      (fun vs hx => ⟨h4.mono (by ext_tac), (LV.takeMod hs 10 (by norm_num)).mono (by ext_tac),
        (LV.takeMod ht 10 (by norm_num)).mono hx⟩) fun o vs _ ho => ho.eq ?_
    rw [sel01, show 32 * 4 = 128 by norm_num]
    cases nb
    · have := hp rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte]
      exact Nat.mod_eq_of_lt hc
  unfold gLStepC
  refine Spec.intro fun vs0 ⟨h1, h2, h3, h4⟩ => ?_
  have l1 := h1.2.1
  have l2 := h2.2.1
  have l3 := h3.2.1
  have hl : (a ++ h ++ k ++ [neg]).length = 25 := by simp [l1, l2, l3]
  have t1 : ((a ++ h ++ k ++ [neg]).drop 0).take 4 = a := by
    rw [List.drop_zero, List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have t2 : ((a ++ h ++ k ++ [neg]).drop 4).take 10 = h := by
    rw [List.append_assoc, List.append_assoc, show 4 = a.length by omega, List.drop_left,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have t3 : ((a ++ h ++ k ++ [neg]).drop 14).take 10 = k := by
    rw [List.append_assoc, show 14 = (a ++ h).length by simp [l1, l2], List.drop_left,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  refine (callLV_spec ρ₀ (name := "lg_lstep") (hint := .cold) hbody hl).conseq
    (fun vs e => ?_) (fun _ _ h => h)
  subst e
  refine ⟨fun i hi => ?_, LV.args h1 (by omega) t1, LV.args h2 (by omega) t2, LV.args h3 (by omega) t3,
    ⟨by simp [l1, l2, l3], ?_⟩⟩
  · rcases List.mem_append.1 hi with h | h
    · exact mem3 h1 h2 h3 i h
    · rw [List.mem_singleton.1 h]; exact h4.1
  · rw [List.map_append, List.getD_append_right _ _ _ _ (by simp [l1, l2, l3])]
    simpa [l1, l2, l3] using h4.2

/-- `Mathri.Pow.gHorN` by calls. -/
def gHorNC (neg : ℕ) (a : List ℕ) : List ℕ → Gen (List ℕ)
  | [] => constLimbs 0 10
  | [c] => constLimbs c 10
  | c :: c' :: cs => do
      let h ⇐ gHorNC neg a (c' :: cs)
      let k ⇐ constLimbs c 10
      gLStepC neg a h k

theorem gHorNC_spec (ρ₀ : Env Γ₀) {mask one neg : ℕ} {nb : Bool} (a : List ℕ)
    (ha4 : a.length = 4) :
    ∀ (cs : List ℕ), l64HorOK cs = true → paHorLinOK cs = true →
      Spec ρ₀ (gHorNC neg a cs)
        (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs neg (ow (if nb then 1 else 0)) ∧
          Limbs vs a ∧ lval vs a ≤ 2 ^ 120)
        (fun r vs => Limbs vs r ∧ r.length = 10 ∧ lval vs r = l64Hor nb (lval vs a) cs)
  | [], _, _ => by
      unfold gHorNC
      refine Spec.conseq (constLimbs_spec ρ₀ 0 10) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3]; rfl⟩
  | [c], _, hl => by
      unfold gHorNC
      have hc : c < 2 ^ 320 := by
        simp only [paHorLinOK, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1
      refine Spec.conseq (constLimbs_spec ρ₀ c 10) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3, l64Hor, Nat.mod_eq_of_lt (a := c) (by norm_num; omega)]⟩
  | c :: c' :: cs, hd, hl => by
      unfold gHorNC
      have hd' := hd
      simp only [l64HorOK, Bool.and_eq_true, decide_eq_true_eq] at hd'
      obtain ⟨hB, hd'⟩ := hd'
      obtain ⟨hb, hl'⟩ := paHorLinOK_cons.1 hl
      refine Spec.start fun vs0 ⟨hm, hone, hneg, hzl, hzv⟩ => ?_
      refine Spec.gen_step (gHorNC_spec ρ₀ (mask := mask) (one := one) (nb := nb) a ha4 (c' :: cs)
          hd' hl')
        (fun vs hv => ⟨hm.mono hv, hone.mono hv, hneg.mono hv, Limbs.mono hzl hv,
          by rwa [lval_mono hzl hv]⟩)
        fun h vs1 e1 ⟨hh1, hh2, hh3⟩ => ?_
      rw [lval_mono hzl e1] at hh3
      have hc : c < 2 ^ (32 * 10) := by simp only [horB] at hb; norm_num; omega
      refine Spec.gen_step (gConst_spec ρ₀ (c := c) (n := 10) hc) (fun _ _ => trivial)
        fun k vs2 e2 hk => ?_
      set A := lval vs0 a with hA
      set H := l64Hor nb A (c' :: cs) with hH
      have hHb : H ≤ horB (c' :: cs) := l64Hor_le hzv _ hd'
      have hp : A * H / 2 ^ 128 ≤ H / 256 := a64Mul_le256 H hzv
      have hlt : c + A * H / 2 ^ 128 < 2 ^ (32 * 10) := by
        simp only [horB] at hb; norm_num; omega
      refine Spec.last (gLStepC_spec ρ₀ (nb := nb) (A := A) (H := H) (K := c) hlt
          (fun _ => by omega))
        (fun vs hv => ⟨⟨Limbs.mono hzl (by ext_tac), ha4, lval_mono hzl (by ext_tac)⟩,
          ⟨Limbs.mono hh1 (by ext_tac), hh2, by rw [lval_mono hh1 (by ext_tac), hh3]⟩, hk.mono hv,
          hneg.mono (by ext_tac)⟩)
        fun o vs hv ho => ⟨ho.1, ho.2.1, ?_⟩
      rw [ho.2.2, lval_mono hzl (show Ext vs0 vs by ext_tac)]
      cases nb <;> rfl

end Mathri.Lgamma
