/-
The kernel of the accurate path of the correctly rounded binary64 `exp2` as a straight-line word
program (`gKer`), proved to compute `R` of `Mathri.Exp2.a64Ker`.

Fixed-point numbers `a/2^128` sit in 4 limbs; the truncated product `a64Mul` keeps the top 4 limbs
of the 8 of the full product (`gMul4`). The Horner scheme (`gHor`) needs every partial sum below
`2^128`, and the table entries must be below `2^128` too: both are checked on the data
(`A64LinOK`). `R = t + p + t·p/2^128` is computed exactly, in 6 limbs.
-/
module

public import Mathri.Exp2.F64.CR.LinRed
import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

/-! ## Bounds on the data -/

/-- A bound on `a64Hor U cs` for `U < 2^122`: each product is at most a 64th of its factor. -/
def a64HorB : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | c :: c' :: cs => c + a64HorB (c' :: cs) / 64

/-- Every suffix of the coefficients has its bound below `2^128`. -/
def a64HorOK : List ℕ → Bool
  | [] => true
  | c :: cs => decide (a64HorB (c :: cs) < 2 ^ 128) && a64HorOK cs

private theorem a64HorOK_cons {c : ℕ} {cs : List ℕ} :
    a64HorOK (c :: cs) = true ↔ a64HorB (c :: cs) < 2 ^ 128 ∧ a64HorOK cs = true := by
  simp [a64HorOK]

/-- **What the word program needs of the data**: the table entries `A[0..63]` are below `2^128`, and
so are the partial sums of Horner's scheme (`a64HorOK`). -/
def A64LinOK (D : A64Data) : Bool :=
  (List.range 64).all (fun i => decide (D.A.getD i 0 < 2 ^ 128)) && a64HorOK D.K

private theorem A64LinOK.A {D : A64Data} (h : A64LinOK D = true) {i : ℕ} (hi : i < 64) : D.A.getD i 0 < 2 ^ 128 := by
  simp only [A64LinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.1 i hi

private theorem A64LinOK.K {D : A64Data} (h : A64LinOK D = true) : a64HorOK D.K = true := by
  simp only [A64LinOK, Bool.and_eq_true] at h
  exact h.2

private theorem a64Mul_le64 {U : ℕ} (h : ℕ) (hU : U < 2 ^ 122) : a64Mul U h ≤ h / 64 := by
  unfold a64Mul
  calc U * h / 2 ^ 128 ≤ 2 ^ 122 * h / 2 ^ 128 := Nat.div_le_div_right (Nat.mul_le_mul_right _ hU.le)
    _ = h / 64 := by rw [show (2 : ℕ) ^ 128 = 2 ^ 122 * 64 by norm_num, Nat.mul_div_mul_left _ _ (by positivity)]

private theorem a64Hor_le {U : ℕ} (hU : U < 2 ^ 122) : ∀ cs : List ℕ, a64Hor U cs ≤ a64HorB cs
  | [] => le_refl _
  | [_] => le_refl _
  | c :: c' :: cs => by
      simp only [a64Hor, a64HorB]
      have h1 := a64Hor_le hU (c' :: cs)
      have h2 := a64Mul_le64 (a64Hor U (c' :: cs)) hU
      have h3 := Nat.div_le_div_right (c := 64) h1
      omega

private theorem a64Mul_lt {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) : a64Mul a b < 2 ^ 128 := by
  unfold a64Mul
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc a * b < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul'' ha hb
    _ = 2 ^ 128 * 2 ^ 128 := rfl

/-! ## The fixed-point product -/

/-- `a64Mul` on 4-limb operands: the top 4 limbs of the full product. -/
def gMul4 (mask : ℕ) (a b : List ℕ) : Gen (List ℕ) := do
  let p ⇐ mulLimbs mask a b
  return p.drop 4

theorem gMul4_spec (ρ₀ : Env Γ₀) {mask : ℕ} (a b : List ℕ) (ha4 : a.length = 4) (hb4 : b.length = 4) :
    Spec ρ₀ (gMul4 mask a b) (fun vs => Has vs mask 0xffffffff ∧ Limbs vs a ∧ Limbs vs b)
      (fun r vs => Limbs vs r ∧ r.length = 4 ∧ lval vs r = a64Mul (lval vs a) (lval vs b)) := by
  unfold gMul4
  refine Spec.start fun vs0 ⟨hm, ha, hb⟩ => ?_
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) a b (by rw [ha4, hb4]; norm_num))
    (fun vs hv => ⟨hm.mono hv, Limbs.mono ha hv, Limbs.mono hb hv⟩) fun p vs1 e1 ⟨hp1, hp2, hp3⟩ => ?_
  refine Spec.ret fun vs hv => ?_
  refine ⟨Limbs.mono (Limbs.drop hp1 4) hv, by simp [hp2, ha4, hb4], ?_⟩
  rw [lval_mono (Limbs.drop hp1 4) hv, lval_drop hp1, hp3, lval_mono ha e1, lval_mono hb e1,
    lval_mono ha (e1.trans hv), lval_mono hb (e1.trans hv)]
  rfl

/-! ## Horner -/

/-- `a64Hor U cs`: `U` in 4 limbs, the coefficients as constants. -/
def gHor (mask : ℕ) (U : List ℕ) : List ℕ → Gen (List ℕ)
  | [] => constLimbs 0 4
  | [c] => constLimbs c 4
  | c :: c' :: cs => do
      let h ⇐ gHor mask U (c' :: cs)
      let m ⇐ gMul4 mask U h
      let k ⇐ constLimbs c 4
      let s ⇐ addRow mask none k m
      return s.take 4

theorem gHor_spec (ρ₀ : Env Γ₀) {mask : ℕ} (U : List ℕ) (hU4 : U.length = 4) :
    ∀ (cs : List ℕ), a64HorOK cs = true →
      Spec ρ₀ (gHor mask U cs)
        (fun vs => Has vs mask 0xffffffff ∧ Limbs vs U ∧ lval vs U < 2 ^ 122)
        (fun r vs => Limbs vs r ∧ r.length = 4 ∧ lval vs r = a64Hor (lval vs U) cs)
  | [], _ => by
      unfold gHor
      refine Spec.conseq (constLimbs_spec ρ₀ 0 4) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3]; rfl⟩
  | [c], hd => by
      unfold gHor
      have hc : c < 2 ^ 128 := (a64HorOK_cons.1 hd).1
      refine Spec.conseq (constLimbs_spec ρ₀ c 4) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3, a64Hor, Nat.mod_eq_of_lt (a := c) (by norm_num; omega)]⟩
  | c :: c' :: cs, hd => by
      unfold gHor
      obtain ⟨hb, hd'⟩ := a64HorOK_cons.1 hd
      refine Spec.start fun vs0 ⟨hm, hzl, hzv⟩ => ?_
      refine Spec.gen_step (gHor_spec ρ₀ U hU4 (c' :: cs) hd')
        (fun vs hv => ⟨hm.mono hv, Limbs.mono hzl hv, by rwa [lval_mono hzl hv]⟩)
        fun h vs1 e1 ⟨hh1, hh2, hh3⟩ => ?_
      refine Spec.gen_step (gMul4_spec ρ₀ (mask := mask) U h hU4 hh2)
        (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hzl (by ext_tac), Limbs.mono hh1 hv⟩)
        fun m vs2 e2 ⟨hm1, hm2, hm3⟩ => ?_
      rw [lval_mono hzl (by ext_tac), lval_mono hh1 e2, hh3, lval_mono hzl e1] at hm3
      refine Spec.gen_step (constLimbs_spec ρ₀ c 4) (fun _ _ => trivial)
        fun k vs3 e3 ⟨hk1, hk2, hk3⟩ => ?_
      have hval := a64Hor_le hzv (c :: c' :: cs)
      have hc : c < 2 ^ 128 := by simp only [a64HorB] at hb; omega
      rw [Nat.mod_eq_of_lt (by norm_num; omega)] at hk3
      refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) k m (by rw [hk2, hm2]))
        (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hk1 hv, Limbs.mono hm1 (by ext_tac)⟩)
        fun s vs4 e4 ⟨hs1, hs2, hs3⟩ => ?_
      rw [lval_mono hk1 e4, hk3, lval_mono hm1 (by ext_tac), hm3,
        show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hs3
      refine Spec.ret fun vs hv => ?_
      refine ⟨Limbs.mono (Limbs.take hs1 4) hv, by simp [hs2, hk2], ?_⟩
      have hv' : a64Hor (lval vs0 U) (c :: c' :: cs) = c + a64Mul (lval vs0 U) (a64Hor (lval vs0 U) (c' :: cs)) :=
        rfl
      rw [lval_mono (Limbs.take hs1 4) hv, lval_take hs1, hs3, lval_mono hzl (show Ext vs0 vs by ext_tac), hv']
      rw [hv'] at hval
      exact Nat.mod_eq_of_lt (by norm_num; omega)

/-! ## The table -/

/-- The table `A` in limbs, 4 an entry, padded with zeros to 64 entries. -/
def aTab (A : List ℕ) : List (BitVec 64) :=
  (List.range 256).map fun k => BitVec.ofNat 64 (A.getD (k / 4) 0 / 2 ^ (32 * (k % 4)) % 2 ^ 32)

private theorem aTab_length (A : List ℕ) : (aTab A).length = 256 := by simp [aTab]

private theorem aTab_lt (A : List ℕ) : ∀ w ∈ aTab A, w.toNat < 2 ^ 32 := by
  intro w hw
  simp only [aTab, List.mem_map, List.mem_range] at hw
  obtain ⟨k, -, rfl⟩ := hw
  rw [BitVec.toNat_ofNat]; omega

private theorem aTab_val (A : List ℕ) {i : ℕ} (hi : i < 64) : wsVal (aTab A) (4 * i) 4 = A.getD i 0 % 2 ^ 128 :=
  wsVal_digits fun l hl => by
    rw [aTab, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      show (4 * i + l) / 4 = i by omega, show (4 * i + l) % 4 = l by omega]

/-! ## The kernel program -/

/-- `R` of `a64Ker`, from `i0` and `U`. -/
def a64R (D : A64Data) (i U : ℕ) : ℕ :=
  let t := D.A.getD i 0
  let p := a64Mul U (a64Hor U D.K)
  t + p + a64Mul t p

/-- The kernel: from the 4 limbs of `U` and the word of `i0`, the 6 limbs of `R`. -/
def gKer (D : A64Data) (U : List ℕ) (i0 : ℕ) : Gen (List ℕ) := do
  let mask ⇐ Gen.emit (.const 0xffffffff)
  let H ⇐ Gen.noted "Kernel: R = 2^(j/64 + u) - 1 in fixed point" <|
      Gen.noted "2^-128, u < 2^-6 from U. Series H first." <|
      (gHor mask U D.K)
  let p ⇐ gMul4 mask U H
  let b ⇐ Gen.noted "p = U*H = 2^u - 1; combine with the table" <|
      Gen.noted "entry t = 2^(j/64) - 1 as R = t + p + t*p." <|
      (Gen.emit (.shl i0 2))
  let t ⇐ tabLimbs "" (aTab D.A) b 0 4
  let tp ⇐ gMul4 mask t p
  let s1 ⇐ addRow mask none t p
  let zr ⇐ Gen.emit (.const 0)
  addRow mask none s1 (tp ++ [zr])

theorem gKer_spec (ρ₀ : Env Γ₀) {D : A64Data} (hD : A64LinOK D = true) {U : List ℕ} {i0 I : ℕ}
    (hU4 : U.length = 4) (hI : I < 64) :
    Spec ρ₀ (gKer D U i0) (fun vs => Limbs vs U ∧ lval vs U < 2 ^ 122 ∧ Has vs i0 (BitVec.ofNat 64 I))
      (fun r vs => Limbs vs r ∧ r.length = 6 ∧ lval vs r = a64R D I (lval vs U) ∧ lval vs r < 2 ^ 130) := by
  unfold gKer
  refine Spec.start fun vs0 ⟨hU, hUv, hi0⟩ => ?_
  set UV := lval vs0 U with hUV
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hmask => ?_
  refine Spec.gen_step (gHor_spec ρ₀ (mask := mask) U hU4 D.K (A64LinOK.K hD))
    (fun vs hv => ⟨hmask.mono hv, Limbs.mono hU (by ext_tac), by rwa [lval_mono hU (by ext_tac)]⟩)
    fun H vs2 e2 ⟨hH1, hH2, hH3⟩ => ?_
  rw [lval_mono hU (by ext_tac)] at hH3
  refine Spec.gen_step (gMul4_spec ρ₀ (mask := mask) U H hU4 hH2)
    (fun vs hv => ⟨hmask.mono (by ext_tac), Limbs.mono hU (by ext_tac), Limbs.mono hH1 hv⟩)
    fun p vs3 e3 ⟨hp1, hp2, hp3⟩ => ?_
  rw [lval_mono hU (by ext_tac), lval_mono hH1 e3, hH3] at hp3
  set PV := a64Mul UV (a64Hor UV D.K) with hPV
  refine Spec.emit_step (w := BitVec.ofNat 64 I <<< 2) (fun vs hv => sem_shl (hi0.mono (by ext_tac)) 2)
    fun b vs4 e4 hb => ?_
  have vb : (BitVec.ofNat 64 I <<< 2).toNat = 4 * I := by
    rw [bv_shl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := aTab D.A) (base := b) (b := BitVec.ofNat 64 I <<< 2)
    (aTab_lt D.A) 0 4 (by rw [vb, aTab_length]; omega) (by rw [aTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun t vs5 e5 ⟨ht1, ht2, ht3⟩ => ?_
  rw [vb, Nat.add_zero, aTab_val _ hI, Nat.mod_eq_of_lt (A64LinOK.A hD hI)] at ht3
  set TV := D.A.getD I 0 with hTV
  refine Spec.gen_step (gMul4_spec ρ₀ (mask := mask) t p ht2 hp2)
    (fun vs hv => ⟨hmask.mono (by ext_tac), Limbs.mono ht1 hv, Limbs.mono hp1 (by ext_tac)⟩)
    fun tp vs6 e6 ⟨htp1, htp2, htp3⟩ => ?_
  rw [lval_mono ht1 e6, ht3, lval_mono hp1 (by ext_tac), hp3] at htp3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) t p (by rw [ht2, hp2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono ht1 (by ext_tac), Limbs.mono hp1 (by ext_tac)⟩)
    fun s1 vs7 e7 ⟨hs1, hs2, hs3⟩ => ?_
  rw [lval_mono ht1 (by ext_tac), ht3, lval_mono hp1 (by ext_tac), hp3,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hs3
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs8 e8 hzr => ?_
  have htz : Limbs vs8 (tp ++ [zr]) :=
    Limbs.append (Limbs.mono htp1 (by ext_tac)) (Limbs.of_has hzr (by decide))
  have vtz : lval vs8 (tp ++ [zr]) = a64Mul TV PV := by
    rw [lval_append, lval_single, hzr.2, lval_mono htp1 (by ext_tac), htp3]; simp
  refine Spec.last (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) s1 (tp ++ [zr])
      (by rw [hs2, List.length_append, htp2, ht2]; rfl))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono hs1 (by ext_tac), Limbs.mono htz hv⟩)
    fun r vs hv ⟨hr1, hr2, hr3⟩ => ?_
  rw [lval_mono hs1 (by ext_tac), hs3, lval_mono htz hv, vtz,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hr3
  have hTlt : TV < 2 ^ 128 := A64LinOK.A hD hI
  have hPlt : PV < 2 ^ 128 := by
    have := lval_lt hp1; rw [hp2, hp3] at this; exact this
  have hTP := a64Mul_lt hTlt hPlt
  refine ⟨hr1, by rw [hr2, hs2, ht2], ?_, ?_⟩
  · rw [hr3, lval_mono hU (by ext_tac)]; rfl
  · rw [hr3]; omega

end Mathri.Exp2
