/-
Long-integer helpers of the binary64 `atan`/`asin`/`acos` accurate path as straight-line word
programs: the checks on its tables (`ArcLinOK`), the table of words (`wTab`) and the seed of
Newton's iteration (`gSeed`). The generic generators are in `Mathri.IR.LinLong`.
-/
module

public import Mathri.Atan.F64.CR.Acc
import Mathri.Log2.F64.CR.LinRed
import Mathri.F64.FixOut
import Mathri.Sin.F64.CR.LinKernel
import Mathri.Sin.F64.CR.AccOut
import Mathri.IR.LinLong

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## What the word program needs of the data -/

/-- Every entry of the seeds and of `Q` below `2^14`, every entry of `T`, the coefficients and
`PI2` below `2^191` (stated on the elements, so the kernel walks each list once). -/
def ArcLinOK (D : ArcAccData) : Bool :=
  D.SD.all (fun v => decide (v < 2 ^ 14)) && D.RD.all (fun v => decide (v < 2 ^ 14)) &&
    D.Q.all (fun v => decide (v < 2 ^ 14)) && D.T.all (fun v => decide (v < 2 ^ 191)) &&
    D.C.all (fun c => decide (c < 2 ^ 191)) && decide (D.PI2 < 2 ^ 191)

private theorem arcLinOK_parts {D : ArcAccData} (h : ArcLinOK D = true) :
    D.SD.all (fun v => decide (v < 2 ^ 14)) = true ∧ D.RD.all (fun v => decide (v < 2 ^ 14)) = true ∧
      D.Q.all (fun v => decide (v < 2 ^ 14)) = true ∧ D.T.all (fun v => decide (v < 2 ^ 191)) = true ∧
      (∀ c ∈ D.C, c < 2 ^ 191) ∧ D.PI2 < 2 ^ 191 := by
  simp only [ArcLinOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, h6⟩
  simpa [List.all_eq_true] using h5

theorem ArcLinOK.sd {D : ArcAccData} (h : ArcLinOK D = true) {i : ℕ} (_hi : i < 1024) :
    D.SD.getD i 0 < 2 ^ 14 := getD_lt_of_all (arcLinOK_parts h).1 (by norm_num) i

theorem ArcLinOK.rd {D : ArcAccData} (h : ArcLinOK D = true) {i : ℕ} (_hi : i < 1024) :
    D.RD.getD i 0 < 2 ^ 14 := getD_lt_of_all (arcLinOK_parts h).2.1 (by norm_num) i

theorem ArcLinOK.q {D : ArcAccData} (h : ArcLinOK D = true) {i : ℕ} (_hi : i < 1024) :
    D.Q.getD i 0 < 2 ^ 14 := getD_lt_of_all (arcLinOK_parts h).2.2.1 (by norm_num) i

theorem ArcLinOK.t {D : ArcAccData} (h : ArcLinOK D = true) {j : ℕ} (_hj : j < 256) :
    D.T.getD j 0 < 2 ^ 191 := getD_lt_of_all (arcLinOK_parts h).2.2.2.1 (by norm_num) j

theorem ArcLinOK.c {D : ArcAccData} (h : ArcLinOK D = true) : ∀ c ∈ D.C, c < 2 ^ 191 :=
  (arcLinOK_parts h).2.2.2.2.1

theorem ArcLinOK.pi {D : ArcAccData} (h : ArcLinOK D = true) : D.PI2 < 2 ^ 191 :=
  (arcLinOK_parts h).2.2.2.2.2

/-- A table of 1024 words. -/
def wTab (A : List ℕ) : List (BitVec 64) := (List.range 1024).map fun i => ow (A.getD i 0)

theorem wTab_read {A : List ℕ} {i : ℕ} (hi : i < 1024) :
    (wTab A).getD (((ow i).setWidth 32).toNat % (wTab A).length) 0 = ow (A.getD i 0) := by
  have hl : (wTab A).length = 1024 := by simp [wTab]
  rw [BitVec.toNat_setWidth, ow_toNat (by omega), Nat.mod_eq_of_lt (a := i) (by omega), hl,
    Nat.mod_eq_of_lt hi]
  simp [wTab, hi]

/-! ## The seeds -/

/-- The index `⌊Z/2^180⌋ mod 1024` of a seed, from the top limb of `Z < 2^192`. -/
theorem seed_idx {Z : ℕ} (hZ : Z < 2 ^ 192) :
    Z / 2 ^ (32 * 5) % 2 ^ 32 / 2 ^ 20 % 2 ^ 10 = Z / 2 ^ 180 % 1024 := by
  rw [Nat.mod_eq_of_lt (a := Z / 2 ^ (32 * 5)) (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega),
    Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rfl

/-- The seed `A[⌊Z/2^180⌋ mod 1024]·2^178` in `n ≥ 6` limbs, from the 6 limbs of `Z`, for `A` below
`2^14`. -/
def gSeed (c : ℕ × ℕ × ℕ) (A : List ℕ) (Z : List ℕ) (n : ℕ) : Gen (List ℕ) := do
  let t ⇐ Gen.noted "Newton seed: a table entry indexed by the top bits of Z, times 2^178." <|
    Gen.emit (.shr (Z.getD 5 0) 20)
  let m ⇐ Gen.emit (.const (ow (2 ^ 10 - 1)))
  let i ⇐ Gen.emit (.and t m)
  let a ⇐ Gen.emit (.tab "" (wTab A) i)
  let s ⇐ Gen.emit (.shl a 18)
  return List.replicate 5 c.2.2 ++ [s] ++ List.replicate (n - 6) c.2.2

theorem gSeed_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {A Z : List ℕ} {Zv : ℕ} (n : ℕ) (hn : 6 ≤ n)
    (hA : ∀ i < 1024, A.getD i 0 < 2 ^ 14) :
    Spec ρ₀ (gSeed c A Z n) (fun vs => Cst vs c ∧ LV vs Z 6 Zv)
      (fun o vs => LV vs o n (A.getD (Zv / 2 ^ 180 % 1024) 0 * 2 ^ 178)) := by
  unfold gSeed
  refine Spec.start fun vs0 ⟨hc, hZ⟩ => ?_
  have hZlt := hZ.lt
  have hz5 := hZ.limb (k := 5) (by norm_num)
  set I := Zv / 2 ^ 180 % 1024 with hI
  have hIl : I < 1024 := Nat.mod_lt _ (by norm_num)
  have hAI := hA I hIl
  refine Spec.emit_step (w := ow (Zv / 2 ^ (32 * 5) % 2 ^ 32 / 2 ^ 20))
    (fun vs hv => by rw [sem_shr (hz5.mono hv), ow_shr (by omega)]) fun t vs1 e1 ht => ?_
  refine Spec.emit_step (w := ow (2 ^ 10 - 1)) (fun _ _ => rfl) fun m vs2 e2 hm => ?_
  refine Spec.emit_step (w := ow I) (fun vs hv => by
      rw [sem_and (ht.mono (by ext_tac)) (hm.mono hv), ow_and (by omega) (by norm_num), seed_idx hZlt])
    fun i vs3 e3 hi => ?_
  refine Spec.emit_step (w := ow (A.getD I 0)) (fun vs hv => by
      simp only [Ins.sem]; rw [(hi.mono hv).2, wTab_read hIl]) fun a vs4 e4 ha => ?_
  refine Spec.emit_step (w := ow (A.getD I 0 * 2 ^ 18))
    (fun vs hv => by rw [sem_shl (ha.mono hv), ow_shl]) fun s vs5 e5 hs => ?_
  refine Spec.ret fun vs hv => ?_
  have hz := hc.2.2.mono (show Ext vs0 vs by ext_tac)
  have h1 := ((LV.zeros hz 5).append (LV.single (hs.mono hv) (by omega))).append (LV.zeros hz (n - 6))
  refine ⟨h1.1, by rw [h1.2.1]; omega, by rw [h1.2.2]; ring⟩

end Mathri.Atan
