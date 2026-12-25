/-
The zero cells of `log |Γ|` as word programs. `zEval z x` is not `none` exactly when `x` is
negative and the word of `|x|` lies in a range of the cell (`zRanges`, checked on the data), so the
index of the first cell of `x` is found by comparisons of words (`gZsel`, `zIdxM`); `gZ` then
evaluates that cell from tables: `u = x·2^s - C` and Horner's scheme.
-/
module

public import Mathri.Lgamma.F64.CR.LinCell
import Mathri.Lgamma.F64.CR.AccCert

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The ranges of the cells -/

/-- The first word whose magnitude is at least `m`, for `m` in `[2^52, 2^255]`. -/
def wCeil (m : ℕ) : ℕ :=
  (Nat.log2 m + 830) * 2 ^ 52 + (m + 2 ^ (Nat.log2 m - 52) - 1) / 2 ^ (Nat.log2 m - 52)

/-- The last word whose magnitude is at most `m`. -/
def wFloor (m : ℕ) : ℕ := (Nat.log2 m + 830) * 2 ^ 52 + m / 2 ^ (Nat.log2 m - 52)

/-- The least magnitude of the cell `z`: `⌈(-C - ρ)/2^s⌉`. -/
def zLo (z : List ℤ) : ℕ :=
  ((-z.getD 1 0 - z.getD 2 0 + 2 ^ (z.getD 0 0).toNat - 1) / 2 ^ (z.getD 0 0).toNat).toNat

/-- The greatest magnitude of the cell `z`: `⌊(-C + ρ)/2^s⌋`. -/
def zHi (z : List ℤ) : ℕ := ((-z.getD 1 0 + z.getD 2 0) / 2 ^ (z.getD 0 0).toNat).toNat

/-- The ranges of the words of `|x|` of the cells. -/
def zRanges : List (ℕ × ℕ) := F64.CR.AccData.zcells.map fun z => (wCeil (zLo z), wFloor (zHi z))

/-- The index of the first cell of the word `a` of `|x|` (`28` when none). -/
def zIdxM (a : ℕ) : ℕ := zRanges.findIdx fun r => decide (r.1 ≤ a ∧ a ≤ r.2)

private theorem zc_check :
    (F64.CR.AccData.zcells.all fun z =>
      decide (0 ≤ z.getD 2 0 ∧ z.getD 2 0 < -z.getD 1 0 ∧ -z.getD 1 0 < 2 ^ 254 ∧
        z.getD 2 0 ≤ 2 ^ 192 ∧ 0 ≤ z.getD 0 0 ∧ z.getD 0 0 < 60) &&
      decide (1 ≤ wCeil (zLo z) ∧ zLo z ≤ magW (wCeil (zLo z)) ∧
        magW (wCeil (zLo z) - 1) < zLo z ∧ magW (wFloor (zHi z)) ≤ zHi z ∧
        zHi z < magW (wFloor (zHi z) + 1) ∧ wFloor (zHi z) < 0x4040000000000000 ∧
        zHi z * 2 ^ (z.getD 0 0).toNat < 2 ^ 254 ∧
        (z.drop 3).length = z.length - 3 ∧ 5 ≤ z.length ∧ (z.drop 3).length ≤ 31 ∧
        mbnd (padZ 31 (z.drop 3)) < 2 ^ 254)) = true := by
  decide +kernel

theorem zcells_len : F64.CR.AccData.zcells.length = 28 := rfl

theorem zRanges_length : zRanges.length = 28 := by
  unfold zRanges; rw [List.length_map]; rfl

theorem zIdxM_le (a : ℕ) : zIdxM a ≤ 28 := by
  unfold zIdxM; rw [← zRanges_length]; exact List.findIdx_le_length

/-- A cell's data, by its index. -/
structure ZGood (z : List ℤ) : Prop where
  ρ0 : 0 ≤ z.getD 2 0
  ρC : z.getD 2 0 < -z.getD 1 0
  C : -z.getD 1 0 < 2 ^ 254
  ρ1 : z.getD 2 0 ≤ 2 ^ 192
  s0 : 0 ≤ z.getD 0 0
  s1 : z.getD 0 0 < 60
  lo1 : 1 ≤ wCeil (zLo z)
  lo2 : zLo z ≤ magW (wCeil (zLo z))
  lo3 : magW (wCeil (zLo z) - 1) < zLo z
  hi1 : magW (wFloor (zHi z)) ≤ zHi z
  hi2 : zHi z < magW (wFloor (zHi z) + 1)
  hi3 : wFloor (zHi z) < 0x4040000000000000
  hiB : zHi z * 2 ^ (z.getD 0 0).toNat < 2 ^ 254
  len : 5 ≤ z.length
  len3 : (z.drop 3).length ≤ 31
  bnd : mbnd (padZ 31 (z.drop 3)) < 2 ^ 254

theorem zgood {z : List ℤ} (hz : z ∈ F64.CR.AccData.zcells) : ZGood z := by
  have h := List.all_eq_true.1 zc_check z hz
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have a := of_decide_eq_true h1
  have b := of_decide_eq_true h2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, _, b9, b10, b11⟩ := b
  exact ⟨a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6, b7, b9, b10, b11⟩

/-- Membership in the range is membership of the magnitude. -/
theorem range_iff {z : List ℤ} (hz : ZGood z) {a : ℕ} :
    (wCeil (zLo z) ≤ a ∧ a ≤ wFloor (zHi z)) ↔ (zLo z ≤ magW a ∧ magW a ≤ zHi z) := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨le_trans hz.lo2 (magW_mono h1), le_trans (magW_mono h2) hz.hi1⟩
  · intro ⟨h1, h2⟩
    constructor
    · by_contra h
      have := magW_mono (show a ≤ wCeil (zLo z) - 1 by omega)
      exact absurd (lt_of_le_of_lt (le_trans h1 this) hz.lo3) (lt_irrefl _)
    · by_contra h
      have := magW_mono (show wFloor (zHi z) + 1 ≤ a by omega)
      exact absurd (lt_of_lt_of_le hz.hi2 (le_trans this h2)) (lt_irrefl _)

/-- The value of the cell `z` at `u`. -/
def zVal (z : List ℤ) (u : ℤ) : ℤ := z.getD 3 0 + fmul u (fhor u (z.drop 4))

private theorem zEval_nonneg {z : List ℤ} (hz : ZGood z) {x : ℤ} (hx : 0 ≤ x) : zEval z x = none :=
    by
  unfold zEval
  have h1 : 0 ≤ x * 2 ^ (z.getD 0 0).toNat := mul_nonneg hx (by positivity)
  have h2 := hz.ρC
  have h3 := hz.ρ0
  have : z.getD 2 0 < |x * 2 ^ (z.getD 0 0).toNat - z.getD 1 0| := by
    rw [abs_of_nonneg (by omega)]; omega
  simp only [this, ↓reduceIte]

private theorem zEval_neg {z : List ℤ} (hz : ZGood z) (m : ℕ) :
    zEval z (-(m : ℤ)) = if zLo z ≤ m ∧ m ≤ zHi z
      then some (zVal z (-(m : ℤ) * 2 ^ (z.getD 0 0).toNat - z.getD 1 0)) else none := by
  have hs : (0 : ℤ) < 2 ^ (z.getD 0 0).toNat := by positivity
  have hρ0 := hz.ρ0
  have hρC := hz.ρC
  have hlo : (zLo z : ℤ) = (-z.getD 1 0 - z.getD 2 0 + 2 ^ (z.getD 0 0).toNat - 1) /
      2 ^ (z.getD 0 0).toNat := by
    unfold zLo
    exact Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hs.le)
  have hhi : (zHi z : ℤ) = (-z.getD 1 0 + z.getD 2 0) / 2 ^ (z.getD 0 0).toNat := by
    unfold zHi
    exact Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hs.le)
  have e1 : zLo z ≤ m ↔ -z.getD 1 0 - z.getD 2 0 ≤ (m : ℤ) * 2 ^ (z.getD 0 0).toNat := by
    rw [← Int.ofNat_le, hlo, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hs, add_mul, one_mul]
    omega
  have e2 : m ≤ zHi z ↔ (m : ℤ) * 2 ^ (z.getD 0 0).toNat ≤ -z.getD 1 0 + z.getD 2 0 := by
    rw [← Int.ofNat_le, hhi, Int.le_ediv_iff_mul_le hs]
  unfold zEval zVal
  have e3 : z.getD 2 0 < |-(m : ℤ) * 2 ^ (z.getD 0 0).toNat - z.getD 1 0| ↔
      ¬ (zLo z ≤ m ∧ m ≤ zHi z) := by
    rw [e1, e2, lt_abs, neg_mul]; omega
  dsimp only
  by_cases h : zLo z ≤ m ∧ m ≤ zHi z
  · rw [ite_eq_right (fun x => e3.1 x h), ite_eq_left h]
  · rw [ite_eq_left (e3.2 h), ite_eq_right h]

private theorem head_filterMap {α β : Type} (f : α → Option β) (p : α → Bool) :
    ∀ (L : List α), (∀ a ∈ L, (f a).isSome = p a) →
      (L.filterMap f).head? = (L.find? p).bind f
  | [], _ => rfl
  | a :: L, h => by
      have ha := h a (List.mem_cons_self ..)
      have ih := head_filterMap f p L fun b hb => h b (List.mem_cons_of_mem _ hb)
      cases hf : f a with
      | none =>
          rw [hf] at ha
          rw [List.filterMap_cons_none hf, ih, List.find?_cons_of_neg (by simp [← ha])]
      | some v =>
          rw [hf] at ha
          rw [List.filterMap_cons_some hf, List.find?_cons_of_pos ha.symm]
          simp [hf]

/-- The zero cell of `x ≥ 0`: none. -/
theorem zc_nonneg {x : ℤ} (hx : 0 ≤ x) :
    (F64.CR.AccData.zcells.filterMap fun z => zEval z x).head? = none := by
  have : F64.CR.AccData.zcells.filterMap (fun z => zEval z x) = [] := by
    rw [List.filterMap_eq_nil_iff]
    exact fun z hz => zEval_nonneg (zgood hz) hx
  rw [this]; rfl

/-- The zero cell of a negative `x`: the cell of index `zIdxM` of the word `a` of `|x|`. -/
theorem zc_neg (a : ℕ) :
    (F64.CR.AccData.zcells.filterMap fun z => zEval z (-(magW a : ℤ))).head? =
      if zIdxM a < 28 then
        let z := F64.CR.AccData.zcells.getD (zIdxM a) []
        some (zVal z (-(magW a : ℤ) * 2 ^ (z.getD 0 0).toNat - z.getD 1 0))
      else none := by
  set p : List ℤ → Bool := fun z => decide (wCeil (zLo z) ≤ a ∧ a ≤ wFloor (zHi z)) with hp
  have hidx : zIdxM a = F64.CR.AccData.zcells.findIdx p := by
    unfold zIdxM zRanges; rw [List.findIdx_map]; rfl
  have hsome : ∀ z ∈ F64.CR.AccData.zcells, (zEval z (-(magW a : ℤ))).isSome = p z := by
    intro z hz
    have g := zgood hz
    rw [zEval_neg g, hp]
    dsimp only
    rw [decide_eq_decide.2 (range_iff g)]
    split_ifs with h
    · rw [decide_eq_true h]; rfl
    · rw [decide_eq_false h]; rfl
  rw [head_filterMap _ p _ hsome, hidx]
  have hlen := zcells_len
  split_ifs with h
  · have hl : F64.CR.AccData.zcells.findIdx p < F64.CR.AccData.zcells.length := by omega
    have hfind : F64.CR.AccData.zcells.find? p =
        some (F64.CR.AccData.zcells[F64.CR.AccData.zcells.findIdx p]'hl) := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨List.findIdx_getElem (w := hl), F64.CR.AccData.zcells.findIdx p, hl, rfl, ?_⟩
      intro j hj
      simpa using List.not_of_lt_findIdx hj
    have hget : F64.CR.AccData.zcells.getD (F64.CR.AccData.zcells.findIdx p) [] =
        F64.CR.AccData.zcells[F64.CR.AccData.zcells.findIdx p]'hl := List.getD_eq_getElem _ _ hl
    have hmem := List.getElem_mem hl
    have hpz := List.findIdx_getElem (p := p) (w := hl)
    dsimp only
    rw [hfind, hget, Option.bind_some, zEval_neg (zgood hmem), ite_eq_left]
    exact (range_iff (zgood hmem)).1 (of_decide_eq_true hpz)
  · have : F64.CR.AccData.zcells.find? p = none := by
      rw [List.find?_eq_none]
      intro z hz
      have hle : F64.CR.AccData.zcells.findIdx p = F64.CR.AccData.zcells.length := by
        have := List.findIdx_le_length (p := p) (xs := F64.CR.AccData.zcells)
        omega
      rw [List.findIdx_eq_length] at hle
      rw [hle z hz]; exact Bool.false_ne_true
    rw [this]; rfl

/-- The data of the chosen cell. -/
theorem zc_mem {a : ℕ} (h : zIdxM a < 28) :
    F64.CR.AccData.zcells.getD (zIdxM a) [] ∈ F64.CR.AccData.zcells ∧
      wCeil (zLo (F64.CR.AccData.zcells.getD (zIdxM a) [])) ≤ a ∧
      a ≤ wFloor (zHi (F64.CR.AccData.zcells.getD (zIdxM a) [])) := by
  have hl : zIdxM a < F64.CR.AccData.zcells.length := by rw [zcells_len]; exact h
  rw [List.getD_eq_getElem _ _ hl]
  refine ⟨List.getElem_mem hl, ?_⟩
  have hr : zIdxM a < zRanges.length := by rw [zRanges_length]; exact h
  have hg : decide ((zRanges[zIdxM a]'hr).1 ≤ a ∧ a ≤ (zRanges[zIdxM a]'hr).2) = true :=
    List.findIdx_getElem (xs := zRanges) (p := fun r : ℕ × ℕ => decide (r.1 ≤ a ∧ a ≤ r.2))
        (w := hr)
  have e : zRanges[zIdxM a]'hr = (wCeil (zLo (F64.CR.AccData.zcells[zIdxM a]'hl)),
      wFloor (zHi (F64.CR.AccData.zcells[zIdxM a]'hl))) := by
    unfold zRanges; exact List.getElem_map _
  rw [e] at hg
  exact of_decide_eq_true hg

/-! ## The index -/

/-- `i + findIdx` over the ranges, by selects. -/
def gZsel (a : ℕ) : ℕ → List (ℕ × ℕ) → Gen ℕ
  | i, [] => Gen.emit (.const (ow i))
  | i, r :: l => do
      let rest ⇐ gZsel a (i + 1) l
      let lo ⇐ Gen.emit (.const (ow r.1))
      let hi ⇐ Gen.emit (.const (ow r.2))
      let o1 ⇐ Gen.emit (.ltu a lo)
      let o2 ⇐ Gen.emit (.ltu hi a)
      let out ⇐ Gen.emit (.or o1 o2)
      let ci ⇐ Gen.emit (.const (ow i))
      Gen.emit (.sel out rest ci)

theorem gZsel_spec (ρ₀ : Env Γ₀) {a A : ℕ} (hA : A < 2 ^ 64) :
    ∀ (l : List (ℕ × ℕ)) (i : ℕ), (∀ r ∈ l, r.1 < 2 ^ 64 ∧ r.2 < 2 ^ 64) →
      Spec ρ₀ (gZsel a i l) (fun vs => Has vs a (ow A))
        (fun o vs => Has vs o (ow (i + l.findIdx fun r => decide (r.1 ≤ A ∧ A ≤ r.2))))
  | [], i, _ => by
      unfold gZsel
      intro vs _
      exact ⟨[ow i], rfl, by simp [Gen.emit], by simp [Gen.emit]⟩
  | r :: l, i, h => by
      obtain ⟨h1, h2⟩ := h r (List.mem_cons_self ..)
      unfold gZsel
      refine Spec.start fun vs0 ha => ?_
      refine Spec.gen_step (gZsel_spec ρ₀ hA l (i + 1) fun s hs => h s (List.mem_cons_of_mem _ hs))
        (fun vs hv => ha.mono hv) fun rest vs1 e1 hrest => ?_
      refine Spec.emit_step (w := ow r.1) (fun _ _ => rfl) fun lo vs2 e2 hlo => ?_
      refine Spec.emit_step (w := ow r.2) (fun _ _ => rfl) fun hi vs3 e3 hhi => ?_
      refine Spec.emit_step (w := ow (if A < r.1 then 1 else 0))
        (fun vs hv => by
          rw [sem_ltu (ha.mono (by ext_tac)) (hlo.mono (by ext_tac)), ow_ltu hA h1])
        fun o1 vs4 e4 ho1 => ?_
      refine Spec.emit_step (w := ow (if r.2 < A then 1 else 0))
        (fun vs hv => by
          rw [sem_ltu (hhi.mono (by ext_tac)) (ha.mono (by ext_tac)), ow_ltu h2 hA])
        fun o2 vs5 e5 ho2 => ?_
      refine Spec.emit_step (w := ow (if (r.1 ≤ A ∧ A ≤ r.2) then 0 else 1))
        (fun vs hv => by
          rw [sem_or (ho1.mono (by ext_tac)) (ho2.mono hv)]
          rcases Nat.lt_or_ge A r.1 with u | u <;> rcases Nat.lt_or_ge r.2 A with w | w
          · rw [ite_eq_left u, ite_eq_left w, ite_eq_right (by omega)]; rfl
          · rw [ite_eq_left u, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
          · rw [ite_eq_right (by omega), ite_eq_left w, ite_eq_right (by omega)]; rfl
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨u, w⟩]; rfl)
        fun out vs6 e6 hout => ?_
      refine Spec.emit_step (w := ow i) (fun _ _ => rfl) fun ci vs7 e7 hci => ?_
      refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial)
          (i := .sel out rest ci)
          (w := ow (i + (r :: l).findIdx fun r => decide (r.1 ≤ A ∧ A ≤ r.2))))
        (fun vs hv => ⟨by
          rw [sem_sel (hout.mono (by ext_tac)) (hrest.mono (by ext_tac)) (hci.mono hv),
            List.findIdx_cons]
          by_cases c : r.1 ≤ A ∧ A ≤ r.2
          · simp only [c, ↓reduceIte, decide_true, Nat.add_zero, and_self]; rfl
          · simp only [c, ↓reduceIte, decide_false]
            rw [ite_eq_left (by decide)]
            exact congrArg ow (Nat.add_right_comm i 1 _), trivial⟩)
        fun o vs _ h => h.1

private theorem zRanges_lt : ∀ r ∈ zRanges, r.1 < 2 ^ 64 ∧ r.2 < 2 ^ 64 := by
  have h : (zRanges.all fun r => decide (r.1 < 2 ^ 64 ∧ r.2 < 2 ^ 64)) = true := by
    decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.1 h r hr)

/-- The index of the zero cell of the word `a` of `|x|`. -/
def gZIdx (a : ℕ) : Gen ℕ := gZsel a 0 zRanges

theorem gZIdx_spec (ρ₀ : Env Γ₀) {a A : ℕ} (hA : A < 2 ^ 64) :
    Spec ρ₀ (gZIdx a) (fun vs => Has vs a (ow A)) (fun o vs => Has vs o (ow (zIdxM A))) := by
  unfold gZIdx
  refine (gZsel_spec ρ₀ hA zRanges 0 zRanges_lt).conseq (fun _ h => h) fun o vs h => ?_
  rwa [Nat.zero_add] at h

/-! ## The value -/

/-- `s` of each cell. -/
def zsTab : List (BitVec 64) :=
  (List.range 32).map fun i => ow ((F64.CR.AccData.zcells.getD i []).getD 0 0).toNat

/-- `C` of each cell, 8 limbs. -/
def zcTab : List (BitVec 64) := coefTab (F64.CR.AccData.zcells.map fun z => [z.getD 1 0]) 1 256

/-- The coefficients in `u` of each cell (constant term `kw` first), 31 per cell. -/
def zzTab : List (BitVec 64) :=
  coefTab (F64.CR.AccData.zcells.map fun z => padZ 31 (z.drop 3)) 31 8192

/-- The value of the cell of index `idx` at `-xa` (`xa` the limbs of `|x|`). -/
def gZ (c : ℕ × ℕ × ℕ) (idx : ℕ) (xa : List ℕ) : Gen (List ℕ) := do
  let s ⇐ Gen.noted "Zero cell idx at -|x|: u = x*2^s - C (fixed" <|
    Gen.noted "point, 2^-192), C/2^s near a zero" <|
    Gen.emit (.tab "" zsTab idx)
  let p ⇐ gPow2 c s 8
  let X ⇐ mulLimbs c.1 xa p
  let k8 ⇐ Gen.emit (.const (ow 8))
  let cb ⇐ Gen.emit (.mul idx k8)
  let C ⇐ tabLimbs "" zcTab cb 0 8
  let t ⇐ gSAdd c (X.take 8) C
  let u ⇐ gNeg c t
  let su ⇐ gAbs c u
  let k248 ⇐ Gen.noted "\nHorner's scheme in u over the 31" <|
    Gen.noted "coefficients of the cell (31 * 8 words)" <|
    Gen.emit (.const (ow 248))
  let base ⇐ Gen.emit (.mul idx k248)
  gFhor c zzTab base su.1 su.2 0 30

private theorem zVal_eq {z : List ℤ} (hz : ZGood z) (u : ℤ) : zVal z u = fhor u
    (padZ 31 (z.drop 3)) := by
  have hl := hz.len
  rw [fhor_padZ _ hz.len3]
  unfold zVal
  have e : z.drop 3 = z.getD 3 0 :: z.drop 4 := by
    rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem _ _ (by omega)]
  have ne : z.drop 4 ≠ [] := by
    intro h; rw [List.drop_eq_nil_iff] at h; omega
  obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil ne
  rw [e, hb, fhor]

theorem gZ_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {idx : ℕ} {xa : List ℕ} {A : ℕ}
    (h : zIdxM A < 28) :
    Spec ρ₀ (gZ c idx xa) (fun vs => Cst vs c ∧ Has vs idx (ow (zIdxM A)) ∧ LV vs xa 8 (magW A))
      (fun o vs => SV vs o (zVal (F64.CR.AccData.zcells.getD (zIdxM A) [])
        (-(magW A : ℤ) * 2 ^ ((F64.CR.AccData.zcells.getD (zIdxM A) []).getD 0 0).toNat -
          (F64.CR.AccData.zcells.getD (zIdxM A) []).getD 1 0))) := by
  obtain ⟨hmem, hlo, hhi⟩ := zc_mem h
  set i := zIdxM A with hi
  set z := F64.CR.AccData.zcells.getD i [] with hzd
  have g := zgood hmem
  have hm := (range_iff g).1 ⟨hlo, hhi⟩
  set s := (z.getD 0 0).toNat with hs
  set C := z.getD 1 0 with hC
  set m := magW A with hmd
  have hs60 : s < 60 := by have := g.s0; have := g.s1; omega
  set u : ℤ := -(m : ℤ) * 2 ^ s - C with hu
  have hmB : m * 2 ^ s < 2 ^ 254 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hm.2) g.hiB
  have huρ : |u| ≤ z.getD 2 0 := by
    have h1 := g.ρ0
    have h2 : z.getD 2 0 < -C := g.ρC
    have hsz : (0 : ℤ) < 2 ^ s := by positivity
    have e1 : -C - z.getD 2 0 ≤ (m : ℤ) * 2 ^ s := by
      have l : (zLo z : ℤ) = (-C - z.getD 2 0 + 2 ^ s - 1) / 2 ^ s :=
        by unfold zLo; rw [← hs, ← hC]; exact Int.toNat_of_nonneg
            (Int.ediv_nonneg (by omega) hsz.le)
      have := Int.ofNat_le.2 hm.1
      rw [l, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hsz, add_mul, one_mul] at this
      omega
    have e2 : (m : ℤ) * 2 ^ s ≤ -C + z.getD 2 0 := by
      have l : (zHi z : ℤ) = (-C + z.getD 2 0) / 2 ^ s :=
        by unfold zHi; rw [← hs, ← hC]; exact Int.toNat_of_nonneg
            (Int.ediv_nonneg (by omega) hsz.le)
      have := Int.ofNat_le.2 hm.2
      rwa [l, Int.le_ediv_iff_mul_le hsz] at this
    rw [abs_le, hu, neg_mul]; omega
  have hun : u.natAbs ≤ 2 ^ 192 := by
    have := le_trans huρ g.ρ1; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  have hub : |u| < 2 ^ 255 := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast lt_of_le_of_lt hun (show (2 : ℕ) ^ 192 < 2 ^ 255 by
      exact Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have hzl : F64.CR.AccData.zcells.length = 28 := zcells_len
  have hil : i < F64.CR.AccData.zcells.length := by omega
  have hrows : (F64.CR.AccData.zcells.map fun z => padZ 31 (z.drop 3)).length = 28 := by
    rw [List.length_map, hzl]
  have hrow : (F64.CR.AccData.zcells.map fun z => padZ 31 (z.drop 3)).getD i [] =
      padZ 31 (z.drop 3) := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map, hzd, List.getD_eq_getElem _ _ hil]
  have hcrows : (F64.CR.AccData.zcells.map fun z => [z.getD 1 0]).length = 28 := by
    rw [List.length_map, hzl]
  have hcrow : (F64.CR.AccData.zcells.map fun z => [z.getD 1 0]).getD i [] = [C] := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map, hC, hzd,
      List.getD_eq_getElem _ _ hil]
  have htl : zzTab.length = 8192 := coefTab_length _ _ _
  have hcl : zcTab.length = 256 := coefTab_length _ _ _
  have hsl : zsTab.length = 32 := by simp [zsTab]
  have htab : zsTab.getD (i % zsTab.length) 0 = ow s := by
    rw [hsl, Nat.mod_eq_of_lt (by omega), zsTab, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map, List.getElem_range, ← hzd, ← hs]
  unfold gZ
  refine Spec.start fun vs0 ⟨hc, hidx, hx⟩ => ?_
  refine Spec.emit_step (w := ow s)
    (fun vs hv => by
      have h1 := (hidx.mono hv).2
      simp only [Ins.sem]
      rw [h1, BitVec.toNat_setWidth, ow_toNat (show i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega)]
      exact htab) fun sw vs1 e1 hsw => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := sw) (S := s) (by omega) 8 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hsw.mono hv⟩) fun p vs2 e2 hp => ?_
  have hp' : LV vs2 p 8 (2 ^ s) :=
    hp.eq (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (a := xa) (b := p) (na := 8) (nb := 8) (va := m)
      (vb := 2 ^ s) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hx.mono (by ext_tac), hp'.mono hv⟩) fun X vs3 e3 hX => ?_
  have hX8 := LV.takeMod hX 8 (by norm_num)
  have hX' : SV vs3 (X.take 8) ((m * 2 ^ s : ℕ) : ℤ) :=
    SV.ofNat (hX8.eq (Nat.mod_eq_of_lt (lt_trans hmB (by
      exact Nat.pow_lt_pow_right (by norm_num) (by norm_num))))) (lt_trans hmB
      (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  refine Spec.emit_step (w := ow 8) (fun _ _ => rfl) fun k8 vs4 e4 h8 => ?_
  refine Spec.emit_step (w := ow (i * 8))
    (fun vs hv => by rw [sem_mul (hidx.mono (by ext_tac)) (h8.mono hv), ow_mul])
    fun cb vs5 e5 hcb => ?_
  have hcbn : (ow (i * 8)).toNat = i * 8 := ow_toNat (by omega)
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := zcTab) (base := cb) (b := ow (i * 8))
      (coefTab_lt _ _ _) 0 8 (by omega) (by omega))
    (fun vs hv => hcb.mono hv) fun Cl vs6 e6 ⟨c1, c2, c3⟩ => ?_
  have hCb : |C| < 2 ^ 255 := by
    have h1 := g.C
    have h2 := g.ρ0
    have h3 := g.ρC
    rw [abs_of_nonpos (by omega)]
    exact lt_trans h1 (pow_lt_pow_right₀ (by norm_num) (by norm_num))
  have hC6 : SV vs6 Cl C := by
    refine ⟨⟨c1, c2, ?_⟩, hCb⟩
    rw [c3, hcbn, show i * 8 + 0 = 8 * (1 * i + 0) by ring]
    unfold zcTab
    rw [coefTab_val _ (by omega) (by norm_num) (by rw [hcrows]; norm_num), hcrow]
    rfl
  have hsum : |((m * 2 ^ s : ℕ) : ℤ) + C| < 2 ^ 255 := by
    have e : ((m * 2 ^ s : ℕ) : ℤ) + C = -u := by rw [hu]; push_cast; ring
    rw [e, abs_neg]; exact hub
  refine Spec.gen_step (gSAdd_spec ρ₀ (c := c) hsum)
    (fun vs hv => ⟨hc.mono (by ext_tac), hX'.mono (by ext_tac), hC6.mono hv⟩) fun t vs7 e7 ht => ?_
  refine Spec.gen_step (gNeg_spec ρ₀ (c := c) (x := t) (a := ((m * 2 ^ s : ℕ) : ℤ) + C))
    (fun vs hv => ⟨hc.mono (by ext_tac), ht.mono hv⟩) fun uw vs8 e8 huw => ?_
  have huw' : SV vs8 uw u := huw.eq (by rw [hu]; push_cast; ring)
  refine Spec.gen_step (gAbs_spec ρ₀ (c := c) (x := uw) (a := u))
    (fun vs hv => ⟨hc.mono (by ext_tac), huw'.mono hv⟩) fun su vs9 e9 ⟨s1, s2⟩ => ?_
  refine Spec.emit_step (w := ow 248) (fun _ _ => rfl) fun k248 vs10 e10 h248 => ?_
  refine Spec.emit_step (w := ow (i * 248))
    (fun vs hv => by rw [sem_mul (hidx.mono (by ext_tac)) (h248.mono hv), ow_mul])
    fun base vs11 e11 hbase => ?_
  have hbn : (ow (i * 248)).toNat = i * 248 := ow_toNat (by omega)
  refine Spec.last (gFhor_spec ρ₀ (c := c) (ws := zzTab) (coefTab_lt _ _ _) (by omega)
      (base := base) (sz := su.1) (B := ow (i * 248)) (az := su.2) hun (padZ 31 (z.drop 3)) 30 0
      (padZ_length _ _) (by omega) (fun j hj => ?_) g.bnd)
    (fun vs hv => ⟨hc.mono (by ext_tac), hbase.mono hv, s1.mono (by ext_tac),
      s2.mono (by ext_tac)⟩)
    fun H vs _ h => h.eq (zVal_eq g u).symm
  rw [hbn, show i * 248 + 0 + 8 * j = 8 * (31 * i + j) by ring]
  unfold zzTab
  rw [coefTab_val _ (by omega) (by omega) (by rw [hrows]; norm_num), hrow]

end Mathri.Lgamma
