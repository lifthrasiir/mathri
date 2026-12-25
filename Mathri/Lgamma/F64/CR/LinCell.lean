/-
The cells of `log Γ` as a word program: `gGIdx` computes the index and `z = a - c` of
`Mathri.Lgamma.gIdx` from the 8 limbs of `a`, `gEval` then runs Horner's scheme over the table
of all cells' coefficients (`gTab`, padded to 37 coefficients). It is called as the C function
`lg_geval` (`gCellC`).
-/
module

public import Mathri.Lgamma.F64.CR.LinBits
public import Mathri.Lgamma.F64.CR.AccData
import Mathri.Lgamma.F64.CR.AccCert

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Padding -/

/-- `A` cut or padded with zeros to `K` coefficients. -/
def padZ (K : ℕ) (A : List ℤ) : List ℤ := (A ++ List.replicate K 0).take K

theorem fhor_zeros (z : ℤ) : ∀ n, fhor z (List.replicate n 0) = 0
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      rw [List.replicate_succ, List.replicate_succ, fhor, ← List.replicate_succ, fhor_zeros z
          (n + 1)]
      simp [fmul]

theorem fhor_append_zeros (z : ℤ) (n : ℕ) : ∀ A : List ℤ,
    fhor z (A ++ List.replicate n 0) = fhor z A
  | [] => by simpa [fhor] using fhor_zeros z n
  | [a] => by
      cases n with
      | zero => simp
      | succ n =>
          show fhor z (a :: 0 :: List.replicate n 0) = fhor z [a]
          have h0 : fhor z (0 :: List.replicate n 0) = 0 := fhor_zeros z (n + 1)
          simp [fhor, h0, fmul]
  | a :: a' :: as => by
      have ih := fhor_append_zeros z n (a' :: as)
      rw [List.cons_append, List.cons_append, fhor, ← List.cons_append, ih, fhor]

theorem fhor_padZ (z : ℤ) {K : ℕ} {A : List ℤ} (h : A.length ≤ K) : fhor z (padZ K A) = fhor z A :=
    by
  have e : padZ K A = A ++ List.replicate (K - A.length) 0 := by
    unfold padZ
    rw [List.take_append, List.take_of_length_le h, List.take_replicate,
      Nat.min_eq_left (by omega)]
  rw [e, fhor_append_zeros]

theorem padZ_length (K : ℕ) (A : List ℤ) : (padZ K A).length = K := by
  unfold padZ; rw [List.length_take, List.length_append, List.length_replicate]; omega

theorem padZ_getD {K j : ℕ} (A : List ℤ) (h : j < K) : (padZ K A).getD j 0 = A.getD j 0 := by
  unfold padZ
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left h, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge j A.length with h' | h'
  · rw [List.getElem?_append_left h']
  · rw [List.getElem?_append_right h', List.getElem?_eq_none h', List.getElem?_replicate]
    split_ifs <;> rfl

/-! ## The index -/

/-- The shift from the binade of `1/2`: `p - 191` for the leading bit `p`, `z = a - c`. -/
def gGIdx (c : ℕ × ℕ × ℕ) (a : List ℕ) : Gen (ℕ × List ℕ) := do
  let p ⇐ Gen.noted "Cell of a = |x|*2^192 (8 limbs), 1/2 <= x < 33: centre c = 2^e*(1 + i/8)." <|
    Gen.noted "Returns the table index 8e + i and z = a - c*2^192. p = leading bit of a." <|
    gLg256 c.2.2 a
  let k191 ⇐ Gen.emit (.const (ow 191))
  let q ⇐ Gen.emit (.sub p k191)
  let l5 ⇐ Gen.noted "T = a >> 187, q = p - 191 = binade of x above 1/2" <|
    Gen.emit (.shr (a.getD 5 0) 27)
  let l6 ⇐ Gen.emit (.shl (a.getD 6 0) 5)
  let T ⇐ Gen.emit (.or l5 l6)
  let Tq ⇐ Gen.emit (.shrv T q)
  let k16 ⇐ Gen.noted "i = round(8*(x/2^q - 1)), from the 4 bits below the leading one" <|
    Gen.emit (.const (ow 16))
  let v ⇐ Gen.emit (.sub Tq k16)
  let v1 ⇐ Gen.emit (.add v c.2.1)
  let i ⇐ Gen.emit (.shr v1 1)
  let is8 ⇐ Gen.noted "i = 8 is the first centre of the next binade: e = q + i/8, i' = i mod 8" <|
    Gen.emit (.shr i 3)
  let e ⇐ Gen.emit (.add q is8)
  let k7 ⇐ Gen.emit (.const (ow 7))
  let i' ⇐ Gen.emit (.and i k7)
  let e8 ⇐ Gen.emit (.shl e 3)
  let idx ⇐ Gen.emit (.add e8 i')
  let k8 ⇐ Gen.noted "\nc*2^192 = (8 + i')*2^(e + 188): cw = c*2^32 as a 64-bit word," <|
    Gen.noted "that is, two limbs" <|
    Gen.emit (.const (ow 8))
  let w ⇐ Gen.emit (.add k8 i')
  let k28 ⇐ Gen.emit (.const (ow 28))
  let s ⇐ Gen.emit (.add e k28)
  let cw ⇐ Gen.emit (.shlv w s)
  let c5 ⇐ Gen.emit (.and cw c.1)
  let c6 ⇐ Gen.emit (.shr cw 32)
  let z ⇐ gSSub c a [c.2.2, c.2.2, c.2.2, c.2.2, c.2.2, c5, c6, c.2.2]
  return (idx, z)

/-- The index and `z` from the leading bit and the words of the program. -/
private theorem gIdx_words {a p : ℕ} (h1 : 2 ^ 191 ≤ a) (h2 : a < 33 * 2 ^ 192)
    (hp : Nat.log2 a = p) :
    ∃ q T v i : ℕ, q = p - 191 ∧ 191 ≤ p ∧ q ≤ 6 ∧
      T = a / 2 ^ 160 % 2 ^ 32 / 2 ^ 27 + a / 2 ^ 192 % 2 ^ 32 * 2 ^ 5 ∧ T < 2 ^ 11 ∧
      16 ≤ T / 2 ^ q ∧ v = T / 2 ^ q - 16 ∧ v < 16 ∧ i = (v + 1) / 2 ∧
      (gIdx a).1 = 8 * (q + i / 8) + i % 8 ∧
      (gIdx a).2 = (a : ℤ) - ((8 + i % 8) * 2 ^ (q + i / 8 + 188) : ℕ) := by
  have ha : a ≠ 0 := by omega
  have hlo : 2 ^ p ≤ a := hp ▸ Nat.log2_self_le ha
  have hhi : a < 2 ^ (p + 1) := hp ▸ Nat.lt_log2_self
  have hp1 : 191 ≤ p := hp ▸ (Nat.le_log2 ha).2 h1
  have hp2 : p < 198 := hp ▸ (Nat.log2_lt ha).2 (lt_of_lt_of_le h2 (by norm_num))
  set q := p - 191 with hq
  have hpq : p = q + 191 := by omega
  have hq6 : q ≤ 6 := by omega
  have hT : a / 2 ^ 160 % 2 ^ 32 / 2 ^ 27 + a / 2 ^ 192 % 2 ^ 32 * 2 ^ 5 = a / 2 ^ 187 := by
    have h3 : a / 2 ^ 192 < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le h2 (by norm_num)
    omega
  have hdiv : a / 2 ^ 187 / 2 ^ q = a / 2 ^ (p - 4) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  have h16 : 16 ≤ a / 2 ^ (p - 4) := by
    rw [Nat.le_div_iff_mul_le (by positivity), show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add,
      show 4 + (p - 4) = p by omega]
    exact hlo
  have h32 : a / 2 ^ (p - 4) < 32 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), show (32 : ℕ) = 2 ^ 5 by norm_num, ← Nat.pow_add,
      show 5 + (p - 4) = p + 1 by omega]
    exact hhi
  have hT11 : a / 2 ^ 187 < 2 ^ 11 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le h2 (by norm_num)
  refine ⟨q, a / 2 ^ 187, a / 2 ^ 187 / 2 ^ q - 16, (a / 2 ^ 187 / 2 ^ q - 16 + 1) / 2, rfl,
    hp1, hq6, hT.symm, hT11, by rw [hdiv]; exact h16, rfl, by rw [hdiv]; omega, rfl, ?_⟩
  set i := (a / 2 ^ 187 / 2 ^ q - 16 + 1) / 2 with hi
  have hi8 : i ≤ 8 := by rw [hi, hdiv]; omega
  have hgi : gIdx a = (8 * (if i = 8 then p + 1 - 191 else p - 191) + (if i = 8 then 0 else i),
      (a : ℤ) - ((8 + if i = 8 then 0 else i) *
        2 ^ ((if i = 8 then p + 1 - 191 else p - 191) + 188) : ℕ)) := by
    unfold gIdx
    simp only [hp]
    rw [← hdiv, ← hi]
  have e1 : (if i = 8 then p + 1 - 191 else p - 191) = q + i / 8 := by
    split_ifs with h
    · omega
    · omega
  have e2 : (if i = 8 then 0 else i) = i % 8 := by split_ifs <;> omega
  rw [hgi, e1, e2]
  exact ⟨rfl, rfl⟩

theorem gGIdx_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {a : List ℕ} {A : ℕ} (h1 : 2 ^ 191 ≤ A)
    (h2 : A < 33 * 2 ^ 192) :
    Spec ρ₀ (gGIdx c a) (fun vs => Cst vs c ∧ LV vs a 8 A)
      (fun o vs => Has vs o.1 (ow (gIdx A).1) ∧ SV vs o.2 (gIdx A).2) := by
  obtain ⟨q, T, v, i, hq, hp1, hq6, hT, hT11, h16, hv, hv16, hi, hg1, hg2⟩ :=
    gIdx_words h1 h2 rfl
  set p := Nat.log2 A with hp
  have hi8 : i ≤ 8 := by omega
  have hzb : |(gIdx A).2| < 2 ^ 255 := by
    rw [hg2, abs_lt]
    have hb : (8 + i % 8) * 2 ^ (q + i / 8 + 188) ≤ 16 * 2 ^ 195 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have ha : A < 2 ^ 200 := lt_of_lt_of_le h2 (by norm_num)
    constructor <;> omega
  unfold gGIdx
  refine Spec.start fun vs0 ⟨hc, ha⟩ => ?_
  refine Spec.gen_step (gLg256_spec ρ₀ (zr := c.2.2) (a := a) (A := A))
    (fun vs hv => ⟨hc.2.2.mono hv, ha.mono hv⟩) fun pw vs1 e1 hpw => ?_
  rw [← hp] at hpw
  have hp198 : p < 198 := by omega
  refine Spec.emit_step (w := ow 191) (fun _ _ => rfl) fun k191 vs2 e2 h191 => ?_
  refine Spec.emit_step (w := ow q)
    (fun vs hx => by
      rw [sem_sub (hpw.mono (by ext_tac)) (h191.mono hx), ow_sub hp1 (by omega), ← hq])
    fun qw vs3 e3 hqw => ?_
  have h5 := ha.limb (k := 5) (by norm_num)
  have h6 := ha.limb (k := 6) (by norm_num)
  rw [show 32 * 5 = 160 by norm_num] at h5
  rw [show 32 * 6 = 192 by norm_num] at h6
  refine Spec.emit_step (w := ow (A / 2 ^ 160 % 2 ^ 32 / 2 ^ 27))
    (fun vs hx => by rw [sem_shr (h5.mono (by ext_tac)), ow_shr (by omega)])
    fun l5 vs4 e4 hl5 => ?_
  refine Spec.emit_step (w := ow (A / 2 ^ 192 % 2 ^ 32 * 2 ^ 5))
    (fun vs hx => by rw [sem_shl (h6.mono (by ext_tac)), ow_shl]) fun l6 vs5 e5 hl6 => ?_
  refine Spec.emit_step (w := ow T)
    (fun vs hx => by
      rw [sem_or (hl5.mono (by ext_tac)) (hl6.mono hx), hT]
      refine BitVec.eq_of_toNat_eq ?_
      have hx1 : A / 2 ^ 160 % 2 ^ 32 / 2 ^ 27 < 2 ^ 5 := by omega
      have hx2 : A / 2 ^ 192 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
      rw [BitVec.toNat_or, ow_toNat (by omega), ow_toNat (by omega), ow_toNat (by omega),
        Nat.lor_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx1]
      omega)
    fun Tw vs6 e6 hTw => ?_
  have hTq : T / 2 ^ q < 2 ^ 11 := lt_of_le_of_lt (Nat.div_le_self _ _) hT11
  refine Spec.emit_step (w := ow (T / 2 ^ q))
    (fun vs hx => by
      rw [sem_shrv (hTw.mono hx) (hqw.mono (by ext_tac)), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ow_shr (by omega)])
    fun Tqw vs7 e7 hTqw => ?_
  refine Spec.emit_step (w := ow 16) (fun _ _ => rfl) fun k16 vs8 e8 h16w => ?_
  refine Spec.emit_step (w := ow v)
    (fun vs hx => by
      rw [sem_sub (hTqw.mono (by ext_tac)) (h16w.mono hx), ow_sub h16 (by omega), ← hv])
    fun vw vs9 e9 hvw => ?_
  have h1w : Has vs0 c.2.1 (ow 1) := hc.2.1
  refine Spec.emit_step (w := ow (v + 1))
    (fun vs hx => by rw [sem_add (hvw.mono hx) (h1w.mono (by ext_tac)), ow_add])
    fun v1 vs10 e10 hv1 => ?_
  refine Spec.emit_step (w := ow i)
    (fun vs hx => by rw [sem_shr (hv1.mono hx), ow_shr (by omega), pow_one, ← hi])
    fun iw vs11 e11 hiw => ?_
  refine Spec.emit_step (w := ow (i / 8))
    (fun vs hx => by rw [sem_shr (hiw.mono hx), ow_shr (by omega)]; rfl)
    fun is8 vs12 e12 his8 => ?_
  refine Spec.emit_step (w := ow (q + i / 8))
    (fun vs hx => by rw [sem_add (hqw.mono (by ext_tac)) (his8.mono hx), ow_add])
    fun ew vs13 e13 hew => ?_
  refine Spec.emit_step (w := ow 7) (fun _ _ => rfl) fun k7 vs14 e14 h7 => ?_
  refine Spec.emit_step (w := ow (i % 8))
    (fun vs hx => by
      rw [sem_and (hiw.mono (by ext_tac)) (h7.mono hx), show (7 : ℕ) = 2 ^ 3 - 1 by norm_num,
        ow_and (by omega) (by norm_num)]
      rfl)
    fun i' vs15 e15 hi' => ?_
  refine Spec.emit_step (w := ow ((q + i / 8) * 2 ^ 3))
    (fun vs hx => by rw [sem_shl (hew.mono (by ext_tac)), ow_shl]) fun e8w vs16 e16 he8 => ?_
  refine Spec.emit_step (w := ow (gIdx A).1)
    (fun vs hx => by
      rw [sem_add (he8.mono hx) (hi'.mono (by ext_tac)), ow_add, hg1]
      exact congrArg ow (by omega))
    fun idx vs17 e17 hidx => ?_
  refine Spec.emit_step (w := ow 8) (fun _ _ => rfl) fun k8 vs18 e18 h8 => ?_
  refine Spec.emit_step (w := ow (8 + i % 8))
    (fun vs hx => by rw [sem_add (h8.mono hx) (hi'.mono (by ext_tac)), ow_add])
    fun ww vs19 e19 hww => ?_
  refine Spec.emit_step (w := ow 28) (fun _ _ => rfl) fun k28 vs20 e20 h28 => ?_
  refine Spec.emit_step (w := ow (q + i / 8 + 28))
    (fun vs hx => by rw [sem_add (hew.mono (by ext_tac)) (h28.mono hx), ow_add])
    fun sw vs21 e21 hsw => ?_
  set C := (8 + i % 8) * 2 ^ (q + i / 8 + 28) with hC
  have hCb : C < 2 ^ 64 := by
    have : C ≤ 16 * 2 ^ 35 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  refine Spec.emit_step (w := ow C)
    (fun vs hx => by
      rw [sem_shlv (hww.mono (by ext_tac)) (hsw.mono hx),
        ow_toNat (show q + i / 8 + 28 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show q + i / 8 + 28 < 64 by omega), ow_shl])
    fun cw vs22 e22 hcw => ?_
  have hm : Has vs0 c.1 (ow (2 ^ 32 - 1)) := hc.1
  refine Spec.emit_step (w := ow (C % 2 ^ 32))
    (fun vs hx => by
      rw [sem_and (hcw.mono hx) (hm.mono (by ext_tac)), ow_and hCb (by norm_num)])
    fun c5 vs23 e23 hc5 => ?_
  refine Spec.emit_step (w := ow (C / 2 ^ 32))
    (fun vs hx => by rw [sem_shr (hcw.mono (by ext_tac)), ow_shr hCb]) fun c6 vs24 e24 hc6 => ?_
  have hz0 : Has vs24 c.2.2 0 := hc.2.2.mono (by ext_tac)
  have hL : LV vs24 [c.2.2, c.2.2, c.2.2, c.2.2, c.2.2, c5, c6, c.2.2] 8 (C * 2 ^ 160) := by
    have z5 := LV.zeros hz0 5
    have a5 := LV.single (hc5.mono e24) (Nat.mod_lt _ (by positivity))
    have a6 := LV.single hc6 (x := C / 2 ^ 32) (by omega)
    have z1 := LV.zeros hz0 1
    have hAll := z5.append (a5.append (a6.append z1))
    refine hAll.eq ?_
    rw [show 32 * 5 = 160 by norm_num, show 32 * 1 = 32 from rfl, Nat.mul_zero, Nat.add_zero,
      Nat.zero_add]
    have := Nat.mod_add_div C (2 ^ 32)
    omega
  have hCv : C * 2 ^ 160 = (8 + i % 8) * 2 ^ (q + i / 8 + 188) := by
    rw [hC, Nat.mul_assoc, ← Nat.pow_add]
  have hCn : C * 2 ^ 160 < 2 ^ 255 := by
    have : C * 2 ^ 160 < 2 ^ 64 * 2 ^ 160 := Nat.mul_lt_mul_of_pos_right hCb (by positivity)
    exact lt_of_lt_of_le this (by norm_num)
  have hAn : A < 2 ^ 255 := lt_of_lt_of_le h2 (by norm_num)
  have hsub : |(A : ℤ) - (C * 2 ^ 160 : ℕ)| < 2 ^ 255 := by rw [hCv, ← hg2]; exact hzb
  have hA24 : SV vs24 a (A : ℤ) := SV.ofNat (ha.mono (by ext_tac)) hAn
  refine Spec.gen_step (gSSub_spec ρ₀ (c := c) (a := (A : ℤ)) (b := (C * 2 ^ 160 : ℕ)) hsub)
    (fun vs hx => ⟨hc.mono (by ext_tac), hA24.mono hx, (SV.ofNat hL hCn).mono hx⟩)
    fun z vs25 e25 hz => ?_
  refine Spec.ret fun vs hx => ⟨hidx.mono (by ext_tac), (hz.mono hx).eq ?_⟩
  rw [hg2, hCv]

/-! ## The cells -/

/-- The table of all cells' coefficients, 37 per cell. -/
def gTab : List (BitVec 64) :=
  coefTab (F64.CR.AccData.gcells.map fun g => padZ 37 g.A) 37 16384

private theorem cell_coeffs :
    (F64.CR.AccData.gcells.all fun g =>
      decide (g.A.length ≤ 37) && decide (mbnd (padZ 37 g.A) < 2 ^ 254)) = true := by
  decide +kernel

/-- `gEval` from the 8 limbs `a`. -/
def gCellW (c : ℕ × ℕ × ℕ) (a : List ℕ) : Gen (List ℕ) := do
  let p ⇐ gGIdx c a
  let s ⇐ Gen.noted "\nHorner's scheme in z (sign, magnitude) over the cell's 37 coefficients;" <|
    Gen.noted "each cell takes 37 * 8 = 296 table words" <|
    gAbs c p.2
  let k ⇐ Gen.emit (.const (ow 296))
  let base ⇐ Gen.emit (.mul p.1 k)
  gFhor c gTab base s.1 s.2 0 36

theorem gEval_word_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {a : List ℕ} {A : ℕ} (h1 : 2 ^ 191 ≤ A)
    (h2 : A < 33 * 2 ^ 192) (hidx : (gIdx A).1 < 49) (hz : (gIdx A).2.natAbs ≤ 2 ^ 192) :
    Spec ρ₀ (gCellW c a) (fun vs => Cst vs c ∧ LV vs a 8 A)
      (fun o vs => SV vs o (Mathri.Lgamma.gEval A)) := by
  set g := F64.CR.AccData.gcells.getD (gIdx A).1 ⟨0, 0, [], 0, 0, 0, 0, 0⟩ with hg
  have hlen : F64.CR.AccData.gcells.length = 49 := rfl
  have hmem : g ∈ F64.CR.AccData.gcells := by
    rw [hg, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hco := List.all_eq_true.1 cell_coeffs g hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
  obtain ⟨hgl, hmb⟩ := hco
  have hval : Mathri.Lgamma.gEval A = fhor (gIdx A).2 (padZ 37 g.A) := by
    rw [fhor_padZ _ hgl]; rfl
  have htl : gTab.length = 16384 := coefTab_length _ _ _
  have hrows : (F64.CR.AccData.gcells.map fun g => padZ 37 g.A).length = 49 := by
    rw [List.length_map, hlen]
  have hrow : (F64.CR.AccData.gcells.map fun g => padZ 37 g.A).getD (gIdx A).1 [] = padZ 37 g.A :=
      by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map, hg,
      List.getD_eq_getElem _ _ (by omega)]
  unfold gCellW
  refine Spec.start fun vs0 ⟨hc, ha⟩ => ?_
  refine Spec.gen_step (gGIdx_spec ρ₀ (c := c) (a := a) h1 h2)
    (fun vs hx => ⟨hc.mono hx, ha.mono hx⟩) fun p vs1 e1 ⟨hp1, hp2⟩ => ?_
  refine Spec.gen_step (gAbs_spec ρ₀ (c := c) (x := p.2) (a := (gIdx A).2))
    (fun vs hx => ⟨hc.mono (by ext_tac), hp2.mono hx⟩) fun s vs2 e2 ⟨hs1, hs2⟩ => ?_
  refine Spec.emit_step (w := ow 296) (fun _ _ => rfl) fun k vs3 e3 hk => ?_
  refine Spec.emit_step (w := ow ((gIdx A).1 * 296))
    (fun vs hx => by rw [sem_mul (hp1.mono (by ext_tac)) (hk.mono hx), ow_mul])
    fun base vs4 e4 hbase => ?_
  have hB : (ow ((gIdx A).1 * 296)).toNat = (gIdx A).1 * 296 := ow_toNat (by omega)
  refine Spec.last (gFhor_spec ρ₀ (c := c) (ws := gTab) (coefTab_lt _ _ _) (by omega)
      (base := base) (sz := s.1) (B := ow ((gIdx A).1 * 296)) (az := s.2) hz (padZ 37 g.A) 36 0
      (padZ_length _ _) (by omega) (fun j hj => ?_) hmb)
    (fun vs hx => ⟨hc.mono (by ext_tac), hbase.mono hx, hs1.mono (by ext_tac),
      hs2.mono (by ext_tac)⟩)
    fun H vs _ h => h.eq hval.symm
  rw [hB, show (gIdx A).1 * 296 + 0 + 8 * j = 8 * (37 * (gIdx A).1 + j) by ring]
  unfold gTab
  rw [coefTab_val _ (by omega) (by omega) (by rw [hrows]; norm_num), hrow]

/-- `log Γ` of a cell as the C function `lg_geval`. -/
def gCellC (a : List ℕ) : Gen (List ℕ) :=
  Gen.call "lg_geval" .dontCare (8 + 0)
    (do
      let c ⇐ gCst
      gCellW c (List.range' 0 8)) (a ++ [])
    (params := ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"])

theorem gCellC_spec (ρ₀ : Env Γ₀) {a : List ℕ} {A : ℕ} (hal : a.length = 8) (h1 : 2 ^ 191 ≤ A)
    (h2 : A < 33 * 2 ^ 192)
    (hidx : (gIdx A).1 < 49) (hz : (gIdx A).2.natAbs ≤ 2 ^ 192)
    (hb : |Mathri.Lgamma.gEval A| < 2 ^ 255) :
    Spec ρ₀ (gCellC a) (fun vs => LV vs a 8 A) (fun o vs => SV vs o (Mathri.Lgamma.gEval A)) := by
  unfold gCellC
  have hbody : Spec (Γ₀ := []) .nil (do
      let c ← gCst
      gCellW c (List.range' 0 8))
      (fun vs => LV vs (List.range' 0 8) 8 A ∧ LV vs (List.range' 8 0) 0 0)
      (fun r vs => LV vs r 8 (w256 (Mathri.Lgamma.gEval A))) := by
    refine Spec.start fun vs0 ⟨ha, _⟩ => ?_
    refine Spec.gen_step (gCst_spec (Γ₀ := []) .nil) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    exact Spec.last (gEval_word_spec (Γ₀ := []) .nil (c := c) (a := List.range' 0 8) h1 h2 hidx hz)
      (fun vs hx => ⟨hc.mono hx, ha.mono (by ext_tac)⟩) fun _ _ _ h => h.1
  refine (call2_spec ρ₀ (name := "lg_geval") (hint := .dontCare) (na := 8) (nb := 0) (m := 8)
      (va := A) (vb := 0) hbody (a := a) (b := []) hal rfl).conseq
    (fun vs h => ⟨h, ⟨by simp [Limbs], rfl, rfl⟩⟩) fun r vs h => ⟨h, hb⟩

end Mathri.Lgamma
