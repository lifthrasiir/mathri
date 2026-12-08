/-
The accurate path of the correctly rounded binary64 `log2` as a straight-line word program
(`Mathri.IR.Lin`), proved to compute the Nat model `Mathri.Log2.l64Acc`.

This file: words as `BitVec.ofNat` of natural numbers (`ow_add` and the like), tables of limbs
(`limbTab`), the reduction (`gRed`: the words of `k + 2048`, `j` and `Z` of `l64AccRed`) and `w`
(`gW`: from `Z` and the two limbs of `Rn[j]`, the 4 limbs of `a = |w|·2^128` and the word of the
sign of `w`, through the 4 limbs of `P = Z·Rn[j]`).
-/
import Mathri.Exp2.F64.CR.LinKernel
import Mathri.Log2.F64.CR.Acc

namespace Mathri.Log2

open Mathri.IR Mathri.IR.Lin Mathri.Exp2

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000

/-! ## Words of natural numbers -/

/-- The word of a natural number, modulo `2^64`. -/
abbrev ow (n : ℕ) : BitVec 64 := BitVec.ofNat 64 n

theorem ow_toNat {n : ℕ} (h : n < 2 ^ 64) : (ow n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ow_add (a b : ℕ) : ow a + ow b = ow (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.add_mod]

theorem ow_mul (a b : ℕ) : ow a * ow b = ow (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

theorem ow_sub {a b : ℕ} (hb : b ≤ a) (ha : a < 2 ^ 64) : ow a - ow b = ow (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ow_toNat ha, ow_toNat (by omega)]; exact hb),
    ow_toNat ha, ow_toNat (by omega), ow_toNat (by omega)]

theorem ow_shr {a : ℕ} (ha : a < 2 ^ 64) (s : ℕ) : ow a >>> s = ow (a / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ow_toNat ha,
    ow_toNat (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem ow_shl (a s : ℕ) : ow a <<< s = ow (a * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod,
    Nat.mod_mod, ← Nat.mul_mod]

theorem ow_and {a : ℕ} (ha : a < 2 ^ 64) {k : ℕ} (hk : k < 64) : ow a &&& ow (2 ^ k - 1) = ow (a % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hk.le
  rw [BitVec.toNat_and, ow_toNat ha, ow_toNat (by omega), Nat.and_two_pow_sub_one_eq_mod,
    ow_toNat (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) this)]

theorem ow_and32 {a : ℕ} (ha : a < 2 ^ 64) : ow a &&& 0xffffffff = ow (a % 2 ^ 32) :=
  ow_and ha (k := 32) (by norm_num)

theorem ow_sel {c : ℕ} (hc : c < 2 ^ 64) {α : Type} (x y : α) :
    (if 0 < (ow c).toNat then x else y) = if 0 < c then x else y := by
  rw [ow_toNat hc]

theorem ow_ltu {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (ow a).toNat < (ow b).toNat then (1 : BitVec 64) else 0) = ow (if a < b then 1 else 0) := by
  rw [ow_toNat ha, ow_toNat hb]; split_ifs <;> rfl

theorem lval_cons (vs : List (BitVec 64)) (i : ℕ) (l : List ℕ) :
    lval vs (i :: l) = (vs.getD i 0).toNat + 2 ^ 32 * lval vs l := rfl

/-! ## Tables of limbs -/

/-- The table `A` in limbs, `k` an entry, `N` words (zeros past the end of `A`): the printer wants
a power of two. -/
def limbTab (A : List ℕ) (k N : ℕ) : List (BitVec 64) :=
  (List.range N).map fun i => ow (A.getD (i / k) 0 / 2 ^ (32 * (i % k)) % 2 ^ 32)

theorem limbTab_length (A : List ℕ) (k N : ℕ) : (limbTab A k N).length = N := by simp [limbTab]

theorem limbTab_lt (A : List ℕ) (k N : ℕ) : ∀ w ∈ limbTab A k N, w.toNat < 2 ^ 32 := by
  intro w hw
  simp only [limbTab, List.mem_map, List.mem_range] at hw
  obtain ⟨i, -, rfl⟩ := hw
  rw [BitVec.toNat_ofNat]; omega

theorem limbTab_val (A : List ℕ) {n k N i : ℕ} (hi : i < n) (hN : n * k ≤ N) :
    wsVal (limbTab A k N) (k * i) k = A.getD i 0 % 2 ^ (32 * k) :=
  wsVal_digits fun l hl => by
    have hk : 0 < k := by omega
    have hlt : k * i + l < N := by
      have : k * i + k ≤ k * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
      rw [Nat.mul_comm n] at hN; omega
    rw [limbTab, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      show (k * i + l) / k = i by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hl, Nat.zero_add],
      show (k * i + l) % k = l by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]]

/-! ## The reduction -/

/-- The first half of the reduction, from the word `xb` of `W`: the words of `ix`, `kk`, `k + 2048`
and `j`. -/
def gRedA (xb : ℕ) : Gen (ℕ × ℕ × ℕ × ℕ) := do
  let cM ← Gen.emit (.const (ow (2 ^ 63 - 1)))
  let ix ← Gen.emit (.and xb cM)
  let sc ← Gen.emit (.shr xb 63)
  let cA ← Gen.emit (.const (ow 7201068154180949))
  let u ← Gen.emit (.add ix cA)
  let kk ← Gen.emit (.shr u 52)
  let c1024 ← Gen.emit (.const (ow 1024))
  let c52 ← Gen.emit (.const (ow 52))
  let k1 ← Gen.emit (.add kk c1024)
  let k2 ← Gen.emit (.mul c52 sc)
  let K ← Gen.emit (.sub k1 k2)
  let j1 ← Gen.emit (.shr u 45)
  let c127 ← Gen.emit (.const (ow (2 ^ 7 - 1)))
  let j ← Gen.emit (.and j1 c127)
  return (ix, kk, K, j)

/-- The second half of the reduction, from the words of `ix` and `kk`: the word of `Z`. -/
def gRedB (ix kk : ℕ) : Gen ℕ := do
  let c62 ← Gen.emit (.const (ow (2 ^ 62)))
  let t1 ← Gen.emit (.add ix c62)
  let t2 ← Gen.emit (.shl kk 52)
  let zw ← Gen.emit (.sub t1 t2)
  let cm52 ← Gen.emit (.const (ow (2 ^ 52 - 1)))
  let m1 ← Gen.emit (.and zw cm52)
  let c252 ← Gen.emit (.const (ow (2 ^ 52)))
  let m ← Gen.emit (.add c252 m1)
  let b1 ← Gen.emit (.shr zw 52)
  let c1 ← Gen.emit (.const (ow (2 ^ 1 - 1)))
  let b ← Gen.emit (.and b1 c1)
  let m2 ← Gen.emit (.shl m 1)
  Gen.emit (.sel b m2 m)

/-- The reduction, from the word `xb` of `W`: the words of `k + 2048`, `j` and `Z`. -/
def gRed (xb : ℕ) : Gen (ℕ × ℕ × ℕ) := do
  let a ← gRedA xb
  let Z ← gRedB a.1 a.2.1
  return (a.2.2.1, a.2.2.2, Z)

theorem l64AccRed_bounds (W : ℕ) :
    (l64AccRed W).1 < 2 ^ 13 ∧ (l64AccRed W).2.1 < 128 ∧ (l64AccRed W).2.2 < 2 ^ 54 := by
  unfold l64AccRed
  dsimp only
  refine ⟨?_, Nat.mod_lt _ (by norm_num), ?_⟩
  · have : W % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
    have : (W % 2 ^ 63 + 7201068154180949) / 2 ^ 52 < 2 ^ 12 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    omega
  · have : (ix : ℕ) → ix % 2 ^ 52 < 2 ^ 52 := fun _ => Nat.mod_lt _ (by positivity)
    split_ifs <;> omega

theorem gRedA_spec (ρ₀ : Env Γ₀) {xb Wn : ℕ} (hW : Wn < 2 ^ 64) :
    Spec ρ₀ (gRedA xb) (fun vs => Has vs xb (ow Wn))
      (fun o vs => Has vs o.1 (ow (Wn % 2 ^ 63)) ∧
        Has vs o.2.1 (ow ((Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 52)) ∧
        Has vs o.2.2.1 (ow ((Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 52 + 1024 - 52 * (Wn / 2 ^ 63))) ∧
        Has vs o.2.2.2 (ow ((Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 45 % 2 ^ 7))) := by
  unfold gRedA
  refine Spec.start fun vs0 hx => ?_
  have hIX : Wn % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  have hKK : (Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 52 < 2 ^ 12 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hSC : Wn / 2 ^ 63 < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  refine Spec.emit_step (w := ow (2 ^ 63 - 1)) (fun _ _ => rfl) fun cM vs1 e1 hcM => ?_
  refine Spec.emit_step (w := ow (Wn % 2 ^ 63))
    (fun vs hv => by rw [sem_and (hx.mono (by ext_tac)) (hcM.mono (by ext_tac)), ow_and hW (by norm_num)])
    fun ix vs2 e2 hix => ?_
  refine Spec.emit_step (w := ow (Wn / 2 ^ 63))
    (fun vs hv => by rw [sem_shr (hx.mono (by ext_tac)), ow_shr hW]) fun sc vs3 e3 hsc => ?_
  refine Spec.emit_step (w := ow 7201068154180949) (fun _ _ => rfl) fun cA vs4 e4 hcA => ?_
  refine Spec.emit_step (w := ow (Wn % 2 ^ 63 + 7201068154180949))
    (fun vs hv => by rw [sem_add (hix.mono (by ext_tac)) (hcA.mono (by ext_tac)), ow_add])
    fun u vs5 e5 hu => ?_
  refine Spec.emit_step (w := ow ((Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 52))
    (fun vs hv => by rw [sem_shr (hu.mono (by ext_tac)), ow_shr (by omega)]) fun kk vs6 e6 hkk => ?_
  refine Spec.emit_step (w := ow 1024) (fun _ _ => rfl) fun c1024 vs7 e7 hc1024 => ?_
  refine Spec.emit_step (w := ow 52) (fun _ _ => rfl) fun c52 vs8 e8 hc52 => ?_
  refine Spec.emit_step (w := ow ((Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 52 + 1024))
    (fun vs hv => by rw [sem_add (hkk.mono (by ext_tac)) (hc1024.mono (by ext_tac)), ow_add])
    fun k1 vs9 e9 hk1 => ?_
  refine Spec.emit_step (w := ow (52 * (Wn / 2 ^ 63)))
    (fun vs hv => by rw [sem_mul (hc52.mono (by ext_tac)) (hsc.mono (by ext_tac)), ow_mul])
    fun k2 vs10 e10 hk2 => ?_
  refine Spec.emit_step
    (w := ow ((Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 52 + 1024 - 52 * (Wn / 2 ^ 63)))
    (fun vs hv => by rw [sem_sub (hk1.mono (by ext_tac)) (hk2.mono (by ext_tac)), ow_sub (by omega) (by omega)])
    fun K vs11 e11 hK => ?_
  refine Spec.emit_step (w := ow ((Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 45))
    (fun vs hv => by rw [sem_shr (hu.mono (by ext_tac)), ow_shr (by omega)]) fun j1 vs12 e12 hj1 => ?_
  refine Spec.emit_step (w := ow (2 ^ 7 - 1)) (fun _ _ => rfl) fun c127 vs13 e13 hc127 => ?_
  have hj1v : (Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 45 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  refine Spec.emit_step (w := ow ((Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 45 % 2 ^ 7))
    (fun vs hv => by
      rw [sem_and (hj1.mono (by ext_tac)) (hc127.mono (by ext_tac)), ow_and hj1v (by norm_num)])
    fun j vs14 e14 hj => ?_
  exact Spec.ret fun vs hv =>
    ⟨hix.mono (by ext_tac), hkk.mono (by ext_tac), hK.mono (by ext_tac), hj.mono hv⟩

theorem gRedB_spec (ρ₀ : Env Γ₀) {ix kk IX KK : ℕ} (hIX : IX < 2 ^ 63) (hKK : KK * 2 ^ 52 ≤ IX + 2 ^ 62) :
    Spec ρ₀ (gRedB ix kk) (fun vs => Has vs ix (ow IX) ∧ Has vs kk (ow KK))
      (fun o vs => Has vs o (ow ((2 ^ 52 + (IX + 2 ^ 62 - KK * 2 ^ 52) % 2 ^ 52) *
        (if (IX + 2 ^ 62 - KK * 2 ^ 52) / 2 ^ 52 % 2 = 1 then 2 else 1)))) := by
  unfold gRedB
  refine Spec.start fun vs0 ⟨hix, hkk⟩ => ?_
  set ZW := IX + 2 ^ 62 - KK * 2 ^ 52 with hZWd
  refine Spec.emit_step (w := ow (2 ^ 62)) (fun _ _ => rfl) fun c62 vs1 e1 hc62 => ?_
  refine Spec.emit_step (w := ow (IX + 2 ^ 62))
    (fun vs hv => by rw [sem_add (hix.mono (by ext_tac)) (hc62.mono (by ext_tac)), ow_add])
    fun t1 vs2 e2 ht1 => ?_
  refine Spec.emit_step (w := ow (KK * 2 ^ 52))
    (fun vs hv => by rw [sem_shl (hkk.mono (by ext_tac)), ow_shl]) fun t2 vs3 e3 ht2 => ?_
  refine Spec.emit_step (w := ow ZW)
    (fun vs hv => by rw [sem_sub (ht1.mono (by ext_tac)) (ht2.mono (by ext_tac)), ow_sub hKK (by omega)])
    fun zw vs4 e4 hzw => ?_
  refine Spec.emit_step (w := ow (2 ^ 52 - 1)) (fun _ _ => rfl) fun cm52 vs5 e5 hcm52 => ?_
  refine Spec.emit_step (w := ow (ZW % 2 ^ 52))
    (fun vs hv => by
      rw [sem_and (hzw.mono (by ext_tac)) (hcm52.mono (by ext_tac)), ow_and (by omega) (by norm_num)])
    fun m1 vs6 e6 hm1 => ?_
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun c252 vs7 e7 hc252 => ?_
  refine Spec.emit_step (w := ow (2 ^ 52 + ZW % 2 ^ 52))
    (fun vs hv => by rw [sem_add (hc252.mono (by ext_tac)) (hm1.mono (by ext_tac)), ow_add])
    fun m vs8 e8 hm => ?_
  refine Spec.emit_step (w := ow (ZW / 2 ^ 52))
    (fun vs hv => by rw [sem_shr (hzw.mono (by ext_tac)), ow_shr (by omega)]) fun b1 vs9 e9 hb1 => ?_
  refine Spec.emit_step (w := ow (2 ^ 1 - 1)) (fun _ _ => rfl) fun c1 vs10 e10 hc1 => ?_
  have hb1v : ZW / 2 ^ 52 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  refine Spec.emit_step (w := ow (ZW / 2 ^ 52 % 2 ^ 1))
    (fun vs hv => by rw [sem_and (hb1.mono (by ext_tac)) (hc1.mono (by ext_tac)), ow_and hb1v (by norm_num)])
    fun b vs11 e11 hb => ?_
  refine Spec.emit_step (w := ow ((2 ^ 52 + ZW % 2 ^ 52) * 2 ^ 1))
    (fun vs hv => by rw [sem_shl (hm.mono (by ext_tac)), ow_shl]) fun m2 vs12 e12 hm2 => ?_
  have hZ : (if 0 < ZW / 2 ^ 52 % 2 ^ 1 then ow ((2 ^ 52 + ZW % 2 ^ 52) * 2 ^ 1)
      else ow (2 ^ 52 + ZW % 2 ^ 52)) =
      ow ((2 ^ 52 + ZW % 2 ^ 52) * (if ZW / 2 ^ 52 % 2 = 1 then 2 else 1)) := by
    rcases Nat.mod_two_eq_zero_or_one (ZW / 2 ^ 52) with h | h <;> rw [pow_one, h] <;> norm_num
  exact Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by
      rw [sem_sel (hb.mono (by ext_tac)) (hm2.mono (by ext_tac)) (hm.mono (by ext_tac)), ow_sel (by omega),
        hZ], trivial⟩)
    (fun _ _ _ h => h.1)

/-- **The reduction as a word program.** -/
theorem gRed_spec (ρ₀ : Env Γ₀) {xb Wn : ℕ} (hW : Wn < 2 ^ 64) :
    Spec ρ₀ (gRed xb) (fun vs => Has vs xb (ow Wn))
      (fun o vs => Has vs o.1 (ow (l64AccRed Wn).1) ∧ Has vs o.2.1 (ow (l64AccRed Wn).2.1) ∧
        Has vs o.2.2 (ow (l64AccRed Wn).2.2)) := by
  have hR : l64AccRed Wn = ((Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 52 + 1024 - 52 * (Wn / 2 ^ 63),
      (Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 45 % 2 ^ 7,
      (2 ^ 52 + (Wn % 2 ^ 63 + 2 ^ 62 - (Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 52 * 2 ^ 52) % 2 ^ 52) *
        (if (Wn % 2 ^ 63 + 2 ^ 62 - (Wn % 2 ^ 63 + 7201068154180949) / 2 ^ 52 * 2 ^ 52) / 2 ^ 52 % 2 = 1
          then 2 else 1)) := by
    unfold l64AccRed; rfl
  rw [hR]
  unfold gRed
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gRedA_spec ρ₀ hW) (fun vs hv => hx.mono hv)
    fun a vs1 e1 ⟨hix, hkk, hK, hj⟩ => ?_
  have hIX : Wn % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  refine Spec.gen_step (gRedB_spec ρ₀ hIX (Nat.div_mul_le_self _ _ |>.trans (by omega)))
    (fun vs hv => ⟨hix.mono hv, hkk.mono hv⟩) fun Z vs2 e2 hZ => ?_
  exact Spec.ret fun vs hv => ⟨hK.mono (by ext_tac), hj.mono (by ext_tac), hZ.mono hv⟩

/-! ## `w` -/

/-- From the words of `j` and `Z`: the 4 limbs of `a = |w|·2^128` and the word of the sign of `w`
(`1` for `w < 0`). `mask` and `one` hold `2^32 - 1` and `1`. -/
def gW (mask one : ℕ) (Rn : List ℕ) (j Z : ℕ) : Gen (List ℕ × ℕ) := do
  let z0 ← Gen.emit (.and Z mask)
  let z1 ← Gen.emit (.shr Z 32)
  let b ← Gen.emit (.shl j 1)
  let R ← tabLimbs (limbTab Rn 2 256) b 0 2
  let P ← mulLimbs mask [z0, z1] R
  let c96 ← constLimbs (2 ^ 96) 4
  let dp ← subLimbs mask one P c96
  let dn ← subLimbs mask one c96 P
  let neg ← Gen.emit (.ltu (P.getD 3 0) one)
  let d ← selLimbs neg (dn.take 4) (dp.take 4)
  let zr ← Gen.emit (.const 0)
  return (zr :: d.take 3, neg)

theorem l64W_snd (P : ℕ) : (l64W P).2 = decide (P < 2 ^ 96) := by
  unfold l64W; split <;> simp_all

theorem l64W_bounds {P : ℕ} (h : (l64W P).1 ≤ 2 ^ 120) : P < 2 ^ 97 := by
  unfold l64W at h
  split_ifs at h with hp <;> omega

theorem ite_pos01 {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if 0 < (if c then 1 else 0 : ℕ) then a else b) = if c then a else b := by
  split_ifs <;> simp_all

/-- `|P - 2^96|·2^32` from the two differences. -/
theorem w_sel {PV Ldn Ldp : ℕ} (hP : PV < 2 ^ 97)
    (hdn : Ldn + PV = 79228162514264337593543950336 + 2 ^ (32 * 4))
    (hdp : Ldp + 79228162514264337593543950336 = PV + 2 ^ (32 * (0 + 1 + 1 + 2))) :
    (if PV / 2 ^ 96 < 1 then Ldn % 2 ^ (32 * 4) else Ldp % 2 ^ (32 * 4)) * 2 ^ 32 = (l64W PV).1 := by
  rw [show (79228162514264337593543950336 : ℕ) = 2 ^ 96 by norm_num] at hdn hdp
  rw [show 32 * (0 + 1 + 1 + 2) = 32 * 4 by norm_num] at hdp
  unfold l64W
  by_cases h : PV < 2 ^ 96
  · have hc : PV / 2 ^ 96 < 1 := by clear hdn hdp; rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    simp only [hc, h, ↓reduceIte]
    rw [show Ldn = (2 ^ 96 - PV) + 2 ^ (32 * 4) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hc : ¬ PV / 2 ^ 96 < 1 := by clear hdn hdp; rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    simp only [hc, h, ↓reduceIte]
    rw [show Ldp = (PV - 2 ^ 96) + 2 ^ (32 * 4) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- **`w` as a word program.** -/
theorem gW_spec (ρ₀ : Env Γ₀) {mask one : ℕ} {Rn : List ℕ} {j Z J Zv : ℕ}
    (hJ : J < 128) (hZv : Zv < 2 ^ 54) (hRn : Rn.getD J 0 < 2 ^ 64)
    (ha : (l64W (Zv * Rn.getD J 0)).1 ≤ 2 ^ 120) :
    Spec ρ₀ (gW mask one Rn j Z)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs j (ow J) ∧ Has vs Z (ow Zv))
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 4 ∧ lval vs o.1 = (l64W (Zv * Rn.getD J 0)).1 ∧
        Has vs o.2 (ow (if (l64W (Zv * Rn.getD J 0)).2 then 1 else 0))) := by
  unfold gW
  refine Spec.start fun vs0 ⟨hm, hone, hj, hZ⟩ => ?_
  refine Spec.emit_step (w := ow (Zv % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hZ.mono (by ext_tac)) (hm.mono (by ext_tac)), ow_and32 (by omega)])
    fun z0 vs1 e1 hz0 => ?_
  refine Spec.emit_step (w := ow (Zv / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hZ.mono (by ext_tac)), ow_shr (by omega)]) fun z1 vs2 e2 hz1 => ?_
  refine Spec.emit_step (w := ow (J * 2 ^ 1))
    (fun vs hv => by rw [sem_shl (hj.mono (by ext_tac)), ow_shl]) fun b vs3 e3 hb => ?_
  have vb : (ow (J * 2 ^ 1)).toNat = 2 * J := by rw [ow_toNat (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab Rn 2 256) (base := b) (b := ow (J * 2 ^ 1))
    (limbTab_lt Rn 2 256) 0 2 (by rw [vb, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun R vs4 e4 ⟨hR1, hR2, hR3⟩ => ?_
  rw [vb, Nat.add_zero, limbTab_val _ hJ (le_refl _), Nat.mod_eq_of_lt hRn] at hR3
  set RJ := Rn.getD J 0 with hRJ
  have hzz : Limbs vs4 [z0, z1] := by
    intro ix hix
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hix
    rcases hix with rfl | rfl
    · exact ⟨(hz0.mono (by ext_tac)).1, by rw [(hz0.mono (by ext_tac)).2, ow_toNat (by omega)]; omega⟩
    · exact ⟨(hz1.mono (by ext_tac)).1, by
        rw [(hz1.mono (by ext_tac)).2, ow_toNat (by omega)]
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega⟩
  have vzz : lval vs4 [z0, z1] = Zv := by
    simp only [lval]
    rw [(hz0.mono (by ext_tac)).2, (hz1.mono (by ext_tac)).2, ow_toNat (by omega),
      ow_toNat (by omega)]
    omega
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [z0, z1] R (by simp [hR2]))
    (fun vs hv => ⟨hm.mono (by ext_tac), hzz.mono hv, Limbs.mono hR1 hv⟩)
    fun P vs5 e5 ⟨hP1, hP2, hP3⟩ => ?_
  rw [lval_mono hzz e5, vzz, lval_mono hR1 e5, hR3] at hP3
  simp only [List.length_cons, List.length_nil, hR2] at hP2
  set PV := Zv * RJ with hPV
  have hP97 : PV < 2 ^ 97 := l64W_bounds ha
  refine Spec.gen_step (constLimbs_spec ρ₀ (2 ^ 96) 4) (fun _ _ => trivial)
    fun c96 vs6 e6 ⟨hc1, hc2, hc3⟩ => ?_
  norm_num only at hc3
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) P c96 (by rw [hc2, hP2]))
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hP1 (by ext_tac),
      Limbs.mono hc1 hv⟩)
    fun dp vs7 e7 ⟨hdp1, hdp2, hdp3⟩ => ?_
  rw [lval_mono hP1 (by ext_tac), hP3, lval_mono hc1 e7, hc3, hP2] at hdp3
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) c96 P (by rw [hc2, hP2]))
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hc1 (by ext_tac),
      Limbs.mono hP1 (by ext_tac)⟩)
    fun dn vs8 e8 ⟨hdn1, hdn2, hdn3⟩ => ?_
  rw [lval_mono hP1 (by ext_tac), hP3, lval_mono hc1 (by ext_tac), hc3, hc2] at hdn3
  have hP3h := limbs_has hP1 (k := 3) (by omega)
  have vP3 : (vs5.getD (P.getD 3 0) 0).toNat = PV / 2 ^ 96 := by
    rw [lval_limb hP1 (by omega), hP3, Nat.mod_eq_of_lt (by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)]
  refine Spec.emit_step (w := ow (if PV / 2 ^ 96 < 1 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hP3h.mono (by ext_tac)) (hone.mono (by ext_tac)), vP3,
        show (1 : BitVec 64).toNat = 1 from rfl]
      split_ifs <;> rfl)
    fun neg vs9 e9 hneg => ?_
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := neg) (w := ow (if PV / 2 ^ 96 < 1 then 1 else 0))
    (dn.take 4) (dp.take 4) (by simp [hdn2, hdp2, hc2, hP2]))
    (fun vs hv => ⟨hneg.mono hv, Limbs.mono (Limbs.take hdn1 4) (by ext_tac),
      Limbs.mono (Limbs.take hdp1 4) (by ext_tac)⟩)
    fun d vs10 e10 ⟨hd1, hd2, hd3⟩ => ?_
  simp only [List.length_take, hdn2, hc2] at hd2
  norm_num only at hd2
  -- `d = |P - 2^96|`
  have hneg' := l64W_snd PV
  have vd : lval vs10 d * 2 ^ 32 = (l64W PV).1 := by
    rw [hd3, lval_mono (Limbs.take hdn1 4) (by ext_tac), lval_take hdn1,
      lval_mono (Limbs.take hdp1 4) (by ext_tac), lval_take hdp1, ow_sel (c := if PV / 2 ^ 96 < 1 then 1 else 0) (by split_ifs <;> norm_num),
      ite_pos01]
    exact w_sel hP97 hdn3 hdp3
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs11 e11 hzr => ?_
  refine Spec.ret fun vs hv => ?_
  have hdt : Limbs vs (d.take 3) := Limbs.mono (Limbs.take hd1 3) (by ext_tac)
  refine ⟨Limbs.cons.2 ⟨⟨(hzr.mono hv).1, by rw [(hzr.mono hv).2]; decide⟩, hdt⟩,
    by simp [hd2], ?_, ?_⟩
  · rw [lval_cons, (hzr.mono hv).2, lval_mono (Limbs.take hd1 3) (by ext_tac), lval_take hd1,
      show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_add, ← vd]
    have : lval vs10 d < 2 ^ 96 := by
      have := vd ▸ ha; omega
    rw [Nat.mod_eq_of_lt (by norm_num; omega)]; ring
  · refine ⟨(hneg.mono (by ext_tac)).1, (hneg.mono (by ext_tac)).2.trans ?_⟩
    rw [hneg']
    by_cases h : PV < 2 ^ 96
    · simp
    · simp

end Mathri.Log2
