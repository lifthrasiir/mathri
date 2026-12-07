/-
The accurate path of the correctly rounded binary64 `sin` as a straight-line word program
(`Mathri.IR.Lin`), proved to compute the Nat model of `Mathri.Sin.F64.CR.AccRed` and `Mathri.Sin.F64.CR.AccKernel`.

This file: the reduction (`gRed`), from the word of `|x|`.
-/
import Mathri.IR.LinMul
import Mathri.Sin.F64.CR.AccKernel

namespace Mathri.Sin

open Mathri.IR Mathri.IR.Lin Mathri.Sin.F64.CR.AccTableData

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Tables -/

/-- `2^(32-r)` for `r < 32`. -/
def c64Pow : List (BitVec 64) := (List.range 32).map fun r => BitVec.ofNat 64 (2 ^ (32 - r))

theorem c64Pow_getD {r : ℕ} (hr : r < 32) : (c64Pow.getD r 0).toNat * 2 ^ r = 2 ^ 32 := by
  simp only [c64Pow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
    Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)), ← Nat.pow_add]
  congr 1; omega

/-! ## The arithmetic of the reduction -/

/-- The 288-bit window from the 10 limbs from `q` on, shifted right by `r`. -/
theorem c64_win (Bn q r : ℕ) (hr : r ≤ 32) :
    Bn / 2 ^ (32 * q) % 2 ^ (32 * 10) / 2 ^ r % 2 ^ (32 * 9) = Bn / 2 ^ (32 * q + r) % 2 ^ 288 := by
  rw [show (2 : ℕ) ^ (32 * 10) = 2 ^ r * 2 ^ (320 - r) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- Adding `2^279` modulo `2^288` touches the top limb only. -/
theorem c64_G (V : ℕ) :
    V % 2 ^ 256 + 2 ^ 256 * ((V / 2 ^ 256 % 2 ^ 32 + 2 ^ 23) % 2 ^ 32) = (V + 2 ^ 279) % 2 ^ 288 := by
  rw [show (2 : ℕ) ^ 288 = 2 ^ 256 * 2 ^ 32 by norm_num, Nat.mod_mul,
    show (2 : ℕ) ^ 279 = 2 ^ 256 * 2 ^ 23 by norm_num, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by positivity), Nat.mod_add_mod]

/-- The parts of `G = low + 2^256·g₈` (`low < 2^256`, `g₈ < 2^32`). -/
theorem c64_G_parts {low g8 : ℕ} (hl : low < 2 ^ 256) :
    (low + 2 ^ 256 * g8) / 2 ^ 280 = g8 / 2 ^ 24 ∧
      (low + 2 ^ 256 * g8) % 2 ^ 280 = low + 2 ^ 256 * (g8 % 2 ^ 24) := by
  have e : (2 : ℕ) ^ 280 = 2 ^ 256 * 2 ^ 24 := by norm_num
  constructor
  · rw [e, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl,
      Nat.zero_add]
  · rw [e, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, Nat.zero_add]

/-- The distance of `Gm = low + 2^256·(g₈ mod 2^24)` to `2^279`, from the bit 23 of `g₈`. -/
theorem c64_Gm {low g8 : ℕ} (hl : low < 2 ^ 256) :
    (low + 2 ^ 256 * (g8 % 2 ^ 24) < 2 ^ 279 ↔ g8 / 2 ^ 23 % 2 = 0) ∧
      (¬ low + 2 ^ 256 * (g8 % 2 ^ 24) < 2 ^ 279 →
        low + 2 ^ 256 * (g8 % 2 ^ 24) - 2 ^ 279 = low + 2 ^ 256 * (g8 % 2 ^ 23)) := by
  have h24 : g8 % 2 ^ 24 = g8 % 2 ^ 23 + 2 ^ 23 * (g8 / 2 ^ 23 % 2) := by
    rw [show (2 : ℕ) ^ 24 = 2 ^ 23 * 2 by norm_num, Nat.mod_mul]
  have h23 : g8 % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by positivity)
  have hb : g8 / 2 ^ 23 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rw [h24]
  constructor
  · constructor
    · intro h
      by_contra hne
      have : g8 / 2 ^ 23 % 2 = 1 := by omega
      rw [this] at h
      have : (2 : ℕ) ^ 256 * (g8 % 2 ^ 23 + 2 ^ 23 * 1) = 2 ^ 256 * (g8 % 2 ^ 23) + 2 ^ 279 := by ring
      omega
    · intro h
      rw [h]
      have : 2 ^ 256 * (g8 % 2 ^ 23) < 2 ^ 256 * 2 ^ 23 := Nat.mul_lt_mul_of_pos_left h23 (by positivity)
      have : (2 : ℕ) ^ 256 * 2 ^ 23 = 2 ^ 279 := by norm_num
      have : (2 : ℕ) ^ 256 = 2 ^ 279 / 2 ^ 23 := by norm_num
      omega
  · intro h
    have : g8 / 2 ^ 23 % 2 = 1 := by
      by_contra hne
      have h0 : g8 / 2 ^ 23 % 2 = 0 := by omega
      rw [h0] at h
      have : 2 ^ 256 * (g8 % 2 ^ 23) < 2 ^ 256 * 2 ^ 23 := Nat.mul_lt_mul_of_pos_left h23 (by positivity)
      have : (2 : ℕ) ^ 256 * 2 ^ 23 = 2 ^ 279 := by norm_num
      have : (2 : ℕ) ^ 256 = 2 ^ 279 / 2 ^ 23 := by norm_num
      omega
    rw [this]
    have : (2 : ℕ) ^ 256 * (g8 % 2 ^ 23 + 2 ^ 23 * 1) = 2 ^ 256 * (g8 % 2 ^ 23) + 2 ^ 279 := by ring
    omega

/-- A limb of a long integer, by position. -/
theorem lval_limb {vs : List (BitVec 64)} : ∀ {l : List ℕ} {k : ℕ}, Limbs vs l → k < l.length →
    (vs.getD (l.getD k 0) 0).toNat = lval vs l / 2 ^ (32 * k) % 2 ^ 32
  | ix :: l, 0, h, _ => by
      obtain ⟨⟨-, h1⟩, -⟩ := Limbs.cons.1 h
      simp only [List.getD_cons_zero, lval, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  | ix :: l, k + 1, h, hk => by
      obtain ⟨⟨-, h1⟩, h2⟩ := Limbs.cons.1 h
      simp only [List.getD_cons_succ, lval]
      rw [lval_limb h2 (by simpa using hk), Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (32 * k)),
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1,
        Nat.zero_add]

theorem bv_shr (x : BitVec 64) (n : ℕ) : (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv_and_mask (x : BitVec 64) (k : ℕ) (hk : k < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hk.le
    omega), Nat.and_two_pow_sub_one_eq_mod]

theorem Limbs.has_getD {vs : List (BitVec 64)} {l : List ℕ} {k : ℕ} (h : Limbs vs l) (hk : k < l.length) :
    Has vs (l.getD k 0) (vs.getD (l.getD k 0) 0) :=
  ⟨(h _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)).1, rfl⟩

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : ite c a b = a :=
  by simp [h]

theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : ite c a b = b :=
  by simp [h]

/-! ## The reduction program -/

/-- The reduction, from the word `xb` of `|x|`: the word of `j`, a word that is `0` when the reduced
argument is negative and `1` otherwise, and the 7 limbs of `f`. -/
def gRedB (Bn : ℕ) (xb : ℕ) : Gen (ℕ × ℕ × List ℕ) := do
  let mask ← Gen.emit (.const 0xffffffff)
  let one ← Gen.emit (.const 1)
  let e ← Gen.emit (.shr xb 52)
  let lo ← Gen.emit (.and xb mask)
  let h0 ← Gen.emit (.shr xb 32)
  let cm ← Gen.emit (.const 0xfffff)
  let h1 ← Gen.emit (.and h0 cm)
  let cb ← Gen.emit (.const 0x100000)
  let hi ← Gen.emit (.add h1 cb)
  let c2046 ← Gen.emit (.const 2046)
  let s ← Gen.emit (.sub c2046 e)
  let q ← Gen.emit (.shr s 5)
  let c31 ← Gen.emit (.const 31)
  let r ← Gen.emit (.and s c31)
  let p ← Gen.emit (.tab c64Pow r)
  let src ← tabLimbs (digitTab Bn 64) q 0 10
  let W ← shrWin mask p src
  let prod ← mulLimbs mask [lo, hi] W
  let c23 ← Gen.emit (.const 0x800000)
  let g8a ← Gen.emit (.add (prod.getD 8 0) c23)
  let g8 ← Gen.emit (.and g8a mask)
  let j ← Gen.emit (.shr g8 24)
  let b23 ← Gen.emit (.shr g8 23)
  let bit ← Gen.emit (.and b23 one)
  let c7f ← Gen.emit (.const 0x7fffff)
  let top ← Gen.emit (.and g8 c7f)
  let cff ← Gen.emit (.const 0xffffff)
  let gmt ← Gen.emit (.and g8 cff)
  let h279 ← constLimbs (2 ^ 279) 9
  let dn ← subLimbs mask one h279 (prod.take 8 ++ [gmt])
  let D ← selLimbs bit (prod.take 8 ++ [top]) (dn.take 9)
  let c256 ← Gen.emit (.const 256)
  let f ← shrWin mask c256 (D.drop 1)
  return (j, bit, f)

theorem gRedB_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) (Bn : ℕ) {xb e mant : ℕ} {X : BitVec 64}
    (hX : X.toNat = e * 2 ^ 52 + mant) (hmant : mant < 2 ^ 52) (he : 844 ≤ e) (he' : e ≤ 2046) :
    let R := c64RedB Bn e (mant + 2 ^ 52)
    Spec ρ₀ (gRedB Bn xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o.1 (BitVec.ofNat 64 R.1) ∧ Has vs o.2.1 (if R.2.1 then 0 else 1) ∧
        Limbs vs o.2.2 ∧ o.2.2.length = 7 ∧ lval vs o.2.2 = R.2.2) := by
  intro R
  unfold gRedB
  refine Spec.start fun vs0 hx => ?_
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hmask => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one vs3 e3 hone => ?_
  refine Spec.emit_step (w := X >>> 52) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 52)
    fun ie vs4 e4 hie => ?_
  refine Spec.emit_step (w := X &&& 0xffffffff)
    (fun vs hv => sem_and (hx.mono (by ext_tac)) (hmask.mono (by ext_tac))) fun lo vs5 e5 hlo => ?_
  refine Spec.emit_step (w := X >>> 32) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 32)
    fun h0 vs6 e6 hh0 => ?_
  refine Spec.emit_step (w := 0xfffff) (fun _ _ => rfl) fun cm vs7 e7 hcm => ?_
  refine Spec.emit_step (w := (X >>> 32) &&& 0xfffff)
    (fun vs hv => sem_and (hh0.mono (by ext_tac)) (hcm.mono (by ext_tac))) fun h1 vs8 e8 hh1 => ?_
  refine Spec.emit_step (w := 0x100000) (fun _ _ => rfl) fun cb vs9 e9 hcb => ?_
  refine Spec.emit_step (w := ((X >>> 32) &&& 0xfffff) + 0x100000)
    (fun vs hv => sem_add (hh1.mono (by ext_tac)) (hcb.mono (by ext_tac))) fun hi vs10 e10 hhi => ?_
  refine Spec.emit_step (w := 2046) (fun _ _ => rfl) fun c2046 vs11 e11 hc2046 => ?_
  refine Spec.emit_step (w := 2046 - (X >>> 52))
    (fun vs hv => sem_sub (hc2046.mono (by ext_tac)) (hie.mono (by ext_tac))) fun sI vs12 e12 hs => ?_
  refine Spec.emit_step (w := (2046 - (X >>> 52)) >>> 5) (fun vs hv => sem_shr (hs.mono (by ext_tac)) 5)
    fun q vs13 e13 hq => ?_
  refine Spec.emit_step (w := 31) (fun _ _ => rfl) fun c31 vs14 e14 hc31 => ?_
  refine Spec.emit_step (w := (2046 - (X >>> 52)) &&& 31)
    (fun vs hv => sem_and (hs.mono (by ext_tac)) (hc31.mono (by ext_tac))) fun rI vs15 e15 hr => ?_
  -- the exponent, the shift and its parts
  have hX52 : X.toNat / 2 ^ 52 = e := by
    rw [hX, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hmant, Nat.zero_add]
  have vE : (X >>> 52).toNat = e := by rw [bv_shr, hX52]
  set sr := 2046 - e with hsr
  have vS : (2046 - (X >>> 52)).toNat = sr := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, vE]; exact he'), vE]; rfl
  have vQ : ((2046 - (X >>> 52)) >>> 5).toNat = sr / 32 := by rw [bv_shr, vS]; rfl
  have vR : ((2046 - (X >>> 52)) &&& 31).toNat = sr % 32 := by
    rw [show (31 : BitVec 64) = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl, bv_and_mask _ _ (by norm_num), vS]
    norm_num
  refine Spec.emit_step (w := c64Pow.getD (sr % 32) 0) (fun vs hv => ?_) fun p vs16 e16 hp => ?_
  · simp only [Ins.sem]
    rw [(hr.mono (by ext_tac)).2, BitVec.toNat_setWidth, vR,
      Nat.mod_eq_of_lt (show sr % 32 < 2 ^ 32 by omega)]
    simp [c64Pow]
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := digitTab Bn 64) (base := q) (b := (2046 - (X >>> 52)) >>> 5)
    digitTab_lt 0 10 (by rw [vQ]; simp [digitTab]; omega) (by simp [digitTab]))
    (fun vs hv => hq.mono (by ext_tac)) fun src vs17 e17 ⟨hsrc1, hsrc2, hsrc3⟩ => ?_
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := mask) (p := p) (r := sr % 32)
    (P := c64Pow.getD (sr % 32) 0) (c64Pow_getD (by omega)) src)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hp.mono (by ext_tac), Limbs.mono hsrc1 hv⟩)
    fun W vs18 e18 ⟨hW1, hW2, hW3⟩ => ?_
  have vL : (X &&& 0xffffffff).toNat = X.toNat % 2 ^ 32 :=
    bv_and_mask X 32 (by norm_num)
  have vH : (((X >>> 32) &&& 0xfffff) + 0x100000).toNat = X.toNat / 2 ^ 32 % 2 ^ 20 + 2 ^ 20 := by
    rw [BitVec.toNat_add, show (0xfffff : BitVec 64) = BitVec.ofNat 64 (2 ^ 20 - 1) from rfl,
      bv_and_mask _ _ (by norm_num), bv_shr, show (0x100000 : BitVec 64).toNat = 2 ^ 20 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hlohi : Limbs vs18 [lo, hi] := by
    intro ix hix
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hix
    rcases hix with rfl | rfl
    · exact ⟨(hlo.mono (by ext_tac)).1, by rw [(hlo.mono (by ext_tac)).2, vL]; omega⟩
    · exact ⟨(hhi.mono (by ext_tac)).1, by rw [(hhi.mono (by ext_tac)).2, vH]; omega⟩
  have hWl : W.length = 9 := by rw [hW2, hsrc2]
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [lo, hi] W (by simp [hWl]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), hlohi.mono hv, Limbs.mono hW1 hv⟩)
    fun prod vs19 e19 ⟨hp1, hp2, hp3⟩ => ?_
  simp only [List.length_cons, List.length_nil, hWl] at hp2
  have hP8 := Limbs.has_getD hp1 (k := 8) (by omega)
  set P8 := vs19.getD (prod.getD 8 0) 0 with hP8def
  refine Spec.emit_step (w := 0x800000) (fun _ _ => rfl) fun c23 vs20 e20 hc23 => ?_
  refine Spec.emit_step (w := P8 + 0x800000)
    (fun vs hv => sem_add (hP8.mono (by ext_tac)) (hc23.mono (by ext_tac))) fun g8a vs21 e21 hg8a => ?_
  set G8 := (P8 + 0x800000) &&& 0xffffffff with hG8
  refine Spec.emit_step (w := G8)
    (fun vs hv => sem_and (hg8a.mono (by ext_tac)) (hmask.mono (by ext_tac))) fun g8 vs22 e22 hg8 => ?_
  refine Spec.emit_step (w := G8 >>> 24) (fun vs hv => sem_shr (hg8.mono (by ext_tac)) 24)
    fun j vs23 e23 hj => ?_
  refine Spec.emit_step (w := G8 >>> 23) (fun vs hv => sem_shr (hg8.mono (by ext_tac)) 23)
    fun b23 vs24 e24 hb23 => ?_
  refine Spec.emit_step (w := (G8 >>> 23) &&& 1)
    (fun vs hv => sem_and (hb23.mono (by ext_tac)) (hone.mono (by ext_tac))) fun bit vs25 e25 hbit => ?_
  refine Spec.emit_step (w := 0x7fffff) (fun _ _ => rfl) fun c7f vs26 e26 hc7f => ?_
  refine Spec.emit_step (w := G8 &&& 0x7fffff)
    (fun vs hv => sem_and (hg8.mono (by ext_tac)) (hc7f.mono (by ext_tac))) fun top vs27 e27 htop => ?_
  refine Spec.emit_step (w := 0xffffff) (fun _ _ => rfl) fun cff vs28 e28 hcff => ?_
  refine Spec.emit_step (w := G8 &&& 0xffffff)
    (fun vs hv => sem_and (hg8.mono (by ext_tac)) (hcff.mono (by ext_tac))) fun gmt vs29 e29 hgmt => ?_
  -- the values of the words so far
  have vG8 : G8.toNat < 2 ^ 32 := by
    have : G8.toNat = (P8 + 0x800000).toNat % 2 ^ 32 := bv_and_mask _ 32 (by norm_num)
    omega
  have vtop : (G8 &&& 0x7fffff).toNat = G8.toNat % 2 ^ 23 := bv_and_mask _ 23 (by norm_num)
  have vgmt : (G8 &&& 0xffffff).toNat = G8.toNat % 2 ^ 24 := bv_and_mask _ 24 (by norm_num)
  have hlow : Limbs vs29 (prod.take 8) := Limbs.mono (Limbs.take hp1 8) (by ext_tac)
  have hgm : Limbs vs29 (prod.take 8 ++ [gmt]) :=
    Limbs.append hlow (Limbs.of_has hgmt (by rw [vgmt]; omega))
  have hdp : Limbs vs29 (prod.take 8 ++ [top]) :=
    Limbs.append hlow (Limbs.of_has (htop.mono (by ext_tac)) (by rw [vtop]; omega))
  refine Spec.gen_step (constLimbs_spec ρ₀ (2 ^ 279) 9) (fun _ _ => trivial)
    fun h279 vs30 e30 ⟨hc1, hc2, hc3⟩ => ?_
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) h279 (prod.take 8 ++ [gmt])
    (by rw [hc2]; simp [hp2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hc1 hv, hgm.mono (by ext_tac)⟩)
    fun dn vs31 e31 ⟨hd1, hd2, hd3⟩ => ?_
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := bit) (w := (G8 >>> 23) &&& 1) (prod.take 8 ++ [top])
    (dn.take 9) (by simp [hp2, hd2, hc2]))
    (fun vs hv => ⟨hbit.mono (by ext_tac), hdp.mono (by ext_tac), Limbs.mono (Limbs.take hd1 9) hv⟩)
    fun D vs32 e32 ⟨hD1, hD2, hD3⟩ => ?_
  refine Spec.emit_step (w := 256) (fun _ _ => rfl) fun c256 vs33 e33 hc256 => ?_
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := mask) (p := c256) (r := 24) (P := 256) (by norm_num)
    (D.drop 1))
    (fun vs hv => ⟨hmask.mono (by ext_tac), hc256.mono hv, Limbs.mono (Limbs.drop hD1 1) (by ext_tac)⟩)
    fun f vs34 e34 ⟨hf1, hf2, hf3⟩ => ?_
  refine Spec.ret fun vs hv => ?_
  -- `m` from its two limbs
  set m := mant + 2 ^ 52 with hm
  have hm32 : X.toNat % 2 ^ 32 + 2 ^ 32 * (X.toNat / 2 ^ 32 % 2 ^ 20 + 2 ^ 20) = m := by
    have h1 : X.toNat / 2 ^ 32 % 2 ^ 20 = mant / 2 ^ 32 := by
      rw [hX, show e * 2 ^ 52 = 2 ^ 32 * (e * 2 ^ 20) by ring, Nat.add_comm,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : X.toNat % 2 ^ 32 = mant % 2 ^ 32 := by
      rw [hX, show e * 2 ^ 52 = 2 ^ 32 * (e * 2 ^ 20) by ring, Nat.add_comm, Nat.add_mul_mod_self_left]
    rw [h1, h2, Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, hm]
    norm_num
  have vm : lval vs19 [lo, hi] = m := by
    simp only [lval]
    rw [(hlo.mono (by ext_tac)).2, (hhi.mono (by ext_tac)).2, vL, vH, ← hm32]; ring
  -- the window
  have vW : lval vs19 W = Bn / 2 ^ sr % 2 ^ 288 := by
    rw [lval_mono hW1 e19, hW3, hsrc2, lval_mono hsrc1 e18, hsrc3, vQ, Nat.add_zero,
      wsVal_digitTab (by omega), show 10 - 1 = 9 from rfl, c64_win _ _ _ (by omega),
      show 32 * (sr / 32) + sr % 32 = sr by omega]
  set V := m * (Bn / 2 ^ sr % 2 ^ 288) with hV
  have vV : lval vs19 prod = V := by rw [hp3, vm, vW]
  have vP8 : P8.toNat = V / 2 ^ 256 % 2 ^ 32 := by
    rw [hP8def, lval_limb hp1 (by omega), vV]
  have vG8' : G8.toNat = (V / 2 ^ 256 % 2 ^ 32 + 2 ^ 23) % 2 ^ 32 := by
    have : G8.toNat = (P8 + 0x800000).toNat % 2 ^ 32 := bv_and_mask _ 32 (by norm_num)
    rw [this, BitVec.toNat_add, vP8, show (0x800000 : BitVec 64).toNat = 2 ^ 23 from rfl,
      Nat.mod_eq_of_lt (a := V / 2 ^ 256 % 2 ^ 32 + 2 ^ 23) (by omega)]
  set low := V % 2 ^ 256 with hlowdef
  have hlow' : low < 2 ^ 256 := Nat.mod_lt _ (by positivity)
  have vG : low + 2 ^ 256 * G8.toNat = (V + 2 ^ 279) % 2 ^ 288 := by rw [vG8', hlowdef, c64_G]
  have vlow : ∀ vs', Ext vs19 vs' → lval vs' (prod.take 8) = low := fun vs' h' => by
    rw [lval_mono (Limbs.take hp1 8) h', lval_take hp1, vV]
  obtain ⟨hGj, hGm⟩ := c64_G_parts (g8 := G8.toNat) hlow'
  obtain ⟨hneg, hpos⟩ := c64_Gm (g8 := G8.toNat) hlow'
  rw [vG] at hGj hGm
  set Gm := low + 2 ^ 256 * (G8.toNat % 2 ^ 24) with hGmdef
  -- the model
  have hR1 : R.1 = G8.toNat / 2 ^ 24 := by
    simp only [R, c64RedB]; rw [← hsr, ← hV, ← hGj]
  have hR2 : R.2.1 = decide (Gm < 2 ^ 279) := by
    simp only [R, c64RedB]; rw [← hsr, ← hV, hGm]
  have hR3 : R.2.2 = (if Gm < 2 ^ 279 then 2 ^ 279 - Gm else Gm - 2 ^ 279) / 2 ^ 56 := by
    simp only [R, c64RedB]; rw [← hsr, ← hV, hGm]
  have hGm280 : Gm < 2 ^ 280 := by
    rw [← hGm]; exact Nat.mod_lt _ (by positivity)
  have vb : ((G8 >>> 23) &&& 1).toNat = G8.toNat / 2 ^ 23 % 2 := by
    have := bv_and_mask (G8 >>> 23) 1 (by norm_num); rw [bv_shr] at this; exact this
  refine ⟨?_, ?_, Limbs.mono hf1 hv, by rw [hf2]; simp [hD2, hp2], ?_⟩
  · -- `j`
    have h := hj.mono (by ext_tac : Ext vs23 vs)
    refine ⟨h.1, h.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
    rw [bv_shr, BitVec.toNat_ofNat, hR1, Nat.mod_eq_of_lt (by omega)]
  · -- the sign word
    have h := hbit.mono (by ext_tac : Ext vs25 vs)
    refine ⟨h.1, h.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
    rw [vb, hR2]
    by_cases hc : Gm < 2 ^ 279
    · rw [decide_eq_true hc]; simpa using hneg.1 hc
    · rw [decide_eq_false hc]
      have : G8.toNat / 2 ^ 23 % 2 = 1 := by
        have := Nat.mod_lt (G8.toNat / 2 ^ 23) (show 0 < 2 by norm_num)
        have := mt hneg.2 hc
        omega
      simpa using this
  · -- `f = |Gm - 2^279| / 2^56`
    have hDl : D.length = 9 := by rw [hD2]; simp [hp2]
    have hsingle : ∀ (vs' : List (BitVec 64)) (i : ℕ), lval vs' [i] = (vs'.getD i 0).toNat := by
      intro vs' i; simp [lval]
    have hlow8 : ∀ vs', Ext vs19 vs' → (List.take 8 prod).length = 8 := fun _ _ => by
      simp [hp2]
    have vGm : lval vs31 (prod.take 8 ++ [gmt]) = Gm := by
      rw [lval_append, vlow vs31 (by ext_tac), hlow8 vs31 (by ext_tac), hsingle,
        (hgmt.mono (by ext_tac)).2, vgmt]
    have vDp : lval vs32 (prod.take 8 ++ [top]) = low + 2 ^ 256 * (G8.toNat % 2 ^ 23) := by
      rw [lval_append, vlow vs32 (by ext_tac), hlow8 vs32 (by ext_tac), hsingle,
        (htop.mono (by ext_tac)).2, vtop]
    have v279 : lval vs31 h279 = 2 ^ 279 := by
      rw [lval_mono hc1 e31, hc3]; norm_num
    rw [hc2, v279, vGm] at hd3
    have vDn : lval vs32 (dn.take 9) = (2 ^ 279 + 2 ^ 288 - Gm) % 2 ^ 288 := by
      have hdn : lval vs31 dn = 2 ^ 279 + 2 ^ 288 - Gm := by
        rw [show (2 : ℕ) ^ 288 = 2 ^ (32 * 9) by norm_num]; omega
      rw [lval_mono (Limbs.take hd1 9) e32, lval_take hd1, hdn]
    have hDv : lval vs32 D = if Gm < 2 ^ 279 then 2 ^ 279 - Gm else Gm - 2 ^ 279 := by
      rw [hD3, vb]
      by_cases hc : Gm < 2 ^ 279
      · rw [ite_f (by rw [hneg.1 hc]; omega), ite_t hc, vDn,
          show 2 ^ 279 + 2 ^ 288 - Gm = (2 ^ 279 - Gm) + 2 ^ 288 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · have h1 : G8.toNat / 2 ^ 23 % 2 = 1 := by
          have := Nat.mod_lt (G8.toNat / 2 ^ 23) (show 0 < 2 by norm_num)
          have := mt hneg.2 hc
          omega
        rw [ite_t (by rw [h1]; omega), ite_f hc, vDp, hpos hc]
    have hDlt : (if Gm < 2 ^ 279 then 2 ^ 279 - Gm else Gm - 2 ^ 279) < 2 ^ 280 := by
      split_ifs <;> omega
    rw [lval_mono hf1 hv, hf3, List.length_drop, hDl, lval_mono (Limbs.drop hD1 1) (by ext_tac),
      lval_drop hD1, hDv, hR3, show 9 - 1 - 1 = 7 from rfl, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    refine Nat.mod_eq_of_lt ?_
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
    exact lt_of_lt_of_le hDlt (Nat.pow_le_pow_right (by norm_num) (by norm_num))

/-- The reduction of `sin`, by `⌊2^1258/π⌋`. -/
def gRed (xb : ℕ) : Gen (ℕ × ℕ × List ℕ) := gRedB c64Bn xb

theorem gRed_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb e mant : ℕ} {X : BitVec 64}
    (hX : X.toNat = e * 2 ^ 52 + mant) (hmant : mant < 2 ^ 52) (he : 996 ≤ e) (he' : e ≤ 2046) :
    let R := c64Red e (mant + 2 ^ 52)
    Spec ρ₀ (gRed xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o.1 (BitVec.ofNat 64 R.1) ∧ Has vs o.2.1 (if R.2.1 then 0 else 1) ∧
        Limbs vs o.2.2 ∧ o.2.2.length = 7 ∧ lval vs o.2.2 = R.2.2) :=
  gRedB_spec ρ₀ c64Bn hX hmant (by omega) he'

end Mathri.Sin
