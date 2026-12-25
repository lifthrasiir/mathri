/-
Word programs of `rootn`'s `n = -4` path (`Mathri.Rootn.side4N`, `rtAccU`):

* `gSide4`: `Ma·Q^4` in ten limbs (`Q^2`, `Q^4`, `·Ma`), its comparison with `2^K` by two
  variable shifts (`Mathri.IR.Lin.gShrV`) of `L` and `L - 1` by `min(K, 320)`: `L < 2^K` iff
  `⌊L/2^K⌋ = 0`, `L ≤ 2^K` iff `⌊(L - 1)/2^K⌋ = 0`; a negative `K` (top bit) gives `0`.
* `gRootU`: `rootn_cr`'s accurate word with `pow`'s `gPOutU` in place of `gPOut`: where `gRoot`
  gives `paUnd`, the upper neighbour of the midpoint, with the top bit set.
-/
module

public import Mathri.Rootn.F64.CR.Side4
public import Mathri.Rootn.F64.CR.LinAcc
public import Mathri.Pow.F64.CR.LinOutU
public import Mathri.Pow.F64.CR.AccOutU
public import Mathri.IR.LinShrV
public import Mathri.IR.LinInline
public import Mathri.IR.LinMul
import Mathri.IR.LinNoFail
import all Mathri.Rootn.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.IR.Lin Mathri.Pow Mathri.Log2

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The side test -/

/-- The or of the limbs `A` (`0` for none). -/
def gOrAll (zr : ℕ) : List ℕ → Gen ℕ
  | [] => return zr
  | a :: A => do
    let o ⇐ gOrAll zr A
    Gen.emit (.or a o)

/-- **The side test** on the words `Ma`, `Q`, `K`: `side4N`. -/
def gSide4 (mask Ma Q K : ℕ) : Gen ℕ := do
  let zr ⇐ Gen.noted "Ma*Q^4 vs 2^K, root a^(-1/4): 1 below, 2 equal, 0 above or K < 0"
    (Gen.emit (.const 0))
  let one ⇐ Gen.emit (.const 1)
  let two ⇐ Gen.emit (.const 2)
  let q0 ⇐ Gen.noted "\nL = Ma*Q^4 in 32-bit limbs"
    (Gen.emit (.and Q mask))
  let q1 ⇐ Gen.emit (.shr Q 32)
  let m0 ⇐ Gen.emit (.and Ma mask)
  let m1 ⇐ Gen.emit (.shr Ma 32)
  let Q2 ⇐ mulLimbs mask [q0, q1] [q0, q1]
  let Q4 ⇐ mulLimbs mask Q2 Q2
  let L ⇐ mulLimbs mask Q4 [m0, m1]
  let C1 ⇐ Gen.noted
    "\nA = L >> s and B = (L - 1) >> s, s = min(K, 320): zero iff L < 2^s or L <= 2^s"
    (constLimbs 1 10)
  let L1 ⇐ subLimbs mask one L C1
  let c320 ⇐ Gen.emit (.const (ow 320))
  let big ⇐ Gen.emit (.ltu c320 K)
  let s ⇐ Gen.emit (.sel big c320 K)
  let A ⇐ gShrV mask s L
  let B ⇐ gShrV mask s (L1.take 10)
  let oA ⇐ gOrAll zr A
  let oB ⇐ gOrAll zr B
  let lt ⇐ Gen.emit (.ltu oA one)
  let le ⇐ Gen.emit (.ltu oB one)
  let cH ⇐ Gen.emit (.const 0x7fffffffffffffff)
  let neg ⇐ Gen.emit (.ltu cH K)
  let r1 ⇐ Gen.emit (.sel le two zr)
  let r2 ⇐ Gen.emit (.sel lt one r1)
  Gen.emit (.sel neg zr r2)

/-- The inputs: `K`, `Q`, `Ma` from the top of the context (the call's arguments `Ma, Q, K`). -/
def gSide4X : Gen ℕ := do
  let K ⇐ Gen.emit (.inp 0)
  let Q ⇐ Gen.emit (.inp 1)
  let Ma ⇐ Gen.emit (.inp 2)
  let mask ⇐ Gen.emit (.const 0xffffffff)
  gSide4 mask Ma Q K

/-- The side test as MathriIR (`rootn_side4`). -/
def side4IR : Exp [.u64, .u64, .u64] .u64 :=
  Lin.compile (fun _ e => e) [.u64, .u64, .u64] (gSide4X 0).1 (gSide4X 0).2

private theorem gOrAll_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {zr : ℕ} : ∀ A : List ℕ,
    Spec ρ₀ (gOrAll zr A) (fun vs => Has vs zr 0 ∧ Limbs vs A)
      (fun o vs => ∃ w : BitVec 64, Has vs o w ∧ w.toNat < 2 ^ 32 ∧ (w.toNat = 0 ↔ lval vs A = 0))
  | [] => by
    unfold gOrAll
    refine Spec.pure fun vs ⟨hz, _⟩ => ⟨0, hz, by decide, by simp [lval]⟩
  | a :: A => by
    unfold gOrAll
    refine Spec.start fun vs0 ⟨hz, hA⟩ => ?_
    have hA' : Limbs vs0 A := fun i hi => hA i (List.mem_cons_of_mem _ hi)
    have ha : a < vs0.length ∧ (vs0.getD a 0).toNat < 2 ^ 32 := hA a List.mem_cons_self
    refine Spec.gen_step (gOrAll_spec ρ₀ A) (fun vs hv => ⟨hz.mono hv, hA'.mono hv⟩)
      fun o vs1 e1 ⟨w, hw, hw32, hw0⟩ => ?_
    have ha1 : Has vs1 a (vs0.getD a 0) := (show Has vs0 a (vs0.getD a 0) from ⟨ha.1, rfl⟩).mono e1
    refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial) (i := .or a o)
      (w := vs0.getD a 0 ||| w)) (fun vs hv => ⟨sem_or (ha1.mono hv) (hw.mono hv), trivial⟩)
      fun r vs hv ⟨hr, _⟩ => ⟨_, hr, ?_, ?_⟩
    · rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow ha.2 hw32
    · have e : lval vs (a :: A) = (vs0.getD a 0).toNat + 2 ^ 32 * lval vs1 A := by
        have h1 : lval vs A = lval vs1 A := lval_mono (hA'.mono e1) hv
        simp only [lval]
        rw [(show Has vs a (vs0.getD a 0) from ha1.mono hv).2, h1]
      rw [e, BitVec.toNat_or, Nat.or_eq_zero_iff, hw0]
      omega

/-- The side test's selects, on the flags. -/
private theorem side4_sel {Ma Q K L S : ℕ} (hL : Ma * Q ^ 4 = L) (hS : S = min K 320) {A B : ℕ}
    (hA : A = 0 ↔ L < 2 ^ S)
    (hB : L ≠ 0 → (B = 0 ↔ L ≤ 2 ^ S)) :
    side4N Ma Q K =
      if 2 ^ 63 ≤ K then 0 else if A = 0 then 1 else if B = 0 then 2 else 0 := by
  unfold side4N
  rw [hL, ← hS]
  refine if_congr Iff.rfl rfl ?_
  by_cases h : L < 2 ^ S
  · rw [ite_eq_left h, ite_eq_left (hA.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt hA.1 h)]
    have h0 : L ≠ 0 := fun h0 => h (h0 ▸ Nat.two_pow_pos _)
    exact if_congr (by rw [hB h0]; omega) rfl rfl

private theorem gSide4_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {mask Ma Q K : ℕ} {M Qw Kw : BitVec 64}
    (hM : M.toNat < 2 ^ 53) (hQ : Qw.toNat < 2 ^ 55) :
    Spec ρ₀ (gSide4 mask Ma Q K)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs Ma M ∧ Has vs Q Qw ∧ Has vs K Kw)
      (fun o vs => Has vs o (ow (side4N M.toNat Qw.toNat Kw.toNat))) := by
  unfold gSide4
  refine Spec.start fun vs0 ⟨hm, hMa, hQw, hKw⟩ => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs1 e1 hzr => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one vs2 e2 hone => ?_
  refine Spec.emit_step (w := 2) (fun _ _ => rfl) fun two vs3 e3 htwo => ?_
  refine Spec.emit_step (w := Qw &&& 0xffffffff)
    (fun vs hv => sem_and (hQw.mono (by ext_tac)) (hm.mono (by ext_tac))) fun q0 vs4 e4 hq0 => ?_
  refine Spec.emit_step (w := Qw >>> 32) (fun vs hv => sem_shr (hQw.mono (by ext_tac)) 32)
    fun q1 vs5 e5 hq1 => ?_
  refine Spec.emit_step (w := M &&& 0xffffffff)
    (fun vs hv => sem_and (hMa.mono (by ext_tac)) (hm.mono (by ext_tac))) fun m0 vs6 e6 hm0 => ?_
  refine Spec.emit_step (w := M >>> 32) (fun vs hv => sem_shr (hMa.mono (by ext_tac)) 32)
    fun m1 vs7 e7 hm1 => ?_
  have hlo : ∀ w : BitVec 64, (w &&& 0xffffffff).toNat = w.toNat % 2 ^ 32 := fun w => by
    rw [BitVec.toNat_and, show (0xffffffff : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hhi : ∀ w : BitVec 64, (w >>> 32).toNat = w.toNat / 2 ^ 32 := fun w => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hpair : ∀ (vs : List (BitVec 64)) (i j : ℕ) (w : BitVec 64), w.toNat < 2 ^ 63 →
      Has vs i (w &&& 0xffffffff) → Has vs j (w >>> 32) →
      Limbs vs [i, j] ∧ lval vs [i, j] = w.toNat := by
    intro vs i j w hw hi hj
    refine ⟨fun ix hix => ?_, ?_⟩
    · rcases List.mem_pair.1 hix with rfl | rfl
      · exact ⟨hi.1, by rw [hi.2, hlo]; omega⟩
      · exact ⟨hj.1, by rw [hj.2, hhi]; omega⟩
    · simp only [lval, hi.2, hj.2, hlo, hhi]; omega
  obtain ⟨hQl, hQv⟩ := hpair vs7 q0 q1 Qw (by omega) (hq0.mono (by ext_tac)) (hq1.mono (by ext_tac))
  obtain ⟨hMl, hMv⟩ := hpair vs7 m0 m1 M (by omega) (hm0.mono (by ext_tac)) (hm1.mono (by ext_tac))
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [q0, q1] [q0, q1] (by simp))
    (fun vs hv => ⟨hm.mono (by ext_tac), hQl.mono hv, hQl.mono hv⟩)
    fun Q2 vs8 e8 ⟨h2l, h2n, h2v⟩ => ?_
  rw [lval_mono hQl e8, hQv] at h2v
  have h2n' : Q2.length = 4 := by simpa using h2n
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) Q2 Q2 (by rw [h2n']; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), h2l.mono hv, h2l.mono hv⟩)
    fun Q4 vs9 e9 ⟨h4l, h4n, h4v⟩ => ?_
  rw [lval_mono h2l e9, h2v] at h4v
  have h4n' : Q4.length = 8 := by rw [h4n, h2n']
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) Q4 [m0, m1] (by rw [h4n']; simp))
    (fun vs hv => ⟨hm.mono (by ext_tac), h4l.mono hv, hMl.mono (by ext_tac)⟩)
    fun L vs10 e10 ⟨hLl, hLn, hLv⟩ => ?_
  rw [lval_mono h4l e10, h4v, lval_mono hMl (show Ext vs7 vs10 by ext_tac), hMv] at hLv
  have hLn' : L.length = 10 := by rw [hLn, h4n']; rfl
  set N : ℕ := M.toNat * Qw.toNat ^ 4 with hN
  have hLv' : lval vs10 L = N := by rw [hLv, hN]; ring
  have hN273 : N < 2 ^ 273 := by
    have h4 : Qw.toNat ^ 4 ≤ (2 ^ 55) ^ 4 := Nat.pow_le_pow_left hQ.le 4
    calc N < 2 ^ 53 * (2 ^ 55) ^ 4 := Nat.mul_lt_mul_of_lt_of_le hM h4 (by positivity)
      _ = 2 ^ 273 := by rw [← pow_mul, ← pow_add]
  refine Spec.gen_step (constLimbs_spec ρ₀ 1 10) (fun _ _ => trivial)
    fun C1 vs11 e11 ⟨hCl, hCn, hCv⟩ => ?_
  rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by norm_num))] at hCv
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) L C1 (by rw [hLn', hCn]))
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hLl.mono (by ext_tac),
      hCl.mono hv⟩)
    fun L1 vs12 e12 ⟨h1l, h1n, h1v⟩ => ?_
  rw [lval_mono hCl e12, hCv, lval_mono hLl (show Ext vs10 vs12 by ext_tac), hLv', hLn'] at h1v
  refine Spec.emit_step (w := ow 320) (fun _ _ => rfl) fun c320 vs13 e13 hc => ?_
  refine Spec.emit_step (w := ow (if 320 < Kw.toNat then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hc.mono hv) (hKw.mono (by ext_tac)), show (ow 320).toNat = 320 from rfl]
      split_ifs <;> rfl) fun big vs14 e14 hbig => ?_
  set S := min Kw.toNat 320 with hS
  refine Spec.emit_step (w := ow S)
    (fun vs hv => by
      rw [sem_sel (hbig.mono hv) (hc.mono (by ext_tac)) (hKw.mono (by ext_tac)),
        ow_toNat (by split_ifs <;> norm_num)]
      split_ifs with h1 h2 h2
      · rw [hS, min_eq_right h1.le]
      · exact absurd h2 (by norm_num)
      · exact absurd h2 (by norm_num)
      · rw [hS, min_eq_left (not_lt.1 h1)]
        exact BitVec.eq_of_toNat_eq (ow_toNat Kw.isLt).symm) fun sh vs15 e15 hsh => ?_
  have hS320 : S ≤ 320 := min_le_right _ _
  have hSw : (ow S).toNat = S := ow_toNat (by omega)
  refine Spec.gen_step (gShrV_spec ρ₀ (mask := mask) (s := sh) (S := ow S) (by rw [hSw]; omega) L)
    (fun vs hv => ⟨hm.mono (by ext_tac), hsh.mono hv, hLl.mono (by ext_tac)⟩)
    fun A vs16 e16 ⟨hAl, hAn, hAv⟩ => ?_
  rw [hSw, lval_mono hLl (show Ext vs10 vs16 by ext_tac), hLv'] at hAv
  have htl : Limbs vs12 (L1.take 10) := fun i hi => h1l i (List.mem_of_mem_take hi)
  have htv : lval vs12 (L1.take 10) = lval vs12 L1 % 2 ^ 320 := by
    rw [lval_take h1l 10]
  refine Spec.gen_step (gShrV_spec ρ₀ (mask := mask) (s := sh) (S := ow S) (by rw [hSw]; omega)
      (L1.take 10))
    (fun vs hv => ⟨hm.mono (by ext_tac), hsh.mono (by ext_tac), htl.mono (by ext_tac)⟩)
    fun B vs17 e17 ⟨hBl, hBn, hBv⟩ => ?_
  rw [hSw, lval_mono htl (show Ext vs12 vs17 by ext_tac), htv] at hBv
  refine Spec.gen_step (gOrAll_spec ρ₀ (zr := zr) A)
    (fun vs hv => ⟨hzr.mono (by ext_tac), hAl.mono (by ext_tac)⟩)
    fun oA vs18 e18 ⟨wa, hwa, _, hwa0⟩ => ?_
  rw [lval_mono hAl (show Ext vs16 vs18 by ext_tac), hAv] at hwa0
  refine Spec.gen_step (gOrAll_spec ρ₀ (zr := zr) B)
    (fun vs hv => ⟨hzr.mono (by ext_tac), hBl.mono (by ext_tac)⟩)
    fun oB vs19 e19 ⟨wb, hwb, _, hwb0⟩ => ?_
  rw [lval_mono hBl (show Ext vs17 vs19 by ext_tac), hBv] at hwb0
  have hflag : ∀ w : BitVec 64, (if w.toNat < (1 : BitVec 64).toNat then (1 : BitVec 64) else 0) =
      ow (if w.toNat = 0 then 1 else 0) := by
    intro w
    rw [show (1 : BitVec 64).toNat = 1 from rfl]
    by_cases h : w.toNat = 0
    · rw [ite_eq_left (by omega), ite_eq_left h]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h]; rfl
  refine Spec.emit_step (w := ow (if wa.toNat = 0 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hwa.mono (by ext_tac)) (hone.mono (by ext_tac)), hflag])
    fun lt vs20 e20 hlt => ?_
  refine Spec.emit_step (w := ow (if wb.toNat = 0 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hwb.mono (by ext_tac)) (hone.mono (by ext_tac)), hflag])
    fun le vs21 e21 hle => ?_
  refine Spec.emit_step (w := ow 0x7fffffffffffffff) (fun _ _ => rfl) fun cH vs22 e22 hcH => ?_
  refine Spec.emit_step (w := ow (if 2 ^ 63 ≤ Kw.toNat then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hcH.mono hv) (hKw.mono (by ext_tac)),
        show (ow 0x7fffffffffffffff).toNat = 2 ^ 63 - 1 from rfl]
      by_cases h : 2 ^ 63 ≤ Kw.toNat
      · rw [ite_eq_left (by omega), ite_eq_left h]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right h]; rfl) fun neg vs23 e23 hneg => ?_
  have hpos : ∀ (p : Prop) [Decidable p], (0 < (ow (if p then 1 else 0)).toNat) = p := by
    intro p _
    by_cases h : p
    · rw [ite_eq_left h]; exact propext (iff_of_true (by decide) h)
    · rw [ite_eq_right h]; exact propext (iff_of_false (by decide) h)
  refine Spec.emit_step (w := ow (if wb.toNat = 0 then 2 else 0))
    (fun vs hv => by
      rw [sem_sel (hle.mono (by ext_tac)) (htwo.mono (by ext_tac)) (hzr.mono (by ext_tac))]
      simp only [hpos]
      split_ifs <;> rfl) fun r1 vs24 e24 hr1 => ?_
  refine Spec.emit_step (w := ow (if wa.toNat = 0 then 1 else if wb.toNat = 0 then 2 else 0))
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (hone.mono (by ext_tac)) (hr1.mono hv)]
      simp only [hpos]
      split_ifs <;> rfl) fun r2 vs25 e25 hr2 => ?_
  have hres : side4N M.toNat Qw.toNat Kw.toNat =
      if 2 ^ 63 ≤ Kw.toNat then 0 else if wa.toNat = 0 then 1
      else if wb.toNat = 0 then 2 else 0 := by
    refine side4_sel hN.symm hS (A := wa.toNat) (B := wb.toNat) ?_ ?_
    · rw [hwa0, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    · intro h0
      have hN320 : N < 2 ^ 320 := hN273.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
      have hL1 : lval vs12 L1 % 2 ^ 320 = N - 1 := by
        have h32 : 2 ^ (32 * 10) = 2 ^ 320 := by norm_num
        rw [h32] at h1v
        have : lval vs12 L1 = (N - 1) + 2 ^ 320 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hwb0, hL1, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
      omega
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial) (i := .sel neg zr r2)
      (w := ow (side4N M.toNat Qw.toNat Kw.toNat)))
    (fun vs hv => ⟨by
      rw [sem_sel (hneg.mono (by ext_tac)) (hzr.mono (by ext_tac)) (hr2.mono hv), hres]
      simp only [hpos]
      split_ifs <;> rfl, trivial⟩)
    fun o vs hv ⟨ho, _⟩ => ho

/-- **The side test in MathriIR**: `side4N` on the words, for `Ma < 2^53`, `Q < 2^55`. -/
theorem side4IR_eval (pool : ℕ → FloatLib.Floats.Binary32) {Ma Q K : BitVec 64}
    (hMa : Ma.toNat < 2 ^ 53) (hQ : Q.toNat < 2 ^ 55) :
    side4IR.evalP pool (.cons K (.cons Q (.cons Ma .nil))) =
      ow (side4N Ma.toNat Q.toNat K.toNat) := by
  have hS : Spec (.cons K (.cons Q (.cons Ma .nil)) : Env [.u64, .u64, .u64]) gSide4X
      (fun vs => vs = [])
      (fun o vs => Has vs o (ow (side4N Ma.toNat Q.toNat K.toNat))) := by
    unfold gSide4X
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := K) (fun _ _ => rfl) fun k vs1 e1 hk => ?_
    refine Spec.emit_step (w := Q) (fun _ _ => rfl) fun q vs2 e2 hq => ?_
    refine Spec.emit_step (w := Ma) (fun _ _ => rfl) fun m vs3 e3 hm => ?_
    refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mk vs4 e4 hmk => ?_
    exact Spec.last (gSide4_spec _ hMa hQ)
      (fun vs hv => ⟨hmk.mono hv, hm.mono (by ext_tac), hq.mono (by ext_tac),
        hk.mono (by ext_tac)⟩) fun _ _ _ h => h
  generalize hG : gSide4X 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold side4IR
  rw [hG]
  refine Lin.compile_spec pool _ (fun _ e => e) G.1 G.2
    (· = ow (side4N Ma.toNat Q.toNat K.toNat)) fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

theorem side4IR_fails (pool : ℕ → FloatLib.Floats.Binary32) (ρ : Env [.u64, .u64, .u64]) :
    side4IR.failsP pool ρ = false :=
  Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

/-! ## The accurate word with the midpoint -/

/-- `rootn_cr`'s accurate word with `paOutU`: where `rtAcc` is `paUnd`, the upper neighbour of the
midpoint plus `2^63`. -/
def rtAccU (D : PAccData) (W n dw qw : ℕ) : ℕ :=
  paOutU (paExp D (rtTW D W n dw qw)) (rtTW D W n dw qw / 2 ^ 256)

/-- `gRoot` with `gPOutU`. -/
def gRootU (D : PAccData) (xb nb dwb qwb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "rootn accurate path; if undecided, output the midpoint's upper neighbour"
    (gRed xb)
  let k ⇐ Gen.noted "Logarithm of the reduced argument" (gPLog D r.1 r.2.1 r.2.2)
  let Tf ⇐ Gen.noted "Toff = (2048 + log2|x|/n)*2^256" (gRtT k.2.2.1 k.2.2.2 k.1 k.2.1 nb dwb qwb)
  let R ⇐ Gen.noted "2^Toff"
    (gPExp k.2.2.1 D Tf)
  gPOutU k.2.2.1 k.2.2.2 R (Tf.getD 8 0)

/-- The inputs, as `gRootX`. -/
def gRootUX (D : PAccData) : Gen ℕ := do
  let xb ⇐ Gen.emit (.inp 0)
  let nb ⇐ Gen.emit (.inp 1)
  let dwb ⇐ Gen.emit (.inp 2)
  let qwb ⇐ Gen.emit (.inp 3)
  gRootU D xb nb dwb qwb

/-- `rtAccU` as MathriIR, on the four words on top of the context. -/
def rtAccUIR (D : PAccData) (Γ : List Ty) : Exp Γ .u64 :=
  Lin.compile (fun _ e => e) Γ (gRootUX D 0).1 (gRootUX D 0).2

private theorem paLinOK_partsU {D : PAccData} (h : paLinOK D = true) :
    (∀ i < 128, D.Rn.getD i 0 < 2 ^ 64 ∧ D.Lam.getD i 0 < 2 ^ 340) ∧ l64HorOK D.C = true ∧
      paHorLinOK D.C = true ∧ (∀ i < 64, D.A0.getD i 0 < 2 ^ 256 ∧ D.A1.getD i 0 < 2 ^ 256) ∧
      paHorELinOK D.E = true := by
  simp only [paLinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- `gRootU` as a word program (`gRoot_spec` with `gPOutU`). -/
private theorem gRootU_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : PAccData} (hL : paLinOK D = true)
    {xb nb dwb qwb Wn n dw qw : ℕ} (hW : Wn < 2 ^ 64) (hn : n < 2 ^ 64) (hdw : dw < 2 ^ 64)
    (hqw : qw < 2 ^ 64) (hP : RtPre D Wn) (hw : RtWords (rtN n) dw qw)
    (hT : rtT (paLog D Wn).1 (paLog D Wn).2 (rtN n) dw qw < 2 ^ 267) :
    Spec ρ₀ (gRootU D xb nb dwb qwb)
      (fun vs => Has vs xb (ow Wn) ∧ Has vs nb (ow n) ∧ Has vs dwb (ow dw) ∧ Has vs qwb (ow qw))
      (fun o vs => Has vs o (ow (rtAccU D Wn n dw qw))) := by
  obtain ⟨hTb, hH, hHL, hA, hE⟩ := paLinOK_partsU hL
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds Wn
  unfold gRootU
  refine Spec.start fun vs0 ⟨hx, hnb, hdb, hqb⟩ => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hW) (fun vs hv => hx.mono hv)
    fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (gPLog_spec ρ₀ (fun i hi => (hTb i hi).1) (fun i hi => (hTb i hi).2) hH hHL
      hK hJ hZ hP)
    (fun vs hv => ⟨hr1.mono hv, hr2.mono hv, hr3.mono hv⟩)
    fun k vs2 e2 ⟨hk1, hk2, hk3, hk4, hk5, hk6, hm, hone⟩ => ?_
  rw [← paLog_S] at hk3 hk6
  refine Spec.gen_step (gRtT_spec ρ₀ (mask := k.2.2.1) (one := k.2.2.2) (nb := nb) (dwb := dwb)
      (qwb := qwb) (S1v := (paLog D Wn).1) (S2v := (paLog D Wn).2) hk2 hk5 hn hw hdw hqw hT)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, hk1.mono hv, by rw [lval_mono hk1 hv, hk3],
      hk4.mono hv, by rw [lval_mono hk4 hv, hk6], hnb.mono (by ext_tac), hdb.mono (by ext_tac),
      hqb.mono (by ext_tac)⟩)
    fun Tf vs3 e3 ⟨hT1, hT2, hT3⟩ => ?_
  have hTW : rtToff (paLog D Wn).1 (paLog D Wn).2 (rtN n) dw qw (decide (2 ^ 63 ≤ n)) =
      rtTW D Wn n dw qw := rfl
  rw [hTW] at hT3
  have hTOlt : rtTW D Wn n dw qw < 2 ^ 268 := by
    have e : (2048 : ℕ) * 2 ^ 256 = 2 ^ 267 := by
      rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_add]
    have e2 : (2 : ℕ) ^ 268 = 2 ^ 267 + 2 ^ 267 := by
      rw [show 268 = 267 + 1 from rfl, pow_succ, Nat.mul_two]
    have h2 : 0 < (2 : ℕ) ^ 267 := Nat.two_pow_pos _
    unfold rtTW rtToff
    split_ifs <;> omega
  refine Spec.gen_step (gPExp_spec ρ₀ (mask := k.2.2.1) (fun i hi => (hA i hi).1)
      (fun i hi => (hA i hi).2) hE hT2)
    (fun vs hv => ⟨hm.mono (by ext_tac), hT1.mono hv⟩)
    fun R vs4 e4 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hT1 e4, hT3] at hR3
  have hie := limb_has hT1 (k := 8) (by omega)
  have hIE : rtTW D Wn n dw qw / 2 ^ (32 * 8) < 2 ^ 12 := by
    refine Nat.div_lt_of_lt_mul (lt_of_lt_of_le hTOlt ?_)
    rw [← pow_add]
  rw [hT3, Nat.mod_eq_of_lt (lt_of_lt_of_le hIE (by norm_num))] at hie
  refine Spec.last (gPOutU_spec ρ₀ (mask := k.2.2.1) (one := k.2.2.2) hR2
      (IE := rtTW D Wn n dw qw / 2 ^ 256) hIE)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hR1.mono hv,
      by rw [lval_mono hR1 hv]; exact hR4, hie.mono (by ext_tac)⟩)
    fun o vs hv ho => ?_
  rw [lval_mono hR1 hv, hR3] at ho
  exact ho

/-- **`rtAccU` in MathriIR**, with `rtAccIR_eval`'s bound on `rtT`. -/
theorem rtAccUIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : PAccData}
    (hL : paLinOK D = true) {Γ : List Ty} (ρ : Env Γ) {wx wn wd wq : BitVec 64}
    (h0 : ρ.word 0 = wx) (h1 : ρ.word 1 = wn) (h2 : ρ.word 2 = wd) (h3 : ρ.word 3 = wq)
    (hP : RtPre D wx.toNat) (hw : RtWords (rtN wn.toNat) wd.toNat wq.toNat)
    (hT : rtT (paLog D wx.toNat).1 (paLog D wx.toNat).2 (rtN wn.toNat) wd.toNat wq.toNat <
      2 ^ 267) :
    (rtAccUIR D Γ).evalP pool ρ = ow (rtAccU D wx.toNat wn.toNat wd.toNat wq.toNat) := by
  have hS : Spec ρ (gRootUX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (rtAccU D wx.toNat wn.toNat wd.toNat wq.toNat))) := by
    unfold gRootUX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := wx) (fun _ _ => by rw [← h0]; rfl) fun xb vs1 e1 hxb => ?_
    refine Spec.emit_step (w := wn) (fun _ _ => by rw [← h1]; rfl) fun nb vs2 e2 hnb => ?_
    refine Spec.emit_step (w := wd) (fun _ _ => by rw [← h2]; rfl) fun dwb vs3 e3 hdb => ?_
    refine Spec.emit_step (w := wq) (fun _ _ => by rw [← h3]; rfl) fun qwb vs4 e4 hqb => ?_
    have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w =>
      BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
    exact Spec.last (gRootU_spec ρ hL wx.isLt wn.isLt wd.isLt wq.isLt hP hw hT)
      (fun vs hv => ⟨by rw [ow']; exact hxb.mono (by ext_tac),
        by rw [ow']; exact hnb.mono (by ext_tac), by rw [ow']; exact hdb.mono (by ext_tac),
        by rw [ow']; exact hqb.mono hv⟩) fun _ _ _ h => h
  generalize hG : gRootUX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold rtAccUIR
  rw [hG]
  refine Lin.compile_spec pool ρ (fun _ e => e) G.1 G.2
    (· = ow (rtAccU D wx.toNat wn.toNat wd.toNat wq.toNat)) fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

theorem rtAccUIR_fails (pool : ℕ → FloatLib.Floats.Binary32) (D : PAccData) {Γ : List Ty}
    (ρ : Env Γ) : (rtAccUIR D Γ).failsP pool ρ = false :=
  Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

/-- `rtAccU` is `rtAcc` where `rtAcc` decides (`Mathri.Pow.paOutU_eq`). -/
theorem rtAccU_eq {D : PAccData} {W n dw qw : ℕ} (h : rtAcc D W n dw qw ≠ paUnd) :
    rtAccU D W n dw qw = rtAcc D W n dw qw :=
  paOutU_eq h

end Mathri.Rootn
