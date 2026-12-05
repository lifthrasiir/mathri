/-
Long-integer generators over 32-bit limbs (`Mathri.IR.LinGen`), with their triples: constants,
complements, selections, table reads, shifts, and the step-by-step proof style (`Ext`). Sums and
products are in `Mathri.IR.LinMul`.
-/
import Mathri.IR.LinGen

namespace Mathri.IR.Lin

open Mathri.IR

variable {Γ₀ : List Ty}

theorem Limbs.of_ext {vs0 vs : List (BitVec 64)} {a : List ℕ} (h : Limbs vs0 a)
    (he : ∃ us, vs = vs0 ++ us) : Limbs vs a := by
  obtain ⟨us, rfl⟩ := he; exact h.ext us

theorem lval_of_ext {vs0 vs : List (BitVec 64)} {a : List ℕ} (h : Limbs vs0 a)
    (he : ∃ us, vs = vs0 ++ us) : lval vs a = lval vs0 a := by
  obtain ⟨us, rfl⟩ := he; exact lval_ext (fun ix hix => (h ix hix).1) us

theorem wv_of_ext {vs0 vs : List (BitVec 64)} {i : ℕ} (h : i < vs0.length)
    (he : ∃ us, vs = vs0 ++ us) : wv vs i = wv vs0 i := by
  obtain ⟨us, rfl⟩ := he; exact wv_append_left h us

/-! ## Values of parts of limb lists -/

theorem lval_append (vs : List (BitVec 64)) : ∀ (a b : List ℕ),
    lval vs (a ++ b) = lval vs a + 2 ^ (32 * a.length) * lval vs b
  | [], b => by simp [lval]
  | ix :: a, b => by
      rw [List.cons_append, lval, lval_append vs a b, lval, List.length_cons, Nat.mul_succ, Nat.pow_add]
      ring

theorem lval_drop {vs : List (BitVec 64)} {a : List ℕ} (h : Limbs vs a) (k : ℕ) :
    lval vs (a.drop k) = lval vs a / 2 ^ (32 * k) := by
  rcases le_or_gt a.length k with hk | hk
  · rw [List.drop_eq_nil_of_le hk]
    have := lval_lt h
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rfl
  · conv_rhs => rw [← List.take_append_drop k a, lval_append]
    have ht : Limbs vs (a.take k) := fun ix hix => h ix (List.mem_of_mem_take hix)
    have := lval_lt ht
    rw [List.length_take, min_eq_left hk.le] at this ⊢
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, Nat.zero_add]

theorem lval_take {vs : List (BitVec 64)} {a : List ℕ} (h : Limbs vs a) (k : ℕ) :
    lval vs (a.take k) = lval vs a % 2 ^ (32 * k) := by
  rcases le_or_gt a.length k with hk | hk
  · rw [List.take_of_length_le hk]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (lval_lt h) (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  · conv_rhs => rw [← List.take_append_drop k a, lval_append]
    have ht : Limbs vs (a.take k) := fun ix hix => h ix (List.mem_of_mem_take hix)
    have := lval_lt ht
    rw [List.length_take, min_eq_left hk.le] at this ⊢
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]

theorem Limbs.drop {vs : List (BitVec 64)} {a : List ℕ} (h : Limbs vs a) (k : ℕ) : Limbs vs (a.drop k) :=
  fun ix hix => h ix (List.mem_of_mem_drop hix)

theorem Limbs.take {vs : List (BitVec 64)} {a : List ℕ} (h : Limbs vs a) (k : ℕ) : Limbs vs (a.take k) :=
  fun ix hix => h ix (List.mem_of_mem_take hix)

theorem Limbs.append {vs : List (BitVec 64)} {a b : List ℕ} (ha : Limbs vs a) (hb : Limbs vs b) :
    Limbs vs (a ++ b) := fun ix hix => by
  rcases List.mem_append.1 hix with h | h
  · exact ha ix h
  · exact hb ix h

/-! ## Constants, complement, selection -/

/-- The `k` limbs of `x mod 2^(32k)`, as constants. -/
def constLimbs (x : ℕ) : ℕ → Gen (List ℕ)
  | 0 => return []
  | k + 1 => do
      let l ← Gen.emit (.const (BitVec.ofNat 64 (x % 2 ^ 32)))
      let r ← constLimbs (x / 2 ^ 32) k
      return l :: r

theorem constLimbs_spec (ρ₀ : Env Γ₀) : ∀ (x k : ℕ),
    Spec ρ₀ (constLimbs x k) (fun _ => True)
      (fun r vs => Limbs vs r ∧ r.length = k ∧ lval vs r = x % 2 ^ (32 * k))
  | x, 0 => by
      unfold constLimbs; exact Spec.pure fun vs _ => ⟨by simp [Limbs], rfl, by simp [lval, Nat.mod_one]⟩
  | x, k + 1 => by
      unfold constLimbs
      refine Spec.emit_bind_has (w := BitVec.ofNat 64 (x % 2 ^ 32)) (fun _ _ _ => trivial)
        (fun _ _ => rfl) fun l => ?_
      refine Spec.bind ((constLimbs_spec ρ₀ (x / 2 ^ 32) k).frame (has_stable (fun _ _ _ => trivial) l _)
        |>.conseq (fun vs h => ⟨trivial, h⟩) (fun _ _ h => h)) fun r => ?_
      refine Spec.pure fun vs ⟨⟨hr1, hr2, hr3⟩, _, hl⟩ => ?_
      have hv : (vs.getD l 0).toNat = x % 2 ^ 32 := by
        rw [hl.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨Limbs.cons.2 ⟨⟨hl.1, by rw [hv]; omega⟩, hr1⟩, by simp [hr2], ?_⟩
      rw [lval, hv, hr3, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (32 * k)), Nat.mod_mul]

/-- `2^32 - 1 - yᵢ` limb by limb. -/
def notLimbs (mask : ℕ) : List ℕ → Gen (List ℕ)
  | [] => return []
  | y0 :: y => do
      let l ← Gen.emit (.sub mask y0)
      let r ← notLimbs mask y
      return l :: r

theorem notLimbs_spec (ρ₀ : Env Γ₀) {mask : ℕ} : ∀ (y : List ℕ),
    Spec ρ₀ (notLimbs mask y) (fun vs => Has vs mask 0xffffffff ∧ Limbs vs y)
      (fun r vs => Limbs vs r ∧ r.length = y.length ∧ lval vs r + lval vs y + 1 = 2 ^ (32 * y.length))
  | [] => by
      unfold notLimbs; exact Spec.pure fun vs _ => ⟨by simp [Limbs], rfl, by simp [lval]⟩
  | y0 :: y => by
      unfold notLimbs
      refine Spec.intro fun vs0 ⟨hm, hy⟩ => ?_
      obtain ⟨⟨hy0, hy1⟩, hy'⟩ := Limbs.cons.1 hy
      have st0 := ext_stable vs0
      refine Spec.conseq (P := fun vs => ∃ us, vs = vs0 ++ us) ?_ (fun vs h => ⟨[], by simp [h]⟩)
        (fun _ _ h => h)
      refine Spec.emit_bind_has (w := 0xffffffff - vs0.getD y0 0) st0
        (fun vs hv => sem_sub (by obtain ⟨us, rfl⟩ := hv; exact hm.ext us) (Has.of_ext hy0 hv)) fun l => ?_
      refine Spec.bind ((notLimbs_spec ρ₀ y).frame (has_stable st0 l (0xffffffff - vs0.getD y0 0)) |>.conseq ?_ (fun _ _ h => h))
        fun r => ?_
      · intro vs h
        refine ⟨⟨?_, ?_⟩, h⟩ <;> obtain ⟨⟨us, rfl⟩, -⟩ := h
        · exact hm.ext us
        · exact hy'.ext us
      · refine Spec.pure fun vs hq => ?_
        obtain ⟨⟨hr1, hr2, hr3⟩, ⟨us, rfl⟩, hl⟩ := hq
        have hv : ((vs0 ++ us).getD l 0).toNat = 2 ^ 32 - 1 - (vs0.getD y0 0).toNat := by
          rw [hl.2, BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def, show (0xffffffff : BitVec 64).toNat = 2 ^ 32 - 1 from rfl]; omega)]
          rfl
        refine ⟨Limbs.cons.2 ⟨⟨hl.1, by rw [hv]; omega⟩, hr1⟩, by simp [hr2], ?_⟩
        simp only [lval, List.length_cons]
        rw [hv, lval_ext (fun ix h => (hy' ix h).1), List.getD_append _ _ _ _ hy0]
        rw [lval_ext (fun ix h => (hy' ix h).1)] at hr3
        rw [Nat.mul_succ, Nat.pow_add, ← hr3]
        have : (vs0.getD y0 0).toNat < 2 ^ 32 := hy1
        zify [show (vs0.getD y0 0).toNat ≤ 2 ^ 32 - 1 by omega]
        push_cast
        ring

/-- `x` where the word `c` is nonzero, else `y`, limb by limb. -/
def selLimbs (c : ℕ) : List ℕ → List ℕ → Gen (List ℕ)
  | x0 :: x, y0 :: y => do
      let l ← Gen.emit (.sel c x0 y0)
      let r ← selLimbs c x y
      return l :: r
  | _, _ => return []

theorem selLimbs_spec (ρ₀ : Env Γ₀) {c : ℕ} {w : BitVec 64} : ∀ (x y : List ℕ), x.length = y.length →
    Spec ρ₀ (selLimbs c x y) (fun vs => Has vs c w ∧ Limbs vs x ∧ Limbs vs y)
      (fun r vs => Limbs vs r ∧ r.length = x.length ∧
        lval vs r = if 0 < w.toNat then lval vs x else lval vs y)
  | x0 :: x, y0 :: y, hl => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      unfold selLimbs
      refine Spec.intro fun vs0 ⟨hc, hx, hy⟩ => ?_
      obtain ⟨⟨hx0, hx1⟩, hx'⟩ := Limbs.cons.1 hx
      obtain ⟨⟨hy0, hy1⟩, hy'⟩ := Limbs.cons.1 hy
      have st0 := ext_stable vs0
      set v := if 0 < w.toNat then vs0.getD x0 0 else vs0.getD y0 0 with hvdef
      refine Spec.conseq (P := fun vs => ∃ us, vs = vs0 ++ us) ?_ (fun vs h => ⟨[], by simp [h]⟩)
        (fun _ _ h => h)
      refine Spec.emit_bind_has (w := v) st0 (fun vs hv => ?_) fun l => ?_
      · obtain ⟨us, rfl⟩ := hv
        simp only [Ins.sem, hvdef]
        rw [(hc.ext us).2, List.getD_append _ _ _ _ hx0, List.getD_append _ _ _ _ hy0]
      refine Spec.bind ((selLimbs_spec ρ₀ (w := w) x y hl).frame (has_stable st0 l v) |>.conseq ?_ (fun _ _ h => h))
        fun r => ?_
      · intro vs h
        refine ⟨⟨?_, ?_, ?_⟩, h⟩ <;> obtain ⟨⟨us, rfl⟩, -⟩ := h
        · exact hc.ext us
        · exact hx'.ext us
        · exact hy'.ext us
      · refine Spec.pure fun vs hq => ?_
        obtain ⟨⟨hr1, hr2, hr3⟩, ⟨us, rfl⟩, hl'⟩ := hq
        refine ⟨Limbs.cons.2 ⟨⟨hl'.1, ?_⟩, hr1⟩, by simp [hr2], ?_⟩
        · rw [hl'.2, hvdef]; split_ifs <;> assumption
        · simp only [lval]
          rw [hl'.2, hr3, lval_ext (fun ix h => (hx' ix h).1), lval_ext (fun ix h => (hy' ix h).1),
            List.getD_append _ _ _ _ hx0, List.getD_append _ _ _ _ hy0, hvdef]
          split_ifs <;> rfl
  | [], y, hl => by
      have : y = [] := List.eq_nil_of_length_eq_zero hl.symm
      subst this
      unfold selLimbs; exact Spec.pure fun vs ⟨_, hx, _⟩ => ⟨hx, rfl, by split_ifs <;> rfl⟩
  | _ :: _, [], hl => by simp at hl

theorem Limbs.of_has {vs : List (BitVec 64)} {i : ℕ} {w : BitVec 64} (h : Has vs i w)
    (hw : w.toNat < 2 ^ 32) : Limbs vs [i] := fun ix hix => by
  simp only [List.mem_singleton] at hix; subst hix; exact ⟨h.1, by rw [h.2]; exact hw⟩

/-! ## Words at other indices: arguments and results of a call -/

/-- Limbs at indices `a` of `ws` holding the words at `b` of `vs` have the same value. -/
theorem lval_reidx {ws vs : List (BitVec 64)} : ∀ {a b : List ℕ}, a.length = b.length →
    (∀ k < a.length, ws.getD (a.getD k 0) 0 = vs.getD (b.getD k 0) 0) → lval ws a = lval vs b
  | [], [], _, _ => rfl
  | i :: a, j :: b, hl, hk => by
      have h0 : ws.getD i 0 = vs.getD j 0 := by simpa using hk 0 (by simp)
      have h1 : lval ws a = lval vs b := lval_reidx (by simpa using hl)
        (fun k hk' => by simpa using hk (k + 1) (by simp; omega))
      simp only [lval, h0, h1]
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- Words at indices `a` of `ws` holding the limbs at `b` of `vs` are limbs. -/
theorem Limbs.reidx {ws vs : List (BitVec 64)} {a b : List ℕ} (hl : a.length = b.length)
    (hb : Limbs vs b) (hk : ∀ k < a.length, Has ws (a.getD k 0) (vs.getD (b.getD k 0) 0)) :
    Limbs ws a := by
  intro ix hix
  obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hix
  have h := hk k hk'
  rw [List.getD_eq_getElem _ _ hk'] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have hkb : k < b.length := hl ▸ hk'
  exact (hb (b.getD k 0) (by rw [List.getD_eq_getElem _ _ hkb]; exact List.getElem_mem hkb)).2

/-- The words of the arguments `a ++ b` of a call, at `k < a.length`. -/
theorem args_getD_left {vs : List (BitVec 64)} {a b : List ℕ} {k : ℕ} (hk : k < a.length) :
    ((a ++ b).map (vs.getD · 0)).getD k 0 = vs.getD (a.getD k 0) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_append_left hk,
    List.getD_eq_getElem _ _ hk]

/-- The words of the arguments `a ++ b` of a call, at `a.length + k`. -/
theorem args_getD_right {vs : List (BitVec 64)} {a b : List ℕ} {k : ℕ} (hk : k < b.length) :
    ((a ++ b).map (vs.getD · 0)).getD (a.length + k) 0 = vs.getD (b.getD k 0) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
    List.getElem_append_right (by omega), List.getD_eq_getElem _ _ hk]
  simp

/-! ## Shifting right by `r ≤ 32` bits, through a multiplier `P = 2^(32-r)` -/

/-- The arithmetic of one output limb, with `P·2^r = 2^32`: `⌊(s₀ + 2^32·X)/2^r⌋ = P·X + ⌊s₀·P/2^32⌋`. -/
theorem shr_limb {r P s0 X : ℕ} (hPB : P * 2 ^ r = 2 ^ 32) :
    (s0 + 2 ^ 32 * X) / 2 ^ r = P * X + s0 * P / 2 ^ 32 := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero (by rintro rfl; simp at hPB)
  rw [← hPB, show s0 + P * 2 ^ r * X = s0 + 2 ^ r * (P * X) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.mul_comm s0 P, Nat.mul_div_mul_left _ _ hP0]
  ring

/-- `⌊X/2^r⌋ mod 2^(32(n+1))` from the limbs of `X = s₀ + 2^32·(s₁ + 2^32·X')`, with `P·2^r = 2^32`:
the low limb is `(s₁·P + ⌊s₀·P/2^32⌋) mod 2^32`, the rest is the same for `s₁ + 2^32·X'`. -/
theorem shr_window {r P : ℕ} (hPB : P * 2 ^ r = 2 ^ 32) (s0 s1 X' : ℕ) (n : ℕ) (hs0 : s0 < 2 ^ 32) :
    (s0 + 2 ^ 32 * (s1 + 2 ^ 32 * X')) / 2 ^ r % 2 ^ (32 * (n + 1)) =
      (s1 * P + s0 * P / 2 ^ 32) % 2 ^ 32 +
        2 ^ 32 * ((s1 + 2 ^ 32 * X') / 2 ^ r % 2 ^ (32 * n)) := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero (by rintro rfl; simp at hPB)
  rw [shr_limb hPB, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (32 * n)), Nat.mod_mul]
  congr 1
  · -- the low limb
    have e : P * (s1 + 2 ^ 32 * X') + s0 * P / 2 ^ 32 = (s1 * P + s0 * P / 2 ^ 32) + 2 ^ 32 * (P * X') := by
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · -- the rest: `⌊(P·Y + c₀)/2^32⌋ = ⌊Y/2^r⌋`, as `P·(Y mod 2^r) + c₀ < 2^32`
    congr 1
    generalize s1 + 2 ^ 32 * X' = Y
    have hc0 : s0 * P / 2 ^ 32 < P := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc s0 * P < 2 ^ 32 * P := Nat.mul_lt_mul_of_pos_right hs0 hP0
        _ = P * 2 ^ 32 := Nat.mul_comm _ _
    have hY' := Nat.div_add_mod Y (2 ^ r)
    have hmod : Y % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
    have e2 : P * Y + s0 * P / 2 ^ 32 = (P * (Y % 2 ^ r) + s0 * P / 2 ^ 32) + 2 ^ 32 * (Y / 2 ^ r) := by
      conv_lhs => rw [← hY']
      rw [← hPB]; ring
    rw [e2, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt, Nat.zero_add]
    calc P * (Y % 2 ^ r) + s0 * P / 2 ^ 32 < P * (Y % 2 ^ r) + P := by omega
      _ = P * (Y % 2 ^ r + 1) := by ring
      _ ≤ P * 2 ^ r := Nat.mul_le_mul_left _ hmod
      _ = 2 ^ 32 := hPB

/-- `⌊X/2^r⌋ mod 2^(32n)` from the `n + 1` limbs `src` of `X`; the word `p` holds `P = 2^(32-r)`. -/
def shrWin (mask p : ℕ) : List ℕ → Gen (List ℕ)
  | s0 :: s1 :: rest => do
      let m0 ← Gen.emit (.mul s0 p)
      let h ← Gen.emit (.shr m0 32)
      let m1 ← Gen.emit (.mul s1 p)
      let t ← Gen.emit (.add m1 h)
      let o ← Gen.emit (.and t mask)
      let r ← shrWin mask p (s1 :: rest)
      return o :: r
  | _ => return []

theorem shrWin_spec (ρ₀ : Env Γ₀) {mask p r : ℕ} {P : BitVec 64} (hPB : P.toNat * 2 ^ r = 2 ^ 32) :
    ∀ (src : List ℕ),
      Spec ρ₀ (shrWin mask p src) (fun vs => Has vs mask 0xffffffff ∧ Has vs p P ∧ Limbs vs src)
        (fun o vs => Limbs vs o ∧ o.length = src.length - 1 ∧
          lval vs o = lval vs src / 2 ^ r % 2 ^ (32 * (src.length - 1)))
  | s0 :: s1 :: rest => by
      unfold shrWin
      refine Spec.intro fun vs0 ⟨hm, hp, hs⟩ => ?_
      obtain ⟨⟨hs0, hs01⟩, hs'⟩ := Limbs.cons.1 hs
      obtain ⟨⟨hs1, hs11⟩, hs''⟩ := Limbs.cons.1 hs'
      have hP32 : P.toNat ≤ 2 ^ 32 := by
        rw [← hPB]; exact Nat.le_mul_of_pos_right _ (by positivity)
      set S0 := vs0.getD s0 0
      set S1 := vs0.getD s1 0
      have hm0 : (S0 * P).toNat = S0.toNat * P.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt]
        calc S0.toNat * P.toNat ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul (by omega) hP32
          _ < 2 ^ 64 := by norm_num
      have hm1 : (S1 * P).toNat = S1.toNat * P.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt]
        calc S1.toNat * P.toNat ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul (by omega) hP32
          _ < 2 ^ 64 := by norm_num
      have hh : ((S0 * P) >>> 32).toNat = S0.toNat * P.toNat / 2 ^ 32 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hm0]
      have hh32 : S0.toNat * P.toNat / 2 ^ 32 < 2 ^ 32 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc S0.toNat * P.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_le hs01 hP32 (by positivity)
          _ = _ := rfl
      set T := S1 * P + ((S0 * P) >>> 32) with hTdef
      have hT : T.toNat = S1.toNat * P.toNat + S0.toNat * P.toNat / 2 ^ 32 := by
        rw [hTdef, BitVec.toNat_add, hm1, hh, Nat.mod_eq_of_lt]
        calc S1.toNat * P.toNat + S0.toNat * P.toNat / 2 ^ 32 < (2 ^ 32 - 1) * 2 ^ 32 + 2 ^ 32 :=
              Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul (by omega) hP32) hh32
          _ ≤ 2 ^ 64 := by norm_num
      have hO : (T &&& 0xffffffff).toNat = T.toNat % 2 ^ 32 := by
        rw [BitVec.toNat_and, show (0xffffffff : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      have st0 := ext_stable vs0
      have hpx : ∀ vs, (∃ us, vs = vs0 ++ us) → Has vs p P := fun vs ⟨us, h⟩ => by rw [h]; exact hp.ext us
      have hmx : ∀ vs, (∃ us, vs = vs0 ++ us) → Has vs mask 0xffffffff := fun vs ⟨us, h⟩ => by
        rw [h]; exact hm.ext us
      refine Spec.conseq (P := fun vs => ∃ us, vs = vs0 ++ us) ?_ (fun vs h => ⟨[], by simp [h]⟩)
        (fun _ _ h => h)
      refine Spec.emit_bind_has (w := S0 * P) st0
        (fun vs hv => sem_mul (Has.of_ext hs0 hv) (hpx vs hv)) fun m0 => ?_
      have st1 := has_stable st0 m0 (S0 * P)
      refine Spec.emit_bind_has (w := (S0 * P) >>> 32) st1 (fun vs hv => sem_shr hv.2 32) fun h => ?_
      have st2 := has_stable st1 h ((S0 * P) >>> 32)
      refine Spec.emit_bind_has (w := S1 * P) st2
        (fun vs hv => sem_mul (Has.of_ext hs1 hv.1.1) (hpx vs hv.1.1)) fun m1 => ?_
      have st3 := has_stable st2 m1 (S1 * P)
      refine Spec.emit_bind_has (w := T) st3 (fun vs hv => sem_add hv.2 hv.1.2) fun t => ?_
      have st4 := has_stable st3 t T
      refine Spec.emit_bind_has (w := T &&& 0xffffffff) st4
        (fun vs hv => sem_and hv.2 (hmx vs hv.1.1.1.1)) fun o => ?_
      have st5 := has_stable st4 o (T &&& 0xffffffff)
      refine Spec.bind ((shrWin_spec ρ₀ hPB (s1 :: rest)).frame st5 |>.conseq ?_ (fun _ _ h => h)) ?_
      · intro vs hP5
        refine ⟨?_, hP5⟩
        obtain ⟨⟨⟨⟨⟨hv, -⟩, -⟩, -⟩, -⟩, -⟩ := hP5
        obtain ⟨us, rfl⟩ := hv
        exact ⟨hm.ext us, hp.ext us, hs'.ext us⟩
      · intro out
        refine Spec.pure fun vs hq => ?_
        obtain ⟨⟨hr1, hr2, hr3⟩, ⟨⟨⟨⟨⟨hv, -⟩, -⟩, -⟩, -⟩, ho⟩⟩ := hq
        obtain ⟨us, rfl⟩ := hv
        refine ⟨Limbs.cons.2 ⟨⟨ho.1, ?_⟩, hr1⟩, by simp [hr2], ?_⟩
        · rw [ho.2, hO]; omega
        · simp only [List.length_cons, Nat.add_sub_cancel] at hr2 hr3 ⊢
          simp only [lval] at hr3 ⊢
          rw [hr3, ho.2, hO, hT, lval_ext (fun ix h => (hs'' ix h).1), List.getD_append _ _ _ _ hs0,
            List.getD_append _ _ _ _ hs1]
          exact (shr_window hPB _ _ _ _ hs01).symm
  | [_] => by
      unfold shrWin
      exact Spec.pure fun vs _ => ⟨by simp [Limbs], rfl, by simp [lval, Nat.mod_one]⟩
  | [] => by
      unfold shrWin
      exact Spec.pure fun vs _ => ⟨by simp [Limbs], rfl, by simp [lval]⟩

/-! ## Table lookups -/

/-- The value of the `k` table words from `s` on, little-endian in base `2^32`. -/
def wsVal (ws : List (BitVec 64)) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (ws.getD s 0).toNat + 2 ^ 32 * wsVal ws (s + 1) k

/-- The `k` words `ws[b + o], ws[b + o + 1], …` for the value `b` of the word `base`. -/
def tabLimbs (ws : List (BitVec 64)) (base : ℕ) : ℕ → ℕ → Gen (List ℕ)
  | _, 0 => return []
  | o, k + 1 => do
      let c ← Gen.emit (.const (BitVec.ofNat 64 o))
      let ix ← Gen.emit (.add base c)
      let w ← Gen.emit (.tab ws ix)
      let r ← tabLimbs ws base (o + 1) k
      return w :: r

theorem tabLimbs_spec (ρ₀ : Env Γ₀) {ws : List (BitVec 64)} {base : ℕ} {b : BitVec 64}
    (hws : ∀ w ∈ ws, w.toNat < 2 ^ 32) : ∀ (o k : ℕ), b.toNat + o + k ≤ ws.length → ws.length ≤ 2 ^ 32 →
      Spec ρ₀ (tabLimbs ws base o k) (fun vs => Has vs base b)
        (fun r vs => Limbs vs r ∧ r.length = k ∧ lval vs r = wsVal ws (b.toNat + o) k)
  | o, 0, _, _ => by
      unfold tabLimbs; exact Spec.pure fun vs _ => ⟨by simp [Limbs], rfl, rfl⟩
  | o, k + 1, hk, hl => by
      unfold tabLimbs
      have hP : ∀ vs ws', Has vs base b → Has (vs ++ ws') base b := fun _ _ h => h.ext _
      have ho : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      refine Spec.emit_bind_has (w := BitVec.ofNat 64 o) hP (fun _ _ => rfl) fun c => ?_
      have st1 := has_stable hP c (BitVec.ofNat 64 o)
      refine Spec.emit_bind_has (w := b + BitVec.ofNat 64 o) st1 (fun vs hv => sem_add hv.1 hv.2)
        fun ix => ?_
      have st2 := has_stable st1 ix (b + BitVec.ofNat 64 o)
      refine Spec.emit_bind_has (w := ws.getD (b.toNat + o) 0) st2 (fun vs hv => ?_) fun w => ?_
      · simp only [Ins.sem]
        rw [hv.2.2, BitVec.toNat_setWidth, ho, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have st3 := has_stable st2 w (ws.getD (b.toNat + o) 0)
      refine Spec.bind ((tabLimbs_spec ρ₀ hws (o + 1) k (by omega) hl).frame st3
        |>.conseq (fun vs h => ⟨h.1.1.1, h⟩) (fun _ _ h => h)) fun r => ?_
      refine Spec.pure fun vs hq => ?_
      obtain ⟨⟨hr1, hr2, hr3⟩, -, hw⟩ := hq
      have hwv : (ws.getD (b.toNat + o) 0).toNat < 2 ^ 32 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hws _ (List.getElem_mem _)
      refine ⟨Limbs.cons.2 ⟨⟨hw.1, by rw [hw.2]; exact hwv⟩, hr1⟩, by simp [hr2], ?_⟩
      rw [lval, hr3, hw.2, wsVal, Nat.add_assoc]

/-! ## Step-by-step proofs of long programs

Every intermediate state is "the words extend `vsₖ`" (`Ext vsₖ`); facts proved about one state carry
over to later ones (`Has.mono`, `Limbs.mono`, `lval_mono`). -/

/-- `vs` extends `vs0`. -/
def Ext (vs0 vs : List (BitVec 64)) : Prop := ∃ us, vs = vs0 ++ us

@[refl] theorem Ext.refl (vs : List (BitVec 64)) : Ext vs vs := ⟨[], by simp⟩

theorem Ext.trans {a b c : List (BitVec 64)} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  obtain ⟨u1, rfl⟩ := h1; obtain ⟨u2, rfl⟩ := h2; exact ⟨u1 ++ u2, by simp⟩

theorem Ext.stable (vs0 : List (BitVec 64)) : ∀ vs ws, Ext vs0 vs → Ext vs0 (vs ++ ws) :=
  ext_stable vs0

theorem Has.mono {a b : List (BitVec 64)} {i : ℕ} {w : BitVec 64} (h : Has a i w) (e : Ext a b) :
    Has b i w := by
  obtain ⟨us, rfl⟩ := e; exact h.ext us

theorem Limbs.mono {a b : List (BitVec 64)} {l : List ℕ} (h : Limbs a l) (e : Ext a b) : Limbs b l := by
  obtain ⟨us, rfl⟩ := e; exact h.ext us

theorem lval_mono {a b : List (BitVec 64)} {l : List ℕ} (h : Limbs a l) (e : Ext a b) :
    lval b l = lval a l := by
  obtain ⟨us, rfl⟩ := e; exact lval_ext (fun ix hix => (h ix hix).1) us

theorem Ext.app (a ws : List (BitVec 64)) : Ext a (a ++ ws) := ⟨ws, rfl⟩

theorem Ext.dest {a b : List (BitVec 64)} (e : Ext a b) : ∃ us, b = a ++ us := e

/- `Ext` is used only through its lemmas from here on: kept folded, it makes `ext_tac`'s searches
among many hypotheses cheap. -/
attribute [irreducible] Ext

/-- Prove `Ext a b` along a chain of `Ext` hypotheses. -/
syntax "ext_tac" : tactic
macro_rules
  | `(tactic| ext_tac) => `(tactic| first
      | exact Ext.refl _
      | assumption
      | (refine Ext.trans (by assumption) ?_; ext_tac))

namespace Spec

variable {ρ₀ : Env Γ₀}

/-- Run a generator from the words `vsₖ`, then continue from where it stopped. -/
theorem gen_step {α β : Type} {g : Gen α} {f : α → Gen β} {vsk : List (BitVec 64)}
    {P : List (BitVec 64) → Prop} {Q : α → List (BitVec 64) → Prop} {R : β → List (BitVec 64) → Prop}
    (hg : Spec ρ₀ g P Q) (hP : ∀ vs, Ext vsk vs → P vs)
    (h : ∀ a vs1, Ext vsk vs1 → Q a vs1 → Spec ρ₀ (f a) (Ext vs1) R) :
    Spec ρ₀ (g >>= f) (Ext vsk) R := by
  refine bind (Q := fun a vs => Ext vsk vs ∧ Q a vs) ?_ fun a => ?_
  · intro vs hv
    obtain ⟨ws, h1, h2⟩ := hg vs (hP vs hv)
    exact ⟨ws, h1, hv.trans (Ext.app _ ws), h2⟩
  · intro vs ⟨he, hq⟩
    exact h a vs he hq vs (Ext.refl vs)

/-- One instruction computing `w` from the words `vsₖ` on. -/
theorem emit_step {β : Type} {i : Ins} {w : BitVec 64} {f : ℕ → Gen β} {vsk : List (BitVec 64)}
    {R : β → List (BitVec 64) → Prop} (hw : ∀ vs, Ext vsk vs → i.sem ρ₀ vs = w)
    (h : ∀ n vs1, Ext vsk vs1 → Has vs1 n w → Spec ρ₀ (f n) (Ext vs1) R) :
    Spec ρ₀ (Gen.emit i >>= f) (Ext vsk) R :=
  gen_step (P := fun vs => i.sem ρ₀ vs = w ∧ True) (Q := fun n vs => Has vs n w ∧ True)
    (emit (fun _ _ _ => trivial)) (fun vs hv => ⟨hw vs hv, trivial⟩) (fun n vs1 he hq => h n vs1 he hq.1)

/-- A generator ending a program. -/
theorem last {α : Type} {g : Gen α} {vsk : List (BitVec 64)} {P : List (BitVec 64) → Prop}
    {Q R : α → List (BitVec 64) → Prop} (hg : Spec ρ₀ g P Q) (hP : ∀ vs, Ext vsk vs → P vs)
    (h : ∀ a vs, Ext vsk vs → Q a vs → R a vs) : Spec ρ₀ g (Ext vsk) R := by
  intro vs hv
  obtain ⟨ws, h1, h2⟩ := hg vs (hP vs hv)
  exact ⟨ws, h1, h _ _ (hv.trans (Ext.app _ ws)) h2⟩

/-- The end of a program. -/
theorem ret {α : Type} {a : α} {vsk : List (BitVec 64)} {R : α → List (BitVec 64) → Prop}
    (h : ∀ vs, Ext vsk vs → R a vs) : Spec ρ₀ (Pure.pure a : Gen α) (Ext vsk) R :=
  pure h

/-- Start a program proof at the words it is run on. -/
theorem start {α : Type} {g : Gen α} {P : List (BitVec 64) → Prop} {Q : α → List (BitVec 64) → Prop}
    (h : ∀ vs0, P vs0 → Spec ρ₀ g (Ext vs0) Q) : Spec ρ₀ g P Q :=
  fun vs hp => h vs hp vs (Ext.refl vs)

end Spec

/-- A table holding the base-`2^32` digits of `N` from `s` on has `wsVal = N mod 2^(32k)`. -/
theorem wsVal_digits {ws : List (BitVec 64)} : ∀ {s k N : ℕ},
    (∀ l < k, ws.getD (s + l) 0 = BitVec.ofNat 64 (N / 2 ^ (32 * l) % 2 ^ 32)) →
      wsVal ws s k = N % 2 ^ (32 * k)
  | _, 0, N, _ => by simp [wsVal, Nat.mod_one]
  | s, k + 1, N, h => by
      have h0 := h 0 (by omega)
      have ih := wsVal_digits (ws := ws) (s := s + 1) (k := k) (N := N / 2 ^ 32) (fun l hl => by
        have := h (l + 1) (by omega)
        rw [show s + 1 + l = s + (l + 1) by omega, this, Nat.div_div_eq_div_mul, ← Nat.pow_add]
        congr 4; ring)
      simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
      rw [wsVal, ih, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := N % 2 ^ 32) (by omega),
        Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (32 * k)), Nat.mod_mul]

/-- The digit table of `N`, `n` entries. -/
def digitTab (N n : ℕ) : List (BitVec 64) :=
  (List.range n).map fun i => BitVec.ofNat 64 (N / 2 ^ (32 * i) % 2 ^ 32)

theorem digitTab_getD {N n i : ℕ} (h : i < n) :
    (digitTab N n).getD i 0 = BitVec.ofNat 64 (N / 2 ^ (32 * i) % 2 ^ 32) := by
  simp [digitTab, h]

theorem digitTab_lt {N n : ℕ} : ∀ w ∈ digitTab N n, w.toNat < 2 ^ 32 := by
  intro w hw
  simp only [digitTab, List.mem_map, List.mem_range] at hw
  obtain ⟨i, -, rfl⟩ := hw
  rw [BitVec.toNat_ofNat]; omega

theorem wsVal_digitTab {N n s k : ℕ} (h : s + k ≤ n) :
    wsVal (digitTab N n) s k = N / 2 ^ (32 * s) % 2 ^ (32 * k) :=
  wsVal_digits fun l hl => by
    rw [digitTab_getD (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 4; ring
