/-
The binary32 tier `p5` of the logarithms: a pass in plain binary32, in base `b` with `L = log b`, with
FMA and without (`nf`):

    if x is positive and normal
      kk, j, z                         x = 2^(kk - 128)·z, 256 intervals (`Mathri.Log.F32.PnRed`)
      w  = fma(z, R[j], -1)            nf: (z - c)·R[j], c the middle of the interval
      s  = fma(kk - 128, C, T[j])      C = RN(log_b 2), T[j] = RN(-log_b R[j])     nf: RN(log_b c)
      a  = fma(w, C0, s)               s + w in base e
      fma(w·w, C1, a)                  log(1 + w)/L ≈ C0·w + C1·w²
    else slow(x)

`|w| ≤ 1/510`, so the term left out of the series is at most `21.5u·|w|/L`, `u = 2^-24`. The interval
around `1` has `R = 1`, `T = 0`, and on the others `|w| ≤ 1.01·|log z|`: the bound is relative
everywhere (`Mathri.Log.F32.PnKer`, 32 ulp). `slow` is a whole faithful function, in line. No axiom.

With FMA the bound holds in every rounding mode `m`, and the scalar C has no guard; there `x = 1` is apart (`o`),
since round-down would give `-0`. Without FMA, or `o`, it holds in round-to-nearest.
-/
module

public import Mathri.Log.F32.PnRed
public import Mathri.Log.F64.CR.FastTable
public import Mathri.Log2.F32.AnyMode.Magic
public import Mathri.Log2.Spec
public import Mathri.Log.Spec
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log.LT

open Mathri.IR Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 hiding wordAbs32

set_option exponentiation.threshold 2000

/-! ## The tables -/

/-- The ends and the middle of the `i`-th interval of `z`. -/
def zLoT (i : ℕ) : ℚ := wordAbs32Q (wOffT + i * 2 ^ 15)
def zHiT (i : ℕ) : ℚ := wordAbs32Q (wOffT + (i + 1) * 2 ^ 15)
def cT (i : ℕ) : ℚ := wordAbs32Q (wMidT i)

/-- The obligations of the `i`-th entry, for `L` between `Llo` and `Lhi`; `ρ` is `R` with FMA, `1/c`
without. -/
def ltEntryOK (nf : Bool) (Llo Lhi : ℚ) (i : ℕ) (r t : ℚ) : Bool :=
  let ρ := if nf then 1 / cT i else r
  let m := max |zLoT i * ρ - 1| |zHiT i * ρ - 1|
  decide (7 / 10 ≤ zLoT i) && decide (zHiT i ≤ 141 / 100) && decide (0 < ρ) && decide (|t| ≤ 1) &&
  decide (|r| ≤ 3 / 2) && decide (|cT i * r - 1| ≤ 1 / 2 ^ 24) && decide (7 / 10 ≤ cT i) &&
  decide (|zLoT i - cT i| ≤ 1 / 100) && decide (|zHiT i - cT i| ≤ 1 / 100) &&
  lfNear Llo Lhi t (logE 21 ρ).lo (logE 21 ρ).hi (Llo * |t| * (1001 / 1000 / 2 ^ 24)) &&
  decide (m ≤ 1 / 511) &&
  (if ρ = 1 then decide (t = 0)
  else (decide (zHiT i ≤ 1) && decide (m ≤ 101 / 100 * (1 - zHiT i)) && decide (1 / 1100 ≤ 1 - zHiT i)) ||
    (decide (1 ≤ zLoT i) && decide (m * zLoT i ≤ 101 / 100 * (zLoT i - 1)) &&
      decide (zLoT i ≤ 1100 * (zLoT i - 1))))

/-- `ltEntryOK` on the rows of the two tables from the `i`-th on. -/
def ltTabGo (nf : Bool) (Llo Lhi : ℚ) : ℕ → List (BitVec 32) → List (BitVec 32) → Bool
  | i, r :: R, t :: T =>
    (match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits r.toNat : Binary32),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits t.toNat : Binary32) with
    | some r, some t => ltEntryOK nf Llo Lhi i r t
    | _, _ => false) && ltTabGo nf Llo Lhi (i + 1) R T
  | _, [], [] => true
  | _, _, _ => false

/-- The two tables under `ltEntryOK`. -/
def ltTabOK (nf : Bool) (Llo Lhi : ℚ) (R T : List (BitVec 32)) : Bool :=
  R.length == 256 && ltTabGo nf Llo Lhi 0 R T

/-- What `ltEntryOK` says of the words of a row. -/
def RowOK (nf : Bool) (Llo Lhi : ℚ) (i : ℕ) (rw tw : BitVec 32) : Prop :=
  ∃ r t : ℚ, Fin32 (ExecFloat.Binary.ofNatBits rw.toNat : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits rw.toNat : Binary32) = r ∧
    Fin32 (ExecFloat.Binary.ofNatBits tw.toNat : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits tw.toNat : Binary32) = t ∧ ltEntryOK nf Llo Lhi i r t = true

private theorem of_toRat32 {v : Binary32} {q : ℚ} (h : ExecFloat.Binary.toRat? v = some q) :
    Fin32 v ∧ val v = q :=
  ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel v) h,
    ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩

private theorem ltTabGo_spec {nf : Bool} {Llo Lhi : ℚ} : ∀ {i : ℕ} {R T : List (BitVec 32)},
    ltTabGo nf Llo Lhi i R T = true → T.length = R.length ∧
      ∀ k < R.length, RowOK nf Llo Lhi (i + k) (R.getD k 0) (T.getD k 0)
  | _, [], [], _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | _, [], _ :: _, h => by simp [ltTabGo] at h
  | _, _ :: _, [], h => by simp [ltTabGo] at h
  | i, rw :: R, tw :: T, h => by
    unfold ltTabGo at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h', hg⟩ := h
    obtain ⟨hl, ih⟩ := ltTabGo_spec hg
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      cases ha : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits rw.toNat : Binary32) with
      | none => rw [ha] at h'; simp at h'
      | some r =>
        cases hb : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits tw.toNat : Binary32) with
        | none => rw [ha, hb] at h'; simp at h'
        | some t =>
          rw [ha, hb] at h'
          obtain ⟨f1, v1⟩ := of_toRat32 ha
          obtain ⟨f2, v2⟩ := of_toRat32 hb
          exact ⟨r, t, f1, v1, f2, v2, h'⟩
    | succ k =>
      simp only [List.getD_cons_succ]
      rw [show i + (k + 1) = i + 1 + k by omega]
      exact ih k (by simpa using hk)

theorem ltTab_spec {nf : Bool} {Llo Lhi : ℚ} {R T : List (BitVec 32)}
    (h : ltTabOK nf Llo Lhi R T = true) :
    R.length = 256 ∧ T.length = 256 ∧ ∀ i < 256, RowOK nf Llo Lhi i (R.getD i 0) (T.getD i 0) := by
  unfold ltTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := ltTabGo_spec h2
  refine ⟨h1, h3.trans h1, fun i hi => ?_⟩
  have := h4 i (h1.symm ▸ hi)
  rwa [Nat.zero_add] at this

/-- **What an entry gives** on real numbers. -/
theorem ltEntry_spec {nf : Bool} {Llo Lhi : ℚ} {i : ℕ} {r t : ℚ}
    (h : ltEntryOK nf Llo Lhi i r t = true) {L : ℝ} (hL : (Llo : ℝ) ≤ L ∧ L ≤ Lhi) :
    ∃ ρ : ℝ, ρ = (if nf then 1 / (cT i : ℝ) else r) ∧ (7 / 10 : ℝ) ≤ zLoT i ∧
      (zHiT i : ℝ) ≤ 141 / 100 ∧ 0 < ρ ∧ |(t : ℝ)| ≤ 1 ∧ |(r : ℝ)| ≤ 3 / 2 ∧
      |(cT i : ℝ) * r - 1| ≤ 1 / 2 ^ 24 ∧ (7 / 10 : ℝ) ≤ cT i ∧
      |(t : ℝ) * L + Real.log ρ| ≤ L * |(t : ℝ)| * (1001 / 1000 / 2 ^ 24) ∧
      ∀ z : ℝ, (zLoT i : ℝ) ≤ z → z ≤ zHiT i → |z * ρ - 1| ≤ 1 / 511 ∧ |z - cT i| ≤ 1 / 100 ∧
        ((ρ = 1 ∧ t = 0) ∨ (|z * ρ - 1| ≤ 101 / 100 * |Real.log z| ∧ 1 / 1100 ≤ |Real.log z|)) := by
  unfold ltEntryOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  generalize hρq : (if nf = true then 1 / cT i else r) = ρ at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hz1, hz2⟩, hr0⟩, ht⟩, hr⟩, hcr⟩, hc7⟩, hd1⟩, hd2⟩, hn⟩, hm⟩, hc⟩ := h
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have hr0' : (0 : ℝ) < ρ := by exact_mod_cast hr0
  have hln := lfNear_spec hn hL (Mathri.Real.log_mem_logSeries ρ hr0 21)
  replace hz1 := cast hz1; replace hz2 := cast hz2; replace ht := cast ht; replace hm := cast hm
  replace hr := cast hr; replace hcr := cast hcr; replace hc7 := cast hc7
  replace hd1 := cast hd1; replace hd2 := cast hd2
  push_cast at hz1 hz2 ht hm hln hr hcr hc7 hd1 hd2
  refine ⟨ρ, by rw [← hρq]; cases nf <;> simp, hz1, hz2, hr0', ht, hr, hcr, hc7, ?_,
    fun z z1 z2 => ?_⟩
  · refine hln.trans ?_
    have := mul_le_mul_of_nonneg_right hL.1 (mul_nonneg (abs_nonneg (t : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 24))
    linarith only [this]
  have hv := abs_mul_sub_one_le_ends hr0'.le z1 z2
  refine ⟨hv.trans hm, ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := abs_le.1 hd1
    obtain ⟨a3, a4⟩ := abs_le.1 hd2
    rw [abs_le]; constructor <;> linarith only [a1, a4, z1, z2]
  have hz0 : 0 < z := by linarith only [hz1, z1]
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds hz0
  by_cases hr : ρ = 1
  · simp only [hr, ↓reduceIte, decide_eq_true_eq] at hc
    exact Or.inl ⟨by rw [hr]; norm_num, hc⟩
  · right
    simp only [hr, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨c1, c2⟩, c3⟩ | ⟨⟨c1, c2⟩, c3⟩
    · replace c1 := cast c1; replace c2 := cast c2; replace c3 := cast c3
      push_cast at c1 c2 c3
      have h1 : 1 - (zHiT i : ℝ) ≤ |Real.log z| := by
        rw [abs_of_nonpos (by linarith only [l2, z2, c1])]; linarith only [l2, z2]
      exact ⟨by linarith only [hv, c2, h1], c3.trans h1⟩
    · replace c1 := cast c1; replace c2 := cast c2; replace c3 := cast c3
      push_cast at c1 c2 c3
      have hl0 : (0 : ℝ) < zLoT i := by linarith only [c1]
      have h1 : 1 - 1 / (zLoT i : ℝ) ≤ |Real.log z| := by
        have : 1 / z ≤ 1 / (zLoT i : ℝ) := div_le_div_of_nonneg_left (by norm_num) hl0 z1
        exact le_trans (by linarith only [l1, this]) (le_abs_self _)
      have e : 1 - 1 / (zLoT i : ℝ) = ((zLoT i : ℝ) - 1) / zLoT i := by field_simp
      rw [e] at h1
      constructor
      · refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num)))
        rw [← mul_div_assoc, le_div_iff₀ hl0]; exact c2
      · refine le_trans ?_ h1
        rw [le_div_iff₀ hl0]; linarith only [c3]

/-! ## The Lean model -/

/-- The words of an instance; `addA` for `C0 = 1`. -/
structure LTWords where
  wC : Nat
  c0 : Nat
  c1 : Nat
  addA : Bool
  R : List (BitVec 32)
  T : List (BitVec 32)

section
variable (m : IR.Mode)

/-- `w`, on the word `zw` of `z`. -/
def ltW (nf : Bool) (zw : BitVec 32) (r : Binary32) : Binary32 :=
  let z := (ExecFloat.Binary.ofNatBits zw.toNat : Binary32)
  if nf then ExecFloat.Binary.mul
    (ExecFloat.Binary.sub z (ExecFloat.Binary.ofNatBits ((zw + 0x4000#32) &&& 0xffff8000#32).toNat) m) r m
  else ExecFloat.Binary.fma z r (d32 wMOne32) m

/-- `a·b + c`, fused or not. -/
def ltMA (nf : Bool) (a b c : Binary32) : Binary32 :=
  if nf then ExecFloat.Binary.add (ExecFloat.Binary.mul a b m) c m else ExecFloat.Binary.fma a b c m

/-- `w·C0 + s`. -/
def ltA (nf : Bool) (P : LTWords) (w s : Binary32) : Binary32 :=
  if P.addA then ExecFloat.Binary.add s w m else ltMA m nf w (d32 P.c0) s

/-- The fast path, on a positive normal `x`. -/
def ltFast (nf : Bool) (P : LTWords) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAddT
  let kk := u >>> 23
  let iw := u >>> 15
  let w := ltW m nf ((ix - (kk <<< 23)) + 0x40000000#32) (lq32Tab P.R iw)
  let w2 := ExecFloat.Binary.mul w w m
  let s := ltMA m nf (lm32KfM m kk) (d32 P.wC) (lq32Tab P.T iw)
  ltMA m nf w2 (d32 P.c1) (ltA m nf P w s)

/-- The whole function: the fast path on positive normal `x`, but for `+0` at `1` where `o`, `slow` otherwise. -/
def ltF (o nf : Bool) (P : LTWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat then
    if o = true ∧ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x3f800000#32 then d32 0 else ltFast m nf P x
  else slow x

end

/-! ## The program -/

/-- `a·b + c`, fused or not. -/
def ltMAIR (nf : Bool) {Γ : List Ty} (a b c : Exp Γ .f32) : Exp Γ .f32 :=
  if nf then .add (.mul a b) c else .fma a b c

/-- The fast path, on `x` on top of the context. -/
def ltFastIR (nf : Bool) (P : LTWords) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- ix: [x]
  .note (.rem "x = 2^kk * z, z near 1, zw its word; iw = table index") <|
  .let_ "ix" (.bits (v# 0))
  -- u: [ix, x]
  (.let_ "u" (.iadd (v# 0) (.word wAddT))
  -- kk: [u, ix, x]
  (.let_ "kk" (.shr (v# 0) 23)
  -- iw: [kk, u, ix, x]
  (.let_ "iw" (.shr (v# 1) 15)
  -- zw: [iw, kk, u, ix, x]
  (.let_ "zw" (.iadd (.isub (v# 3) (.shl (v# 1) 23)) (.word 0x40000000#32))
  -- w: [zw, iw, kk, u, ix, x]
  (.note (.rem "w ~ z*R[iw] - 1, small") <|
   .let_ "w" (if nf then .mul (.sub (.ofBits (v# 0))
        (.ofBits (.and (.iadd (v# 0) (.word 0x4000#32)) (.word 0xffff8000#32))))
      (.ofBits (.table "" P.R (v# 1)))
    else .fma (.ofBits (v# 0)) (.ofBits (.table "" P.R (v# 1))) (.f32 wMOne32))
  -- w2: [w, zw, iw, kk, u, ix, x]
  (.let_ "w2" (.mul (v# 0) (v# 0))
  -- s: [w2, w, zw, iw, kk, u, ix, x]
  (.note (.rem "s = kk * log(2) - log(R[iw]) in the result's base; the result is s + c0*w + c1*w^2") <|
   .let_ "s" (ltMAIR nf (.sub (.ofBits (.iadd (v# 4) (.word 0x4b000000#32))) (.f32 0x4b000080)) (.f32 P.wC)
      (.ofBits (.table "" P.T (v# 3))))
  -- [s, w2, w, zw, iw, kk, u, ix, x]
  (ltMAIR nf (v# 1) (.f32 P.c1)
    (if P.addA then .add (v# 0) (v# 2) else ltMAIR nf (v# 2) (.f32 P.c0) (v# 0))))))))))

private theorem ltFastIR_evalM (m : IR.Mode) (nf : Bool) (P : LTWords) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (ltFastIR nf P).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = ltFast m nf P x := by
  cases nf <;> cases h : P.addA <;>
  · simp only [ltFastIR, ltMAIR, h, Bool.false_eq_true, ↓reduceIte, Exp.evalM, Env.get]
    simp only [ltFast, ltW, ltMA, ltA, h, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- The program, `g` its slow path. -/
def ltFn (o nf : Bool) (P : LTWords) (g : Fn1) (name : String) : Fn1 :=
  ⟨name, .note (.rem "Fast path on positive normal x; the general program on all other inputs") <|
    .ite (.ult (.isub (.bits (v# 0)) (.word wMinN32)) (.word wNormW32))
      (if o then
        .note (.rem "+0 at x = 1, where round-down would give -0") <|
        .ite (.expect (.eq (.bits (v# 0)) (.word 0x3f800000#32)) false) (.f32 0) (ltFastIR nf P)
      else ltFastIR nf P) g.body⟩

/-- **The program in the mode `m` is the model.** -/
theorem ltFn_runM (m : IR.Mode) (o nf : Bool) (P : LTWords) (g : Fn1) (name : String) (x : Binary32) :
    (ltFn o nf P g name).runM m x = ltF m o nf P (g.runM m) x := by
  have h1 := ltFastIR_evalM m nf P x .nil
  unfold ltFn Fn1.runM ltF
  cases o
  · simp only [Exp.evalM, Env.get, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, false_and, h1]
  · simp only [Exp.evalM, Env.get, decide_eq_true_eq, ↓reduceIte, true_and, h1]

end Mathri.Log.LT
