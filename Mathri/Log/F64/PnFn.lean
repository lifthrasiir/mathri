/-
The program of the lower tiers of the binary64 logarithms with FMA (`Mathri.Log.F64.PnKer`): the tables,
the Lean model and the program (`lnFn`), and the roundings and cases that its error is made of.
-/
module

public import Mathri.Log.F64.PnRed
public import Mathri.Log.F64.CR.FastTable
public import Mathri.Log2.F64.PnFn
public import Mathri.Log.Spec
public import Mathri.Log2.Spec
import Mathri.Log.F64.PnReal
import Mathri.Log.F64.IN.Strict
import Mathri.Log.F64.CR.FastSpec
import Mathri.Log2.F64.P1.Kernel
import Mathri.Log2.F64.P1.Spec
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The tables -/

/-- The ends of the `i`-th interval of `z`. -/
def zLo9 (i : ℕ) : ℚ := wordAbsQ (wOff9 + i * 2 ^ 43)
def zHi9 (i : ℕ) : ℚ := wordAbsQ (wOff9 + (i + 1) * 2 ^ 43)

/-- The obligations of the `i`-th entry, for `L` between `Llo` and `Lhi`: off the interval of `1`,
`|z·R - 1|` is at most `1.01·|log z|`. -/
def lnEntryOK (Llo Lhi : ℚ) (i : ℕ) (r t : ℚ) : Bool :=
  let m := max |zLo9 i * r - 1| |zHi9 i * r - 1|
  decide (7 / 10 ≤ zLo9 i) && decide (zHi9 i ≤ 141 / 100) && decide (0 < r) && decide (|t| ≤ 1) &&
  lfNear Llo Lhi t (logE 27 r).lo (logE 27 r).hi (|t| / 2 ^ 61) && decide (m ≤ 1 / 1010) &&
  (if r = 1 then decide (t = 0)
  else (decide (zHi9 i ≤ 1) && decide (m ≤ 101 / 100 * (1 - zHi9 i)) && decide (1 / 2100 ≤ 1 - zHi9 i)) ||
    (decide (1 ≤ zLo9 i) && decide (m * zLo9 i ≤ 101 / 100 * (zLo9 i - 1)) &&
      decide (zLo9 i ≤ 2100 * (zLo9 i - 1))))

/-- `lnEntryOK` on the rows of the two tables from the `i`-th on, in one pass: a look-up by index for
each row costs the kernel twice the memory. -/
def lnTabGo (Llo Lhi : ℚ) : ℕ → List (BitVec 64) → List (BitVec 64) → Bool
  | i, r :: R, t :: T =>
    (match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits r.toNat : Binary64),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits t.toNat : Binary64) with
    | some r, some t => lnEntryOK Llo Lhi i r t
    | _, _ => false) && lnTabGo Llo Lhi (i + 1) R T
  | _, [], [] => true
  | _, _, _ => false

/-- The two tables under `lnEntryOK`. -/
def lnTabOK (Llo Lhi : ℚ) (R T : List (BitVec 64)) : Bool :=
  R.length == 512 && lnTabGo Llo Lhi 0 R T

/-- What `lnEntryOK` says of the words of a row. -/
private def RowOK (Llo Lhi : ℚ) (i : ℕ) (rw tw : BitVec 64) : Prop :=
  ∃ r t : ℚ, Fin64 (ExecFloat.Binary.ofNatBits rw.toNat : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits rw.toNat : Binary64) = r ∧
    Fin64 (ExecFloat.Binary.ofNatBits tw.toNat : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits tw.toNat : Binary64) = t ∧ lnEntryOK Llo Lhi i r t = true

private theorem lnTabGo_spec {Llo Lhi : ℚ} : ∀ {i : ℕ} {R T : List (BitVec 64)},
    lnTabGo Llo Lhi i R T = true → T.length = R.length ∧
      ∀ k < R.length, RowOK Llo Lhi (i + k) (R.getD k 0) (T.getD k 0)
  | _, [], [], _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | _, [], _ :: _, h => by simp [lnTabGo] at h
  | _, _ :: _, [], h => by simp [lnTabGo] at h
  | i, rw :: R, tw :: T, h => by
    unfold lnTabGo at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h', hg⟩ := h
    obtain ⟨hl, ih⟩ := lnTabGo_spec hg
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      cases ha : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits rw.toNat : Binary64) with
      | none => rw [ha] at h'; simp at h'
      | some r =>
        cases hb : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits tw.toNat : Binary64) with
        | none => rw [ha, hb] at h'; simp at h'
        | some t =>
          rw [ha, hb] at h'
          obtain ⟨f1, v1⟩ := of_toRat? ha
          obtain ⟨f2, v2⟩ := of_toRat? hb
          exact ⟨r, t, f1, v1, f2, v2, h'⟩
    | succ k =>
      simp only [List.getD_cons_succ]
      rw [show i + (k + 1) = i + 1 + k by omega]
      exact ih k (by simpa using hk)

theorem lnTab_spec {Llo Lhi : ℚ} {R T : List (BitVec 64)} (h : lnTabOK Llo Lhi R T = true) :
    R.length = 512 ∧ T.length = 512 ∧ ∀ i < 512, ∃ r t : ℚ,
      Fin64 (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64) = r ∧
      Fin64 (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) = t ∧
      lnEntryOK Llo Lhi i r t = true := by
  unfold lnTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := lnTabGo_spec h2
  refine ⟨h1, h3.trans h1, fun i hi => ?_⟩
  have := h4 i (h1.symm ▸ hi)
  rwa [Nat.zero_add] at this

/-- **What an entry gives** on real numbers. -/
theorem lnEntry_spec {Llo Lhi : ℚ} {i : ℕ} {r t : ℚ} (h : lnEntryOK Llo Lhi i r t = true) {L : ℝ}
    (hL : (Llo : ℝ) ≤ L ∧ L ≤ Lhi) :
    (7 / 10 : ℝ) ≤ zLo9 i ∧ (zHi9 i : ℝ) ≤ 141 / 100 ∧ (0 : ℝ) < r ∧ |(t : ℝ)| ≤ 1 ∧
      |(t : ℝ) * L + Real.log r| ≤ |(t : ℝ)| / 2 ^ 61 ∧
      ∀ z : ℝ, (zLo9 i : ℝ) ≤ z → z ≤ zHi9 i → |z * r - 1| ≤ 1 / 1010 ∧
        ((r = 1 ∧ t = 0) ∨ (|z * r - 1| ≤ 101 / 100 * |Real.log z| ∧ 1 / 2100 ≤ |Real.log z|)) := by
  unfold lnEntryOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hz1, hz2⟩, hr0⟩, ht⟩, hn⟩, hm⟩, hc⟩ := h
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hln := lfNear_spec hn hL (Mathri.Real.log_mem_logSeries r hr0 27)
  replace hz1 := cast hz1; replace hz2 := cast hz2; replace ht := cast ht; replace hm := cast hm
  push_cast at hz1 hz2 ht hm hln
  refine ⟨hz1, hz2, hr0', ht, hln, fun z z1 z2 => ?_⟩
  have hv := abs_mul_sub_one_le_ends hr0'.le z1 z2
  refine ⟨hv.trans hm, ?_⟩
  have hz0 : 0 < z := by linarith only [hz1, z1]
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds hz0
  by_cases hr : r = 1
  · simp only [hr, ↓reduceIte, decide_eq_true_eq] at hc
    exact Or.inl ⟨hr, hc⟩
  · right
    simp only [hr, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨c1, c2⟩, c3⟩ | ⟨⟨c1, c2⟩, c3⟩
    · replace c1 := cast c1; replace c2 := cast c2; replace c3 := cast c3
      push_cast at c1 c2 c3
      have h1 : 1 - (zHi9 i : ℝ) ≤ |Real.log z| := by
        rw [abs_of_nonpos (by linarith only [l2, z2, c1])]; linarith only [l2, z2]
      exact ⟨by linarith only [hv, c2, h1], c3.trans h1⟩
    · replace c1 := cast c1; replace c2 := cast c2; replace c3 := cast c3
      push_cast at c1 c2 c3
      have hl0 : (0 : ℝ) < zLo9 i := by linarith only [c1]
      have h1 : 1 - 1 / (zLo9 i : ℝ) ≤ |Real.log z| := by
        have : 1 / z ≤ 1 / (zLo9 i : ℝ) := div_le_div_of_nonneg_left (by norm_num) hl0 z1
        exact le_trans (by linarith only [l1, this]) (le_abs_self _)
      have e : 1 - 1 / (zLo9 i : ℝ) = ((zLo9 i : ℝ) - 1) / zLo9 i := by field_simp
      rw [e] at h1
      constructor
      · refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num)))
        rw [← mul_div_assoc, le_div_iff₀ hl0]; exact c2
      · refine le_trans ?_ h1
        rw [le_div_iff₀ hl0]; linarith only [c3]

/-! ## The Lean model -/

/-- The fast path, on a positive normal `x`. -/
def lnFast (P : LR64Words) (Q : LRQ) (x : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd9
  let kk := u >>> 52
  let iw := u >>> 43
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let w := ExecFloat.Binary.fma z (l64Tab P.R iw) (d64 wMOne64)
  let w2 := w * w
  let q := Q.qf w w2
  let s := ExecFloat.Binary.fma (lnKf kk) (d64 P.wC) (l64Tab P.T iw)
  ExecFloat.Binary.fma w2 q (lrA P w s)

/-- The whole function: the fast path on positive normal `x`, `slow` otherwise. -/
abbrev lnF (P : LR64Words) (Q : LRQ) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  lq64G (lnFast P Q) slow

/-! ## The program -/

/-- The fast path, on `x` on top of the context. -/
def lnFastIR (P : LR64Words) (Q : LRQ) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- ix: [x]
  .note (.rem "x = 2^kk * z, z near 1; iw = table index") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x]
  (.let_ "u" (.iadd (v# 0) (.word wAdd9))
  -- kk: [u, ix, x]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x]
  (.let_ "iw" (.shr (v# 1) 43)
  -- w: [iw, kk, u, ix, x]
  (.note (.rem "w = z*R[iw] - 1, small; q the polynomial in w after its first term") <|
   .let_ "w" (.fma64 (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
      (l64TabIR P.R (v# 0)) (.f64 wMOne64))
  -- w2: [w, iw, kk, u, ix, x]
  (.let_ "w2" (.mul64 (v# 0) (v# 0))
  -- q: [w2, w, iw, kk, u, ix, x]
  (.let_ "q" Q.qIR
  -- s: [q, w2, w, iw, kk, u, ix, x]
  (.note (.rem "s = kk * log(2) - log(R[iw]) in the result's base; the result is s + c0*w + w^2*q") <|
   .let_ "s" (.fma64 (.sub64 (.ofBits64 (.iadd (v# 4) (.word 0x4330000000000000#64)))
      (.f64 0x4330000000000400)) (.f64 P.wC) (l64TabIR P.T (v# 3)))
  -- [s, q, w2, w, iw, kk, u, ix, x]
  (.fma64 (v# 2) (v# 1)
    (if P.addA then .add64 (v# 0) (v# 3) else .fma64 (v# 3) (.f64 P.c0) (v# 0))))))))))

theorem lnFastIR_eval (P : LR64Words) (Q : LRQ) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (lnFastIR P Q).evalP pool (.cons x ρ) = lnFast P Q x := by
  cases h : P.addA
  · simp only [lnFastIR, l64TabIR, h, Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get, Q.eval]
    simp only [lnFast, lrA, h, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [lnFastIR, l64TabIR, h, ↓reduceIte, Exp.evalP, Env.get, Q.eval]
    simp only [lnFast, lrA, h, ↓reduceIte]
    rfl

/-- The program, `g` its slow path, in line and without a hint: with a branch predicted either way gcc
keeps the constants' loads ahead of it instead of folding them into the arithmetic (10% of the
throughput). -/
def lnFn (P : LR64Words) (Q : LRQ) (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, .note (.rem "Fast path on positive normal x; the general program on all other inputs") <|
    .ite (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) (lnFastIR P Q) g.body⟩

theorem lnFn_run (P : LR64Words) (Q : LRQ) (g : Fn1D) (name : String) (x : Binary64) :
    (lnFn P Q g name).run x = lnF P Q g.run x := by
  unfold lnFn Fn1D.run Exp.eval lnF lq64G
  simp only [Exp.evalP, lnFastIR_eval, Env.get, decide_eq_true_eq]

/-! ## The parts of the error -/

/-- `a`: finite, one rounding. -/
theorem lnA_step {P : LR64Words} {c0 : ℚ} (hc0 : Fin64 (d64 P.c0)) (vc0 : val (d64 P.c0) = c0)
    (hadd : P.addA = true → c0 = 1) {w s : Binary64} (fw : Fin64 w) (fs : Fin64 s)
    (hb : |val w * c0 + val s| ≤ 2000) :
    Fin64 (lrA P w s) ∧
      |val (lrA P w s) - (val w * c0 + val s)| ≤
        1 / 2 ^ 53 * |val w * c0 + val s| + 1 / 2 ^ 1075 := by
  unfold lrA
  cases hA : P.addA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, e, -⟩ := fma_step fw hc0 fs (B := 2000) (by rw [vc0]; exact hb) le_rfl
    rw [vc0] at e; exact ⟨f, e⟩
  · simp only [↓reduceIte]
    have h1 : (c0 : ℝ) = 1 := by rw [hadd hA]; norm_num
    rw [h1, mul_one] at hb ⊢
    have f := add_fin fs fw (big4096 (by rw [add_comm]; linarith only [hb]))
    refine ⟨f, ?_⟩
    have := rn64 (val s + val w)
    rw [← add_val f, add_comm (val s)] at this; exact this

/-- The part `s` where `k ≠ 0`, on real numbers. -/
theorem lnS_far {L k c t lr s Y ws : ℝ} (hL1 : 69 / 100 ≤ L) (hk : 1 ≤ |k|)
    (hc : |c * L - Real.log 2| ≤ 27 / 100 / 2 ^ 53) (ht : |t| ≤ 1) (hln : |t * L + lr| ≤ |t| / 2 ^ 61)
    (hY : Y = (k * Real.log 2 - lr) / L + ws) (hG : 33 / 100 * |k| ≤ L * |Y|)
    (hws : |ws| * L ≤ 1 / 1000)
    (hs : |s - (k * c + t)| ≤ 1 / 2 ^ 53 * |k * c + t| + 1 / 2 ^ 1075) :
    |s - (k * Real.log 2 - lr) / L| ≤ 186 / 100 / 2 ^ 53 * |Y| + 1 / 2 ^ 1075 := by
  have hL0 : 0 < L := by linarith only [hL1]
  have k0 := abs_nonneg k
  have hY0 := abs_nonneg Y
  -- `k·C + T` against its exact value, times `L`
  have e1 : |(k * c + t) * L - (k * Real.log 2 - lr)| ≤ 27 / 100 / 2 ^ 53 * |k| + 1 / 2 ^ 61 := by
    have e : (k * c + t) * L - (k * Real.log 2 - lr) = k * (c * L - Real.log 2) + (t * L + lr) := by ring
    rw [e]
    have a1 := abs_add_le (k * (c * L - Real.log 2)) (t * L + lr)
    rw [abs_mul] at a1
    have a2 := mul_le_mul_of_nonneg_left hc k0
    linarith only [a1, a2, hln, ht]
  have e2 : |(k * c + t) - (k * Real.log 2 - lr) / L| ≤ 84 / 100 / 2 ^ 53 * |Y| := by
    have e : (k * c + t) - (k * Real.log 2 - lr) / L =
        ((k * c + t) * L - (k * Real.log 2 - lr)) / L := by field_simp
    rw [e, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    linarith only [e1, hG, hk]
  have e3 : |(k * Real.log 2 - lr) / L| ≤ 1005 / 1000 * |Y| := by
    have h1 : (k * Real.log 2 - lr) / L = Y - ws := by rw [hY]; ring
    rw [h1]
    have h2 := abs_sub Y ws
    have h3 : |ws| ≤ 5 / 1000 * |Y| := by
      have : |ws| * L ≤ 5 / 1000 * |Y| * L := by linarith only [hws, hG, hk]
      exact le_of_mul_le_mul_right this hL0
    linarith only [h2, h3]
  have e4 := abs_sub_abs_le_abs_sub (k * c + t) ((k * Real.log 2 - lr) / L)
  have e5 := abs_sub_le s (k * c + t) ((k * Real.log 2 - lr) / L)
  linarith only [e2, e3, e4, e5, hs, hY0]

/-- `|log x|` for `x = 2^k·z`, `k ≠ 0`. -/
theorem ln_log_size {z X : ℝ} {k : ℤ} (hz7 : 7 / 10 ≤ z) (hz141 : z ≤ 141 / 100) (hzx : z * 2 ^ k = X)
    (hk1 : (1 : ℝ) ≤ |(k : ℝ)|) : 33 / 100 * |(k : ℝ)| ≤ |Real.log X| := by
  have hz0 : 0 < z := by linarith only [hz7]
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  rw [← hzx, Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow, add_comm]
  have h := abs_sub_abs_le_abs_sub ((k : ℝ) * Real.log 2) (-Real.log z)
  rw [abs_neg, sub_neg_eq_add, abs_mul,
    abs_of_pos (by linarith only [Real.log_two_gt_d9] : (0 : ℝ) < Real.log 2)] at h
  have hlz : |Real.log z| ≤ 3570 / 10000 := by
    have l07 : Real.log (7 / 10) ≤ Real.log z := Real.log_le_log (by norm_num) hz7
    have l14 : Real.log z ≤ Real.log (141 / 100) := Real.log_le_log hz0 hz141
    have b1 := (Mathri.Real.log_mem_logSeries (7 / 10) (by norm_num) 41).1
    have b2 := (Mathri.Real.log_mem_logSeries (141 / 100) (by norm_num) 41).2
    have c1 : (-3570 / 10000 : ℚ) ≤ (logE 41 (7 / 10)).lo := by decide +kernel
    have c2 : (logE 41 (141 / 100)).hi ≤ (3570 / 10000 : ℚ) := by decide +kernel
    replace c1 := cast c1; replace c2 := cast c2
    unfold logE at c1 c2
    push_cast at b1 b2 c1 c2
    rw [abs_le]; constructor <;> linarith only [l07, l14, b1, b2, c1, c2]
  have := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (abs_nonneg (k : ℝ))
  linarith only [h, hlz, this, hk1]

/-- `log(1 + ws)/L` where `k ≠ 0`. -/
theorem ln_ws_small {L ws : ℝ} (hL0 : 0 < L) (hwsb : |ws| ≤ 1 / 1010) :
    |Real.log (1 + ws) / L| * L ≤ 1 / 1000 := by
  rw [abs_div, abs_of_pos hL0, div_mul_cancel₀ _ hL0.ne']
  have a3 := log_one_add_sub (a := ws) (b := 0) (W := 1 / 1010) hwsb (by simp) (by norm_num)
  rw [add_zero, Real.log_one, sub_zero, sub_zero, le_div_iff₀ (by norm_num)] at a3
  linarith only [a3, hwsb]

/-- `T` against `-log R/L` where `k = 0`. -/
theorem ln_t_zero {L t lr ws Y : ℝ} (hL1 : 69 / 100 ≤ L) (hln : |t * L + lr| ≤ |t| / 2 ^ 61)
    (hYS : Y * L - Real.log (1 + ws) = -lr) (hwsb : |ws| ≤ 1 / 1010)
    (hw1 : |ws| ≤ 1011 / 1000 * (L * |Y|)) (hY54 : 1 / 2 ^ 54 ≤ L * |Y|) :
    |(t * L + lr) / L| ≤ 2 / 2 ^ 60 * |Y| := by
  have hL0 : 0 < L := by linarith only [hL1]
  rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
  have ht2 : |t| * L ≤ 21 / 10 * (L * |Y|) + |t| / 2 ^ 61 := by
    have e2 : t * L = (t * L + lr) + (Y * L - Real.log (1 + ws)) := by rw [hYS]; ring
    have a1 := abs_add_le (t * L + lr) (Y * L - Real.log (1 + ws))
    rw [← e2, abs_mul, abs_of_pos hL0] at a1
    have a2 := abs_sub (Y * L) (Real.log (1 + ws))
    rw [abs_mul, abs_of_pos hL0] at a2
    have a3 := log_one_add_sub (a := ws) (b := 0) (W := 1 / 1000)
      (hwsb.trans (by norm_num)) (by simp) (by norm_num)
    rw [add_zero, Real.log_one, sub_zero, sub_zero, le_div_iff₀ (by norm_num)] at a3
    linarith only [a1, a2, a3, hln, hw1, hY54]
  have ht3 : |t| ≤ 31 / 10 * (L * |Y|) := by
    have := mul_le_mul_of_nonneg_left hL1 (abs_nonneg t); linarith only [ht2, this, hY54]
  linarith only [hln, ht3, hY54]

end Mathri.Log
