/-
The kernel of the lower tiers of the binary64 `log`, `log2` and `log10` (`p2`, `p20`), one pass in plain
binary64, in base `b` with `L = log b`:

    if x is positive and normal
      kk, j, z                                 x = 2^(kk - 1024)·z, 512 intervals (`Mathri.Log.F64.PnRed`)
      w  = fma(z, R[j], -1),  w2 = w·w         |w| ≤ 1/1010
      s  = fma(kk - 1024, C, T[j])             C = RN(log_b 2), T[j] = -log_b R[j] within 2^-61·|T[j]|
      a  = fma(w, C0, s)                       s + w in base e
      fma(w2, q, a)                            q ≈ C1 + C2·w + … (`Mathri.Log2.LRQ`)
    else slow(x)

`R[j]` is chosen among the numbers near the middle of the `1/z` so that `-log_b R[j]` is almost a
binary64: `T[j]` costs no error. For `k = 0` the roundings left are those of `y`, `a` and `w`, and for
`k ≠ 0` those of `y`, `a`, `s` and `C`: under `4u·|log_b x|` in all (`lnFast_spec`). `slow` is a whole
faithful function. The program needs FMA; no axiom.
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

private theorem lnTab_spec {Llo Lhi : ℚ} {R T : List (BitVec 64)} (h : lnTabOK Llo Lhi R T = true) :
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
private theorem lnEntry_spec {Llo Lhi : ℚ} {i : ℕ} {r t : ℚ} (h : lnEntryOK Llo Lhi i r t = true) {L : ℝ}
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
  .let_ (.bits64 (v# 0))
  -- u: [ix, x]
  (.let_ (.iadd (v# 0) (.word wAdd9))
  -- kk: [u, ix, x]
  (.let_ (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x]
  (.let_ (.shr (v# 1) 43)
  -- w: [iw, kk, u, ix, x]
  (.let_ (.fma64 (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
      (l64TabIR P.R (v# 0)) (.f64 wMOne64))
  -- w2: [w, iw, kk, u, ix, x]
  (.let_ (.mul64 (v# 0) (v# 0))
  -- q: [w2, w, iw, kk, u, ix, x]
  (.let_ Q.qIR
  -- s: [q, w2, w, iw, kk, u, ix, x]
  (.let_ (.fma64 (.sub64 (.ofBits64 (.iadd (v# 4) (.word 0x4330000000000000#64)))
      (.f64 0x4330000000000400)) (.f64 P.wC) (l64TabIR P.T (v# 3)))
  -- [s, q, w2, w, iw, kk, u, ix, x]
  (.fma64 (v# 2) (v# 1)
    (if P.addA then .add64 (v# 0) (v# 3) else .fma64 (v# 3) (.f64 P.c0) (v# 0))))))))))

private theorem lnFastIR_eval (P : LR64Words) (Q : LRQ) (pool : Nat → Binary32) {Γ : List Ty}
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
  ⟨name, .ite (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) (lnFastIR P Q) g.body⟩

theorem lnFn_run (P : LR64Words) (Q : LRQ) (g : Fn1D) (name : String) (x : Binary64) :
    (lnFn P Q g name).run x = lnF P Q g.run x := by
  unfold lnFn Fn1D.run Exp.eval lnF lq64G
  simp only [Exp.evalP, lnFastIR_eval, Env.get, decide_eq_true_eq]

/-! ## The error -/

/-- The obligations of an instance for the bound `2^p` ulp: the words decode, `C` is close to
`log 2/L`, the tables (`lnTabOK`), and the polynomial `w·(C0 + w·Q(w))` within `φ·|w|` of
`log(1 + w)/L` on `|w| ≤ 1/1000`. -/
structure LNInst (P : LR64Words) (Q : LRQ) (L : ℝ) (Llo Lhi c c0 φ : ℚ) (p : ℕ) : Prop where
  hL : (Llo : ℝ) ≤ L ∧ L ≤ Lhi
  dec : (decodes P.wC c && decodes P.c0 c0) = true
  base : (decide (69 / 100 ≤ Llo) && decide (Lhi ≤ 24 / 10) && decide (0 ≤ c) && decide (c ≤ 1) &&
    lfNear Llo Lhi c (-Mathri.Real.ln2Hi) (-Mathri.Real.ln2Lo) (27 / 100 / 2 ^ 53) &&
    (!P.addA || decide (c0 = 1)) && decide (|c0| ≤ 3 / 2) && decide (0 ≤ φ) &&
    decide (φ ≤ 1 / 2 ^ 20) && decide (31 / 10 / 2 ^ 53 + 102 / 100 * φ * Lhi ≤ 2 ^ p / 2 ^ 53) &&
    decide (39 / 10 / 2 ^ 53 + φ * Lhi / 100 ≤ 2 ^ p / 2 ^ 53)) = true
  tab : lnTabOK Llo Lhi P.R P.T = true
  poly : ∀ w : ℝ, |w| ≤ 1 / 1000 →
    |w * hornR ((c0 :: Q.Qc).map (fun q : ℚ => (q : ℝ))) w - Real.log (1 + w) / L| ≤ φ * |w|

/-- At `x = 1` the fast path gives `+0`. -/
def lnOneOK (P : LR64Words) (Q : LRQ) : Bool :=
  ExecFloat.Binary.toNatBits (lnFast P Q (d64 wOne64)) == 0

/-- `a`: finite, one rounding. -/
private theorem lnA_step {P : LR64Words} {c0 : ℚ} (hc0 : Fin64 (d64 P.c0)) (vc0 : val (d64 P.c0) = c0)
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
private theorem lnS_far {L k c t lr s Y ws : ℝ} (hL1 : 69 / 100 ≤ L) (hk : 1 ≤ |k|)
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

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **The fast path**: within `2^p` ulp of `log_b x` on every positive normal `x`. -/
theorem lnFast_spec {P : LR64Words} {Q : LRQ} {L : ℝ} {Llo Lhi c c0 φ : ℚ} {p : ℕ}
    (hI : LNInst P Q L Llo Lhi c c0 φ p) (h1 : lnOneOK P Q = true) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) :
    Fin64 (lnFast P Q x) ∧
      |val (lnFast P Q x) - Real.log (val x) / L| ≤ 2 ^ (p : ℤ) * ulp (Real.log (val x) / L) := by
  by_cases hx1 : val x = 1
  · have h2 := beq_iff_eq.1 h1
    rw [← lf_eq_one hx hx1] at h2
    generalize lnFast P Q x = y at h2
    have h3 : y = d64 0 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h2]
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [h3, hx1, Real.log_one, zero_div]
    refine ⟨f, ?_⟩
    rw [show val (d64 0) = 0 by rw [v]; norm_num, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge 0))
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fC, vC⟩ := F64.of_decodes hdec.1
  obtain ⟨fC0, vC0⟩ := F64.of_decodes hdec.2
  have hb := hI.base
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL1, hL2⟩, hC0⟩, hC1⟩, hcn⟩, hadd⟩, hc0b⟩, hφ0⟩, hφ1⟩, hac1⟩, hac2⟩ := hb
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  replace hL1 := (cast hL1).trans' (by push_cast; exact le_rfl) |>.trans hI.hL.1
  replace hL2 := hI.hL.2.trans (cast hL2)
  replace hC0 := cast hC0; replace hC1 := cast hC1; replace hc0b := cast hc0b
  replace hφ0 := cast hφ0; replace hφ1 := cast hφ1; replace hac1 := cast hac1; replace hac2 := cast hac2
  push_cast at hL2 hC0 hC1 hc0b hφ0 hφ1 hac1 hac2
  have hadd' : P.addA = true → c0 = 1 := fun hA => by
    rcases hadd with h | h
    · rw [hA] at h; exact absurd h (by decide)
    · exact h
  have hL0 : 0 < L := by linarith only [hL1]
  obtain ⟨m1, m2⟩ := Mathri.Real.ln2_mem
  have hcL := lfNear_spec hcn hI.hL (a := -Real.log 2)
    ⟨by push_cast; linarith only [m2], by push_cast; linarith only [m1]⟩
  push_cast at hcL
  rw [← sub_eq_add_neg] at hcL
  -- the reduction and the entry
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := ln_red hx hn
  obtain ⟨hRl, hTl, hT⟩ := lnTab_spec hI.tab
  obtain ⟨r, t, fR, vR, fT, vT, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, htb, hln, hzr⟩ := lnEntry_spec hE hI.hL
  have hTab : ∀ T : List (BitVec 64), T.length = 512 →
      l64Tab T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 43) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab; rw [hTl, hjj]
  unfold lnFast
  simp only []
  rw [hTab _ hRl, hTab _ hTl, hzw]
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff9 at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff9 at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  have hzg : OnGrid (wordAbs zw) := vZ ▸ onGrid_val fZ
  have hzlo : (zLo9 j : ℝ) ≤ wordAbs zw := by
    unfold zLo9; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff9 + j * 2 ^ 43) zw with h | h
    · exact (wordAbs_lt (by unfold wOff9; omega) h).le
    · rw [show zw = wOff9 + j * 2 ^ 43 by omega]
  have hzhi : wordAbs zw ≤ (zHi9 j : ℝ) := by
    unfold zHi9; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  set z := wordAbs zw
  obtain ⟨hwsb, hcase⟩ := hzr z hzlo hzhi
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz141 : z ≤ 141 / 100 := hzhi.trans zh141
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  -- `kf`
  obtain ⟨hkf, hkv⟩ := lnKf_spec (kk := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52)
    (by rw [hkk]; exact hq3)
  rw [hkk] at hkv
  set kf := lnKf ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52)
  set k : ℤ := (q : ℤ) - 1024 with hkd
  have hkb : |(k : ℝ)| ≤ 1024 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 1024 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  -- `s`
  have hsb : |(k : ℝ) * c + t| ≤ 1025 := by
    have := abs_add_le ((k : ℝ) * c) t
    rw [abs_mul, abs_of_nonneg hC0] at this
    have h2 := mul_le_mul hkb hC1 hC0 (by norm_num)
    linarith only [this, h2, htb]
  obtain ⟨fs, es, -⟩ := fma_step hkf fC fT (B := 1025) (by rw [hkv, vC, vT]; exact hsb) (by norm_num)
  have vs := fma_val fs
  rw [hkv, vC, vT] at es vs
  set s := ExecFloat.Binary.fma kf (d64 P.wC) (ExecFloat.Binary.ofNatBits (P.T.getD j 0).toNat)
  -- `w`
  obtain ⟨fm1, vm1⟩ := F64.of_decodes (w := wMOne64) (q := -1) (by decide +kernel)
  push_cast at vm1
  set ws := z * r - 1 with hwsd
  obtain ⟨fw, ew, -⟩ := fma_step fZ fR fm1 (B := 1 / 1010) (by
    rw [vZ, vR, vm1, ← sub_eq_add_neg]; exact hwsb) (by norm_num)
  rw [vZ, vR, vm1, ← sub_eq_add_neg, ← hwsd] at ew
  set w := ExecFloat.Binary.fma (ExecFloat.Binary.ofNatBits zw) (ExecFloat.Binary.ofNatBits
    (P.R.getD j 0).toNat) (d64 wMOne64)
  have hwb : |val w| ≤ 1 / 1000 := by
    have := abs_sub_abs_le_abs_sub (val w) ws
    have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [this, ew, hwsb, hη]
  -- `w2`, `q`
  obtain ⟨fw2, ew2, bw2⟩ := mul_step fw fw (B := 1 / 1000) (by
    rw [abs_mul]; have := mul_le_mul hwb hwb (abs_nonneg _) (by norm_num); linarith only [this])
    (by norm_num)
  obtain ⟨fq, eq, hQ⟩ := Q.spec w (w * w) fw fw2 (hwb.trans (by norm_num)) ew2
  have hqb : |val (Q.qf w (w * w))| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (Q.qf w (w * w)))
      (hornR (Q.Qc.map (fun q : ℚ => (q : ℝ))) (val w))
    linarith only [this, eq, hQ]
  -- `a`
  have hsv : |val s| ≤ 1100 := by
    have := abs_sub_abs_le_abs_sub (val s) ((k : ℝ) * c + t)
    have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
    linarith only [this, es, hsb, hη]
  have hab : |val w * c0 + val s| ≤ 1200 := by
    have := fma_bound hwb hc0b hsv; linarith only [this]
  obtain ⟨fA, eA⟩ := lnA_step fC0 vC0 hadd' fw fs (hab.trans (by norm_num))
  set a := lrA P w s
  have hav : |val a| ≤ 1300 := by
    have := abs_sub_abs_le_abs_sub (val a) (val w * c0 + val s)
    have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
    linarith only [this, eA, hab, hη]
  -- `y`
  obtain ⟨fy, ey, -⟩ := fma_step fw2 fq fA (B := 1400) (by
    have := fma_bound bw2 hqb hav; linarith only [this]) (by norm_num)
  refine ⟨fy, ?_⟩
  set y := ExecFloat.Binary.fma (w * w) (Q.qf w (w * w)) a
  -- `log_b x`
  have hdecm := lq_decomp (L := L) hz0 hr0 (k := k) hzx
  rw [← hwsd] at hdecm
  set Y := Real.log (val x) / L with hYd
  have hYS : Y = (k * Real.log 2 - Real.log r) / L + Real.log (1 + ws) / L := by rw [hdecm]; ring
  have hP := hI.poly (val w) hwb
  simp only [List.map_cons, hornR] at hP
  have hlY : L * |Y| = |Real.log (val x)| := by
    rw [hYd, abs_div, abs_of_pos hL0]; field_simp
  have hwlog := ln_abs_le_log hwsb
  have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1000 := by norm_num
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 1075 := by norm_num
  have hG0 := abs_nonneg Y
  -- the size of `log x`
  have hY54 : 1 / 2 ^ 54 ≤ L * |Y| := by
    rw [hlY]; exact abs_log_ge hx (lt_of_lt_of_le (two_zpow_pos _) hn) hx1
  have hLY : L * |Y| ≤ 24 / 10 * |Y| := mul_le_mul_of_nonneg_right hL2 hG0
  -- `w` against `ws`, relative
  have hww : |val w| ≤ 1001 / 1000 * |ws| + 1 / 2 ^ 1075 := by
    have := abs_sub_abs_le_abs_sub (val w) ws; linarith only [this, ew, abs_nonneg ws]
  -- the bound
  have hR : |val y - Y| ≤ 2 ^ p / 2 ^ 53 * |Y| := by
    have hpY : ∀ {β : ℝ}, β ≤ 2 ^ p / 2 ^ 53 → β * |Y| ≤ 2 ^ p / 2 ^ 53 * |Y| := fun h =>
      mul_le_mul_of_nonneg_right h hG0
    have hφL : (φ : ℝ) * (L * |Y|) ≤ φ * Lhi * |Y| := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hI.hL.2 hG0) hφ0
      linarith only [this]
    by_cases hk0 : k = 0
    · -- `k = 0`: `|ws| ≤ 1.012·L·|Y|`, `s` within `2^-60·|Y|`
      have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
      have hxz : val x = z := by rw [← hzx, hk0]; simp
      have hvs : val s = t := by
        rw [vs, hk0', zero_mul, zero_add, ← vT]; exact roundAt_of_onGrid (onGrid_val fT)
      have hw1 : |ws| ≤ 1011 / 1000 * (L * |Y|) := by
        rcases hcase with ⟨r1, -⟩ | ⟨h, -⟩
        · have : 1 + ws = val x := by rw [hwsd, hxz, r1]; push_cast; ring
          rw [this, ← hlY] at hwlog
          linarith only [hwlog, hY54]
        · rw [← hxz, ← hlY] at h; linarith only [h, hY54]
      have hσ : |val s - (k * Real.log 2 - Real.log r) / L| ≤ 2 / 2 ^ 60 * |Y| := by
        rcases hcase with ⟨r1, t0⟩ | -
        · rw [hvs, hk0', t0, r1]; simp
        · have e : val s - (k * Real.log 2 - Real.log r) / L = (t * L + Real.log r) / L := by
            rw [hvs, hk0']; field_simp; ring
          rw [e, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
          have ht2 : |(t : ℝ)| * L ≤ 21 / 10 * (L * |Y|) + |(t : ℝ)| / 2 ^ 61 := by
            have e2 : (t : ℝ) * L = (t * L + Real.log r) + (Y * L - Real.log (1 + ws)) := by
              rw [hYS, hk0']; field_simp; ring
            have a1 := abs_add_le ((t : ℝ) * L + Real.log r) (Y * L - Real.log (1 + ws))
            rw [← e2, abs_mul, abs_of_pos hL0] at a1
            have a2 := abs_sub (Y * L) (Real.log (1 + ws))
            rw [abs_mul, abs_of_pos hL0] at a2
            have a3 := log_one_add_sub (a := ws) (b := 0) (W := 1 / 1000)
              (hwsb.trans (by norm_num)) (by simp) (by norm_num)
            rw [add_zero, Real.log_one, sub_zero, sub_zero, le_div_iff₀ (by norm_num)] at a3
            linarith only [a1, a2, a3, hln, hw1, hY54]
          have ht3 : |(t : ℝ)| ≤ 31 / 10 * (L * |Y|) := by
            have := mul_le_mul_of_nonneg_left hL1 (abs_nonneg (t : ℝ)); linarith only [ht2, this, hY54]
          linarith only [hln, ht3, hY54]
      have hwX : |ws| / L ≤ 1011 / 1000 * |Y| := by
        rw [div_le_iff₀ hL0]; linarith only [hw1]
      have hsum := ln_sum hη0 hL1 hL2 hYS hσ ew hwb (hwsb.trans (by norm_num)) ew2 eq hQ eA ey hP
      have hφw : (φ : ℝ) * |val w| ≤ 1013 / 1000 * (φ * Lhi * |Y|) + 1 / 2 ^ 1075 := by
        have h2 := mul_le_mul_of_nonneg_left hww hφ0
        have h3 := mul_le_mul_of_nonneg_left hw1 hφ0
        have h4 := mul_le_mul_of_nonneg_right hφ1 hη0
        have h5 : 0 ≤ (φ : ℝ) * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
        linarith only [h2, h3, h4, h5, hφL, hη0]
      have h0 : 0 ≤ (φ : ℝ) * Lhi * |Y| :=
        mul_nonneg (mul_nonneg hφ0 (hL0.le.trans hI.hL.2)) hG0
      refine le_trans ?_ (hpY hac1)
      linarith only [hsum, hwX, hφw, h0, hY54, hLY, hη]
    · -- `k ≠ 0`: `L·|Y| ≥ 0.33·|k|`
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have hG : 33 / 100 * |(k : ℝ)| ≤ L * |Y| := by
        rw [hlY, ← hzx, Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow, add_comm]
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
      have hlw : |Real.log (1 + ws) / L| * L ≤ 1 / 1000 := by
        rw [abs_div, abs_of_pos hL0, div_mul_cancel₀ _ hL0.ne']
        have a3 := log_one_add_sub (a := ws) (b := 0) (W := 1 / 1010) hwsb (by simp) (by norm_num)
        rw [add_zero, Real.log_one, sub_zero, sub_zero, le_div_iff₀ (by norm_num)] at a3
        linarith only [a3, hwsb]
      have hσ := lnS_far hL1 hk1 hcL htb hln hYS hG hlw es
      have hsum := ln_sum hη0 hL1 hL2 hYS hσ ew hwb (hwsb.trans (by norm_num)) ew2 eq hQ eA ey hP
      have hw1 : |ws| ≤ 31 / 10000 * (L * |Y|) := by linarith only [hwsb, hG, hk1]
      have hwX : |ws| / L ≤ 31 / 10000 * |Y| := by rw [div_le_iff₀ hL0]; linarith only [hw1]
      have hφw : (φ : ℝ) * |val w| ≤ 32 / 10000 * (φ * Lhi * |Y|) + 1 / 2 ^ 1075 := by
        have h2 := mul_le_mul_of_nonneg_left hww hφ0
        have h3 := mul_le_mul_of_nonneg_left hw1 hφ0
        have h4 := mul_le_mul_of_nonneg_right hφ1 hη0
        have h5 : 0 ≤ (φ : ℝ) * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
        linarith only [h2, h3, h4, h5, hφL, hη0]
      have h0 : 0 ≤ (φ : ℝ) * Lhi * |Y| :=
        mul_nonneg (mul_nonneg hφ0 (hL0.le.trans hI.hL.2)) hG0
      refine le_trans ?_ (hpY hac2)
      linarith only [hsum, hwX, hφw, h0, hY54, hLY, hη]
  rw [zpow_natCast]
  have hul := ulp_ge Y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hul
  have := mul_le_mul_of_nonneg_left hul (by positivity : (0 : ℝ) ≤ 2 ^ p)
  refine hR.trans (le_trans (le_of_eq ?_) this)
  ring

/-- **The whole function**: within `2^p` ulp, given a faithful slow path. -/
theorem lnFn_spec {P : LR64Words} {Q : LRQ} {L : ℝ} {Llo Lhi c c0 φ : ℚ} {p : ℕ}
    (hI : LNInst P Q L Llo Lhi c c0 φ p) (h1 : lnOneOK P Q = true) {g : Fn1D}
    (hg : (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (g.run x) ∧
      |val (g.run x) - Real.log (val x) / L| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds64 g.run) (name : String) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 ((lnFn P Q g name).run x) ∧
      |val ((lnFn P Q g name).run x) - Real.log (val x) / L| ≤
        2 ^ (p : ℤ) * ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds64 (lnFn P Q g name).run := by
  rw [show (lnFn P Q g name).run = lnF P Q g.run from funext (lnFn_run P Q g name)]
  refine ⟨fun x hx hpos => ?_, lq64G_ends _ hg.2⟩
  unfold lnF lq64G
  split_ifs with hc
  · exact lnFast_spec hI h1 hx (lq64_cond hc).2
  · obtain ⟨f, e⟩ := hg.1 x hx hpos
    refine ⟨f, e.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
    · exact zpow_le_zpow_right₀ (by norm_num) (by positivity)
    · exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)

/-- `lnFn_spec` in base `e`. -/
theorem lnFn_log {P : LR64Words} {Q : LRQ} {Llo Lhi c c0 φ : ℚ} {p : ℕ}
    (hI : LNInst P Q 1 Llo Lhi c c0 φ p) (h1 : lnOneOK P Q = true) {g : Fn1D}
    (hg : LogSpec64 g.run 0) (name : String) : LogSpec64 (lnFn P Q g name).run p := by
  unfold LogSpec64 at hg ⊢
  have h := lnFn_spec hI h1 (g := g) (by simpa only [div_one] using hg) name
  simpa only [div_one] using h

end Mathri.Log
