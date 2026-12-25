/-
The lower tiers of the binary64 logarithms (`Mathri.Log.F64.PnKer`) without FMA. `z - C[iw]` is exact, so
with `R[iw]` near `1/C[iw]` and `T[iw] = log_b C[iw]`,

    w = (z - C[iw])·R[iw]          two roundings of `z/C - 1`
    s = (kk - 1024)·C + T[iw]
    y = w2·q + (s + w·C0)

is within `2^p` ulp (`lnFnN_spec`): `C` is chosen so that `T` is within `2^-61` of itself of `log_b C`.
-/
module

public import Mathri.Log.F64.PnKer
public import Mathri.Log.F64.PnRed
public import Mathri.Log.F64.CR.FastTable
public import Mathri.Log2.F64.PnFn
public import Mathri.Log.Spec
public import Mathri.Log2.Spec
import Mathri.Log.F64.NoFma.PnReal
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

/-- The rows of the three tables from the `i`-th on: `R` within `2^-53` of `1/C`, and the obligations of
`Mathri.Log.lnEntryOK` for `1/C`. -/
def lnTabGoN (Llo Lhi : ℚ) : ℕ → List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Bool
  | i, r :: R, c :: C, t :: T =>
    (match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits r.toNat : Binary64),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits c.toNat : Binary64),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits t.toNat : Binary64) with
    | some r, some c, some t => decide (0 < c) && decide (|r * c - 1| ≤ 1 / 2 ^ 53) &&
      lnEntryOK Llo Lhi i c⁻¹ t
    | _, _, _ => false) && lnTabGoN Llo Lhi (i + 1) R C T
  | _, [], [], [] => true
  | _, _, _, _ => false

/-- The three tables. -/
def lnTabOKN (Llo Lhi : ℚ) (R C T : List (BitVec 64)) : Bool :=
  R.length == 512 && lnTabGoN Llo Lhi 0 R C T

/-- What the check says of the words of a row. -/
private def RowOKN (Llo Lhi : ℚ) (i : ℕ) (rw cw tw : BitVec 64) : Prop :=
  ∃ r c t : ℚ, Fin64 (ExecFloat.Binary.ofNatBits rw.toNat : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits rw.toNat : Binary64) = r ∧
    Fin64 (ExecFloat.Binary.ofNatBits cw.toNat : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits cw.toNat : Binary64) = c ∧
    Fin64 (ExecFloat.Binary.ofNatBits tw.toNat : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits tw.toNat : Binary64) = t ∧ 0 < c ∧ |r * c - 1| ≤ 1 / 2 ^ 53 ∧
    lnEntryOK Llo Lhi i c⁻¹ t = true

private theorem lnTabGoN_spec {Llo Lhi : ℚ} : ∀ {i : ℕ} {R C T : List (BitVec 64)},
    lnTabGoN Llo Lhi i R C T = true → C.length = R.length ∧ T.length = R.length ∧
      ∀ k < R.length, RowOKN Llo Lhi (i + k) (R.getD k 0) (C.getD k 0) (T.getD k 0)
  | _, [], [], [], _ => ⟨rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | _, [], [], _ :: _, h => by simp [lnTabGoN] at h
  | _, [], _ :: _, _, h => by simp [lnTabGoN] at h
  | _, _ :: _, [], _, h => by simp [lnTabGoN] at h
  | _, _ :: _, _ :: _, [], h => by simp [lnTabGoN] at h
  | i, rw :: R, cw :: C, tw :: T, h => by
    unfold lnTabGoN at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h', hg⟩ := h
    obtain ⟨hl, hl2, ih⟩ := lnTabGoN_spec hg
    refine ⟨by simp [hl], by simp [hl2], fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      cases ha : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits rw.toNat : Binary64) with
      | none => rw [ha] at h'; simp at h'
      | some r =>
        cases hb : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits cw.toNat : Binary64) with
        | none => rw [ha, hb] at h'; simp at h'
        | some c =>
          cases hc : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits tw.toNat : Binary64) with
          | none => rw [ha, hb, hc] at h'; simp at h'
          | some t =>
            rw [ha, hb, hc] at h'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
            obtain ⟨f1, v1⟩ := of_toRat? ha
            obtain ⟨f2, v2⟩ := of_toRat? hb
            obtain ⟨f3, v3⟩ := of_toRat? hc
            exact ⟨r, c, t, f1, v1, f2, v2, f3, v3, h'.1.1, h'.1.2, h'.2⟩
    | succ k =>
      simp only [List.getD_cons_succ]
      rw [show i + (k + 1) = i + 1 + k by omega]
      exact ih k (by simpa using hk)

private theorem lnTabN_spec {Llo Lhi : ℚ} {R C T : List (BitVec 64)} (h : lnTabOKN Llo Lhi R C T = true) :
    R.length = 512 ∧ C.length = 512 ∧ T.length = 512 ∧
      ∀ i < 512, RowOKN Llo Lhi i (R.getD i 0) (C.getD i 0) (T.getD i 0) := by
  unfold lnTabOKN at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4, h5⟩ := lnTabGoN_spec h2
  refine ⟨h1, h3.trans h1, h4.trans h1, fun i hi => ?_⟩
  have := h5 i (h1.symm ▸ hi)
  rwa [Nat.zero_add] at this

/-! ## The Lean model -/

/-- `s` without FMA; `C` is `1` in base `2`. -/
def lnSN (P : LR64Words) (kf t : Binary64) : Binary64 :=
  (if P.wC = 0x3ff0000000000000 then kf else kf * d64 P.wC) + t

/-- `s + w·C0` without FMA. -/
def lrAN (P : LR64Words) (w s : Binary64) : Binary64 := (if P.addA then w else w * d64 P.c0) + s

/-- The fast path, on a positive normal `x`. -/
def lnFastN (P : LR64Words) (C : List (BitVec 64)) (Q : LRQ) (x : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd9
  let kk := u >>> 52
  let iw := u >>> 43
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let w := (z - l64Tab C iw) * l64Tab P.R iw
  let w2 := w * w
  let q := Q.qf w w2
  let s := lnSN P (lnKf kk) (l64Tab P.T iw)
  w2 * q + lrAN P w s

/-! ## The program -/

/-- The fast path, on `x` on top of the context. -/
def lnFastNIR (P : LR64Words) (C : List (BitVec 64)) (Q : LRQ) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- ix: [x]
  .let_ (.bits64 (v# 0))
  -- u: [ix, x]
  (.let_ (.iadd (v# 0) (.word wAdd9))
  -- kk: [u, ix, x]
  (.let_ (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x]
  (.let_ (.shr (v# 1) 43)
  -- w: [iw, kk, u, ix, x]
  (.let_ (.mul64 (.sub64 (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
      (l64TabIR C (v# 0))) (l64TabIR P.R (v# 0)))
  -- w2: [w, iw, kk, u, ix, x]
  (.let_ (.mul64 (v# 0) (v# 0))
  -- q: [w2, w, iw, kk, u, ix, x]
  (.let_ Q.qIR
  -- kf: [q, w2, w, iw, kk, u, ix, x]
  (.let_ (.sub64 (.ofBits64 (.iadd (v# 4) (.word 0x4330000000000000#64))) (.f64 0x4330000000000400))
  -- s: [kf, q, w2, w, iw, kk, u, ix, x]
  (.let_ (.add64 (if P.wC = 0x3ff0000000000000 then v# 0 else .mul64 (v# 0) (.f64 P.wC))
      (l64TabIR P.T (v# 4)))
  -- [s, kf, q, w2, w, iw, kk, u, ix, x]
  (.add64 (.mul64 (v# 3) (v# 2))
    (.add64 (if P.addA then v# 4 else .mul64 (v# 4) (.f64 P.c0)) (v# 0)))))))))))

private theorem lnFastNIR_eval (P : LR64Words) (C : List (BitVec 64)) (Q : LRQ) (pool : Nat → Binary32)
    {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (lnFastNIR P C Q).evalP pool (.cons x ρ) = lnFastN P C Q x := by
  unfold lnFastNIR
  have hc : ∀ {Γ' : List Ty} (c : Prop) [Decidable c] (a b : Exp Γ' .f64) (ρ' : Env Γ'),
      (if c then a else b).evalP pool ρ' = if c then a.evalP pool ρ' else b.evalP pool ρ' := by
    intro Γ' c _ a b ρ'; split_ifs <;> rfl
  simp only [Exp.evalP, l64TabIR, hc, Env.get, Q.eval]
  rfl

/-- The program, `g` its slow path, in line and without a hint, as `Mathri.Log.lnFn`. -/
def lnFnN (P : LR64Words) (C : List (BitVec 64)) (Q : LRQ) (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) (lnFastNIR P C Q) g.body⟩

theorem lnFnN_run (P : LR64Words) (C : List (BitVec 64)) (Q : LRQ) (g : Fn1D) (name : String)
    (x : Binary64) : (lnFnN P C Q g name).run x = lq64G (lnFastN P C Q) g.run x := by
  unfold lnFnN Fn1D.run Exp.eval lq64G
  simp only [Exp.evalP, lnFastNIR_eval, Env.get, decide_eq_true_eq]

/-! ## The error -/

/-- The obligations of an instance for the bound `2^p` ulp, as `Mathri.Log.LNInst`. -/
structure LNInstN (P : LR64Words) (C : List (BitVec 64)) (Q : LRQ) (L : ℝ) (Llo Lhi c c0 φ : ℚ) (p : ℕ) :
    Prop where
  hL : (Llo : ℝ) ≤ L ∧ L ≤ Lhi
  dec : (decodes P.wC c && decodes P.c0 c0) = true
  base : (decide (69 / 100 ≤ Llo) && decide (Lhi ≤ 24 / 10) && decide (0 ≤ c) && decide (c ≤ 1) &&
    lfNear Llo Lhi c (-Mathri.Real.ln2Hi) (-Mathri.Real.ln2Lo) (27 / 100 / 2 ^ 53) &&
    (!P.addA || decide (c0 = 1)) && decide (|c0| ≤ 3 / 2) && decide (0 ≤ φ) &&
    decide (φ ≤ 1 / 2 ^ 20) && decide (54 / 10 / 2 ^ 53 + 102 / 100 * φ * Lhi ≤ 2 ^ p / 2 ^ 53) &&
    decide (61 / 10 / 2 ^ 53 + φ * Lhi / 100 ≤ 2 ^ p / 2 ^ 53)) = true
  tab : lnTabOKN Llo Lhi P.R C P.T = true
  poly : ∀ w : ℝ, |w| ≤ 1 / 1000 →
    |w * hornR ((c0 :: Q.Qc).map (fun q : ℚ => (q : ℝ))) w - Real.log (1 + w) / L| ≤ φ * |w|

/-- At `x = 1` the fast path gives `+0`. -/
def lnOneOKN (P : LR64Words) (C : List (BitVec 64)) (Q : LRQ) : Bool :=
  ExecFloat.Binary.toNatBits (lnFastN P C Q (d64 wOne64)) == 0

/-- `a·b + c` in two operations: finite, an error of `1.01` units of the product and one of the sum. -/
private theorem mul_add_one {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {B : ℝ}
    (hB : |val a * val b| ≤ B) (hB' : |val a * val b + val c| ≤ B) (hB1 : B ≤ 1500) :
    Fin64 (a * b + c) ∧ |val (a * b + c) - (val a * val b + val c)| ≤
      101 / 100 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 53 * |val a * val b + val c| + 3 / 2 ^ 1075 := by
  obtain ⟨fm, em, -⟩ := mul_step fa fb hB (by linarith only [hB1])
  have h0 := abs_nonneg (val a * val b)
  have hη : (0 : ℝ) ≤ 1 / 2 ^ 1075 := by norm_num
  have hη1 : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
  have h1 : |val (a * b) + val c| ≤ |val a * val b + val c| + |val (a * b) - val a * val b| := by
    have := abs_add_le (val a * val b + val c) (val (a * b) - val a * val b)
    rwa [show val a * val b + val c + (val (a * b) - val a * val b) = val (a * b) + val c by ring] at this
  have f := add_fin fm fc (big4096 (by linarith only [h1, em, hB, hB', hB1, hη1]))
  refine ⟨f, ?_⟩
  have e := rn64 (val (a * b) + val c)
  rw [← add_val f] at e
  have h2 := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
  rw [show val (a * b + c) - (val (a * b) + val c) + (val (a * b) - val a * val b) =
    val (a * b + c) - (val a * val b + val c) by ring] at h2
  rw [show (3 : ℝ) / 2 ^ 1075 = 3 * (1 / 2 ^ 1075) by ring]
  linarith only [h2, e, h1, em, hη, h0]

/-- `a`. -/
private theorem lnA_stepN {P : LR64Words} {c0 : ℚ} (hc0 : Fin64 (d64 P.c0)) (vc0 : val (d64 P.c0) = c0)
    (hadd : P.addA = true → c0 = 1) (hb : |(c0 : ℝ)| ≤ 3 / 2) {w s : Binary64} (fw : Fin64 w)
    (fs : Fin64 s) (hw : |val w| ≤ 1 / 1000) (hs : |val s| ≤ 1100) :
    Fin64 (lrAN P w s) ∧ |val (lrAN P w s) - (val w * c0 + val s)| ≤
      101 / 100 / 2 ^ 53 * |val w * c0| + 1 / 2 ^ 53 * |val w * c0 + val s| + 3 * (1 / 2 ^ 1075) := by
  have hwc : |val w * c0| ≤ 1 := by
    rw [abs_mul]; have := mul_le_mul hw hb (abs_nonneg _) (by norm_num); linarith only [this]
  have hws := abs_add_le (val w * c0) (val s)
  unfold lrAN
  cases hA : P.addA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, e⟩ := mul_add_one fw hc0 fs (B := 1200) (by rw [vc0]; linarith only [hwc])
      (by rw [vc0]; linarith only [hwc, hws, hs]) (by norm_num)
    rw [vc0] at e
    exact ⟨f, e.trans (le_of_eq (by ring))⟩
  · simp only [↓reduceIte]
    have h1 : (c0 : ℝ) = 1 := by rw [hadd hA]; norm_num
    rw [h1, mul_one] at hwc hws ⊢
    have f := add_fin fw fs (big4096 (by linarith only [hwc, hws, hs]))
    refine ⟨f, ?_⟩
    have := rn64 (val w + val s)
    rw [← add_val f] at this
    linarith only [this, abs_nonneg (val w), show (0 : ℝ) ≤ 1 / 2 ^ 1075 by norm_num]

/-- `s`. -/
private theorem lnS_step {P : LR64Words} {c t : ℚ} (fC : Fin64 (d64 P.wC)) (vC : val (d64 P.wC) = c)
    {T kf : Binary64} (fT : Fin64 T) (vT : val T = t) (hkf : Fin64 kf) {k : ℤ} (hkv : val kf = k)
    (hkb : |(k : ℝ)| ≤ 1024) (hC0 : (0 : ℝ) ≤ c) (hC1 : (c : ℝ) ≤ 1) (ht : |(t : ℝ)| ≤ 1) :
    Fin64 (lnSN P kf T) ∧ |val (lnSN P kf T) - (k * c + t)| ≤
      101 / 100 / 2 ^ 53 * |(k : ℝ) * c| + 1 / 2 ^ 53 * |(k : ℝ) * c + t| + 3 * (1 / 2 ^ 1075) ∧
      ((k : ℝ) = 0 → val (lnSN P kf T) = t) := by
  have hkc : |(k : ℝ) * c| ≤ 1024 := by
    rw [abs_mul, abs_of_nonneg hC0]
    have := mul_le_mul hkb hC1 hC0 (by norm_num); linarith only [this]
  have hs := abs_add_le ((k : ℝ) * c) t
  unfold lnSN
  split_ifs with hc
  · have c1 : (c : ℝ) = 1 := by
      obtain ⟨-, v1⟩ := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      rw [← vC, hc, v1]; norm_num
    rw [c1, mul_one] at hs hkc ⊢
    have f := add_fin hkf fT (big4096 (by rw [hkv, vT]; linarith only [hs, hkc, ht]))
    have v := add_val f
    rw [hkv, vT] at v
    refine ⟨f, ?_, fun h0 => ?_⟩
    · have := rn64 ((k : ℝ) + t)
      rw [← v] at this
      linarith only [this, abs_nonneg (k : ℝ), show (0 : ℝ) ≤ 1 / 2 ^ 1075 by norm_num]
    · rw [v, h0, zero_add, ← vT]; exact roundAt_of_onGrid (onGrid_val fT)
  · obtain ⟨f, e⟩ := mul_add_one hkf fC fT (B := 1100) (by rw [hkv, vC]; linarith only [hkc])
      (by rw [hkv, vC, vT]; linarith only [hs, hkc, ht]) (by norm_num)
    rw [hkv, vC, vT] at e
    refine ⟨f, e.trans (le_of_eq (by ring)), fun h0 => ?_⟩
    have fm := mul_fin hkf fC (big4096 (by rw [hkv, vC]; linarith only [hkc]))
    rw [add_val f, mul_val fm, hkv, h0, zero_mul, roundAt_of_onGrid onGrid_zero, zero_add]
    rw [roundAt_of_onGrid (onGrid_val fT), vT]

/-- `w`: the difference is exact. -/
private theorem lnW_step {z c R : Binary64} (fz : Fin64 z) (fc : Fin64 c) (fR : Fin64 R)
    (hz1 : 7 / 10 ≤ val z) (hz2 : val z ≤ 141 / 100) (hc0 : 0 < val c) {r : ℝ} (hr : r = 1 / val c)
    (hR : |val R * val c - 1| ≤ 1 / 2 ^ 53) (hw : |val z * r - 1| ≤ 1 / 1010) :
    Fin64 ((z - c) * R) ∧ |val ((z - c) * R) - (val z * r - 1)| ≤
      21 / 10 / 2 ^ 53 * |val z * r - 1| + 1 / 2 ^ 1075 := by
  have e0 : val z - val c = (val z * r - 1) * val c := by rw [hr]; field_simp
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have m1 := mul_le_mul_of_nonneg_right w1 hc0.le
  have m2 := mul_le_mul_of_nonneg_right w2 hc0.le
  rw [← e0] at m1 m2
  have hc1 : 69 / 100 ≤ val c := by linarith only [m2, hz1]
  have hc2 : val c ≤ 142 / 100 := by linarith only [m1, hz2]
  have hlo : ∀ {x : Binary64}, Fin64 x → 69 / 100 ≤ val x → ∃ n : ℤ, val x = n * 2 ^ (-53 : ℤ) := by
    intro x fx h
    exact exists_int_of_le (onGrid_val fx) (-1) (by
      rw [abs_of_pos (by linarith only [h])]; norm_num; linarith only [h])
  obtain ⟨a, ha⟩ := hlo fz (by linarith only [hz1])
  obtain ⟨b, hb⟩ := hlo fc hc1
  have hg : OnGrid (val z - val c) := by
    have e : val z - val c = ((a - b : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by rw [ha, hb]; push_cast; ring
    have hs : |val z - val c| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [m1, hc2], by linarith only [m2, hc2]⟩
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    rw [e, abs_mul, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 53)] at hs
    have : |((a - b : ℤ) : ℝ)| < 2 ^ 53 := by linarith only [hs]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have fd := sub_fin fz fc (big4096 (abs_le.2 ⟨by linarith only [hz1, hc2], by linarith only [hz2, hc1]⟩))
  have vd : val (z - c) = val z - val c := sub_exact fd hg
  set ws := val z * r - 1
  have e1 : val (z - c) * val R - ws = ws * (val R * val c - 1) := by rw [vd, e0]; ring
  have b1 : |val (z - c) * val R - ws| ≤ |ws| * (1 / 2 ^ 53) := by
    rw [e1, abs_mul]; exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)
  have b2 := abs_sub_abs_le_abs_sub (val (z - c) * val R) ws
  obtain ⟨f, e, -⟩ := mul_step fd fR (B := 1) (by linarith only [b1, b2, hw]) (by norm_num)
  refine ⟨f, ?_⟩
  have b3 := abs_sub_le (val ((z - c) * R)) (val (z - c) * val R) ws
  linarith only [b1, b2, b3, e, abs_nonneg ws]

/-- `Mathri.Log.lnS_far` with the rounding of the product. -/
private theorem lnS_farN {L k c t lr s Y ws : ℝ} (hL1 : 69 / 100 ≤ L) (hk : 1 ≤ |k|)
    (hc : |c * L - Real.log 2| ≤ 27 / 100 / 2 ^ 53) (ht : |t| ≤ 1) (hln : |t * L + lr| ≤ |t| / 2 ^ 61)
    (hY : Y = (k * Real.log 2 - lr) / L + ws) (hG : 33 / 100 * |k| ≤ L * |Y|)
    (hws : |ws| * L ≤ 1 / 1000)
    (hs : |s - (k * c + t)| ≤
      101 / 100 / 2 ^ 53 * |k * c| + 1 / 2 ^ 53 * |k * c + t| + 3 * (1 / 2 ^ 1075)) :
    |s - (k * Real.log 2 - lr) / L| ≤ 4 / 2 ^ 53 * |Y| + 4 * (1 / 2 ^ 1075) := by
  have hL0 : 0 < L := by linarith only [hL1]
  have hη : (0 : ℝ) ≤ 1 / 2 ^ 1075 := by norm_num
  have hd := abs_nonneg (k * c + t)
  have h1 := lnS_far (s := k * c + t + 1 / 2 ^ 53 * |k * c + t|) hL1 hk hc ht hln hY hG hws (by
    rw [add_sub_cancel_left, abs_of_nonneg (by linarith only [hd])]; linarith only [hη])
  have h1' := lnS_far (s := k * c + t - 1 / 2 ^ 53 * |k * c + t|) hL1 hk hc ht hln hY hG hws (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by linarith only [hd])]; linarith only [hη])
  have h2 : |k * c| ≤ 211 / 100 * |Y| := by
    have h3 : |k * c| * L ≤ 211 / 100 * |Y| * L := by
      have e : |k * c| * L = |k| * |c * L| := by
        rw [abs_mul, abs_mul, abs_of_pos hL0]; ring
      have h4 : |c * L| ≤ 6932 / 10000 := by
        have := abs_sub_abs_le_abs_sub (c * L) (Real.log 2)
        rw [abs_of_pos (by linarith only [Real.log_two_gt_d9] : (0 : ℝ) < Real.log 2)] at this
        linarith only [this, hc, Real.log_two_lt_d9]
      have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg k)
      rw [e]; linarith only [h5, hG, mul_nonneg hL0.le (abs_nonneg Y)]
    exact le_of_mul_le_mul_right h3 hL0
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h1'
  obtain ⟨a5, a6⟩ := abs_le.1 hs
  exact abs_le.2 ⟨by linarith only [a3, a5, h2, hη, abs_nonneg Y], by linarith only [a2, a6, h2, hη, abs_nonneg Y]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **The fast path**: within `2^p` ulp of `log_b x` on every positive normal `x`. -/
theorem lnFastN_spec {P : LR64Words} {C : List (BitVec 64)} {Q : LRQ} {L : ℝ} {Llo Lhi c c0 φ : ℚ} {p : ℕ}
    (hI : LNInstN P C Q L Llo Lhi c c0 φ p) (h1 : lnOneOKN P C Q = true) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) :
    Fin64 (lnFastN P C Q x) ∧
      |val (lnFastN P C Q x) - Real.log (val x) / L| ≤ 2 ^ (p : ℤ) * ulp (Real.log (val x) / L) := by
  by_cases hx1 : val x = 1
  · have h2 := beq_iff_eq.1 h1
    rw [← lf_eq_one hx hx1] at h2
    generalize lnFastN P C Q x = y at h2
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
  obtain ⟨hRl, hCl, hTl, hT⟩ := lnTabN_spec hI.tab
  obtain ⟨r', c', t, fR, vR, fc, vc, fT, vT, hc0, hrc, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, htb, hln, hzr⟩ := lnEntry_spec hE hI.hL
  have hc0' : (0 : ℝ) < c' := by exact_mod_cast hc0
  have hrc' : |(r' : ℝ) * c' - 1| ≤ 1 / 2 ^ 53 := by
    have : ((|r' * c' - 1| : ℚ) : ℝ) ≤ ((1 / 2 ^ 53 : ℚ) : ℝ) := by exact_mod_cast hrc
    push_cast at this; exact this
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r = c'⁻¹ := ⟨_, rfl⟩
  rw [← hr] at hr0 hln hzr
  have hrr : (r : ℝ) = 1 / c' := by rw [hr]; push_cast; rw [one_div]
  have hTab : ∀ T : List (BitVec 64), T.length = 512 →
      l64Tab T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 43) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab; rw [hTl, hjj]
  unfold lnFastN
  simp only []
  rw [hTab _ hRl, hTab _ hCl, hTab _ hTl, hzw]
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
  obtain ⟨fs, es, hs0⟩ := lnS_step fC vC fT vT hkf hkv hkb hC0 hC1 htb
  set s := lnSN P kf (ExecFloat.Binary.ofNatBits (P.T.getD j 0).toNat)
  -- `w`
  set ws := z * r - 1 with hwsd
  obtain ⟨fw, ew⟩ := lnW_step fZ fc fR (by rw [vZ]; exact hz7) (by rw [vZ]; exact hz141)
    (by rw [vc]; exact hc0') (r := r) (by rw [vc]; exact hrr) (by rw [vc, vR]; exact hrc') (by rw [vZ]; exact hwsb)
  rw [vZ, ← hwsd] at ew
  set w : Binary64 := (ExecFloat.Binary.ofNatBits zw - ExecFloat.Binary.ofNatBits (C.getD j 0).toNat) *
    ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat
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
  have hkc : |(k : ℝ) * c| ≤ 1024 := by
    rw [abs_mul, abs_of_nonneg hC0]
    have := mul_le_mul hkb hC1 hC0 (by norm_num); linarith only [this]
  have hsv : |val s| ≤ 1100 := by
    have := abs_sub_abs_le_abs_sub (val s) ((k : ℝ) * c + t)
    have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
    linarith only [this, es, hsb, hη, hkc]
  have hab : |val w * c0 + val s| ≤ 1200 := by
    have := fma_bound hwb hc0b hsv; linarith only [this]
  obtain ⟨fA, eA⟩ := lnA_stepN fC0 vC0 hadd' hc0b fw fs hwb hsv
  set a := lrAN P w s
  have hav : |val a| ≤ 1300 := by
    have := abs_sub_abs_le_abs_sub (val a) (val w * c0 + val s)
    have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
    have hwc : |val w * c0| ≤ 1 := by
      rw [abs_mul]; have := mul_le_mul hwb hc0b (abs_nonneg _) (by norm_num); linarith only [this]
    linarith only [this, eA, hab, hη, hwc]
  -- `y`
  have hwq : |val (w * w) * val (Q.qf w (w * w))| ≤ 3 := by
    rw [abs_mul]
    have := mul_le_mul bw2 hqb (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fy, ey⟩ := mul_add_one fw2 fq fA (B := 1400) (by linarith only [hwq])
    (by have := abs_add_le (val (w * w) * val (Q.qf w (w * w))) (val a); linarith only [this, hwq, hav])
    (by norm_num)
  refine ⟨fy, ?_⟩
  set y := w * w * Q.qf w (w * w) + a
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
        exact hs0 hk0'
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
      have hsum := ln_sumNF hη0 hL1 hL2 hYS hσ ew hwb (hwsb.trans (by norm_num)) ew2 eq hQ eA (by rw [show 3 / 2 ^ 1075 = 3 * (1 / 2 ^ 1075 : ℝ) by ring] at ey; exact ey) hφ1 hP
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
      have hσ := lnS_farN hL1 hk1 hcL htb hln hYS hG hlw es
      have hsum := ln_sumNF hη0 hL1 hL2 hYS hσ ew hwb (hwsb.trans (by norm_num)) ew2 eq hQ eA (by rw [show 3 / 2 ^ 1075 = 3 * (1 / 2 ^ 1075 : ℝ) by ring] at ey; exact ey) hφ1 hP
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
theorem lnFnN_spec {P : LR64Words} {C : List (BitVec 64)} {Q : LRQ} {L : ℝ} {Llo Lhi c c0 φ : ℚ} {p : ℕ}
    (hI : LNInstN P C Q L Llo Lhi c c0 φ p) (h1 : lnOneOKN P C Q = true) {g : Fn1D}
    (hg : (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (g.run x) ∧
      |val (g.run x) - Real.log (val x) / L| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds64 g.run) (name : String) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 ((lnFnN P C Q g name).run x) ∧
      |val ((lnFnN P C Q g name).run x) - Real.log (val x) / L| ≤
        2 ^ (p : ℤ) * ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds64 (lnFnN P C Q g name).run := by
  rw [show (lnFnN P C Q g name).run = lq64G (lnFastN P C Q) g.run from funext (lnFnN_run P C Q g name)]
  refine ⟨fun x hx hpos => ?_, lq64G_ends _ hg.2⟩
  unfold lq64G
  split_ifs with hc
  · exact lnFastN_spec hI h1 hx (lq64_cond hc).2
  · obtain ⟨f, e⟩ := hg.1 x hx hpos
    refine ⟨f, e.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
    · exact zpow_le_zpow_right₀ (by norm_num) (by positivity)
    · exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)

/-- `lnFnN_spec` in base `e`. -/
theorem lnFnN_log {P : LR64Words} {C : List (BitVec 64)} {Q : LRQ} {Llo Lhi c c0 φ : ℚ} {p : ℕ}
    (hI : LNInstN P C Q 1 Llo Lhi c c0 φ p) (h1 : lnOneOKN P C Q = true) {g : Fn1D}
    (hg : LogSpec64 g.run 0) (name : String) : LogSpec64 (lnFnN P C Q g name).run p := by
  unfold LogSpec64 at hg ⊢
  have h := lnFnN_spec hI h1 (g := g) (by simpa only [div_one] using hg) name
  simpa only [div_one] using h

end Mathri.Log
