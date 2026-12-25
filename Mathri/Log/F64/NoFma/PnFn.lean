/-
The program of the lower tiers of the binary64 logarithms (`Mathri.Log.F64.PnKer`) without FMA. `z - C[iw]` is exact, so
with `R[iw]` near `1/C[iw]` and `T[iw] = log_b C[iw]`,

    w = (z - C[iw])·R[iw]          two roundings of `z/C - 1`
    s = (kk - 1024)·C + T[iw]
    y = w2·q + (s + w·C0)

is within `2^p` ulp (`lnFnN_spec` in `Mathri.Log.F64.NoFma.PnKer`): `C` is chosen so that `T` is within `2^-61` of itself of `log_b C`.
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
def RowOKN (Llo Lhi : ℚ) (i : ℕ) (rw cw tw : BitVec 64) : Prop :=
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

theorem lnTabN_spec {Llo Lhi : ℚ} {R C T : List (BitVec 64)} (h : lnTabOKN Llo Lhi R C T = true) :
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
  .note (.rem "x = 2^kk * z, z near 1; iw = table index") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x]
  (.let_ "u" (.iadd (v# 0) (.word wAdd9))
  -- kk: [u, ix, x]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x]
  (.let_ "iw" (.shr (v# 1) 43)
  -- w: [iw, kk, u, ix, x]
  (.note (.rem "w = (z - C[iw])*R[iw], small, R = 1/C; q the polynomial in w after its first term") <|
   .let_ "w" (.mul64 (.sub64 (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
      (l64TabIR C (v# 0))) (l64TabIR P.R (v# 0)))
  -- w2: [w, iw, kk, u, ix, x]
  (.let_ "w2" (.mul64 (v# 0) (v# 0))
  -- q: [w2, w, iw, kk, u, ix, x]
  (.let_ "q" Q.qIR
  -- kf: [q, w2, w, iw, kk, u, ix, x]
  (.note (.rem "s = kf * log(2) + log(C[iw]) in the result's base; the result is s + c0*w + w^2*q") <|
   .let_ "kf" (.sub64 (.ofBits64 (.iadd (v# 4) (.word 0x4330000000000000#64))) (.f64 0x4330000000000400))
  -- s: [kf, q, w2, w, iw, kk, u, ix, x]
  (.let_ "s" (.add64 (if P.wC = 0x3ff0000000000000 then v# 0 else .mul64 (v# 0) (.f64 P.wC))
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
  ⟨name, .note (.rem "Fast path on positive normal x; the general program on all other inputs") <|
    .ite (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) (lnFastNIR P C Q) g.body⟩

theorem lnFnN_run (P : LR64Words) (C : List (BitVec 64)) (Q : LRQ) (g : Fn1D) (name : String)
    (x : Binary64) : (lnFnN P C Q g name).run x = lq64G (lnFastN P C Q) g.run x := by
  unfold lnFnN Fn1D.run Exp.eval lq64G
  simp only [Exp.evalP, lnFastNIR_eval, Env.get, decide_eq_true_eq]

/-! ## The roundings, step by step -/

/-- `a·b + c` in two operations: finite, an error of `1.01` units of the product and one of the sum. -/
theorem mul_add_one {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {B : ℝ}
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
theorem lnA_stepN {P : LR64Words} {c0 : ℚ} (hc0 : Fin64 (d64 P.c0)) (vc0 : val (d64 P.c0) = c0)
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
theorem lnS_step {P : LR64Words} {c t : ℚ} (fC : Fin64 (d64 P.wC)) (vC : val (d64 P.wC) = c)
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
theorem lnW_step {z c R : Binary64} (fz : Fin64 z) (fc : Fin64 c) (fR : Fin64 R)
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
theorem lnS_farN {L k c t lr s Y ws : ℝ} (hL1 : 69 / 100 ≤ L) (hk : 1 ≤ |k|)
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

end Mathri.Log
