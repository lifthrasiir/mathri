/-
The last part of the fast paths of the binary64 correctly rounded logarithms, common to every base
and to `log1p`, `asinh`, `acosh` and `atanh`. From an exact `v`, `|v| ≤ 3/512`, the head `s + t` of
the result and the rest `a` but for `G ≈ v²·Q(v)`:

    h  = s + t,  v2 = v·v,  l0 = ((s - h) + t) + a
    q  = fma(v2, fma(v2, fma(v, P5, P4), fma(v, P3, P2)), fma(v, P1, P0))
    l  = fma(v2, q, l0)
    e  = fma(v2, cE·2^-53, |h|·2^-70)
    if h + (l - e) = h + (l + e) then h + l else the slow path

The width `e` is proportional to `v²` but for a small part of `|h|`, as the error is (`lf_sum`): near
`1`, where `h = v`, the test is as sharp as elsewhere, with no branch. When it passes, `h + l` is
between the two equal values, so it is the same number, and it is `RN` of the result (`lfEnd_spec`).
-/
module

public import Mathri.Log.F64.CR.FastErr
public import Mathri.Log2.F64.Fn
public import Mathri.F64.Abs
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.Log2.F64.Kernel
import Mathri.Sinh.F64.CR.Ziv

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words of a fast path: `CH`, `CL`, the leading pair `C0h`, `C0l`, the quintic, the constant
of the test (`cE·2^-53`) and the three tables. -/
structure LFWords where
  wCH : Nat
  wCL : Nat
  c0h : Nat
  c0l : Nat
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  cE : Nat
  R : List (BitVec 64)
  Lh : List (BitVec 64)
  Ll : List (BitVec 64)

/-- `2^-70`. -/
def wP70 : Nat := 0x3b90000000000000

/-! ## The Lean model -/

/-- `|h|`, through its word. -/
def lfAbs (h : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits h) &&&
    0x7fffffffffffffff#64).toNat

/-- The tail `l`. -/
def lfL (P : LFWords) (v v2 l0 : Binary64) : Binary64 :=
  ExecFloat.Binary.fma v2
    (ExecFloat.Binary.fma v2
      (ExecFloat.Binary.fma v2 (ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4))
        (ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2)))
      (ExecFloat.Binary.fma v (d64 P.p1) (d64 P.p0))) l0

/-- The width `e` of the test. -/
def lfE (P : LFWords) (v2 h : Binary64) : Binary64 :=
  ExecFloat.Binary.fma v2 (d64 P.cE) (lfAbs h * d64 wP70)

/-- `h + l`, and the test: a word that is `0` when both ends round alike. -/
def lfOut (P : LFWords) (v s t a : Binary64) : Binary64 × BitVec 64 :=
  let h := s + t
  let v2 := v * v
  let l := lfL P v v2 (((s - h) + t) + a)
  let e := lfE P v2 h
  (h + l, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l - e))) ^^^
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l + e))))

/-- The result, `f` of `h + l`, or `slow` where the test fails. -/
def lfEndF (P : LFWords) (v s t a : Binary64) (f : Binary64 → Binary64) (slow : Binary64) :
    Binary64 :=
  if 0 < (lfOut P v s t a).2.toNat then slow else f (lfOut P v s t a).1

/-- The result, `h + l` or `slow`. -/
abbrev lfEnd (P : LFWords) (v s t a slow : Binary64) : Binary64 := lfEndF P v s t a id slow

/-! ## The error -/

/-- The polynomial and the test of an instance, for `G`, the rest of the logarithm: the words
decode, every coefficient is at most `B`, `v²·Q(v)` is within `φ·2^-53·v²` of `G v`, and `cE` covers
the budget, `κ·2^-53·v²` of other errors included. -/
structure LFPoly (P : LFWords) (G : ℝ → ℝ) (κ B φ cE : ℚ) (p0 p1 p2 p3 p4 p5 : ℚ) : Prop where
  dec : (decodes P.p0 p0 && decodes P.p1 p1 && decodes P.p2 p2 && decodes P.p3 p3 &&
    decodes P.p4 p4 && decodes P.p5 p5 && decodes P.cE (cE / 2 ^ 53)) = true
  bnd : (decide (1 / 5 ≤ B) && decide (B ≤ 3 / 4) && decide (0 ≤ φ) && decide (0 ≤ κ) && decide (cE ≤ 16) &&
    decide (52 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE) && decide (|p0| ≤ B) && decide (|p1| ≤ B) &&
    decide (|p2| ≤ B) && decide (|p3| ≤ B) && decide (|p4| ≤ B) && decide (|p5| ≤ B)) = true
  poly : ∀ v : ℝ, |v| ≤ 23 / 4000 →
    |v * v * quintR p0 p1 p2 p3 p4 p5 v - G v| ≤ φ / 2 ^ 53 * (v * v)

theorem lfAbs_spec {h : Binary64} (fh : Fin64 h) : Fin64 (lfAbs h) ∧ val (lfAbs h) = |val h| := by
  have e : lfAbs h = ExecFloat.Binary.abs h := by
    have hw := toNatBits_lt64 h
    rw [abs_eq_word, lfAbs]
    congr 1
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [e]; exact ⟨abs_fin fh, val_abs fh⟩

/-- Two binary64 numbers with the same word are equal. -/
theorem lf_eq_of_xor {a b : Binary64}
    (h : ¬ 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)).toNat) : a = b := by
  have hx : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)) = 0 :=
    BitVec.eq_of_toNat_eq (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
  have h1 := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 hx)
  simp only [BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (toNatBits_lt64 _), Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h1
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b, h1]

private theorem fma_rnd {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {A B C : ℝ}
    (ha : |val a| ≤ A) (hb : |val b| ≤ B) (hc : |val c| ≤ C) (h : A * B + C ≤ 2 ^ 13) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧
      Rnd (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c) := by
  have h1 := abs_add_le (val a * val b) (val c)
  rw [abs_mul] at h1
  have h2 := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have f := fma_fin fa fb fc (big64 (by linarith only [h1, h2, hc, h]))
  exact ⟨f, by rw [Rnd, fma_val f]; exact rn_err _⟩

private theorem add_rnd {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a + val b| ≤ 2 ^ 13) : Fin64 (a + b) ∧ Rnd (val (a + b)) (val a + val b) := by
  have f := add_fin fa fb (big64 (h.trans (by norm_num)))
  exact ⟨f, by rw [Rnd, add_val f]; exact rn_err _⟩

private theorem mul_rnd {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a * val b| ≤ 2 ^ 13) : Fin64 (a * b) ∧ Rnd (val (a * b)) (val a * val b) := by
  have f := mul_fin fa fb (big64 (h.trans (by norm_num)))
  exact ⟨f, by rw [Rnd, mul_val f]; exact rn_err _⟩

/-- **The test, returning the middle**: `h + l` lies between the two ends. -/
private theorem ziv_mid {h l e : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hy : |val h + val l - y| ≤ δ) (he0 : 0 ≤ val e) (he1 : val e ≤ 1) (hl : |val l| ≤ 2 ^ 34)
    (hH : |val h| ≤ 2 ^ 41) (hm : δ + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val e)
    (heq : h + (l - e) = h + (l + e)) :
    Fin64 (h + l) ∧ val (h + l) = Model.roundAt fmt y := by
  obtain ⟨f1, v1⟩ := Mathri.Sinh.ziv_e fh fl fe hy he0 he1 hl hH hm (congrArg val heq)
  have f2 : Fin64 (h + (l + e)) := heq ▸ f1
  have big : ∀ {x : ℝ}, |x| ≤ 2 ^ 42 → |x| ≤ 2 ^ 64 := fun h => h.trans (by norm_num)
  have b1 : |val l - val e| ≤ 2 ^ 42 := by
    have := abs_sub (val l) (val e); rw [abs_of_nonneg he0] at this
    linarith only [this, hl, he1]
  have b2 : |val l + val e| ≤ 2 ^ 42 := by
    have := abs_add_le (val l) (val e); rw [abs_of_nonneg he0] at this
    linarith only [this, hl, he1]
  obtain ⟨g1, w1⟩ := sub_ok fl fe (big b1)
  obtain ⟨g2, w2⟩ := add_ok fl fe (big b2)
  have m1 : val (l - e) ≤ val l := by
    rw [w1]; exact rn_le (onGrid_val fl) (by linarith only [he0])
  have m2 : val l ≤ val (l + e) := by
    rw [w2]; exact rn_ge (onGrid_val fl) (by linarith only [he0])
  obtain ⟨g, w⟩ := add_ok fh fl (big (by
    have := abs_add_le (val h) (val l); linarith only [this, hl, hH]))
  refine ⟨g, ?_⟩
  have n1 := Model.roundAt_mono fmt (add_le_add_right m1 (val h))
  have n2 := Model.roundAt_mono fmt (add_le_add_right m2 (val h))
  rw [← add_val f1, ← w] at n1
  rw [← add_val f2, ← w, ← heq] at n2
  rw [← v1]
  exact le_antisymm n2 n1

/-- **The end of a fast path**: where the test passes, `h + l` is `RN(Y)`. -/
theorem lfOut_spec {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v s t a : Binary64} {Y : ℝ}
    (fv : Fin64 v) (fs : Fin64 s) (ft : Fin64 t) (fa : Fin64 a) (hv : |val v| ≤ 23 / 4000)
    (hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)) (hsb : |val s| ≤ 1100) (htb : |val t| ≤ 1)
    (ht : val t = 0 ∨ 1 / 2 ^ 100 ≤ |val t|) (hM0 : 1 / 2 ^ 60 ≤ |val s + val t|)
    (ha : |val a| ≤ |val s + val t| / 2 ^ 24)
    (hY : |val s + val t + val a + G (val v) - Y| ≤
      9 / 10 / 2 ^ 70 * |val s + val t| + κ / 2 ^ 53 * (val v * val v))
    (hx : ¬ 0 < (lfOut P v s t a).2.toNat) :
    Fin64 (lfOut P v s t a).1 ∧ val (lfOut P v s t a).1 = Model.roundAt fmt Y := by
  unfold lfOut at hx ⊢
  simp only [] at hx ⊢
  replace hx := lf_eq_of_xor hx
  -- the words
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, dE⟩ := hd
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨f4, w4⟩ := of_decodes d4
  obtain ⟨f5, w5⟩ := of_decodes d5
  obtain ⟨fE, wE⟩ := of_decodes dE
  obtain ⟨f70, w70⟩ := of_decodes (w := wP70) (q := 1 / 2 ^ 70) (by decide +kernel)
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, hκ⟩, hc1⟩, hc⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace hφ := cast hφ; replace hκ := cast hκ; replace hc1 := cast hc1
  replace hc := cast hc; replace b0 := cast b0; replace b1 := cast b1; replace b2 := cast b2
  replace b3 := cast b3; replace b4 := cast b4; replace b5 := cast b5
  push_cast at hB0 hB1 hφ hκ hc1 hc b0 b1 b2 b3 b4 b5 wE w70
  have b34 : ∀ {x : ℝ}, |x| ≤ B → |x| ≤ 1 := fun h => by linarith only [h, hB1]
  have hv' : |val v| ≤ 3 / 512 := hv.trans (by norm_num)
  -- `v²`
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2⟩ := mul_rnd fv fv (by rw [abs_of_nonneg hW0]; linarith only [hW1])
  have hv2 : |val (v * v)| ≤ 1 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  -- `h` and `(s - h) + t`
  obtain ⟨fh, fe1, he1⟩ := l64_f2s fs ft hsg hsb htb ht
  have hst : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  have rh : Rnd (val (s + t)) (val s + val t) := by rw [Rnd, add_val fh]; exact rn_err _
  have hh := (rh.abs_le hst).2
  set h := s + t with hhd
  set e1 := (s - h) + t with he1d
  have be1 : |val e1| ≤ 1 := by
    have := (rh.abs_le hst).1
    rw [show val e1 = -(val h - (val s + val t)) by linarith only [he1], abs_neg]
    linarith only [this]
  have ba : |val a| ≤ 1 := by linarith only [ha, hst]
  obtain ⟨fl0, rl0⟩ := add_rnd fe1 fa (by
    have := abs_add_le (val e1) (val a); linarith only [this, be1, ba])
  have bl0 : |val (e1 + a)| ≤ 3 := by
    have := (rl0.abs_le (X := 2) (by
      have := abs_add_le (val e1) (val a); linarith only [this, be1, ba])).2
    linarith only [this]
  -- the quintic
  obtain ⟨g1, r1⟩ := fma_rnd fv f5 f4 (A := 1) (B := 1) (C := 1) (by linarith only [hv])
    (by rw [w5]; exact b34 b5) (by rw [w4]; exact b34 b4) (by norm_num)
  obtain ⟨g2, r2⟩ := fma_rnd fv f3 f2 (A := 1) (B := 1) (C := 1) (by linarith only [hv])
    (by rw [w3]; exact b34 b3) (by rw [w2]; exact b34 b2) (by norm_num)
  obtain ⟨g4, r4⟩ := fma_rnd fv f1 f0 (A := 1) (B := 1) (C := 1) (by linarith only [hv])
    (by rw [w1]; exact b34 b1) (by rw [w0]; exact b34 b0) (by norm_num)
  rw [w5, w4] at r1; rw [w3, w2] at r2; rw [w1, w0] at r4
  have small : ∀ {r p q : ℝ}, |p| ≤ B → |q| ≤ B → Rnd r (val v * p + q) → |r| ≤ 3 := by
    intro r p q hp hq hr
    have m := mul_le_mul hv' (b34 hp) (abs_nonneg _) (by norm_num)
    have h1 := abs_add_le (val v * p) q
    rw [abs_mul] at h1
    have := (hr.abs_le (X := 2) (by linarith only [h1, m, b34 hq])).2
    linarith only [this]
  have s1 := small b5 b4 r1
  have s2 := small b3 b2 r2
  have s4 := small b1 b0 r4
  obtain ⟨g3, r3⟩ := fma_rnd fv2 g1 g2 hv2 s1 s2 (by norm_num)
  have s3 : |val (ExecFloat.Binary.fma (v * v) (ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4))
      (ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2)))| ≤ 7 := by
    have h1 := abs_add_le (val (v * v) * val (ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4)))
      (val (ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2)))
    rw [abs_mul] at h1
    have h2 := mul_le_mul hv2 s1 (abs_nonneg _) (by norm_num)
    have := (r3.abs_le (X := 6) (by linarith only [h1, h2, s2])).2
    linarith only [this]
  obtain ⟨g5, r5⟩ := fma_rnd fv2 g3 g4 hv2 s3 s4 (by norm_num)
  obtain ⟨hqQ, hq, -⟩ := lf_quint hB0 hB1 hv' b0 b1 b2 b3 b4 b5 rv2 r1 r2 r3 r4 r5
  have hq1 := show _ ≤ (1 : ℝ) from hq.trans (by linarith only [hB1])
  obtain ⟨fl, rl⟩ := fma_rnd fv2 g5 fl0 hv2 hq1 bl0 (by norm_num)
  have hG := hP.poly (val v) hv
  obtain ⟨c1, c2, -⟩ := lf_sum (M := |val s + val t|) (ka := 9 / 10 / 2 ^ 70)
    (by linarith only [hB0]) hB1 hW0 rfl hM0 rv2 hqQ hq hG rh he1 ha hY rl0 rl
  -- the width
  obtain ⟨fab, vab⟩ := lfAbs_spec fh
  obtain ⟨fw, rw'⟩ := mul_rnd fab f70 (by
    rw [vab, w70, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 70)]
    linarith only [hh])
  rw [vab, w70] at rw'
  have hcE : |(cE : ℝ) / 2 ^ 53| ≤ 1 := by
    have h0 : 0 ≤ (cE : ℝ) := by linarith only [hc, hB0, hφ, hκ]
    rw [abs_of_nonneg (by positivity)]; linarith only [hc1]
  have bw : |val (lfAbs h * d64 wP70)| ≤ 1 := by
    have := (rw'.abs_le (X := 1102 / 2 ^ 70) (by
      rw [abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 70)]
      linarith only [hh])).2
    linarith only [this]
  obtain ⟨fe, re⟩ := fma_rnd (A := 1) (B := 1) (C := 1) fv2 fE fw hv2 (by rw [wE]; exact hcE) bw
    (by norm_num)
  rw [wE] at re
  rw [add_assoc (41 / 10 * (B : ℝ))] at c1
  obtain ⟨k0, k1, k2⟩ := lf_width (φ := φ + κ) (by linarith only [hB0]) (add_nonneg hφ hκ) hc hc1
    hW0 hW1 rfl hM0 (hst.trans (by norm_num)) rv2 rh rw' re le_rfl c2
  refine ziv_mid fh fl fe c1 k0 k1 ?_ ?_ k2 hx
  · have hBW := mul_le_mul hB1 hW1 hW0 (by norm_num)
    exact c2.trans (by linarith only [hBW, hst])
  · linarith only [hh]

/-- `lfEnd`, from what `lfOut_spec` says of the test. -/
theorem lfEnd_of {P : LFWords} {v s t a slow : Binary64} {Y : ℝ}
    (h : ¬ 0 < (lfOut P v s t a).2.toNat →
      Fin64 (lfOut P v s t a).1 ∧ val (lfOut P v s t a).1 = Model.roundAt fmt Y)
    (hslow : Fin64 slow ∧ val slow = Model.roundAt fmt Y) :
    Fin64 (lfEnd P v s t a slow) ∧ val (lfEnd P v s t a slow) = Model.roundAt fmt Y := by
  unfold lfEnd lfEndF
  split_ifs with hx
  · exact hslow
  · exact h hx

end Mathri.Log
