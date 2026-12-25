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

public import Mathri.Log.F64.CR.FastQuint
public import Mathri.F64.Abs
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.Log2.F64.Kernel
import Mathri.Sinh.F64.CR.Ziv

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^-70`. -/
def wP70 : Nat := 0x3b90000000000000

/-! ## The Lean model -/

/-- `|h|`, through its word. -/
def lfAbs (h : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits h) &&&
    0x7fffffffffffffff#64).toNat

/-- The width `e` of the test. -/
def lfE (P : LFWords) (v2 h : Binary64) : Binary64 :=
  ExecFloat.Binary.fma v2 (d64 P.cE) (lfAbs h * d64 wP70)

/-- `h + l`, and the test: a word that is `0` when both ends round alike. -/
noncomputable def lfOut (P : LFWords) (v s t a : Binary64) : Binary64 × BitVec 64 :=
  let h := s + t
  let v2 := v * v
  let l := lfL P v v2 (((s - h) + t) + a)
  let e := lfE P v2 h
  (h + l, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l - e))) ^^^
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l + e))))

/-- The result, `f` of `h + l`, or `slow` where the test fails. -/
noncomputable def lfEndF (P : LFWords) (v s t a : Binary64) (f : Binary64 → Binary64) (slow : Binary64) :
    Binary64 :=
  if 0 < (lfOut P v s t a).2.toNat then slow else f (lfOut P v s t a).1

/-- The result, `h + l` or `slow`. -/
noncomputable abbrev lfEnd (P : LFWords) (v s t a slow : Binary64) : Binary64 := lfEndF P v s t a id slow

/-! ## The error -/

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

private theorem ziv_fin0 {l e : Binary64} (fl : Fin64 l) (fe : Fin64 e) (he0 : 0 ≤ val e)
    (he1 : val e ≤ 1) (hl : |val l| ≤ 2 ^ 34) : Fin64 (l - e) ∧ Fin64 (l + e) := by
  have big : ∀ {x : ℝ}, |x| ≤ 2 ^ 42 → |x| ≤ 2 ^ 64 := fun h => h.trans (by norm_num)
  refine ⟨(sub_ok fl fe (big ?_)).1, (add_ok fl fe (big ?_)).1⟩
  · have := abs_sub (val l) (val e); rw [abs_of_nonneg he0] at this
    linarith only [this, hl, he1]
  · have := abs_add_le (val l) (val e); rw [abs_of_nonneg he0] at this
    linarith only [this, hl, he1]

private theorem ziv_fin {h l e : Binary64} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e) (he0 : 0 ≤ val e)
    (he1 : val e ≤ 1) (hl : |val l| ≤ 2 ^ 34) (hH : |val h| ≤ 2 ^ 41) :
    Fin64 (h + (l - e)) ∧ Fin64 (h + (l + e)) := by
  obtain ⟨g1, g2⟩ := ziv_fin0 fl fe he0 he1 hl
  have key : ∀ z : ℝ, |z| ≤ 2 ^ 34 + 1 → |val h + Model.roundAt fmt z| ≤ 2 ^ 64 := by
    intro z hz
    have h1 := rn_abs z
    have h2 := abs_add_le (val h) (Model.roundAt fmt z)
    linarith only [h1, h2, hz, hH]
  refine ⟨(add_ok fh g1 ?_).1, (add_ok fh g2 ?_).1⟩
  · rw [sub_val g1]; refine key _ ?_
    have := abs_sub (val l) (val e); rw [abs_of_nonneg he0] at this
    linarith only [this, hl, he1]
  · rw [add_val g2]; refine key _ ?_
    have := abs_add_le (val l) (val e); rw [abs_of_nonneg he0] at this
    linarith only [this, hl, he1]

/-- **The test, returning the middle**: `h + l` lies between the two ends. -/
private theorem ziv_mid_val {h l e : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hy : |val h + val l - y| ≤ δ) (he0 : 0 ≤ val e) (he1 : val e ≤ 1) (hl : |val l| ≤ 2 ^ 34)
    (hH : |val h| ≤ 2 ^ 41) (hm : δ + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val e)
    (heq : val (h + (l - e)) = val (h + (l + e))) (f2 : Fin64 (h + (l + e))) :
    Fin64 (h + l) ∧ val (h + l) = Model.roundAt fmt y := by
  obtain ⟨f1, v1⟩ := Mathri.Sinh.ziv_e fh fl fe hy he0 he1 hl hH hm heq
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

/-- `ziv_mid_val` where the two ends are the same number. -/
theorem ziv_mid {h l e : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hy : |val h + val l - y| ≤ δ) (he0 : 0 ≤ val e) (he1 : val e ≤ 1) (hl : |val l| ≤ 2 ^ 34)
    (hH : |val h| ≤ 2 ^ 41) (hm : δ + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val e)
    (heq : h + (l - e) = h + (l + e)) :
    Fin64 (h + l) ∧ val (h + l) = Model.roundAt fmt y :=
  ziv_mid_val fh fl fe hy he0 he1 hl hH hm (congrArg val heq) (ziv_fin fh fl fe he0 he1 hl hH).2

/-- `ziv_mid_val` where the lower end is not below the upper one. -/
theorem ziv_mid_lt {h l e : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hy : |val h + val l - y| ≤ δ) (he0 : 0 ≤ val e) (he1 : val e ≤ 1) (hl : |val l| ≤ 2 ^ 34)
    (hH : |val h| ≤ 2 ^ 41) (hm : δ + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val e)
    (hlt : ¬ h + (l - e) < h + (l + e)) :
    Fin64 (h + l) ∧ val (h + l) = Model.roundAt fmt y := by
  obtain ⟨f1, f2⟩ := ziv_fin fh fl fe he0 he1 hl hH
  rw [lt_iff f1 f2, not_lt] at hlt
  refine ziv_mid_val fh fl fe hy he0 he1 hl hH hm (le_antisymm ?_ hlt) f2
  obtain ⟨g1, g2⟩ := ziv_fin0 fl fe he0 he1 hl
  rw [add_val f1, add_val f2, sub_val g1, add_val g2]
  exact Model.roundAt_mono fmt (add_le_add_right
    (Model.roundAt_mono fmt (by linarith only [he0])) _)

/-- What the end of a fast path asks of `v`, `s`, `t` and `a`, for a result `Y` that is
`s + t + a + G(v)` but for a small part of `s + t` and `κ·2^-53·v²`. -/
structure LFPreF (G : ℝ → ℝ) (κ : ℝ) (v s t a : Binary64) (Y : ℝ) : Prop where
  fv : Fin64 v
  fs : Fin64 s
  ft : Fin64 t
  fa : Fin64 a
  hv : |val v| ≤ 23 / 4000
  hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)
  hsb : |val s| ≤ 1100
  htb : |val t| ≤ 1
  ht : val t = 0 ∨ 1 / 2 ^ 100 ≤ |val t|
  hM0 : 1 / 2 ^ 60 ≤ |val s + val t|
  ha : |val a| ≤ |val s + val t| / 2 ^ 24
  hY : |val s + val t + val a + G (val v) - Y| ≤
    9 / 10 / 2 ^ 70 * |val s + val t| + κ / 2 ^ 53 * (val v * val v)

/-- `LFPreF` with a larger rest `a`, up to `2^-20·|s + t|`: for the ends without FMA. -/
structure LFPreN (G : ℝ → ℝ) (κ : ℝ) (v s t a : Binary64) (Y : ℝ) : Prop where
  fv : Fin64 v
  fs : Fin64 s
  ft : Fin64 t
  fa : Fin64 a
  hv : |val v| ≤ 23 / 4000
  hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)
  hsb : |val s| ≤ 1100
  htb : |val t| ≤ 1
  ht : val t = 0 ∨ 1 / 2 ^ 100 ≤ |val t|
  hM0 : 1 / 2 ^ 60 ≤ |val s + val t|
  ha : |val a| ≤ |val s + val t| / 2 ^ 20
  hY : |val s + val t + val a + G (val v) - Y| ≤
    9 / 10 / 2 ^ 70 * |val s + val t| + κ / 2 ^ 53 * (val v * val v)

theorem LFPreF.toN {G : ℝ → ℝ} {κ : ℝ} {v s t a : Binary64} {Y : ℝ} (h : LFPreF G κ v s t a Y) :
    LFPreN G κ v s t a Y :=
  ⟨h.fv, h.fs, h.ft, h.fa, h.hv, h.hsg, h.hsb, h.htb, h.ht, h.hM0,
    h.ha.trans (by linarith only [abs_nonneg (val s + val t)]), h.hY⟩

/-- The head `h = s + t` and the tail `l`. -/
noncomputable def lfHL (P : LFWords) (v s t a : Binary64) : Binary64 × Binary64 :=
  (s + t, lfL P v (v * v) (((s - (s + t)) + t) + a))

/-- **The head and the tail** against the result. -/
theorem lfHL_spec {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreF G κ v s t a Y) :
    Fin64 (v * v) ∧ Rnd (val (v * v)) (val v * val v) ∧ val v * val v ≤ 1 / 2 ^ 14 ∧
      Fin64 (lfHL P v s t a).1 ∧ Rnd (val (lfHL P v s t a).1) (val s + val t) ∧
      Fin64 (lfHL P v s t a).2 ∧
      |val (lfHL P v s t a).1 + val (lfHL P v s t a).2 - Y| ≤
        (41 / 10 * (B : ℝ) + φ + κ) / 2 ^ 53 * (val v * val v) +
          (9 / 10 / 2 ^ 70 + 1 / 2 ^ 75) * |val s + val t| ∧
      |val (lfHL P v s t a).2| ≤ 102 / 100 * (B : ℝ) * (val v * val v) + |val s + val t| / 2 ^ 23 := by
  obtain ⟨fv, fs, ft, fa, hv, hsg, hsb, htb, ht, hM0, ha, hY⟩ := H
  unfold lfHL
  simp only []
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1
  push_cast at hB0 hB1
  have hv' : |val v| ≤ 3 / 512 := hv.trans (by norm_num)
  -- `v²`
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2⟩ := lf_mul fv fv (by rw [abs_of_nonneg hW0]; linarith only [hW1])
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
  obtain ⟨fl0, rl0⟩ := lf_add fe1 fa (by
    have := abs_add_le (val e1) (val a); linarith only [this, be1, ba])
  have bl0 : |val (e1 + a)| ≤ 3 := by
    have := (rl0.abs_le (X := 2) (by
      have := abs_add_le (val e1) (val a); linarith only [this, be1, ba])).2
    linarith only [this]
  -- the quintic
  obtain ⟨q, fq, hqQ, hq, hlq⟩ := lfL_quint hP fv hv fv2 rv2 (e1 + a)
  have hq1 : |val q| ≤ (1 : ℝ) := hq.trans (by linarith only [hB1])
  obtain ⟨fl, rl⟩ := lf_fma fv2 fq fl0 hv2 hq1 bl0 (by norm_num)
  rw [← hlq] at fl rl
  have hG := hP.poly (val v) hv
  obtain ⟨c1, c2, -⟩ := lf_sum (M := |val s + val t|) (ka := 9 / 10 / 2 ^ 70)
    (by linarith only [hB0]) hB1 hW0 rfl hM0 rv2 hqQ hq hG rh he1 ha hY rl0 rl
  exact ⟨fv2, rv2, hW1, fh, rh, fl, c1, c2⟩

/-- **The kernel value** `h + l` of `lfOut`, without the test: its error and the size of `l`, with
`W = v²` and `M = |s + t|`. -/
theorem lfCore_spec {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v s t a : Binary64} {Y : ℝ}
    (fv : Fin64 v) (fs : Fin64 s) (ft : Fin64 t) (fa : Fin64 a) (hv : |val v| ≤ 23 / 4000)
    (hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)) (hsb : |val s| ≤ 1100) (htb : |val t| ≤ 1)
    (ht : val t = 0 ∨ 1 / 2 ^ 100 ≤ |val t|) (hM0 : 1 / 2 ^ 60 ≤ |val s + val t|)
    (ha : |val a| ≤ |val s + val t| / 2 ^ 24)
    (hY : |val s + val t + val a + G (val v) - Y| ≤
      9 / 10 / 2 ^ 70 * |val s + val t| + κ / 2 ^ 53 * (val v * val v)) :
    Fin64 (s + t) ∧ Fin64 (lfL P v (v * v) (((s - (s + t)) + t) + a)) ∧ Fin64 (v * v) ∧
      Rnd (val (v * v)) (val v * val v) ∧ Rnd (val (s + t)) (val s + val t) ∧
      |val (s + t)| ≤ 1102 ∧
      |val (s + t) + val (lfL P v (v * v) (((s - (s + t)) + t) + a)) - Y| ≤
        (41 / 10 * (B : ℝ) + (φ + κ)) / 2 ^ 53 * (val v * val v) +
          (9 / 10 / 2 ^ 70 + 1 / 2 ^ 75) * |val s + val t| ∧
      |val (lfL P v (v * v) (((s - (s + t)) + t) + a))| ≤
        102 / 100 * B * (val v * val v) + |val s + val t| / 2 ^ 23 := by
  obtain ⟨fv2, rv2, -, fh, rh, fl, c1, c2⟩ :=
    lfHL_spec hP ⟨fv, fs, ft, fa, hv, hsg, hsb, htb, ht, hM0, ha, hY⟩
  unfold lfHL at fh rh fl c1 c2
  simp only [] at fh rh fl c1 c2
  have hst : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  exact ⟨fh, fl, fv2, rv2, rh, (rh.abs_le hst).2.trans (by norm_num), by rw [← add_assoc]; exact c1, c2⟩

/-- What a kernel `h + l` near `Y` gives before any test: `e` covers its error and the rounding of
`l ∓ e`. `W` is `v²` and `M` the size of `h`. -/
structure LFKNear (h l e : Binary64) (cE B W M Y : ℝ) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  fe : Fin64 e
  e0 : 0 ≤ val e
  e1 : val e ≤ 1
  e2 : val e ≤ cE * W / 2 ^ 53 * (1 + 1 / 2 ^ 50) + M / 2 ^ 70 * (1 + 1 / 2 ^ 48)
  hl : |val l| ≤ 102 / 100 * B * W + M / 2 ^ 23
  hh : |(|val h| - M)| ≤ M / 2 ^ 53 + 1 / 2 ^ 200
  hH : |val h| ≤ 1102
  hL : |val l| ≤ 1
  near : |val h + val l - Y| + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val e

/-- **The rounding test** on a kernel near `Y`. -/
theorem LFKNear.ziv {h l e : Binary64} {cE B W M Y : ℝ} (k : LFKNear h l e cE B W M Y)
    (heq : h + (l - e) = h + (l + e)) : Fin64 (h + l) ∧ val (h + l) = Model.roundAt fmt Y :=
  ziv_mid k.fh k.fl k.fe le_rfl k.e0 k.e1 (k.hL.trans (by norm_num)) (k.hH.trans (by norm_num)) k.near heq

/-- **The end of a fast path**, without its test. -/
theorem lfOut_near {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v s t a : Binary64} {Y : ℝ}
    (fv : Fin64 v) (fs : Fin64 s) (ft : Fin64 t) (fa : Fin64 a) (hv : |val v| ≤ 23 / 4000)
    (hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)) (hsb : |val s| ≤ 1100) (htb : |val t| ≤ 1)
    (ht : val t = 0 ∨ 1 / 2 ^ 100 ≤ |val t|) (hM0 : 1 / 2 ^ 60 ≤ |val s + val t|)
    (ha : |val a| ≤ |val s + val t| / 2 ^ 24)
    (hY : |val s + val t + val a + G (val v) - Y| ≤
      9 / 10 / 2 ^ 70 * |val s + val t| + κ / 2 ^ 53 * (val v * val v)) :
    LFKNear (s + t) (lfL P v (v * v) (((s - (s + t)) + t) + a)) (lfE P (v * v) (s + t)) cE B
      (val v * val v) |val s + val t| Y := by
  obtain ⟨fh, fl, fv2, rv2, rh, hh, c1, c2⟩ := lfCore_spec hP fv fs ft fa hv hsg hsb htb ht hM0 ha hY
  -- the words
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨fE, wE⟩ := of_decodes hd.2
  obtain ⟨f70, w70⟩ := of_decodes (w := wP70) (q := 1 / 2 ^ 70) (by decide +kernel)
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, hκ⟩, hc1⟩, hc⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace hφ := cast hφ; replace hκ := cast hκ
  replace hc1 := cast hc1; replace hc := cast hc
  push_cast at hB0 hB1 hφ hκ hc1 hc wE w70
  have hv' : |val v| ≤ 3 / 512 := hv.trans (by norm_num)
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  have hv2 : |val (v * v)| ≤ 1 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  have hst : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  set h := s + t with hhd
  -- the width
  obtain ⟨fab, vab⟩ := lfAbs_spec fh
  obtain ⟨fw, rw'⟩ := lf_mul fab f70 (by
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
  obtain ⟨fe, re⟩ := lf_fma (A := 1) (B := 1) (C := 1) fv2 fE fw hv2 (by rw [wE]; exact hcE) bw
    (by norm_num)
  rw [wE] at re
  obtain ⟨k0, k1, k2, k3⟩ := lf_width (φ := φ + κ) (by linarith only [hB0]) (add_nonneg hφ hκ) hc hc1
    hW0 hW1 rfl hM0 (hst.trans (by norm_num)) rv2 rh rw' re le_rfl c2
  refine ⟨fh, fl, fe, k0, k1, k3, c2, ?_, hh.trans (by norm_num), ?_,
    (add_le_add (add_le_add c1 le_rfl) le_rfl).trans k2⟩
  · have := abs_abs_sub_abs_le (val h) (val s + val t)
    exact this.trans rh
  · have hBW := mul_le_mul hB1 hW1 hW0 (by norm_num)
    exact c2.trans (by linarith only [hBW, hst])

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
    Fin64 (lfOut P v s t a).1 ∧ val (lfOut P v s t a).1 = Model.roundAt fmt Y :=
  (lfOut_near hP fv fs ft fa hv hsg hsb htb ht hM0 ha hY).ziv (lf_eq_of_xor hx)

/-- `lfOut_near`, from `LFPreF`. -/
theorem lfHL_near {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreF G κ v s t a Y) :
    LFKNear (lfHL P v s t a).1 (lfHL P v s t a).2 (lfE P (v * v) (lfHL P v s t a).1) cE B
      (val v * val v) |val s + val t| Y :=
  lfOut_near hP H.fv H.fs H.ft H.fa H.hv H.hsg H.hsb H.htb H.ht H.hM0 H.ha H.hY

/-- `lfOut_spec`, from `LFPreF`. -/
theorem lfOut_pre {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreF G κ v s t a Y) (hx : ¬ 0 < (lfOut P v s t a).2.toNat) :
    Fin64 (lfOut P v s t a).1 ∧ val (lfOut P v s t a).1 = Model.roundAt fmt Y :=
  lfOut_spec hP H.fv H.fs H.ft H.fa H.hv H.hsg H.hsb H.htb H.ht H.hM0 H.ha H.hY hx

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
