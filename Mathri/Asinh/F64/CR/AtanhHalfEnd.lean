/-
The end of the fast path of the binary64 correctly rounded `atanh`, `log(X + T)/2` in base `e²`: that of
`Mathri.Log.F64.CR.FastEnd` on `w = v/2` in place of `v`, so that nothing is halved at the end:

    h  = s + w,  w2 = w·w,  l0 = ((s - h) + w) + a
    q  = fma(w2, fma(w2, fma(w, 2^7·P5, 2^6·P4), fma(w, 2^5·P3, 2^4·P2)), fma(w, 2^3·P1, 2^2·P0))
    l  = fma(w2, q, l0)
    e  = fma(w2, 2^2·cE·2^-53, |h|·2^-70)
    if h + (l - e) = h + (l + e) then h + l else the slow path

with `P0 … P5` and `cE` those of base `e²` for `v` (`Mathri.Log.LFPoly` with `L = 2`). Every step is a power
of two times the step on `v`, and so is its rounding (`rnd_scale`): the error analysis on real
numbers is that of `Mathri.Log.F64.CR.FastErr`, unchanged.
-/
module

public import Mathri.Log.F64.CR.FastEnd
public import Mathri.Log.F64.CR.FastPoly
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Split
import Mathri.Log2.F64.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `2^n·c`, from that of a normal `c`. -/
abbrev ahWord (n w : Nat) : Nat := w + n * 2 ^ 52

/-! ## The Lean model -/

/-- The tail `l`. -/
noncomputable def ahL (P : LFWords) (w w2 l0 : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w2
    (ExecFloat.Binary.fma w2
      (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma w (d64 (ahWord 7 P.p5)) (d64 (ahWord 6 P.p4)))
        (ExecFloat.Binary.fma w (d64 (ahWord 5 P.p3)) (d64 (ahWord 4 P.p2))))
      (ExecFloat.Binary.fma w (d64 (ahWord 3 P.p1)) (d64 (ahWord 2 P.p0)))) l0

/-- The width `e` of the test. -/
def ahE (P : LFWords) (w2 h : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w2 (d64 (ahWord 2 P.cE)) (lfAbs h * d64 wP70)

/-- `h + l`, and the test: a word that is `0` when both ends round alike. -/
noncomputable def ahOut (P : LFWords) (w s a : Binary64) : Binary64 × BitVec 64 :=
  let h := s + w
  let w2 := w * w
  let l := ahL P w w2 (((s - h) + w) + a)
  let e := ahE P w2 h
  (h + l, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l - e))) ^^^
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l + e))))

/-- The result, `h + l`, or `slow` where the test fails. -/
noncomputable def ahEnd (P : LFWords) (w s a slow : Binary64) : Binary64 :=
  if 0 < (ahOut P w s a).2.toNat then slow else (ahOut P w s a).1

/-! ## The error -/

/-- The quintic of base `e²`, from that of base `e`: half the coefficients, half the error. -/
theorem ahPoly_half {p0 p1 p2 p3 p4 p5 q0 q1 q2 q3 q4 q5 φ : ℚ}
    (h : ∀ v : ℝ, |v| ≤ 23 / 4000 →
      |v * v * quintR p0 p1 p2 p3 p4 p5 v - lfG 1 v| ≤ φ / 2 ^ 53 * (v * v))
    (h0 : q0 = p0 / 2) (h1 : q1 = p1 / 2) (h2 : q2 = p2 / 2) (h3 : q3 = p3 / 2) (h4 : q4 = p4 / 2)
    (h5 : q5 = p5 / 2) (v : ℝ) (hv : |v| ≤ 23 / 4000) :
    |v * v * quintR q0 q1 q2 q3 q4 q5 v - lfG 2 v| ≤ (φ / 2 : ℚ) / 2 ^ 53 * (v * v) := by
  have e : v * v * quintR q0 q1 q2 q3 q4 q5 v - lfG 2 v =
      (v * v * quintR p0 p1 p2 p3 p4 p5 v - lfG 1 v) / 2 := by
    rw [h0, h1, h2, h3, h4, h5]; unfold quintR lfG; push_cast; ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := h v hv
  push_cast; linarith only [this]

/-- The scaled words decode. -/
abbrev AtanhHalfWords (P : LFWords) (cE p0 p1 p2 p3 p4 p5 : ℚ) : Prop :=
  (decodes (ahWord 2 P.p0) (p0 * 4) && decodes (ahWord 3 P.p1) (p1 * 8) && decodes (ahWord 4 P.p2) (p2 * 16) &&
    decodes (ahWord 5 P.p3) (p3 * 32) && decodes (ahWord 6 P.p4) (p4 * 64) && decodes (ahWord 7 P.p5) (p5 * 128) &&
    decodes (ahWord 2 P.cE) (cE / 2 ^ 53 * 4)) = true

/-- **A rounding, scaled**, is one of the scaled value. -/
theorem rnd_scale {r z c x : ℝ} (h : r = Model.roundAt fmt z) (hc0 : 0 < c) (hc : c ≤ 2 ^ 10)
    (hx : z * c = x) : Rnd (r * c) x := by
  have h1 := roundAt_err z
  rw [show u = 1 / 9007199254740992 by norm_num, show η = 2 ^ (-1075 : ℤ) from rfl] at h1
  have h2 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 210 := by norm_num
  have h3 := mul_le_mul_of_nonneg_right (h1.trans (add_le_add_right h2 _)) hc0.le
  rw [Rnd, ← hx, ← sub_mul, abs_mul, abs_mul, abs_of_pos hc0, h]
  linarith only [h3, hc]

/-- `fma` on the scaled values. -/
private theorem ah_fma {a b d : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fd : Fin64 d) {A B D : ℝ}
    (ha : |val a| ≤ A) (hb : |val b| ≤ B) (hd : |val d| ≤ D) (h : A * B + D ≤ 2 ^ 13) {c x : ℝ}
    (hc0 : 0 < c) (hc : c ≤ 2 ^ 10) (hx : (val a * val b + val d) * c = x) :
    Fin64 (ExecFloat.Binary.fma a b d) ∧ Rnd (val (ExecFloat.Binary.fma a b d) * c) x := by
  obtain ⟨f, -⟩ := lf_fma fa fb fd ha hb hd h
  exact ⟨f, rnd_scale (fma_val f) hc0 hc hx⟩

/-- `|y|` from its scaled value. -/
private theorem unscale {y c x N : ℝ} (h : Rnd (y * c) x) (hc0 : 0 < c) (hx : |x| ≤ 1) (hN : 2 ≤ N * c) :
    |y| ≤ N := by
  have h1 := (h.abs_le hx).2
  rw [abs_mul, abs_of_pos hc0] at h1
  exact le_of_mul_le_mul_right (by linarith only [h1, hN]) hc0

/-- **The quintic** in `w = v/2`: `l = fma(w2, q, l0)` with `q/4` close to `Q(v)`. -/
theorem ahL_quint {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) (hH : AtanhHalfWords P cE p0 p1 p2 p3 p4 p5) {v : ℝ}
    {w w2 : Binary64} (fw : Fin64 w) (hvw : val w = v / 2) (hv : |v| ≤ 23 / 4000) (fw2 : Fin64 w2)
    (rw2 : Rnd (val w2 * 4) (v * v)) (l0 : Binary64) :
    ∃ q : Binary64, Fin64 q ∧
      |val q * (1 / 4) - quintR p0 p1 p2 p3 p4 p5 v| ≤ 205 / 100 * (B : ℝ) / 2 ^ 53 ∧
      |val q * (1 / 4)| ≤ 101 / 100 * (B : ℝ) ∧ ahL P w w2 l0 = ExecFloat.Binary.fma w2 q l0 := by
  simp only [AtanhHalfWords, Bool.and_eq_true] at hH
  obtain ⟨⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, -⟩ := hH
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2'⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨f4, w4⟩ := of_decodes d4
  obtain ⟨f5, w5⟩ := of_decodes d5
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace b0 := cast b0; replace b1 := cast b1
  replace b2 := cast b2; replace b3 := cast b3; replace b4 := cast b4; replace b5 := cast b5
  push_cast at hB0 hB1 b0 b1 b2 b3 b4 b5 w0 w1 w2' w3 w4 w5
  clear hP d0 d1 d2 d3 d4 d5 cast
  have hv' : |v| ≤ 3 / 512 := hv.trans (by norm_num)
  have hw1 : |val w| ≤ 1 := by
    rw [hvw, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hv]
  have hvv : |v * v| ≤ 1 / 2 ^ 14 := by
    rw [abs_mul]; have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  have hw21 : |val w2| ≤ 1 := unscale rw2 (by norm_num) (hvv.trans (by norm_num)) (by norm_num)
  have big : ∀ {p N : ℝ}, |p| ≤ B → 0 < N → N ≤ 128 → |p * N| ≤ 128 := by
    intro p N hp h0 hN
    rw [abs_mul, abs_of_pos h0]
    have := mul_le_mul (hp.trans hB1) hN h0.le (by norm_num); linarith only [this]
  have lin : ∀ {p q : ℝ}, |p| ≤ B → |q| ≤ B → |v * p + q| ≤ 1 := by
    intro p q hp hq
    have h1 := abs_add_le (v * p) q
    rw [abs_mul] at h1
    have h2 := mul_le_mul hv' (hp.trans hB1) (abs_nonneg _) (by norm_num)
    linarith only [h1, h2, hq, hB1]
  obtain ⟨g1, r1⟩ := ah_fma (A := 1) (B := 128) (D := 128) (c := 1 / 64) (x := v * p5 + p4) fw f5 f4 hw1
    (by rw [w5]; exact big b5 (by norm_num) (by norm_num))
    (by rw [w4]; exact big b4 (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hvw, w5, w4]; ring)
  obtain ⟨g2, r2⟩ := ah_fma (A := 1) (B := 128) (D := 128) (c := 1 / 16) (x := v * p3 + p2) fw f3 f2 hw1
    (by rw [w3]; exact big b3 (by norm_num) (by norm_num))
    (by rw [w2']; exact big b2 (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hvw, w3, w2']; ring)
  obtain ⟨g4, r4⟩ := ah_fma (A := 1) (B := 128) (D := 128) (c := 1 / 4) (x := v * p1 + p0) fw f1 f0 hw1
    (by rw [w1]; exact big b1 (by norm_num) (by norm_num))
    (by rw [w0]; exact big b0 (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hvw, w1, w0]; ring)
  have s1 := unscale (N := 128) r1 (by norm_num) (lin b5 b4) (by norm_num)
  have s2 := unscale (N := 32) r2 (by norm_num) (lin b3 b2) (by norm_num)
  have s4 := unscale (N := 8) r4 (by norm_num) (lin b1 b0) (by norm_num)
  unfold ahL
  set t1 := ExecFloat.Binary.fma w (d64 (ahWord 7 P.p5)) (d64 (ahWord 6 P.p4))
  set t2 := ExecFloat.Binary.fma w (d64 (ahWord 5 P.p3)) (d64 (ahWord 4 P.p2))
  set t4 := ExecFloat.Binary.fma w (d64 (ahWord 3 P.p1)) (d64 (ahWord 2 P.p0))
  obtain ⟨g3, r3⟩ := ah_fma (c := 1 / 16) (x := val w2 * 4 * (val t1 * (1 / 64)) + val t2 * (1 / 16))
    fw2 g1 g2 hw21 s1 s2 (by norm_num) (by norm_num) (by norm_num) (by ring)
  have s3 : |val (ExecFloat.Binary.fma w2 t1 t2)| ≤ 1024 := by
    have h1 := abs_add_le (val w2 * val t1) (val t2)
    rw [abs_mul] at h1
    have h2 := mul_le_mul hw21 s1 (abs_nonneg _) (by norm_num)
    have h3 := rn_err (val w2 * val t1 + val t2)
    rw [← fma_val g3] at h3
    have h4 := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma w2 t1 t2)) (val w2 * val t1 + val t2)
    linarith only [h1, h2, h3, h4, s2]
  obtain ⟨g5, r5⟩ := ah_fma (c := 1 / 4) (x := val w2 * 4 * (val (ExecFloat.Binary.fma w2 t1 t2) * (1 / 16)) +
    val t4 * (1 / 4)) fw2 g3 g4 hw21 s3 s4 (by norm_num) (by norm_num) (by norm_num) (by ring)
  obtain ⟨hqQ, hq, -⟩ := lf_quint hB0 hB1 hv' b0 b1 b2 b3 b4 b5 rw2 r1 r2 r3 r4 r5
  exact ⟨_, g5, hqQ, hq, rfl⟩

/-- **The end of the fast path** without its test. -/
theorem ahOut_near {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) (hH : AtanhHalfWords P cE p0 p1 p2 p3 p4 p5) {v : ℝ}
    {w s a : Binary64} {Y : ℝ} (fw : Fin64 w) (hvw : val w = v / 2) (fs : Fin64 s) (fa : Fin64 a)
    (hv : |v| ≤ 23 / 4000) (hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)) (hsb : |val s| ≤ 1100)
    (h0 : v = 0 ∨ 1 / 2 ^ 60 ≤ |v|) (hM0 : 1 / 2 ^ 60 ≤ |val s + val w|)
    (ha : |val a| ≤ |val s + val w| / 2 ^ 24)
    (hY : |val s + val w + val a + G v - Y| ≤
      9 / 10 / 2 ^ 70 * |val s + val w| + κ / 2 ^ 53 * (v * v)) :
    LFKNear (s + w) (ahL P w (w * w) (((s - (s + w)) + w) + a)) (ahE P (w * w) (s + w)) cE B (v * v)
      |val s + val w| Y := by
  unfold ahE
  have hd := hH
  simp only [AtanhHalfWords, Bool.and_eq_true] at hd
  obtain ⟨fE, wE⟩ := of_decodes hd.2
  obtain ⟨f70, w70⟩ := of_decodes (w := wP70) (q := 1 / 2 ^ 70) (by decide +kernel)
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, hκ⟩, hc1⟩, hc⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace hφ := cast hφ; replace hκ := cast hκ
  replace hc1 := cast hc1; replace hc := cast hc
  push_cast at hB0 hB1 hφ hκ hc1 hc wE w70
  have hv' : |v| ≤ 3 / 512 := hv.trans (by norm_num)
  have aw : |val w| = |v| / 2 := by rw [hvw, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  -- `v²`
  have hW0 : 0 ≤ v * v := mul_self_nonneg _
  have hW1 : v * v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fw2, -⟩ := lf_mul fw fw (by
    rw [abs_mul, aw]; have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this])
  have rw2 : Rnd (val (w * w) * 4) (v * v) :=
    rnd_scale (mul_val fw2) (by norm_num) (by norm_num) (by rw [hvw]; ring)
  have hw2 : |val (w * w)| ≤ 1 :=
    unscale rw2 (by norm_num) (by rw [abs_of_nonneg hW0]; linarith only [hW1]) (by norm_num)
  -- `h` and `(s - h) + w`
  have htb : |val w| ≤ 1 := by rw [aw]; linarith only [hv]
  obtain ⟨fh, fe1, he1⟩ := l64_f2s fs fw hsg hsb htb (by
    rcases h0 with h | h
    · left; rw [hvw, h, zero_div]
    · right; rw [aw]; linarith only [h])
  have hst : |val s + val w| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  have rh : Rnd (val (s + w)) (val s + val w) := by rw [Rnd, add_val fh]; exact rn_err _
  have hh := (rh.abs_le hst).2
  set h := s + w with hhd
  set e1 := (s - h) + w with he1d
  have be1 : |val e1| ≤ 1 := by
    have := (rh.abs_le hst).1
    rw [show val e1 = -(val h - (val s + val w)) by linarith only [he1], abs_neg]
    linarith only [this]
  have ba : |val a| ≤ 1 := by linarith only [ha, hst]
  have bs := abs_add_le (val e1) (val a)
  obtain ⟨fl0, rl0⟩ := lf_add fe1 fa (by linarith only [bs, be1, ba])
  have bl0 : |val (e1 + a)| ≤ 3 := by
    have := (rl0.abs_le (X := 2) (by linarith only [bs, be1, ba])).2; linarith only [this]
  -- the quintic
  obtain ⟨q, fq, hqQ, hq, hlq⟩ := ahL_quint hP hH fw hvw hv fw2 rw2 (e1 + a)
  have hq1 : |val q| ≤ (4 : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hq; linarith only [hq, hB1]
  obtain ⟨fl, rl⟩ := lf_fma fw2 fq fl0 hw2 hq1 bl0 (by norm_num)
  rw [← hlq, show val (w * w) * val q = val (w * w) * 4 * (val q * (1 / 4)) by ring] at rl
  rw [← hlq] at fl
  have hG := hP.poly v hv
  obtain ⟨c1, c2, -⟩ := lf_sum (M := |val s + val w|) (ka := 9 / 10 / 2 ^ 70)
    (by linarith only [hB0]) hB1 hW0 rfl hM0 rw2 hqQ hq hG rh he1 ha hY rl0 rl
  -- the width
  obtain ⟨fab, vab⟩ := lfAbs_spec fh
  have h70 : |(|val h| * (1 / 2 ^ 70))| ≤ 1102 / 2 ^ 70 := by
    rw [abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 70)]
    linarith only [hh]
  obtain ⟨fw', rw'⟩ := lf_mul fab f70 (by rw [vab, w70]; linarith only [h70])
  rw [vab, w70] at rw'
  have hcE : |(cE : ℝ) / 2 ^ 53 * 4| ≤ 1 := by
    have h0 : 0 ≤ (cE : ℝ) := by linarith only [hc, hB0, hφ, hκ]
    rw [abs_of_nonneg (by positivity)]; linarith only [hc1]
  have bw : |val (lfAbs h * d64 wP70)| ≤ 1 := by
    have := (rw'.abs_le h70).2; linarith only [this]
  obtain ⟨fe, re⟩ := lf_fma (A := 1) (B := 1) (C := 1) fw2 fE fw' hw2 (by rw [wE]; exact hcE) bw
    (by norm_num)
  rw [wE, show val (w * w) * ((cE : ℝ) / 2 ^ 53 * 4) = val (w * w) * 4 * (cE / 2 ^ 53) by ring] at re
  rw [add_assoc (41 / 10 * (B : ℝ))] at c1
  obtain ⟨k0, k1, k2, k3⟩ := lf_width (φ := φ + κ) (by linarith only [hB0]) (add_nonneg hφ hκ) hc hc1
    hW0 hW1 rfl hM0 (hst.trans (by norm_num)) rw2 rh rw' re le_rfl c2
  refine ⟨fh, fl, fe, k0, k1, k3, c2, ?_, hh.trans (by norm_num), ?_,
    (add_le_add (add_le_add c1 le_rfl) le_rfl).trans k2⟩
  · have := abs_abs_sub_abs_le (val h) (val s + val w)
    exact this.trans rh
  · have hBW := mul_le_mul hB1 hW1 hW0 (by norm_num)
    exact c2.trans (by linarith only [hBW, hst])

/-- **The end of the fast path**: where the test passes, `h + l` is `RN(Y)`. -/
theorem ahOut_spec {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) (hH : AtanhHalfWords P cE p0 p1 p2 p3 p4 p5) {v : ℝ}
    {w s a : Binary64} {Y : ℝ} (fw : Fin64 w) (hvw : val w = v / 2) (fs : Fin64 s) (fa : Fin64 a)
    (hv : |v| ≤ 23 / 4000) (hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)) (hsb : |val s| ≤ 1100)
    (h0 : v = 0 ∨ 1 / 2 ^ 60 ≤ |v|) (hM0 : 1 / 2 ^ 60 ≤ |val s + val w|)
    (ha : |val a| ≤ |val s + val w| / 2 ^ 24)
    (hY : |val s + val w + val a + G v - Y| ≤
      9 / 10 / 2 ^ 70 * |val s + val w| + κ / 2 ^ 53 * (v * v))
    (hx : ¬ 0 < (ahOut P w s a).2.toNat) :
    Fin64 (ahOut P w s a).1 ∧ val (ahOut P w s a).1 = Model.roundAt fmt Y  :=
  (ahOut_near hP hH fw hvw fs fa hv hsg hsb h0 hM0 ha hY).ziv (lf_eq_of_xor hx)

end Mathri.Asinh
