/-
The binary64 kernel of the binary32 `exp2` against `2^x`: for a finite binary32 `x` with
`-150 < x < 128`, `e2KerF W x` is finite and within `3·2^-53·2^x` of `2^x` (`e2Ker_spec`), under
the obligations of an instance (`E2Inst`), all decided by the kernel: the coefficient words, the
table (against 64th powers), and the polynomial (a rational bound over the enclosure of `log 2`).
-/
module

public import Mathri.Exp2.F32.Red
public import Mathri.Exp2.F32.Err
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The table -/

/-- Each of the 64 entries is a binary64 `v` in `[1, 2)` with `(v·(1 ∓ 2^-53))^64` around `2^j`. -/
def e2TabOK (T : List (BitVec 64)) : Bool :=
  T.length == 64 && (List.range 64).all fun j =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) with
    | some v => decide (1 ≤ v) && decide (v < 2) && decide ((v * (1 - 1 / 2 ^ 53)) ^ 64 ≤ 2 ^ j) &&
        decide ((2 : ℚ) ^ j ≤ (v * (1 + 1 / 2 ^ 53)) ^ 64)
    | none => false

set_option maxRecDepth 10000 in
theorem e2Tab_spec {T : List (BitVec 64)} (h : e2TabOK T = true) :
    T.length = 64 ∧ ∀ j < 64,
      Fin64 (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) ∧
      1 ≤ val (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) < 2 ∧
      |val (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) - (2 : ℝ) ^ ((j : ℝ) / 64)| ≤
        val (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) / 2 ^ 53 := by
  unfold e2TabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have hj' := h.2 j hj
  generalize hv : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64)
    = o at hj'
  cases o with
  | none => exact absurd hj' (by simp)
  | some v =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hj'
    have hf : Fin64 (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some
        (value := ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64)) hv
    have hval : val (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) = v :=
      ExecFloat.Binary.toReal_of_toRat?_eq_some hv
    rw [hval]
    have h1' : (1 : ℝ) ≤ v := by exact_mod_cast h1
    refine ⟨hf, h1', by exact_mod_cast h2, ?_⟩
    have h3' : ((v : ℝ) * (1 - 1 / 2 ^ 53)) ^ 64 ≤ 2 ^ j := by
      have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
    have h4' : (2 : ℝ) ^ j ≤ ((v : ℝ) * (1 + 1 / 2 ^ 53)) ^ 64 := by
      have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
    obtain ⟨l, r⟩ := Mathri.Real.two_rpow_div_mem (j := j) (N := 64) (by norm_num)
      (by positivity) h3' h4'
    push_cast at l r
    rw [abs_le]; constructor <;> linarith

/-! ## The polynomial

`L = log 2` enters the coefficient errors `cᵢ - Lⁱ/i!` monotonically, so they are bounded by their
values at the two ends of `[ln2Lo, ln2Hi]`: a rational check. -/

/-- The larger error of `c` against `Lⁱ/k` at the ends of the enclosure of `log 2`. -/
def e2D (c : ℚ) (i k : ℕ) : ℚ :=
  max |c - Mathri.Real.ln2Lo ^ i / k| |c - Mathri.Real.ln2Hi ^ i / k|

/-- The polynomial's coefficients against Taylor's, to `2^-59` over `|r| ≤ 1/127`. -/
def e2PolyOK (c1 c2 c3 c4 c5 : ℚ) : Bool :=
  decide (1 / 127 * e2D c1 1 1 + (1 / 127) ^ 2 * e2D c2 2 2 + (1 / 127) ^ 3 * e2D c3 3 6 +
    (1 / 127) ^ 4 * e2D c4 4 24 + (1 / 127) ^ 5 * e2D c5 5 120 ≤ 1 / 2 ^ 59)

theorem e2D_spec (c : ℚ) (i k : ℕ) (hk : 0 < k) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |(c : ℝ) - L ^ i / k| ≤ (e2D c i k : ℝ) := by
  have h0 : (0 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have a1 : (Mathri.Real.ln2Lo : ℝ) ^ i / k ≤ L ^ i / k :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hL.1 i) hk'.le
  have a2 : L ^ i / k ≤ (Mathri.Real.ln2Hi : ℝ) ^ i / k :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (h0.trans hL.1) hL.2 i) hk'.le
  unfold e2D
  push_cast
  rw [abs_le]
  constructor
  · have := le_max_right |(c : ℝ) - (Mathri.Real.ln2Lo : ℝ) ^ i / k|
      |(c : ℝ) - (Mathri.Real.ln2Hi : ℝ) ^ i / k|
    have := neg_abs_le ((c : ℝ) - (Mathri.Real.ln2Hi : ℝ) ^ i / k)
    linarith
  · have := le_max_left |(c : ℝ) - (Mathri.Real.ln2Lo : ℝ) ^ i / k|
      |(c : ℝ) - (Mathri.Real.ln2Hi : ℝ) ^ i / k|
    have := le_abs_self ((c : ℝ) - (Mathri.Real.ln2Lo : ℝ) ^ i / k)
    linarith

private theorem e2Term {r : ℝ} (hr : |r| ≤ 1 / 127) (c : ℚ) (i k : ℕ) (hk : 0 < k) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |r ^ i * ((c : ℝ) - L ^ i / k)| ≤ (1 / 127) ^ i * (e2D c i k : ℝ) := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg r) hr i) (e2D_spec c i k hk hL) (abs_nonneg _)
    (by positivity)

private theorem e2PolyOK_spec {c1 c2 c3 c4 c5 : ℚ} (h : e2PolyOK c1 c2 c3 c4 c5 = true) :
    ∀ r ∈ Set.Icc (-1 / 127 : ℝ) (1 / 127),
      ∀ L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi,
        |r * ((c1 : ℝ) - L) + r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) + r ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) +
          r ^ 4 * ((c4 : ℝ) - L ^ 4 / 24) + r ^ 5 * ((c5 : ℝ) - L ^ 5 / 120)| ≤ 1 / 2 ^ 59 := by
  intro r hr L hL
  have hra : |r| ≤ 1 / 127 := abs_le.2 ⟨by linarith [hr.1], hr.2⟩
  unfold e2PolyOK at h
  have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
  push_cast at h'
  have t1 := e2Term hra c1 1 1 (by norm_num) hL
  have t2 := e2Term hra c2 2 2 (by norm_num) hL
  have t3 := e2Term hra c3 3 6 (by norm_num) hL
  have t4 := e2Term hra c4 4 24 (by norm_num) hL
  have t5 := e2Term hra c5 5 120 (by norm_num) hL
  simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat] at t1 t2 t3 t4 t5
  have := abs_add_le (r * ((c1 : ℝ) - L) + r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) +
    r ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) + r ^ 4 * ((c4 : ℝ) - L ^ 4 / 24)) (r ^ 5 * ((c5 : ℝ) - L ^ 5 / 120))
  have := abs_add_le (r * ((c1 : ℝ) - L) + r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) +
    r ^ 3 * ((c3 : ℝ) - L ^ 3 / 6)) (r ^ 4 * ((c4 : ℝ) - L ^ 4 / 24))
  have := abs_add_le (r * ((c1 : ℝ) - L) + r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2))
    (r ^ 3 * ((c3 : ℝ) - L ^ 3 / 6))
  have := abs_add_le (r * ((c1 : ℝ) - L)) (r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2))
  linarith

/-! ## The instance -/

/-- The obligations of an instance, with the values `c1 … c5` of the coefficient words. -/
structure E2Inst (W : E2Words) (c1 c2 c3 c4 c5 : ℚ) : Prop where
  dec : (decodes W.wC1 c1 && decodes W.wC2 c2 && decodes W.wC3 c3 && decodes W.wC4 c4 &&
    decodes W.wC5 c5) = true
  bnd : |c1| ≤ 7 / 10 ∧ |c2| ≤ 1 / 4 ∧ |c3| ≤ 1 / 16 ∧ |c4| ≤ 1 / 64 ∧ |c5| ≤ 1 / 512
  tab : e2TabOK W.T = true
  poly : e2PolyOK c1 c2 c3 c4 c5 = true

/-! ## The power of two -/

theorem e2Scale_spec (e : ℤ) (he1 : -160 ≤ e) (he2 : e ≤ 130) :
    Fin64 (ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) : Binary64) = 2 ^ e := by
  have hlt : (e + 1023).toNat * 2 ^ 52 < 2 ^ 64 := by omega
  have hw : ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) : Binary64) = (e + 1023).toNat * 2 ^ 52 :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact hlt)
  have hfin : Fin64 (ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) : Binary64) := by
    exact (fin_iff_word64 _).2 (by rw [hw]; omega)
  refine ⟨hfin, ?_⟩
  rw [val_of_word _ hfin (by rw [hw]; omega), hw]
  have h1 : (e + 1023).toNat * 2 ^ 52 / 2 ^ 63 = 0 := by omega
  have h2 : (e + 1023).toNat * 2 ^ 52 % 2 ^ 52 = 0 := by omega
  have h3 : (((e + 1023).toNat * 2 ^ 52 / 2 ^ 52 % 2048 : ℕ) : ℤ) = e + 1023 := by omega
  rw [h1, h2, h3]
  simp only [zero_ne_one, ite_false, one_mul, add_zero]
  rw [show e + 1023 - 1075 = e - 52 by ring, zpow_sub₀ (by norm_num)]
  push_cast
  field_simp
  norm_num

/-- A grid value at least `1` times `2^e`, `e ≥ -160`, is on the grid. -/
theorem onGrid_mul_pow {y : ℝ} (hy : OnGrid y) (h1 : 1 ≤ |y|) {e : ℤ} (he : -160 ≤ e) :
    OnGrid (y * 2 ^ e) := by
  obtain ⟨m, e', hy', hm, he'⟩ := hy
  have he'' : -52 ≤ e' := by
    by_contra hc
    push Not at hc
    have : |y| < 1 := by
      rw [hy', abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e')]
      have h2 : (2 : ℝ) ^ e' ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h3 : |(m : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm
      have h4 : (2 : ℝ) ^ (53 : ℕ) * 2 ^ (-53 : ℤ) = 1 := by norm_num
      have h5 : |(m : ℝ)| * 2 ^ e' < 2 ^ (53 : ℕ) * 2 ^ e' :=
        mul_lt_mul_of_pos_right (by exact_mod_cast h3) (by positivity)
      have h6 : (2 : ℝ) ^ (53 : ℕ) * 2 ^ e' ≤ 2 ^ (53 : ℕ) * 2 ^ (-53 : ℤ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    linarith
  refine ⟨m, e' + e, ?_, hm, by omega⟩
  rw [hy', zpow_add₀ (by norm_num)]; ring

/-- The kernel's bound against `G·(1 + Q) = 2^x`, from its bound against `A·(1 + Q)`, `A` the table
entry within `A·2^-53` of `G`. -/
private theorem e2Total_real {A G Q y : ℝ} (hA : 0 < A) (hAG : |A - G| ≤ A / 2 ^ 53) (hQ : |Q| ≤ 1 / 90)
    (hy : |y - A * (1 + Q)| ≤ A * (u * (1 + 1 / 40) + (1 / 2 ^ 59 + (1 / 2 ^ 59 + 1 / 2 ^ 54)))) :
    |y - G * (1 + Q)| ≤ 3 / 2 ^ 53 * (G * (1 + Q)) := by
  rw [u_eq] at hy
  obtain ⟨hQ1, hQ2⟩ := abs_le.1 hQ
  have hG : A * (1 - 1 / 2 ^ 53) ≤ G := by have := (abs_le.1 hAG).2; linarith
  have hG0 : 0 ≤ G := le_trans (by positivity) hG
  have h1 : |(A - G) * (1 + Q)| ≤ A / 2 ^ 53 * (1 + 1 / 90) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + Q)]
    exact mul_le_mul hAG (by linarith) (by linarith) (by positivity)
  have h2 : G * (89 / 90) ≤ G * (1 + Q) := mul_le_mul_of_nonneg_left (by linarith) hG0
  have e : y - G * (1 + Q) = (y - A * (1 + Q)) + (A - G) * (1 + Q) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ## The kernel -/

set_option maxHeartbeats 4000000 in
/-- **The core** of the kernel: from a word `w` holding `k` (as the word of `SH + k/64`) and a
finite `r` with `|r| ≤ 1/127`, the result is within `3·2^-53·2^(k/64 + r)` of `2^(k/64 + r)`. -/
theorem e2Core_spec {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    {w : ℕ} (hw : w < 2 ^ 64) {k : ℤ} (hk1 : -10240 ≤ k) (hk2 : k ≤ 8320)
    (hbits : (w : ℤ) % 4503599627370496 = 2251799813685248 + k)
    {r : Binary64} (hrf : Fin64 r) (hra : |val r| ≤ 1 / 127) :
    Fin64 (e2CoreF W (BitVec.ofNat 64 w) r) ∧
      |val (e2CoreF W (BitVec.ofNat 64 w) r) - (2 : ℝ) ^ ((k : ℝ) / 64 + val r)| ≤
        3 / 2 ^ 53 * (2 : ℝ) ^ ((k : ℝ) / 64 + val r) := by
  obtain ⟨e, hke, he1, he2, hsc, hj⟩ := e2_bits w hw k hk1 hk2 hbits
  set j := w % 64 with hjd
  have hj64 : j < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hTl, hT⟩ := e2Tab_spec hI.tab
  obtain ⟨htf, ht1, ht2, htv⟩ := hT j hj64
  set t : Binary64 := ExecFloat.Binary.ofNatBits (W.T.getD j 0).toNat with htd
  set v := val t with hvd
  -- the model's pieces
  have hTab : e2TabF W (BitVec.ofNat 64 w) = t := by
    unfold e2TabF; rw [hTl, hj]
  obtain ⟨hscf, hscv⟩ := e2Scale_spec e he1 he2
  have hScale : e2ScaleF (BitVec.ofNat 64 w) =
      (ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) : Binary64) := by
    unfold e2ScaleF; rw [hsc]
  -- te = t·2^e, exactly
  have h2e : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have h2e1 : (2 : ℝ) ^ e ≤ 2 ^ (130 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he2
  have h2e0 : (2 : ℝ) ^ (-160 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he1
  set sc : Binary64 := ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) with hscd
  have htef : Fin64 (t * sc) := mul_fin htf hscf (by
    rw [hscv, abs_mul, abs_of_pos h2e, abs_of_pos (by linarith)]
    calc v * 2 ^ e ≤ 2 * 2 ^ (130 : ℤ) := mul_le_mul ht2.le h2e1 h2e.le (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
  have hgr : OnGrid (val t * val sc) := by
    rw [hscv]
    exact onGrid_mul_pow (onGrid_val htf) (by rw [abs_of_pos (by linarith)]; exact ht1) he1
  have htev : val (t * sc) = v * 2 ^ e := by
    rw [mul_exact htef hgr, hscv]
  set A := v * 2 ^ e with hAd
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ 2 ^ (131 : ℤ) := by
    rw [hAd]
    calc v * 2 ^ e ≤ 2 * 2 ^ (130 : ℤ) := mul_le_mul ht2.le h2e1 h2e.le (by norm_num)
      _ = 2 ^ (131 : ℤ) := by norm_num
  have hA2 : 2 ^ (-160 : ℤ) ≤ A := by
    rw [hAd]; calc (2 : ℝ) ^ (-160 : ℤ) = 1 * 2 ^ (-160 : ℤ) := by ring
      _ ≤ v * 2 ^ e := mul_le_mul ht1 h2e0 (by positivity) (by linarith)
  -- the polynomial
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  have r1 : |(c1 : ℝ)| ≤ 7 / 10 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r3 : |(c3 : ℝ)| ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ)| ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have r5 : |(c5 : ℝ)| ≤ 1 / 512 := by
    have := (Rat.cast_le (K := ℝ)).2 hc5; push_cast at this; exact this
  have b1 : |val (f64w W.wC1)| ≤ 7 / 10 := by rw [v1]; exact r1
  have b2 : |val (f64w W.wC2)| ≤ 1 / 4 := by rw [v2]; exact r2
  have b3 : |val (f64w W.wC3)| ≤ 1 / 16 := by rw [v3]; exact r3
  have b4 : |val (f64w W.wC4)| ≤ 1 / 64 := by rw [v4]; exact r4
  have b5 : |val (f64w W.wC5)| ≤ 1 / 512 := by rw [v5]; exact r5
  obtain ⟨g1, e1, a1⟩ := rn_mul hrf f5 hra b5 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rn_add f4 g1 b4 a1 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rn_mul hrf g2 hra a2 (by norm_num)
  obtain ⟨g4, e4, a4⟩ := rn_add f3 g3 b3 a3 (by norm_num)
  obtain ⟨g5, e5, a5⟩ := rn_mul hrf g4 hra a4 (by norm_num)
  obtain ⟨g6, e6, a6⟩ := rn_add f2 g5 b2 a5 (by norm_num)
  obtain ⟨g7, e7, a7⟩ := rn_mul hrf g6 hra a6 (by norm_num)
  obtain ⟨g8, e8, a8⟩ := rn_add f1 g7 b1 a7 (by norm_num)
  obtain ⟨g9, e9, -⟩ := rn_mul hrf g8 hra a8 (by norm_num)
  have hpoly := e2Poly_real hra b1 b2 b3 b4 b5 e1 e2 e3 e4 e5 e6 e7 e8 e9
  have happrox := e2Approx (e2PolyOK_spec hI.poly) hra
  rw [v1, v2, v3, v4, v5] at hpoly
  -- q
  set q := e2PolyF W r with hqd
  have hqf : Fin64 q := g9
  have hQ := two_rpow_sub_one_le hra
  have hq : |val q - ((2 : ℝ) ^ val r - 1)| ≤ 1 / 2 ^ 59 + (1 / 2 ^ 59 + 1 / 2 ^ 54) := by
    have e : val q - ((2 : ℝ) ^ val r - 1) =
        (val q - e2PolyR c1 c2 c3 c4 c5 (val r)) +
          (e2PolyR c1 c2 c3 c4 c5 (val r) - ((2 : ℝ) ^ val r - 1)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add hpoly happrox)
  have hqa : |val q| ≤ 1 / 89 := by
    have := abs_le_of_sub hq; norm_num at this hQ ⊢; linarith
  -- tq = te·q, y = te + tq
  have hAq : |A * val q| ≤ 2 ^ (131 : ℤ) := by
    rw [abs_mul, abs_of_pos hA0]
    calc A * |val q| ≤ 2 ^ (131 : ℤ) * 1 := mul_le_mul hA1 (hqa.trans (by norm_num))
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hAq' : |val (t * sc) * val q| ≤ 2 ^ (1023 : ℤ) := by
    rw [htev]; exact hAq.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have htqf : Fin64 (t * sc * q) := mul_fin htef hqf hAq'
  have etq : |val (t * sc * q) - A * val q| ≤ u * |A * val q| + η := by
    rw [mul_val htqf, htev]; exact roundAt_err _
  have htqa : |val (t * sc * q)| ≤ 2 ^ (133 : ℤ) := by
    have := abs_le_of_sub etq
    have h1 : u * |A * val q| ≤ 2 ^ (131 : ℤ) := by
      have hu1 : u ≤ 1 := by norm_num
      calc u * |A * val q| ≤ 1 * |A * val q| :=
            mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
        _ ≤ 2 ^ (131 : ℤ) := by rw [one_mul]; exact hAq
    have h2 : η ≤ 1 := by norm_num
    have : (2 : ℝ) ^ (131 : ℤ) + 2 ^ (131 : ℤ) + 1 ≤ 2 ^ (133 : ℤ) := by norm_num
    linarith
  have hyf : Fin64 (t * sc + t * sc * q) := add_fin htef htqf (by
    rw [htev]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hA0]
    have : (2 : ℝ) ^ (131 : ℤ) + 2 ^ (133 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith)
  have ey : |val (t * sc + t * sc * q) - (A + val (t * sc * q))| ≤
      u * |A + val (t * sc * q)| + η := by
    rw [add_val hyf, htev]; exact roundAt_err _
  have hη : η ≤ A / 2 ^ 200 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-160 : ℤ) / 2 ^ 200 := by norm_num
    have h2 : (2 : ℝ) ^ (-160 : ℤ) / 2 ^ 200 ≤ A / 2 ^ 200 := by gcongr
    exact this.trans h2
  have hfin := e2Final_real hA0 hη hQ hq (by norm_num) etq ey
  -- against 2^x
  have hK : e2CoreF W (BitVec.ofNat 64 w) r = t * sc + t * sc * q := by
    unfold e2CoreF; dsimp only; rw [hTab, hScale]
  rw [hK]
  refine ⟨hyf, ?_⟩
  set X := (k : ℝ) / 64 + val r with hXd
  have hX : X = (e : ℝ) + (j : ℝ) / 64 + val r := by
    have : (k : ℝ) = 64 * e + j := by rw [hke]; push_cast; ring
    rw [hXd, this]; ring
  set G := (2 : ℝ) ^ e * (2 : ℝ) ^ ((j : ℝ) / 64) with hGd
  have h2X : (2 : ℝ) ^ X = G * (1 + ((2 : ℝ) ^ val r - 1)) := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int, hGd]; ring
  have hAG : |A - G| ≤ A / 2 ^ 53 := by
    rw [hAd, hGd, show v * 2 ^ e - 2 ^ e * (2 : ℝ) ^ ((j : ℝ) / 64) =
      (v - (2 : ℝ) ^ ((j : ℝ) / 64)) * 2 ^ e by ring, abs_mul, abs_of_pos h2e]
    calc |v - (2 : ℝ) ^ ((j : ℝ) / 64)| * 2 ^ e ≤ v / 2 ^ 53 * 2 ^ e :=
          mul_le_mul_of_nonneg_right htv h2e.le
      _ = v * 2 ^ e / 2 ^ 53 := by ring
  rw [h2X]
  exact e2Total_real hA0 hAG hQ hfin

/-- **The kernel** is within `3·2^-53·2^x` of `2^x`. -/
theorem e2Ker_spec {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 < F32.val x) (hhi : F32.val x < 128) :
    Fin64 (e2KerF W x) ∧
      |val (e2KerF W x) - (2 : ℝ) ^ F32.val x| ≤ 3 / 2 ^ 53 * (2 : ℝ) ^ F32.val x := by
  obtain ⟨k, hk1, hk2, hrf, hrv, hkX, hbits⟩ := e2_red hx hlo hhi
  have hX : F32.val x = (k : ℝ) / 64 + val (extF x - (extF x + f64w wSH - f64w wSH)) := by
    rw [hrv]; ring
  rw [hX]
  exact e2Core_spec hI (toNatBits_lt64 _) (by omega) (hk2.trans (by norm_num)) hbits hrf
    (by rw [hrv]; exact hkX.trans (by norm_num))

end Mathri.Exp2
