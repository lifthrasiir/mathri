/-
The output of the accurate paths of the binary64 `log2_in` and `log_in`, as a model on natural
numbers: `c64BitsZ` truncates where `Mathri.F64.c64Bits` rounds (it keeps the jammed top 64 bits of
`N` shifted by 11, without the increment), and `l64OutTZ` is `l64OutT` (`Mathri.Log2.F64.CR.Acc`)
on it:

    c = ±RZ(T/2^256)      (T = |S1 - S2| for log2, ⌊|S1 - S2|·log 2⌋ for log; the sign of S1 - S2)

`l64OutTZ_encl`: when `±T/2^256` lies within `(2^-120 + 2^-180)·|Y|` of `Y` and no binary64 lies
within `2^-119·|Y|` of `Y` (what the strict axioms give), `c` is nonzero with no binary64 between
it and `Y`, and `endsSF c (bits c)` encloses `Y`: `Y - c` has the sign of `c`
(`trunc_encl`).
-/
module

public import Mathri.Log2.F64.CR.AccSpec
public import Mathri.F64.FixOut
public import Mathri.Sin.F64.CR.LinKernel
public import Mathri.Sin.F64.CR.AccOut
public import Mathri.F64.EndsS
public import Mathri.Exp2.F64.CR.AccOut
public import Mathri.Log2.F64.IN.TMD

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The word of `±RZ(N/2^224)`, for `2^162 ≤ N < 2^225`. -/
def c64BitsZ (N : ℕ) (s : Bool) : ℕ :=
  (if s then 2 ^ 63 else 0) + (N.log2 + 798) * 2 ^ 52 + shiftRightJam N (N.log2 - 63) / 2 ^ 11

/-- The output word of `_in` from `T` and the sign `s`: `±RZ(T/2^256)`. -/
def l64OutTZ (T : ℕ) (s : Bool) : ℕ :=
  if T = 0 then 0
  else if 2 ^ 256 ≤ T then c64BitsZ (T / 2 ^ 64) s + 32 * 2 ^ 52
  else c64BitsZ (T / 2 ^ 32) s

/-- The output word of `log2_in` from `S1` and `S2`. -/
def l64OutZ (S1 S2 : ℕ) : ℕ :=
  l64OutTZ (if S1 < S2 then S2 - S1 else S1 - S2) (decide (S1 < S2))

/-- **The accurate path of `log2_in`** on the word `W`. -/
def l64AccIn (D : L64AccData) (W : ℕ) : ℕ :=
  l64OutZ (l64AccKer D W).1 (l64AccKer D W).2

/-! ## The word -/

private theorem or_one_div (x : ℕ) : (x ||| 1) / 2 ^ 11 = x / 2 ^ 11 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or,
    Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega)), Bool.or_false]

/-- The jammed bits shifted by 11 are the truncation. -/
private theorem jam_div (N k : ℕ) : shiftRightJam N k / 2 ^ 11 = N / 2 ^ (k + 11) := by
  rw [Mathri.F64.jam_eq]
  split_ifs
  · rw [Nat.div_div_eq_div_mul, ← pow_add]
  · rw [or_one_div, Nat.div_div_eq_div_mul, ← pow_add]

/-- **The truncated word**: with `L = ⌊log₂ N⌋` and `Q = ⌊N/2^(L-52)⌋`, plus `k·2^52` for a scale
by `2^k`, the finite binary64 `±Q·2^(L-276+k)`. -/
theorem c64BitsZ_spec {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (s : Bool) {k : ℕ}
    (hk : k ≤ 32) :
    c64BitsZ N s + k * 2 ^ 52 < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (c64BitsZ N s + k * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (c64BitsZ N s + k * 2 ^ 52) : Binary64) =
        (if s then -1 else 1) * (((N / 2 ^ (N.log2 - 52) : ℕ) : ℝ) * 2 ^ ((N.log2 : ℤ) - 276 + k)) ∧
      2 ^ 52 ≤ N / 2 ^ (N.log2 - 52) ∧ 162 ≤ N.log2 ∧ N.log2 < 225 ∧
      N / 2 ^ (N.log2 - 52) * 2 ^ (N.log2 - 52) ≤ N ∧
      N < (N / 2 ^ (N.log2 - 52) + 1) * 2 ^ (N.log2 - 52) := by
  have hN0 : N ≠ 0 := by positivity
  set L := N.log2 with hL
  have hL1 : 162 ≤ L := (Nat.le_log2 hN0).2 hlo
  have hL2 : L < 225 := (Nat.log2_lt hN0).2 hhi
  have hP1 : 2 ^ L ≤ N := (Nat.le_log2 hN0).1 le_rfl
  have hP2 : N < 2 ^ (L + 1) := (Nat.log2_lt hN0).1 (by omega)
  set Q := N / 2 ^ (L - 52) with hQ
  have hQ1 : 2 ^ 52 ≤ Q := by
    rw [hQ, Nat.le_div_iff_mul_le (by positivity), ← pow_add, show 52 + (L - 52) = L by omega]
    exact hP1
  have hQ2 : Q < 2 ^ 53 := by
    rw [hQ, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 53 + (L - 52) = L + 1 by omega]
    exact hP2
  have hj : shiftRightJam N (L - 63) / 2 ^ 11 = Q := by
    rw [jam_div, hQ, show L - 63 + 11 = L - 52 by omega]
  have hw : c64BitsZ N s + k * 2 ^ 52 =
      (if s then 2 ^ 63 else 0) + (L + 799 + k) * 2 ^ 52 + (Q - 2 ^ 52) := by
    unfold c64BitsZ; rw [← hL, hj]; ring_nf; omega
  obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 799 + k) (Q - 2 ^ 52) (by omega) (by omega) (by omega)
  rw [hw]
  refine ⟨by split_ifs <;> omega, hf, ?_, hQ1, hL1, hL2, Nat.div_mul_le_self _ _,
    by rw [hQ, add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)⟩
  rw [hv, show 2 ^ 52 + (Q - 2 ^ 52) = Q by omega, mul_assoc]
  congr 2
  push_cast
  ring_nf

/-! ## The enclosure -/

/-- **Truncation on the grid, positive**: `c = Q·2^g` (`Q ≥ 2^52`) is `⌊z⌋` on the binary64 grid, `z`
within `B` of `A`, and no binary64 within `B` of `A`: `c < A`, with no binary64 between them. -/
private theorem trunc_pos {c : Binary64} {Q : ℕ} {g : ℤ} {z A B : ℝ} (fc : Fin64 c)
    (hv : val c = Q * 2 ^ g) (hQ : 2 ^ 52 ≤ Q) (hg : -1074 ≤ g)
    (hz1 : (Q : ℝ) * 2 ^ g ≤ z) (hz2 : z < (Q + 1) * 2 ^ g) (hzA : |z - A| ≤ B)
    (hax : ∀ f : Binary64, Fin64 f → B < |val f - A|) :
    0 < val c ∧ val c < A ∧ Gap c A := by
  have h2g := two_zpow_pos g
  have hQr : (2 : ℝ) ^ 52 ≤ Q := by exact_mod_cast hQ
  have hc0 : 0 < val c := by rw [hv]; positivity
  have near : ∀ f : Binary64, Fin64 f → z ≤ val f → val f ≤ A → False := by
    intro f ff h1 h2
    have := hax f ff
    rw [abs_of_nonpos (by linarith only [h2])] at this
    linarith only [this, h1, (abs_le.1 hzA).1]
  have hcA : val c < A := by
    by_contra hn
    rw [not_lt] at hn
    have := hax c fc
    rw [abs_of_nonneg (by linarith only [hn])] at this
    linarith only [this, hz1, hv, (abs_le.1 hzA).2]
  refine ⟨hc0, hcA, fun f ff => ⟨fun hcf => le_of_not_gt fun hfA => ?_, fun hfc => by
    linarith only [hfc, hcA]⟩⟩
  -- `f` above `c` is a multiple of `2^g` above `z`
  obtain ⟨n, hn⟩ := Mathri.Exp2.roundAt_mul_of_step (y := val f) (e := g) hg (by
    right
    have : (2 : ℝ) ^ (g + 52) = 2 ^ 52 * 2 ^ g := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
    rw [this]
    rw [hv] at hcf
    nlinarith only [hcf, hQr, h2g])
  rw [roundAt_of_onGrid (onGrid_val ff)] at hn
  rw [hv, hn] at hcf
  have hnQ : (Q : ℝ) < n := lt_of_mul_lt_mul_right hcf h2g.le
  have hnQ' : (Q : ℤ) + 1 ≤ n := by
    have : (Q : ℤ) < n := by exact_mod_cast hnQ
    omega
  have hnQ'' : ((Q : ℝ) + 1) ≤ n := by exact_mod_cast hnQ'
  have hfz : z < val f := by rw [hn]; nlinarith only [hz2, hnQ'', h2g]
  exact near f ff hfz.le hfA.le

/-- **Truncation on the grid, either sign**: `c = σ·Q·2^g` and `σ·z` within `B` of `Y`, with no
binary64 within `B` of `Y`: `endsSF c (bits c)` encloses `Y`. -/
private theorem trunc_encl {c : Binary64} {Q : ℕ} {g : ℤ} {z Y B : ℝ} (s : Bool) (fc : Fin64 c)
    (hv : val c = (if s then -1 else 1) * (Q * 2 ^ g)) (hQ : 2 ^ 52 ≤ Q) (hg : -1074 ≤ g)
    (hz1 : (Q : ℝ) * 2 ^ g ≤ z) (hz2 : z < (Q + 1) * 2 ^ g)
    (hzY : |(if s then -1 else 1) * z - Y| ≤ B)
    (hax : ∀ f : Binary64, Fin64 f → B < |val f - Y|) :
    Encl (endsSF c (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c))).1
      (endsSF c (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c))).2 Y := by
  cases s
  · simp only [Bool.false_eq_true, ite_false, one_mul] at hv hzY
    obtain ⟨c0, cY, gap⟩ := trunc_pos fc hv hQ hg hz1 hz2 hzY hax
    exact ends_encl_gapS fc c0.ne' (signW_of_val fc c0.ne' (fun _ => by linarith only [cY])
      (fun h => absurd h (not_lt.2 c0.le))) gap
  · simp only [ite_true, neg_one_mul] at hv hzY
    have fc' := neg_fin fc
    have vc' : val (-c) = Q * 2 ^ g := by rw [val_neg fc, hv, neg_neg]
    have hzY' : |z - -Y| ≤ B := by rw [show z - -Y = -(-z - Y) by ring, abs_neg]; exact hzY
    have hax' : ∀ f : Binary64, Fin64 f → B < |val f - -Y| := by
      intro f ff
      have := hax (-f) (neg_fin ff)
      rwa [val_neg ff, show -val f - Y = -(val f - -Y) by ring, abs_neg] at this
    obtain ⟨c0, cY, gap⟩ := trunc_pos fc' vc' hQ hg hz1 hz2 hzY' hax'
    rw [val_neg fc] at c0 cY
    have gap' := gap_neg gap (show val c = -val (-c) by rw [val_neg fc, neg_neg])
    rw [neg_neg] at gap'
    have cn : val c < 0 := by linarith only [c0]
    exact ends_encl_gapS fc cn.ne (signW_of_val fc cn.ne (fun h => absurd h (not_lt.2 cn.le))
      (fun _ => by linarith only [cY])) gap'

/-- One case of the output: `N = ⌊T/2^j⌋`, the word `c64BitsZ N s + k·2^52` with `j = k + 32`. -/
theorem outZ_case {T N j k : ℕ} {s : Bool} {Y B : ℝ} (hjk : j = k + 32) (hk : k ≤ 32)
    (hN : N = T / 2 ^ j) (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225)
    (hzY : |(if s then -1 else 1) * ((T : ℝ) / 2 ^ 256) - Y| ≤ B)
    (hax : ∀ f : Binary64, Fin64 f → B < |val f - Y|) :
    c64BitsZ N s + k * 2 ^ 52 < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (c64BitsZ N s + k * 2 ^ 52) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (c64BitsZ N s + k * 2 ^ 52))
          (BitVec.ofNat 64 (c64BitsZ N s + k * 2 ^ 52))).1
        (endsSF (ExecFloat.Binary.ofNatBits (c64BitsZ N s + k * 2 ^ 52))
          (BitVec.ofNat 64 (c64BitsZ N s + k * 2 ^ 52))).2 Y := by
  obtain ⟨hw, hf, hv, hQ, hL1, hL2, hq1, hq2⟩ := c64BitsZ_spec hlo hhi s hk
  refine ⟨hw, hf, ?_⟩
  have hb := bits_lt64 _ hw
  set L := N.log2
  set Q := N / 2 ^ (L - 52)
  set g : ℤ := (L : ℤ) - 276 + k with hg
  -- `Q·2^(L-52)·2^j ≤ T < (Q+1)·2^(L-52)·2^j`
  have hT1 : N * 2 ^ j ≤ T := by rw [hN]; exact Nat.div_mul_le_self _ _
  have hT2 : T < (N + 1) * 2 ^ j := by
    rw [hN, add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hq2' : N + 1 ≤ (Q + 1) * 2 ^ (L - 52) := hq2
  have e1 : Q * 2 ^ (L - 52) * 2 ^ j ≤ T := le_trans (Nat.mul_le_mul_right _ hq1) hT1
  have e2 : T < (Q + 1) * 2 ^ (L - 52) * 2 ^ j :=
    lt_of_lt_of_le hT2 (Nat.mul_le_mul_right _ hq2')
  have hpow : ((2 ^ (L - 52) * 2 ^ j : ℕ) : ℝ) / 2 ^ 256 = 2 ^ g := by
    rw [hg, hjk]
    push_cast
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num),
      ← zpow_sub₀ (by norm_num)]
    congr 1
    push_cast [show 52 ≤ L by omega]
    ring
  have e1r : (Q : ℝ) * 2 ^ g ≤ (T : ℝ) / 2 ^ 256 := by
    rw [← hpow, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    exact_mod_cast (show Q * (2 ^ (L - 52) * 2 ^ j) ≤ T by rw [← mul_assoc]; exact e1)
  have e2r : (T : ℝ) / 2 ^ 256 < ((Q : ℝ) + 1) * 2 ^ g := by
    rw [← hpow, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)]
    exact_mod_cast (show T < (Q + 1) * (2 ^ (L - 52) * 2 ^ j) by rw [← mul_assoc]; exact e2)
  have hc := trunc_encl s hf hv hQ (by rw [hg]; omega) e1r e2r hzY hax
  rwa [hb] at hc

/-- **The output encloses `Y`**: from `±T` within `(2^-120 + 2^-180)·|Y|·2^256` of `Y·2^256`
(`|Y| ≥ 2^-55`), and no binary64 within `2^-119·|Y|` of `Y`. -/
theorem l64OutTZ_encl {T : ℕ} {s : Bool} {Y : ℝ} (hY : |Y| ≤ 1100) (hYl : 1 / 2 ^ 55 ≤ |Y|)
    (hD : |(if s then -1 else 1) * (T : ℝ) - Y * 2 ^ 256| ≤
      |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180)
    (hax : ∀ f : Binary64, Fin64 f → |Y| / 2 ^ 119 < |val f - Y|) :
    l64OutTZ T s < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (l64OutTZ T s) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (l64OutTZ T s)) (BitVec.ofNat 64 (l64OutTZ T s))).1
        (endsSF (ExecFloat.Binary.ofNatBits (l64OutTZ T s)) (BitVec.ofNat 64 (l64OutTZ T s))).2 Y := by
  set σ : ℝ := if s then -1 else 1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hY0' := abs_nonneg Y
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  -- `|T - |Y|·2^256|` and the range of `T`
  have hTY : |(T : ℝ) - |Y| * 2 ^ 256| ≤ |Y| * 2 ^ 137 := by
    have h1 := abs_abs_sub_abs_le_abs_sub (σ * (T : ℝ)) (Y * 2 ^ 256)
    rw [abs_mul σ, hσ1, one_mul, Nat.abs_cast, abs_mul Y,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)] at h1
    have h3 : |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 ≤ |Y| * 2 ^ 137 := by
      rw [show |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 = |Y| * (2 ^ 136 + 2 ^ 76) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) hY0'
    exact (h1.trans hD).trans h3
  obtain ⟨t1, t2⟩ := abs_le.1 hTY
  have hYlo : (1 / 2 ^ 55 : ℝ) * (2 ^ 256 - 2 ^ 137) ≤ |Y| * (2 ^ 256 - 2 ^ 137) :=
    mul_le_mul_of_nonneg_right hYl (by norm_num)
  have hTl : 2 ^ 200 ≤ T := by
    have h6 : (2 : ℝ) ^ 200 ≤ 1 / 2 ^ 55 * (2 ^ 256 - 2 ^ 137) := by norm_num
    have : (2 : ℝ) ^ 200 ≤ T := by linarith only [h6, hYlo, t1]
    exact_mod_cast this
  have hTh : T < 2 ^ 267 := by
    have h2 : |Y| * 2 ^ 256 + |Y| * 2 ^ 137 ≤ 1100 * 2 ^ 256 + 1100 * 2 ^ 137 := by
      have := mul_le_mul_of_nonneg_right hY (show (0 : ℝ) ≤ 2 ^ 256 + 2 ^ 137 by positivity)
      linarith only [this]
    have : (T : ℝ) < 2 ^ 267 := by
      have h7 : (1100 : ℝ) * 2 ^ 256 + 1100 * 2 ^ 137 < 2 ^ 267 := by norm_num
      linarith only [t2, h2, h7]
    exact_mod_cast this
  -- `±T/2^256` against `Y`
  have hzY : |σ * ((T : ℝ) / 2 ^ 256) - Y| ≤ |Y| / 2 ^ 119 := by
    rw [show σ * ((T : ℝ) / 2 ^ 256) - Y = (σ * T - Y * 2 ^ 256) / 2 ^ 256 by ring, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256), div_le_iff₀ (by positivity)]
    refine hD.trans ?_
    rw [show |Y| / 2 ^ 119 * 2 ^ 256 = |Y| * 2 ^ 137 by ring,
      show |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 = |Y| * (2 ^ 136 + 2 ^ 76) by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) hY0'
  have hTn : T ≠ 0 := by omega
  unfold l64OutTZ
  simp only [hTn, ↓reduceIte]
  split_ifs with hbig
  · exact outZ_case (j := 64) (k := 32) rfl le_rfl rfl
      (by rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hbig)
      (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le hTh (by norm_num)) hzY hax
  · have := outZ_case (T := T) (j := 32) (k := 0) (s := s) rfl (by norm_num) rfl
      (by rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hTl)
      (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le (not_le.1 hbig) (by norm_num))
      hzY hax
    simpa only [zero_mul, add_zero] using this

/-! ## The accurate path of `log2_in` -/

/-- **The accurate path of `log2_in` encloses `log2 x`** (axiom `Mathri.TMD.log2_in_tmd`), on every
finite `x > 0` that is no power of two. -/
theorem l64AccIn_encl {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (htmd : Mathri.TMD.Log2InTMD) {x : Binary64} (hx : Fin64 x)
    (hpos : 0 < val x) (hp2 : ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n) :
    l64AccIn D (l64AccW x) < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (l64AccIn D (l64AccW x)) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (l64AccIn D (l64AccW x)))
          (BitVec.ofNat 64 (l64AccIn D (l64AccW x)))).1
        (endsSF (ExecFloat.Binary.ofNatBits (l64AccIn D (l64AccW x)))
          (BitVec.ofNat 64 (l64AccIn D (l64AccW x)))).2 (Real.logb 2 (val x)) := by
  have hax := htmd x hx hpos hp2
  unfold Mathri.TMD.log2B at hax
  set Y := Real.logb 2 (val x)
  have hYb := abs_logb2_le64 hx hpos
  obtain ⟨-, -, -, -, hY0⟩ := l64Main_spec hI hx hpos
  have hYl : 1 / 2 ^ 55 ≤ |Y| := by
    rcases hY0 with h0 | h
    · exfalso
      obtain ⟨f0, v0⟩ := Mathri.F64.zero64_spec
      have := hax _ f0
      rw [v0, show Y = 0 from h0] at this
      norm_num at this
    · exact le_trans (by norm_num) h
  have hax' : ∀ f : Binary64, Fin64 f → |Y| / 2 ^ 119 < |val f - Y| := fun f ff =>
    lt_of_le_of_lt (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by norm_num)) (hax f ff)
  obtain ⟨-, hE⟩ := l64AccKer_err hI hD hx hpos
  refine l64OutTZ_encl (hYb.trans (by norm_num)) hYl ?_ hax'
  refine le_trans (le_of_eq ?_) (le_add_of_le_of_nonneg hE (by positivity))
  congr 2
  by_cases h : (l64AccKer D (l64AccW x)).1 < (l64AccKer D (l64AccW x)).2
  · simp only [h, decide_true, ite_true]; rw [Nat.cast_sub h.le]; ring
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rw [Nat.cast_sub (not_lt.1 h)]; ring

end Mathri.Log2
