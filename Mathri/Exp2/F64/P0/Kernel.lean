/-
Proof of the fast binary64 `exp2_p0` paths (`p0Fast` with FMA, `p0nFast` without FMA):
within `1` ulp of `2^x` on finite `|x| < 1012` (`p0Fast_spec`, `p0nFast_spec`).
-/
module

public import Mathri.Exp2.F64.P0.Fn
public import Mathri.Exp2.F64.P0.Table
public import Mathri.Exp2.F64.P1.Kernel
import Mathri.Exp2.F64.P1.NoFma.Kernel
import Mathri.Exp2.F64.Err
import Mathri.Sin.F64.Kernel
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Obligations for the fast `exp2_p0` paths: `p0`'s coefficients, `p1PolyOK`, and `p0TabOK`. -/
structure P0FastInst (W : E64Words) (T : List (BitVec 64)) (c1 c2 c3 c4 : ℚ) : Prop where
  dec : (decodes W.wC1 c1 && decodes W.wC2 c2 && decodes W.wC3 c3 && decodes W.wC4 c4) = true
  bnd : |c1| ≤ 6931472 / 10000000 ∧ |c2| ≤ 1 / 4 ∧ |c3| ≤ 1 / 16 ∧ |c4| ≤ 1 / 64
  tab : p0TabOK T = true
  poly : p1PolyOK c1 c2 c3 c4 = true

/-! ## Table indexing -/

private theorem p0_idx_nat (w : ℕ) :
    (((BitVec.ofNat 64 w &&& 255#64) <<< 1).setWidth 32).toNat % 512 = 2 * (w % 256) := by
  have h1 : (BitVec.ofNat 64 w &&& 255#64).toNat = w % 256 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have : (255#64).toNat = 2 ^ 8 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h2 : ((BitVec.ofNat 64 w &&& 255#64) <<< 1).toNat = 2 * (w % 256) := by
    rw [BitVec.toNat_shiftLeft, h1]
    simp only [Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_setWidth, h2]
  omega

private theorem p0_idx1_nat (w : ℕ) :
    ((((BitVec.ofNat 64 w &&& 255#64) <<< 1) + 1#64).setWidth 32).toNat % 512 = 2 * (w % 256) + 1 := by
  have h1 : (BitVec.ofNat 64 w &&& 255#64).toNat = w % 256 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have : (255#64).toNat = 2 ^ 8 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h2 : (((BitVec.ofNat 64 w &&& 255#64) <<< 1) + 1#64).toNat = 2 * (w % 256) + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1]
    simp only [Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_setWidth, h2]
  omega

set_option maxRecDepth 100000 in
/-- Table lookup `t = 2^k·Th[j]` and `tr = Trel[j]` from the word `w` of `s`. -/
theorem p0T_spec {T : List (BitVec 64)} (htab : p0TabOK T = true) (w : ℕ) (hw : w < 2 ^ 64)
    (n : ℤ) (hn1 : -259072 ≤ n) (hn2 : n ≤ 259072)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    ∃ k : ℤ, ∃ j : ℕ, j < 256 ∧ n = 256 * k + j ∧ -1012 ≤ k ∧ k ≤ 1012 ∧
      Fin64 (p0TF T (BitVec.ofNat 64 w)) ∧ Fin64 (p0TrF T (BitVec.ofNat 64 w)) ∧
      val (p0TF T (BitVec.ofNat 64 w)) = val (tabW T (2 * j)) * 2 ^ k ∧
      p0TrF T (BitVec.ofNat 64 w) = tabW T (2 * j + 1) ∧
      1 ≤ val (tabW T (2 * j)) ∧ val (tabW T (2 * j)) ≤ 1995 / 1000 ∧
      |val (tabW T (2 * j + 1))| ≤ 1 / 2 ^ 53 ∧
      |val (tabW T (2 * j)) * (1 + val (tabW T (2 * j + 1))) - (2 : ℝ) ^ ((j : ℝ) / 256)| ≤
        val (tabW T (2 * j)) * (1 + val (tabW T (2 * j + 1))) / 2 ^ 64 := by
  obtain ⟨k, j, hj, hn, hidx, hsc⟩ := p1_bits w hw n hmod
  obtain ⟨hlen, hT⟩ := p0Tab_spec htab
  obtain ⟨fh, fr, h1, h2, h3, -, hTj⟩ := hT j hj
  have hjw : w % 256 = j := by
    have := hidx
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  have hk1 : -1012 ≤ k := by omega
  have hk2 : k ≤ 1012 := by omega
  have htw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tabW T (2 * j))) = T.getD (2 * j) 0 := by
    unfold tabW
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _)]
    apply BitVec.eq_of_toNat_eq
    simp
  have ht : p0TF T (BitVec.ofNat 64 w) = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits (tabW T (2 * j))) + BitVec.ofInt 64 (k * 2 ^ 52)).toNat := by
    simp only [p0TF, hlen, p0_idx_nat, hjw, hsc, htw]
  have htr : p0TrF T (BitVec.ofNat 64 w) = tabW T (2 * j + 1) := by
    simp only [p0TrF, tabW, hlen, p0_idx1_nat, hjw]
  have hk0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hkp := two_zpow_pos k
  have hk3 : (2 : ℝ) * 2 ^ k < 2 ^ (1024 : ℤ) := by
    have : (2 : ℝ) ^ (k + 1) < 2 ^ (1024 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    rwa [zpow_add₀ (by norm_num), zpow_one, mul_comm] at this
  obtain ⟨ft, vt⟩ := scale_word fh k (le_trans m1022_le (by linarith only [h1]))
    (le_trans hk0 (le_mul_of_one_le_left hkp.le h1))
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [h2]) hkp.le) hk3)
  rw [← ht] at ft vt
  exact ⟨k, j, hj, hn, hk1, hk2, ft, htr ▸ fr, vt, htr, h1, h2, h3, hTj⟩

/-! ## Estrin FMA polynomial `q = fma(r, p0PF W r, tr)` -/

private theorem p0Q_real {r c1 c2 c3 c4 tr r2 a b p q : ℝ} (hr : |r| ≤ 1 / 512)
    (h1 : |c1| ≤ 6931472 / 10000000) (h2 : |c2| ≤ 1 / 4) (h3 : |c3| ≤ 1 / 16) (h4 : |c4| ≤ 1 / 64)
    (htr : |tr| ≤ 1 / 2 ^ 53)
    (er2 : |r2 - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200)
    (ea : |a - (r * c4 + c3)| ≤ 1 / 9007199254740992 * |r * c4 + c3| + 1 / 2 ^ 200)
    (eb : |b - (r * c2 + c1)| ≤ 1 / 9007199254740992 * |r * c2 + c1| + 1 / 2 ^ 200)
    (ep : |p - (r2 * a + b)| ≤ 1 / 9007199254740992 * |r2 * a + b| + 1 / 2 ^ 200)
    (eq : |q - (r * p + tr)| ≤ 1 / 9007199254740992 * |r * p + tr| + 1 / 2 ^ 200) :
    |q - (r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) + tr)| ≤ 1 / 2 ^ 59 := by
  have hrr : |r * r| ≤ 1 / 512 * (1 / 512) := pm hr hr
  have er2' : |r2 - r * r| ≤ 1 / 2 ^ 70 := by
    have := mul_le_mul_of_nonneg_left hrr (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [er2, this]
  have hr2 : |r2| ≤ 1 / 260000 := by have := abs_le_of_sub er2'; linarith only [this, hrr]
  have hA : |r * c4 + c3| ≤ 1 / 512 * (1 / 64) + 1 / 16 :=
    (abs_add_le _ _).trans (add_le_add (pm hr h4) h3)
  have ea' : |a - (r * c4 + c3)| ≤ 1 / 2 ^ 56 := by
    have := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ea, this]
  have ha : |a| ≤ 1 / 15 := by have := abs_le_of_sub ea'; linarith only [this, hA]
  have hB : |r * c2 + c1| ≤ 1 / 512 * (1 / 4) + 6931472 / 10000000 :=
    (abs_add_le _ _).trans (add_le_add (pm hr h2) h1)
  have eb' : |b - (r * c2 + c1)| ≤ 7 / 10 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [eb, this]
  have hb : |b| ≤ 7 / 10 := by have := abs_le_of_sub eb'; linarith only [this, hB]
  have hP : |r2 * a + b| ≤ 1 / 260000 * (1 / 15) + 7 / 10 :=
    (abs_add_le _ _).trans (add_le_add (pm hr2 ha) hb)
  have ep' : |p - (r2 * a + b)| ≤ 71 / 100 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ep, this]
  have hp : |p| ≤ 71 / 100 := by have := abs_le_of_sub ep'; linarith only [this, hP]
  have hQ : |r * p + tr| ≤ 1 / 512 * (71 / 100) + 1 / 2 ^ 53 :=
    (abs_add_le _ _).trans (add_le_add (pm hr hp) htr)
  have eq' : |q - (r * p + tr)| ≤ 72 / 100 / 2 ^ 62 := by
    have := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [eq, this]
  have m1 := pm er2' ha
  have m2 := pm hrr ea'
  have eP : |p - (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3)| ≤
      71 / 100 / 2 ^ 53 + 1 / 2 ^ 70 * (1 / 15) + 1 / 512 * (1 / 512) * (1 / 2 ^ 56) + 7 / 10 / 2 ^ 53 := by
    have e : p - (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) =
        (p - (r2 * a + b)) + (r2 - r * r) * a + (r * r) * (a - (r * c4 + c3)) + (b - (r * c2 + c1)) := by
      ring
    rw [e]
    have a1 := abs_add_le ((p - (r2 * a + b)) + (r2 - r * r) * a + (r * r) * (a - (r * c4 + c3))) (b - (r * c2 + c1))
    have a2 := abs_add_le ((p - (r2 * a + b)) + (r2 - r * r) * a) ((r * r) * (a - (r * c4 + c3)))
    have a3 := abs_add_le (p - (r2 * a + b)) ((r2 - r * r) * a)
    linarith only [a1, a2, a3, ep', m1, m2, eb']
  have m3 := pm hr eP
  have e : q - (r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) + tr) =
      (q - (r * p + tr)) + r * (p - (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [eq', m3]

set_option maxHeartbeats 1000000 in
/-- `q = fma(r, p0PF W r, tr)` against `(2^r - 1) + tr`. -/
private theorem p0Q_round {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P0FastInst W T c1 c2 c3 c4) {r tr : Binary64} (hrf : Fin64 r) (hr : |val r| ≤ 1 / 512)
    (htrf : Fin64 tr) (htr : |val tr| ≤ 1 / 2 ^ 53) :
    Fin64 (ExecFloat.Binary.fma r (p0PF W r) tr) ∧
      |val (ExecFloat.Binary.fma r (p0PF W r) tr) - (((2 : ℝ) ^ val r - 1) + val tr)| ≤ 47 / 2 ^ 60 := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  have r1 : |(c1 : ℝ)| ≤ 6931472 / 10000000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r3 : |(c3 : ℝ)| ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ)| ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have b1 : |val (d64 W.wC1)| ≤ 6931472 / 10000000 := by rw [v1]; exact r1
  have b2 : |val (d64 W.wC2)| ≤ 1 / 4 := by rw [v2]; exact r2
  have b3 : |val (d64 W.wC3)| ≤ 1 / 16 := by rw [v3]; exact r3
  have b4 : |val (d64 W.wC4)| ≤ 1 / 64 := by rw [v4]; exact r4
  obtain ⟨gr2, er2, ar2⟩ := rn_mul hrf hrf hr hr (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rn_fma hrf f4 f3 hr b4 b3 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rn_fma hrf f2 f1 hr b2 b1 (by norm_num)
  obtain ⟨gp, ep, ap⟩ := rn_fma gr2 ga gb ar2 aa ab (by norm_num)
  obtain ⟨gq, eq, -⟩ := rn_fma hrf gp htrf hr ap htr (by norm_num)
  rw [v4, v3] at ea; rw [v2, v1] at eb
  have hR := p0Q_real hr r1 r2 r3 r4 htr (weaken_η er2) (weaken_η ea) (weaken_η eb)
    (weaken_η ep) (weaken_η eq)
  have hA := p1Approx hI.poly hr
  refine ⟨gq, ?_⟩
  unfold p0PF
  have e : val (ExecFloat.Binary.fma r (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma r (d64 W.wC4) (d64 W.wC3))
      (ExecFloat.Binary.fma r (d64 W.wC2) (d64 W.wC1))) tr) - (((2 : ℝ) ^ val r - 1) + val tr) =
      (val (ExecFloat.Binary.fma r (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma r (d64 W.wC4) (d64 W.wC3))
        (ExecFloat.Binary.fma r (d64 W.wC2) (d64 W.wC1))) tr) -
        (val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3) + val tr)) +
      (val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3) - ((2 : ℝ) ^ val r - 1)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [hR, hA]

set_option maxHeartbeats 1000000 in
/-- `q = p0nPF W r + tr` (NoFma) against `(2^r - 1) + tr`. -/
private theorem p0nQ_round {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P0FastInst W T c1 c2 c3 c4) {r tr : Binary64} (hrf : Fin64 r) (hr : |val r| ≤ 1 / 512)
    (htrf : Fin64 tr) (htr : |val tr| ≤ 1 / 2 ^ 53) :
    Fin64 (p0nPF W r + tr) ∧
      |val (p0nPF W r + tr) - (((2 : ℝ) ^ val r - 1) + val tr)| ≤ 47 / 2 ^ 60 := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hI.bnd
  have r1 : |(c1 : ℝ)| ≤ 6931472 / 10000000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r3 : |(c3 : ℝ)| ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ)| ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have b1 : |val (d64 W.wC1)| ≤ 6931472 / 10000000 := by rw [v1]; exact r1
  have b2 : |val (d64 W.wC2)| ≤ 1 / 2 := by rw [v2]; linarith only [r2]
  have b3 : |val (d64 W.wC3)| ≤ 1 / 5 := by rw [v3]; linarith only [r3]
  have b4 : |val (d64 W.wC4)| ≤ 1 / 20 := by rw [v4]; linarith only [r4]
  obtain ⟨fm, em, -⟩ := rn_mul hrf f1 hr b1 (by norm_num)
  rw [v1] at em
  have hm1 : |val (r * d64 W.wC1)| ≤ 1 := by
    have hrc : |val r * (c1 : ℝ)| ≤ 1 / 512 * (6931472 / 10000000) := pm hr r1
    have h1' := weaken_η em
    have h2' := mul_le_mul_of_nonneg_left hrc (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    have h3' := abs_le_of_sub h1'
    linarith only [h3', hrc, h2']
  obtain ⟨fp, ep⟩ := nfEstrin_round fm hrf f2 f3 f4 hr (by linarith only [r1]) b2 b3 b4 em hm1
  have hpeq : p0nPF W r = nfEstrin (r * d64 W.wC1) r (d64 W.wC2) (d64 W.wC3) (d64 W.wC4) := rfl
  rw [← hpeq, v2, v3, v4] at ep
  rw [← hpeq] at fp
  have hA := p1Approx hI.poly hr
  have hpE : |val (p0nPF W r) - ((2 : ℝ) ^ val r - 1)| ≤ 46 / 2 ^ 60 := by
    have e : val (p0nPF W r) - ((2 : ℝ) ^ val r - 1) =
        (val (p0nPF W r) - val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3)) +
        (val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3) - ((2 : ℝ) ^ val r - 1)) := by
      ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith only [ep, hA])
  have hE : |(2 : ℝ) ^ val r - 1| ≤ 1 / 500 := by
    have hl1 : Real.log 2 < 7 / 10 := by
      have := Mathri.Real.ln2_mem.2
      have h' : (Mathri.Real.ln2Hi : ℝ) < 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
      linarith only [this, h']
    rw [Mathri.Real.two_rpow_eq]
    have ha : |val r * Real.log 2| ≤ 7 / 5120 := by
      rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num))]
      exact (mul_le_mul hr hl1.le (Real.log_pos (by norm_num)).le (by norm_num)).trans (by norm_num)
    have h1' := Real.abs_exp_sub_one_sub_id_le (x := val r * Real.log 2) (ha.trans (by norm_num))
    have h2' : (val r * Real.log 2) ^ 2 ≤ (7 / 5120) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have he : Real.exp (val r * Real.log 2) - 1 =
        (Real.exp (val r * Real.log 2) - 1 - val r * Real.log 2) + val r * Real.log 2 := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith only [h1', h2', ha])
  have hpa : |val (p0nPF W r)| ≤ 1 / 499 := by have := abs_le_of_sub hpE; linarith only [this, hE]
  obtain ⟨fq, eq, -⟩ := rn_add fp htrf hpa htr (by norm_num)
  have hqa : |val (p0nPF W r) + val tr| ≤ 1 / 498 := (abs_add_le _ _).trans (by linarith only [hpa, htr])
  have eq' : |val (p0nPF W r + tr) - (val (p0nPF W r) + val tr)| ≤ 1 / 2 ^ 60 := by
    have := mul_le_mul_of_nonneg_left hqa (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    have hη := weaken_η eq
    linarith only [hη, this]
  refine ⟨fq, ?_⟩
  have e : val (p0nPF W r + tr) - (((2 : ℝ) ^ val r - 1) + val tr) =
      (val (p0nPF W r + tr) - (val (p0nPF W r) + val tr)) +
      (val (p0nPF W r) - ((2 : ℝ) ^ val r - 1)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith only [eq', hpE])

/-! ## Final step: `|V - 2^x| ≤ 50 / 2^60 * 2^x < ulp(2^x) / 2` → faithful! -/

private theorem p0Fin_V_err {k : ℤ} {j : ℕ} {h tr q r : ℝ} (h1 : 1 ≤ h)
    (htr : |tr| ≤ 1 / 2 ^ 53)
    (hT : |h * (1 + tr) - (2 : ℝ) ^ ((j : ℝ) / 256)| ≤ h * (1 + tr) / 2 ^ 64)
    (hr : |r| ≤ 1 / 512) (hq : |q - (((2 : ℝ) ^ r - 1) + tr)| ≤ 47 / 2 ^ 60) :
    |q| ≤ 1 / 499 ∧
    |(2 : ℝ) ^ k * h * (1 + q) - (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + r)| ≤
      50 / 2 ^ 60 * (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + r) := by
  set s : ℝ := 2 ^ k
  have hs : 0 < s := two_zpow_pos k
  set E := (2 : ℝ) ^ r - 1
  have hE : |E| ≤ 1 / 500 := by
    have hl1 : Real.log 2 < 7 / 10 := by
      have := Mathri.Real.ln2_mem.2
      have h' : (Mathri.Real.ln2Hi : ℝ) < 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
      linarith only [this, h']
    rw [show E = Real.exp (r * Real.log 2) - 1 from Mathri.Real.two_rpow_eq _ ▸ rfl]
    have ha : |r * Real.log 2| ≤ 7 / 5120 := by
      rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num))]
      exact (mul_le_mul hr hl1.le (Real.log_pos (by norm_num)).le (by norm_num)).trans (by norm_num)
    have h1' := Real.abs_exp_sub_one_sub_id_le (x := r * Real.log 2) (ha.trans (by norm_num))
    have h2' : (r * Real.log 2) ^ 2 ≤ (7 / 5120) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have he : Real.exp (r * Real.log 2) - 1 =
        (Real.exp (r * Real.log 2) - 1 - r * Real.log 2) + r * Real.log 2 := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith only [h1', h2', ha])
  have hqa : |q| ≤ 1 / 499 := by
    have := abs_le_of_sub hq
    have hEt : |E + tr| ≤ 1 / 500 + 1 / 2 ^ 53 := (abs_add_le _ _).trans (add_le_add hE htr)
    linarith only [this, hEt]
  set A := (2 : ℝ) ^ ((j : ℝ) / 256)
  have hX : (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + r) = s * A * (1 + E) := by
    rw [Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]; ring
  have hA0 : 0 < A := Mathri.Real.two_rpow_pos _
  -- Tight ratio `h ≤ A * (1 + 2^-51)` instead of `h ≤ 2, A ≥ 1`!
  have hhtr_lo : h * (1 - 1 / 2 ^ 53) ≤ h * (1 + tr) :=
    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 htr).1]) (by linarith only [h1])
  have hhtr_hi : h * (1 + tr) ≤ h * (1 + 1 / 2 ^ 53) :=
    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 htr).2]) (by linarith only [h1])
  have hT_lo : h * (1 + tr) * (1 - 1 / 2 ^ 64) ≤ A := by
    have := (abs_le.1 hT).2; linarith only [this]
  have hh_le_A : h ≤ A * (1 + 1 / 2 ^ 51) := by
    have h1' : h * (1 - 1 / 2 ^ 52) ≤ h * (1 + tr) * (1 - 1 / 2 ^ 64) := by
      have : h * (1 - 1 / 2 ^ 53) * (1 - 1 / 2 ^ 64) ≤ h * (1 + tr) * (1 - 1 / 2 ^ 64) :=
        mul_le_mul_of_nonneg_right hhtr_lo (by norm_num)
      linarith only [this, h1]
    have h2' : h * (1 - 1 / 2 ^ 52) ≤ A := h1'.trans hT_lo
    nlinarith only [h2', h1, hA0]
  have hT_A : |h * (1 + tr) - A| ≤ 2 / 2 ^ 64 * A := by
    have : h * (1 + tr) ≤ 2 * A := by nlinarith only [hhtr_hi, hh_le_A, hA0]
    exact hT.trans (by linarith only [this])
  have hE1 : |1 + E| ≤ 1 + 1 / 500 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hE])
  have h1E_lo : 499 / 500 ≤ 1 + E := by linarith only [(abs_le.1 hE).1]
  have hh0 : |h| ≤ A * (1 + 1 / 2 ^ 51) := by rw [abs_of_pos (by linarith only [h1])]; exact hh_le_A
  have m1 : |(h * (1 + tr) - A) * (1 + E)| ≤ 2 / 2 ^ 64 * A * (1 + 1 / 500) := pm hT_A hE1
  have m2 : |h * (q - (E + tr))| ≤ A * (1 + 1 / 2 ^ 51) * (47 / 2 ^ 60) := pm hh0 hq
  have m3 : |h * (tr * E)| ≤ A * (1 + 1 / 2 ^ 51) * (1 / 2 ^ 53 * (1 / 500)) := pm hh0 (pm htr hE)
  have e : s * h * (1 + q) - s * A * (1 + E) =
      s * ((h * (1 + tr) - A) * (1 + E) + h * (q - (E + tr)) - h * (tr * E)) := by ring
  refine ⟨hqa, ?_⟩
  rw [hX, e, abs_mul, abs_of_pos hs]
  have a1 := abs_sub ((h * (1 + tr) - A) * (1 + E) + h * (q - (E + tr))) (h * (tr * E))
  have a2 := abs_add_le ((h * (1 + tr) - A) * (1 + E)) (h * (q - (E + tr)))
  have hsum : |(h * (1 + tr) - A) * (1 + E) + h * (q - (E + tr)) - h * (tr * E)| ≤
      49 / 2 ^ 60 * A := by
    have := mul_le_mul_of_nonneg_left (by norm_num :
      (2 / 2 ^ 64 * (1 + 1 / 500) + (1 + 1 / 2 ^ 51) * (47 / 2 ^ 60) +
        (1 + 1 / 2 ^ 51) * (1 / 2 ^ 53 * (1 / 500)) : ℝ) ≤ 49 / 2 ^ 60) hA0.le
    linarith only [a1, a2, m1, m2, m3, this]
  have hm := mul_le_mul_of_nonneg_left hsum hs.le
  have h49 : 49 / 2 ^ 60 * (s * A) ≤ 50 / 2 ^ 60 * (s * A * (1 + E)) := by
    have hsA : 0 < s * A := mul_pos hs hA0
    have : 49 / 2 ^ 60 ≤ 50 / 2 ^ 60 * (1 + E) := by linarith only [h1E_lo]
    have := mul_le_mul_of_nonneg_right this hsA.le
    linarith only [this]
  linarith only [hm, h49]

set_option maxHeartbeats 1000000 in
/-- **Fast `exp2_p0` with FMA** is faithful (`≤ 1 ulp`) on finite `|x| < 1012`. -/
theorem p0Fast_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P0FastInst W T c1 c2 c3 c4) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1012) :
    Fin64 (p0Fast W T x) ∧ |val (p0Fast W T x) - (2 : ℝ) ^ val x| ≤ ulp ((2 : ℝ) ^ val x) := by
  obtain ⟨n, hn1, hn2, hrf, hrv, hnX, hmod⟩ := p1_red hx hxa
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, ftr, vt, vtr, h1, h2, htr, hTj⟩ :=
    p0T_spec hI.tab _ (toNatBits_lt64 (x + d64 wSH44)) n hn1 hn2 hmod
  set r := x - (x + d64 wSH44 - d64 wSH44)
  have hr : |val r| ≤ 1 / 512 := by rw [hrv]; exact hnX
  obtain ⟨fq, hq⟩ := p0Q_round hI hrf hr ftr (by rw [vtr]; exact htr)
  have hq' : |val (ExecFloat.Binary.fma r (p0PF W r) (p0TrF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + d64 wSH44))))) -
      (((2 : ℝ) ^ val r - 1) + val (tabW T (2 * j + 1)))| ≤ 47 / 2 ^ 60 := by
    rw [← vtr]; exact hq
  obtain ⟨hqa, hVe⟩ := p0Fin_V_err (k := k) (j := j) h1 htr hTj hr hq'
  have hxe : (k : ℝ) + (j : ℝ) / 256 + val r = val x := by
    have : (n : ℝ) = 256 * k + j := by rw [hn]; push_cast; ring
    rw [hrv, this]; ring
  rw [hxe] at hVe
  set t := p0TF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + d64 wSH44)))
  set q := ExecFloat.Binary.fma r (p0PF W r) (p0TrF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + d64 wSH44))))
  have hVeq : val t * val q + val t = (2 : ℝ) ^ k * val (tabW T (2 * j)) * (1 + val q) := by
    rw [vt]; ring
  have hVa : |val t * val q + val t| ≤ 2 ^ (k + 1) := by
    rw [hVeq, abs_mul, abs_mul, abs_of_pos (two_zpow_pos k),
      abs_of_pos (by linarith only [h1]), abs_of_pos (by linarith only [(abs_le.1 hqa).1]),
      zpow_add₀ (by norm_num), zpow_one]
    have hmul : val (tabW T (2 * j)) * (1 + val q) ≤ 2 := by
      have := mul_le_mul h2 (show 1 + val q ≤ 1 + 1 / 499 by linarith only [(abs_le.1 hqa).2])
        (by linarith only [(abs_le.1 hqa).1]) (by norm_num)
      linarith only [this]
    have := mul_le_mul_of_nonneg_left hmul (two_zpow_pos k).le
    linarith only [this]
  have hk1023 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have fy : Fin64 (ExecFloat.Binary.fma t q t) := fma_fin ft fq ft (hVa.trans hk1023)
  refine ⟨fy, ?_⟩
  change |val (ExecFloat.Binary.fma t q t) - (2 : ℝ) ^ val x| ≤ ulp ((2 : ℝ) ^ val x)
  rw [fma_val fy]
  apply faithful
  have hu := ulp_ge ((2 : ℝ) ^ val x)
  rw [abs_of_pos (Mathri.Real.two_rpow_pos _)] at hu
  norm_num at hu
  rw [← hVeq] at hVe
  linarith only [hVe, hu, Mathri.Real.two_rpow_pos (val x)]

set_option maxHeartbeats 1000000 in
/-- **Fast `exp2_p0` without FMA** is faithful (`≤ 1 ulp`) on finite `|x| < 1012`. -/
theorem p0nFast_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P0FastInst W T c1 c2 c3 c4) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1012) :
    Fin64 (p0nFast W T x) ∧ |val (p0nFast W T x) - (2 : ℝ) ^ val x| ≤ ulp ((2 : ℝ) ^ val x) := by
  obtain ⟨n, hn1, hn2, hrf, hrv, hnX, hmod⟩ := p1_red hx hxa
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, ftr, vt, vtr, h1, h2, htr, hTj⟩ :=
    p0T_spec hI.tab _ (toNatBits_lt64 (x + d64 wSH44)) n hn1 hn2 hmod
  set r := x - (x + d64 wSH44 - d64 wSH44)
  have hr : |val r| ≤ 1 / 512 := by rw [hrv]; exact hnX
  obtain ⟨fq, hq⟩ := p0nQ_round hI hrf hr ftr (by rw [vtr]; exact htr)
  have hq' : |val (p0nPF W r + p0TrF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + d64 wSH44)))) -
      (((2 : ℝ) ^ val r - 1) + val (tabW T (2 * j + 1)))| ≤ 47 / 2 ^ 60 := by
    rw [← vtr]; exact hq
  obtain ⟨hqa, hVe⟩ := p0Fin_V_err (k := k) (j := j) h1 htr hTj hr hq'
  have hxe : (k : ℝ) + (j : ℝ) / 256 + val r = val x := by
    have : (n : ℝ) = 256 * k + j := by rw [hn]; push_cast; ring
    rw [hrv, this]; ring
  rw [hxe] at hVe
  set t := p0TF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + d64 wSH44)))
  set q := p0nPF W r + p0TrF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + d64 wSH44)))
  have hs := two_zpow_pos k
  have hta : |val t| ≤ 2 * 2 ^ k := by
    rw [vt, abs_mul, abs_of_pos (by linarith only [h1]), abs_of_pos hs]
    exact mul_le_mul_of_nonneg_right (by linarith only [h2]) hs.le
  have htqa : |val t * val q| ≤ 2 ^ k / 240 := by
    rw [abs_mul]
    have := mul_le_mul hta hqa (abs_nonneg _) (by positivity)
    linarith only [this, hs]
  have hk1023 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have ftq : Fin64 (t * q) := mul_fin ft fq (htqa.trans (by
    have : (2 : ℝ) ^ k / 240 ≤ 2 ^ (k + 1) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; linarith only [hs]
    exact this.trans hk1023))
  have etq : |val (t * q) - val t * val q| ≤ 2 ^ k / 2 ^ 60 := by
    rw [mul_val ftq]
    have h1' := roundAt_err (val t * val q)
    rw [u_val] at h1'
    have h2' := mul_le_mul_of_nonneg_left htqa (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    have hη : η ≤ 2 ^ k / 2 ^ 62 := by
      have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (k - 62) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_sub₀ (by norm_num)] at this; norm_num at this ⊢; exact this
    linarith only [h1', h2', hη, hs]
  have hVeq : val t * val q + val t = (2 : ℝ) ^ k * val (tabW T (2 * j)) * (1 + val q) := by
    rw [vt]; ring
  have hXlo : (2 : ℝ) ^ k * (99 / 100) ≤ (2 : ℝ) ^ val x := by
    have hle1 := Mathri.Real.two_rpow_le (show (k : ℝ) - 1 / 512 ≤ val x by
      rw [← hxe]; have hj0 : (0 : ℝ) ≤ (j : ℝ) / 256 := by positivity
      linarith only [hj0, (abs_le.1 hr).1])
    have h2m : (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 512 : ℝ)) := by
      have hl := Mathri.Real.two_rpow_le (show (-1 / 128 : ℝ) ≤ -(1 / 512 : ℝ) by norm_num)
      have h128 : (99 / 100 : ℝ) ^ 128 ≤ 1 / 2 := by norm_num
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1 / 128 : ℝ) := Mathri.Real.two_rpow_pos _
      have hpow : ((2 : ℝ) ^ (-1 / 128 : ℝ)) ^ 128 = 1 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hle : (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (-1 / 128 : ℝ) := by
        by_contra hc; push Not at hc
        have := pow_lt_pow_left₀ hc hpos.le (by norm_num : 128 ≠ 0)
        linarith only [this, h128, hpow]
      linarith only [hl, hle]
    have hsplit : (2 : ℝ) ^ ((k : ℝ) - 1 / 512) = 2 ^ k * 2 ^ (-(1 / 512 : ℝ)) := by
      rw [sub_eq_add_neg, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]
    rw [hsplit] at hle1
    have := mul_le_mul_of_nonneg_left h2m hs.le
    linarith only [this, hle1]
  have hSum : |val t + val (t * q) - (2 : ℝ) ^ val x| ≤ 52 / 2 ^ 60 * (2 : ℝ) ^ val x := by
    have e : val t + val (t * q) - (2 : ℝ) ^ val x =
        (val (t * q) - val t * val q) + ((val t * val q + val t) - (2 : ℝ) ^ val x) := by ring
    rw [e]
    have := abs_add_le (val (t * q) - val t * val q) ((val t * val q + val t) - (2 : ℝ) ^ val x)
    rw [← hVeq] at hVe
    linarith only [this, etq, hVe, hXlo, hs]
  have hSbound : |val t + val (t * q)| ≤ 2 ^ (k + 1) := by
    have : |val t + val (t * q)| ≤ |val t| + |val t * val q| + |val (t * q) - val t * val q| := by
      have e : val t + val (t * q) = val t + val t * val q + (val (t * q) - val t * val q) := by ring
      rw [e]
      have a1 := abs_add_le (val t + val t * val q) (val (t * q) - val t * val q)
      have a2 := abs_add_le (val t) (val t * val q)
      linarith only [a1, a2]
    have h1' : |val t| ≤ 1995 / 1000 * 2 ^ k := by
      rw [vt, abs_mul, abs_of_pos (by linarith only [h1]), abs_of_pos hs]
      exact mul_le_mul_of_nonneg_right h2 hs.le
    rw [zpow_add₀ (by norm_num), zpow_one]
    linarith only [this, h1', htqa, etq, hs]
  have fy : Fin64 (t + t * q) := add_fin ft ftq (hSbound.trans hk1023)
  refine ⟨fy, ?_⟩
  change |val (t + t * q) - (2 : ℝ) ^ val x| ≤ ulp ((2 : ℝ) ^ val x)
  rw [add_val fy]
  apply faithful
  have hu := ulp_ge ((2 : ℝ) ^ val x)
  rw [abs_of_pos (Mathri.Real.two_rpow_pos _)] at hu
  norm_num at hu
  linarith only [hSum, hu, Mathri.Real.two_rpow_pos (val x)]

end Mathri.Exp2
