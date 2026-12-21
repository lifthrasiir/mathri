/-
The accurate path of the binary64 `erfc_cr` returns `erfc x` rounded in the caller's mode
(`eac_round`), on `2^-55 ≤ |x|`, `-95/16 < x < 27.25`, on the axioms `Mathri.TMD.erfc_tmd` and
`Mathri.TMD.erf_tmd`:

* above `7/16` the word program decides the cell of `erfc x` (`Mathri.Erfc.ecuW_ne`, `ecuW_spec`);
* below, erf_cr's word programs decide the cell `n` of `erf |x|` (`Mathri.Erf.ea_cell`), which lies in
  `(2^-56, 1/2)` for `x > 0` (`erf (7/16) < 0.4648`) and in `(2^-56, 1)` for `x < 0`, so its
  exponent `K = ⌊n/2^53⌋` is in `[967, 1022]` and `ecLowW` is `ecLow` (`ecLowW_ow`), the cell of
  `1 ∓ erf |x| = erfc x` (`Mathri.Erfc.ecLow_spec`);
* the output rounds any cell `n < 2^63`, subnormal and zero results included (`eaOut_round0`).
-/
module

public import Mathri.Erfc.F64.CR.AccFn
public import Mathri.Erf.F64.CR.Out
import Mathri.Erf.F64.CR.Spec
import Mathri.Erf.F64.Tiny
import Mathri.Erfc.F64.CR.TMD
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.CellIn
import Mathri.F64.Sign
import Mathri.F64.SignBit
import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (eaOutW magMode eaN wBig64)

set_option exponentiation.threshold 2000

/-! ## The output -/

/-- **The output of a positive cell `n < 2^63`** is `v` rounded in the mode `m`, and its word has
no sign bit. -/
theorem eaOut_round0 (m : Mode) {n : ℕ} (hn2 : n < 2 ^ 63) {v : ℝ} (hv1 : g54 n < v)
    (hv2 : v < g54 (n + 1)) :
    Fin64 (ExecFloat.Binary.ofNatBits (eaOutW m (ow n &&& 0x8000000000000000#64) (ow n)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (eaOutW m (ow n &&& 0x8000000000000000#64) (ow n)).toNat : Binary64) =
        Model.roundAt fmt v m ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (eaOutW m (ow n &&& 0x8000000000000000#64) (ow n)).toNat : Binary64) <
        2 ^ 63 := by
  have e0 : (ow n &&& 0x8000000000000000#64 : BitVec 64) = sgw false :=
    and_sign_lt _ (by rw [BitVec.lt_def, ow_toNat (by omega)]; exact hn2)
  rw [e0, Mathri.Erf.eaOutW_toNat m false hn2]
  have hc : cellSel (magMode m false) n ≤ n + 2 := by
    cases magMode m false <;> simp only [cellSel] <;> omega
  have hev : 2 * (cellSel (magMode m false) n / 2) = cellSel (magMode m false) n := by
    cases magMode m false <;> simp only [cellSel] <;> omega
  obtain ⟨f, hval⟩ := val_cellWord false (k := cellSel (magMode m false) n / 2) (by omega)
  refine ⟨f, ?_, ?_⟩
  · rw [hval, hev, roundAt_cell m n hv1 hv2]
    simp [magMode]
  · rw [toNatBits_ofNatBits64 _ (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-! ## Facts on `erf` -/

/-- `erf (7/16) < 0.4648`. -/
theorem erf_716 : erf (7 / 16 : ℝ) ≤ 4648 / 10000 := by
  have h := ((Enclosure.converges_erf (7 / 16)).contains 12).2
  have hq : (Enclosure.erf (7 / 16) 12).hi ≤ 4648 / 10000 := by decide +kernel
  have : ((Enclosure.erf (7 / 16) 12).hi : ℝ) ≤ ((4648 / 10000 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at h this; linarith only [h, this]

/-- `erf a > 2^-56` from `a ≥ 2^-55`. -/
theorem erf_gt56 {a : ℝ} (ha : 1 / 2 ^ 55 ≤ a) : 1 / 2 ^ 56 < erf a := by
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 55 := by norm_num
  have hl := Mathri.Erf.erf_lin h0 (by norm_num)
  have hk : (1 : ℝ) ≤ 2 / √Real.pi := by
    have hp : Real.pi ≤ 4 := by linarith only [Real.pi_lt_four]
    have hs : √Real.pi ≤ 2 := by
      rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num; linarith only [hp])
    rw [le_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]; linarith only [hs]
  have hm : erf (1 / 2 ^ 55) ≤ erf a := strictMono_erf.monotone ha
  have h1 := (abs_le.1 hl).1
  have h2 : (1 : ℝ) / 2 ^ 55 ≤ 2 / √Real.pi * (1 / 2 ^ 55) := by
    have := mul_le_mul_of_nonneg_right hk h0; linarith only [this]
  have h3 : (1 : ℝ) / 2 ^ 55 * (1 / 2 ^ 61) < 1 / 2 ^ 56 := by norm_num
  linarith only [h1, h2, h3, hm]

/-! ## The cells -/

/-- The exponent of a cell holding a real of `(2^-56, 1)`. -/
private theorem cell_K {n : ℕ} {e : ℝ} (h1 : g54 n < e) (h2 : e < g54 (n + 1)) (he : 1 / 2 ^ 56 < e)
    (he1 : e < 1) :
    2 ^ 53 ≤ n ∧ 967 ≤ n / 2 ^ 53 ∧ n / 2 ^ 53 ≤ 1022 ∧ (e < 1 / 2 → n / 2 ^ 53 ≤ 1021) := by
  have hn : 2 ^ 53 ≤ n := by
    by_contra hc
    have hg : g54 (n + 1) ≤ 2 ^ (-1022 : ℤ) := by
      unfold g54
      split_ifs with h
      · have : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ 53 := by exact_mod_cast (show n + 1 ≤ 2 ^ 53 by omega)
        calc ((n + 1 : ℕ) : ℝ) * 2 ^ (-1075 : ℤ) ≤ 2 ^ 53 * 2 ^ (-1075 : ℤ) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = 2 ^ (-1022 : ℤ) := by norm_num
      · rw [show (n + 1) % 2 ^ 53 = 0 by omega, show (n + 1) / 2 ^ 53 = 1 by omega]
        norm_num
    have : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 56 := by norm_num
    exact absurd ((h2.trans_le hg).trans this) (not_lt.2 he.le)
  set K := n / 2 ^ 53 with hKd
  set b := 2 ^ 53 + n % 2 ^ 53 with hbd
  have hK : 1 ≤ K := by omega
  have hb1 : 2 ^ 53 ≤ b := by omega
  have hb2 : b < 2 ^ 54 := by have := Nat.mod_lt n (show 0 < 2 ^ 53 by positivity); omega
  have en : n = K * 2 ^ 53 + (b - 2 ^ 53) := by have := Nat.div_add_mod n (2 ^ 53); omega
  have en1 : n + 1 = K * 2 ^ 53 + (b + 1 - 2 ^ 53) := by omega
  have g1 := g54_pt hK hb1 hb2.le
  have g2 := g54_pt hK (show 2 ^ 53 ≤ b + 1 by omega) (show b + 1 ≤ 2 ^ 54 by omega)
  rw [← en] at g1
  rw [← en1] at g2
  have hz : (0 : ℝ) < 2 ^ ((K : ℤ) - 1076) := zpow_pos (by norm_num) _
  -- `2^(K-1023) ≤ g54 n` and `g54 (n+1) ≤ 2^(K-1022)`
  have hlo : (2 : ℝ) ^ ((K : ℤ) - 1023) ≤ g54 n := by
    rw [g1, show ((K : ℤ) - 1023) = 53 + ((K : ℤ) - 1076) by ring, zpow_add₀ (by norm_num)]
    have : ((2 : ℝ) ^ (53 : ℤ)) ≤ (b : ℝ) := by
      rw [show ((2 : ℝ) ^ (53 : ℤ)) = ((2 ^ 53 : ℕ) : ℝ) by norm_num]; exact_mod_cast hb1
    exact mul_le_mul_of_nonneg_right this hz.le
  have hhi : g54 (n + 1) ≤ (2 : ℝ) ^ ((K : ℤ) - 1022) := by
    rw [g2, show ((K : ℤ) - 1022) = 54 + ((K : ℤ) - 1076) by ring, zpow_add₀ (by norm_num)]
    have : ((b + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (54 : ℤ)) := by
      rw [show ((2 : ℝ) ^ (54 : ℤ)) = ((2 ^ 54 : ℕ) : ℝ) by norm_num]
      exact_mod_cast (show b + 1 ≤ 2 ^ 54 by omega)
    exact mul_le_mul_of_nonneg_right this hz.le
  have hA : (2 : ℝ) ^ ((K : ℤ) - 1023) < e := lt_of_le_of_lt hlo h1
  have hB : 1 / 2 ^ 56 < (2 : ℝ) ^ ((K : ℤ) - 1022) := lt_of_lt_of_le he (lt_of_lt_of_le h2 hhi).le
  refine ⟨hn, ?_, ?_, fun h => ?_⟩
  · have e56 : (1 : ℝ) / 2 ^ 56 = 2 ^ (-56 : ℤ) := by norm_num
    rw [e56] at hB
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hB
    omega
  · have e0 : (1 : ℝ) = 2 ^ (0 : ℤ) := by norm_num
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (e0 ▸ hA.trans he1)
    omega
  · have e0 : (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) := by norm_num
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (e0 ▸ hA.trans h)
    omega

/-- `ecLowW` in words is `ecLow`. -/
theorem ecLowW_ow {N W : ℕ} (hW : W < 2 ^ 64) (hN : N < 2 ^ 63) (h960 : 960 ≤ N / 2 ^ 53)
    (hK : N / 2 ^ 53 ≤ if 2 ^ 63 ≤ W then 1023 else 1022) :
    ecLowW (ow N) (ow W) = ow (ecLow N (decide (2 ^ 63 ≤ W))) := by
  have hsh : ow N >>> 53 = ow (N / 2 ^ 53) := ow_shr (by omega) 53
  have hand : (ow N &&& 0x1fffffffffffff#64) + 0x20000000000000#64 = ow (2 ^ 53 + N % 2 ^ 53) := by
    rw [show (0x1fffffffffffff#64 : BitVec 64) = ow (2 ^ 53 - 1) from rfl,
      ow_and (by omega) (by norm_num), show (0x20000000000000#64 : BitVec 64) = ow (2 ^ 53) from rfl,
      ow_add, Nat.add_comm]
  have hb : 2 ^ 53 + N % 2 ^ 53 < 2 ^ 54 := by
    have := Nat.mod_lt N (show 0 < 2 ^ 53 by positivity); omega
  have hdiv : ∀ s, (2 ^ 53 + N % 2 ^ 53) / 2 ^ s ≤ 2 ^ 53 + N % 2 ^ 53 := fun s => Nat.div_le_self _ _
  unfold ecLowW ecLow
  rw [hsh, hand, ow_toNat hW]
  by_cases hs : W < 2 ^ 63
  · simp only [show W < 0x8000000000000000 by omega, decide_eq_false (show ¬ 2 ^ 63 ≤ W by omega),
      Bool.false_eq_true, ↓reduceIte]
    simp only [show ¬ 2 ^ 63 ≤ W by omega, ↓reduceIte] at hK
    rw [show (1022#64 : BitVec 64) = ow 1022 from rfl, ow_sub hK (by norm_num), ow_toNat (by omega),
      Nat.mod_eq_of_lt (show 1022 - N / 2 ^ 53 < 64 by omega),
      ow_shr (a := 2 ^ 53 + N % 2 ^ 53) (by omega),
      show (0x7fdfffffffffffff#64 : BitVec 64) = ow (1023 * 2 ^ 53 - 1) from rfl,
      ow_sub (le_trans (hdiv _) (by omega)) (by norm_num)]
  · simp only [show ¬ W < 0x8000000000000000 by omega, decide_eq_true (show 2 ^ 63 ≤ W by omega),
      ↓reduceIte]
    simp only [show 2 ^ 63 ≤ W by omega, ↓reduceIte] at hK
    rw [show (1023#64 : BitVec 64) = ow 1023 from rfl, ow_sub hK (by norm_num), ow_toNat (by omega),
      Nat.mod_eq_of_lt (show 1023 - N / 2 ^ 53 < 64 by omega),
      ow_shr (a := 2 ^ 53 + N % 2 ^ 53) (by omega),
      show (0x7fe0000000000000#64 : BitVec 64) = ow (1023 * 2 ^ 53) from rfl, ow_add]

/-! ## The cell of `erfc x` -/

private theorem w55 : wordAbs 0x3c80000000000000 = 1 / 2 ^ 55 := by unfold wordAbs; norm_num
private theorem w716' : wordAbs 0x3fdc000000000000 = 7 / 16 := by unfold wordAbs; norm_num
private theorem w2725 : wordAbs 0x403b400000000000 = 109 / 4 := by unfold wordAbs; norm_num

theorem erfc_eq_one_sub (v : ℝ) : erfc v = 1 - erf v := rfl

/-- **Above `7/16`** the path decides the cell of `erfc x` (on the axiom `erfc_tmd`). -/
theorem eacW_up {x : Binary64} (hx : Fin64 x) (hu : eacUp (ExecFloat.Binary.toNatBits x)) :
    (eacW (ExecFloat.Binary.toNatBits x)).toNat < 2 ^ 63 ∧
      g54 (eacW (ExecFloat.Binary.toNatBits x)).toNat < erfc (val x) ∧
      erfc (val x) < g54 ((eacW (ExecFloat.Binary.toNatBits x)).toNat + 1) := by
  have hu' := hu
  unfold eacUp at hu'
  have hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
  have hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hpos
  have hv0 : 0 ≤ val x := (val_word_sign x hx).1 hpos
  have hlo : 7 / 16 ≤ |val x| := by
    have := word_ge hx (c := 0x3fdc000000000000) (by norm_num) (by rw [hA]; omega)
    rwa [w716'] at this
  have hhi : |val x| < 109 / 4 := by
    have := (word_cmp hx (c := 0x403b400000000000) (by norm_num)).1 (by rw [hA]; exact hu'.2)
    rwa [w2725] at this
  rw [abs_of_nonneg hv0] at hlo hhi
  have ht : ∀ k, erfc (val x) / 2 ^ 116 < |g54 k - erfc (val x)| :=
    TMD.erfc_tmd x hx (by rw [abs_of_nonneg hv0]; linarith only [hlo]) (by linarith only [hv0])
      (by linarith only [hhi])
  have hne := ecuW_ne hx hu'.1 hu'.2 ht
  obtain ⟨a, b, c⟩ := ecuW_spec hx hu'.1 hu'.2 hne
  unfold eacW
  rw [ite_eq_left hu, ow_toNat (by omega)]
  exact ⟨a, b, c⟩

/-- **Below `7/16`** the path decides the cell of `erfc x` (on the axiom `erf_tmd`). -/
theorem eacW_low {x : Binary64} (hx : Fin64 x)
    (hlo : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c80000000000000)
    (hd : EacDom (ExecFloat.Binary.toNatBits x)) (hu : ¬ eacUp (ExecFloat.Binary.toNatBits x)) :
    (eacW (ExecFloat.Binary.toNatBits x)).toNat < 2 ^ 63 ∧
      g54 (eacW (ExecFloat.Binary.toNatBits x)).toNat < erfc (val x) ∧
      erfc (val x) < g54 ((eacW (ExecFloat.Binary.toNatBits x)).toNat + 1) := by
  have hb := dom_big hd hu
  have hX : 1 / 2 ^ 55 ≤ |val x| := by
    have := word_ge hx (c := 0x3c80000000000000) (by norm_num) hlo
    rwa [w55] at this
  have h0 : val x ≠ 0 := by intro h; rw [h, abs_zero] at hX; norm_num at hX
  obtain ⟨n2, n63, c1, c2⟩ := Mathri.Erf.ea_cell hx h0 hb
  generalize hn : eaN Mathri.Erf.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x) = n at n2 n63 c1 c2
  have he := erf_gt56 hX
  have hn0 : ow n ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [ow_toNat (by omega)] at this
    simp at this; omega
  have hW := toNatBits_lt64 x
  unfold eacW
  rw [ite_eq_right hu, hn, ite_eq_right hn0]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have hv0 : 0 ≤ val x := (val_word_sign x hx).1 hs
    have hw : ExecFloat.Binary.toNatBits x < 0x3fdc000000000000 := by
      unfold EacDom at hd; unfold eacUp at hu; omega
    have hx7 : |val x| < 7 / 16 := by
      have := (word_cmp hx (c := 0x3fdc000000000000) (by norm_num)).1 (by omega)
      rwa [w716'] at this
    have he2 : erf |val x| < 1 / 2 := lt_of_le_of_lt
      ((strictMono_erf.monotone hx7.le).trans erf_716) (by norm_num)
    obtain ⟨hn53, hK1, hK2, hK3⟩ := cell_K c1 c2 he (by linarith only [he2])
    have hK := hK3 he2
    have hw' := ecLowW_ow (N := n) hW n63 (by omega)
      (by simp only [show ¬ 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x by omega, ↓reduceIte]; omega)
    have hL := ecLow_spec false (by omega) c1 c2 (by simpa using he2)
    simp only [Bool.false_eq_true, ↓reduceIte] at hL
    rw [hw', decide_eq_false (by omega), ow_toNat (by omega)]
    rw [erfc_eq_one_sub, ← abs_of_nonneg hv0]
    exact hL
  · have hv0 : val x < 0 := lt_of_le_of_ne ((val_word_sign x hx).2.1 (by omega)) h0
    have he1 : erf |val x| < 1 := erf_lt_one _
    obtain ⟨hn53, hK1, hK2, -⟩ := cell_K c1 c2 he he1
    have hw' := ecLowW_ow (N := n) hW n63 (by omega)
      (by simp only [show 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x by omega, ↓reduceIte]; omega)
    have hL := ecLow_spec true (by omega) c1 c2 (by simpa using he1)
    simp only [↓reduceIte] at hL
    rw [hw', decide_eq_true (by omega), ow_toNat (by omega)]
    have e : erfc (val x) = 1 + erf |val x| := by
      rw [erfc_eq_one_sub, abs_of_neg hv0, erf_neg]; ring
    rw [e]
    exact hL

/-- **The cell of `erfc x`**, decided by the path (on the axioms). -/
theorem eac_cell {x : Binary64} (hx : Fin64 x)
    (hlo : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c80000000000000)
    (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    (eacW (ExecFloat.Binary.toNatBits x)).toNat < 2 ^ 63 ∧
      g54 (eacW (ExecFloat.Binary.toNatBits x)).toNat < erfc (val x) ∧
      erfc (val x) < g54 ((eacW (ExecFloat.Binary.toNatBits x)).toNat + 1) := by
  by_cases hu : eacUp (ExecFloat.Binary.toNatBits x)
  · exact eacW_up hx hu
  · exact eacW_low hx hlo hd hu

/-- The path does not fail (on the axioms). -/
theorem eac_ne {x : Binary64} (hx : Fin64 x)
    (hlo : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c80000000000000)
    (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    eacW (ExecFloat.Binary.toNatBits x) ≠ 0xffffffffffffffff#64 := by
  intro h
  have := (eac_cell hx hlo hd).1
  rw [h] at this
  exact absurd this (by decide)

/-- **The accurate path** returns `erfc x` rounded in the mode `m`, a word without sign bit (on the
axioms). -/
theorem eac_round (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hlo : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c80000000000000)
    (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    Fin64 (eacAccR m x) ∧ val (eacAccR m x) = Model.roundAt fmt (erfc (val x)) m ∧
      ExecFloat.Binary.toNatBits (eacAccR m x) < 2 ^ 63 := by
  obtain ⟨a, b, c⟩ := eac_cell hx hlo hd
  have hne := eac_ne hx hlo hd
  unfold eacAccR
  rw [eacBody_evalM m _ hx hd]
  unfold eacAccM
  rw [sp64_bits, ite_eq_right hne]
  have e : eacW (ExecFloat.Binary.toNatBits x) = ow (eacW (ExecFloat.Binary.toNatBits x)).toNat :=
    BitVec.eq_of_toNat_eq (by rw [ow_toNat (BitVec.isLt _)])
  rw [e]
  exact eaOut_round0 m a b c

end Mathri.Erfc
