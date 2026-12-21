/-
The small path of the binary64 `erfc_cr`, `2^-30 ≤ |x|`, `-95/16 < x < 7/16`: erf's kernel `s + l`
(`Mathri.Erf.e64KerM`), `H = 1 - s`, `L = ((1 - H) - s) - l`, and Ziv's test with the bound
`e = |x|·Kc` (`|x| < 1/16`) or `zEc[i]` (the cell `i`): erf_cr's bounds plus the rounding of `l`
once more (`csZivOK`). When the test's two ends agree, `H + (L - e)` is `erfc x` rounded in the
mode (`cs_round`).
-/
module

public import Mathri.Erfc.F64.Fn
public import Mathri.Erfc.F64.CR.SmallData
public import Mathri.Erf.F64.CR.Fn
public import Mathri.Erf.F64.CR.Ziv
import Mathri.Erf.F64.CR.FastCert
import Mathri.Erf.F64.CR.Spec
import Mathri.Erf.F64.Kernel
import Mathri.Erf.F64.Tiny
public import Mathri.Erfc.F64.Small
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Erf (dq isFinW e64KerM e64KerET e64KerL e64Idx e64Idx_toNat ecrE zivLb zivUb ziv_spec
  zivCellOK zivSmallOK wTiny64 wSmall64 wBig64 smE e64CellET)
open Mathri.Erf.F64.Data (words)
open Mathri.Erfc.F64.CR.SmallData (zEc Kc)

set_option exponentiation.threshold 2000

/-- The checks of the small path's bounds against erf_cr's (`Mathri.Erf.zivCellOK`,
`Mathri.Erf.zivSmallOK`): `2^-63` and `2^-59·|x|` more for the second rounding of `l`. -/
def csZivOK : Bool :=
  decide (zEc.length = 128) && (List.range' 1 94).all (fun i =>
    isFinW (zEc.getD i 0).toNat && decide (0 ≤ dq (zEc.getD i 0).toNat) &&
      decide (dq (zEc.getD i 0).toNat ≤ 1) && decide (dq (zEc.getD i 0).toNat ≤ 1 / 2 ^ 60) &&
      decide (dq (Erf.F64.CR.FastData.zE.getD i 0).toNat * (1 - 1 / 2 ^ 52) + 1 / 2 ^ 63 +
          1 / 2 ^ 97 ≤
        dq (zEc.getD i 0).toNat * (1 - 1 / 2 ^ 52))) &&
    isFinW Kc && decide (0 ≤ dq Kc) && decide (dq Kc ≤ 1) && decide (dq Kc ≤ 1 / 2 ^ 56) &&
    decide (dq Erf.F64.CR.FastData.Ks * (1 - 1 / 2 ^ 52) ^ 2 + 1 / 2 ^ 59 + 1 / 2 ^ 66 ≤
      dq Kc * (1 - 1 / 2 ^ 52) ^ 2)

set_option maxRecDepth 100000 in
theorem cs_ok : csZivOK = true := by decide +kernel

/-- The small path's bound `e`. -/
noncomputable def csE (m : Mode) (x : Binary64) : Binary64 := ecrE zEc Kc m x

theorem fin_dq' {w : ℕ} (h : isFinW w = true) : Fin64 (f64w w) ∧ val (f64w w) = dq w :=
  of_decodes (Mathri.Erf.decodes_dq h)

theorem x_lt_six' {x : Binary64} (hx : Fin64 x)
    (hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) : |val x| < 6 := by
  have := (word_cmp hx (c := wBig64) (by unfold wBig64; norm_num)).1 hb
  have e : wordAbs wBig64 = 95 / 16 := by unfold wordAbs wBig64; norm_num
  rw [e] at this
  linarith only [this]

/-- **The bound `e`** is past the kernel's error, the second rounding of `l` and the test's, and
at most `2^-59` (`csE_spec`, and the width of the `_in` test). -/
theorem csE_spec_le (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64)
    (hT0 : 0 ≤ e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x|) :
    Fin64 (csE m x) ∧ 0 ≤ val (csE m x) ∧
      e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| +
        2 * (e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| / 2 ^ 52) + 1 / 2 ^ 98 ≤
        val (csE m x) * (1 - 1 / 2 ^ 52) ∧
      val (csE m x) ≤ 2 ^ 1000 ∧ val (csE m x) ≤ 1 / 2 ^ 59 := by
  have hcs := cs_ok
  unfold csZivOK at hcs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
  obtain ⟨⟨⟨⟨⟨⟨hlen, hcells⟩, hKf⟩, hK0⟩, hK1⟩, hK2⟩, hKK⟩ := hcs
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hAd
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = A := word64_abs_toNat x
  unfold csE ecrE e64KerET e64KerL
  unfold e64KerET at hT0
  rw [hax]
  by_cases hs : A < wSmall64
  · rw [ite_eq_left hs] at hT0
    simp only [hs, ↓reduceIte]
    have hok := Erf.F64.CR.FastCert.small_ok
    unfold zivSmallOK at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨-, hKs⟩ := hok
    obtain ⟨fK, vK⟩ := fin_dq' hKf
    have ha : (ExecFloat.Binary.ofNatBits A : Binary64) = ExecFloat.Binary.abs x := by
      rw [abs_eq_word]
    rw [ha]
    have fa := abs_fin hx
    have va := val_abs hx
    have hX : (2 : ℝ) ^ (-30 : ℤ) ≤ |val x| := by
      have := word_ge hx (c := wTiny64) (by unfold wTiny64; norm_num) h1
      have e : wordAbs wTiny64 = 2 ^ (-30 : ℤ) := by unfold wordAbs wTiny64; norm_num
      rwa [e] at this
    have hX6 : |val x| ≤ 6 := (x_lt_six' hx h2).le
    have hb : |val (ExecFloat.Binary.abs x) * val (f64w Kc)| ≤ 2 ^ (1023 : ℤ) := by
      rw [va, vK, abs_mul, abs_abs]
      have : |((dq Kc : ℚ) : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor
        · have : (0 : ℝ) ≤ (dq Kc : ℝ) := by exact_mod_cast hK0
          linarith only [this]
        · exact_mod_cast hK1
      calc |val x| * |((dq Kc : ℚ) : ℝ)| ≤ 6 * 1 :=
            mul_le_mul hX6 this (abs_nonneg _) (by norm_num)
        _ ≤ 2 ^ (1023 : ℤ) := by norm_num
    obtain ⟨fe, ee⟩ := mulM_err m fa fK hb
    rw [va, vK] at ee
    set S := ((smE Erf.F64.Data.smallS Erf.F64.Data.smallN Erf.F64.Data.smallP
      Erf.F64.Data.smallM : ℚ) : ℝ)
    have hKr : (S + 1 / 2 ^ 59 + 1 / 2 ^ 66) + 1 / 2 ^ 59 + 1 / 2 ^ 1000 ≤
        ((dq Kc : ℚ) : ℝ) * (1 - 1 / 2 ^ 52) ^ 2 := by
      have h' : ((smE Erf.F64.Data.smallS Erf.F64.Data.smallN Erf.F64.Data.smallP
          Erf.F64.Data.smallM + 1 / 2 ^ 59 + 1 / 2 ^ 1000 : ℚ) : ℝ) ≤
          ((dq Erf.F64.CR.FastData.Ks * (1 - 1 / 2 ^ 52) ^ 2 : ℚ) : ℝ) := by
        exact_mod_cast hKs
      have h'' : ((dq Erf.F64.CR.FastData.Ks * (1 - 1 / 2 ^ 52) ^ 2 + 1 / 2 ^ 59 + 1 / 2 ^ 66 : ℚ) :
          ℝ) ≤
          ((dq Kc * (1 - 1 / 2 ^ 52) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hKK
      push_cast at h' h''
      linarith only [h', h'']
    have hXS : 0 ≤ |val x| * (S + 1 / 2 ^ 59 + 1 / 2 ^ 66) := by
      have : |val x| * (S + 1 / 2 ^ 59 + 1 / 2 ^ 66) =
          |val x| * S + |val x| * (1 / 2 ^ 59 + 1 / 2 ^ 66) := by
        ring
      rw [this]; exact add_nonneg hT0 (mul_nonneg (abs_nonneg _) (by norm_num))
    obtain ⟨r1, r2, r3⟩ := Erf.e_small hX hX6 (by exact_mod_cast hK0) (by exact_mod_cast hK1) hXS
      hKr ee
    refine ⟨fe, r1, ?_, r3, ?_⟩
    swap
    · have hxs : |val x| < 1 / 16 := by
        have := (word_cmp hx (c := wSmall64) (by unfold wSmall64; norm_num)).1 hs
        have e : wordAbs wSmall64 = 1 / 16 := by unfold wordAbs wSmall64; norm_num
        rwa [e] at this
      have hK : ((dq Kc : ℚ) : ℝ) ≤ 1 / 2 ^ 56 := by
        rw [← show ((1 / 2 ^ 56 : ℚ) : ℝ) = 1 / 2 ^ 56 by norm_num]; exact Rat.cast_le.2 hK2
      have hK0' : (0 : ℝ) ≤ ((dq Kc : ℚ) : ℝ) := by exact_mod_cast hK0
      have hm : |val x| * ((dq Kc : ℚ) : ℝ) ≤ 1 / 16 * (1 / 2 ^ 56) :=
        mul_le_mul hxs.le hK (by exact_mod_cast hK0) (by norm_num)
      have hu0 : u = 1 / 2 ^ 53 := by unfold u; norm_num
      have hη0 : η = 1 / 2 ^ 1075 := by unfold η; norm_num
      have hv0 := (abs_le.1 ee).2
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) hK0')] at hv0
      have hv : val (mul64M m (ExecFloat.Binary.abs x) (f64w Kc)) ≤ 1 / 2 ^ 59 := by
        change val ((ExecFloat.Binary.abs x).mul (f64w Kc) m) ≤ _
        rw [hu0, hη0] at hv0
        linarith only [hv0, hm]
      exact hv
    have hX96 : (1 : ℝ) / 2 ^ 98 ≤ |val x| / 2 ^ 66 := by
      have : (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 := by norm_num
      rw [this] at hX; linarith only [hX]
    have e : |val x| * (S + 1 / 2 ^ 59 + 1 / 2 ^ 66) + |val x| / 2 ^ 7 / 2 ^ 52 =
        |val x| * S + 2 * (|val x| / 2 ^ 7 / 2 ^ 52) + |val x| / 2 ^ 66 := by ring
    linarith only [r2, e, hX96]
  · simp only [hs, ↓reduceIte]
    have h16 : 0x3fb0000000000000 ≤ A := by unfold wSmall64 at hs; omega
    obtain ⟨i1, i94, -⟩ := Erf.cell_split h16 h2
    have hidx : (e64Idx (BitVec.ofNat 64 A)).toNat % zEc.length =
        (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) := by
      rw [e64Idx_toNat h16 (by unfold wBig64 at h2; omega), hlen]
      exact Nat.mod_eq_of_lt (by omega)
    have hBA : (bits64 x &&& 0x7fffffffffffffff#64) = BitVec.ofNat 64 A := by
      apply BitVec.eq_of_toNat_eq; rw [hax, BitVec.toNat_ofNat]; omega
    rw [hBA, hidx]
    set i := (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52)
    have hmem : i ∈ List.range' 1 94 := List.mem_range'_1.2 ⟨i1, by omega⟩
    have hok := Erf.F64.CR.FastCert.cells_ok
    rw [List.all_eq_true] at hok hcells
    have hz := hok i hmem
    have hc := hcells i hmem
    unfold zivCellOK at hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz hc
    obtain ⟨-, hET⟩ := hz
    obtain ⟨⟨⟨⟨hf, h0⟩, hle⟩, hle2⟩, hcc⟩ := hc
    obtain ⟨fz, vz⟩ := fin_dq' hf
    refine ⟨fz, ?_, ?_, ?_, ?_⟩
    · rw [vz]; exact_mod_cast h0
    · rw [vz]
      have a : ((e64CellET A + 1 / 2 ^ 63 + 1 / 2 ^ 1074 : ℚ) : ℝ) ≤
          ((dq (Erf.F64.CR.FastData.zE.getD i 0).toNat * (1 - 1 / 2 ^ 52) : ℚ) : ℝ) := by
        exact_mod_cast hET
      have b : ((dq (Erf.F64.CR.FastData.zE.getD i 0).toNat * (1 - 1 / 2 ^ 52) + 1 / 2 ^ 63 +
          1 / 2 ^ 97 : ℚ) : ℝ) ≤ ((dq (zEc.getD i 0).toNat * (1 - 1 / 2 ^ 52) : ℚ) : ℝ) := by
        exact_mod_cast hcc
      push_cast at a b
      have e : (2 : ℝ) * (1 / 2 ^ 11 / 2 ^ 52) = 1 / 2 ^ 63 + 1 / 2 ^ 63 := by norm_num
      have b' : ((dq (Erf.F64.CR.FastData.zE.getD i 0).toNat : ℚ) : ℝ) * (1 - 1 / 2 ^ 52) +
          1 / 2 ^ 63 + 1 / 2 ^ 97 ≤ ((dq (zEc.getD i 0).toNat : ℚ) : ℝ) * (1 - 1 / 2 ^ 52) := b
      have a' : ((e64CellET A : ℚ) : ℝ) + 1 / 2 ^ 63 + 1 / 2 ^ 1074 ≤
          ((dq (Erf.F64.CR.FastData.zE.getD i 0).toNat : ℚ) : ℝ) * (1 - 1 / 2 ^ 52) := a
      rw [e]; linarith only [a', b']
    · rw [vz]
      have : ((dq (zEc.getD i 0).toNat : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hle
      linarith only [this, show (1 : ℝ) ≤ 2 ^ 1000 by norm_num]
    · rw [vz]
      have : ((dq (zEc.getD i 0).toNat : ℚ) : ℝ) ≤ 1 / 2 ^ 60 := by
        rw [← show ((1 / 2 ^ 60 : ℚ) : ℝ) = 1 / 2 ^ 60 by norm_num]; exact Rat.cast_le.2 hle2
      linarith only [this, show (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 59 by norm_num]

/-- **The bound `e`** is past the kernel's error, the second rounding of `l` and the test's. -/
theorem csE_spec (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64)
    (hT0 : 0 ≤ e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x|) :
    Fin64 (csE m x) ∧ 0 ≤ val (csE m x) ∧
      e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| +
        2 * (e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| / 2 ^ 52) + 1 / 2 ^ 98 ≤
        val (csE m x) * (1 - 1 / 2 ^ 52) ∧
      val (csE m x) ≤ 2 ^ 1000 := by
  obtain ⟨a, b, c, d, -⟩ := csE_spec_le m hx h1 h2 hT0
  exact ⟨a, b, c, d⟩

/-- **The small path's pair** from a kernel pair `q` for `erf x` with the bounds of
`Mathri.Erf.e64KerG_specLE`: `H + L` is within `ET + 2^-100 + (2^-52·(2^-49 + Lk) + 2^-1074)` of
`erfc x`, and `|L|` is within `(2^-49 + Lk)·(1 + 2^-52) + 2^-1074`, with `ET` and `Lk` the kernel's
bounds. -/
theorem cs_pairP (m : Mode) {x : Binary64} (hx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (h2 : A < wBig64) (hx7 : val x < 7 / 16)
    {q : Binary64 × Binary64} (hq : Erf.PairOK (val x) q ∧ |val q.2| ≤ 1 / 2 ^ 11 ∧
      |val q.2| ≤ e64KerL A |val x| ∧ |val q.1 + val q.2 - erf (val x)| ≤ e64KerET A |val x|) :
    Fin64 (c64SmallP m q).1 ∧ Fin64 (c64SmallP m q).2 ∧
      |val (c64SmallP m q).1 + val (c64SmallP m q).2 - erfc (val x)| ≤
        e64KerET A |val x| + 1 / 2 ^ 100 +
          (1 / 2 ^ 52 * (1 / 2 ^ 49 + e64KerL A |val x|) +
            1 / 2 ^ 1074) ∧
      |val (c64SmallP m q).2| ≤ (1 / 2 ^ 49 + e64KerL A |val x|) *
        (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 ∧
      |val (c64SmallP m q).1| ≤ 2 ^ 1000 ∧
      0 ≤ e64KerL A |val x| ∧
      e64KerL A |val x| ≤ 1 ∧
      |val (c64SmallP m q).2| ≤ (1 / 2 ^ 49 + 1 / 2 ^ 11) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 ∧
      5352 / 10000 ≤ erfc (val x) ∧ erfc (val x) ≤ 2 := by
  obtain ⟨⟨fs, fl, es, -, -, -⟩, hl, hlL, hET⟩ := hq
  have hX6 := x_lt_six' hx (hA ▸ h2)
  have hLk : e64KerL A |val x| ≤ 1 := by
    unfold e64KerL; split_ifs
    · linarith only [hX6]
    · norm_num
  have hB : (Erf.e64B : ℝ) = 1 / 2 ^ 54 - 1 / 2 ^ 60 := by unfold Erf.e64B; push_cast; ring
  rw [hB] at es
  unfold c64SmallP
  dsimp only
  obtain ⟨s, l⟩ := q
  dsimp only at *
  have hE1 := neg_one_lt_erf (val x)
  have hE2 : erf (val x) ≤ 4648 / 10000 := (strictMono_erf.monotone hx7.le).trans erf_716_small
  have hEa : |erf (val x)| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hE1, hE2]
  have hes : |val s + val l - erf (val x)| ≤ 1 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hEa (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60)
    linarith only [es, this]
  have hs1 : -(101 / 100) ≤ val s := by
    have h1 := (abs_le.1 hes).1; have h2 := (abs_le.1 hl).2; linarith only [h1, h2, hE1]
  have hs2 : val s ≤ 1 / 2 := by
    have h1 := (abs_le.1 hes).2; have h2 := (abs_le.1 hl).1; linarith only [h1, h2, hE2]
  obtain ⟨fH, ft, hH1, hH3, eHt, htb⟩ := one_sub_spec m fs hs1 hs2
  generalize sub64M m (f64w wOne64) s = H at *
  generalize sub64M m (sub64M m (f64w wOne64) H) s = t at *
  have htl : |val t - val l| ≤ 1 / 2 ^ 49 + e64KerL A |val x| := by
    have := abs_sub (val t) (val l); linarith only [this, htb, hlL]
  obtain ⟨fL, eL⟩ := subM_err (m := m) ft fl
    (by linarith only [htl, hLk, show (2 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have hcL : sub64M m t l = ExecFloat.Binary.sub t l m := rfl
  rw [hcL]
  generalize ExecFloat.Binary.sub t l m = L at *
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hη : 2 * η = 1 / 2 ^ 1074 := by norm_num
  rw [hu, hη] at eL
  have eL' : |val L - (val t - val l)| ≤
      1 / 2 ^ 52 * (1 / 2 ^ 49 + e64KerL A |val x|) + 1 / 2 ^ 1074 := by
    have := mul_le_mul_of_nonneg_left htl (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [eL, this]
  refine ⟨fH, fL, ?_, ?_, ?_, (abs_nonneg _).trans hlL, hLk, ?_, ?_, ?_⟩
  · unfold erfc
    have e : val H + val L - (1 - erf (val x)) = -(val s + val l - erf (val x)) +
        ((val H + val t - (1 - val s)) + (val L - (val t - val l))) := by ring
    rw [e]
    have a1 := abs_add_le (-(val s + val l - erf (val x)))
      ((val H + val t - (1 - val s)) + (val L - (val t - val l)))
    have a2 := abs_add_le (val H + val t - (1 - val s)) (val L - (val t - val l))
    rw [abs_neg] at a1
    linarith only [a1, a2, hET, eHt, eL']
  · have := abs_sub_abs_le_abs_sub (val L) (val t - val l)
    linarith only [this, eL', htl]
  · rw [abs_of_pos (by linarith only [hH1])]; exact hH3.trans (by norm_num)
  · have h3 : |val t - val l| ≤ 1 / 2 ^ 49 + 1 / 2 ^ 11 := by
      have := abs_sub (val t) (val l); linarith only [this, htb, hl]
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have := abs_sub_abs_le_abs_sub (val L) (val t - val l)
    linarith only [this, eL, h3, h4]
  · unfold erfc; linarith only [hE2]
  · unfold erfc; linarith only [hE1]

/-- **The small path's test** on a kernel pair `q` for `erf x` with the bounds of
`Mathri.Erf.e64KerG_specLE`: when its two ends agree, `H + (L - e)` is `erfc x` rounded. -/
theorem cs_roundP (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) (hx7 : val x < 7 / 16)
    {q : Binary64 × Binary64} (hq : Erf.PairOK (val x) q ∧ |val q.2| ≤ 1 / 2 ^ 11 ∧
      |val q.2| ≤ e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| ∧
      |val q.1 + val q.2 - erf (val x)| ≤
        e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x|)
    (heq : zivLb m (c64SmallP m q).1 (c64SmallP m q).2 (csE m x) =
      zivUb m (c64SmallP m q).1 (c64SmallP m q).2 (csE m x)) :
    Fin64 (zivLb m (c64SmallP m q).1 (c64SmallP m q).2 (csE m x)) ∧
      val (zivLb m (c64SmallP m q).1 (c64SmallP m q).2 (csE m x)) =
        Model.roundAt fmt (erfc (val x)) m := by
  obtain ⟨fe, he0, heb, he1000⟩ := csE_spec m hx h1 h2 ((abs_nonneg _).trans hq.2.2.2)
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hA
  obtain ⟨fH, fL, hT, hLb, hHb, hL0, hLk, -, -, -⟩ := cs_pairP m hx hA.symm h2 hx7 hq
  refine ziv_spec m fH fL fe hT hLb he0 ?_ hHb ?_ he1000 heq
  · linarith only [heb, hLk, hL0]
  · linarith only [hLk, show (2 : ℝ) ≤ 2 ^ 1000 by norm_num]

/-! ## `2^-55 ≤ |x| < 2^-30` -/

/-- `2^-40`, the factor of the tiny path's bound. -/
def wKt : Nat := 0x3d70000000000000

/-- The tiny path's bound `e = |x|·2^-40`. -/
noncomputable def ctE (m : Mode) (x : Binary64) : Binary64 :=
  mul64M m (ExecFloat.Binary.abs x) (f64w wKt)

/-- **The tiny path's pair**, `|x| ≤ 2^-30`: `H + L` is within `|x|/2^50 + 2^-1074 + 2^-100`
of `erfc x`, `1/2 ≤ H ≤ 3` and `|L| ≤ 2^-49`. -/
theorem ct_pair (m : Mode) {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 2 ^ (-30 : ℤ)) :
    Fin64 (c64Tiny m x).1 ∧ Fin64 (c64Tiny m x).2 ∧
      |val (c64Tiny m x).1 + val (c64Tiny m x).2 - erfc (val x)| ≤
        |val x| / 2 ^ 50 + 1 / 2 ^ 1074 + 1 / 2 ^ 100 ∧
      1 / 2 ≤ val (c64Tiny m x).1 ∧ val (c64Tiny m x).1 ≤ 3 ∧
      |val (c64Tiny m x).2| ≤ 1 / 2 ^ 49 ∧ |erfc (val x) - 1| ≤ 1 / 2 ^ 28 := by
  obtain ⟨fc, vc⟩ := of_decodes (w := wC1H) (q := (5081767996463981 : ℚ) / 2 ^ 52)
    (by decide +kernel)
  have hk := Erf.k0_close
  have hk' : |(2 / √Real.pi : ℝ) - 5081767996463981 / 2 ^ 52| ≤ 1 / 2 ^ 52 := by
    have : |((Erf.tC : ℕ) : ℝ) / 2 ^ 63 - 5081767996463981 / 2 ^ 52| ≤ 1 / 2 ^ 53 := by
      unfold Erf.tC; norm_num [abs_le]
    have h3 := abs_sub_le (2 / √Real.pi : ℝ) (Erf.tC / 2 ^ 63) (5081767996463981 / 2 ^ 52)
    linarith only [this, h3, hk]
  push_cast at vc
  have hx1 : |val x| ≤ 1 / 2 ^ 30 := by
    rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num] at hx; exact hx
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hη : 2 * η = 1 / 2 ^ 1074 := by norm_num
  have hcb : |val (f64w wC1H)| ≤ 2 := by rw [vc]; norm_num [abs_le]
  obtain ⟨fp, ep, -⟩ := rm_mul (m := m) (B := 1 / 2 ^ 30) fc fx hcb hx1 (by norm_num)
  rw [hu, hη] at ep
  unfold c64Tiny
  dsimp only [mul64M]
  generalize ExecFloat.Binary.mul (f64w wC1H) x m = p at *
  have hlin : |erf (val x) - 2 / √Real.pi * val x| ≤ |val x| * (1 / 2 ^ 61) := by
    rcases le_or_gt 0 (val x) with h | h
    · have := Erf.erf_lin h (by rwa [abs_of_nonneg h] at hx); rwa [abs_of_nonneg h]
    · have := Erf.erf_lin (a := -val x) (by linarith only [h]) (by rwa [abs_of_neg h] at hx)
      rw [erf_neg, abs_of_neg h] at *
      rw [show erf (val x) - 2 / √Real.pi * val x = -(-erf (val x) - 2 / √Real.pi * -val x) by ring,
        abs_neg]; exact this
  have hcx : |val (f64w wC1H) * val x - 2 / √Real.pi * val x| ≤ 1 / 2 ^ 52 * |val x| := by
    rw [← sub_mul, abs_mul, vc, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hk' (abs_nonneg _)
  have hcxb : |val (f64w wC1H) * val x| ≤ 2 * |val x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcb (abs_nonneg _)
  have hpe : |val p - erf (val x)| ≤ |val x| / 2 ^ 50 + 1 / 2 ^ 1074 := by
    have e : val p - erf (val x) = (val p - val (f64w wC1H) * val x) +
        (val (f64w wC1H) * val x - 2 / √Real.pi * val x) -
        (erf (val x) - 2 / √Real.pi * val x) := by ring
    rw [e]
    have a1 := abs_sub (val p - val (f64w wC1H) * val x +
        (val (f64w wC1H) * val x - 2 / √Real.pi * val x))
      (erf (val x) - 2 / √Real.pi * val x)
    have a2 := abs_add_le (val p - val (f64w wC1H) * val x)
      (val (f64w wC1H) * val x - 2 / √Real.pi * val x)
    have hx0' := abs_nonneg (val x)
    linarith only [a1, a2, ep, hcx, hlin, hcxb, hx0']
  have hE1 := neg_one_lt_erf (val x)
  have hEa : |erf (val x)| ≤ 1 / 2 ^ 28 := by
    have := abs_sub_abs_le_abs_sub (erf (val x)) (2 / √Real.pi * val x)
    have hk2 : |2 / √Real.pi * val x| ≤ 2 * |val x| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_pos (by positivity)]; linarith only [Erf.k0_le]
    linarith only [this, hlin, hk2, hx1, abs_nonneg (val x)]
  have hpa : |val p| ≤ 1 / 2 ^ 27 := by
    have := abs_sub_abs_le_abs_sub (val p) (erf (val x)); linarith only [this, hpe, hEa, hx1]
  obtain ⟨fH, ft, hH1, hH3, eHt, htb⟩ := one_sub_spec m fp
    (by linarith only [(abs_le.1 hpa).1]) (by linarith only [(abs_le.1 hpa).2])
  refine ⟨fH, ft, ?_, hH1, hH3, htb, ?_⟩
  swap
  · unfold erfc
    rw [show 1 - erf (val x) - 1 = -erf (val x) by ring, abs_neg]
    exact hEa
  unfold erfc
  have e : val (sub64M m (f64w wOne64) p) + val (sub64M m (sub64M m (f64w wOne64)
      (sub64M m (f64w wOne64) p)) p) - (1 - erf (val x)) = (val (sub64M m (f64w wOne64) p) +
        val (sub64M m (sub64M m (f64w wOne64) (sub64M m (f64w wOne64) p)) p) - (1 - val p)) +
      -(val p - erf (val x)) := by ring
  rw [e]
  have := abs_add_le (val (sub64M m (f64w wOne64) p) +
        val (sub64M m (sub64M m (f64w wOne64) (sub64M m (f64w wOne64) p)) p) - (1 - val p))
      (-(val p - erf (val x)))
  rw [abs_neg] at this
  linarith only [this, eHt, hpe]

/-- **The tiny path's test**, `2^-55 ≤ |x| ≤ 2^-30`: when its two ends agree, `H + (L - e)` is
`erfc x` rounded. -/
theorem ct_round (m : Mode) {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 2 ^ (-30 : ℤ))
    (hx0 : (2 : ℝ) ^ (-55 : ℤ) ≤ |val x|)
    (heq : zivLb m (c64Tiny m x).1 (c64Tiny m x).2 (ctE m x) =
      zivUb m (c64Tiny m x).1 (c64Tiny m x).2 (ctE m x)) :
    Fin64 (zivLb m (c64Tiny m x).1 (c64Tiny m x).2 (ctE m x)) ∧
      val (zivLb m (c64Tiny m x).1 (c64Tiny m x).2 (ctE m x)) =
        Model.roundAt fmt (erfc (val x)) m := by
  obtain ⟨fk, vk⟩ := of_decodes (w := wKt) (q := (1 : ℚ) / 2 ^ 40) (by decide +kernel)
  push_cast at vk
  have hx1 : |val x| ≤ 1 / 2 ^ 30 := by
    rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num] at hx; exact hx
  have hx55 : 1 / 2 ^ 55 ≤ |val x| := by
    rw [show (2 : ℝ) ^ (-55 : ℤ) = 1 / 2 ^ 55 by norm_num] at hx0; exact hx0
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hη : 2 * η = 1 / 2 ^ 1074 := by norm_num
  obtain ⟨fH, ft, hT, hH1, hH3, htb, -⟩ := ct_pair m fx hx
  -- the bound `e`
  have fa := abs_fin fx
  have va := val_abs fx
  have hab : |val (ExecFloat.Binary.abs x)| ≤ 1 := by rw [va, abs_abs]; linarith only [hx1]
  have hkb : |val (f64w wKt)| ≤ 1 := by rw [vk]; norm_num [abs_le]
  obtain ⟨fe, ee, -⟩ := rm_mul (m := m) fa fk hab hkb (by norm_num)
  rw [hu, hη, va, vk, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 40)] at ee
  have hct : ctE m x = ExecFloat.Binary.mul (ExecFloat.Binary.abs x) (f64w wKt) m := rfl
  rw [← hct] at fe ee
  have hHb : |val (c64Tiny m x).1| ≤ 2 ^ 1000 := by
    rw [abs_of_pos (by linarith only [hH1])]; exact hH3.trans (by norm_num)
  have he0 : 0 ≤ val (ctE m x) := by
    have := (abs_le.1 ee).1
    have h2 : |val x| * (1 / 2 ^ 40) ≤ 1 := by linarith only [hx1]
    linarith only [this, hx55, h2]
  refine ziv_spec m fH ft fe hT htb he0 ?_ hHb (by norm_num) ?_ heq
  · have := (abs_le.1 ee).1
    have h2 : |val x| * (1 / 2 ^ 40) ≤ 1 := by linarith only [hx1]
    have h3 : val (ctE m x) * (1 / 2 ^ 52) ≤
        1 / 2 ^ 51 * (|val x| * (1 / 2 ^ 40)) + 1 / 2 ^ 1000 := by
      have := (abs_le.1 ee).2; linarith only [this, h2, abs_nonneg (val x)]
    linarith only [this, h3, hx55, h2]
  · have := (abs_le.1 ee).2
    linarith only [this, hx1, show (1 : ℝ) ≤ 2 ^ 1000 by norm_num]

/-- **The small path's test**: when its two ends agree, `H + (L - e)` is `erfc x` rounded. -/
theorem cs_round (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) (hx7 : val x < 7 / 16)
    (heq : zivLb m (c64Small m words x).1 (c64Small m words x).2 (csE m x) =
      zivUb m (c64Small m words x).1 (c64Small m words x).2 (csE m x)) :
    Fin64 (zivLb m (c64Small m words x).1 (c64Small m words x).2 (csE m x)) ∧
      val (zivLb m (c64Small m words x).1 (c64Small m words x).2 (csE m x)) =
        Model.roundAt fmt (erfc (val x)) m :=
  cs_roundP m hx h1 h2 hx7 (Erf.e64Ker_specLE m hx h1 h2) heq

end Mathri.Erfc
