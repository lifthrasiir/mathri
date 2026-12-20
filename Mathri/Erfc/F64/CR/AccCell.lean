/-
The cells of the accurate path of the binary64 `erfc_cr` above `7/16` (`Mathri.Erfc.ecQ`), on the
word `w` of `x`, `7/16 ≤ x < 28`:

* `ec_word`: `x = M'·2^-54` (`M' = Mathri.Erfc.ecM w < 2^59`) and `x = 2^(E-1023)·(j/16 + Zt/2^68)`
  for the cell `e` of index `ecI w`, `E = e.E`, `j = e.j`;
* `XACell.ok_spec`: a checked cell's `Σ A_k·v^k` is within `32` of `erfcx(x)·2^S`;
* `ecQ_spec`: `Q` is within `34` of `erfcx(x)·2^S`, and `2^125 ≤ Q < 2^127`.
-/
module

public import Mathri.Erfc.F64.CR.Acc
public import Mathri.F64.Ops
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Erfc

open Mathri.Real Mathri.Erf Mathri.F64 FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

private theorem pv_div (as : List ℤ) (S : ℕ) (v : ℝ) :
    pv (as.map fun a : ℤ => (a : ℚ) / 2 ^ S) v = pvZ as v / 2 ^ S := by
  induction as with
  | nil => simp [pvZ]
  | cons a as ih =>
      rw [List.map_cons, pv_cons, ih, pvZ_cons]; push_cast; ring

/-- **A checked cell**: `Σ A_k·v^k` is within `32` of `erfcx(2^(E-1023)·(j/16 + v))·2^S`. -/
theorem XACell.ok_spec {e : XACell} (hok : e.ok = true) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 16) :
    |pvZ e.A v - erfcx ((e.b : ℝ) * (e.j / 16 + v)) * 2 ^ e.S| ≤ 32 := by
  simp only [XACell.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hN, hj⟩, hE⟩, -⟩, -⟩ := hok
  have hb0 : (0 : ℚ) < e.b := by unfold XACell.b; positivity
  have hb0' : (0 : ℝ) < e.b := by exact_mod_cast hb0
  have hcr : 0 < e.c - e.r := by
    unfold XACell.c XACell.r
    have : (16 : ℚ) ≤ e.j := by exact_mod_cast hj
    rw [← sub_pos]; ring_nf; nlinarith only [this, hb0]
  set h : ℝ := (e.b : ℝ) * (v - 1 / 32)
  have hh : |h| ≤ (e.r : ℝ) := by
    have : |v - 1 / 32| ≤ 1 / 32 := by rw [abs_le]; constructor <;> linarith only [hv0, hv1]
    unfold XACell.r; push_cast
    rw [abs_mul, abs_of_pos hb0']
    nlinarith only [this, hb0']
  have hc := abs_sub_erfcx_le_chk hcr hN Nat.one_pos hh (P := e.P) (n := e.n) (k := e.n)
  have hP : pv e.P h = pvZ e.A v / 2 ^ e.S := by
    unfold XACell.P
    rw [pv_pdil, pv_pshift, pv_div]
    congr 2
    push_cast
    field_simp
    ring
  have hx : (e.c : ℝ) + h = (e.b : ℝ) * (e.j / 16 + v) := by
    unfold XACell.c; push_cast; ring
  rw [hP, hx] at hc
  have hE' : ((e.chk : ℚ) : ℝ) ≤ 32 / 2 ^ e.S := by
    have := (Rat.cast_le (K := ℝ)).2 hE
    push_cast at this; exact this
  have h' := hc.trans hE'
  have e2 : pvZ e.A v - erfcx ((e.b : ℝ) * (e.j / 16 + v)) * 2 ^ e.S =
      (pvZ e.A v / 2 ^ e.S - erfcx ((e.b : ℝ) * (e.j / 16 + v))) * 2 ^ e.S := by
    field_simp
  rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e.S)]
  calc _ ≤ 32 / 2 ^ e.S * 2 ^ e.S := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = 32 := by field_simp

/-! ## The word -/

set_option maxRecDepth 4000 in
/-- The fields of the word of `7/16 ≤ x < 28` against the cell `e` at `ecI w`. -/
theorem ec_word_nat {cells : List XACell} (hL : XALayout cells = true) {w : ℕ}
    (h1 : 0x3fdc000000000000 ≤ w) (h2 : w < 0x403c000000000000) :
    ecI w < 96 ∧ (cells.getD (ecI w) XACell.dflt).E = ecE w ∧
      (cells.getD (ecI w) XACell.dflt).j = (2 ^ 52 + w % 2 ^ 52) / 2 ^ 48 ∧
      1021 ≤ ecE w ∧ ecE w ≤ 1027 ∧ ecZ w < 2 ^ 64 ∧
      (2 ^ 52 + w % 2 ^ 52) = (cells.getD (ecI w) XACell.dflt).j * 2 ^ 48 + w % 2 ^ 48 ∧
      (cells.getD (ecI w) XACell.dflt).A.length = 25 := by
  unfold XALayout at hL
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hL
  have hi : ecI w < 96 := by unfold ecI; omega
  obtain ⟨⟨⟨hl1, hl0⟩, hl2⟩, hl3⟩ := hL.2 _ hi
  unfold ecI at hl1 hl0 hl2 hl3 hi
  unfold ecE ecZ
  unfold ecI
  refine ⟨hi, ?_, ?_, by omega, by omega, ?_, ?_, hl3⟩
  all_goals omega

/-- **The word of `7/16 ≤ x < 28`.** -/
theorem ec_word {cells : List XACell} (hL : XALayout cells = true) {x : Binary64} (fx : Fin64 x)
    (h1 : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x403c000000000000) :
    val x = (ecM (ExecFloat.Binary.toNatBits x) : ℝ) / 2 ^ 54 ∧
      ecM (ExecFloat.Binary.toNatBits x) < 2 ^ 59 ∧
      val x = ((cells.getD (ecI (ExecFloat.Binary.toNatBits x)) XACell.dflt).b : ℝ) *
        ((cells.getD (ecI (ExecFloat.Binary.toNatBits x)) XACell.dflt).j / 16 +
          (ecZ (ExecFloat.Binary.toNatBits x) : ℝ) / 2 ^ 68) := by
  set w := ExecFloat.Binary.toNatBits x
  obtain ⟨hi, hE, hj, hE1, hE2, hz, hM, -⟩ := ec_word_nat hL h1 h2
  have hv := val_of_word x fx (by unfold ecE at hE1; omega)
  rw [show w / 2 ^ 63 = 0 by omega] at hv
  simp only [show (0 : ℕ) ≠ 1 by norm_num, ↓reduceIte, one_mul] at hv
  have he : w / 2 ^ 52 % 2048 = ecE w := rfl
  rw [he] at hv
  have hm53 : 2 ^ 52 + w % 2 ^ 52 < 2 ^ 53 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hv]; unfold ecM
    push_cast
    rw [show ((ecE w : ℤ) - 1075) = ((ecE w - 1021 : ℕ) : ℤ) - 54 by push_cast [Nat.cast_sub hE1]; ring,
      zpow_sub₀ (by norm_num), zpow_natCast]
    ring
  · unfold ecM
    calc _ < 2 ^ 53 * 2 ^ 6 :=
          Nat.mul_lt_mul_of_lt_of_le hm53 (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      _ = 2 ^ 59 := by norm_num
  · rw [hv]
    set e := cells.getD (ecI w) XACell.dflt
    have hb : (e.b : ℝ) = 2 ^ ((ecE w : ℤ) - 1023) := by
      unfold XACell.b; rw [hE]; push_cast
      rw [zpow_sub₀ (by norm_num)]; simp
    have hMr : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) = (e.j : ℝ) * 2 ^ 48 + ((w % 2 ^ 48 : ℕ) : ℝ) := by
      rw [hM]; push_cast; ring
    have hZ : (ecZ w : ℝ) = ((w % 2 ^ 48 : ℕ) : ℝ) * 2 ^ 16 := by unfold ecZ; push_cast; ring
    rw [hb, hMr, hZ, show ((ecE w : ℤ) - 1075) = ((ecE w : ℤ) - 1023) - 52 by ring,
      zpow_sub₀ (by norm_num)]
    field_simp
    ring

/-! ## `Q` -/

/-- Horner's scheme from below: `hS ≥ a - hB/16 - 1`. -/
private theorem hS_lo {Zt : ℕ} (hZ : Zt < 2 ^ 64) (a a' : ℤ) (as : List ℤ) :
    (a : ℝ) - (hB (a' :: as) : ℝ) / 16 - 1 ≤ (hS Zt (a :: a' :: as) : ℝ) := by
  have hb := hS_le hZ (a' :: as)
  simp only [hS]
  set H := hS Zt (a' :: as)
  have f1 : (Zt : ℤ) * H < ((Zt : ℤ) * H / 2 ^ 68 + 1) * 2 ^ 68 :=
    Int.lt_ediv_add_one_mul_self _ (by norm_num)
  have g1 : (Zt : ℝ) * H < (((Zt : ℤ) * H / 2 ^ 68 : ℤ) + 1) * 2 ^ 68 := by exact_mod_cast f1
  have hH : -(hB (a' :: as) : ℝ) ≤ H := by
    have := neg_abs_le (H : ℝ); have h' : |(H : ℝ)| ≤ hB (a' :: as) := by exact_mod_cast hb
    linarith only [this, h']
  have hZr : (Zt : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hZ.le
  have hZ0 : (0 : ℝ) ≤ Zt := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ hB (a' :: as) := Nat.cast_nonneg _
  have : -(2 ^ 64 * (hB (a' :: as) : ℝ)) ≤ (Zt : ℝ) * H := by nlinarith only [hH, hZr, hZ0, hB0]
  push_cast
  linarith only [this, g1]

/-- **`Q` against `erfcx(x)·2^S`**, and its range. -/
theorem ecQ_spec {cells : List XACell} (hC : XACellsOK cells) {x : Binary64} (fx : Fin64 x)
    (h1 : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x403c000000000000) :
    |(ecQ cells (ExecFloat.Binary.toNatBits x) : ℝ) -
        erfcx (val x) * 2 ^ ecS (ExecFloat.Binary.toNatBits x)| ≤ 34 ∧
      2 ^ 125 ≤ ecQ cells (ExecFloat.Binary.toNatBits x) ∧
      ecQ cells (ExecFloat.Binary.toNatBits x) < 2 ^ 127 := by
  set w := ExecFloat.Binary.toNatBits x
  obtain ⟨hi, hE, -, -, -, hz, -, hlen⟩ := ec_word_nat hC.1 h1 h2
  obtain ⟨-, -, hx⟩ := ec_word hC.1 fx h1 h2
  set e := cells.getD (ecI w) XACell.dflt
  have hok := hC.2 _ hi
  have hok' := hok
  simp only [XACell.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨-, hH⟩, hlo⟩ := hok'
  have hSc : ecS w = e.S := by unfold ecS XACell.S; rw [hE]
  set Zt := ecZ w
  have hv0 : (0 : ℝ) ≤ (Zt : ℝ) / 2 ^ 68 := by positivity
  have hv1 : (Zt : ℝ) / 2 ^ 68 ≤ 1 / 16 := by
    rw [div_le_iff₀ (by norm_num)]
    have : (Zt : ℝ) < 2 ^ 64 := by exact_mod_cast hz
    linarith only [this]
  have hc := XACell.ok_spec hok hv0 hv1
  rw [← hx] at hc
  have hh := hS_err hz e.A
  obtain ⟨a, a', as, hA⟩ : ∃ a a' as, e.A = a :: a' :: as := by
    match h : e.A, hlen with
    | a :: a' :: as, _ => exact ⟨a, a', as, rfl⟩
  rw [hA] at hlo hH hh
  simp only [List.tail_cons, List.headD_cons] at hlo
  generalize hBd : ((hB (a' :: as) : ℕ) : ℤ) / 16 = B at hlo
  have hlo' : (2 : ℝ) ^ 125 + (B : ℝ) + 2 ≤ (a : ℝ) := by
    have h' := (Int.cast_le (R := ℝ)).2 hlo
    push_cast at h'; linarith only [h']
  have h16 : (hB (a' :: as) : ℝ) / 16 ≤ (B : ℝ) + 1 := by
    have : ((hB (a' :: as) : ℕ) : ℤ) < 16 * B + 16 := by omega
    have : (((hB (a' :: as) : ℕ) : ℤ) : ℝ) < 16 * (B : ℝ) + 16 := by exact_mod_cast this
    push_cast at this
    linarith only [this]
  have hl := hS_lo hz a a' as
  have hS0 : (2 : ℝ) ^ 125 ≤ (hS Zt (a :: a' :: as) : ℝ) := by linarith only [hl, hlo', h16]
  have hS0' : 0 ≤ hS Zt (a :: a' :: as) := by
    have : (0 : ℝ) ≤ (hS Zt (a :: a' :: as) : ℝ) := le_trans (by positivity) hS0
    exact_mod_cast this
  have hQ : (ecQ cells w : ℤ) = hS Zt (a :: a' :: as) := by
    unfold ecQ
    rw [show (cells.getD (ecI w) XACell.dflt).A = a :: a' :: as from hA, eaHor_eq hz _ hH]
    exact hS_mod hz hH hS0'
  have hQ' : (ecQ cells w : ℝ) = (hS Zt (a :: a' :: as) : ℝ) := by exact_mod_cast hQ
  have hup : hS Zt (a :: a' :: as) < 2 ^ 127 := by
    have hb := hS_le hz (a :: a' :: as)
    have hb' : hB (a :: a' :: as) < 2 ^ 127 := by
      simp only [horOK, Bool.and_eq_true, decide_eq_true_eq] at hH; exact hH.1
    have := le_abs_self (hS Zt (a :: a' :: as))
    have : (hB (a :: a' :: as) : ℤ) < 2 ^ 127 := by exact_mod_cast hb'
    omega
  rw [hA] at hc
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ', hSc]
    calc _ = |((hS Zt (a :: a' :: as) : ℝ) - pvZ (a :: a' :: as) ((Zt : ℝ) / 2 ^ 68)) +
          (pvZ (a :: a' :: as) ((Zt : ℝ) / 2 ^ 68) - erfcx (val x) * 2 ^ e.S)| := by ring_nf
      _ ≤ 16 / 15 + 32 := (abs_add_le _ _).trans (add_le_add hh hc)
      _ ≤ 34 := by norm_num
  · have : ((2 ^ 125 : ℕ) : ℝ) ≤ (ecQ cells w : ℝ) := by rw [hQ']; exact_mod_cast hS0
    exact_mod_cast this
  · have : (ecQ cells w : ℤ) < 2 ^ 127 := by rw [hQ]; exact hup
    exact_mod_cast this

end Mathri.Erfc
