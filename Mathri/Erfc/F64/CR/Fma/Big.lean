/-
The fast path of the binary64 `erfc_cr` on `7/16 ≤ x < 26.5` with FMA (`Mathri.Erfc.cfBigFM`), the
FMA variant of `Mathri.Erfc.cfBigM`, in every rounding mode: the reduction `cfRedF_spec`, the
exponential `cfExpF_spec`, the cell with `hddF` and `hornerFM`, the combination `cfCombF_spec` and
the product `cfMulF_spec`. `cfBigFM_spec` has the statement of `cfBigM_spec`.
-/
module

public import Mathri.Erfc.F64.CR.FastBig
public import Mathri.Erfc.F64.CR.Fma.Red
public import Mathri.Erfc.F64.CR.Fma.Comb
public import Mathri.Erfc.F64.CR.Fma.Mul
public import Mathri.Erfc.F64.CR.Fma.Cell
import Mathri.Erfc.F64.Big
import Mathri.Erfc.F64.Fin
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD
import Mathri.Erfc.F64.Cell
import Mathri.Erfc.F64.Sq
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Erf (dq isFinW erfTab tailM decodes_dq hi27_self zivLb zivUb ziv_spec hddF tailF)
open Mathri.Erfc.F64.CR.FastData (cells words zE)

set_option exponentiation.threshold 2000

/-- `erfcx a` as `Ph + Pl`, on the cell of `ax`, with FMA. -/
noncomputable def c64CellMF (m : Mode) (W : C64Words) (ax : BitVec 64) : Binary64 × Binary64 :=
  let i := c64Idx ax
  let z := sub64M m (f64w ax.toNat) (f64w (erfTab W.C i))
  hddF m (c64Co W 0 i) (c64Co W 1 i) (c64Co W 2 i) z
    (tailF m (c64Co W 3 i) z ((W.T.drop 4).map fun T => erfTab T i))

/-- The fast path's `(n, H, Lo)` with FMA. -/
noncomputable def cfBigFM (m : Mode) (W : C64Words) (x : Binary64) (ax : BitVec 64) :
    BitVec 64 × Binary64 × Binary64 :=
  let n := bits64 (cfShF m (cfSqF m x).1) &&& 0x7ffffffffffff#64
  let t1 := cfT1F m x
  let wl := cfWlF m t1 (cfAF m x)
  let th := f64w (erfTab W.H (c64J n))
  let tl := f64w (erfTab W.L (c64J n))
  let P := c64CellMF m W ax
  let Q := cfNorm m P.1 P.2
  let SL := cfCombF m th tl Q.1 Q.2
  (n, cfMulF m SL.1 SL.2 t1 wl)

/-- **The cell path** of the fast path on the word `A` of `|x|`, `7/16 ≤ |x| < 27.25`: the cell
`e`, its bound `ET` and its Ziv word. -/
theorem cfCellF_spec (m : Mode) {x : Binary64} (hx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (h1 : 0x3fdc000000000000 ≤ A)
    (h2 : A < 0x403b400000000000) :
    let e := cells.getD (A / 2 ^ 48 - 0x3fdc) ⟨0, 0, [], 0, 0, 0, 0, 0⟩
    let P := c64CellMF m words (BitVec.ofNat 64 A)
    Fin64 P.1 ∧ Fin64 P.2 ∧ |val P.1 + val P.2 - erfcx (|val x|)| ≤ e.ET ∧
      (e.lo : ℝ) ≤ erfcx (|val x|) ∧ |val P.2| ≤ val P.1 / 512 ∧ 1 / 2 ^ 8 ≤ val P.1 ∧
      val P.1 ≤ 1 ∧ val P.1 + val P.2 ≤ 1 ∧
      cfZivOK e (erfTab zE (c64Idx (BitVec.ofNat 64 A))) =
        true := by
  intro e P
  obtain ⟨hk, hg, hzR, hz0⟩ := xcell_split h1 h2
  have hidx : c64Idx (BitVec.ofNat 64 A) = BitVec.ofNat 32 (A / 2 ^ 48 - 0x3fdc) := by
    apply BitVec.eq_of_toNat_eq
    rw [c64Idx_toNat h1 (by omega), BitVec.toNat_ofNat]; omega
  set k := A / 2 ^ 48 - 0x3fdc with hkd
  have hed : cells.getD k ⟨0, 0, [], 0, 0, 0, 0, 0⟩ = e := rfl
  clear_value e
  have hmem : k ∈ List.range 96 := List.mem_range.2 hk
  have hok : e.okF = true := hed ▸ List.all_eq_true.1 F64.CR.FastCert.cells_ok _ hmem
  have hp : e.tay = true := hed ▸ F64.CR.FastCert.tays k hk
  have hz := List.all_eq_true.1 F64.CR.FastCert.ziv _ hmem
  rw [show cells.getD k ⟨0, 0, [], 0, 0, 0, 0, 0⟩ = e from hed] at hz
  have hlay := List.all_eq_true.1 F64.CR.FastCert.layout _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlay
  rw [show cells.getD k ⟨0, 0, [], 0, 0, 0, 0, 0⟩ = e from hed] at hlay
  obtain ⟨⟨hcq, hRq⟩, hlen⟩ := hlay
  have htab := List.all_eq_true.1 F64.CR.FastCert.tables _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htab
  rw [show cells.getD k ⟨0, 0, [], 0, 0, 0, 0, 0⟩ = e from hed] at htab
  obtain ⟨⟨htw, hTl⟩, hC⟩ := htab
  have htw' : ∀ j, j < 15 → erfTab (words.T.getD j []) (BitVec.ofNat 32 k) = e.ws.getD j 0 :=
    fun j hj => of_decide_eq_true (List.all_eq_true.1 htw j (List.mem_range.2 hj))
  have hdrop := drop_map_eq15 hTl hlen htw'
  obtain ⟨fa, -, va, hxa⟩ := sp64_abs hx (by omega)
  have habsW : (absW x).toNat = A := by rw [sp64_absW, hA]
  rw [habsW] at fa va
  rw [hA] at va hxa
  obtain ⟨fc, vc⟩ := of_decodes (decodes_dq (okF_finC hok))
  have hzv : |val (d64 A) - val (f64w e.c)| ≤ 2 ^ (1023 : ℤ) := by
    rw [va, vc, hcq]; refine hzR.trans ?_
    have hR1 : (xRadius k : ℝ) ≤ 1 := by
      unfold xRadius
      have hp : (2 : ℚ) ^ ((0x3fdc + k) / 16) ≤ 2 ^ 1028 :=
          pow_le_pow_right₀ (by norm_num) (by
        omega)
      have hq : (2 : ℚ) ^ ((0x3fdc + k) / 16) / 2 ^ 1028 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hp
      exact_mod_cast hq
    have h1023 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    exact hR1.trans h1023
  obtain ⟨fz, vz⟩ := subM_exact (m := m) fa fc hzv (by rw [va, vc, hcq]; exact hg)
  have hzr : val (sub64M m (d64 A) (f64w e.c)) = wordAbs A - xCenter k := by
    rw [vz, va, vc, hcq]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := XCell64.okF_specF hok hp m fz
    (by rw [hzr, hRq]; exact hzR) (by rw [hzr]; exact hz0)
  have hpe : c64CellMF m words (BitVec.ofNat 64 A) = xPairF m e (sub64M m (d64 A) (f64w e.c)) := by
    have hA64 : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
    unfold c64CellMF c64Co xPairF tailF XCell64.w
    rw [hidx, hA64]
    dsimp only
    rw [hdrop, hC, htw' 0 (by norm_num), htw' 1 (by norm_num), htw' 2 (by norm_num),
      htw' 3 (by norm_num)]
  have harg : (dq e.c : ℝ) + val (sub64M m (d64 A) (f64w e.c)) = |val x| := by
    rw [hzr, hcq, hxa]; ring
  rw [harg] at r3 r4
  have hP : P = xPairF m e (sub64M m (d64 A) (f64w e.c)) := hpe
  rw [hP, hidx]
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, hz⟩


/-- **The fast path**, `7/16 ≤ x < 26.5`: `H + Lo` within `(ET/lo + 2^-62)·V` of
`V = 2^K·erfc x`, for the cell's `ET` and `lo`. -/
theorem cfBigFM_spec (m : Mode) {x : Binary64} (fx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : w716 ≤ A) (h2 : A < wFast) :
    let B := cfBigFM m words x (BitVec.ofNat 64 A)
    let e := cells.getD (A / 2 ^ 48 - 0x3fdc) ⟨0, 0, [], 0, 0, 0, 0, 0⟩
    Fin64 B.2.1 ∧ Fin64 B.2.2 ∧ 1 / 2 ^ 12 ≤ val B.2.1 ∧ val B.2.1 ≤ 3 ∧
      |val B.2.2| ≤ val B.2.1 / 2 ^ 13 ∧
      ((B.1 >>> 8).toNat : ℝ) * Real.log 2 ≤ val x ^ 2 + 3 / 1000 ∧ (B.1 >>> 8).toNat ≤ 1013 ∧
      (0 : ℝ) ≤ e.ET ∧ cfZivOK e (erfTab zE (c64Idx (BitVec.ofNat 64 A))) = true ∧
      ∃ V : ℝ, 1 / 2 ^ 8 ≤ V ∧ |val B.2.1 + val B.2.2 - V| ≤ (e.ET / e.lo + 1 / 2 ^ 62) * V ∧
        V * (2 : ℝ) ^ (-((B.1 >>> 8).toNat : ℤ)) = erfc (val x) := by
  intro B e
  have hw716 : w716 = 0x3fdc000000000000 := rfl
  have hwF : wFast = 0x403a800000000000 := rfl
  have hv := val_word fx (by rw [hA]; unfold w716 at h1; omega)
  rw [ite_eq_left hpos, one_mul, hA] at hv
  have hx1 : 7 / 16 ≤ val x := by
    rw [hv]
    rcases (show w716 = A ∨ w716 < A by omega) with h | h
    · rw [← h]; unfold wordAbs w716; norm_num
    · have := wordAbs_lt (by unfold w716; norm_num) h
      have e : wordAbs w716 = 7 / 16 := by unfold wordAbs w716; norm_num
      rw [e] at this; exact this.le
  have hx2 : val x < 53 / 2 := by
    rw [hv]
    have := wordAbs_lt (by unfold w716 at h1; omega) h2
    have e : wordAbs wFast = 53 / 2 := by unfold wordAbs wFast; norm_num
    rwa [e] at this
  have hax : |val x| = val x := abs_of_pos (by linarith only [hx1])
  -- the pieces
  obtain ⟨N, -, hn, ft1, ht1, ht0, fa, ha, hd⟩ := cfRedF_spec m fx hx1 hx2.le
  obtain ⟨fwl, hwl, hexp⟩ := cfExpF_spec m ft1 fa ht1 ha hd
  have hJ := c64J_eq hn
  have hK := c64K_eq hn
  obtain ⟨fth, ftl, h27, hlt, hth1, hth2, htl, ett⟩ :=
    expTab_spec F64.CR.FastCert.exp_tab (j := N % 256) (Nat.mod_lt _ (by norm_num))
  obtain ⟨fPh, fPl, eP, hlo, hPl, hPh1, hPh2, hPP1, hz⟩ :=
    cfCellF_spec m fx hA (by rw [← hw716]; exact h1) (by rw [hwF] at h2; omega)
  generalize hPd : c64CellMF m words (BitVec.ofNat 64 A) = P at *
  have hP0 : 0 ≤ val P.1 := by linarith only [hPh1]
  have hPlb := abs_le.1 hPl
  obtain ⟨fQ1, fQ2, hQ1a, hQ1b, hQ2, eQ⟩ := cfNorm_spec m fPh fPl
    (by linarith only [hPlb.1, hPh1]) hPP1 hPl hPh2
  generalize hQd : cfNorm m P.1 P.2 = Q at *
  obtain ⟨fS, fL, eSL, hL, hS1, hS2⟩ := cfCombF_spec m fth ftl fQ1 fQ2 hth1 hth2
    hQ1a hQ1b hQ2 htl
  generalize hSLd : cfCombF m (f64w (erfTab words.H (BitVec.ofNat 32 (N % 256))))
    (f64w (erfTab words.L (BitVec.ofNat 32 (N % 256)))) Q.1 Q.2 = SL at *
  have hS0 : 1 / 2 ^ 11 ≤ val SL.1 := by linarith only [hS1, hQ1a]
  have hSb : val SL.1 ≤ 2 := by linarith only [hS2, hQ1b]
  have hL' : |val SL.2| ≤ val SL.1 / 2 ^ 22 := by linarith only [hL, hS1, hS0]
  have ht0' : val (cfT1F m x) = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val (cfT1F m x)| := by
    rcases ht0 with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans (by norm_num) h)
  obtain ⟨fH, fLo, eHL, hLo, hH1, hH2⟩ := cfMulF_spec m fS fL ft1 fwl hS0 hSb hL' ht1 ht0' hwl
  have hB : B = (bits64 (cfShF m (cfSqF m x).1) &&& 0x7ffffffffffff#64,
      cfMulF m SL.1 SL.2 (cfT1F m x) (cfWlF m (cfT1F m x) (cfAF m x))) := by
    simp only [B, cfBigFM, hJ, hPd, hQd, hSLd]
  rw [hB]
  dsimp only
  rw [hK]
  -- the cell's bounds
  have hz' := hz
  simp only [cfZivOK, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hlo8⟩, hETl⟩, -⟩ := hz
  -- `ζ`
  set ζ := (N : ℝ) * Real.log 2 / 256 - val x ^ 2 with hζd
  have hζ : |ζ| ≤ 3 / 1000 := by
    have a1 := abs_sub_abs_le_abs_sub ζ (val (cfT1F m x) + val (cfAF m x))
    have a3 : |ζ - (val (cfT1F m x) + val (cfAF m x))| = |val (cfT1F m x) + val (cfAF m x) - ζ| :=
      abs_sub_comm _ _
    have a2 := abs_add_le (val (cfT1F m x)) (val (cfAF m x))
    linarith only [a1, a2, a3, hd, ht1, ha]
  have hE1 : 997 / 1000 ≤ Real.exp ζ := by
    have := Real.add_one_le_exp ζ; linarith only [this, (abs_le.1 hζ).1]
  have hj : ((N % 256 : ℕ) : ℝ) ≤ 255 := by
    have := Nat.mod_lt N (show 256 > 0 by norm_num); exact_mod_cast Nat.lt_succ_iff.1 this
  have hT1 : 1 / 2 ≤ (2 : ℝ) ^ (-((N % 256 : ℕ) : ℝ) / 256) := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (show (-1 : ℝ) ≤ -((N % 256 : ℕ) : ℝ) / 256 by linarith only [hj])
    rw [Real.rpow_neg_one] at this; linarith only [this]
  have hET0 : (0 : ℝ) ≤ e.ET := (abs_nonneg _).trans eP
  rw [hax] at eP hlo
  have hXY : val (f64w (erfTab words.H (BitVec.ofNat 32 (N % 256)))) * val Q.1 +
      val (f64w (erfTab words.H (BitVec.ofNat 32 (N % 256)))) * val Q.2 +
      val (f64w (erfTab words.L (BitVec.ofNat 32 (N % 256)))) * (val Q.1 + val Q.2) =
      (val (f64w (erfTab words.H (BitVec.ofNat 32 (N % 256)))) +
        val (f64w (erfTab words.L (BitVec.ofNat 32 (N % 256))))) * (val Q.1 + val Q.2) := by ring
  rw [hXY] at eSL
  have hG : |(1 + val (cfT1F m x) + val (cfWlF m (cfT1F m x) (cfAF m x))) - Real.exp ζ| ≤
      1 / 2 ^ 63
    := by
    have : (1 + val (cfT1F m x) + val (cfWlF m (cfT1F m x) (cfAF m x))) - Real.exp ζ =
        val (cfT1F m x) + val (cfWlF m (cfT1F m x) (cfAF m x)) - (Real.exp ζ - 1) := by ring
    rw [this]; exact hexp
  have hQ : val Q.1 ≤ 2 * (val Q.1 + val Q.2) := by
    linarith only [(abs_le.1 hQ2).1, hQ1a]
  have hHL : |val (cfMulF m SL.1 SL.2 (cfT1F m x) (cfWlF m (cfT1F m x) (cfAF m x))).1 +
      val (cfMulF m SL.1 SL.2 (cfT1F m x) (cfWlF m (cfT1F m x) (cfAF m x))).2 -
      (val SL.1 + val SL.2) * (1 + val (cfT1F m x) + val (cfWlF m (cfT1F m x) (cfAF m x)))| ≤
      val SL.1 / 2 ^ 65 := eHL
  have hKl : ((N / 256 : ℕ) : ℝ) * Real.log 2 ≤ val x ^ 2 + 3 / 1000 := by
    have hN : ((N / 256 : ℕ) : ℝ) ≤ (N : ℝ) / 256 := Nat.cast_div_le
    have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have := mul_le_mul_of_nonneg_right hN hl.le
    have e : (N : ℝ) / 256 * Real.log 2 = N * Real.log 2 / 256 := by ring
    linarith only [this, e, (abs_le.1 hζ).2, hζd]
  have hlo6 : (1 / 2 ^ 6 : ℝ) ≤ e.lo := by have := qle hlo8; push_cast at this; exact this
  have hETl' : (e.ET : ℝ) ≤ e.lo / 2 ^ 40 := by have := qle hETl; push_cast at this; exact this
  have r := big_real2 hT1 hE1 (le_trans (by norm_num) hlo6) hlo hET0 hETl' ett eP eQ hQ eSL hL hG
    hHL
  have hV0 : 1 / 2 ^ 8 ≤ (2 : ℝ) ^ (-((N % 256 : ℕ) : ℝ) / 256) * Real.exp ζ * erfcx (val x) := by
    have a := mul_le_mul hT1 hE1 (by norm_num) (by linarith only [hT1])
    have b := mul_le_mul a (hlo6.trans hlo) (by norm_num) (by positivity)
    have c : (1 : ℝ) / 2 ^ 8 ≤ 1 / 2 * (997 / 1000) * (1 / 2 ^ 6) := by norm_num
    linarith only [b, c]
  refine ⟨fH, fLo, ?_, ?_, ?_, hKl, k_le2 (by linarith only [hx1]) hx2 hKl, hET0, hz', ⟨_, hV0,
      r,
    ?_⟩⟩
  · have : (1 : ℝ) / 2 ^ 12 ≤ 1 / 2 ^ 11 * (1 - 3 / 1000) := by norm_num
    have h := mul_le_mul_of_nonneg_right hS0 (by norm_num : (0 : ℝ) ≤ 1 - 3 / 1000)
    linarith only [this, h, hH1]
  · have h := mul_le_mul_of_nonneg_right hSb (by norm_num : (0 : ℝ) ≤ 1 + 3 / 1000)
    linarith only [h, hH2]
  · linarith only [hLo, hH1, hS0]
  · rw [hζd, scale_id2, erfc_eq_exp_mul_erfcx]

theorem cfBigFM_specS : CfBigSpec cfBigFM := fun m _ fx _ hA hpos h1 h2 =>
  cfBigFM_spec m fx hA hpos h1 h2

end Mathri.Erfc
