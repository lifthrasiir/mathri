/-
`exp_cr`'s fast path in the caller's mode keeps its promise (`acF_spec`): on a finite binary64 `x`
with `|x| < 708`, in any mode `m`, the program returns NaN (undecided: the C entry then takes the
interval version) or `e^x` rounded in the mode `m`.

The test brackets `v = e^x/2^ie`: `th + (fl - e)` lies below `v` and `th + (fl + e)` above it for
`e ≈ th·2^-61` and a kernel error up to `27·th/2^66` (`acTest_real`). When the two sums round alike,
so does `v` (`Mathri.F64.roundAtM_squeeze`), and scaling by `2^ie` commutes with the rounding on
normal numbers (`Mathri.F64.roundAtM_mul_two_zpow`).
-/
module

public import Mathri.Exp.F64.CR.AnyFn
public import Mathri.Exp.F64.Kernel
public import Mathri.F64.Directed
import Mathri.Exp.F64.CR.AnyKer
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeZiv
public import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `2^-61`. -/
theorem wE61_spec : Fin64 (d64 wE61) ∧ val (d64 wE61) = 1 / 2 ^ 61 := by
  obtain ⟨f, v⟩ := of_decodes (w := wE61) (q := (1 / 2 ^ 61 : ℚ)) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

set_option maxHeartbeats 1000000 in
/-- **The test** on real numbers: `e` rounds `th·2^-61`, `d1` and `d2` round `fl - e` and
`fl + e`; then `th + d1 ≤ v ≤ th + d2` for every `v` within `27·th/2^66` of `th + fl`. -/
theorem acTest_real {th fl v e d1 d2 : ℝ} (h1 : 1 ≤ th) (hfl : |fl| ≤ th / 2 ^ 12)
    (hv : |th + fl - v| ≤ 27 * th / 2 ^ 66)
    (ee : |e - th * (1 / 2 ^ 61)| ≤ 1 / 4503599627370496 * |th * (1 / 2 ^ 61)| + 1 / 2 ^ 199)
    (ed1 : |d1 - (fl - e)| ≤ 1 / 4503599627370496 * |fl - e| + 1 / 2 ^ 199)
    (ed2 : |d2 - (fl + e)| ≤ 1 / 4503599627370496 * |fl + e| + 1 / 2 ^ 199) :
    th + d1 ≤ v ∧ v ≤ th + d2 := by
  have hth0 : 0 < th := by linarith only [h1]
  have hte : |th * (1 / 2 ^ 61)| = th / 2 ^ 61 := by
    rw [abs_of_pos (by positivity)]; ring
  rw [hte] at ee
  obtain ⟨e1, e2⟩ := abs_le.1 ee
  have hea : |e| ≤ th / 2 ^ 60 := by
    rw [abs_le]; constructor <;> nlinarith only [e1, e2, h1]
  have hm : |fl - e| ≤ th / 2 ^ 12 + th / 2 ^ 60 := (abs_sub _ _).trans (by linarith only [hfl, hea])
  have hp : |fl + e| ≤ th / 2 ^ 12 + th / 2 ^ 60 := (abs_add_le _ _).trans (by linarith only [hfl, hea])
  obtain ⟨d11, d12⟩ := abs_le.1 ed1
  obtain ⟨d21, d22⟩ := abs_le.1 ed2
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have hs : (1 : ℝ) / 2 ^ 199 ≤ th / 2 ^ 199 := by
    rw [div_le_div_iff_of_pos_right (by norm_num)]; exact h1
  constructor <;> nlinarith only [e1, e2, hm, hp, d11, d12, d21, d22, v1, v2, hs, h1]

set_option maxHeartbeats 1000000 in
/-- **The test in any mode**, for any kernel: `r = (th, fl, sb)` with `sb` encoding `ie ≤ 1021`,
`th` in `[1, 2]`, `|fl| ≤ th/2^12` and `th + fl` within `27·th/2^66` of `V`; `F = V·2^ie` at least
`2^-1022`. Then NaN, or `F` rounded in the mode `m`, normal. -/
theorem acTest_spec (m : Mode) {r : Binary64 × Binary64 × BitVec 64} {ie : ℤ} {V F : ℝ}
    (hie2 : ie ≤ 1021) (hsc : (r.2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52))
    (fth : Fin64 r.1) (ffl : Fin64 r.2.1) (h1 : 1 ≤ val r.1) (h2 : val r.1 ≤ 2)
    (hfl : |val r.2.1| ≤ val r.1 / 2 ^ 12) (hv : |val r.1 + val r.2.1 - V| ≤ 27 * val r.1 / 2 ^ 66)
    (hVe : V * (2 : ℝ) ^ ie = F) (hexp : (2 : ℝ) ^ (-1022 : ℤ) ≤ F) :
    acTest m r = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      (Fin64 (acTest m r) ∧ val (acTest m r) = Model.roundAt fmt F m ∧
        (2 : ℝ) ^ (-1022 : ℤ) ≤ val (acTest m r) ∧ val (acTest m r) ≤ 2 ^ (1023 : ℤ)) := by
  set th := r.1
  set fl := r.2.1
  obtain ⟨fe, vfe⟩ := wE61_spec
  have htha : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [h1])]; exact h2
  have hfla : |val fl| ≤ 1 := by
    have : val th / 2 ^ 12 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith only [h2]
    linarith only [hfl, this]
  have hea : |val (d64 wE61)| ≤ 1 := by rw [vfe]; norm_num
  obtain ⟨ge, ee, ae⟩ := rm_mul m fth fe htha hea (by norm_num)
  set e := ExecFloat.Binary.mul th (d64 wE61) m with hed
  have hsm : |val fl - val e| ≤ 2 ^ (1023 : ℤ) :=
    ((abs_sub _ _).trans (add_le_add hfla ae)).trans (by norm_num)
  have hsp : |val fl + val e| ≤ 2 ^ (1023 : ℤ) :=
    ((abs_add_le _ _).trans (add_le_add hfla ae)).trans (by norm_num)
  obtain ⟨gd1, ed1⟩ := subM_err m ffl ge hsm
  obtain ⟨gd2, ed2⟩ := addM_err m ffl ge hsp
  set d1 := ExecFloat.Binary.sub fl e m with hd1d
  set d2 := ExecFloat.Binary.add fl e m with hd2d
  rw [vfe] at ee
  obtain ⟨hlo, hhi⟩ := acTest_real h1 hfl hv (weakM ee) (weakM ed1) (weakM ed2)
  have hd1a : |val d1| ≤ 7 := by
    have := abs_le_of_sub (weakM ed1)
    have h3 : |val fl - val e| ≤ 6 := (abs_sub _ _).trans (by linarith only [hfla, ae])
    linarith only [this, h3]
  have hd2a : |val d2| ≤ 7 := by
    have := abs_le_of_sub (weakM ed2)
    have h3 : |val fl + val e| ≤ 6 := (abs_add_le _ _).trans (by linarith only [hfla, ae])
    linarith only [this, h3]
  obtain ⟨glb, vlb⟩ := addM_spec m fth gd1 (((abs_add_le _ _).trans (add_le_add htha hd1a)).trans
    (by norm_num))
  obtain ⟨gub, vub⟩ := addM_spec m fth gd2 (((abs_add_le _ _).trans (add_le_add htha hd2a)).trans
    (by norm_num))
  set lb := ExecFloat.Binary.add th d1 m with hlbd
  set ub := ExecFloat.Binary.add th d2 m with hubd
  have hF : acTest m r = if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then
      ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat else scaleF lb r.2.2 := rfl
  rw [hF]
  split_ifs with hc
  · exact Or.inl rfl
  right
  -- equal words: `lb = ub`
  have hx0 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)) = 0#64 :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub) := by
    have := congrArg (· ^^^ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)) hx0
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using this
  have hn : ExecFloat.Binary.toNatBits lb = ExecFloat.Binary.toNatBits ub := by
    have := congrArg BitVec.toNat hw
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 lb),
      Nat.mod_eq_of_lt (toNatBits_lt64 ub)] at this
  have heq : lb = ub := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits lb, hn, ExecFloat.Binary.ofNatBits_toNatBits]
  have hrV : Model.roundAt fmt V m = val lb := by
    rw [vlb]
    refine roundAtM_squeeze m hlo hhi ?_
    rw [← vlb, ← vub, heq]
  have hV1 : 1 / 2 ≤ V := by
    obtain ⟨-, v1⟩ := abs_le.1 hv
    obtain ⟨f1, -⟩ := abs_le.1 hfl
    have : val th / 2 ^ 12 ≤ 1 / 2 ^ 11 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [h2]
    linarith only [v1, f1, h1, h2, this]
  have hV2 : V ≤ 3 := by
    obtain ⟨v2, -⟩ := abs_le.1 hv
    obtain ⟨-, f2⟩ := abs_le.1 hfl
    linarith only [v2, f2, h1, h2]
  have hm22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hexp0 : 0 < F := lt_of_lt_of_le (by positivity) hexp
  have hr2 := roundAtM_mul_two_zpow m ie (v := V)
    (by rw [abs_of_pos (by linarith only [hV1])]; exact hm22.trans hV1)
    (by rw [hVe, abs_of_pos hexp0]; exact hexp)
  rw [hVe, hrV] at hr2
  -- the scaling
  have hg : OnGrid ((2 : ℝ) ^ (-1022 : ℤ)) := by
    have := onGrid_of_int 1 (-1022) (by norm_num) (by norm_num)
    simpa using this
  have hlo2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val lb * 2 ^ ie := by
    rw [← hr2, ← roundAtM_of_onGrid m hg]
    exact Model.roundAt_mono fmt hexp m
  have hlb1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val lb := by
    rw [← hrV]
    have g12 : OnGrid ((1 : ℝ) / 2) := by
      have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num); simpa using this
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := hm22
      _ = Model.roundAt fmt (1 / 2) m := (roundAtM_of_onGrid m g12).symm
      _ ≤ Model.roundAt fmt V m := Model.roundAt_mono fmt hV1 m
  have hlbu : val lb ≤ 4 := by
    rw [← hrV]
    have g4 : OnGrid (4 : ℝ) := by simpa using onGrid_int 4 (by norm_num)
    calc Model.roundAt fmt V m ≤ Model.roundAt fmt 4 m :=
          Model.roundAt_mono fmt (by linarith only [hV2]) m
      _ = 4 := roundAtM_of_onGrid m g4
  have hhi3 : val lb * 2 ^ ie ≤ 2 ^ (1023 : ℤ) := by
    have h21 : (2 : ℝ) ^ ie ≤ 2 ^ (1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hie2
    calc val lb * 2 ^ ie ≤ 4 * 2 ^ (1021 : ℤ) :=
          mul_le_mul hlbu h21 (by positivity) (by norm_num)
      _ = 2 ^ (1023 : ℤ) := by norm_num
  have hhi2 : val lb * 2 ^ ie < 2 ^ (1024 : ℤ) := hhi3.trans_lt (by norm_num)
  have hsF : scaleF lb r.2.2 = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits lb) + BitVec.ofInt 64 (ie * 2 ^ 52)).toNat := by
    unfold scaleF; rw [hsc]
  rw [hsF]
  obtain ⟨fy, vy⟩ := scale_word glb ie hlb1 hlo2 hhi2
  exact ⟨fy, vy.trans hr2.symm, by rw [vy]; exact hlo2, by rw [vy]; exact hhi3⟩

set_option maxHeartbeats 1000000 in
/-- **The fast path in any mode**: NaN, or `e^x` rounded in the mode `m`. -/
theorem acF_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 708) :
    acF E m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      (Fin64 (acF E m x) ∧ val (acF E m x) = Model.roundAt fmt (Real.exp (val x)) m ∧
        (2 : ℝ) ^ (-1022 : ℤ) ≤ val (acF E m x) ∧ val (acF E m x) ≤ 2 ^ (1023 : ℤ)) := by
  obtain ⟨ie, -, hie2, hsc, fth, ffl, h1, h2, hfl, hv⟩ := acKer_spec hI m hx hxa
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hVe : (2 : ℝ) ^ (val x / Real.log 2 - ie) * (2 : ℝ) ^ ie = Real.exp (val x) := by
    rw [← Real.rpow_intCast, ← Mathri.Real.two_rpow_add, Mathri.Real.exp_eq_two_rpow]
    congr 1; ring
  have hXa : -10215 / 10 ≤ val x / Real.log 2 := by
    rw [le_div_iff₀ hL0]
    have hl := Real.log_two_gt_d9
    have hx1 := (abs_lt.1 hxa).1
    linarith only [hl, hx1]
  have hexp : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.exp (val x) := by
    rw [Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hXa])
  have hv' : |val (acKer E m x).1 + val (acKer E m x).2.1 -
      (2 : ℝ) ^ (val x / Real.log 2 - ie)| ≤ 27 * val (acKer E m x).1 / 2 ^ 66 := by
    have := hv; linarith only [this, h1]
  exact acTest_spec m hie2 hsc fth ffl h1 h2 hfl hv' hVe hexp

/-- A normal binary64 that is `F` rounded in the mode `m` is `F`'s rounding (`Mathri.F64.IsRound`). -/
theorem isRound_of_normal {m : Mode} {F : ℝ} {y : Binary64} (hf : Fin64 y)
    (hv : val y = Model.roundAt fmt F m) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y)
    (h2 : val y ≤ 2 ^ (1023 : ℤ)) : F64.IsRound m F y := by
  have h0 : (0 : ℝ) < 2 ^ (-1022 : ℤ) := by positivity
  have hb : |Model.roundAt fmt F m| ≤ maxR := by
    rw [← hv, abs_of_pos (by linarith only [h0, h1]), maxR, posMax_eq]
    refine h2.trans ?_
    rw [show (1023 : ℤ) = 52 + 971 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  unfold F64.IsRound
  simp only [hb, ↓reduceIte]
  exact ⟨hf, hv, fun hz => by exfalso; have h3 := hv.trans hz; linarith only [h3, h0, h1]⟩

/-- **The fast path in any mode**, as `Mathri.F64.IsRound`: NaN, or `e^x` rounded in the mode `m`. -/
theorem acF_isRound {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 708) :
    acF E m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      F64.IsRound m (Real.exp (val x)) (acF E m x) := by
  rcases acF_spec hI m hx hxa with h | ⟨hf, hv, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (isRound_of_normal hf hv h1 h2)

end Mathri.Exp
