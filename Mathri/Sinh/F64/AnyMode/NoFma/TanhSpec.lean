/-
`Mathri.Sinh.thNf` in a directed mode: `tanh x` rounded or NaN (`thNf_cr_spec`), on `2^-1020 ≤ |x|`,
and faithful (`thNf_spec`), on every finite `x`. The paths are those of `Mathri.Sinh.thCR_spec`, with
the FMA-free parts and the quotient `Mathri.F64.qtNf` (`Mathri.Sinh.qtNf_wide`).
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.TanhFn
public import Mathri.F64.Mode
public import Mathri.F64.Directed
import Mathri.Sinh.F64.AnyMode.NoFma.TanhQuot
import Mathri.Sinh.F64.AnyMode.TanhCrEnd
import Mathri.Sinh.F64.AnyMode.TanhCrReal
import Mathri.Sinh.F64.AnyMode.TanhPath
import Mathri.Sinh.F64.AnyMode.CoshPath
import Mathri.Real.Tanh
import Mathri.Real.HypTiny
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Expm1.F64.AnyMode.NoFma.Poly
import Mathri.Expm1.F64.AnyMode.NoFma.Arm
import Mathri.Expm1.F64.AnyMode.Poly
import Mathri.Expm1.F64.AnyMode.Exp
import Mathri.Expm1.F64.AnyMode.Ends
import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.CellSigned
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.TinyStep
import Mathri.F64.Word
import Mathri.Real.Exp
import Mathri.Sinh.F64.AnyMode.NoFma.TanhSmall
import Mathri.Sinh.F64.AnyMode.NoFma.TanhMid

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (acKerNf acKerNf_spec)
open Mathri.Expm1 (zwF zw_spec isRound_fin PolyOK polyNf_spec polyD ArmOK expArmNf_spec
  polyArmNf expArmNf armK powW powW_spec rndM wSignM wWid wFlr armAA wOneM)

set_option exponentiation.threshold 2000

/-! ## The sign and the far end -/

theorem sign_spec {x a : Binary64} (hx : Fin64 x) (va : val a = |val x|) :
    ∃ σ : ℝ,
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 = 0#64 ∧ σ = 1 ∨
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 =
          0x8000000000000000#64 ∧ σ = -1) ∧ val x = σ * val a ∧ ∀ y : Binary64, Fin64 y →
      Fin64 (thSign (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64) y) ∧
      val (thSign (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64) y) =
        σ * val y := by
  have hs := val_word_sign x hx
  have hlt := toNatBits_lt64 x
  have hbit : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
    have h : ∀ w : BitVec 64, w &&& 0x8000000000000000#64 =
        if w.toNat < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
      intro w
      rw [show (0x8000000000000000#64 : BitVec 64) = BitVec.twoPow 64 63 by decide,
        BitVec.and_twoPow, show w.getLsbD 63 = w.msb from (BitVec.msb_eq_getLsbD_last w).symm,
        BitVec.msb_eq_decide]
      by_cases h : w.toNat < 2 ^ 63
      · rw [ite_eq_left h, decide_eq_false (by omega)]; rfl
      · rw [ite_eq_right h, decide_eq_true (by omega)]; rfl
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [hbit]
  split
  · rename_i h
    refine ⟨1, Or.inl ⟨rfl, rfl⟩, by rw [one_mul, va, abs_of_nonneg (hs.1 h)], fun y fy => ?_⟩
    have e : thSign 0#64 y = y := by
      unfold thSign
      rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 y),
        ExecFloat.Binary.ofNatBits_toNatBits]
    rw [e, one_mul]; exact ⟨fy, rfl⟩
  · rename_i h
    refine ⟨-1, Or.inr ⟨rfl, rfl⟩,
      by rw [neg_one_mul, va, abs_of_nonpos (hs.2.1 (not_lt.1 h)), neg_neg], fun y fy => ?_⟩
    have e : thSign 0x8000000000000000#64 y = -y := sp64_xor_neg y
    rw [e, neg_one_mul]
    exact ⟨neg_fin fy, val_neg fy⟩

/-! ## The far end -/

private theorem th_far (m : Mode) {x : Binary64} {sg : BitVec 64} {σ a : ℝ} (a0 : 20 ≤ a)
    (hσ : sg = 0#64 ∧ σ = 1 ∨ sg = 0x8000000000000000#64 ∧ σ = -1)
    (htanh : Real.tanh (val x) = σ * Real.tanh a) :
    IsRound m (Real.tanh (val x))
      (ExecFloat.Binary.sub (d64 (sg ||| wOneM).toNat) (d64 (sg ||| wThTiny).toNat) m) ∧
    1 - 1 / 2 ^ 55 < Real.tanh a ∧ Real.tanh a < 1 := by
  have words : Fin64 (d64 (sg ||| wOneM).toNat) ∧ val (d64 (sg ||| wOneM).toNat) = σ ∧
      Fin64 (d64 (sg ||| wThTiny).toNat) ∧
      val (d64 (sg ||| wThTiny).toNat) = σ * (1 / 2 ^ 100) := by
    rcases hσ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    · obtain ⟨f1, v1⟩ := th_word (w := (0#64 ||| wOneM).toNat) (q := 1) (by decide +kernel)
      obtain ⟨f2, v2⟩ := th_word (w := (0#64 ||| wThTiny).toNat) (q := 1 / 2 ^ 100)
        (by decide +kernel)
      push_cast at v1 v2
      exact ⟨f1, v1, f2, by rw [v2, one_mul]⟩
    · obtain ⟨f1, v1⟩ := th_word (w := (0x8000000000000000#64 ||| wOneM).toNat) (q := -1)
        (by decide +kernel)
      obtain ⟨f2, v2⟩ := th_word (w := (0x8000000000000000#64 ||| wThTiny).toNat)
        (q := -(1 / 2 ^ 100)) (by decide +kernel)
      push_cast at v1 v2
      exact ⟨f1, v1, f2, by rw [v2, neg_one_mul]⟩
  obtain ⟨f1, v1, f2, v2⟩ := words
  have σ1 : |σ| = 1 := by rcases hσ with h | h <;> rw [h.2] <;> norm_num
  have σ0 : σ ≠ 0 := abs_pos.1 (by rw [σ1]; norm_num)
  set z : ℝ := σ * (1 - 1 / 2 ^ 100) with hz
  have ez : σ - σ * (1 / 2 ^ 100) = z := by rw [hz]; ring
  have zabs : |z| = 1 - 1 / 2 ^ 100 := by
    rw [hz, abs_mul, σ1, one_mul, abs_of_pos (by norm_num)]
  obtain ⟨f, v⟩ := subM_spec m f1 f2 (by
    rw [v1, v2, ez, zabs]; refine le_trans ?_ th_big
    exact le_trans (sub_le_self _ (by positivity)) (by norm_num))
  rw [v1, v2, ez] at v
  set r : ℝ := Real.tanh a with hr
  have rlo : 1 - 1 / 2 ^ 55 < r ∧ r < 1 := by
    set T := Real.exp (2 * a) with hT
    have T0 : 0 < T := Real.exp_pos _
    have T40 : 2 ^ 56 ≤ T := by
      have a1 : Real.exp 40 ≤ T := Real.exp_le_exp.2 (by linarith only [a0])
      refine le_trans ?_ a1
      have e1 := Real.exp_one_gt_d9
      have : Real.exp 40 = Real.exp 1 ^ 40 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      exact le_trans (by norm_num : (2 : ℝ) ^ 56 ≤ (2718 / 1000) ^ 40)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [e1]) 40)
    have er : r = 1 - 2 / (T + 1) := by
      have T1 : T + 1 ≠ 0 := by linarith only [T0]
      rw [hr, tanh_expm1, ← hT, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq T1]
      ring
    have q0 : 0 < 2 / (T + 1) := div_pos (by norm_num) (by linarith only [T0])
    have q1 : 2 / (T + 1) < 1 / 2 ^ 55 := by
      rw [div_lt_iff₀ (by linarith only [T0])]
      linarith only [T40, show (1 : ℝ) / 2 ^ 55 * 2 ^ 56 = 2 by norm_num,
        show (0 : ℝ) < 1 / 2 ^ 55 by positivity]
    rw [er]
    exact ⟨by linarith only [q1], by linarith only [q0]⟩
  have vr : Real.tanh (val x) = σ * r := htanh
  have rabs : |σ * r| = r := by
    rw [abs_mul, σ1, one_mul, abs_of_pos (lt_trans (by norm_num) rlo.1)]
  have n1 : g54 (1023 * 2 ^ 53 - 1) = 1 - 1 / 2 ^ 54 := by
    unfold g54
    rw [ite_eq_right (by norm_num),
      show (1023 * 2 ^ 53 - 1) % 2 ^ 53 = 2 ^ 53 - 1 by norm_num,
      show (1023 * 2 ^ 53 - 1) / 2 ^ 53 = 1022 by norm_num,
      show (((1022 : ℕ) : ℤ) - 1076) = -54 by norm_num]
    norm_num
  have n2 : g54 (1023 * 2 ^ 53 - 1 + 1) = 1 := by
    unfold g54
    rw [ite_eq_right (by norm_num),
      show (1023 * 2 ^ 53 - 1 + 1) % 2 ^ 53 = 0 by norm_num,
      show (1023 * 2 ^ 53 - 1 + 1) / 2 ^ 53 = 1023 by norm_num,
      show (((1023 : ℕ) : ℤ) - 1076) = -53 by norm_num]
    norm_num
  have sgnz : z < 0 ↔ σ * r < 0 := by
    have r0 : 0 < r := lt_trans (by norm_num) rlo.1
    have k : (0 : ℝ) < 1 - 1 / 2 ^ 100 := by norm_num
    rcases hσ with h | h <;> rw [hz, h.2]
    · rw [one_mul, one_mul]
      exact ⟨fun h => absurd h (not_lt.2 k.le), fun h => absurd h (not_lt.2 r0.le)⟩
    · rw [neg_one_mul, neg_one_mul, neg_lt_zero, neg_lt_zero]
      exact ⟨fun _ => r0, fun _ => k⟩
  have cell := roundAt_eq_of_cell_signed m (1023 * 2 ^ 53 - 1) sgnz
    (by rw [n1, zabs]; norm_num) (by rw [n2, zabs]; norm_num)
    (b := σ * r)
    (by rw [n1, rabs]; exact lt_trans (by norm_num) rlo.1) (by rw [n2, rabs]; exact rlo.2)
  rw [vr]
  refine ⟨isRound_fin f (v.trans cell) ?_, rlo⟩
  rw [rabs]
  refine le_trans ?_ (le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 55) rlo.1.le)
  have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-900 : ℤ) ≤ -1 by norm_num)
  rwa [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at this

/-! ## Every `x` -/

private theorem faithful_near_one {m : Mode} {v : ℝ} {y : Binary64} (h : IsRound m v y)
    (h1 : 1 - 1 / 2 ^ 55 < |v|) (h2 : |v| < 1) : Fin64 y ∧ |val y - v| ≤ ulp v := by
  obtain ⟨-, one⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨fb, below⟩ := of_decodes (w := 0x3fefffffffffffff) (q := 1 - 1 / 2 ^ 53) (by decide +kernel)
  obtain ⟨fo, -⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at one below
  have g1 : OnGrid (1 : ℝ) := one ▸ onGrid_val fo
  have g2 : OnGrid (1 - 1 / 2 ^ 53 : ℝ) := below ▸ onGrid_val fb
  have a2 := abs_lt.1 h2
  have u : 1 / 2 ^ 53 ≤ ulp v := by
    have := ulp_ge_pow (E := -1) (v := v) (by
      rw [zpow_neg_one]; linarith only [h1, show (1 : ℝ) / 2 ^ 55 ≤ 1 / 4 by norm_num])
    exact le_of_eq_of_le (by norm_num) this
  -- `v` and its rounding are between two neighbouring grid points
  have key : ∀ lo hi : ℝ, OnGrid lo → OnGrid hi → lo ≤ v → v ≤ hi → hi - lo = 1 / 2 ^ 53 →
      |Model.roundAt fmt v m| ≤ 1 ∧ |Model.roundAt fmt v m - v| ≤ 1 / 2 ^ 53 ∧
        (-1 ≤ lo ∧ hi ≤ 1) → Fin64 y ∧ |val y - v| ≤ ulp v := by
    intro lo hi _ _ _ _ _ ⟨ha, hb, _⟩
    have hm : |Model.roundAt fmt v m| ≤ maxR := ha.trans (by rw [maxR, posMax_eq]; norm_num)
    unfold IsRound at h
    rw [ite_eq_left hm] at h
    exact ⟨h.1, by rw [h.2.1]; exact hb.trans u⟩
  have between : ∀ lo hi : ℝ, OnGrid lo → OnGrid hi → lo ≤ v → v ≤ hi → hi - lo = 1 / 2 ^ 53 →
      -1 ≤ lo → hi ≤ 1 → Fin64 y ∧ |val y - v| ≤ ulp v := by
    intro lo hi gl gh l1 l2 d n1 n2
    have r1 := Model.roundAt_mono fmt l1 m
    have r2 := Model.roundAt_mono fmt l2 m
    rw [roundAtM_of_onGrid m gl] at r1
    rw [roundAtM_of_onGrid m gh] at r2
    refine key lo hi gl gh l1 l2 d ⟨abs_le.2 ⟨by linarith only [r1, n1], by linarith only [r2, n2]⟩,
      abs_le.2 ⟨by linarith only [r1, l2, d], by linarith only [r2, l1, d]⟩, n1, n2⟩
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv] at h1
    exact between _ _ g2 g1 (by
      linarith only [h1, show (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 53 by norm_num]) a2.2.le (by ring)
      (by norm_num) le_rfl
  · rw [abs_of_nonpos hv] at h1
    exact between _ _ (onGrid_neg g1) (onGrid_neg g2) a2.1.le (by
      linarith only [h1, show (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 53 by norm_num]) (by ring) le_rfl
      (by norm_num)

/-- Below `2^-27`, `tanh x` rounds as `x` stepped toward zero. -/
private theorem th_tiny {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (h0 : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x|) (h1 : |val x| < 1 / 2 ^ 27) :
    IsRound m (Real.tanh (val x)) (subStepM m false x) := by
  have X0 : 0 < |val x| := lt_of_lt_of_le (two_zpow_pos _) h0
  refine subStepM_isRound hm hx h0 (h1.le.trans (le_trans (by norm_num)
    (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 900)))) ?_ ?_
  · rw [ite_eq_right (by decide)]
    have key : ∀ t : ℝ, 0 < t → t < 1 / 4096 → Real.tanh t < t := fun t ht hu =>
      (Mathri.Real.tanh_tiny_pos ht hu).2
    have sm : |val x| < 1 / 4096 := lt_trans h1 (by norm_num)
    rcases lt_or_gt_of_ne (abs_pos.1 X0) with h | h
    · have := key (-val x) (neg_pos.2 h) (lt_of_le_of_lt (neg_le_abs _) sm)
      rw [Real.tanh_neg] at this
      exact mul_pos (by linarith only [this]) (neg_pos.2 h)
    · have := key (val x) h (lt_of_le_of_lt (le_abs_self _) sm)
      exact mul_pos_of_neg_of_neg (by linarith only [this]) (neg_neg_of_pos h)
  · have ht := tanh_tiny (h1.le.trans (by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1 / 8))
    have h2 : |val x| ^ 2 ≤ 1 / 2 ^ 54 := by
      calc |val x| ^ 2 ≤ (1 / 2 ^ 27) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1.le 2
        _ = 1 / 2 ^ 54 := by norm_num
    have h3 : |val x| ^ 3 ≤ |val x| / 2 ^ 54 := by
      rw [pow_succ']
      refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg (val x))).trans (le_of_eq (by ring))
    linarith only [ht, h3, X0]

/-- The program on every finite `x` but the tiny ones of the correctly rounding one. -/
private theorem thNf_ok {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (cr : Bool)
    {x : Binary64} (hx : Fin64 x) (h0 : cr = true → (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x|) :
    EndOK m cr (Real.tanh (val x)) (thNf m cr x) := by
  have hw := word64_abs_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have fa := abs_fin hx
  have va := val_abs hx
  obtain ⟨σ, hσ, vx, sg⟩ := sign_spec hx va
  have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> rw [h.2] <;> norm_num
  have htanh : Real.tanh (val x) = σ * Real.tanh (val (ExecFloat.Binary.abs x)) := by
    rw [vx]
    rcases hσ with h | h <;> rw [h.2]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]
  unfold thNf
  dsimp only
  simp only [wThAbs, wThSign] at *
  simp only [hw, haeq]
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 = sb0 at *
  have cmp20 := word_cmp hx (c := 0x4034000000000000) (by norm_num)
  have w20 : wordAbs 0x4034000000000000 = 20 := by unfold wordAbs; norm_num
  have cmp32 := word_cmp hx (c := 0x3fa0000000000000) (by norm_num)
  have w32 : wordAbs 0x3fa0000000000000 = 1 / 32 := by unfold wordAbs; norm_num
  have cmp27 := word_cmp hx (c := 0x3e40000000000000) (by norm_num)
  have w27 : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
  rw [w20] at cmp20
  rw [w32] at cmp32
  rw [w27] at cmp27
  rw [← va] at cmp20 cmp32 cmp27
  have g20 := ge_of_word hx (c := 0x4034000000000000) (by norm_num)
  have g32 := ge_of_word hx (c := 0x3fa0000000000000) (by norm_num)
  have g27 := ge_of_word hx (c := 0x3e40000000000000) (by norm_num)
  rw [w20, ← va] at g20
  rw [w32, ← va] at g32
  rw [w27, ← va] at g27
  have tiny : ∀ _ : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000,
      EndOK m cr (Real.tanh (val x)) (if cr then subStepM m false x else x) := fun h => by
    have l := cmp27.1 h
    rw [va] at l
    unfold EndOK
    cases cr
    · exact ⟨hx, thaTiny l.le⟩
    · exact Or.inr (th_tiny hm hx (h0 rfl) l)
  generalize ExecFloat.Binary.abs x = a at *
  by_cases h20 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTh20.toNat
  swap
  · rw [ite_eq_right h20]
    obtain ⟨far, lo, hi⟩ := th_far m (g20 h20) hσ htanh
    unfold EndOK
    cases cr
    · have e : |Real.tanh (val x)| = Real.tanh (val a) := by
        rw [htanh, abs_mul, hσ1, one_mul, abs_of_pos (lt_trans (by norm_num) lo)]
      exact faithful_near_one far (by rw [e]; exact lo) (by rw [e]; exact hi)
    · exact Or.inr far
  rw [ite_eq_left h20]
  have a20 : val a < 20 := cmp20.1 h20
  have a0 : 0 ≤ val a := by rw [va]; exact abs_nonneg _
  obtain ⟨fy, vy⟩ := addM_spec m fa fa (by
    refine le_trans ?_ th_big
    rw [abs_of_nonneg (add_nonneg a0 a0)]
    exact le_trans (add_le_add a20.le a20.le) (by norm_num))
  rw [← two_mul, roundAtM_of_onGrid m (onGrid_two_mul (onGrid_val fa))] at vy
  by_cases h32 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTh32.toNat
  swap
  · rw [ite_eq_right h32]
    exact thNf_mid m hm cr fy vy (g32 h32) a20 hσ1 sg htanh
  rw [ite_eq_left h32]
  by_cases h27 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wThNfT27.toNat
  · rw [ite_eq_left h27]; exact tiny h27
  · rw [ite_eq_right h27]
    exact thNf_small m hm cr fy vy (g27 h27) (cmp32.1 h32).le hσ1 sg htanh

/-- **`tanh` rounded, or NaN**, on `2^-1020 ≤ |x|`, `x` finite, in a directed mode. -/
theorem thNf_cr_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (h0 : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x|) :
    thNf m true x = altNaN64 ∨ IsRound m (Real.tanh (val x)) (thNf m true x) :=
  thNf_ok hm true hx fun _ => h0

/-- **Faithful** on every finite `x`, in a directed mode. -/
theorem thNf_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) :
    Fin64 (thNf m false x) ∧ |val (thNf m false x) - Real.tanh (val x)| ≤ ulp (Real.tanh (val x)) :=
  thNf_ok hm false hx (fun h => by cases h)

end Mathri.Sinh
