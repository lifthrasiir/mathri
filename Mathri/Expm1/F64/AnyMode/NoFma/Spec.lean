/-
The FMA-free program of the binary64 `expm1` of the directed modes is faithful on every finite `x`
below `1024·log 2` (`Mathri.Expm1.emNf_spec`), and `+∞` above (`emNf_ovf`).
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Fn
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.Expm1.F64.AnyMode.NoFma.Big
import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
import Mathri.Real.Exp2
import Mathri.F64.Mode
import Mathri.F64.Ops
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Sign
import Mathri.F64.Abs
import Mathri.F64.TinyStep
import Mathri.F64.SignBit

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem bigNf_arm (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 708) (h16 : 1 / 16 ≤ |val x|) (hfar : ¬ wFarE.toNat < (ux64 x).toNat) :
    ∃ (ie : ℤ) (V δ : ℝ), ArmOK (expArmNf m x (acKerNf m x).1 (acKerNf m x).2.1 (acKerNf m x).2.2)
      V δ ie ∧ Real.exp (val x) - 1 = V * 2 ^ ie := by
  obtain ⟨ie, hie1, hie2, hsc, fth, ffl, h1, h2, hfl, hv⟩ := acKerNf_spec m hx hxa
  have hw := toNatBits_lt64 x
  rw [ux_toNat, show wFarE.toNat = 0xc043ffffffffffff from rfl] at hfar
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  set T := Real.exp (val x) with hTd
  have hT : T * 2 ^ (-ie) = (2 : ℝ) ^ (val x / Real.log 2 - ie) := by
    rw [hTd, Mathri.Real.exp_eq_two_rpow, sub_eq_add_neg, Mathri.Real.two_rpow_add,
      ← Real.rpow_intCast]
    norm_num
  have hlow : -40 ≤ val x := by
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · linarith only [s1 hs]
    · have h40 := (abs_cmp hx (c := 0x4044000000000000) (by norm_num)
        (show wordAbs 0x4044000000000000 = 40 by unfold wordAbs; norm_num)).1 (by omega)
      linarith only [(abs_lt.1 h40).1]
  have hT0 : 1 / 2 ^ 60 ≤ T := by
    have a : Real.exp (-40) ≤ T := Real.exp_le_exp.2 hlow
    refine le_trans ?_ a
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
    have e1 := Real.exp_one_lt_d9
    have : Real.exp 40 = Real.exp 1 ^ 40 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [e1] :
      Real.exp 1 ≤ 2719 / 1000) 40) (by norm_num)
  have e16 : Real.exp (1 / 16) ≥ 17 / 16 := by
    have := Real.add_one_le_exp (1 / 16 : ℝ); linarith only [this]
  have hsign : wSignM.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat ↔
      2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
    rw [show wSignM.toNat = 2 ^ 63 - 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    omega
  have h2' : |val (acKerNf m x).1 + val (acKerNf m x).2.1 - T * 2 ^ (-ie)| ≤
      27 * val (acKerNf m x).1 / 2 ^ 66 := by
    rw [hT]; linarith only [hv, h1]
  obtain ⟨δ, H⟩ := expArmNf_spec m (x := x) (T := T) hie1 hie2 hsc fth ffl h1 h2 hfl h2' hT0
    (fun h => by
      have hx0 := s2 (hsign.1 h)
      rw [abs_of_nonpos hx0] at h16
      have a : T ≤ Real.exp (-(1 / 16)) := Real.exp_le_exp.2 (by linarith only [h16])
      refine a.trans ?_
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith only [e16])
    (fun h => by
      have hx0 := s1 (by rw [hsign] at h; omega)
      rw [abs_of_nonneg hx0] at h16
      have a : Real.exp (1 / 16) ≤ T := Real.exp_le_exp.2 h16
      linarith only [a, e16])
  refine ⟨ie, _, δ, H, ?_⟩
  rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]

/-! ## The ends -/

/-- `e^x - 1 ≈ x` for `|x| ≤ 2^-53`. -/
private theorem tinyNf_spec {x : ℝ} (h : |x| ≤ 1 / 2 ^ 53) :
    |x - (Real.exp x - 1)| ≤ ulp (Real.exp x - 1) := by
  set V := Real.exp x - 1 with hV
  have h2 := Real.exp_bound (x := x) (h.trans (by norm_num)) (n := 2) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one, show Real.exp x = V + 1 by rw [hV]; ring] at h2
  norm_num at h2
  rw [show V + 1 - (1 + x) = V - x by ring] at h2
  have hsq : x ^ 2 ≤ |x| * (1 / 2 ^ 53) := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have h3 : |x| * (3 / 4) ≤ |V| := by
    have := abs_sub_abs_le_abs_sub x V
    rw [abs_sub_comm x] at this
    have h4 : |x| * (1 / 2 ^ 53) * (3 / 4) ≤ |x| * (1 / 4) := by
      have := abs_nonneg x
      linarith only [this]
    linarith only [this, h2, hsq, h4]
  have h4 := ulp_ge V
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h4
  rw [abs_sub_comm]
  linarith only [h2, hsq, h3, h4]

/-- The far end, `x ≤ -40`. -/
theorem farNf_spec (m : Mode) {t : ℝ} (ht : t ≤ -40) :
    Fin64 (emNfFar m) ∧ val (emNfFar m) = Model.roundAt F64.fmt (Real.exp t - 1) m ∧
      |val (emNfFar m) - (Real.exp t - 1)| ≤ ulp (Real.exp t - 1) := by
  obtain ⟨fa, va⟩ : Fin64 (d64 wM40) ∧ val (d64 wM40) = -40 := by
    obtain ⟨f, v⟩ := of_decodes (w := wM40) (q := -40) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fn, vn⟩ : Fin64 (d64 wNegFar) ∧ val (d64 wNegFar) = -(1 / 2 ^ 100) := by
    obtain ⟨f, v⟩ := of_decodes (w := wNegFar) (q := -(1 / 2 ^ 100)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fo, vo⟩ : Fin64 (d64 wMOne) ∧ val (d64 wMOne) = -1 := by
    obtain ⟨f, v⟩ := of_decodes (w := wMOne) (q := -1) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨-, ev, e⟩ := far_spec (m := m) (x := d64 wM40) (T := Real.exp t) fa
    (by rw [va]; norm_num) (by rw [va]; norm_num) (Real.exp_pos _) (exp_small ht)
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ (7 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hp : (-40 : ℝ) * -(1 / 2 ^ 100) = 40 / 2 ^ 100 := by ring
  have hpa : |(40 : ℝ) / 2 ^ 100| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; norm_num
  have hg : OnGrid ((40 : ℝ) / 2 ^ 100) := by
    have := onGrid_of_int 40 (-100) (by norm_num) (by norm_num)
    rwa [show ((40 : ℤ) : ℝ) * 2 ^ (-100 : ℤ) = 40 / 2 ^ 100 by norm_num] at this
  obtain ⟨fp, vp⟩ := mulM_exact m fa fn
    (by rw [va, vn, hp]; exact hpa.trans (le_trans (by norm_num) big))
    (by rw [va, vn, hp]; exact hg)
  rw [va, vn, hp] at vp
  have hs : |(40 : ℝ) / 2 ^ 100 + -1| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_one]; linarith only [hpa]
  obtain ⟨f, v⟩ := addM_spec m fp fo (by rw [vp, vo]; exact hs.trans (le_trans (by norm_num) big))
  obtain ⟨-, v'⟩ := Mathri.F64.fmaM_val m fa fn fo (by
    rw [va, vn, vo, hp]; exact hs.trans (le_trans (by norm_num) big))
  refine ⟨f, ?_⟩
  unfold emNfFar
  rw [v, vp, vo]
  rw [v', va, vn, vo, hp] at e ev
  exact ⟨ev, e⟩

/-- The overflow's result is `+∞`. -/
theorem emNfOvf_eq (m : Mode) : emNfOvf m = inf64 := by
  cases m <;> decide +kernel

/-! ## The program -/

private theorem wordNf_tiny : wordAbs 0x3ca0000000000001 = 1 / 2 ^ 53 * (1 + 1 / 2 ^ 52) := by
  unfold wordAbs; norm_num

private theorem wordNf_top : wordAbs 0x40862e42fefa39ef = 6243314768165359 / 2 ^ 43 := by
  unfold wordAbs; norm_num

private theorem wordNf_next : wordAbs 0x40862e42fefa39f0 = 6243314768165360 / 2 ^ 43 := by
  unfold wordAbs; norm_num

/-- **The faithful program** in the directed modes: below `1024·log 2` within an ulp, `+∞` above. -/
theorem emNf_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) :
    (val x < 1024 * Real.log 2 → Fin64 (emNfF m x) ∧
        |val (emNfF m x) - (Real.exp (val x) - 1)| ≤ ulp (Real.exp (val x) - 1)) ∧
      (1024 * Real.log 2 ≤ val x → emNfF m x = inf64) := by
  have l1 := Real.log_two_gt_d9
  have h16 := abs_cmp hx (c := wPolyA.toNat) (T := 1 / 16) (by decide)
    (by unfold wordAbs; norm_num [show wPolyA.toNat = 0x3fb0000000000000 from rfl])
  have h53 := abs_cmp hx (c := wNfTiny.toNat) (T := 1 / 2 ^ 53 * (1 + 1 / 2 ^ 52)) (by decide)
    (by rw [show wNfTiny.toNat = 0x3ca0000000000001 from rfl, wordNf_tiny])
  have h708 := abs_cmp hx (c := wNf708.toNat) (T := 708) (by decide)
    (by unfold wordAbs; norm_num [show wNf708.toNat = 0x4086200000000000 from rfl])
  have low : ∀ y : ℝ, |y| ≤ 708 → y < 1024 * Real.log 2 := fun y h => by
    linarith only [le_abs_self y, h, l1]
  have hw := toNatBits_lt64 x
  unfold emNfF
  rw [abs_word]
  split_ifs with hp ht hf hb hv
  · have h := h53.1 ht
    have hx53 : |val x| ≤ 1 / 2 ^ 53 := by
      have := word_cmp hx (c := 0x3ca0000000000000) (by norm_num)
      have e : wordAbs 0x3ca0000000000000 = 1 / 2 ^ 53 := by unfold wordAbs; norm_num
      rw [show wNfTiny.toNat = 0x3ca0000000000001 from rfl] at ht
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with c | c
      · exact e ▸ (this.1 c).le
      · exact e ▸ (this.2.1 c).le
    have hlt := low (val x) (hx53.trans (by norm_num))
    exact ⟨fun _ => ⟨hx, tinyNf_spec hx53⟩, fun h => absurd hlt (not_lt.2 h)⟩
  · have a := h53.2 ht
    have hlo : 1 / 2 ^ 60 ≤ |val x| := le_trans (by norm_num) a
    have hlt := low (val x) ((h16.1 hp).le.trans (by norm_num))
    exact ⟨fun _ => polyNfFix_spec hm hx hlo (h16.1 hp).le, fun h => absurd hlt (not_lt.2 h)⟩
  · rw [ux_toNat, show wFarE.toNat = 0xc043ffffffffffff from rfl] at hf
    have h40 := (abs_cmp hx (c := 0x4044000000000000) (by norm_num)
      (show wordAbs 0x4044000000000000 = 40 by unfold wordAbs; norm_num)).2 (by omega)
    have h0 := (val_word_sign x hx).2.1 (by omega)
    rw [abs_of_nonpos h0] at h40
    have hlt : val x < 1024 * Real.log 2 := by linarith only [h0, l1]
    have F := farNf_spec m (t := val x) (by linarith only [h40])
    exact ⟨fun _ => ⟨F.1, F.2.2⟩, fun h => absurd hlt (not_lt.2 h)⟩
  · have hxa := h708.1 hb
    have hlt := low (val x) hxa.le
    obtain ⟨ie, V, δ, H, hv⟩ := bigNf_arm m hx hxa (h16.2 hp) hf
    exact ⟨fun _ => armFix_spec hm H hv, fun h => absurd hlt (not_lt.2 h)⟩
  all_goals
    have a := h708.2 hb
    rw [ux_toNat, show wFarE.toNat = 0xc043ffffffffffff from rfl] at hf
    rw [show wNf708.toNat = 0x4086200000000000 from rfl] at hb
  · rw [ux_toNat, show wNfTop.toNat = 0x40862e42fefa39ef from rfl] at hv
    have hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
    have h0 := (val_word_sign x hx).1 hpos
    rw [abs_of_nonneg h0] at a
    have hn := (abs_cmp hx (c := 0x40862e42fefa39f0) (by norm_num) wordNf_next).2 (by omega)
    rw [abs_of_nonneg h0] at hn
    have hge : 1024 * Real.log 2 ≤ val x := by
      have h2 := (Mathri.Real.ln2_mem).2
      have : (1024 : ℝ) * Mathri.Real.ln2Hi ≤ 6243314768165360 / 2 ^ 43 := by
        norm_num [Mathri.Real.ln2Hi]
      linarith only [hn, h2, this]
    exact ⟨fun h => absurd hge (not_le.2 h), fun _ => emNfOvf_eq m⟩
  · rw [ux_toNat, show wNfTop.toNat = 0x40862e42fefa39ef from rfl] at hv
    have hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
    have h0 := (val_word_sign x hx).1 hpos
    rw [abs_of_nonneg h0] at a
    have c := word_cmp hx (c := 0x40862e42fefa39ef) (by norm_num)
    have hle : val x ≤ 6243314768165359 / 2 ^ 43 := by
      refine (le_abs_self _).trans ?_
      rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x40862e42fefa39ef by
        omega) with d | d
      · exact wordNf_top ▸ (c.1 d).le
      · exact wordNf_top ▸ (c.2.1 d).le
    have htop : val x + 1 / 2 ^ 46 ≤ 1024 * Real.log 2 := by
      have h2 := (Mathri.Real.ln2_mem).1
      have : (6243314768165359 : ℝ) / 2 ^ 43 + 1 / 2 ^ 46 ≤ 1024 * Mathri.Real.ln2Lo := by
        norm_num [Mathri.Real.ln2Lo]
      linarith only [hle, h2, this]
    have hlt : val x < 1024 * Real.log 2 := by
      have : (0 : ℝ) < 1 / 2 ^ 46 := by positivity
      linarith only [htop, this]
    exact ⟨fun _ => sqNf_spec hm hx a htop rfl, fun h => absurd hlt (not_lt.2 h)⟩

/-- **The correctly rounding program**: NaN, or `e^x - 1` rounded in the mode, on
`2^-1020 ≤ |x|`, finite. -/
theorem emNfCR_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (hx0 : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x|) :
    emNfCRF m x = altNaN64 ∨ IsRound m (Real.exp (val x) - 1) (emNfCRF m x) := by
  have h16 := abs_cmp hx (c := wPolyA.toNat) (T := 1 / 16) (by decide)
    (by unfold wordAbs; norm_num [show wPolyA.toNat = 0x3fb0000000000000 from rfl])
  have h54 := abs_cmp hx (c := wNfCRTiny.toNat) (T := 1 / 2 ^ 54) (by decide)
    (by unfold wordAbs; norm_num [show wNfCRTiny.toNat = 0x3c90000000000000 from rfl])
  have h708 := abs_cmp hx (c := wNf708.toNat) (T := 708) (by decide)
    (by unfold wordAbs; norm_num [show wNf708.toNat = 0x4086200000000000 from rfl])
  unfold emNfCRF
  rw [abs_word]
  split_ifs with hp ht hf hb
  · have h := h54.1 ht
    have hx0' : val x ≠ 0 := abs_pos.1 ((two_zpow_pos (-1020)).trans_le hx0)
    have ha : 0 < |val x| := abs_pos.2 hx0'
    set X := val x with hX
    have hstep : ExecFloat.Binary.add x (d64 wTinyStep) m =
        subStepM m (decide (0 < X)) x := by
      unfold subStepM stepM
      congr 1
      have hw := toNatBits_lt64 x
      obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
      have e : ∀ b : Bool, (b = true ↔ ExecFloat.Binary.toNatBits x < 2 ^ 63) →
          (ExecFloat.Binary.ofNatBits (stepW b (BitVec.ofNat 64
            (ExecFloat.Binary.toNatBits x)) 1).toNat : Binary64) = d64 wTinyStep := by
        intro b hb
        have hlt : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) < 0x8000000000000000#64 ↔
            ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
          rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]; rfl
        unfold d64 wTinyStep
        congr 1
        cases b
        · have h' : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) < 0x8000000000000000#64 :=
            fun c => Bool.false_ne_true (hb.2 (hlt.1 c))
          have : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) ^^^ 0x8000000000000000#64) <
              0x8000000000000000#64 := (xor_sign_lt_iff64 _).2 h'
          unfold stepW
          rw [ite_eq_right Bool.false_ne_true, and_sign_lt _ this]
          rfl
        · unfold stepW
          rw [ite_eq_left rfl, and_sign_lt _ (hlt.2 (hb.1 rfl))]
          rfl
      refine (e _ ?_).symm
      rw [decide_eq_true_eq]
      constructor
      · intro h0
        by_contra hc
        exact absurd (s2 (not_lt.1 hc)) (not_le.2 h0)
      · intro h0
        exact lt_of_le_of_ne (s1 h0) hx0'.symm
    right
    rw [hstep]
    have hb1 := Real.exp_bound (x := X) (h.le.trans (by norm_num)) (n := 2) (by norm_num)
    have hb2 := Real.exp_bound (x := X) (h.le.trans (by norm_num)) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hb1 hb2
    have hsq : X ^ 2 = |X| * |X| := by rw [← sq_abs, sq]
    have hcube : |X| ^ 3 = |X| * |X| * |X| := by ring
    have hle : |X| * |X| ≤ |X| * (1 / 2 ^ 54) := mul_le_mul_of_nonneg_left h.le ha.le
    have hpos : 0 < Real.exp X - 1 - X := by
      have := Real.add_one_lt_exp hx0'
      linarith only [this]
    refine subStepM_isRound hm hx hx0 ?_ ?_ ?_
    · rw [← hX]
      exact h.le.trans (le_trans (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 2 ^ (0 : ℤ))
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    · rw [← hX]
      refine mul_pos hpos ?_
      by_cases h0 : 0 < X
      · rw [ite_eq_left (decide_eq_true h0)]; exact h0
      · rw [ite_eq_right (by rw [decide_eq_false h0]; exact Bool.false_ne_true)]
        exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h0) hx0')
    · rw [← hX, abs_of_pos hpos]
      have : Real.exp X - 1 - X ≤ 3 / 4 * (|X| * |X|) := by
        have := (le_abs_self _).trans hb1
        rw [hsq] at this
        linarith only [this]
      have hp0 : 0 ≤ |X| * (1 / 2 ^ 54) := mul_nonneg ha.le (by positivity)
      linarith only [this, hle, hp0]
  · have a := h54.2 ht
    exact polyNfZw_spec m hx (le_trans (by norm_num) a) (h16.1 hp).le
  · rw [ux_toNat, show wFarE.toNat = 0xc043ffffffffffff from rfl] at hf
    have h40 := (abs_cmp hx (c := 0x4044000000000000) (by norm_num)
      (show wordAbs 0x4044000000000000 = 40 by unfold wordAbs; norm_num)).2 (by
        have := toNatBits_lt64 x
        omega)
    have h0 := (val_word_sign x hx).2.1 (by omega)
    rw [abs_of_nonpos h0] at h40
    obtain ⟨f, v, -⟩ := farNf_spec m (t := val x) (by linarith only [h40])
    refine Or.inr (isRound_fin f v ?_)
    have he : Real.exp (val x) ≤ 1 / 2 := by
      have a : Real.exp (val x) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith only [h40])
      refine a.trans ?_
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this])
    have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 := by
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [abs_sub_comm]
    exact h900.trans (le_trans (by linarith only [he]) (le_abs_self _))
  · obtain ⟨ie, V, δ, H, hv⟩ := bigNf_arm m hx (h708.1 hb) (h16.2 hp) hf
    exact armZw_spec m H hv
  · exact Or.inl rfl

/-- `±0` is kept. -/
theorem emNf_zero (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) : emNfF m x = x := by
  have h53 := abs_cmp hx (c := wNfTiny.toNat) (T := 1 / 2 ^ 53 * (1 + 1 / 2 ^ 52)) (by decide)
    (by rw [show wNfTiny.toNat = 0x3ca0000000000001 from rfl, wordNf_tiny])
  have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wNfTiny.toNat := by
    by_contra h
    have := h53.2 h
    rw [h0, abs_zero] at this
    exact absurd this (not_le.2 (by positivity))
  unfold emNfF
  rw [abs_word, ite_eq_left (lt_trans ht (by decide)), ite_eq_left ht]

end Mathri.Expm1
