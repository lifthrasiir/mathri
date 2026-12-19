/-
The binary64 `tanh` program of every mode (`Mathri.Sinh.thaF`) is faithful in round-down,
round-up and round-toward-zero on `|x| < 19.06…` (`tha_spec`), path by path on `a = |x|`, with the
sign put back by negation:

* below `2^-27`, `x` itself (`thaTiny`, `tanh x` within `|x|³/2` of `x`);
* `Mathri.Sinh.thaPoly_spec` below `1/8`;
* `thaExp_spec` from `1/8` up: the kernel of `exp_cr` on `-2a` (`Mathri.Sinh.chaKer`), then
  `Mathri.Sinh.thaPh_spec`, `Mathri.Sinh.thaNDF_spec` and `Mathri.Sinh.thaDiv_spec`, with
  `tanh a = (1/2 - A)/(1/2 + A)`, `A = e^(-2a)/2`.
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhFn
public import Mathri.Exp.F64.CR.AnySpec
import Mathri.Sinh.F64.AnyMode.TanhPoly
import Mathri.Sinh.F64.AnyMode.TanhDiv
import Mathri.Sinh.F64.AnyMode.TanhND
import Mathri.Sinh.F64.AnyMode.CoshSpec
import Mathri.Sinh.F64.AnyMode.CoshPath
import Mathri.Real.Tanh
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (E64eWords Ef64Inst acKer)

set_option exponentiation.threshold 2000

/-! ## The exp path -/

/-- `e^(-2a)/2 ≥ 2^-60` for `a ≤ 20`. -/
private theorem tha_A0 {a : ℝ} (h1 : a ≤ 20) : 1 / 2 ^ 60 ≤ Real.exp (-(2 * a)) / 2 := by
  have e1 : Real.exp (2 * a) ≤ 2 ^ 58 := by
    rw [two_pow_exp]; exact Real.exp_le_exp.2 (by push_cast; linarith only [log2_gt', h1])
  have e2 : Real.exp (-(2 * a)) * Real.exp (2 * a) = 1 := by rw [← Real.exp_add]; simp
  have e3 := Real.exp_pos (2 * a)
  have e4 := Real.exp_pos (-(2 * a))
  have : 1 / 2 ^ 58 ≤ Real.exp (-(2 * a)) := by
    rw [div_le_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left e1 e4.le
    linarith only [this, e2]
  linarith only [this]

set_option maxHeartbeats 1000000 in
/-- **The exp path is faithful** on `1/8 ≤ a ≤ 20`. -/
theorem thaExp_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {a : Binary64} (fa : Fin64 a) (h0 : 1 / 8 ≤ val a) (h1 : val a ≤ 20) :
    Fin64 (thaExp E m a) ∧ |val (thaExp E m a) - Real.tanh (val a)| ≤ ulp (Real.tanh (val a)) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨fs, vs⟩ := addM_exact m fa fa (by
      rw [← two_mul, abs_mul, abs_of_pos ha0]; norm_num; linarith only [h1])
    (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fa))
  have fx := neg_fin fs
  have vx : val (-(ExecFloat.Binary.add a a m)) = -(2 * val a) := by rw [val_neg fs, vs]; ring
  obtain ⟨ie, hsc, fth, ffl, t1, t2, hfl, hK⟩ := chaKer hI m fx (by
    rw [vx, abs_neg, abs_of_pos (by linarith only [ha0])]; linarith only [h1])
  rw [vx] at hK
  set A := Real.exp (-(2 * val a)) / 2 with hAd
  have hA : Real.exp (-(2 * val a)) * 2 ^ (-ie) * 2 ^ (ie - 1) = A := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), show -ie + (ie - 1) = (-1 : ℤ) by ring, zpow_neg_one,
      hAd]
    ring
  have hA0 : 1 / 2 ^ 60 ≤ A := tha_A0 h1
  have hA1 : A ≤ 3903 / 10000 := by
    have := exp_m2a_le h0; rw [neg_mul] at this; rw [hAd]; linarith only [this]
  obtain ⟨k1, k2⟩ := ker_range t1 t2 hfl hK
  have hQ := two_zpow_pos (ie - 1)
  have hie1 : -60 ≤ ie := by
    by_contra hc
    have : (2 : ℝ) ^ (ie - 1) ≤ 2 ^ (-62 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul k2 this hQ.le (by norm_num)
    rw [hA] at this; norm_num at this; linarith only [this, hA0]
  have hie2 : ie ≤ 1 := by
    by_contra hc
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (ie - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul k1 this (by norm_num) (by linarith only [k1])
    rw [hA] at this; norm_num at this; linarith only [this, hA1]
  obtain ⟨fPh, fPl, p0, p1, pl, pV⟩ :=
    thaPh_spec m hsc hie1 hie2 fth ffl t1 t2 hfl hK hA hA0 hA1
  obtain ⟨fnh, fnl, fdh, fdl, d1, d2, n0, n1, anl, adl, hR, hT9⟩ :=
    thaNDF_spec m fPh fPl p0 p1 pl (by linarith only [hA0]) hA1 pV
  have hT : Real.tanh (val a) = (1 / 2 - A) / (1 / 2 + A) := by
    rw [tanh_exp, hAd, neg_mul]
  rw [hT]
  unfold thaExp
  dsimp only
  rw [thaND_eq]
  exact thaDiv_spec hm fnh fnl fdh fdl d1 d2 n0 n1 anl adl hR hT9

/-! ## The program -/

private theorem wordAbs_t3'' : wordAbs 0x3fc0000000000000 = 1 / 8 := by unfold wordAbs; norm_num
private theorem wordAbs_t27 : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by
  unfold wordAbs; norm_num
private theorem wordAbs_tany : wordAbs 0x40330fc1931f09ca = 2682674314446053 / 2 ^ 47 := by
  unfold wordAbs; norm_num

/-- An odd function's bound at `|v|` gives it at `v`, with the sign put back. -/
private theorem tanh_odd' {v r : ℝ} (h : |r - Real.tanh (|v|)| ≤ ulp (Real.tanh (|v|))) :
    (0 ≤ v → |r - Real.tanh v| ≤ ulp (Real.tanh v)) ∧
      (v ≤ 0 → |-r - Real.tanh v| ≤ ulp (Real.tanh v)) := by
  refine ⟨fun hv => by rwa [abs_of_nonneg hv] at h, fun hv => ?_⟩
  rw [abs_of_nonpos hv, Real.tanh_neg, ulp_neg] at h
  rwa [show -r - Real.tanh v = -(r - -Real.tanh v) by ring, abs_neg]

/-- Below `2^-27`, `x` is within an ulp of `tanh x`. -/
theorem thaTiny {x : ℝ} (h : |x| ≤ 1 / 2 ^ 27) : |x - Real.tanh x| ≤ ulp (Real.tanh x) := by
  have ht := tanh_tiny (h.trans (by norm_num))
  have h2 : |x| ^ 2 ≤ 1 / 2 ^ 54 := by
    calc |x| ^ 2 ≤ (1 / 2 ^ 27) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h 2
      _ = 1 / 2 ^ 54 := by norm_num
  have h3 : |x| ^ 3 ≤ |x| * (1 / 2 ^ 54) := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg x)
  have tri := abs_sub_abs_le_abs_sub x (Real.tanh x)
  have ht' : |x - Real.tanh x| ≤ |x| ^ 3 / 2 := by rw [abs_sub_comm]; exact ht
  have hu := ulp_ge (Real.tanh x)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  linarith only [ht', h3, tri, abs_nonneg x, hu]

/-- The paths on `a = |x|` from `2^-27` up, as in `Mathri.Sinh.thaF`. -/
noncomputable def thaR (E : E64eWords) (m : Mode) (a : Binary64) (ax : BitVec 64) : Binary64 :=
  if ax.toNat < wT3.toNat then thaPoly m a else thaExp E m a

/-- The paths on `a = |x|` from `2^-27` up, within an ulp of `tanh a`. -/
private theorem thaR_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x)
    (hxa : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca)
    (h27 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000) :
    Fin64 (thaR E m (ExecFloat.Binary.abs x)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask)) ∧
    |val (thaR E m (ExecFloat.Binary.abs x)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask)) -
        Real.tanh (|val x|)| ≤ ulp (Real.tanh (|val x|)) := by
  have hw := word64_abs_toNat x
  have fa := abs_fin hx
  have va := val_abs hx
  have g27 := ge_of_word hx (c := 0x3e40000000000000) (by norm_num) h27
  rw [wordAbs_t27] at g27
  have l1 := (word_cmp hx (c := 0x40330fc1931f09ca) (by norm_num)).1 hxa
  rw [wordAbs_tany] at l1
  unfold thaR
  rw [← va]
  by_cases h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT3.toNat
  · have h3' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat < wT3.toNat := by
      simp only [wAbsMask]; rw [hw]; exact h3
    rw [ite_eq_left h3']
    have := (word_cmp hx (c := 0x3fc0000000000000) (by norm_num)).1 h3
    rw [wordAbs_t3''] at this
    exact thaPoly_spec hm fa (by rw [va]; exact g27) (by rw [va]; exact this)
  have h3' : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat < wT3.toNat := by
    simp only [wAbsMask]; rw [hw]; exact h3
  rw [ite_eq_right h3']
  have g3 := ge_of_word hx (c := 0x3fc0000000000000) (by norm_num) h3
  rw [wordAbs_t3''] at g3
  exact thaExp_spec hI hm fa (by rw [va]; exact g3) (by rw [va]; linarith only [l1])

/-- **Faithful in round-down, round-up and round-toward-zero** on `|x| < 19.06…`. -/
theorem tha_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x)
    (hxa : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca) :
    Fin64 (thaF E m x) ∧ |val (thaF E m x) - Real.tanh (val x)| ≤ ulp (Real.tanh (val x)) := by
  have hw := word64_abs_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  unfold thaF
  dsimp only
  by_cases h27 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT27.toNat
  · have h27' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat <
        wT27.toNat := by simp only [wAbsMask] at *; rw [hw]; exact h27
    rw [ite_eq_left h27']
    have := (word_cmp hx (c := 0x3e40000000000000) (by norm_num)).1 h27
    rw [wordAbs_t27] at this
    exact ⟨hx, thaTiny this.le⟩
  have h27' : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat <
      wT27.toNat := by simp only [wAbsMask] at *; rw [hw]; exact h27
  rw [ite_eq_right h27']
  have hax : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat : Binary64) =
      ExecFloat.Binary.abs x := by simp only [wAbsMask]; rw [hw, haeq]
  rw [hax, show (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat < wT3.toNat
      then thaPoly m (ExecFloat.Binary.abs x) else thaExp E m (ExecFloat.Binary.abs x)) =
      thaR E m (ExecFloat.Binary.abs x) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask)
      from rfl]
  obtain ⟨fr, er⟩ := thaR_spec hI hm hx hxa h27
  obtain ⟨o1, o2⟩ := tanh_odd' er
  obtain ⟨hs0, hs1, -, -⟩ := val_word_sign x hx
  have hsg : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    word64_toNat x
  rw [hsg, show wSignB.toNat = 2 ^ 63 from rfl]
  split_ifs with hs
  · exact ⟨fr, o1 (hs0 hs)⟩
  · exact ⟨neg_fin fr, by rw [val_neg fr]; exact o2 (hs1 (by omega))⟩

end Mathri.Sinh
