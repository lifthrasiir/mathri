/-
Proofs of the ends of `Mathri.Expm1.F64.M1Wide` that round once or test the rounding, for a kernel within
`ε·t` of `b^x` (`M1W`):

* `m1E_spec`: `A + e = t - 1`;
* `m1Mac_spec`: `t·q + c` with its rounding, or two;
* `m1WCR_spec`: the rounding test, for `t ≥ 2^-37` (below, the rounding of `e` at the scale of `-1`
  would pass `D·t`);
* `m1WP_faithful`: with no test.
-/
module

public import Mathri.Expm1.F64.M1Wide
public import Mathri.F64.Ops
public import Mathri.F64.Scale
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.TwoSum
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The proofs -/

/-- What the kernel promises for `Y = b^x - 1`: `t + t·q` within `ε·t` of `b^x`. -/
structure M1W (t q : Binary64) (Y ε : ℝ) : Prop where
  ft : Fin64 t
  fq : Fin64 q
  t0 : 0 < val t
  t2 : val t ≤ 2 ^ 1000
  hq : |val q| ≤ 679 / 10 ^ 6
  hV : |val t * val q + val t - (Y + 1)| ≤ ε * val t

private theorem subB {a b : Binary64} {A B : ℝ} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ A)
    (hb : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 1010) : Fin64 (a - b) ∧ |val (a - b)| ≤ 2 * (A + B) + 1 := by
  have h : |val a - val b| ≤ A + B := (abs_sub _ _).trans (add_le_add ha hb)
  have f := sub_fin fa fb (h.trans (hAB.trans (by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  refine ⟨f, ?_⟩
  have e := weaken_η (roundAt_err (val a - val b))
  rw [← sub_val f] at e
  have := abs_le_of_sub e
  have h0 := (abs_nonneg _).trans h
  norm_num at this ⊢; linarith only [this, h, h0]

private theorem addB {a b : Binary64} {A B : ℝ} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ A)
    (hb : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 1010) : Fin64 (a + b) := by
  have h : |val a + val b| ≤ A + B := (abs_add_le _ _).trans (add_le_add ha hb)
  exact add_fin fa fb (h.trans (hAB.trans (by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))))

/-- `a + b` with its rounding (`Mathri.F64.rn_add` up to `2^1010`). -/
theorem rnW_add {a b : Binary64} {A B : ℝ} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ A)
    (hb : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 1010) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 53 * |val a + val b| + 1 / 2 ^ 200 := by
  have f := addB fa fb ha hb hAB
  refine ⟨f, ?_⟩
  have e := roundAt_err (val a + val b)
  rw [← add_val f, u_val] at e
  linarith only [e, η_le]

theorem rnW_sub {a b : Binary64} {A B : ℝ} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ A)
    (hb : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 1010) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ 1 / 2 ^ 53 * |val a - val b| + 1 / 2 ^ 200 := by
  have f := (subB fa fb ha hb hAB).1
  refine ⟨f, ?_⟩
  have e := roundAt_err (val a - val b)
  rw [← sub_val f, u_val] at e
  linarith only [e, η_le]

private theorem big1010 : (2 : ℝ) ^ 1010 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem rnW_mul {a b : Binary64} {A : ℝ} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a * val b| ≤ A)
    (hA : A ≤ 2 ^ 1010) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ 1 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 200 := by
  have f := mul_fin fa fb (ha.trans (hA.trans big1010))
  refine ⟨f, ?_⟩
  have e := roundAt_err (val a * val b)
  rw [← mul_val f, u_val] at e
  linarith only [e, η_le]

private theorem rnW_fma {a b c : Binary64} {A : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ha : |val a * val b + val c| ≤ A) (hA : A ≤ 2 ^ 1010) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧ |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
      1 / 2 ^ 53 * |val a * val b + val c| + 1 / 2 ^ 200 := by
  have f := fma_fin fa fb fc (ha.trans (hA.trans big1010))
  refine ⟨f, ?_⟩
  have e := roundAt_err (val a * val b + val c)
  rw [← fma_val f, u_val] at e
  linarith only [e, η_le]

/-- `A = t - 1` and its error `e`. -/
theorem m1E_spec {t : Binary64} (ft : Fin64 t) (t0 : 0 < val t) (t2 : val t ≤ 2 ^ 1000) :
    Fin64 (t + d64 wM1) ∧ Fin64 (m1E t (t + d64 wM1)) ∧
      val (t + d64 wM1) + val (m1E t (t + d64 wM1)) = val t - 1 ∧
      |val (m1E t (t + d64 wM1))| ≤ |val t - 1| / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (t + d64 wM1)| ≤ 2 ^ 1001 := by
  obtain ⟨f1, v1⟩ : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel); exact_mod_cast this
  have h1 : |val (d64 wM1)| ≤ 1 := by rw [v1]; norm_num
  have hta : |val t| ≤ 2 ^ 1000 := by rw [abs_of_pos t0]; exact t2
  have fA := addB ft f1 hta h1 (by norm_num)
  have eA := weaken_η (roundAt_err (val t + val (d64 wM1)))
  rw [← add_val fA, v1, ← sub_eq_add_neg] at eA
  have hA : |val (t + d64 wM1)| ≤ 2 ^ 1001 := by
    have a1 := abs_le_of_sub eA
    have a2 : |val t - 1| ≤ 2 ^ 1000 := by
      rw [abs_le]; constructor <;> norm_num at t2 ⊢ <;> linarith only [t0, t2]
    norm_num at a1 a2 ⊢; linarith only [a1, a2]
  obtain ⟨g1, b1⟩ := subB fA ft hA hta (by norm_num)
  obtain ⟨g2, b2⟩ := subB fA g1 hA b1 (by norm_num)
  obtain ⟨g3, b3⟩ := subB ft g2 hta b2 (by norm_num)
  obtain ⟨g4, b4⟩ := subB f1 g1 h1 b1 (by norm_num)
  have g5 := addB g3 g4 b3 b4 (by norm_num)
  have h := twoSum_real (onGrid_val ft) (onGrid_val f1)
  simp only at h
  rw [← add_val fA, ← sub_val g1, ← sub_val g2, ← sub_val g3, ← sub_val g4, ← add_val g5] at h
  have h : val (m1E t (t + d64 wM1)) = val t + val (d64 wM1) - val (t + d64 wM1) := h
  rw [v1] at h
  refine ⟨fA, g5, by rw [h]; ring, ?_, hA⟩
  rw [h, abs_sub_comm, ← sub_eq_add_neg]
  refine eA.trans (le_of_eq ?_)
  norm_num; ring

/-- The error of `m1Mac`, in units of `2^-53·t`. -/
def macβ (fma : Bool) : ℚ := if fma then 6791 / 10 ^ 7 else 13583 / 10 ^ 7

/-- `t·q + c`. -/
theorem m1Mac_spec (fma : Bool) {t q c : Binary64} (ft : Fin64 t) (fq : Fin64 q) (fc : Fin64 c)
    (ht0 : 0 < val t) (t2 : val t ≤ 2 ^ 1000) (hq : |val q| ≤ 679 / 10 ^ 6)
    (hc : |val c| ≤ 2 ^ 1000) :
    Fin64 (m1Mac fma t q c) ∧ |val (m1Mac fma t q c) - (val t * val q + val c)| ≤
      (macβ fma * val t + |val c|) / 2 ^ 53 + 1 / 2 ^ 198 := by
  have hm : |val t * val q| ≤ 679 / 10 ^ 6 * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht0.le
  have hN : 4 * (2 : ℝ) ^ 1000 + 4 ≤ 2 ^ 1010 := by norm_num
  have hN1 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 1000 = N at t2 hc hN hN1
  cases fma
  · obtain ⟨fp, ep⟩ := rnW_mul ft fq hm (by linarith only [t2, hN, hN1, ht0])
    have hp : |val (t * q)| ≤ 67901 / 10 ^ 8 * val t + 1 / 2 ^ 200 := by
      have := abs_le_of_sub ep; norm_num at this hm ⊢; linarith only [this, hm, ht0]
    obtain ⟨fr, er⟩ := rnW_add fp fc hp hc (by norm_num; linarith only [t2, hN, hN1, ht0])
    have hs := (abs_add_le (val (t * q)) (val c)).trans (add_le_add_left hp _)
    refine ⟨fr, ?_⟩
    change |val (t * q + c) - _| ≤ (((13583 / 10 ^ 7 : ℚ) : ℝ) * _ + _) / _ + _
    push_cast
    rw [show val (t * q + c) - (val t * val q + val c) =
      (val (t * q + c) - (val (t * q) + val c)) + (val (t * q) - val t * val q) by ring]
    refine (abs_add_le _ _).trans ((add_le_add er ep).trans ?_)
    norm_num at hs hm ⊢; linarith only [hs, hm, ht0]
  · have hs := (abs_add_le (val t * val q) (val c)).trans (add_le_add_left hm _)
    obtain ⟨fr, er⟩ := rnW_fma ft fq fc hs (by linarith only [t2, hc, hN, hN1, ht0])
    refine ⟨fr, er.trans ?_⟩
    change _ ≤ (((6791 / 10 ^ 7 : ℚ) : ℝ) * _ + _) / _ + _
    push_cast
    norm_num at hs ⊢; linarith only [hs, ht0]

theorem mac_nn (fma : Bool) : (0 : ℝ) ≤ macβ fma ∧ (macβ fma : ℝ) ≤ 13583 / 10 ^ 7 := by
  cases fma <;> unfold macβ <;> norm_num

theorem t_abs {T : ℝ} (h : 0 < T) : |T - 1| ≤ T + 1 := by
  rw [abs_le]; constructor <;> linarith only [h]

theorem ε_nn {t q : Binary64} {Y ε : ℝ} (h : M1W t q Y ε) : 0 < val t ∧ 0 ≤ ε := by
  have ht0 := h.t0
  refine ⟨ht0, ?_⟩
  by_contra hc
  have := mul_neg_of_neg_of_pos (not_le.1 hc) ht0
  linarith only [(abs_nonneg _).trans h.hV, this]

/-- `d = t·D`. -/
theorem m1W_prodD {t : Binary64} {D : ℕ} {d : ℚ} (hD : decodes D d = true) (hd0 : 0 < d)
    (hd2 : d ≤ 1 / 2 ^ 59) (ft : Fin64 t) (ht0 : 0 < val t) (t2 : val t ≤ 2 ^ 1000) :
    Fin64 (t * d64 D) ∧ |val (t * d64 D) - d * val t| ≤ d * val t / 2 ^ 53 + 1 / 2 ^ 200 := by
  obtain ⟨fD, vD⟩ := of_decodes hD
  have vD : val (d64 D) = d := vD
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd2' : (d : ℝ) ≤ 1 / 2 ^ 59 := by
    have := (Rat.cast_le (K := ℝ)).2 hd2; push_cast at this; exact this
  have hm := mul_le_mul_of_nonneg_right (hd2'.trans (by norm_num : (1 : ℝ) / 2 ^ 59 ≤ 1)) ht0.le
  have hp := mul_pos hd0' ht0
  obtain ⟨fd, ed⟩ := rnW_mul ft fD (A := 2 ^ 1000) (by
    rw [vD, mul_comm, abs_of_pos hp]; linarith only [hm, t2]) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨fd, ?_⟩
  rw [vD, mul_comm (val t), abs_of_pos hp] at ed
  linarith only [ed]

/-- **The rounding test.** -/
theorem m1WCR_spec (fma : Bool) {D : ℕ} {d ε : ℚ} (hD : decodes D d = true)
    (hd : ε + macβ fma / 2 ^ 53 + 1 / 2 ^ 66 ≤ d) (hd2 : d ≤ 1 / 2 ^ 59) {t q z : Binary64} {Y : ℝ}
    (h : M1W t q Y ε) (ht : 1 / 2 ^ 37 ≤ val t) (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (m1WCR fma D t q z) ∧ val (m1WCR fma D t q z) = Model.roundAt fmt Y := by
  obtain ⟨ht0, hε⟩ := ε_nn h
  obtain ⟨β0, -⟩ := mac_nn fma
  obtain ⟨ft, fq, -, t2, hq, hV⟩ := h
  have hd' : (ε : ℝ) + macβ fma / 2 ^ 53 + 1 / 2 ^ 66 ≤ d := by
    have := (Rat.cast_le (K := ℝ)).2 hd; push_cast at this; exact this
  have hd0 : 0 < d := by
    have : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd'
    exact_mod_cast this
  have hd2' : (d : ℝ) ≤ 1 / 2 ^ 59 := by
    have := (Rat.cast_le (K := ℝ)).2 hd2; push_cast at this; exact this
  obtain ⟨fA, fe, hAe, he, hA⟩ := m1E_spec ft ht0 t2
  obtain ⟨fd, ed⟩ := m1W_prodD hD hd0 hd2 ft ht0 t2
  have hdt := mul_le_mul_of_nonneg_right hd2' ht0.le
  have hdt0 : 0 < (d : ℝ) * val t := mul_pos (by exact_mod_cast hd0) ht0
  have hη : 1 / 2 ^ 200 ≤ val t / 2 ^ 160 := by norm_num at ht ⊢; linarith only [ht]
  have he : |val (m1E t (t + d64 wM1))| ≤ (val t + 1) / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := t_abs ht0; norm_num at he ⊢; linarith only [he, this]
  have hda : |val (t * d64 D)| ≤ val t / 2 ^ 58 := by
    have := abs_le_of_sub ed
    rw [abs_of_pos hdt0] at this
    norm_num at this hdt hη ⊢; linarith only [this, hdt, hη, ht0]
  unfold m1WCR
  dsimp only
  set A := t + d64 wM1
  set e := m1E t A
  set g := t * d64 D
  have hN : 4 * (2 : ℝ) ^ 1000 + 4 ≤ 2 ^ 1010 := by norm_num
  have hN1 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have hb1 : (val t + 1) / 2 ^ 53 + 1 / 2 ^ 200 + val t / 2 ^ 58 ≤ 2 ^ 1010 := by
    clear he hd hd' hd2 hd2' ed
    generalize (2 : ℝ) ^ 1000 = N at t2 hN hN1
    norm_num at t2 ⊢; linarith only [t2, hN, hN1, ht0]
  obtain ⟨fm, em⟩ := rnW_sub fe fd he hda hb1
  obtain ⟨fa, ea⟩ := rnW_add fe fd he hda hb1
  have s1 := (abs_sub (val e) (val g)).trans (add_le_add he hda)
  have s2 := (abs_add_le (val e) (val g)).trans (add_le_add he hda)
  have hη2 := η_le
  have c1 : |val (e - g)| ≤ (val t + 1) / 2 ^ 52 + val t / 2 ^ 57 := by
    have := abs_le_of_sub em; norm_num at this s1 hη hη2 ⊢; linarith only [this, s1, hη, hη2, ht0]
  have c2 : |val (e + g)| ≤ (val t + 1) / 2 ^ 52 + val t / 2 ^ 57 := by
    have := abs_le_of_sub ea; norm_num at this s2 hη hη2 ⊢; linarith only [this, s2, hη, hη2, ht0]
  have hb2 : (val t + 1) / 2 ^ 52 + val t / 2 ^ 57 ≤ 2 ^ 1000 := by
    generalize (2 : ℝ) ^ 1000 = N at t2 hN1
    norm_num at t2 ⊢; linarith only [t2, hN1, ht0]
  obtain ⟨gm, m1⟩ := m1Mac_spec fma ft fq fm ht0 t2 hq (c1.trans hb2)
  obtain ⟨ga, a1⟩ := m1Mac_spec fma ft fq fa ht0 t2 hq (c2.trans hb2)
  have hm : |val t * val q| ≤ 679 / 10 ^ 6 * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht0.le
  have βt : (macβ fma : ℝ) * val t ≤ 13583 / 10 ^ 7 * val t :=
    mul_le_mul_of_nonneg_right (mac_nn fma).2 ht0.le
  have big : ∀ c : Binary64, |val c| ≤ (val t + 1) / 2 ^ 52 + val t / 2 ^ 57 →
      |val (m1Mac fma t q c) - (val t * val q + val c)| ≤ (macβ fma * val t + |val c|) / 2 ^ 53 + 1 / 2 ^ 198 →
      |val (m1Mac fma t q c)| ≤ val t + 1 := fun c h1 h2 => by
    have k1 := abs_le_of_sub h2
    have k2 := abs_add_le (val t * val q) (val c)
    norm_num at k1 k2 h1 hm βt ⊢; linarith only [k1, k2, h1, hm, βt, ht0]
  have hb : (2 : ℝ) ^ 1001 + (val t + 1) ≤ 2 ^ 1010 := by
    rw [pow_succ]; linarith only [t2, hN, hN1]
  obtain ⟨gl, -⟩ := rnW_add fA gm hA (big _ c1 m1) hb
  obtain ⟨gh, -⟩ := rnW_add fA ga hA (big _ c2 a1) hb
  split_ifs with hc
  · refine ⟨gl, ?_⟩
    rw [add_val gl]
    obtain ⟨V1, V2⟩ := abs_le.1 hV
    obtain ⟨d1, d2⟩ := abs_le.1 ed
    have k := mul_le_mul_of_nonneg_right hd' ht0.le
    rw [add_mul, add_mul] at k
    have m2 := (abs_le.1 m1).2
    have n2 := (abs_le.1 em).2
    have a2 := (abs_le.1 a1).1
    have o2 := (abs_le.1 ea).1
    have hl : val A + val (m1Mac fma t q (e - g)) ≤ Y := by
      norm_num at *; linarith only [V2, d1, k, m2, n2, s1, c1, hη, hη2, ht0, hdt, ht, hAe]
    have hh : Y ≤ val A + val (m1Mac fma t q (e + g)) := by
      norm_num at *; linarith only [V1, d1, k, a2, o2, s2, c2, hη, hη2, ht0, hdt, ht, hAe]
    exact quickSqueeze gh (fun _ => add_val gl) (add_val gh) hc le_rfl (hl.trans hh) hl hh
  · exact hz

/-- **With no test**: faithful where the kernel's error and the rounding of `t·q` are at most
`2^-54·|Y|`. -/
theorem m1WP_faithful (fma : Bool) {t q : Binary64} {Y ε : ℝ} (h : M1W t q Y ε)
    (hY : (ε + macβ fma / 2 ^ 53 + 1 / 2 ^ 90) * val t + 1 / 2 ^ 90 ≤ |Y| / 2 ^ 54) :
    Fin64 (m1WP fma t q) ∧ |val (m1WP fma t q) - Y| ≤ ulp Y := by
  obtain ⟨ht0, hε⟩ := ε_nn h
  obtain ⟨β0, -⟩ := mac_nn fma
  obtain ⟨ft, fq, -, t2, hq, hV⟩ := h
  obtain ⟨fA, fe, hAe, he, hA⟩ := m1E_spec ft ht0 t2
  have he : |val (m1E t (t + d64 wM1))| ≤ (val t + 1) / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := t_abs ht0; norm_num at he ⊢; linarith only [he, this]
  unfold m1WP
  set A := t + d64 wM1
  set e := m1E t A
  obtain ⟨gm, m1⟩ := m1Mac_spec fma ft fq fe ht0 t2 hq (he.trans (by
    have hN1 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    generalize (2 : ℝ) ^ 1000 = N at t2 hN1
    norm_num at t2 ⊢; linarith only [t2, hN1, ht0]))
  have hm : |val t * val q| ≤ 679 / 10 ^ 6 * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht0.le
  have βt : (macβ fma : ℝ) * val t ≤ 13583 / 10 ^ 7 * val t :=
    mul_le_mul_of_nonneg_right (mac_nn fma).2 ht0.le
  have hB : |val (m1Mac fma t q e)| ≤ val t + 1 := by
    have k1 := abs_le_of_sub m1
    have k2 := abs_add_le (val t * val q) (val e)
    norm_num at k1 k2 he hm βt ⊢; linarith only [k1, k2, he, hm, βt, ht0]
  obtain ⟨gl, -⟩ := rnW_add fA gm hA hB (by
    have hN : 4 * (2 : ℝ) ^ 1000 + 4 ≤ 2 ^ 1010 := by norm_num
    have hN1 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith only [t2, hN, hN1])
  refine ⟨gl, ?_⟩
  rw [add_val gl]
  refine faithful ?_
  have hu := ulp_ge Y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have e1 : val A + val (m1Mac fma t q e) - Y = (val (m1Mac fma t q e) - (val t * val q + val e)) +
      (val t * val q + val t - (Y + 1)) := by linarith only [hAe]
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  norm_num at m1 he hY hu ⊢
  linarith only [m1, he, hV, hY, hu, ht0]

end Mathri.Expm1
