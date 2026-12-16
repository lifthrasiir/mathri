/-
The kernels of the binary32 `asinf_p0` and `acosf_p0` on the square-root reduction
(`Mathri.Atan.sfAsinK`, `sfAcosK`) are within `2^-28` of `arcsin |x|` and `arccos x`, relatively,
in round-to-nearest (`sfAsinK_spec` for `2^-12 ≤ |x| ≤ 1`, `sfAcosK_spec` for `|x| ≤ 1`): the core
(`Mathri.Atan.F32.P0.SqCore`) is within `(103/100)·2^-30·z` of `arcsin z`, `z = a` below `1/2` and
`z = √((1 - a)/2)` above, and the last FMA adds at most `2^-52` against results above `1/2`
(`π/2 - 2·arcsin z`, `π/2 ∓ arcsin a`, `π - 2·arcsin z`) or doubles (`2·arcsin z`). At `|x| = 1` the
kernels are evaluated.

The proofs hold for any core step (`SfStepOK`: within `2^-52·u + 2^-190` of `u + u·w·P(w)`) and any
last operation (`SfLastOK`: `t·k + c` rounded to nearest, `k = ±1, ±2`): `sfAsinKG_spec`,
`sfAcosKG_spec`. The FMA-free kernels (`Mathri.Atan.F32.P0.NoFma.SqKer`) use them too.
-/
module

public import Mathri.Atan.F32.P0.SqCore
import Mathri.Atan.F64.P0.SqRed
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atan.F32.Arc
import Mathri.F32.Cmp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats Mathri.Sinh Mathri.Atan.F32.P0.SqData
open Mathri.F32 (ofW wordOf)

set_option exponentiation.threshold 2000

/-- What the kernels need of the core's last step `st`: within `2^-52·u + 2^-190` of
`u + u·w·P(w)`. -/
def SfStepOK (st : Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {u w : Binary64}, Fin64 u → Fin64 w → 0 ≤ val u → val u ≤ 1 / 2 → 0 ≤ val w → val w ≤ 1 / 4 →
    Fin64 (st u w) ∧
      |val (st u w) - (val u + val u * val w * hb sfP (val w))| ≤ val u / 2 ^ 52 + 1 / 2 ^ 190

/-- What the kernels need of the last operation `lst t k c`: `t·k + c` rounded to nearest, for
`k = ±1, ±2`. -/
def SfLastOK (lst : Binary64 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {t k c : Binary64}, Fin64 t → Fin64 k → Fin64 c → |val t| ≤ 1 →
    (val k = 1 ∨ val k = -1 ∨ val k = 2 ∨ val k = -2) → |val c| ≤ 4 →
    Fin64 (lst t k c) ∧
      |val (lst t k c) - (val t * val k + val c)| ≤
        1 / 2 ^ 53 * |val t * val k + val c| + 1 / 2 ^ 200

/-! ## The word tests -/

private theorem word_abs32 (x : Binary32) :
    (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  F32.word_abs_toNat _ (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow

/-- The test of `sfLo`: below `1/2`. -/
theorem sfLo_iff {x : Binary32} (hx : F32.Fin32 x) :
    sfLo (wordOf x &&& 0x7fffffff#32) = true ↔ |F32.val x| < 1 / 2 := by
  have hc : F32.wordAbs32 0x3f000000 = 1 / 2 := by norm_num [F32.wordAbs32]
  have h := F32.word_cmp32 hx (c := 0x3f000000) (by norm_num)
  rw [hc] at h
  unfold sfLo
  rw [decide_eq_true_iff, word_abs32, show (0x3f000000#32).toNat = 0x3f000000 from rfl]
  refine ⟨h.1, fun h' => ?_⟩
  by_contra hn
  rcases Nat.lt_or_ge 0x3f000000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with hg | hg
  · linarith [h.2.2 hg]
  · linarith [h.2.1 (by omega)]

/-- `|x| = 1` is the magnitude word of `1`. -/
private theorem word_one {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| = 1) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := by
  have hc : F32.wordAbs32 0x3f800000 = 1 := by norm_num [F32.wordAbs32]
  have k := F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)
  rw [hc] at k
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with hl | he | hg
  · linarith [k.1 hl]
  · exact he
  · linarith [k.2.2 hg]

/-! ## The core on `a` -/

section
variable {st : Binary64 → Binary64 → Binary64} (hst : SfStepOK st)
include hst

private theorem core_lo {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a < 1 / 2) :
    Fin64 (st a (a * a)) ∧
      |val (st a (a * a)) - Real.arcsin (val a)| ≤ 103 / 100 / 2 ^ 30 * val a + 1 / 2 ^ 189 := by
  obtain ⟨fw, hw0, hw1, ew, -, -⟩ := sq_wA fa h0 h1
  obtain ⟨ft, et⟩ := hst fa fw h0 h1.le hw0 hw1
  have ec := sfA_core h0 h1.le hw0 hw1 ew
  refine ⟨ft, ?_⟩
  have := abs_sub_le (val (st a (a * a)))
    (val a + val a * val (a * a) * hb sfP (val (a * a))) (Real.arcsin (val a))
  linarith only [this, et, ec, h0]

private theorem core_hi {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    Fin64 (st (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64))
        ((d64 wOne64 - a) * d64 wHalf64)) ∧
      |val (st (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64))
        ((d64 wOne64 - a) * d64 wHalf64)) - Real.arcsin √((1 - val a) / 2)| ≤
        103 / 100 / 2 ^ 30 * √((1 - val a) / 2) + 1 / 2 ^ 189 ∧
      1 / 2 ^ 27 ≤ √((1 - val a) / 2) ∧ √((1 - val a) / 2) ≤ 1 / 2 := by
  obtain ⟨fw, vw, hlb⟩ := sq_wB fa h0 h1
  set w := (d64 wOne64 - a) * d64 wHalf64
  have hw1 : val w ≤ 1 / 4 := by rw [vw]; linarith only [h0]
  obtain ⟨fz, -, hz0, hz1, ez, -⟩ := sq_zhq fw (by rw [vw]; exact hlb) hw1
  have hw0 : 0 ≤ val w := by rw [vw]; linarith only [hlb]
  obtain ⟨ft, et⟩ := hst fz fw hz0 hz1 hw0 hw1
  have ec := sfB_core hw0 hw1 ez
  rw [vw] at ec et
  have hzs : √((1 - val a) / 2) ≤ 1 / 2 := by
    rw [show (1 : ℝ) / 2 = √(1 / 4) by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith only [h0])
  have hz27 : 1 / 2 ^ 27 ≤ √((1 - val a) / 2) := by
    rw [show (1 : ℝ) / 2 ^ 27 = √(1 / 2 ^ 54) by
      rw [show (1 : ℝ) / 2 ^ 54 = (1 / 2 ^ 27) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hlb
  have hzv : |val (ExecFloat.Binary.sqrt w) - √((1 - val a) / 2)| ≤
      1 / 9007199254740992 * √((1 - val a) / 2) + 1 / 2 ^ 200 := by rw [← vw]; exact ez
  refine ⟨ft, ?_, hz27, hzs⟩
  have := abs_sub_le (val (st (ExecFloat.Binary.sqrt w) w))
    (val (ExecFloat.Binary.sqrt w) + val (ExecFloat.Binary.sqrt w) * ((1 - val a) / 2) *
      hb sfP ((1 - val a) / 2)) (Real.arcsin √((1 - val a) / 2))
  have hz0' : 0 ≤ val (ExecFloat.Binary.sqrt w) := hz0
  have hzz : val (ExecFloat.Binary.sqrt w) ≤ 2 * √((1 - val a) / 2) := by
    have := abs_le.1 hzv; linarith only [this.2, hz27]
  linarith only [this, et, ec, hzz, hz27]

end

/-! ## The constants -/

private theorem pi2_spec : Fin64 (d64 wPI2h) ∧ |val (d64 wPI2h) - Real.pi / 2| ≤ 1 / 2 ^ 53 := by
  obtain ⟨f, e⟩ := wPI2_spec
  have := Real.pi_le_four
  exact ⟨f, e.trans (by linarith only [this])⟩

private theorem pi_spec : Fin64 (d64 wPIh) ∧ |val (d64 wPIh) - Real.pi| ≤ 1 / 2 ^ 52 := by
  obtain ⟨f, e⟩ := wPI_spec
  have := Real.pi_le_four
  exact ⟨f, e.trans (by linarith only [this])⟩

private theorem arcsin_ge {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : z ≤ Real.arcsin z := by
  have := Real.sin_le (Real.arcsin_nonneg.2 h0)
  rwa [Real.sin_arcsin (by linarith only [h0]) h1] at this

private theorem mone_spec : Fin64 (d64 wMOne64') ∧ val (d64 wMOne64') = -1 := by
  have := of_decodes (w := wMOne64') (q := -1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

private theorem zero_spec : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
  have := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

/-- The last operation `t·k + c` against `F`. -/
private theorem last_rel {lst : Binary64 → Binary64 → Binary64 → Binary64} (hl : SfLastOK lst)
    {t k c : Binary64} {F B : ℝ} (ft : Fin64 t) (fk : Fin64 k) (fc : Fin64 c)
    (ht : |val t| ≤ 1) (hk : val k = 1 ∨ val k = -1 ∨ val k = 2 ∨ val k = -2) (hc : |val c| ≤ 4)
    (hb : |val t * val k + val c - F| ≤ B) :
    Fin64 (lst t k c) ∧ |val (lst t k c) - F| ≤ B + (|F| + B) / 2 ^ 53 + 1 / 2 ^ 200 := by
  obtain ⟨f, e'⟩ := hl ft fk fc ht hk hc
  refine ⟨f, ?_⟩
  have hp : |val t * val k + val c| ≤ |F| + B := by
    have := abs_le_of_sub hb; linarith only [this]
  have := abs_sub_le (val (lst t k c)) (val t * val k + val c) F
  have k3 : 1 / 2 ^ 53 * |val t * val k + val c| ≤ 1 / 2 ^ 53 * (|F| + B) :=
    mul_le_mul_of_nonneg_left hp (by norm_num)
  linarith only [this, e', hb, k3]

/-! ## The core on the word -/

section
variable {st : Binary64 → Binary64 → Binary64} (hst : SfStepOK st)
include hst

theorem sfCoreG_lo {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 1 / 2) :
    Fin64 (sfCoreG st (wordOf x &&& 0x7fffffff#32)) ∧
      |val (sfCoreG st (wordOf x &&& 0x7fffffff#32)) - Real.arcsin (|F32.val x|)| ≤
        103 / 100 / 2 ^ 30 * |F32.val x| + 1 / 2 ^ 189 := by
  have hlo := (sfLo_iff hx).2 h
  obtain ⟨fa, va⟩ := ofW_spec hx
  have hc := core_lo hst fa (by rw [va]; exact abs_nonneg _) (by rw [va]; exact h)
  rw [va] at hc
  unfold sfCoreG sfW
  simp only [hlo, ite_true]
  exact hc

theorem sfCoreG_hi {x : Binary32} (hx : F32.Fin32 x) (h0 : 1 / 2 ≤ |F32.val x|)
    (h1 : |F32.val x| < 1) :
    Fin64 (sfCoreG st (wordOf x &&& 0x7fffffff#32)) ∧
      |val (sfCoreG st (wordOf x &&& 0x7fffffff#32)) - Real.arcsin √((1 - |F32.val x|) / 2)| ≤
        103 / 100 / 2 ^ 30 * √((1 - |F32.val x|) / 2) + 1 / 2 ^ 189 ∧
      1 / 2 ^ 27 ≤ √((1 - |F32.val x|) / 2) ∧ √((1 - |F32.val x|) / 2) ≤ 1 / 2 := by
  have hlo : sfLo (wordOf x &&& 0x7fffffff#32) = false := by
    rcases h' : sfLo (wordOf x &&& 0x7fffffff#32)
    · rfl
    · have := (sfLo_iff hx).1 h'; linarith only [this, h0]
  obtain ⟨fa, va⟩ := ofW_spec hx
  have hc := core_hi hst fa (by rw [va]; exact h0) (by rw [va]; exact h1)
  rw [va] at hc
  unfold sfCoreG sfW
  simp only [hlo, Bool.false_eq_true, ite_false]
  exact hc

end

/-- The core's size. -/
private theorem t_le {T z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2)
    (h : |T - Real.arcsin z| ≤ 103 / 100 / 2 ^ 30 * z + 1 / 2 ^ 189) : |T| ≤ 1 := by
  have := abs_le_of_sub h
  have ha := sq_asin_le h0 h1
  rw [abs_of_nonneg (Real.arcsin_nonneg.2 h0)] at this
  linarith only [this, ha, h1]

/-- `|x| = 1`: the word of `x` is that of `1` or `-1`. -/
private theorem word_pm1 {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| = 1) :
    (wordOf x = 0x3f800000#32 ∧ F32.val x = 1) ∨ (wordOf x = 0xbf800000#32 ∧ F32.val x = -1) := by
  have hw := word_one hx h
  have hb : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hl | hl
  · left
    have e : ExecFloat.Binary.toNatBits x = 0x3f800000 := by omega
    refine ⟨by simp only [wordOf, e], ?_⟩
    have := hs0 hl; rw [abs_of_nonneg this] at h; exact h
  · right
    have e : ExecFloat.Binary.toNatBits x = 0xbf800000 := by omega
    refine ⟨by simp only [wordOf, e], ?_⟩
    have := hs1 hl; rw [abs_of_nonpos this] at h; linarith only [h]

private theorem pi_bnds : 3 < Real.pi ∧ Real.pi < 4 := ⟨Real.pi_gt_three, Real.pi_lt_four⟩

section
variable {st : Binary64 → Binary64 → Binary64} {lst : Binary64 → Binary64 → Binary64 → Binary64}
  (hst : SfStepOK st) (hl : SfLastOK lst)
include hst hl

/-! ## asin -/

/-- **The `asin` kernel**: within `2^-26·arcsin |x|` of `arcsin |x|`, for `2^-12 ≤ |x| ≤ 1`. -/
theorem sfAsinKG_spec (hone : sfAsinKG st lst 0x3f800000#32 = d64 wPI2h) {x : Binary32}
    (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) (h12 : 1 / 2 ^ 12 ≤ |F32.val x|) :
    Fin64 (sfAsinKG st lst (wordOf x &&& 0x7fffffff#32)) ∧
      |val (sfAsinKG st lst (wordOf x &&& 0x7fffffff#32)) - Real.arcsin (|F32.val x|)| ≤
        Real.arcsin |F32.val x| / 2 ^ 26 := by
  set a := |F32.val x| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  have hge := arcsin_ge ha0 h1
  obtain ⟨hp3, hp4⟩ := pi_bnds
  rcases lt_or_ge a (1 / 2) with hl' | hl'
  · have hlo := (sfLo_iff hx).2 hl'
    obtain ⟨f, e⟩ := sfCoreG_lo hst hx hl'
    unfold sfAsinKG; rw [ite_eq_left_of_eq_true _ _ (eq_true hlo)]
    refine ⟨f, e.trans ?_⟩
    linarith only [hge, h12]
  rcases lt_or_eq_of_le h1 with h1' | he
  · have hlo : sfLo (wordOf x &&& 0x7fffffff#32) = false := by
      rcases h' : sfLo (wordOf x &&& 0x7fffffff#32)
      · rfl
      · have := (sfLo_iff hx).1 h'; linarith only [this, hl']
    obtain ⟨f, e, hz27, hz1⟩ := sfCoreG_hi hst hx hl' h1'
    set z := √((1 - a) / 2)
    have hz0 : 0 ≤ z := Real.sqrt_nonneg _
    unfold sfAsinKG; rw [hlo, ite_eq_right_of_eq_false _ _ (by simp)]
    obtain ⟨fk, vk⟩ := sq_mtwo
    obtain ⟨fc, ec⟩ := pi2_spec
    have hF := sq_halve hl' h1
    set T := val (sfCoreG st (wordOf x &&& 0x7fffffff#32))
    have hb : |T * val (d64 wMTwo64) + val (d64 wPI2h) - Real.arcsin a| ≤
        2 * (103 / 100 / 2 ^ 30 * z + 1 / 2 ^ 189) + 1 / 2 ^ 53 := by
      rw [vk, hF]
      have e2 : T * -2 + val (d64 wPI2h) - (Real.pi / 2 - 2 * Real.arcsin z) =
          -2 * (T - Real.arcsin z) + (val (d64 wPI2h) - Real.pi / 2) := by ring
      rw [e2]
      have := abs_add_le (-2 * (T - Real.arcsin z)) (val (d64 wPI2h) - Real.pi / 2)
      rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at this
      linarith only [this, e, ec]
    have hc4 : |val (d64 wPI2h)| ≤ 4 := by
      have := abs_le_of_sub ec; rw [abs_of_pos (a := Real.pi / 2) (by linarith only [hp3])] at this
      linarith only [this, hp4]
    obtain ⟨fr, er⟩ := last_rel hl f fk fc (t_le hz0 hz1 e) (by rw [vk]; norm_num) hc4 hb
    refine ⟨fr, er.trans ?_⟩
    have hA : Real.arcsin a ≤ 2 := (Real.arcsin_le_pi_div_two a).trans (by linarith only [hp4])
    rw [abs_of_nonneg (Real.arcsin_nonneg.2 ha0)]
    linarith only [hA, hge, hl', hz1, hz0]
  · -- `|x| = 1`
    have hw : wordOf x &&& 0x7fffffff#32 = 0x3f800000#32 := by
      rcases word_pm1 hx he with ⟨hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] <;> rfl
    rw [hw, he, Real.arcsin_one, hone]
    obtain ⟨fc, ec⟩ := pi2_spec
    exact ⟨fc, ec.trans (by linarith only [hp3])⟩

/-! ## acos -/

/-- **The `acos` kernel**: within `2^-26·arccos x` of `arccos x`, for `|x| ≤ 1`. -/
theorem sfAcosKG_spec (hone : sfAcosKG st lst 0x3f800000#32 = d64 wZero64)
    (hmone : sfAcosKG st lst 0xbf800000#32 = d64 wPIh) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : |F32.val x| ≤ 1) :
    Fin64 (sfAcosKG st lst (wordOf x)) ∧
      |val (sfAcosKG st lst (wordOf x)) - Real.arccos (F32.val x)| ≤
        Real.arccos (F32.val x) / 2 ^ 26 := by
  set a := |F32.val x| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  obtain ⟨hp3, hp4⟩ := pi_bnds
  obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
  have hwn : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
    simp only [wordOf, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hpos : decide ((wordOf x).toNat < (0x80000000#32).toNat) =
      decide (ExecFloat.Binary.toNatBits x < 2 ^ 31) := by rw [hwn]; rfl
  -- `F(x)` from `arcsin a`
  have hxa : ExecFloat.Binary.toNatBits x < 2 ^ 31 → F32.val x = a := fun h =>
    (abs_of_nonneg (hs0 h)).symm
  have hxn : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 → F32.val x = -a := fun h => by
    rw [ha, abs_of_nonpos (hs1 (by omega)), neg_neg]
  have hc4 : |val (d64 wPI2h)| ≤ 4 := by
    have := abs_le_of_sub pi2_spec.2
    rw [abs_of_pos (a := Real.pi / 2) (by linarith only [hp3])] at this
    linarith only [this, hp4]
  rcases lt_or_ge a (1 / 2) with hl' | hl'
  · have hlo := (sfLo_iff hx).2 hl'
    obtain ⟨f, e⟩ := sfCoreG_lo hst hx hl'
    have hA := sq_asin_le ha0 hl'.le
    have hA0 := Real.arcsin_nonneg.2 ha0
    have ht := t_le ha0 hl'.le e
    obtain ⟨fc, ec⟩ := pi2_spec
    unfold sfAcosKG sfAcosKk sfAcosKc
    simp only [hlo, hpos, ite_true]
    set T := val (sfCoreG st (wordOf x &&& 0x7fffffff#32))
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · simp only [hs, decide_true, ite_true]
      obtain ⟨fk, vk⟩ := mone_spec
      have hF : Real.arccos (F32.val x) = Real.pi / 2 - Real.arcsin a := by
        rw [hxa hs, Real.arccos_eq_pi_div_two_sub_arcsin]
      have hb : |T * val (d64 wMOne64') + val (d64 wPI2h) - Real.arccos (F32.val x)| ≤
          103 / 100 / 2 ^ 30 * a + 1 / 2 ^ 189 + 1 / 2 ^ 53 := by
        rw [vk, hF]
        have e2 : T * -1 + val (d64 wPI2h) - (Real.pi / 2 - Real.arcsin a) =
            -(T - Real.arcsin a) + (val (d64 wPI2h) - Real.pi / 2) := by ring
        rw [e2]
        have := abs_add_le (-(T - Real.arcsin a)) (val (d64 wPI2h) - Real.pi / 2)
        rw [abs_neg] at this
        linarith only [this, e, ec]
      obtain ⟨fr, er⟩ := last_rel hl f fk fc ht (by rw [vk]; norm_num) hc4 hb
      refine ⟨fr, er.trans ?_⟩
      rw [hF, abs_of_nonneg (by linarith only [hA, hp3])]
      linarith only [hA, hA0, hp3, hp4, hl', ha0]
    · simp only [hs, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨fk, vk⟩ := wOne64_spec
      have hF : Real.arccos (F32.val x) = Real.pi / 2 + Real.arcsin a := by
        rw [hxn hs, Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin]; ring
      have hb : |T * val (d64 wOne64) + val (d64 wPI2h) - Real.arccos (F32.val x)| ≤
          103 / 100 / 2 ^ 30 * a + 1 / 2 ^ 189 + 1 / 2 ^ 53 := by
        rw [vk, hF]
        have e2 : T * 1 + val (d64 wPI2h) - (Real.pi / 2 + Real.arcsin a) =
            (T - Real.arcsin a) + (val (d64 wPI2h) - Real.pi / 2) := by ring
        rw [e2]
        have := abs_add_le (T - Real.arcsin a) (val (d64 wPI2h) - Real.pi / 2)
        linarith only [this, e, ec]
      obtain ⟨fr, er⟩ := last_rel hl f fk fc ht (by rw [vk]; norm_num) hc4 hb
      refine ⟨fr, er.trans ?_⟩
      rw [hF, abs_of_nonneg (by linarith only [hA0, hp3])]
      linarith only [hA, hA0, hp3, hp4, hl', ha0]
  rcases lt_or_eq_of_le h1 with h1' | he
  · have hlo : sfLo (wordOf x &&& 0x7fffffff#32) = false := by
      rcases h' : sfLo (wordOf x &&& 0x7fffffff#32)
      · rfl
      · have := (sfLo_iff hx).1 h'; linarith only [this, hl']
    obtain ⟨f, e, hz27, hz1⟩ := sfCoreG_hi hst hx hl' h1'
    set z := √((1 - a) / 2)
    have hz0 : 0 ≤ z := Real.sqrt_nonneg _
    have hA := sq_asin_le hz0 hz1
    have hgz := arcsin_ge hz0 (by linarith only [hz1])
    have ht := t_le hz0 hz1 e
    have hH : Real.arccos a = 2 * Real.arcsin z := by
      rw [Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve hl' h1]; ring
    unfold sfAcosKG sfAcosKk sfAcosKc
    simp only [hlo, hpos, Bool.false_eq_true, ite_false]
    set T := val (sfCoreG st (wordOf x &&& 0x7fffffff#32))
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · simp only [hs, decide_true, ite_true]
      obtain ⟨fk, vk⟩ := sq_two
      obtain ⟨fc, vc⟩ := zero_spec
      have hF : Real.arccos (F32.val x) = 2 * Real.arcsin z := by rw [hxa hs, hH]
      have hb : |T * val (d64 wTwo64) + val (d64 wZero64) - Real.arccos (F32.val x)| ≤
          2 * (103 / 100 / 2 ^ 30 * z + 1 / 2 ^ 189) := by
        rw [vk, vc, hF]
        have e2 : T * 2 + 0 - 2 * Real.arcsin z = 2 * (T - Real.arcsin z) := by ring
        rw [e2, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        linarith only [e]
      obtain ⟨fr, er⟩ := last_rel hl f fk fc ht (by rw [vk]; norm_num) (by rw [vc]; norm_num) hb
      refine ⟨fr, er.trans ?_⟩
      rw [hF, abs_of_nonneg (by linarith only [hgz, hz0])]
      linarith only [hA, hgz, hz0, hz27]
    · simp only [hs, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨fk, vk⟩ := sq_mtwo
      obtain ⟨fc, ec⟩ := pi_spec
      have hF : Real.arccos (F32.val x) = Real.pi - 2 * Real.arcsin z := by
        rw [hxn hs, Real.arccos_neg, hH]
      have hb : |T * val (d64 wMTwo64) + val (d64 wPIh) - Real.arccos (F32.val x)| ≤
          2 * (103 / 100 / 2 ^ 30 * z + 1 / 2 ^ 189) + 1 / 2 ^ 52 := by
        rw [vk, hF]
        have e2 : T * -2 + val (d64 wPIh) - (Real.pi - 2 * Real.arcsin z) =
            -2 * (T - Real.arcsin z) + (val (d64 wPIh) - Real.pi) := by ring
        rw [e2]
        have := abs_add_le (-2 * (T - Real.arcsin z)) (val (d64 wPIh) - Real.pi)
        rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at this
        linarith only [this, e, ec]
      have hc : |val (d64 wPIh)| ≤ 4 := by
        have := abs_le_of_sub ec; rw [abs_of_pos (a := Real.pi) (by linarith only [hp3])] at this
        linarith only [this, Real.pi_lt_d2]
      obtain ⟨fr, er⟩ := last_rel hl f fk fc ht (by rw [vk]; norm_num) hc hb
      refine ⟨fr, er.trans ?_⟩
      rw [hF, abs_of_nonneg (by linarith only [hA, hp3])]
      linarith only [hA, hgz, hz0, hz1, hp3, hp4]
  · -- `|x| = 1`
    rcases word_pm1 hx he with ⟨hw, hv⟩ | ⟨hw, hv⟩
    · rw [hw, hv, Real.arccos_one, hone]
      obtain ⟨fc, vc⟩ := zero_spec
      exact ⟨fc, by rw [vc]; norm_num⟩
    · rw [hw, hv, Real.arccos_neg_one, hmone]
      obtain ⟨fc, ec⟩ := pi_spec
      exact ⟨fc, ec.trans (by linarith only [hp3])⟩

end

/-! ## With FMA -/

private theorem sfStep_ok : SfStepOK sfStep := fun fu fw hu0 hu1 hw0 hw1 => by
  obtain ⟨f, e⟩ := sf_t fu fw hu0 hu1 hw0 hw1
  exact ⟨f, e.trans (by linarith only)⟩

private theorem fma_ok : SfLastOK ExecFloat.Binary.fma := fun {t k c} ft fk fc ht hk hc => by
  have hk2 : |val k| ≤ 2 := by rcases hk with h | h | h | h <;> rw [h] <;> norm_num
  obtain ⟨f, e, -⟩ := rn_fma ft fk fc ht hk2 hc (by norm_num)
  have e' := weaken_η e
  exact ⟨f, by linarith only [e']⟩

/-- **The `asin` kernel with FMA**: within `2^-26·arcsin |x|` of `arcsin |x|`, for
`2^-12 ≤ |x| ≤ 1`. -/
theorem sfAsinK_spec {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1)
    (h12 : 1 / 2 ^ 12 ≤ |F32.val x|) :
    Fin64 (sfAsinK (wordOf x &&& 0x7fffffff#32)) ∧
      |val (sfAsinK (wordOf x &&& 0x7fffffff#32)) - Real.arcsin (|F32.val x|)| ≤
        Real.arcsin |F32.val x| / 2 ^ 26 :=
  sfAsinKG_spec sfStep_ok fma_ok
    (by float_decide [sfAsinKG, sfCoreG, sfStep, sfLo, sfW, sfPoly, Mathri.F32.ofW,
      Mathri.F64.extF]) hx h1 h12

/-- **The `acos` kernel with FMA**: within `2^-26·arccos x` of `arccos x`, for `|x| ≤ 1`. -/
theorem sfAcosK_spec {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) :
    Fin64 (sfAcosK (wordOf x)) ∧
      |val (sfAcosK (wordOf x)) - Real.arccos (F32.val x)| ≤ Real.arccos (F32.val x) / 2 ^ 26 :=
  sfAcosKG_spec sfStep_ok fma_ok
    (by float_decide [sfAcosKG, sfAcosKk, sfAcosKc, sfCoreG, sfStep, sfLo, sfW, sfPoly,
      Mathri.F32.ofW, Mathri.F64.extF])
    (by float_decide [sfAcosKG, sfAcosKk, sfAcosKc, sfCoreG, sfStep, sfLo, sfW, sfPoly,
      Mathri.F32.ofW, Mathri.F64.extF]) hx h1

end Mathri.Atan
