/-
The binary64 `erfc` outside the rows and the cells (docs/erfc.md):

    27.25 ≤ x, and +∞:       +0
    x ≤ -95/16, and -∞:      2
    |x| < 2^-30, and NaN:    1 - x·RN(2/√π)                                    (`erfcEdge`)
    in the middle            the big path of `Mathri.Erfc.c64IR`, on x (`erfcTail0`, within an ulp), or on
                             |x| with `2 - v` for x < 0 (`erfcTail5`, within 2^3 ulp)

The SPMD versions choose among the first three without a branch, and run the big path only for a lane that
needs it.
-/
module

public import Mathri.Erf.F64.Row.Tail
public import Mathri.Erfc.F64.Data
public import Mathri.Erfc.F64.Fn
public import Mathri.Erfc.F64.Row.Fn
public import Mathri.Erfc.Spec
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import Mathri.Erfc.F64.Big
import Mathri.Erfc.F64.P0.Spec
import Mathri.Erfc.F64.Range
import Mathri.Erfc.F64.Row.Spec
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats
open FloatLib.Numerics (erf erfc)
open Mathri.Erfc.F64.Data (words)

/-- The word of `2^-30`; that of `-95/16`; and that of `27.25` less that of `95/16`. -/
def rtLo : ℕ := 0x3e10000000000000
def rtM : ℕ := 0xc017c00000000000
def rtD : ℕ := wZero - wBig64

/-- `x`, but `0` from `2^-30` on in magnitude: a huge `x` would overflow in the product by `2/√π`. -/
def tinyX (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 rtLo).toNat < 0x7ff0000000000001 - rtLo then f64w 0 else x

/-- `0`, `2`, or `1 - x·RN(2/√π)`. -/
def erfcEdge (x : Binary64) : Binary64 :=
  if (bits64 x - BitVec.ofNat 64 wZero).toNat < 0x7ff0000000000001 - wZero then f64w 0
  else if (bits64 x - BitVec.ofNat 64 rtM).toNat < 0xfff0000000000001 - rtM then f64w wTwo
  else f64w wOne64 - tinyX x * f64w wC1H

/-- `v`, an approximation of `erfc |x|`, or `2 - v` for `x < 0`. -/
def reflS (v x : Binary64) : Binary64 :=
  if ExecFloat.Binary.toNatBits x < 2 ^ 63 then v else f64w wTwo - v

/-- The tail for `x` itself in the middle: `7/16 ≤ x < 27.25`. -/
noncomputable def erfcTail0 (x : Binary64) : Binary64 :=
  if (bits64 x - BitVec.ofNat 64 w716).toNat < wZero - w716 then c64BigF false .nearest words x (absW x)
  else erfcEdge x

/-- The tail for `|x|` in the middle: `7/16 ≤ x < 27.25` or `7/16 ≤ -x < 95/16`. -/
noncomputable def erfcTail5 (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 w716).toNat < (BitVec.ofNat 64 (wZero - w716) - (rcM x &&& BitVec.ofNat 64 rtD)).toNat then
    reflS (c64BigF false .nearest words (f64w (absW x).toNat) (absW (f64w (absW x).toNat))) x
  else erfcEdge x

section
variable {Γ : List Ty}

set_option compiler.extract_closed false in
/-- The big path on `x`, a function of its own: its constants are then loaded after the tests of the
ranges, and `erfc_p0` and `erfc_p5` share it. -/
def bigCall (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) "erfc_big" .dontCare
    (.let_ "ux" (.bits64 (v# 0)) <| .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <| c64BigIR false words)
    (.tcons x .tnil)

/-- `erfcEdge` on `[m, ax, ux, x]`. -/
def erfcEdgeIR : Exp (.u64 :: .u64 :: .u64 :: .f64 :: Γ) .f64 :=
  .note (.rem
      "x >= 27.25: +0. x <= -95/16: 2. |x| < 2^-30 and NaN: 1 - x*(2/sqrt(pi)); x is 0 in the \
          product where\nthat is not the result, so that it cannot overflow.") <|
  .let_ "y" (.sub64 (.f64 wOne64) (.mul64
    (.ite (.ult (.isub (v# 1) (.word (BitVec.ofNat 64 rtLo))) (.word (BitVec.ofNat 64 (0x7ff0000000000001 - rtLo))))
      (.f64 0) (v# 3)) (.f64 wC1H))) <|
  .ite (.ult (.isub (v# 3) (.word (BitVec.ofNat 64 wZero))) (.word (BitVec.ofNat 64 (0x7ff0000000000001 - wZero))))
    (.f64 0) <|
  .ite (.ult (.isub (v# 3) (.word (BitVec.ofNat 64 rtM))) (.word (BitVec.ofNat 64 (0xfff0000000000001 - rtM))))
    (.f64 wTwo) (v# 0)

/-- `erfcTail0` on `[m, ax, ux, x]`. -/
def erfcTail0IR : Exp [.u64, .u64, .u64, .f64] .f64 :=
  .ite (.ult (.isub (v# 2) (.word (BitVec.ofNat 64 w716))) (.word (BitVec.ofNat 64 (wZero - w716))))
    (bigCall (v# 3)) erfcEdgeIR

/-- `erfcTail5` on `[m, ax, ux, x]`. -/
def erfcTail5IR : Exp [.u64, .u64, .u64, .f64] .f64 :=
  .ite (.ult (.isub (v# 1) (.word (BitVec.ofNat 64 w716)))
      (.isub (.word (BitVec.ofNat 64 (wZero - w716))) (.and (v# 0) (.word (BitVec.ofNat 64 rtD)))))
    (.note (.rem "v ~ erfc|x|; erfc(x) = 2 - erfc|x| for x < 0.") <|
     .let_ "v" (bigCall (.ofBits64 (v# 1))) <|
      .ite (.ult (v# 3) (.word 0x8000000000000000#64)) (v# 0) (.sub64 (.f64 wTwo) (v# 0)))
    erfcEdgeIR

end

/-! ## The programs are the models -/

private theorem mask_hs (x : Binary64) :
    decide ((bits64 x).toNat < (0x8000000000000000#64).toNat) =
      decide (ExecFloat.Binary.toNatBits x < 2 ^ 63) := by
  rw [sp64_bits]; rfl

/-- The big path in round-to-nearest. -/
private theorem big_evalP {Γ : List Ty} (ax ux : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (c64BigIR false words).evalP rwPool (.cons ax (.cons ux (.cons x ρ))) =
      c64BigF false .nearest words x ax :=
  (Exp.evalM_nearest _ _ _).symm.trans (c64BigIR_evalM false .nearest rwPool words ax ux x ρ)

theorem erfcEdgeIR_eval (x : Binary64) :
    (erfcEdgeIR (Γ := [])).evalP rwPool (.cons (rcM x) (.cons (absW x) (.cons (bits64 x) (.cons x .nil)))) =
      erfcEdge x := by
  unfold erfcEdgeIR
  rw [note_eval, let_eval]
  exact ite_eval rfl rfl (ite_eval rfl rfl (congrArg (f64w wOne64 - · * f64w wC1H)
    (ite_eval (P := (absW x - BitVec.ofNat 64 rtLo).toNat < 0x7ff0000000000001 - rtLo) rfl rfl rfl)))

theorem erfcTail0IR_eval (x : Binary64) :
    erfcTail0IR.evalP rwPool (.cons (rcM x) (.cons (absW x) (.cons (bits64 x) (.cons x .nil)))) =
      erfcTail0 x := by
  exact ite_eval rfl (big_evalP _ _ _ _) (erfcEdgeIR_eval x)

theorem erfcTail5IR_eval (x : Binary64) :
    erfcTail5IR.evalP rwPool (.cons (rcM x) (.cons (absW x) (.cons (bits64 x) (.cons x .nil)))) =
      erfcTail5 x := by
  refine ite_eval rfl ?_ (erfcEdgeIR_eval x)
  rw [note_eval, let_eval]
  refine ite_eval (mask_hs x) ?_ ?_
  · exact big_evalP _ _ _ _
  · exact congrArg (f64w wTwo - ·) (big_evalP _ _ _ _)

/-! ## The values -/

/-- From `27.25` on. -/
theorem tail_zero {x : Binary64} (hx : Fin64 x) (h0 : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h : wZero ≤ ExecFloat.Binary.toNatBits x) : 109 / 4 ≤ val x := by
  have h1 := word_ge hx (c := wZero) (by unfold wZero; norm_num) (by unfold wZero at *; omega)
  rwa [show wordAbs wZero = 109 / 4 by unfold wordAbs wZero; norm_num,
    abs_of_nonneg ((val_word_sign x hx).1 h0)] at h1

/-- Up to `-95/16`. -/
theorem tail_two {x : Binary64} (hx : Fin64 x) (h0 : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x)
    (h : wBig64 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) : val x ≤ -(95 / 16) := by
  have h1 := word_ge hx (c := wBig64) (by unfold wBig64; norm_num) (not_lt.2 h)
  rw [show wordAbs wBig64 = 95 / 16 by unfold wordAbs wBig64; norm_num,
    abs_of_nonpos ((val_word_sign x hx).2.1 h0)] at h1
  linarith only [h1]

/-- Below `2^-30`. -/
theorem tail_tiny {x : Binary64} (hx : Fin64 x) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < rtLo) :
    |val x| ≤ 1 / 2 ^ 30 := by
  refine ((word_cmp hx (c := rtLo) (by unfold rtLo; norm_num)).1 h).le.trans_eq ?_
  unfold wordAbs rtLo; norm_num

private theorem one_val : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

private theorem two_val : Fin64 (f64w wTwo) ∧ val (f64w wTwo) = 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wTwo) (q := 2) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

/-- `1 - x·RN(2/√π)` below `2^-30`. -/
private theorem edge_tiny {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 30) :
    Fin64 (f64w wOne64 - x * f64w wC1H) ∧
      |val (f64w wOne64 - x * f64w wC1H) - erfc (val x)| ≤ ulp (erfc (val x)) := by
  obtain ⟨f1, v1⟩ := one_val
  obtain ⟨fe, e1⟩ := erC_mul hx h
  change Fin64 (x * f64w wC1H) at fe
  change |val (x * f64w wC1H) - erf (val x)| ≤ _ at e1
  generalize x * f64w wC1H = p at *
  have hp : |val p| ≤ 1 / 2 ^ 28 := by
    have h1 := abs_sub_abs_le_abs_sub (val p) (erf (val x))
    have h2 := erf_abs_small h
    have h3 : (1 : ℝ) / 2 ^ 80 ≤ 1 / 2 ^ 30 := by norm_num
    linarith only [h1, h2, e1, h3]
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have fs : Fin64 (f64w wOne64 - p) := sub_fin f1 fe (by
    rw [v1]
    refine le_trans ?_ two64_le
    rw [abs_le]; constructor <;> linarith only [p1, p2, show (1 : ℝ) / 2 ^ 28 ≤ 1 by norm_num])
  refine ⟨fs, ?_⟩
  rw [sub_val fs, v1]
  refine Mathri.F64.faithful ?_
  have hu := ulp_ge (erfc (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hl : 1 / 2 ≤ |erfc (val x)| := by
    have h2 := erf_abs_small h
    refine le_trans ?_ (le_abs_self _)
    unfold FloatLib.Numerics.erfc
    linarith only [(abs_le.1 h2).2, show (1 : ℝ) / 2 ^ 29 ≤ 1 / 2 by norm_num]
  have e2 : 1 - val p - erfc (val x) = -(val p - erf (val x)) := by unfold FloatLib.Numerics.erfc; ring
  rw [e2, abs_neg]
  linarith only [e1, hu, hl]

theorem tinyX_eq {x : Binary64} (h : ¬ (rtLo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x7ff0000000000000)) : tinyX x = x := by
  have h3 := ExecFloat.Binary.toNatBits x |>.mod_lt (show 0 < 2 ^ 63 by norm_num)
  refine ite_eq_right ?_
  rw [BitVec.toNat_sub, sp64_absW, BitVec.toNat_ofNat]
  unfold rtLo at h ⊢; omega

/-- The constants, and `1 - x·RN(2/√π)`. -/
theorem erfcEdge_fin {x : Binary64} (hx : Fin64 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < rtLo ∨
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ wZero ≤ ExecFloat.Binary.toNatBits x) ∨
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ wBig64 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)) :
    Fin64 (erfcEdge x) ∧ |val (erfcEdge x) - erfc (val x)| ≤ ulp (erfc (val x)) := by
  have hw := toNatBits_lt64 x
  have hf := sp64_fin_lt hx
  unfold erfcEdge
  split_ifs with h1 h2 <;> rw [BitVec.toNat_sub, sp64_bits, BitVec.toNat_ofNat] at h1
  · unfold wZero at h1
    exact c64_zero (tail_zero hx (by omega) (by unfold wZero; omega))
  · rw [BitVec.toNat_sub, sp64_bits, BitVec.toNat_ofNat] at h2
    unfold rtM at h2
    exact c64_two (tail_two hx (by omega) (by unfold wBig64; omega))
  · rw [BitVec.toNat_sub, sp64_bits, BitVec.toNat_ofNat] at h2
    have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < rtLo := by
      unfold wZero at h1 h
      unfold rtM at h2
      unfold wBig64 at h
      omega
    rw [tinyX_eq fun k => absurd ht (not_lt.2 k.1)]
    exact edge_tiny hx (tail_tiny hx ht)

theorem absW_eq (x : Binary64) :
    absW x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) :=
  BitVec.eq_of_toNat_eq (by rw [sp64_absW, BitVec.toNat_ofNat]; omega)

/-- **The tail of `erfc_p0`** is within an ulp. -/
theorem erfcTail0_fin {x : Binary64} (hx : Fin64 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < rtLo ∨
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ w716 ≤ ExecFloat.Binary.toNatBits x) ∨
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ wBig64 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)) :
    Fin64 (erfcTail0 x) ∧ |val (erfcTail0 x) - erfc (val x)| ≤ ulp (erfc (val x)) := by
  have hw := toNatBits_lt64 x
  unfold erfcTail0
  split_ifs with h1 <;> rw [BitVec.toNat_sub, sp64_bits, BitVec.toNat_ofNat] at h1
  · rw [absW_eq]
    refine c64BigF_rn hx rfl ?_ ?_ ?_ <;> unfold w716 wZero at * <;> omega
  · refine erfcEdge_fin hx ?_
    unfold w716 at h h1; unfold wZero at h1 ⊢; omega

/-- `2 - v` for an approximation `v` of `erfc a`, `a > 0`. -/
theorem refl_err {v : Binary64} (fv : Fin64 v) {a : ℝ} (ha : 0 < a) {E : ℝ} (hE : E ≤ 1 / 2 ^ 40)
    (hv : |val v - erfc a| ≤ E) : Fin64 (f64w wTwo - v) ∧
      |val (f64w wTwo - v) - erfc (-a)| ≤ E + 1 / 2 ^ 51 := by
  obtain ⟨f2, v2⟩ := two_val
  have h1 := FloatLib.Numerics.erf_pos ha
  have h2 := FloatLib.Numerics.erf_lt_one a
  have e : erfc (-a) = 2 - erfc a := by unfold FloatLib.Numerics.erfc; rw [FloatLib.Numerics.erf_neg]; ring
  have h3 : 0 < erfc a ∧ erfc a < 1 := by
    unfold FloatLib.Numerics.erfc; constructor <;> linarith only [h1, h2]
  obtain ⟨b1, b2⟩ := abs_le.1 hv
  have hz : |2 - val v| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith only [b1, b2, h3.1, h3.2, hE, show (1 : ℝ) / 2 ^ 40 ≤ 1 by norm_num]
  have fs : Fin64 (f64w wTwo - v) := sub_fin f2 fv (by
    rw [v2]; exact hz.trans (le_trans (by norm_num) two64_le))
  refine ⟨fs, ?_⟩
  rw [sub_val fs, v2, e]
  have h4 := roundAt_err (2 - val v)
  rw [u_eq] at h4
  have h5 := η_le
  have h6 := abs_sub_le (Formats.BinaryInterchange.Model.roundAt fmt (2 - val v)) (2 - val v) (2 - erfc a)
  rw [show 2 - val v - (2 - erfc a) = -(val v - erfc a) by ring, abs_neg] at h6
  linarith only [h4, h5, h6, hz, hv, show (1 : ℝ) / 9007199254740992 * 3 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 51 by norm_num]

/-- `erfc` is at least `1` up to `0`. -/
theorem erfc_ge_one {a : ℝ} (ha : 0 < a) : 1 / 2 ^ 53 ≤ ulp (erfc (-a)) := by
  have h1 := FloatLib.Numerics.erf_pos ha
  have hu := ulp_ge (erfc (-a))
  have e : 1 ≤ erfc (-a) := by
    unfold FloatLib.Numerics.erfc; rw [FloatLib.Numerics.erf_neg]; linarith only [h1]
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos (by linarith only [e])] at hu
  linarith only [hu, e]

/-- The middle of `erfcTail5`, on the word. -/
private theorem mid5 (x : Binary64) :
    ((absW x - BitVec.ofNat 64 w716).toNat < (BitVec.ofNat 64 (wZero - w716) - (rcM x &&& BitVec.ofNat 64 rtD)).toNat) =
      (w716 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 <
        if ExecFloat.Binary.toNatBits x < 2 ^ 63 then wZero else wBig64) := by
  have h3 := ExecFloat.Binary.toNatBits x |>.mod_lt (show 0 < 2 ^ 63 by norm_num)
  apply propext
  rw [BitVec.toNat_sub, sp64_absW, BitVec.toNat_ofNat]
  rcases ec_sign x with ⟨hs, hm, -⟩ | ⟨hs, hm, -⟩ <;> rw [hm]
  · rw [show (BitVec.ofNat 64 (wZero - w716) - (0#64 &&& BitVec.ofNat 64 rtD)).toNat = wZero - w716 by decide,
      ite_eq_left hs]
    unfold w716 wZero; omega
  · rw [show (BitVec.ofNat 64 (wZero - w716) - (0xffffffffffffffff#64 &&& BitVec.ofNat 64 rtD)).toNat =
      wBig64 - w716 by decide, ite_eq_right (not_lt.2 hs)]
    unfold w716 wBig64; omega

/-- **The tail of `erfc_p5`** is within `2^3` ulp. -/
theorem erfcTail5_fin {x : Binary64} (hx : Fin64 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < rtLo ∨ w716 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (erfcTail5 x) ∧ |val (erfcTail5 x) - erfc (val x)| ≤ 2 ^ 3 * ulp (erfc (val x)) := by
  have hf := sp64_fin_lt hx
  have h3 := ExecFloat.Binary.toNatBits x |>.mod_lt (show 0 < 2 ^ 63 by norm_num)
  have h8 : ∀ {y : Binary64}, Fin64 y ∧ |val y - erfc (val x)| ≤ ulp (erfc (val x)) →
      Fin64 y ∧ |val y - erfc (val x)| ≤ 2 ^ 3 * ulp (erfc (val x)) := fun ⟨a, b⟩ =>
    ⟨a, b.trans (by linarith only [(abs_nonneg _).trans b])⟩
  unfold erfcTail5 reflS
  simp only [mid5]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left hs, ite_eq_left hs]
    split_ifs with h1
    · refine h8 ?_
      have ex : f64w (absW x).toNat = x := by
        rw [sp64_absW, Nat.mod_eq_of_lt hs]; exact ExecFloat.Binary.ofNatBits_toNatBits x
      rw [ex, absW_eq]
      exact c64BigF_rn hx rfl hs h1.1 h1.2
    · refine h8 (erfcEdge_fin hx ?_)
      rw [Nat.mod_eq_of_lt hs] at h h1 ⊢
      rcases h with h | h
      · exact .inl h
      · exact .inr (.inl ⟨hs, not_lt.1 fun k => h1 ⟨h, k⟩⟩)
  · rw [ite_eq_right hs, ite_eq_right hs]
    have hs' := not_lt.1 hs
    split_ifs with h1
    · have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := le_trans (by unfold w716; norm_num) h1.1
      obtain ⟨fa, wa, -, va⟩ := sp64_abs hx h52
      have va' : val (f64w (absW x).toNat) = |val x| := by
        obtain ⟨-, -, a3, a4⟩ := sp64_abs hx h52
        exact a3.trans a4.symm
      have hx0 : val x ≤ 0 := (val_word_sign x hx).2.1 hs'
      have hx1 : val x ≠ 0 := (val_word_sign x hx).2.2.1 (by omega)
      have ha : 0 < -val x := neg_pos.2 (lt_of_le_of_ne hx0 hx1)
      rw [abs_of_nonpos hx0] at va'
      change ExecFloat.Binary.toNatBits (f64w (absW x).toNat) = _ at wa
      change Fin64 (f64w (absW x).toNat) at fa
      have hb := c64BigF_rn fa (A := ExecFloat.Binary.toNatBits x % 2 ^ 63) (by rw [wa]; omega) (by rw [wa]; omega)
        h1.1 (h1.2.trans (by unfold wBig64 wZero; norm_num))
      rw [va', show BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) = absW (f64w (absW x).toNat) from by
        rw [absW_eq (f64w (absW x).toNat), wa, Nat.mod_mod]] at hb
      obtain ⟨fb, eb⟩ := hb
      have hu : ulp (erfc (-val x)) ≤ 1 / 2 ^ 53 := by
        have k1 := FloatLib.Numerics.erf_pos ha
        have k2 := FloatLib.Numerics.erf_lt_one (-val x)
        have k3 : 0 < erfc (-val x) ∧ erfc (-val x) < 1 := by
          unfold FloatLib.Numerics.erfc; constructor <;> linarith only [k1, k2]
        have := ulp_le_of_lt (v := erfc (-val x)) (E := 0) k3.1.ne' (by norm_num)
          (by rw [abs_of_pos k3.1, zpow_zero]; exact k3.2)
        exact this.trans (le_of_eq (by norm_num))
      obtain ⟨r1, r2⟩ := refl_err fb ha (E := 1 / 2 ^ 53) (by norm_num) (eb.trans hu)
      have r3 := erfc_ge_one ha
      rw [neg_neg] at r2 r3
      refine ⟨r1, r2.trans ?_⟩
      linarith only [r3, show (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 51 ≤ 2 ^ 3 * (1 / 2 ^ 53) by norm_num]
    · refine h8 (erfcEdge_fin hx ?_)
      rcases h with h | h
      · exact .inl h
      · exact .inr (.inr ⟨hs', not_lt.1 fun k => h1 ⟨h, k⟩⟩)

/-! ## The ends -/

private theorem edge_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (erfcEdge x) = true := by
  have h := sp64_nan_word hx
  have hw := toNatBits_lt64 x
  unfold erfcEdge
  rw [ite_eq_right (by rw [BitVec.toNat_sub, sp64_bits, BitVec.toNat_ofNat]; unfold wZero; omega),
    ite_eq_right (by rw [BitVec.toNat_sub, sp64_bits, BitVec.toNat_ofNat]; unfold rtM; omega),
    tinyX_eq fun k => by omega]
  have hn := nan_mul64 hx (f64w wC1H)
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hSub]
  exact Formats.BinaryInterchange.Model.isNaN_sub_of_isNaN (Or.inr hn) _

/-- What is `erfcEdge` on the special inputs has the ends of `erfc`. -/
private theorem ends_of {f : Binary64 → Binary64} (h1 : ∀ x, ExecFloat.Binary.isNaN x = true → f x = erfcEdge x)
    (h2 : ∀ w ∈ [0x7ff0000000000000, 0xfff0000000000000, 0, 2 ^ 63],
      f (ExecFloat.Binary.ofNatBits w) = erfcEdge (ExecFloat.Binary.ofNatBits w)) : ErfcEnds64 f := by
  refine ⟨fun x hx => by rw [h1 x hx]; exact edge_nan hx, ?_, ?_, fun x hx h0 => ?_⟩
  · rw [h2 _ (by simp)]; decide +kernel
  · rw [h2 _ (by simp)]; decide +kernel
  · have hz := sp64_zero hx h0
    have hw := toNatBits_lt64 x
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x]
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63) with e | e <;>
      rw [e, h2 _ (by simp)] <;> decide +kernel

theorem erfcTail0_ends : ErfcEnds64 erfcTail0 := by
  refine ends_of (fun x hx => ite_eq_right ?_) fun w hw => ite_eq_right ?_
  · have h := sp64_nan_word hx
    have hw := toNatBits_lt64 x
    rw [BitVec.toNat_sub, sp64_bits, BitVec.toNat_ofNat]; unfold w716 wZero; omega
  · revert w; decide +kernel

theorem erfcTail5_ends : ErfcEnds64 erfcTail5 := by
  refine ends_of (fun x hx => ite_eq_right ?_) fun w hw => ite_eq_right ?_
  · have h := sp64_nan_word hx
    rw [mid5]
    rintro ⟨-, h2⟩
    split_ifs at h2
    · unfold wZero at h2; omega
    · unfold wBig64 at h2; omega
  · revert w; decide +kernel

/-- **A program that is a tail outside its fast path** keeps `2^p` ulp when both do. -/
theorem erfcSpec64_tail {f T : Binary64 → Binary64} {p : ℕ} (hT : ErfcEnds64 T)
    (h : ∀ x, f x = T x ∨ (Fin64 x ∧ val x ≠ 0))
    (hf : ∀ x, Fin64 x → Fin64 (f x) ∧ |val (f x) - erfc (val x)| ≤ 2 ^ (p : ℤ) * ulp (erfc (val x))) :
    ErfcSpec64 f p := by
  obtain ⟨g2, g3, g4, g5⟩ := hT
  refine ⟨hf, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases h x with e | e
    · rw [e]; exact g2 x hx
    · exact absurd e.1 (nan_not_fin hx)
  · exact (h _).elim (·.trans g3) fun e => absurd e.1 (by decide +kernel)
  · exact (h _).elim (·.trans g4) fun e => absurd e.1 (by decide +kernel)
  · exact (h x).elim (·.trans (g5 x hx h0)) fun e => absurd h0 e.2

end Mathri.Erfc
