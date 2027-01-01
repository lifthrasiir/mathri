/-
The directed modes of the binary64 `erf` with FMA (`Mathri.Erf.erfAnyDirFn`, docs/erf.md) round `erf x` correctly:
from the rows' pair (`Mathri.Erf.naRow_near`) by a rounding test, below `2^-30` from two bounds of `erf x` that round
alike, and from `95/16` on as `±(1 - 2^-56)`.
-/
module

public import Mathri.Erf.F64.AnyMode.Red
public import Mathri.Erf.F64.AnyMode.NoFma.Model
import Mathri.Erf.F64.AnyMode.NoFma.Spec
import Mathri.Erf.F64.Range
import Mathri.F64.TinyStep
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.Real.Erf

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_neg)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `|x|`'s word is in the tiny range. -/
abbrev NaTiny (x : Binary64) : Prop := (absW x - BitVec.ofNat 64 naL).toNat < wTiny64 - naL

/-- The operands of the tail. -/
def naU (x : Binary64) : Binary64 :=
  if NaTiny x then x
  else ExecFloat.Binary.ofNatBits (bits64 x &&& 0x8000000000000000#64 ^^^ 0xbff0000000000000#64).toNat

def naHf (x : Binary64) : Binary64 := if NaTiny x then f64w naCh else f64w 0xbff0000000000000

/-- `h·u + u·c`, `c` a word, in the mode `m`. -/
def naT (m : Mode) (w : ℕ) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (naHf x) (naU x) (ExecFloat.Binary.mul (naU x) (f64w w) m) m

/-- The two bounds of the program: equal where it decides. -/
def naPair (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let ax := bits64 x &&& 0x7fffffffffffffff#64
  if (ax - BitVec.ofNat 64 wTiny64).toNat < wBig64 - wTiny64 then
    let h := a64Sgn (naRow m T ax).1 x
    let l := a64Sgn (naRow m T ax).2.1 x
    let w := ExecFloat.Binary.mul h (naRow m T ax).2.2 m
    (lbDD m w h l, ubDD m w h l)
  else (naT m naLo x, naT m naHi x)

/-- Whether the program decides `x`. -/
def NaOK (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Prop :=
  (absW x - BitVec.ofNat 64 naL).toNat < 0x7ff0000000000000 - naL ∧
    bits64 (naPair m T x).1 = bits64 (naPair m T x).2

instance (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Decidable (NaOK m T x) := by
  unfold NaOK; infer_instance

theorem naRowIR_evalM {Γ : List Ty} (m : Mode) (T : List (BitVec 64)) (am : BitVec 64) (ρ : Env Γ) :
    (naRowIR T).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons am ρ) =
      ((naRow m T am).1, (naRow m T am).2.1, (naRow m T am).2.2, ()) := by
  simp only [naRowIR, naRowC, Exp.evalM, Env.get, rowKerMIR_evalM, rwIR]
  rfl

theorem erfAnyDirIR_evalM (m : Mode) (T : List (BitVec 64)) (x : Binary64) :
    (erfAnyDirIR T).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      ((naPair m T x).1, bits64 (naPair m T x).1 ^^^ bits64 (naPair m T x).2, ()) := by
  have e1 : (BitVec.ofNat 64 (wBig64 - wTiny64)).toNat = wBig64 - wTiny64 := rfl
  have e2 : (BitVec.ofNat 64 (wTiny64 - naL)).toNat = wTiny64 - naL := rfl
  unfold naPair
  simp only [erfAnyDirIR, naTailIR, Exp.evalM, Env.get, decide_eq_true_eq, e1, e2]
  by_cases h1 : ((bits64 x &&& 0x7fffffffffffffff#64) - BitVec.ofNat 64 wTiny64).toNat < wBig64 - wTiny64
  · simp only [h1, ite_true, naRowIR_evalM]
    rfl
  · simp only [h1, ite_false]
    rfl

/-- **The program is the model.** -/
theorem erfAnyDirFn_runM (m : Mode) (T : List (BitVec 64)) (g : Fn1D) (cold name : String) (x : Binary64) :
    (erfAnyDirFn T g cold name).runM m x = if NaOK m T x then (naPair m T x).1 else g.runM m x := by
  unfold Fn1D.runM erfAnyDirFn
  have e1 : (BitVec.ofNat 64 (0x7ff0000000000000 - naL)).toNat = 0x7ff0000000000000 - naL := rfl
  have hp := erfAnyDirIR_evalM m T x
  simp only [Exp.evalM, Env.get, Fn1D.cold, decide_eq_true_eq, e1]
  simp only [show ∀ y : Binary64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) = bits64 y from fun _ => rfl]
  erw [hp]
  by_cases h1 : ((bits64 x &&& 0x7fffffffffffffff#64) - BitVec.ofNat 64 naL).toNat < 0x7ff0000000000000 - naL
  · by_cases h2 : bits64 (naPair m T x).1 = bits64 (naPair m T x).2
    · rw [ite_eq_left (show NaOK m T x from ⟨h1, h2⟩)]
      refine ite_eq_left ?_
      exact (ite_eq_left h1).trans (BitVec.xor_eq_zero_iff.2 h2)
    · rw [ite_eq_right (show ¬ NaOK m T x from fun h => h2 h.2)]
      refine ite_eq_right ?_
      exact fun h => h2 (BitVec.xor_eq_zero_iff.1 ((ite_eq_left h1).symm.trans h))
  · rw [ite_eq_right (show ¬ NaOK m T x from fun h => h1 h.1)]
    refine ite_eq_right ?_
    exact fun h => absurd ((ite_eq_right h1).symm.trans h) (by decide)

/-! ## The tiny arguments -/

private theorem vch : Fin64 (f64w naCh) ∧ val (f64w naCh) = 5081767996463981 / 4503599627370496 := by
  have := of_decodes (w := naCh) (q := 5081767996463981 / 4503599627370496) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vlo : Fin64 (f64w naLo) ∧ val (f64w naLo) = (dq naLo : ℚ) := of_decodes (decodes_dq (by decide +kernel))

private theorem vhi : Fin64 (f64w naHi) ∧ val (f64w naHi) = (dq naHi : ℚ) := of_decodes (decodes_dq (by decide +kernel))

private theorem lo_bd : (0 : ℝ) < (dq naLo : ℚ) ∧ ((dq naLo : ℚ) : ℝ) < 1 / 2 ^ 55 := by
  have h : 0 < dq naLo ∧ dq naLo < 1 / 2 ^ 55 := by decide +kernel
  exact ⟨by exact_mod_cast h.1, by have := (Rat.cast_lt (K := ℝ)).2 h.2; push_cast at this; exact this⟩

private theorem hi_bd : (0 : ℝ) < (dq naHi : ℚ) ∧ ((dq naHi : ℚ) : ℝ) < 1 / 2 ^ 55 := by
  have h : 0 < dq naHi ∧ dq naHi < 1 / 2 ^ 55 := by decide +kernel
  exact ⟨by exact_mod_cast h.1, by have := (Rat.cast_lt (K := ℝ)).2 h.2; push_cast at this; exact this⟩

set_option maxRecDepth 100000 in
/-- `2/√π` between `ch + lo` and `ch + hi`, `0.99·2^-61` away from each. -/
private theorem k_encl :
    (5081767996463981 : ℝ) / 4503599627370496 + (dq naLo : ℚ) + 99 / 100 / 2 ^ 61 ≤ 2 / √Real.pi ∧
      2 / √Real.pi + 99 / 100 / 2 ^ 61 ≤ (5081767996463981 : ℝ) / 4503599627370496 + (dq naHi : ℚ) := by
  have h : (5081767996463981 / 4503599627370496 : ℚ) + dq naLo + 99 / 100 / 2 ^ 61 ≤ (erfK0Encl 130).lo ∧
      (erfK0Encl 130).hi + 99 / 100 / 2 ^ 61 ≤ (5081767996463981 / 4503599627370496 : ℚ) + dq naHi := by
    decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).2 h.1
  have h2 := (Rat.cast_le (K := ℝ)).2 h.2
  push_cast at h1 h2
  have c := erfK0Encl_contains 130
  unfold FloatLib.Numerics.RationalInterval.Contains at c
  exact ⟨h1.trans c.1, le_trans (by linarith only [c.2]) h2⟩

private theorem k_bounds : 1128 / 1000 ≤ 2 / √Real.pi ∧ 2 / √Real.pi ≤ 1129 / 1000 := by
  obtain ⟨h1, h2⟩ := k_encl
  have l := lo_bd.1
  have r := hi_bd.2
  norm_num at h1 h2 r ⊢
  constructor <;> linarith only [h1, h2, l, r]

/-- `erf X` against `2/√π·X` for a tiny `X`, and it is no smaller than `X`. -/
private theorem erf_tiny30 {X : ℝ} (h : |X| < 1 / 2 ^ 30) :
    |erf X - 2 / √Real.pi * X| ≤ |X| * (77 / 100 / 2 ^ 61) ∧ |X| ≤ |erf X| := by
  have key : ∀ a : ℝ, 0 ≤ a → a < 1 / 2 ^ 30 → |erf a - 2 / √Real.pi * a| ≤ a * (77 / 100 / 2 ^ 61) := by
    intro a ha h1
    rcases ha.eq_or_lt with rfl | ha
    · simp
    have hs := erf_div_series ha 1
    have hT : pv (erfT 1) (a ^ 2) = 1 := by simp [erfT, pv]
    rw [hT] at hs
    norm_num at hs
    have e : erf a - 2 / √Real.pi * a =
        2 / √Real.pi * a * ((∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) / a - 1) := by
      unfold FloatLib.Numerics.erf; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have ha2 : a ^ 2 ≤ 1 / 2 ^ 60 := by
      have := pow_le_pow_left₀ ha.le h1.le 2
      refine this.trans (le_of_eq ?_); norm_num
    have hk := k_bounds.2
    calc 2 / √Real.pi * a * |(∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) / a - 1|
        ≤ 1129 / 1000 * a * (a ^ 2 / 3) := by gcongr
      _ ≤ a * (77 / 100 / 2 ^ 61) := by
        have := mul_le_mul_of_nonneg_left ha2 ha.le
        norm_num at this ⊢; linarith only [this, ha]
  have hb : |erf X - 2 / √Real.pi * X| ≤ |X| * (77 / 100 / 2 ^ 61) := by
    rcases le_total 0 X with s | s
    · rw [abs_of_nonneg s] at h ⊢; exact key X s h
    · rw [abs_of_nonpos s] at h ⊢
      have := key (-X) (neg_nonneg.2 s) h
      rwa [erf_neg, mul_neg, ← neg_sub', abs_neg] at this
  refine ⟨hb, ?_⟩
  have h1 := abs_sub_abs_le_abs_sub (2 / √Real.pi * X) (erf X)
  rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : 0 < 2 / √Real.pi)] at h1
  have h2 := mul_le_mul_of_nonneg_right k_bounds.1 (abs_nonneg X)
  have aX := abs_nonneg X
  norm_num at h2 hb ⊢; linarith only [h1, h2, hb, aX]

/-- One of the bounds: `h·x + RM(x·c)` rounded. -/
private theorem tiny_end (m : Mode) {x c : Binary64} {L : ℝ} (hx : Fin64 x) (fc : Fin64 c) (vc : val c = L)
    (l0 : 0 < L) (l1 : L < 1 / 2 ^ 55) (h0 : 1 / 2 ^ 950 ≤ |val x|) (h1 : |val x| ≤ 1) :
    ∃ d : ℝ, |d - val x * L| ≤ |val x| * (1 / 2 ^ 100) ∧
      Fin64 (ExecFloat.Binary.fma (f64w naCh) x (ExecFloat.Binary.mul x c m) m) ∧
      val (ExecFloat.Binary.fma (f64w naCh) x (ExecFloat.Binary.mul x c m) m) =
        Model.roundAt fmt (5081767996463981 / 4503599627370496 * val x + d) m := by
  obtain ⟨fh, vh⟩ := vch
  have aX := abs_nonneg (val x)
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have aXL : |val x * L| ≤ |val x| * (1 / 2 ^ 55) := by
    rw [abs_mul, abs_of_pos l0]; exact mul_le_mul_of_nonneg_left l1.le aX
  obtain ⟨fm, vm⟩ := mulM_spec m hx fc (by
    rw [vc]; norm_num at aXL ⊢; norm_num at big; linarith only [aXL, h1, aX, big])
  rw [vc] at vm
  have em := roundAtM_err m (val x * L)
  rw [← vm, u_eq] at em
  have hη : η ≤ |val x| * (1 / 2 ^ 103) := by
    have : η ≤ 1 / 2 ^ 950 * (1 / 2 ^ 103) := by
      rw [show (1 : ℝ) / 2 ^ 950 * (1 / 2 ^ 103) = 2 ^ (-1053 : ℤ) by
        rw [zpow_neg, show (1053 : ℤ) = ((950 + 103 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_add, one_div,
          one_div, mul_inv]]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (mul_le_mul_of_nonneg_right h0 (by norm_num))
  have ed : |val (ExecFloat.Binary.mul x c m) - val x * L| ≤ |val x| * (1 / 2 ^ 100) := by
    norm_num at em aXL hη ⊢; linarith only [em, aXL, hη, aX]
  have ad := abs_le_of_sub ed
  obtain ⟨f, v⟩ := fmaM_val m fh hx fm (by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, vh, abs_of_pos (by norm_num : (0 : ℝ) < 5081767996463981 / 4503599627370496)]
    norm_num at ad aXL ⊢; norm_num at big
    linarith only [ad, aXL, h1, aX, big])
  rw [vh] at v
  exact ⟨_, ed, f, v⟩

private theorem naTiny_round (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 950 ≤ |val x|)
    (h1 : |val x| < 1 / 2 ^ 30) (ht : NaTiny x) (he : naT m naLo x = naT m naHi x) :
    IsRound m (erf (val x)) (naT m naLo x) := by
  have h1' : |val x| ≤ 1 := h1.le.trans (by norm_num)
  have eu : naU x = x := ite_eq_left ht
  have eh : naHf x = f64w naCh := ite_eq_left ht
  unfold naT at he ⊢
  rw [eu, eh] at he ⊢
  obtain ⟨d, ed, fy, vy⟩ := tiny_end m hx vlo.1 vlo.2 lo_bd.1 lo_bd.2 h0 h1'
  obtain ⟨d', ed', -, vz⟩ := tiny_end m hx vhi.1 vhi.2 hi_bd.1 hi_bd.2 h0 h1'
  obtain ⟨n1, n2⟩ := erf_tiny30 h1
  obtain ⟨k1, k2⟩ := k_encl
  have eq : Model.roundAt fmt (5081767996463981 / 4503599627370496 * val x + d) m =
      Model.roundAt fmt (5081767996463981 / 4503599627370496 * val x + d') m := by rw [← vy, ← vz, he]
  have rng1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |erf (val x)| := by
    refine le_trans ?_ (h0.trans n2)
    rw [show (1 : ℝ) / 2 ^ 950 = 2 ^ (-950 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have rng2 : |erf (val x)| ≤ 2 ^ (900 : ℤ) := by
    refine le_trans ?_ (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 900))
    have a := FloatLib.Numerics.erf_lt_one (val x)
    have b := FloatLib.Numerics.erf_lt_one (-val x)
    rw [erf_neg] at b
    rw [abs_le]; exact ⟨by linarith only [b], a.le⟩
  refine isRound_norm fy (vy.trans ?_) rng1 rng2
  set X := val x with hX
  generalize ((dq naLo : ℚ) : ℝ) = L at ed k1
  generalize ((dq naHi : ℚ) : ℝ) = U at ed' k2
  obtain ⟨a1, a2⟩ := abs_le.1 ed
  obtain ⟨b1, b2⟩ := abs_le.1 ed'
  obtain ⟨c1, c2⟩ := abs_le.1 n1
  rcases le_total 0 X with s | s
  · rw [abs_of_nonneg s] at a1 a2 b1 b2 c1 c2
    have t1 := mul_le_mul_of_nonneg_left k1 s
    have t2 := mul_le_mul_of_nonneg_left k2 s
    refine (roundAtM_squeeze m ?_ ?_ eq).symm
    · norm_num at a2 c1 t1 ⊢; linarith only [a2, c1, t1, s]
    · norm_num at b1 c2 t2 ⊢; linarith only [b1, c2, t2, s]
  · rw [abs_of_nonpos s] at a1 a2 b1 b2 c1 c2
    have t1 := mul_le_mul_of_nonpos_left k1 s
    have t2 := mul_le_mul_of_nonpos_left k2 s
    refine ((roundAtM_squeeze m ?_ ?_ eq.symm).trans eq.symm).symm
    · norm_num at b2 c1 t2 ⊢; linarith only [b2, c1, t2, s]
    · norm_num at a1 c2 t1 ⊢; linarith only [a1, c2, t1, s]

/-! ## The huge arguments -/

private theorem naU_far {x : Binary64} (h : ¬ NaTiny x) :
    Fin64 (naU x) ∧ val (naU x) = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then -1 else 1 := by
  rw [show naU x = _ from ite_eq_right h, sp64_sign_mask _ (toNatBits_lt64 x)]
  have h1 := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have h2 := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  push_cast at h1 h2
  split_ifs
  · exact h2
  · exact h1

/-- In the modes of a nearest or of an away kind, all of `[1 - 2^-54, 1]` rounds to `1`. -/
private theorem one_round {m : Mode} (hm : ¬ (m = .down ∨ m = .up ∨ m = .towardZero)) :
    (∀ w : ℝ, 1 - 1 / 2 ^ 54 ≤ w → w ≤ 1 → Model.roundAt fmt w m = 1) ∧
      ∀ w : ℝ, 1 - 1 / 2 ^ 54 ≤ w → w ≤ 1 → Model.roundAt fmt (-w) m = -1 := by
  have g1 : OnGrid (1 : ℝ) := by have := onGrid_of_int 1 0 (by norm_num) (by norm_num); simpa using this
  have a1 := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have a2 := of_decodes (w := 0xbc90000000000000) (q := -(1 / 2 ^ 54)) (by decide +kernel)
  have b1 := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  have b2 := of_decodes (w := 0x3c90000000000000) (q := 1 / 2 ^ 54) (by decide +kernel)
  push_cast at a1 a2 b1 b2
  have s1 := (addM_spec m a1.1 a2.1 (by rw [a1.2, a2.2]; norm_num)).2
  have s2 := (addM_spec m b1.1 b2.1 (by rw [b1.2, b2.2]; norm_num)).2
  have e1 : ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64)
      (ExecFloat.Binary.ofNatBits 0xbc90000000000000) m = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
    cases m <;> first | decide +kernel | exact absurd (by simp) hm
  have e2 : ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64)
      (ExecFloat.Binary.ofNatBits 0x3c90000000000000) m = ExecFloat.Binary.ofNatBits 0xbff0000000000000 := by
    cases m <;> first | decide +kernel | exact absurd (by simp) hm
  rw [e1, a1.2, a2.2] at s1
  rw [e2, b1.2, b2.2] at s2
  refine ⟨fun w h1 h2 => le_antisymm ?_ ?_, fun w h1 h2 => le_antisymm ?_ ?_⟩
  · exact (Model.roundAt_mono fmt h2 m).trans (roundAtM_of_onGrid m g1).le
  · exact s1.le.trans (Model.roundAt_mono fmt (by linarith only [h1]) m)
  · exact (Model.roundAt_mono fmt (by linarith only [h1]) m).trans s2.ge
  · exact (roundAtM_of_onGrid m (onGrid_neg g1)).ge.trans (Model.roundAt_mono fmt (by linarith only [h2]) m)

private theorem naFar_round {m : Mode} {x : Binary64} (hx : Fin64 x)
    (h : 95 / 16 ≤ |val x|) (h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (ht : ¬ NaTiny x) :
    IsRound m (erf (val x)) (naT m naLo x) := by
  obtain ⟨b1, b2⟩ := erf_big64 h
  obtain ⟨fu, vu⟩ := naU_far ht
  obtain ⟨fl, vl⟩ := vlo
  obtain ⟨l0, l1⟩ := lo_bd
  have eh : naHf x = f64w 0xbff0000000000000 := ite_eq_right ht
  obtain ⟨fh, vh⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  change Fin64 (f64w 0xbff0000000000000) at fh
  change val (f64w 0xbff0000000000000) = _ at vh
  push_cast at vh
  have es := erf_sgn hx h52
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have gl : OnGrid ((dq naLo : ℚ) : ℝ) := by rw [← vl]; exact onGrid_val fl
  unfold naT
  rw [eh]
  obtain ⟨σ, hσ, hu', hv⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ val (naU x) = -σ ∧ erf (val x) = σ * erf |val x| := by
    split_ifs at vu es
    · exact ⟨1, .inl rfl, vu, by rw [es, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [vu]; norm_num, by rw [es]; ring⟩
  have aσ : |σ| = 1 := by rcases hσ with e | e <;> rw [e] <;> norm_num
  have ss : σ * σ = 1 := by rcases hσ with e | e <;> rw [e] <;> norm_num
  have gp : OnGrid (-σ * ((dq naLo : ℚ) : ℝ)) := by
    rcases hσ with e | e <;> rw [e]
    · rw [neg_one_mul]; exact onGrid_neg gl
    · rw [neg_neg, one_mul]; exact gl
  have ap : |-σ * ((dq naLo : ℚ) : ℝ)| = ((dq naLo : ℚ) : ℝ) := by
    rw [abs_mul, abs_neg, aσ, one_mul, abs_of_pos l0]
  have l2 : ((dq naLo : ℚ) : ℝ) ≤ 1 := l1.le.trans (by norm_num)
  obtain ⟨fm, vm⟩ := mulM_exact m fu fl (by rw [vl, hu', ap]; linarith only [big, l2])
    (by rw [vl, hu']; exact gp)
  rw [vl, hu'] at vm
  obtain ⟨fy, vy⟩ := fmaM_val m fh fu fm (by
    rw [vh, hu', vm]
    refine (abs_add_le _ _).trans ?_
    rw [ap, abs_mul, abs_neg, abs_neg, aσ, abs_one]
    linarith only [big, l2])
  rw [vh, hu', vm, show (-1 : ℝ) * -σ = σ by ring] at vy
  have l1' : ((dq naLo : ℚ) : ℝ) < 1 / 2 ^ 53 := l1.trans (by norm_num)
  by_cases hm : m = .down ∨ m = .up ∨ m = .towardZero
  swap
  · obtain ⟨p1, p2⟩ := one_round hm
    have l3 : ((dq naLo : ℚ) : ℝ) ≤ 1 / 2 ^ 54 := l1.le.trans (by norm_num)
    have b1' : 1 - 1 / 2 ^ 54 ≤ erf |val x| := by norm_num at b1 ⊢; linarith only [b1]
    have ev : |erf (val x)| = erf |val x| := by
      rw [hv, abs_mul, aσ, one_mul, abs_of_nonneg (le_trans (by norm_num) b1')]
    refine isRound_norm fy (vy.trans ?_) ?_ ?_
    · rcases hσ with e | e <;> rw [hv, e]
      · rw [one_mul, p1 _ b1' b2.le, p1 _ (by linarith only [l3]) (by linarith only [l0])]
      · rw [neg_one_mul, p2 _ b1' b2.le, show -1 + - -1 * ((dq naLo : ℚ) : ℝ) = -(1 - ((dq naLo : ℚ) : ℝ)) by ring,
          p2 _ (by linarith only [l3]) (by linarith only [l0])]
    · rw [ev]; refine le_trans ?_ b1'
      refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -1)).trans (by norm_num)
    · rw [ev]; exact b2.le.trans (one_le_zpow₀ (by norm_num) (by norm_num))
  -- the value is that of `±1` less the least normal number
  have e : ExecFloat.Binary.fma (f64w 0xbff0000000000000) (naU x) (ExecFloat.Binary.mul (naU x) (f64w naLo) m) m =
      stepM m false (nfOne x) := by
    rw [show naU x = _ from ite_eq_right ht]
    unfold nfOne
    rw [sp64_sign_mask _ (toNatBits_lt64 x)]
    split_ifs <;> rcases hm with rfl | rfl | rfl <;> decide +kernel
  rw [e]
  obtain ⟨fs, vs⟩ := nfOne_spec x
  have as1 : |val (nfOne x)| = 1 := by rw [vs]; split_ifs <;> norm_num
  refine stepM_isRound hm fs ?_ ?_ ?_ ?_
  · rw [as1]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  · rw [as1]; exact one_le_zpow₀ (by norm_num) (by norm_num)
  · simp only [Bool.false_eq_true, ite_false]
    rw [vs, es]
    split_ifs <;> nlinarith only [b1, b2]
  · rw [as1, vs, es]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [b1, b2]

/-! ## The program -/

/-- The rounding test, made by the program itself: where it passes, `h + (l - w)` is finite, so no NaN. -/
theorem zivDDN_round (m : Mode) {E h l : Binary64} {v e B : ℝ} (H : NearDD E h l v e B) (hv : |v| ≤ 2)
    (hc : zivEq m (ExecFloat.Binary.mul h E m) h l) : IsRound m v (lbDD m (ExecFloat.Binary.mul h E m) h l) := by
  have hz : zivDDN m E h l = lbDD m (ExecFloat.Binary.mul h E m) h l := ite_eq_left hc
  rcases zivDDN_spec m H with h0 | h0
  swap
  · rwa [hz] at h0
  exfalso
  have big : (64 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη : η ≤ 1 := (η_le).trans (by norm_num)
  have e0 : 0 ≤ e := by have := H.hB0; have := H.hBe; linarith only [H.hB0, H.hBe]
  have e1 : e ≤ 1 := H.he1.trans (by norm_num)
  have al : |val l| ≤ 1 := H.hl.trans (by linarith only [hv])
  have ah : |val h| ≤ 5 := by
    have a := H.hv
    have b : B * |v| ≤ 2 := (mul_le_mul (by linarith only [H.hBe, e1] : B ≤ 1) hv (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have c := abs_sub_abs_le_abs_sub (val h) (v - val l)
    rw [show val h - (v - val l) = val h + val l - v by ring] at c
    have d := abs_sub v (val l)
    linarith only [a, b, c, d, hv, al]
  have small : ∀ {z t : ℝ}, z = Model.roundAt fmt t m → |t| ≤ 16 → |z| ≤ |t| + 3 := fun {z t} hz ht => by
    have r := roundAtM_err m t
    rw [← hz, u_eq] at r
    have s := abs_le_of_sub r
    norm_num at s; linarith only [s, ht, hη]
  have pw : |val h * val E| ≤ 5 := by
    rw [H.hE, abs_mul, abs_of_nonneg e0]
    calc |val h| * e ≤ 5 * 1 := mul_le_mul ah e1 e0 (by norm_num)
      _ = 5 := by norm_num
  obtain ⟨fw, vw⟩ := mulM_spec m H.fh H.fE (by linarith only [pw, big])
  have aw := small vw (by linarith only [pw])
  have p1 := abs_sub (val l) (val (ExecFloat.Binary.mul h E m))
  obtain ⟨fd, vd⟩ := subM_spec m H.fl fw (by linarith only [p1, al, aw, pw, big])
  have ad := small vd (by linarith only [p1, al, aw, pw])
  have p2 := abs_add_le (val h) (val (ExecFloat.Binary.sub l (ExecFloat.Binary.mul h E m) m))
  obtain ⟨fy, -⟩ := addM_spec m H.fh fd (by linarith only [p1, p2, al, aw, pw, ad, ah, big])
  change Fin64 (lbDD m (ExecFloat.Binary.mul h E m) h l) at fy
  rw [← hz, h0] at fy
  exact absurd fy (by decide +kernel)

/-- **Where the program decides, it rounds `erf x`**, in every mode. -/
theorem naPair_round {T : List (BitVec 64)} (hT : NfRowsOK true T) {m : Mode} {x : Binary64} (h : NaOK m T x) :
    IsRound m (erf (val x)) (naPair m T x).1 := by
  obtain ⟨r, he⟩ := h
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  have eL : (BitVec.ofNat 64 naL).toNat = naL := rfl
  have eT : (BitVec.ofNat 64 wTiny64).toNat = wTiny64 := rfl
  have hr : naL ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
    rw [BitVec.toNat_sub, hax, eL] at r
    unfold naL at r ⊢; omega
  have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by have := hr.1; unfold naL at this; omega
  have hx : Fin64 x := by rw [Fin64, fin_iff_word64]; omega
  have av := abs_word hx h52
  unfold naPair at he ⊢
  dsimp only at he ⊢
  by_cases c1 : ((bits64 x &&& 0x7fffffffffffffff#64) - BitVec.ofNat 64 wTiny64).toNat < wBig64 - wTiny64
  · rw [ite_eq_left c1] at he ⊢
    have r : wTiny64 ≤ (bits64 x &&& 0x7fffffffffffffff#64).toNat ∧
        (bits64 x &&& 0x7fffffffffffffff#64).toNat < wBig64 := by
      rw [BitVec.toNat_sub, eT] at c1
      have := (bits64 x &&& 0x7fffffffffffffff#64).isLt
      unfold wTiny64 wBig64 at *
      omega
    obtain ⟨e, B, -, -, H⟩ := naRow_near m hT r.1 r.2
    rw [hax, ← av] at H
    have H' : NearDD (naRow m T (bits64 x &&& 0x7fffffffffffffff#64)).2.2
        (a64Sgn (naRow m T (bits64 x &&& 0x7fffffffffffffff#64)).1 x)
        (a64Sgn (naRow m T (bits64 x &&& 0x7fffffffffffffff#64)).2.1 x) (erf (val x)) e B := by
      rw [sp64_sgn, sp64_sgn, erf_sgn hx h52]
      split_ifs
      · exact H
      · exact nearDD_neg H
    refine zivDDN_round m H' ?_ he
    rw [abs_le]
    have a := FloatLib.Numerics.erf_lt_one (val x)
    have b := FloatLib.Numerics.erf_lt_one (-val x)
    rw [erf_neg] at b
    exact ⟨by linarith only [b], by linarith only [a]⟩
  rw [ite_eq_right c1] at he ⊢
  have he' : naT m naLo x = naT m naHi x := by
    have := congrArg BitVec.toNat he
    rw [sp64_bits, sp64_bits] at this
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (naT m naLo x), this, ExecFloat.Binary.ofNatBits_toNatBits]
  by_cases c2 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wTiny64
  · refine naTiny_round m hx ?_ ?_ ?_ he'
    · have e : wordAbs naL = 1 / 2 ^ 950 := by
        unfold wordAbs naL
        norm_num
      rw [av, ← e]; exact sp64_le (by unfold naL; norm_num) hr.1
    · have e : wordAbs wTiny64 = 1 / 2 ^ 30 := by unfold wordAbs wTiny64; norm_num
      rw [av, ← e, ← hax]; exact wordAbs_lt (by omega) c2
    · unfold NaTiny
      rw [BitVec.toNat_sub, hax, eL]
      have := hr.1
      rw [hax] at c2
      unfold naL wTiny64 at *; omega
  · have hbig : wBig64 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      rw [BitVec.toNat_sub, eT, hax] at c1
      rw [hax] at c2
      unfold wTiny64 wBig64 at *
      omega
    refine naFar_round hx ?_ h52 ?_
    · have e : wordAbs wBig64 = 95 / 16 := by unfold wordAbs wBig64; norm_num
      rw [av, ← e]; exact sp64_le (by unfold wBig64; norm_num) hbig
    · unfold NaTiny
      rw [BitVec.toNat_sub, hax, eL]
      unfold naL wTiny64 wBig64 at *; omega

/-- **`mathri_erf_cr` in the directed modes** (the theorem holds in every mode): `erf x` rounded, where `g`
rounds it. -/
theorem erfAnyDirFn_isRound {T : List (BitVec 64)} (hT : NfRowsOK true T) {g : Fn1D} {cold name : String} {m : Mode} {x : Binary64} (hg : IsRound m (erf (val x)) (g.runM m x)) :
    IsRound m (erf (val x)) ((erfAnyDirFn T g cold name).runM m x) := by
  rw [erfAnyDirFn_runM]
  split_ifs with h
  · exact naPair_round hT h
  · exact hg

end Mathri.Erf
