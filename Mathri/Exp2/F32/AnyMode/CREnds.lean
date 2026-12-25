/-
A correctly rounded binary32 program inside the shell of the faithful programs of every mode
(`e2FGW`): the family's ends first, then the program (`e2IRGC`). A program correctly rounded in a
directed mode may differ from the family's ends (`MAX` for an overflow in round-down, the least
subnormal for an underflow in round-up); inside this shell it keeps the promise of `p0` of the
`exp` families in every mode, which makes it a fallback outside round-to-nearest
(`Mathri.AltMode32`) for programs of the same family (`e2FnGC`):

    |x| < fw (word):  body(x)                 far from the ends: one test on the hot path
    x finite:         x ≥ hi → +∞,  x < lo → +0,  otherwise body(x)
    x non-finite:     +∞ → +∞, -∞ → +0, NaN → NaN

The body is a C function of its own, printed once. `e2FnGC_runM`: the program in a mode `m`. `isRound_err_ulp`: a
rounding in any direction of `v ∈ [0, MAX]` is a finite binary32 within one ulp of it.
-/
module

public import Mathri.Exp2.F32.AnyMode.Fn
public import Mathri.F32.Directed
public import Mathri.F32.Special
import Mathri.F32.RoundUlp
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Bits
import Mathri.F32.Word
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The shell of `e2FGW` around a binary32 program `body` of `x`. -/
def e2IRGC (hi lo : Nat) (body : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Special values around the binary32 program: overflow") <|
  .note (.rem "from x >= hi, underflow below lo, +-inf and NaN.") <|
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (v# 0) (.f32 hi))
      (.ite (.lt (v# 0) (.f32 lo)) (.flag .underflow (.f32 1) (.f32 0)) body)
      (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32))))
    (.ite (.eq (.bits (v# 0)) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32))
      (.ite (.eq (.bits (v# 0)) (.word 0xff800000#32)) (.f32 0)
        (.ofBits (.word 0x7fc00000#32))))

/-- The function `name` running `f`'s program (printed once, as the C function `fname`) on
`|x|` below the word `fw`, where the caller knows it keeps the family's ends, and inside the
shell elsewhere. -/
def e2FnGC (fw hi lo : Nat) (f : Fn1) (fname name : String) : Fn1 :=
  let c : Exp [.f32] .f32 := .call (ps := [.f32]) (params := ["x"]) fname .hot f.body (.tcons (v# 0) .tnil)
  ⟨name, .note (.rem "|x| below the bound keeps off the overflow and") <|
    .note (.rem "underflow ends: call the program directly.") <|
    .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 fw))) c
    (e2IRGC hi lo c)⟩

theorem e2FnGC_runM (m : Mode) (fw hi lo : Nat) (f : Fn1) (fname name : String) (x : Binary32) :
    (e2FnGC fw hi lo f fname name).runM m x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (BitVec.ofNat 32 fw).toNat
      then f.runM m x else e2FGW hi lo (f.runM m) x := by
  unfold e2FnGC Fn1.runM e2IRGC
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- A rounding in any direction of `v ∈ [0, MAX]` is a finite binary32 within one ulp of `v`. -/
theorem isRound_err_ulp {m : Mode} {v : ℝ} {y : Binary32} (h : F32.IsRound m v y) (h0 : 0 ≤ v)
    (hv : v ≤ F32.maxR) : F32.Fin32 y ∧ |F32.val y - v| ≤ F32.ulp v := by
  have hM : Model.roundAt F32.fmt F32.maxR m = F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    exact Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) _
  have hz : Model.roundAt F32.fmt (0 : ℝ) m = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have h1 : Model.roundAt F32.fmt v m ≤ F32.maxR := hM ▸ Model.roundAt_mono F32.fmt hv m
  have h2 : 0 ≤ Model.roundAt F32.fmt v m := hz ▸ Model.roundAt_mono F32.fmt h0 m
  unfold F32.IsRound at h
  rw [ite_eq_left (by rw [abs_of_nonneg h2]; exact h1)] at h
  obtain ⟨hf, hy, -⟩ := h
  exact ⟨hf, by rw [hy]; exact F32.roundAt_err_ulp m v⟩

/-- A rounding in any direction of `v ∈ [-MAX, MAX]` is a finite binary32 within one ulp of `v`. -/
theorem isRound_err_ulp_abs {m : Mode} {v : ℝ} {y : Binary32} (h : F32.IsRound m v y)
    (hv : |v| ≤ F32.maxR) : F32.Fin32 y ∧ |F32.val y - v| ≤ F32.ulp v := by
  have hM : Model.roundAt F32.fmt F32.maxR m = F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    exact Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) _
  have hN : Model.roundAt F32.fmt (-F32.maxR) m = -F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    exact Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨-16777215, 104, by norm_num, by norm_num, by norm_num⟩) _
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have h1 : Model.roundAt F32.fmt v m ≤ F32.maxR := hM ▸ Model.roundAt_mono F32.fmt hv2 m
  have h2 : -F32.maxR ≤ Model.roundAt F32.fmt v m := hN ▸ Model.roundAt_mono F32.fmt hv1 m
  unfold F32.IsRound at h
  rw [ite_eq_left (abs_le.2 ⟨h2, h1⟩)] at h
  obtain ⟨hf, hy, -⟩ := h
  exact ⟨hf, by rw [hy]; exact F32.roundAt_err_ulp m v⟩

/-- `2^X ≤ MAX` up to `X = 128 - 2^-17`. -/
theorem two_rpow_le_maxR {X : ℝ} (hX : X ≤ 128 - 1 / 2 ^ 17) : (2 : ℝ) ^ X ≤ F32.maxR := by
  have := e2_range45 hX (y := (2 : ℝ) ^ X) (by rw [sub_self, abs_zero]; positivity)
  rwa [abs_of_pos (Mathri.Real.two_rpow_pos X)] at this

/-- Below `fw` in magnitude (a word with a normal exponent, below `+∞`), `x` is finite and below
`wordAbs32 fw` in magnitude. -/
theorem e2_hot {x : Binary32} {fw : ℕ} (hfw : 2 ^ 23 ≤ fw) (hfw2 : fw ≤ 0x7f800000)
    (h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (BitVec.ofNat 32 fw).toNat) :
    F32.Fin32 x ∧ |F32.val x| < F32.wordAbs32 fw := by
  have hw := F32.bits32_lt x
  rw [F32.word_abs_toNat _ hw, BitVec.toNat_ofNat] at h
  have h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < fw := by omega
  have hfin : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  exact ⟨hfin, (F32.word_cmp32 hfin hfw).1 h'⟩

/-- **`e2FnGC` is the shell around the program** when the hot path is between the thresholds. -/
theorem e2FnGC_eq {fw hi lo : ℕ} {f : Fn1} {fname name : String} (m : Mode)
    (hfw : 2 ^ 23 ≤ fw) (hfw2 : fw ≤ 0x7f800000)
    (hHf : F32.Fin32 (ExecFloat.Binary.ofNatBits hi : Binary32))
    (hLf : F32.Fin32 (ExecFloat.Binary.ofNatBits lo : Binary32))
    (hb : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < F32.wordAbs32 fw →
      F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) ≤ F32.val x ∧
        F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32)) :
    (e2FnGC fw hi lo f fname name).runM m = e2FGW hi lo (f.runM m) := by
  funext x
  rw [e2FnGC_runM]
  by_cases h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (BitVec.ofNat 32 fw).toNat
  · rw [ite_eq_left h]
    obtain ⟨hx, ha⟩ := e2_hot hfw hfw2 h
    obtain ⟨h1, h2⟩ := hb x hx ha
    exact (e2FGW_main _ hHf hLf hx h2 h1).symm
  · rw [ite_eq_right h]

/-! ## Families with no lower end

`expm1`, `exp2m1` and `exp10m1` tend to `-1` below, where every rounding is within one ulp: their
correctly rounded programs differ from the family's ends only above, by `MAX` for an overflow in
round-down and round-toward-zero. They round no value below the overflow to `MAX`, so one comparison
of the result tells:

    y = body(x);  y = MAX → +∞,  otherwise y
-/

/-- The program `f` with `+∞` in place of the largest finite binary32. -/
def e2FnGM (f : Fn1) (name : String) : Fn1 :=
  ⟨name, .note (.rem "Overflow in every rounding mode: the largest finite value") <|
    .note (.rem "is a result only in its place, so return +inf instead.") <|
    .let_ "y" f.body
    (.ite (.expect (.eq (.bits (v# 0)) (.word 0x7f7fffff#32)) false) (.ofBits (.word 0x7f800000#32)) (v# 0))⟩

theorem e2FnGM_runM (m : Mode) (f : Fn1) (name : String) (x : Binary32) :
    (e2FnGM f name).runM m x =
      if ExecFloat.Binary.toNatBits (f.runM m x) = 0x7f7fffff then F32.inf32 else f.runM m x := by
  have e : (e2FnGM f name).runM m x =
      if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (f.runM m x)) = 0x7f7fffff#32 then F32.inf32
      else f.runM m x := by
    unfold e2FnGM Fn1.runM
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    rfl
  have hw := F32.bits32_lt (f.runM m x)
  rw [e]
  refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this

private theorem val_max {y : Binary32} (h : ExecFloat.Binary.toNatBits y = 0x7f7fffff) :
    F32.Fin32 y ∧ F32.val y = F32.maxR := by
  have hf : F32.Fin32 y := F32.fin_of_magword (by omega)
  refine ⟨hf, ?_⟩
  rw [← abs_of_nonneg ((F32.val_word_sign y hf).1 (by omega)), F32.abs_val_word hf (by omega), h,
    F32.maxR, F32.posMax_eq]
  norm_num [F32.wordAbs32]

private theorem word_max {y : Binary32} (hf : F32.Fin32 y) (h : F32.val y = F32.maxR) :
    ExecFloat.Binary.toNatBits y = 0x7f7fffff := by
  have hM : F32.maxR = F32.wordAbs32 0x7f7fffff := by
    rw [F32.maxR, F32.posMax_eq]; norm_num [F32.wordAbs32]
  have h0 : 0 < F32.maxR := by rw [F32.maxR, F32.posMax_eq]; positivity
  have hw := F32.bits32_lt y
  have hs : ExecFloat.Binary.toNatBits y < 2 ^ 31 := by
    by_contra hc
    exact absurd ((F32.val_word_sign y hf).2.1 (not_lt.1 hc)) (not_le.2 (h ▸ h0))
  have ha : |F32.val y| = F32.wordAbs32 0x7f7fffff := by rw [h, abs_of_pos h0, hM]
  obtain ⟨c1, -, c3⟩ := F32.word_cmp32 hf (c := 0x7f7fffff) (by norm_num)
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits y % 2 ^ 31) 0x7f7fffff with hl | he | hg
  · exact absurd ha (c1 hl).ne
  · omega
  · exact absurd ha (c3 hg).ne'

/-- `e2FnGM` keeps a result that is NaN. -/
theorem e2FnGM_nan {m : Mode} {f : Fn1} {name : String} {x : Binary32}
    (h : ExecFloat.Binary.isNaN (f.runM m x) = true) : (e2FnGM f name).runM m x = f.runM m x := by
  rw [e2FnGM_runM]
  refine ite_eq_right fun hc => ?_
  have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel (f.runM m x)) h
  exact Bool.false_ne_true (this.symm.trans (val_max hc).1)

/-- `e2FnGM` keeps a result that is not `MAX`. -/
theorem e2FnGM_of_ne {m : Mode} {f : Fn1} {name : String} {x y : Binary32} (h : f.runM m x = y)
    (hy : ExecFloat.Binary.toNatBits y ≠ 0x7f7fffff) : (e2FnGM f name).runM m x = y := by
  rw [e2FnGM_runM, h]; exact ite_eq_right hy

/-- `e2FnGM` keeps a zero. -/
theorem e2FnGM_zero {m : Mode} {f : Fn1} {name : String} {x y : Binary32} (h : f.runM m x = y)
    (hy : F32.val y = 0) : (e2FnGM f name).runM m x = y := by
  refine e2FnGM_of_ne h fun hc => ?_
  have h0 : 0 < F32.maxR := by rw [F32.maxR, F32.posMax_eq]; positivity
  exact h0.ne' ((val_max hc).2.symm.trans hy)

/-- **`e2FnGM` past the end**: a rounding of a value of at least `MAX` becomes `+∞`. -/
theorem e2FnGM_top {m : Mode} {f : Fn1} {name : String} {x : Binary32} {v : ℝ}
    (h : F32.IsRound m v (f.runM m x)) (hv : F32.maxR ≤ v) : (e2FnGM f name).runM m x = F32.inf32 := by
  have hM : Model.roundAt F32.fmt F32.maxR m = F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    exact Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) _
  have h0 : 0 < F32.maxR := by rw [F32.maxR, F32.posMax_eq]; positivity
  have h1 : F32.maxR ≤ Model.roundAt F32.fmt v m := hM ▸ Model.roundAt_mono F32.fmt hv m
  have hp := h0.trans_le h1
  rw [e2FnGM_runM]
  unfold F32.IsRound at h
  split_ifs at h with c1 c2
  · rw [abs_of_pos hp] at c1
    exact ite_eq_left (word_max h.1 (h.2.1.trans (le_antisymm c1 h1)))
  · exact ite_eq_left (word_max h.1 h.2)
  · rw [h]; exact ite_self _

/-- **`e2FnGM` below the end**: a rounding of a value of magnitude at most `2^128·(1 - 2^-21)` stays. -/
theorem e2FnGM_main {m : Mode} {f : Fn1} {name : String} {x : Binary32} {v : ℝ}
    (h : F32.IsRound m v (f.runM m x)) (hv : |v| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) :
    (e2FnGM f name).runM m x = f.runM m x := by
  have e : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 21) = 2097151 * 2 ^ (107 : ℤ) := by norm_num
  have hM : Model.roundAt F32.fmt (2097151 * 2 ^ (107 : ℤ)) m = 2097151 * 2 ^ (107 : ℤ) :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨2097151, 107, by norm_num, by norm_num, by norm_num⟩) _
  have hN : Model.roundAt F32.fmt (-(2097151 * 2 ^ (107 : ℤ))) m = -(2097151 * 2 ^ (107 : ℤ)) :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨-2097151, 107, by norm_num, by norm_num, by norm_num⟩) _
  rw [e] at hv
  have h1 := hM ▸ Model.roundAt_mono F32.fmt (abs_le.1 hv).2 m
  have h2 := hN ▸ Model.roundAt_mono F32.fmt (abs_le.1 hv).1 m
  have hlt : (2097151 * 2 ^ (107 : ℤ) : ℝ) < F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; norm_num
  unfold F32.IsRound at h
  rw [ite_eq_left ((abs_le.2 ⟨h2, h1⟩).trans hlt.le)] at h
  rw [e2FnGM_runM]
  refine ite_eq_right fun hc => ?_
  exact absurd ((val_max hc).2.symm.trans h.2.1) (h1.trans_lt hlt).ne'

/-- **The main range of a family with no lower end**: a function that rounds `g (val x)` in a mode on
`x ≠ 0` and keeps `±0` is a finite binary32 within one ulp of `g (val x)`, where `g 0 = 0` and
`|g (val x)| ≤ MAX`. -/
theorem m1Dir_main {m : Mode} {f : Binary32 → Binary32} {g : ℝ → ℝ} {x : Binary32}
    (hx : F32.Fin32 x) (hr : F32.val x ≠ 0 → F32.IsRound m (g (F32.val x)) (f x))
    (hz : F32.val x = 0 → f x = x) (hg0 : g 0 = 0) (hb : |g (F32.val x)| ≤ F32.maxR) :
    F32.Fin32 (f x) ∧ |F32.val (f x) - g (F32.val x)| ≤ F32.ulp (g (F32.val x)) := by
  by_cases h0 : F32.val x = 0
  · rw [hz h0, h0, hg0, sub_self, abs_zero]
    exact ⟨hx, le_trans (by positivity) (F32.ulp_ge 0)⟩
  · exact isRound_err_ulp_abs (hr h0) hb

end Mathri.Exp2
