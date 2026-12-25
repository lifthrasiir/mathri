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
  let c : Exp [.f32] .f32 := .call (ps := [.f32]) fname .hot f.body (.tcons (v# 0) .tnil)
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
round-down and round-toward-zero.

    |x| < fw (word):  body(x)
    x finite:         x ≥ hi → +∞,  otherwise body(x)
    x non-finite:     body(x)
-/

/-- The shell of the families with no lower end, around `fin`. -/
def e2FGM (hi : Nat) (fin : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits hi : Binary32) then fin x
    else ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else fin x

/-- The MathriIR of `e2FGM` around a binary32 program `body` of `x`. -/
def e2IRGM (hi : Nat) (body : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Overflow from x >= hi for finite x; infinities") <|
  .note (.rem "and NaN go to the body as they are.") <|
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (v# 0) (.f32 hi)) body
      (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32))))
    body

/-- The program `f` in the shell `e2FGM`, printed once as the C function `fname`, with
`|x| < fw` (on the word) as the hot path. -/
def e2FnGM (fw hi : Nat) (f : Fn1) (fname name : String) : Fn1 :=
  let c : Exp [.f32] .f32 := .call (ps := [.f32]) fname .hot f.body (.tcons (v# 0) .tnil)
  ⟨name, .note (.rem "|x| below the bound keeps off the overflow end: hot path.") <|
    .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 fw))) c
    (e2IRGM hi c)⟩

theorem e2FnGM_runM (m : Mode) (fw hi : Nat) (f : Fn1) (fname name : String) (x : Binary32) :
    (e2FnGM fw hi f fname name).runM m x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (BitVec.ofNat 32 fw).toNat
      then f.runM m x else e2FGM hi (f.runM m) x := by
  unfold e2FnGM Fn1.runM e2IRGM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- **`e2FnGM` is `+∞` from `hi` up, and the program elsewhere**, when the hot path is below
`hi`. -/
theorem e2FnGM_eq {fw hi : ℕ} {f : Fn1} {fname name : String} (m : Mode)
    (hfw : 2 ^ 23 ≤ fw) (hfw2 : fw ≤ 0x7f800000)
    (hHf : F32.Fin32 (ExecFloat.Binary.ofNatBits hi : Binary32))
    (hb : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < F32.wordAbs32 fw →
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32)) (x : Binary32) :
    (e2FnGM fw hi f fname name).runM m x =
      if F32.Fin32 x ∧ F32.val (ExecFloat.Binary.ofNatBits hi : Binary32) ≤ F32.val x
      then F32.inf32 else f.runM m x := by
  rw [e2FnGM_runM]
  by_cases h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (BitVec.ofNat 32 fw).toNat
  · obtain ⟨hx, ha⟩ := e2_hot hfw hfw2 h
    have h1 := hb x hx ha
    rw [ite_eq_left h, ite_eq_right (fun hc => absurd hc.2 (not_le.2 h1))]
  · rw [ite_eq_right h]
    unfold e2FGM
    have hw := F32.bits32_lt x
    have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
    rw [F32.word_abs_toNat _ hw, hinf]
    by_cases hfx : F32.Fin32 x
    · have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
        have := (F32.fin_iff_word x).1 hfx; omega
      rw [ite_eq_left hlt]
      by_cases h2 : x < (ExecFloat.Binary.ofNatBits hi : Binary32)
      · rw [ite_eq_left h2, ite_eq_right (fun hc => absurd ((F32.lt_iff hfx hHf).1 h2) (not_lt.2 hc.2))]
      · rw [ite_eq_right h2, ite_eq_left ⟨hfx, not_lt.1 (fun hc => h2 ((F32.lt_iff hfx hHf).2 hc))⟩]
        rfl
    · have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
        intro hc; exact hfx ((F32.fin_iff_word x).2 (by omega))
      rw [ite_eq_right hlt, ite_eq_right (fun hc => hfx hc.1)]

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
