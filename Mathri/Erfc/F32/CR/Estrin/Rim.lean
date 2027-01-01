/-
`erfcf` in scalar code: the ends before the cells (docs/erfcf.md), in every mode,

    2^-26 ≤ |x|, -2009/512 < x < 161/16:   the program `p`, by one comparison of words
    other finite x ≠ 0:                    the rounding of a constant next to 1, 0 or 2, selects and no branch
    0, infinite, NaN:                      the program `g`

On inputs of every magnitude one branch is hard to predict, that of a fifth of them, in place of two or three.
The constants are those of `Mathri.Erfc.erfcfShellFn`. `erfcfRimFn_spec` is for a correctly rounded `p`,
`erfcfRimFn_ulp` for one within `2^p` ulp.
-/
module

public import Mathri.Erfc.F32.Row.Shell
import Mathri.Erfc.F32.CR.Spec
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.RoundUlp

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.Erf Mathri.F32 FloatLib.Floats
open FloatLib.Numerics (erf erfc)

/-- The word of `|x|`. -/
def rimA (x : Binary32) : BitVec 32 := w32 x &&& 0x7fffffff#32

/-- Whether `2^-26 ≤ |x|` and `-2009/512 < x < 161/16`. -/
def rimMid (x : Binary32) : Prop :=
  (rimA x - 0x32800000#32).toNat <
    (if ExecFloat.Binary.toNatBits x < 0x80000000 then 0x0ea10000#32 else 0x0dfb2000#32 : BitVec 32).toNat

instance (x : Binary32) : Decidable (rimMid x) := by unfold rimMid; infer_instance

/-- Whether `x` is finite and not zero. -/
def rimFin (x : Binary32) : Prop := (rimA x - 1#32).toNat < (0x7f7fffff#32 : BitVec 32).toNat

instance (x : Binary32) : Decidable (rimFin x) := by unfold rimFin; infer_instance

/-- The constant. -/
def rimV (x : Binary32) : Binary64 :=
  if (rimA x).toNat < (0x40000000#32 : BitVec 32).toNat then
    if ExecFloat.Binary.toNatBits x < 0x80000000 then F64.f64w Erf.wOneM else F64.f64w wOneP
  else if ExecFloat.Binary.toNatBits x < 0x80000000 then F64.f64w wTiny64 else F64.f64w wTwoM

/-- The program. -/
def erfcfRimFn (p g : Fn1) (main slow name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) <|
    .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
    -- [ax, ux, x]
    .note (.rem "2^-26 <= |x|, -2009/512 < x < 161/16: the cells.") <|
    .let_ "n" (.ite (.ult (v# 1) (.word 0x80000000#32)) (.word 0x0ea10000#32) (.word 0x0dfb2000#32)) <|
    -- [n, ax, ux, x]
    .ite (.expect (.ult (.isub (v# 1) (.word 0x32800000#32)) (v# 0)) true)
      (.call (ps := [.f32]) (params := ["x"]) main .hot p.body (.tcons (v# 3) .tnil)) <|
    .ite (.expect (.ult (.isub (v# 1) (.word 1#32)) (.word 0x7f7fffff#32)) true)
      (.note (.rem "Elsewhere erfc(x) is next to 1, 0 or 2 and rounds as a constant on its side.") <|
      .let_ "near" (.ite (.ult (v# 2) (.word 0x80000000#32)) (.f64 Erf.wOneM) (.f64 wOneP)) <|
      .let_ "far" (.ite (.ult (v# 3) (.word 0x80000000#32)) (.f64 wTiny64) (.f64 wTwoM)) <|
      -- [far, near, n, ax, ux, x]
      .rnd (.opq64 (.ite (.ult (v# 3) (.word 0x40000000#32)) (v# 1) (v# 0))))
      (.call (ps := [.f32]) (params := ["x"]) slow .dontCare g.body (.tcons (v# 3) .tnil))⟩

/-- **The program is its model.** -/
theorem erfcfRimFn_runM (p g : Fn1) (main slow name : String) (m : IR.Mode) (x : Binary32) :
    (erfcfRimFn p g main slow name).runM m x =
      if rimMid x then p.runM m x else if rimFin x then F64.rndM m (rimV x) else g.runM m x := by
  unfold Fn1.runM erfcfRimFn
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, word32_toNat]
  rfl

theorem rimA_toNat (x : Binary32) : (rimA x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have hb := bits32_lt x
  unfold rimA w32
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    show (0x7fffffff#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- **The constants** round as `erfc x` does, in every mode. -/
private theorem rim_isRound (m : IR.Mode) {x : Binary32} (h1 : ¬ rimMid x) (h2 : rimFin x) :
    Fin32 x ∧ val x ≠ 0 ∧ IsRound m (erfc (val x)) (F64.rndM m (rimV x)) := by
  have hb := bits32_lt x
  have e := rimA_toNat x
  unfold rimMid at h1
  unfold rimFin at h2
  have a2 : (0x7f7fffff#32 : BitVec 32).toNat = 0x7f7fffff := rfl
  have a3 : (0x32800000#32 : BitVec 32).toNat = 0x32800000 := rfl
  have a4 : (1#32 : BitVec 32).toNat = 1 := rfl
  have a5 : (0x40000000#32 : BitVec 32).toNat = 0x40000000 := rfl
  have a6 : (if ExecFloat.Binary.toNatBits x < 0x80000000 then 0x0ea10000#32 else 0x0dfb2000#32 :
      BitVec 32).toNat = if ExecFloat.Binary.toNatBits x < 0x80000000 then 0x0ea10000 else 0x0dfb2000 := by
    split_ifs <;> rfl
  rw [BitVec.toNat_sub, a3, a6] at h1
  rw [BitVec.toNat_sub, a2, a4] at h2
  have hx : Fin32 x := (fin_iff_word x).2 (by omega)
  have h0 : val x ≠ 0 := (val_word_sign x hx).2.2.1 (by omega)
  refine ⟨hx, h0, ?_⟩
  unfold rimV
  rw [a5]
  by_cases hn : (rimA x).toNat < 0x40000000
  · rw [ite_eq_left hn]
    refine erfc_near0_isRound m hx h0 (abs_lt_word hx (by norm_num) wa_near0 ?_)
    split_ifs at h1 <;> omega
  · rw [ite_eq_right hn]
    by_cases hp : ExecFloat.Binary.toNatBits x < 0x80000000
    · rw [ite_eq_left hp]
      refine erfc_tiny_isRound m ?_
      have := le_abs_word hx (by norm_num) wa_tiny (by split_ifs at h1; omega)
      rwa [abs_of_nonneg ((val_word_sign x hx).1 (by omega))] at this
    · rw [ite_eq_right hp]
      refine erfc_big_isRound m ?_
      have := le_abs_word hx (by norm_num) wa_big (by split_ifs at h1; omega)
      rw [abs_of_nonpos ((val_word_sign x hx).2.1 (by omega))] at this
      linarith only [this]

/-- The program in the mode `m`: `p`, `g`, or a value that rounds as `erfc x`. -/
theorem erfcfRimFn_cases (p g : Fn1) (main slow name : String) (m : IR.Mode) (x : Binary32) :
    (erfcfRimFn p g main slow name).runM m x = p.runM m x ∨
      (erfcfRimFn p g main slow name).runM m x = g.runM m x ∨ (Fin32 x ∧ val x ≠ 0 ∧
        IsRound m (erfc (val x)) ((erfcfRimFn p g main slow name).runM m x)) := by
  rw [erfcfRimFn_runM]
  split_ifs with h1 h2
  · exact .inl rfl
  · exact .inr (.inr (rim_isRound m h1 h2))
  · exact .inr (.inl rfl)

/-- **The program** rounds correctly in every mode in which `p` and `g` do. -/
theorem erfcfRimFn_spec {p g : Fn1} {m : IR.Mode} (hp : ErfcSpec32RM m (p.runM m))
    (hg : ErfcSpec32RM m (g.runM m)) (main slow name : String) :
    ErfcSpec32RM m ((erfcfRimFn p g main slow name).runM m) := by
  have cs := erfcfRimFn_cases p g main slow name m
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases cs x with e | e | e
    · rw [e]; exact p1 x hx h0
    · rw [e]; exact g1 x hx h0
    · exact e.2.2
  · rcases cs x with e | e | e
    · rw [e]; exact p2 x hx
    · rw [e]; exact g2 x hx
    · exact absurd e.1 (nan_not_fin hx)
  · rcases cs _ with e | e | e
    · exact e.trans p3
    · exact e.trans g3
    · exact absurd e.1 (by decide)
  · rcases cs _ with e | e | e
    · exact e.trans p4
    · exact e.trans g4
    · exact absurd e.1 (by decide)
  · rcases cs x with e | e | e
    · exact e.trans (p5 x hx h0)
    · exact e.trans (g5 x hx h0)
    · exact absurd h0 e.2.1

/-- **The program** keeps the ulps of `p` and `g` in round-to-nearest. -/
theorem erfcfRimFn_ulp {p g : Fn1} {k : ℕ} (hp : ErfcSpec32 p.run k) (hg : ErfcSpec32 g.run k)
    (main slow name : String) : ErfcSpec32 (erfcfRimFn p g main slow name).run k := by
  have cs := erfcfRimFn_cases p g main slow name .nearest
  simp only [Fn1.runM_nearest] at cs
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases cs x with e | e | ⟨-, -, e⟩
    · rw [e]; exact p1 x hx
    · rw [e]; exact g1 x hx
    · have hf4 : |erfc (val x)| ≤ 2 := by
        have h1 := FloatLib.Numerics.erf_lt_one (val x)
        have h2 := FloatLib.Numerics.erf_lt_one (-val x)
        rw [FloatLib.Numerics.erf_neg] at h2
        unfold erfc; rw [abs_le]; constructor <;> linarith only [h1, h2]
      obtain ⟨ef, hr⟩ := e.err_ulp (hf4.trans (by norm_num))
      refine ⟨ef, hr.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hr) ?_)⟩
      rw [zpow_natCast]; exact one_le_pow₀ (by norm_num)
  · rcases cs x with e | e | e
    · rw [e]; exact p2 x hx
    · rw [e]; exact g2 x hx
    · exact absurd e.1 (nan_not_fin hx)
  · rcases cs _ with e | e | e
    · exact e.trans p3
    · exact e.trans g3
    · exact absurd e.1 (by decide)
  · rcases cs _ with e | e | e
    · exact e.trans p4
    · exact e.trans g4
    · exact absurd e.1 (by decide)
  · rcases cs x with e | e | e
    · exact e.trans (p5 x hx h0)
    · exact e.trans (g5 x hx h0)
    · exact absurd h0 e.2.1

end Mathri.Erfc
