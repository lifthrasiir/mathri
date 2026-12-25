/-
`erfcf` where a constant rounds as it does, around another program (docs/erfcf.md), for a finite nonzero
`x`:

    |x| < 2^-26:        1 ∓ 2^-40        [1 - 2^-24, 1], or [1, 1 + 2^-23] for x < 0
    161/16 ≤ x:         2^-200           [+0, 2^-149]
    x ≤ -2009/512:      2 - 2^-39        [2 - 2^-23, 2]

rounded to binary32 (`erfcfShellFn`), or these ends (`erfcfInShellFn`); elsewhere the program `g`. Both
keep `g`'s promise in every mode. The SPMD versions of a program that calls them choose the constants, and
run `g` only for a lane that needs it.
-/
module

public import Mathri.Erf.F32.Row.Shell
public import Mathri.Erfc.F32.Fn
public import Mathri.Erfc.Spec
import Mathri.Erfc.F32.CR.Spec
import Mathri.Erfc.F32.IN.CellSpec
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.RoundUlp
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.Erf Mathri.F32 FloatLib.Floats
open FloatLib.Numerics (erf erfc)

/-- The three ranges, on the word `ux`. -/
def nearW (ux : BitVec 32) : Prop := ((ux &&& 0x7fffffff#32) - 1#32).toNat < 0x327fffff
def zeroW (ux : BitVec 32) : Prop := (ux - 0x41210000#32).toNat < 0x3e5f0000
def twoW (ux : BitVec 32) : Prop := (ux - 0xc07b2000#32).toNat < 0x3f04e000

instance (ux : BitVec 32) : Decidable (nearW ux) := by unfold nearW; infer_instance
instance (ux : BitVec 32) : Decidable (zeroW ux) := by unfold zeroW; infer_instance
instance (ux : BitVec 32) : Decidable (twoW ux) := by unfold twoW; infer_instance

/-- `near`, `zero`, `two` in the three ranges, elsewhere `out`, on `[ux, x]`. -/
def shellTree {t : Ty} (near zero two out : Exp [.u32, .f32] t) : Exp [.u32, .f32] t :=
  .note (.rem
      "Constants for 0 < |x| < 2^-26, where erfc(x) is next to 1, for finite x >= 161/16, next \
          to 0,\nand for finite x <= -2009/512, next to 2. Else the whole program.") <|
  .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x327fffff#32)) near <|
  .ite (.ult (.isub (v# 0) (.word 0x41210000#32)) (.word 0x3e5f0000#32)) zero <|
  .ite (.ult (.isub (v# 0) (.word 0xc07b2000#32)) (.word 0x3f04e000#32)) two out

/-- The rounding of the constants, elsewhere `g`. -/
def erfcfShellFn (g : Fn1) (slow name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) <| shellTree
    (.rnd (.opq64 (.ite (.ult (v# 0) (.word 0x80000000#32)) (.f64 Erf.wOneM) (.f64 wOneP))))
    (.rnd (.opq64 (.f64 wTiny64))) (.rnd (.opq64 (.f64 wTwoM)))
    (.call (ps := [.f32]) (params := ["x"]) slow .dontCare g.body (.tcons (v# 1) .tnil))⟩

/-- The constant ends, elsewhere `g`'s. -/
def erfcfInShellFn (g : Fn1I) (slow name : String) : Fn1I :=
  ⟨name, .let_ "ux" (.bits (v# 0)) <| shellTree
    (.ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR 0x3f7fffff#32 0x3f800000#32)
      (endsWIR 0x3f800000#32 0x3f800001#32))
    (endsWIR 0#32 1#32) (endsWIR 0x3fffffff#32 0x40000000#32) (dirCallI g slow (v# 1))⟩

theorem erfcfShellFn_runM (g : Fn1) (slow name : String) (m : IR.Mode) (x : Binary32) :
    (erfcfShellFn g slow name).runM m x =
      if nearW (w32 x) then F64.rndM m (if ExecFloat.Binary.toNatBits x < 0x80000000 then F64.f64w Erf.wOneM
        else F64.f64w wOneP)
      else if zeroW (w32 x) then F64.rndM m (F64.f64w wTiny64)
      else if twoW (w32 x) then F64.rndM m (F64.f64w wTwoM)
      else g.runM m x := by
  unfold Fn1.runM erfcfShellFn shellTree
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, word32_toNat]
  rfl

/-- The model of `erfcfInShellFn`. -/
def inShell (g : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if nearW (w32 x) then
    if ExecFloat.Binary.toNatBits x < 0x80000000 then
      (ExecFloat.Binary.ofNatBits 0x3f7fffff, ExecFloat.Binary.ofNatBits 0x3f800000)
    else (ExecFloat.Binary.ofNatBits 0x3f800000, ExecFloat.Binary.ofNatBits 0x3f800001)
  else if zeroW (w32 x) then (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 1)
  else if twoW (w32 x) then (ExecFloat.Binary.ofNatBits 0x3fffffff, ExecFloat.Binary.ofNatBits 0x40000000)
  else g x

theorem erfcfInShellFn_runM (g : Fn1I) (slow name : String) (m : IR.Mode) (x : Binary32) :
    (erfcfInShellFn g slow name).runM m x = inShell (g.runM m) x := by
  unfold Fn1I.runM erfcfInShellFn shellTree dirCallI inShell nearW zeroW twoW
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, word32_toNat]
  split_ifs <;> first | rfl | contradiction

/-! ## The ranges -/

theorem nearW_spec {x : Binary32} (h : nearW (w32 x)) : Fin32 x ∧ val x ≠ 0 ∧ |val x| < 1 / 2 ^ 26 := by
  have hb := bits32_lt x
  unfold nearW at h
  rw [BitVec.toNat_sub, word_abs_toNat _ hb] at h
  have h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32800000 := by
    norm_num at h; omega
  have hx : Fin32 x := (fin_iff_word x).2 (by omega)
  exact ⟨hx, (val_word_sign x hx).2.2.1 h'.1, abs_lt_word hx (by norm_num) wa_near0 h'.2⟩

theorem zeroW_spec {x : Binary32} (h : zeroW (w32 x)) : Fin32 x ∧ 161 / 16 ≤ val x := by
  have hb := bits32_lt x
  unfold zeroW at h
  rw [BitVec.toNat_sub, word32_toNat] at h
  have h' : 0x41210000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
    norm_num at h; omega
  have hx : Fin32 x := (fin_iff_word x).2 (by omega)
  have := le_abs_word hx (by norm_num) wa_tiny (by omega)
  rw [abs_of_nonneg ((val_word_sign x hx).1 (by omega))] at this
  exact ⟨hx, this⟩

theorem twoW_spec {x : Binary32} (h : twoW (w32 x)) : Fin32 x ∧ val x ≤ -(2009 / 512) := by
  have hb := bits32_lt x
  unfold twoW at h
  rw [BitVec.toNat_sub, word32_toNat] at h
  have h' : 0xc07b2000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xff800000 := by
    norm_num at h; omega
  have hx : Fin32 x := (fin_iff_word x).2 (by omega)
  have := le_abs_word hx (by norm_num) wa_big (by omega)
  rw [abs_of_nonpos ((val_word_sign x hx).2.1 (by omega))] at this
  exact ⟨hx, by linarith only [this]⟩

/-- Off the finite nonzero inputs the shell is `g`. -/
private theorem off {x : Binary32} (h : ¬ (Fin32 x ∧ val x ≠ 0)) :
    ¬ nearW (w32 x) ∧ ¬ zeroW (w32 x) ∧ ¬ twoW (w32 x) :=
  ⟨fun k => h ⟨(nearW_spec k).1, (nearW_spec k).2.1⟩,
    fun k => h ⟨(zeroW_spec k).1, fun e => by have := (zeroW_spec k).2; rw [e] at this; norm_num at this⟩,
    fun k => h ⟨(twoW_spec k).1, fun e => by have := (twoW_spec k).2; rw [e] at this; norm_num at this⟩⟩

/-- The shell in the mode `m`: `g`, or a value that rounds as `erfc x`. -/
theorem erfcfShellFn_cases (g : Fn1) (slow name : String) (m : IR.Mode) (x : Binary32) :
    (erfcfShellFn g slow name).runM m x = g.runM m x ∨ (Fin32 x ∧ val x ≠ 0 ∧
      IsRound m (erfc (val x)) ((erfcfShellFn g slow name).runM m x)) := by
  rw [erfcfShellFn_runM]
  split_ifs with h1 h2 h3 h4
  · have := erfc_near0_isRound m (nearW_spec h1).1 (nearW_spec h1).2.1 (nearW_spec h1).2.2
    rw [ite_eq_left h2] at this
    exact .inr ⟨(nearW_spec h1).1, (nearW_spec h1).2.1, this⟩
  · have := erfc_near0_isRound m (nearW_spec h1).1 (nearW_spec h1).2.1 (nearW_spec h1).2.2
    rw [ite_eq_right h2] at this
    exact .inr ⟨(nearW_spec h1).1, (nearW_spec h1).2.1, this⟩
  · obtain ⟨a, b⟩ := zeroW_spec h3
    exact .inr ⟨a, fun e => by rw [e] at b; norm_num at b, erfc_tiny_isRound m b⟩
  · obtain ⟨a, b⟩ := twoW_spec h4
    exact .inr ⟨a, fun e => by rw [e] at b; norm_num at b, erfc_big_isRound m b⟩
  · exact .inl rfl

/-- **The shell** rounds correctly in every mode in which `g` does. -/
theorem erfcfShellFn_spec {g : Fn1} {m : IR.Mode} (hg : ErfcSpec32RM m (g.runM m)) (slow name : String) :
    ErfcSpec32RM m ((erfcfShellFn g slow name).runM m) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have cs := erfcfShellFn_cases g slow name m
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases cs x with e | e
    · rw [e]; exact g1 x hx h0
    · exact e.2.2
  · rcases cs x with e | e
    · rw [e]; exact g2 x hx
    · exact absurd e.1 (nan_not_fin hx)
  · exact (cs _).elim (·.trans g3) fun e => absurd e.1 (by decide)
  · exact (cs _).elim (·.trans g4) fun e => absurd e.1 (by decide)
  · exact (cs x).elim (·.trans (g5 x hx h0)) fun e => absurd h0 e.2.1

/-- **The shell** keeps `g`'s ulps in round-to-nearest. -/
theorem erfcfShellFn_ulp {g : Fn1} {p : ℕ} (hg : ErfcSpec32 g.run p) (slow name : String) :
    ErfcSpec32 (erfcfShellFn g slow name).run p := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have cs := erfcfShellFn_cases g slow name .nearest
  simp only [Fn1.runM_nearest] at cs
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases cs x with e | ⟨-, -, e⟩
    · rw [e]; exact g1 x hx
    · have hf4 : |erfc (val x)| ≤ 2 := by
        have h1 := FloatLib.Numerics.erf_lt_one (val x)
        have h2 := FloatLib.Numerics.erf_lt_one (-val x)
        rw [FloatLib.Numerics.erf_neg] at h2
        unfold erfc; rw [abs_le]; constructor <;> linarith only [h1, h2]
      obtain ⟨ef, hr⟩ := e.err_ulp (hf4.trans (by norm_num))
      refine ⟨ef, ?_⟩
      refine hr.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hr) ?_)
      rw [zpow_natCast]; exact one_le_pow₀ (by norm_num)
  · rcases cs x with e | e
    · rw [e]; exact g2 x hx
    · exact absurd e.1 (nan_not_fin hx)
  · exact (cs _).elim (·.trans g3) fun e => absurd e.1 (by decide)
  · exact (cs _).elim (·.trans g4) fun e => absurd e.1 (by decide)
  · exact (cs x).elim (·.trans (g5 x hx h0)) fun e => absurd h0 e.2.1

private theorem encl_ends {l h l' h' : Binary32} {v : ℝ} (H : EnclX l h v) (e1 : l = l') (e2 : h = h') :
    EnclX l' h' v := e1 ▸ e2 ▸ H

set_option maxRecDepth 100000 in
private theorem ends1M (m : IR.Mode) : erfcEnds m (F64.f64w Erf.wOneM) = endsW 0x3f7fffff#32 0x3f800000#32 := by
  cases m <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem ends1P (m : IR.Mode) : erfcEnds m (F64.f64w wOneP) = endsW 0x3f800000#32 0x3f800001#32 := by
  cases m <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem ends0 (m : IR.Mode) : erfcEnds m (F64.f64w wTiny64) = endsW 0#32 1#32 := by
  cases m <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem ends2 (m : IR.Mode) : erfcEnds m (F64.f64w wTwoM) = endsW 0x3fffffff#32 0x40000000#32 := by
  cases m <;> decide +kernel

/-- **The shell** encloses in every mode in which `g` does. -/
theorem erfcfInShellFn_spec {g : Fn1I} {m : IR.Mode} (hg : ErfcSpec32In (g.runM m)) (slow name : String) :
    ErfcSpec32In ((erfcfInShellFn g slow name).runM m) := by
  rw [show (erfcfInShellFn g slow name).runM m = inShell (g.runM m) from
    funext (erfcfInShellFn_runM g slow name m)]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have offE : ∀ x : Binary32, ¬ (Fin32 x ∧ val x ≠ 0) → inShell (g.runM m) x = g.runM m x := by
    intro x hx
    obtain ⟨a, b, c⟩ := off hx
    unfold inShell; rw [ite_eq_right a, ite_eq_right b, ite_eq_right c]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold inShell
    split_ifs with h1 h2 h3 h4
    · have := erfcIn_near0 m hx (nearW_spec h1).2.1 (nearW_spec h1).2.2
      rw [ite_eq_left h2, ends1M] at this; exact this
    · have := erfcIn_near0 m hx (nearW_spec h1).2.1 (nearW_spec h1).2.2
      rw [ite_eq_right h2, ends1P] at this; exact this
    · have := erfcIn_tiny m (zeroW_spec h3).2
      rw [ends0] at this; exact this
    · have := erfcIn_big m (twoW_spec h4).2
      rw [ends2] at this; exact this
    · exact g1 x hx
  · rw [offE _ fun h => absurd h.1 (by decide)]; exact g2
  · rw [offE _ fun h => absurd h.1 (by decide)]; exact g3
  · rw [offE x fun h => nan_not_fin hx h.1]; exact g4 x hx
  · rw [offE x fun h => h.2 h0]; exact g5 x hx h0

end Mathri.Erfc
