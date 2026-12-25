/-
`mathri_erff_in` with FMA, the strict enclosure of the binary32 `erf`: in round-to-nearest the cells of
`mathri_erff_cr` with the neighbour test (`Mathri.Erf.estInFn`), for `2^-124 ≤ |x| < 125/32`; elsewhere, and in
the other modes, the program of `Mathri.Erf.F32.IN.Gen`, which alone needs the axiom
`Mathri.TMD.erff_cell`. The C runs it without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Erf.F32.CR.Estrin.Gen
public import Mathri.Erf.F32.IN.Gen
public import Mathri.Erf.F32.IN.Row.Fn
public import Mathri.Erf.F32.Row.Shell
import Mathri.Erf.F32.IN.Lower
import Mathri.Erf.F32.Row.Spec
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Erf.F32.IN.Row.Gen

open Mathri.IR Mathri.Erf Mathri.Erf.F32 Mathri.F32 FloatLib.Floats
open FloatLib.Numerics (erf erf_lt_one erf_neg)

/-- The words of `2^-124` and of `125/32`, less the first. -/
def wLo : ℕ := 0x01800000
def wN : ℕ := 0x407a0000 - 0x01800000

/-- `2^-124 ≤ |x| < 125/32`, on `[i, s, x]`. -/
def inIR : Exp [.u32, .f32, .f32] .bool :=
  .ult (.isub (.and (.bits (v# 2)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wLo)))
    (.word (BitVec.ofNat 32 wN))

/-- The same on the word of `x`. -/
def inC (x : Binary32) : Prop :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - BitVec.ofNat 32 wLo).toNat < wN

instance : DecidablePred inC := fun x => by unfold inC; infer_instance

/-- The cells. -/
def W : EstW := ⟨4, 62, 125, CR.Estrin.Data.T⟩

/-- What runs elsewhere: constant ends where they serve, and the older program. -/
def slow : Fn1I := erffInShellFn IN.Gen.fn "erff_in_full" "erff_in_shell"

theorem slow_spec (m : IR.Mode) : ErfSpec32In (slow.runM m) := erffInShellFn_spec (IN.Gen.spec m) _ _

/-- `mathri_erff_in` with FMA. -/
def fn : Fn1I := estInFn W inIR slow "erff_in_shell" "mathri_erff_in"

private theorem inC_spec {x : Binary32} (h : inC x) :
    Fin32 x ∧ 1 / 2 ^ 124 ≤ |val x| ∧ |val x| < 125 / 32 := by
  have hw := bits32_lt x
  unfold inC wLo wN at h
  rw [BitVec.toNat_sub, word_abs_toNat _ hw, BitVec.toNat_ofNat] at h
  have hx : Fin32 x := (fin_iff_word x).2 (by omega)
  have e1 : wordAbs32 0x01800000 = 1 / 2 ^ 124 := by unfold wordAbs32; norm_num
  have e2 : wordAbs32 0x407a0000 = 125 / 32 := by unfold wordAbs32; norm_num
  have c1 := word_cmp32 hx (c := 0x01800000) (by norm_num)
  have c2 := word_cmp32 hx (c := 0x407a0000) (by norm_num)
  rw [e1] at c1
  rw [e2] at c2
  refine ⟨hx, ?_, c2.1 (by omega)⟩
  rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x01800000 ∨
    0x01800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31) with k | k
  · exact (c1.2.1 k).ge
  · exact (c1.2.2 k).le

private theorem low {a : ℝ} (ha : 1 / 2 ^ 124 ≤ a) : 1 / 2 ^ 124 ≤ erf a := by
  have h := le_erf_small (x := 1 / 2 ^ 124) (by positivity) (by norm_num)
  exact h.trans (FloatLib.Numerics.strictMono_erf.monotone ha)

/-- **`mathri_erff_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : IR.Mode) : ErfSpec32In (fn.runM m) := by
  unfold fn
  rw [estInFn_runM W slow _ _ m (c := inC) (fun x => rfl)]
  split_ifs with hm
  swap
  · exact slow_spec m
  have hg := slow_spec .nearest
  rw [show slow.runM .nearest = slow.run from slow.runM_nearest] at hg
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have off : ∀ x : Binary32, ¬ inC x → estInF W inC slow.run x = slow.run x :=
    fun x hx => ite_eq_right hx
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold estInF
    split_ifs with hc
    swap
    · exact g1 x hx
    refine nbrSel32_enclX (fun hn => ?_) (g1 x hx)
    obtain ⟨-, x1, x2⟩ := inC_spec hc
    have hx0 : val x ≠ 0 := fun e => by rw [e, abs_zero] at x1; norm_num at x1
    obtain ⟨-, -, yf, ye⟩ := estKer_spec CR.Estrin.Gen.ok (magic_lt hx x2) hx0
    have hB : (erfB : ℝ) = 1 / 2 ^ 50 := by unfold erfB; push_cast; ring
    rw [hB] at ye
    have hl : 1 / 2 ^ 124 ≤ |erf (val x)| := by
      rcases le_or_gt 0 (val x) with k | k
      · rw [abs_of_nonneg k] at x1
        exact (low x1).trans (le_abs_self _)
      · rw [abs_of_neg k] at x1
        have := low x1
        rw [erf_neg] at this
        exact this.trans (neg_le_abs _)
    have h1 := erf_lt_one (val x)
    have h2 := erf_lt_one (-val x)
    rw [erf_neg] at h2
    refine est_nbr yf (le_trans (by norm_num) hl) ?_ (ye.trans ?_) hn
    · rw [abs_le]; constructor <;> linarith only [h1, h2]
    · exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  · rw [off _ (by decide)]; exact g2
  · rw [off _ (by decide)]; exact g3
  · rw [off x fun h => nan_not_fin hx (inC_spec h).1]; exact g4 x hx
  · rw [off x fun h => by
      have := (inC_spec h).2.1
      rw [h0, abs_zero] at this; norm_num at this]
    exact g5 x hx h0

/-- The enclosure with FMA. -/
def certified : CertifiedErffIn where
  fn := fn
  theorem_ := "Mathri.Erf.F32.IN.Row.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_erff_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := erffIn
  onRun f := ErfSpec32In f
  promise_iff f := by
    show ErfSpec32In f.run ↔ ErfSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Erf.F32.IN.Row.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Erf.F32.IN.Row.Gen.spec"

end Mathri.Erf.F32.IN.Row.Gen
