/-
`mathri_erfcf_in` with FMA, the strict enclosure of the binary32 `erfc`: in round-to-nearest the cells of
`mathri_erfcf_cr` with the neighbour test (`Mathri.Erf.estInFn`), for `-251/64 < x < 191/64`; elsewhere, and in
the other modes, the program of `Mathri.Erfc.F32.IN.Gen`, which alone needs the axiom
`Mathri.TMD.erfcf_cell`. The C runs it without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Erfc.F32.CR.Estrin.Gen
public import Mathri.Erfc.F32.IN.Gen
public import Mathri.Erf.F32.IN.Row.Fn
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Erfc.F32.IN.Row.Gen

open Mathri.IR Mathri.Erf Mathri.Erfc Mathri.Erfc.F32 Mathri.F32 FloatLib.Floats
open FloatLib.Numerics (erf erfc erf_lt_one erf_neg erf_zero strictMono_erf)

/-- The cells. -/
def W : EstW := ⟨5, 125, 221, CR.Estrin.Data.T⟩

/-- In a cell, on `[i, s, x]`. -/
def inIR : Exp [.u32, .f32, .f32] .bool := .ult (v# 0) (.word 221#32)

/-- The same on `x`. -/
def inC (x : Binary32) : Prop := (magI 5 125 x).toNat < 221

instance : DecidablePred inC := fun x => by unfold inC; infer_instance

/-- `mathri_erfcf_in` with FMA. -/
def fn : Fn1I := estInFn W inIR IN.Gen.fn "erfcf_in_full" "mathri_erfcf_in"

private theorem low_dec : (1 : ℚ) / 2 ^ 100 ≤ 1 - (FloatLib.Numerics.Enclosure.erf (251 / 64) 60).hi := by
  decide +kernel

/-- `erfc` on the cells. -/
private theorem erfc_range {a : ℝ} (ha : |a| ≤ 251 / 64) : 1 / 2 ^ 100 ≤ erfc a ∧ erfc a ≤ 4 := by
  have h1 := ((FloatLib.Numerics.Enclosure.converges_erf (251 / 64)).contains 60).2
  have h2 : erf a ≤ erf (251 / 64) := strictMono_erf.monotone ((le_abs_self a).trans ha)
  have h3 := (Rat.cast_le (K := ℝ)).2 low_dec
  have h4 := erf_lt_one (-a)
  rw [erf_neg] at h4
  push_cast at h1 h3
  unfold erfc
  constructor
  · linarith only [h1, h2, h3]
  · linarith only [h4]

/-- **`mathri_erfcf_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : IR.Mode) : ErfcSpec32In (fn.runM m) := by
  unfold fn
  rw [estInFn_runM W IN.Gen.fn _ _ m (c := inC) (fun x => rfl)]
  split_ifs with hm
  swap
  · exact IN.Gen.spec m
  have hg := IN.Gen.certified.sound
  change ErfcSpec32In IN.Gen.fn.run at hg
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have fin : ∀ x : Binary32, inC x → Fin32 x := fun x hc =>
    (magic_red (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num) hc).1
  have off : ∀ x : Binary32, ¬ inC x → estInF W inC IN.Gen.fn.run x = IN.Gen.fn.run x :=
    fun x hx => ite_eq_right hx
  have key : ∀ x : Binary32, inC x → nbrOK32 (nbrF32 wNbrF (estKer W x)).1 (nbrF32 wNbrF (estKer W x)).2 →
      EnclX (nbrF32 wNbrF (estKer W x)).1 (nbrF32 wNbrF (estKer W x)).2 (erfc (val x)) := by
    intro x hc hn
    obtain ⟨-, hX, yf, ye⟩ := Mathri.Erfc.estKer_spec CR.Estrin.Gen.ok hc
    obtain ⟨r1, r2⟩ := erfc_range hX
    have r0 : 0 < erfc (val x) := lt_of_lt_of_le (by positivity) r1
    refine est_nbr yf ?_ ?_ ?_ hn <;> rw [abs_of_pos r0]
    · exact le_trans (by norm_num) r1
    · exact r2
    · exact ye
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold estInF
    split_ifs with hc
    · exact nbrSel32_enclX (key x hc) (g1 x hx)
    · exact g1 x hx
  · rw [off _ fun h => absurd (fin _ h) (by decide)]; exact g2
  · rw [off _ fun h => absurd (fin _ h) (by decide)]; exact g3
  · rw [off x fun h => nan_not_fin hx (fin x h)]; exact g4 x hx
  · unfold estInF
    split_ifs with hc
    · have hn : ¬ nbrOK32 (nbrF32 wNbrF (estKer W x)).1 (nbrF32 wNbrF (estKer W x)).2 := fun hn => by
        have h1 := key x hc hn
        obtain ⟨f1, v1⟩ := of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
        have e : erfc (val x) = val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) := by
          rw [v1, h0]; unfold erfc; rw [erf_zero]; norm_num
        rw [e] at h1
        exact est_nbr_ne f1 h1 hn
      unfold nbrSel32
      rw [ite_eq_right hn]
      exact g5 x hx h0
    · exact g5 x hx h0

/-- The enclosure with FMA. -/
def certified : CertifiedErfcfIn where
  fn := fn
  theorem_ := "Mathri.Erfc.F32.IN.Row.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_erfcf_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := erfcfIn
  onRun f := ErfcSpec32In f
  promise_iff f := by
    show ErfcSpec32In f.run ↔ ErfcSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Erfc.F32.IN.Row.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Erfc.F32.IN.Row.Gen.spec"

end Mathri.Erfc.F32.IN.Row.Gen
