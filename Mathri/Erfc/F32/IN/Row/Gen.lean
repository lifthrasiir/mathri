/-
`mathri_erfcf_in`, with FMA and without, the strict enclosure of the binary32 `erfc`: in round-to-nearest the cells of
`mathri_erfcf_cr` with the neighbour test (`Mathri.Erf.estInFn`), for `-251/64 < x < 191/64`; elsewhere, and in
the other modes, the program of `Mathri.Erfc.F32.IN.Gen`, which alone needs the axiom
`Mathri.TMD.erfcf_cell`. The C runs it without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Erfc.F32.CR.Estrin.Gen
public import Mathri.Erfc.F32.CR.Estrin.NoFma
public import Mathri.Erfc.F32.IN.Gen
public import Mathri.Erf.F32.IN.Row.Fn
public import Mathri.Erfc.F32.Row.Shell
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Erfc.F32.IN.Row.Gen

open Mathri.IR Mathri.Erf Mathri.Erfc Mathri.Erfc.F32 Mathri.F32 FloatLib.Floats
open FloatLib.Numerics (erf erfc erf_lt_one erf_neg erf_zero strictMono_erf)

/-- The cells, with FMA or without. -/
def W (f : Bool) : EstW := ⟨5, 125, 221, CR.Estrin.Data.T, f⟩

/-- In a cell and `2^-26 ≤ |x|`, on `[i, s, x]`: the word of `|x|` less that of `2^-26` puts its high bit
on `i` where it is negative. -/
def inIR : Exp [.u32, .f32, .f32] .bool :=
  .ult (.or (v# 0) (.and (.isub (.and (.bits (v# 2)) (.word 0x7fffffff#32)) (.word 0x32800000#32))
    (.word 0x80000000#32))) (.word 221#32)

/-- The same on `x`. -/
def inC (x : Binary32) : Prop :=
  (magI 5 125 x ||| (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 0x32800000#32) &&&
    0x80000000#32)).toNat < 221

instance : DecidablePred inC := fun x => by unfold inC; infer_instance

/-- An input that passes lies in a cell. -/
theorem inC_cell {x : Binary32} (h : inC x) : (magI 5 125 x).toNat < 221 := by
  unfold inC at h
  rw [BitVec.toNat_or] at h
  exact lt_of_le_of_lt Nat.left_le_or h

/-- What runs elsewhere: constant ends where they serve, and the older program. -/
def slow (f : Bool) : Fn1I :=
  if f then erfcfInShellFn IN.Gen.fn "erfcf_in_full" "erfcf_in_shell"
  else erfcfInShellFn IN.Gen.fnNoFma "erfcf_in_nf_full" "erfcf_in_nf_shell"

theorem slow_spec (f : Bool) (m : IR.Mode) : ErfcSpec32In ((slow f).runM m) := by
  cases f
  · exact erfcfInShellFn_spec (IN.Gen.specNoFma m) _ _
  · exact erfcfInShellFn_spec (IN.Gen.spec m) _ _

/-- The checks of the cells. -/
theorem est_ok (f : Bool) : ∃ g, EstErfcOK f CR.Estrin.Data.T Mathri.TMD.erfcfCellNear g := by
  cases f
  · exact ⟨_, CR.Estrin.NoFma.ok⟩
  · exact ⟨_, CR.Estrin.Gen.ok⟩

/-- The program, with FMA or without. -/
def prog (f : Bool) : Fn1I :=
  estInFn (W f) inIR (slow f) (if f then "erfcf_in_shell" else "erfcf_in_nf_shell") "mathri_erfcf_in"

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

/-- **The program keeps its promise in every rounding mode.** -/
theorem prog_spec (f : Bool) (m : IR.Mode) : ErfcSpec32In ((prog f).runM m) := by
  unfold prog
  rw [estInFn_runM (W f) (slow f) _ _ m (c := inC) (fun x => rfl)]
  split_ifs with hm
  swap
  · exact slow_spec f m
  have hg := slow_spec f .nearest
  rw [show (slow f).runM .nearest = (slow f).run from (slow f).runM_nearest] at hg
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have fin : ∀ x : Binary32, inC x → Fin32 x := fun x hc =>
    (magic_red (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num) (inC_cell hc)).1
  have off : ∀ x : Binary32, ¬ inC x → estInF (W f) inC (slow f).run x = (slow f).run x :=
    fun x hx => ite_eq_right hx
  have key : ∀ x : Binary32, inC x → nbrOK32 (nbrF32 wNbrF (estKer (W f) x)).1 (nbrF32 wNbrF (estKer (W f) x)).2 →
      EnclX (nbrF32 wNbrF (estKer (W f) x)).1 (nbrF32 wNbrF (estKer (W f) x)).2 (erfc (val x)) := by
    intro x hc hn
    obtain ⟨-, hX, yf, ye⟩ := Mathri.Erfc.estKer_spec (est_ok f).choose_spec (inC_cell hc)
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
    · have hn : ¬ nbrOK32 (nbrF32 wNbrF (estKer (W f) x)).1 (nbrF32 wNbrF (estKer (W f) x)).2 := fun hn => by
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

/-- `mathri_erfcf_in` with FMA. -/
def fn : Fn1I := prog true

/-- `mathri_erfcf_in` without FMA. -/
def fnNoFma : Fn1I := prog false

/-- **`mathri_erfcf_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : IR.Mode) : ErfcSpec32In (fn.runM m) := prog_spec true m

/-- **`mathri_erfcf_in` without FMA keeps its promise in every rounding mode.** -/
theorem specNoFma (m : IR.Mode) : ErfcSpec32In (fnNoFma.runM m) := prog_spec false m

/-- The enclosure with FMA. -/
def certified : CertifiedErfcfIn where
  fn := fn
  theorem_ := "Mathri.Erfc.F32.IN.Row.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- The enclosure without FMA. -/
def noFma : CertifiedErfcfIn where
  fn := fnNoFma
  theorem_ := "Mathri.Erfc.F32.IN.Row.Gen.noFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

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

/-- `mathri_erfcf_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := erfcfIn
  onRun f := ErfcSpec32In f
  promise_iff f := by
    show ErfcSpec32In f.run ↔ ErfcSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Erfc.F32.IN.Row.Gen.noFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Erfc.F32.IN.Row.Gen.specNoFma"

end Mathri.Erfc.F32.IN.Row.Gen
