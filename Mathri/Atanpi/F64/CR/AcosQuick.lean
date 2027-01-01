/-
The correctly rounded binary64 `acospi` with FMA with its constants inline: `mathri_acospi_cr` is the first stage
of `Mathri.Atanpi.F64.CR.RowGen`, and off its range `2^-55 ≤ |x| < 1` the results `1/2`, `0`, `1` and NaN
(`Mathri.Atanpi.acospiOutIR`), which were a cold call, and in SPMD code one vector function for all the lanes off
the range. Only an input that the rounding test rejects calls the slow path.
-/
module

public import Mathri.Atanpi.F64.CR.RowGen
public import Mathri.Atanpi.F64.ArcFn
import Mathri.Atanpi.F64.CR.AcosSpec
import Mathri.Atanpi.F64.P0.AcosSpec
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.Atan.F64.CR.RowSpec
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.FnEval
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atanpi.F64.CR.AcosQuick

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The first stage, or `rest`. -/
def core (rest : Binary64 → Binary64) (a x : Binary64) : Binary64 :=
  let k := acosRkK RowGen.W a x
  if bits64 (ztT k.1 k.2 (if rkLo x = true then d64 wCrC else d64 wCrA)) = bits64 (ztY k.1 k.2)
  then ztY k.1 k.2 else rest x

/-- `core`, on `[a, x, …]`. -/
def coreIR {Γ : List Ty} (rest : Exp [.f64] .f64) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [L, s, a, x]
  .unpack (names := ["s", "L"]) (acosRkIRK RowGen.W)
  -- [y, L, s, a, x], then [c, y, L, s, a, x]
  (.let_ "y" (.add64 (v# 1) (v# 0))
  (.note (.rem "Rounding test: y = s + L is taken if fma(L - (y - s), c, y) = y.") <|
  .let_ "c" (.ite (.lt64 (v# 4) (.f64 Atan.wHalf64)) (.f64 wCrC) (.f64 wCrA))
  (.ite (.expect (.eq (.bits64 (.fma64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3))) (v# 0) (v# 1)))
      (.bits64 (v# 1))) true)
    (v# 1)
    (.call (ps := [.f64]) (params := ["x"]) "acospi_rest" .cold rest (.tcons (v# 5) .tnil)))))

theorem coreIR_eval {Γ : List Ty} (rest : Exp [.f64] .f64) (a x : Binary64) (ρ : Env Γ) :
    (coreIR rest).evalP a64XPool (.cons a (.cons x ρ)) =
      core (fun x => rest.evalP a64XPool (.cons x .nil)) a x := by
  unfold coreIR core
  rw [a64unpack_eval]
  refine (congrArg (fun k => Exp.evalP a64XPool _ (Env.pushT k _)) (acosRkIRK_eval RowGen.W a x _)).trans ?_
  dsimp only
  generalize acosRkK RowGen.W a x = k
  by_cases h2 : bits64 (ztT k.1 k.2 (if rkLo x = true then d64 wCrC else d64 wCrA)) = bits64 (ztY k.1 k.2)
  · refine Eq.trans ?_ (ite_eq_left h2).symm
    refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h2
    · rfl
  · refine Eq.trans ?_ (ite_eq_right h2).symm
    refine (a64ite_F _ ?_).trans ?_
    · exact decide_eq_false h2
    · rfl

/-- Off the range of the first stage the constants are correctly rounded. -/
private theorem out_spec {x : Binary64} (hx : Fin64 x)
    (hx1 : |val x| ≤ 1) (hr : ¬ (absW x - 0x3c80000000000000#64).toNat < 0x0370000000000000) :
    Fin64 (acp64F true x) ∧ val (acp64F true x) = Model.roundAt fmt (acospiR (val x)) := by
  have hb : (absW x).toNat < 2 ^ 63 := by rw [sp64_absW]; omega
  rw [BitVec.toNat_sub, show (0x3c80000000000000#64).toNat = 0x3c80000000000000 from rfl] at hr
  have hd : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ wOne64 := by
    by_contra c
    obtain ⟨-, -, k3⟩ := word_cmp hx (c := wOne64) (by unfold wOne64; norm_num)
    have := k3 (not_le.1 c)
    rw [sp64_wa_one] at this
    exact absurd hx1 (not_le.2 this)
  rw [← sp64_absW] at hd
  unfold wOne64 at hd
  unfold acp64F
  by_cases h1 : (absW x).toNat < 0x3c80000000000000
  · rw [ite_eq_left (show (absW x).toNat < wOne64 by unfold wOne64; omega), ite_eq_left h1]
    have hv := (word_cmp hx (c := 0x3c80000000000000) (by norm_num)).1 (by rw [← sp64_absW]; exact h1)
    rw [sp64_wa_ac] at hv
    have w := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
    exact ⟨w.1, by rw [rn_acospi_tiny hv.le, w.2]; push_cast; ring⟩
  · have he : (absW x).toNat = wOne64 := by unfold wOne64; omega
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      rw [← sp64_absW, he]; unfold wOne64; norm_num
    have vx := sp64_val_sign hx hn
    rw [← sp64_absW, he, sp64_wa_one] at vx
    have hp := Real.pi_pos.ne'
    by_cases hs : (bits64 x).toNat < 2 ^ 63
    · rw [ite_eq_left hs]
      rw [sp64_bits] at hs
      rw [ite_eq_left hs, one_mul] at vx
      obtain ⟨fz, vz⟩ := sp64_zero64
      refine ⟨fz, ?_⟩
      rw [vx, vz]; unfold acospiR
      rw [Real.arccos_one, zero_div, roundAt_of_onGrid onGrid_zero]
    · rw [ite_eq_right hs]
      rw [sp64_bits] at hs
      rw [ite_eq_right hs, neg_one_mul] at vx
      obtain ⟨fo, vo⟩ := wOne64_spec
      refine ⟨fo, ?_⟩
      rw [vx, vo]; unfold acospiR
      rw [Real.arccos_neg_one, div_self hp, roundAt_of_onGrid onGrid_one]

private theorem spec {rest : Binary64 → Binary64} (h : AcospiSpec64CR rest) :
    AcospiSpec64CR (quickAcospiF (core rest) (acp64F true)) := by
  -- the two-stage program of `RowGen`, with the constants for `rest` off the range
  obtain ⟨rest', hr⟩ : ∃ rest' : Binary64 → Binary64, rest' = fun x =>
      if (absW x - 0x3c80000000000000#64).toNat < 0x0370000000000000 then rest x else acp64F true x := ⟨_, rfl⟩
  have e : quickAcospiF (core rest) (acp64F true) = acosRkF RowGen.W rest' := by
    funext x
    unfold quickAcospiF acosRkF core
    rw [show (0x0370000000000000#64).toNat = 0x0370000000000000 from rfl]
    by_cases c : (absW x - 0x3c80000000000000#64).toNat < 0x0370000000000000
    · rw [ite_eq_left c, ite_eq_left c, hr]
      simp only [c, ↓reduceIte]
    · rw [ite_eq_right c, ite_eq_right c, hr]
      simp only [c, ↓reduceIte]
  rw [e]
  refine RowGen.acos_spec ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · rw [hr]
    dsimp only
    split_ifs with c
    · exact h.1 x hx hx1
    · exact out_spec hx hx1 c
  · rw [hr]
    dsimp only
    split_ifs with c
    · exact h.2 x hx
    · exact acp64F_nan x hx

/-- `mathri_acospi_cr` with FMA, scalar and SPMD: the lanes off the range run the core too, and its rounding
test sends none of them to the slow path. -/
def acospi_cr : CertifiedAcospiCR where
  fn := ⟨"mathri_acospi_cr", quickAcospiSIR (coreIR AcosGen.cr.fn.body)⟩
  theorem_ := "Mathri.Atanpi.F64.CR.AcosQuick.acospi_cr"
  sound := by
    rw [quickAcospiSIR_run (fun a x ρ => coreIR_eval AcosGen.cr.fn.body a x ρ)]
    exact spec AcosGen.cr.sound

end Mathri.Atanpi.F64.CR.AcosQuick
