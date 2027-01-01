/-
The binary64 `expm1` with FMA outside round-to-nearest, in the caller's mode on every finite `x`, in the shell of
`Mathri.Expm1.F64.AnyMode.WideFn`: every `mathri_expm1_pN` with FMA runs `point` (`Mathri.AltMode64`), and
`mathri_expm1_cr` first tries `crFn` for `2^-1020 ≤ |x|` (`Mathri.AltDir64`). No TMD axiom is used.
-/
module

public import Mathri.Expm1.F64.AnyMode.WideFn
public import Mathri.Expm1.F64.AnyMode.NoFma.Inst
import Mathri.Expm1.F64.AnyMode.WideSpec
import Mathri.Expm1.F64.AnyMode.NoFma.BaseSq
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.Exp.F64.CR.AnyKer
import Mathri.Real.Exp2
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1.F64.AnyMode.WideInst

open Mathri.IR Mathri.Exp Mathri.Expm1 Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.Expm1.F64.AnyMode.Inst (emOn64)
open Mathri.Expm1.F64.AnyMode.NoFma.Inst (wAll wLo emAll_alt64_spec over_big over_word)

set_option exponentiation.threshold 2000

/-- The kernel of `exp`. -/
abbrev E : E64eWords := Mathri.Exp.F64.Inst.E

/-- The faithful program. -/
def point (name : String) : Fn1D :=
  wideFn wTinyA.toNat wPolyA.toNat wNf708.toNat (wNfTop.toNat + 1) (emBigIR E armFixIR) (polyIR polyFixIR)
    (topIR (sqTopIR (acKerIR E))) (endsPIR wTinyA.toNat (v# 0)) name

/-- The correctly rounding program, which overflows from `711` up. -/
def crFn : Fn1D :=
  wideFn wTinyA.toNat wPolyA.toNat wNf708.toNat 0x4086380000000000 (emBigIR E armZwIR) (polyIR polyZwIR)
    (topIR nanIR) (emEndsCRIR wTinyA.toNat) "mathri_expm1_cr_any"

/-- `log b = 1`, for the square next to overflow alone. -/
def one : BaseW where
  wH := 0x3ff0000000000000
  wL := 0
  L := 0x8000000000000000#64
  sh := 2
  aSub := 0x0018000000000000#64
  aPoly := 0x3fa8000000000000#64
  farU := wFarE

theorem oneOK : BaseOK one (acKer E) 1 (3 / 64) 40 708 := by
  obtain ⟨fH, vH⟩ := of_decodes (w := one.wH) (q := 1) (by decide +kernel)
  obtain ⟨fL, vL⟩ := of_decodes (w := one.wL) (q := 0) (by decide +kernel)
  push_cast at vH vL
  refine
    { lam_lo := by norm_num
      lam_hi := by norm_num
      fH := fH
      fL := fL
      err := by rw [vH, vL]; norm_num
      H_lo := by rw [vH]; norm_num
      H_hi := by rw [vH]; norm_num
      L_le := by rw [vL]; norm_num
      L_err := by
        rw [show one.sh = 2 from rfl, show one.L.toNat = 0x8000000000000000 from rfl]; norm_num
      sh_le := by decide
      sub_lo := by decide
      sub_hi := by decide
      sub_lam := by rw [show one.aSub.toNat = 0x0018000000000000 from rfl]; norm_num
      sub_lam2 := by rw [show one.aSub.toNat = 0x0018000000000000 from rfl]; norm_num
      poly_word := by decide
      poly_val := by rw [show one.aPoly.toNat = 0x3fa8000000000000 from rfl]; unfold wordAbs; norm_num
      poly_hi := by norm_num
      poly_lo := by norm_num
      far_word := ⟨0x4044000000000000, by norm_num, by decide, by unfold wordAbs; norm_num⟩
      far_hi := ?_
      far_lo := by rw [mul_one]; exact exp_small le_rfl
      bnd_le := by norm_num
      kerSpec := fun m x hx hxa => ?_ }
  · rw [mul_one]
    have e1 := Real.exp_one_lt_d9
    have : Real.exp 40 = Real.exp 1 ^ 40 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [e1] :
      Real.exp 1 ≤ 2719 / 1000) 40) (by norm_num)
  · obtain ⟨ie, i0, i1, hsc, fth, ffl, h1, h2, hfl, hv⟩ := acKer_spec Mathri.Exp.F64.Inst.inst m hx hxa
    have e : Real.exp (val x * 1) * 2 ^ (-ie) = (2 : ℝ) ^ (val x / Real.log 2 - ie) := by
      rw [mul_one, Mathri.Real.exp_eq_two_rpow, sub_eq_add_neg, Mathri.Real.two_rpow_add, ← Real.rpow_intCast]
      norm_num
    exact ⟨ie, i0, i1, hsc, fth, ffl, h1, h2, hfl, by rw [e]; linarith only [hv, h1]⟩

theorem point_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (name : String)
    {x : Binary64} (hx : Fin64 x) :
    ((val x < 1024 * Real.log 2 → Fin64 ((point name).runM m x) ∧
        |val ((point name).runM m x) - (Real.exp (val x) - 1)| ≤ ulp (Real.exp (val x) - 1)) ∧
      (1024 * Real.log 2 ≤ val x → (point name).runM m x = inf64)) ∧
    (val x = 0 → (point name).runM m x = x) := by
  have l1 := Real.log_two_gt_d9
  have hw := toNatBits_lt64 x
  have h54 := abs_cmp hx (c := wTinyA.toNat) (T := 1 / 2 ^ 54) (by decide)
    (by unfold wordAbs; norm_num [show wTinyA.toNat = 0x3c90000000000000 from rfl])
  have h708 := abs_cmp hx (c := wNf708.toNat) (T := 708) (by decide)
    (by unfold wordAbs; norm_num [show wNf708.toNat = 0x4086200000000000 from rfl])
  have hN := abs_cmp hx (c := wNfTop.toNat + 1) (T := 6243314768165360 / 2 ^ 43) (by decide)
    (by unfold wordAbs; norm_num [show wNfTop.toNat = 0x40862e42fefa39ef from rfl])
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  have far : ∀ m : Mode, val x ≤ -708 →
      Fin64 (emNfFar m) ∧ |val (emNfFar m) - (Real.exp (val x) - 1)| ≤ ulp (Real.exp (val x) - 1) := fun m h =>
    ⟨(farNf_spec m (by linarith only [h])).1, (farNf_spec m (by linarith only [h])).2.2⟩
  have run := wideFn_runM (S := wTinyA.toNat) (P := wPolyA.toNat) (D := wNf708.toNat) (T := wNfTop.toNat + 1)
    (by decide) (by decide) (by decide) (by decide) (emBigIR E armFixIR) (polyIR polyFixIR)
    (topIR (sqTopIR (acKerIR E))) (endsPIR wTinyA.toNat (v# 0)) name m x
  change (point name).runM m x = _ at run
  set y := (point name).runM m x
  have abw : (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  have mid : |val x| < 708 → y = emAnyF E m x →
      ((val x < 1024 * Real.log 2 → Fin64 y ∧ |val y - (Real.exp (val x) - 1)| ≤ ulp (Real.exp (val x) - 1)) ∧
        (1024 * Real.log 2 ≤ val x → y = inf64)) ∧ (val x = 0 → y = x) := fun hb e => by
    rw [e]
    refine ⟨⟨fun _ => emAny_spec Mathri.Exp.F64.Inst.inst hm hx hb, fun h => ?_⟩, fun h => emAny_zero _ m hx h⟩
    linarith only [h, (le_abs_self _).trans_lt hb, l1]
  by_cases c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyA.toNat ∨
      wNfTop.toNat + 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
  · rw [ite_eq_left c1, endsPIR_evalM (by decide)] at run
    split_ifs at run with c2 hs
    · refine mid ((h54.1 c2).trans (by norm_num)) (run.trans ?_)
      unfold emAnyF
      rw [abw, ite_eq_left (c2.trans (by decide)), ite_eq_left c2]
      rfl
    · have big := hN.2 (not_lt.2 (c1.resolve_left c2))
      rw [abs_of_nonneg (s1 hs)] at big
      have hge : 1024 * Real.log 2 ≤ val x := by
        have h2 := (Mathri.Real.ln2_mem).2
        have : (1024 : ℝ) * Mathri.Real.ln2Hi ≤ 6243314768165360 / 2 ^ 43 := by
          norm_num [Mathri.Real.ln2Hi]
        linarith only [big, h2, this]
      exact ⟨⟨fun h => absurd hge (not_le.2 h), fun _ => run⟩, fun z => by linarith only [z, hge, l1]⟩
    · have big := hN.2 (not_lt.2 (c1.resolve_left c2))
      rw [abs_of_nonpos (s2 (not_lt.1 hs))] at big
      have f := far .down (by linarith only [big])
      rw [show emNfFar .down = d64 wMOne from by decide +kernel, ← run] at f
      exact ⟨⟨fun _ => f, fun h => by linarith only [h, big, l1]⟩, fun z => by linarith only [z, big]⟩
  rw [ite_eq_right c1] at run
  by_cases c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wPolyA.toNat
  · rw [ite_eq_left c2, polyIR_evalM, polyFixIR_evalM] at run
    refine mid (h708.1 (c2.trans (by decide))) (run.trans ?_)
    unfold emAnyF
    rw [abw, ite_eq_left c2, ite_eq_right (fun h => c1 (Or.inl h))]
  rw [ite_eq_right c2] at run
  by_cases c3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wNf708.toNat
  · rw [ite_eq_left c3] at run
    refine mid (h708.1 c3) (run.trans ?_)
    unfold emAnyF
    rw [abw, ite_eq_right c2]
    simp only [emBigIR, Exp.evalM, Env.get, kerArmIR_evalM, armFixIR_evalM, decide_eq_true_eq]
    rfl
  rw [ite_eq_right c3, topIR_evalM] at run
  have big := h708.2 c3
  split_ifs at run with hs
  · rw [abs_of_nonpos (s2 hs)] at big
    have f := far m (by linarith only [big])
    rw [← run] at f
    exact ⟨⟨fun _ => f, fun h => by linarith only [h, big, l1]⟩, fun z => by linarith only [z, big]⟩
  · have x0 := s1 (not_le.1 hs)
    rw [abs_of_nonneg x0] at big
    rw [sqTopIR_evalM (ker := acKer E) (fun m pool _ x ρ => acKerIR_evalM E m pool x ρ)] at run
    have hle : val x ≤ 6243314768165359 / 2 ^ 43 := by
      have c := word_cmp hx (c := wNfTop.toNat) (by decide)
      have e : wordAbs wNfTop.toNat = 6243314768165359 / 2 ^ 43 := by
        unfold wordAbs; norm_num [show wNfTop.toNat = 0x40862e42fefa39ef from rfl]
      refine (le_abs_self _).trans ?_
      rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ wNfTop.toNat by omega) with d | d
      · exact e ▸ (c.1 d).le
      · exact e ▸ (c.2.1 d).le
    have htop : val x * 1 + 1 / 2 ^ 46 ≤ 1024 * Real.log 2 := by
      have h2 := (Mathri.Real.ln2_mem).1
      have : (6243314768165359 : ℝ) / 2 ^ 43 + 1 / 2 ^ 46 ≤ 1024 * Mathri.Real.ln2Lo := by
        norm_num [Mathri.Real.ln2Lo]
      linarith only [hle, h2, this]
    have sq := sqBase_spec oneOK hm hx (by linarith only [big]) htop (by
      rw [abs_of_nonneg (by linarith only [x0])]
      have : (6243314768165359 : ℝ) / 2 ^ 43 ≤ 710 := by norm_num
      linarith only [hle, this]) rfl
    rw [mul_one] at sq htop
    rw [run]
    refine ⟨⟨fun _ => sq, fun h => ?_⟩, fun z => by linarith only [z, big]⟩
    have : (0 : ℝ) < 1 / 2 ^ 46 := by positivity
    linarith only [htop, h, this]

/-- **The correctly rounding program**: NaN, or `e^x - 1` rounded in the mode, for finite `x` with `2^-1020 ≤ |x|`. -/
theorem crFn_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (h0 : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x|) :
    crFn.runM m x = altNaN64 ∨ IsRound m (Real.exp (val x) - 1) (crFn.runM m x) := by
  have h54 := abs_cmp hx (c := wTinyA.toNat) (T := 1 / 2 ^ 54) (by decide)
    (by unfold wordAbs; norm_num [show wTinyA.toNat = 0x3c90000000000000 from rfl])
  have h708 := abs_cmp hx (c := wNf708.toNat) (T := 708) (by decide)
    (by unfold wordAbs; norm_num [show wNf708.toNat = 0x4086200000000000 from rfl])
  have hO := abs_cmp hx (c := 0x4086380000000000) (by decide) over_word
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  have run := wideFn_runM (S := wTinyA.toNat) (P := wPolyA.toNat) (D := wNf708.toNat) (T := 0x4086380000000000)
    (by decide) (by decide) (by decide) (by decide) (emBigIR E armZwIR) (polyIR polyZwIR)
    (topIR nanIR) (emEndsCRIR wTinyA.toNat) "mathri_expm1_cr_any" m x
  change crFn.runM m x = _ at run
  set y := crFn.runM m x
  have abw : (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  have mid : 1 / 2 ^ 54 ≤ |val x| → |val x| < 708 → y = emAnyCRF E m x →
      y = altNaN64 ∨ IsRound m (Real.exp (val x) - 1) y := fun a b e => by
    rw [e]; exact emAnyCR_spec Mathri.Exp.F64.Inst.inst m hx a b
  by_cases c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyA.toNat ∨
      0x4086380000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
  · rw [ite_eq_left c1] at run
    change y = (farCRIR wTinyA.toNat wTinyStep (v# 1)).evalM m _ (.cons x .nil) at run
    rw [farCRIR_evalM (by decide)] at run
    simp only [Exp.evalM, Env.get] at run
    split_ifs at run with c2 hs
    · have h := emNfCR_spec hm hx h0
      have e : emNfCRF m x = y := by
        rw [run]
        unfold emNfCRF
        rw [abw, ite_eq_left (c2.trans (by decide)), ite_eq_left (show _ < wNfCRTiny.toNat from c2)]
      rwa [e] at h
    · have big := hO.2 (not_lt.2 (c1.resolve_left c2))
      rw [abs_of_nonneg (s1 hs)] at big
      rw [run]
      exact .inr (overAdd_isRound hm (over_big big))
    · have big := hO.2 (not_lt.2 (c1.resolve_left c2))
      rw [abs_of_nonpos (s2 (not_lt.1 hs))] at big
      rw [run, show ExecFloat.Binary.add (d64 wMOne) (d64 wTinyStep) m = emNfFar m by
        rcases hm with rfl | rfl | rfl <;> decide +kernel]
      exact .inr (far_isRound m (by linarith only [big]))
  rw [ite_eq_right c1] at run
  have a54 := h54.2 (fun h => c1 (Or.inl h))
  by_cases c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wPolyA.toNat
  · rw [ite_eq_left c2, polyIR_evalM, polyZwIR_evalM] at run
    refine mid a54 (h708.1 (c2.trans (by decide))) (run.trans ?_)
    unfold emAnyCRF
    rw [abw, ite_eq_left c2]
  rw [ite_eq_right c2] at run
  by_cases c3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wNf708.toNat
  · rw [ite_eq_left c3] at run
    refine mid a54 (h708.1 c3) (run.trans ?_)
    unfold emAnyCRF
    rw [abw, ite_eq_right c2]
    simp only [emBigIR, Exp.evalM, Env.get, kerArmIR_evalM, armZwIR_evalM, decide_eq_true_eq]
    rfl
  rw [ite_eq_right c3, topIR_evalM] at run
  split_ifs at run with hs
  · have big := h708.2 c3
    rw [abs_of_nonpos (s2 hs)] at big
    rw [run]
    exact .inr (far_isRound m (by linarith only [big]))
  · exact .inl run

/-- `c` with `point`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedExpm1) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨expm1, emOn64, fun _ a => by cases a <;> exact Iff.rfl, ofExpm1 c, point name, wAll,
    fun m hm => emAll_alt64_spec hp c.sound (fun _ hm _ hx => (point_spec hm name hx).1)
      (fun _ hm _ hx => (point_spec hm name hx).2) m hm, thm⟩

def p0 : AltMode64 := alt Expm1.F64.QuickInst.p0 (by decide) "mathri_expm1_p0_any"
  "Mathri.Expm1.F64.AnyMode.WideInst.p0"
def p9 : AltMode64 := alt Expm1.F64.QuickInst.p9 (by decide) "mathri_expm1_p9_any"
  "Mathri.Expm1.F64.AnyMode.WideInst.p9"
def p17 : AltMode64 := alt Expm1.F64.P17.Gen.certified (by decide) "mathri_expm1_p17_any"
  "Mathri.Expm1.F64.AnyMode.WideInst.p17"

/-- `mathri_expm1_cr` in the directed modes on finite `x` with `2^-1020 ≤ |x|`. -/
def altDir : AltDir64 where
  func := "expm1"
  F := .mk fun x => Real.exp x - 1
  alt := crFn
  -- below it the step off `x` is not a rounding of `e^x - 1`
  lo := wLo
  bound := wAll
  anyMode := fun m hm x _ hl hc => by
    have hf : Fin64 x := by
      unfold alt64Cond at hc
      rw [word64_abs_toNat, show wAll.toNat = 0x7ff0000000000000 from rfl] at hc
      have := toNatBits_lt64 x
      exact (fin_iff_word64 x).2 (by omega)
    have h0 : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x| := by
      unfold alt64Cond at hl
      rw [word64_abs_toNat, show wLo.toNat = 0x0030000000000000 from rfl] at hl
      refine (abs_cmp hf (c := 0x0030000000000000) (by norm_num) ?_).2 hl
      rw [show (2 : ℝ) ^ (-1020 : ℤ) = 1 / 2 ^ 1020 by norm_num]
      unfold wordAbs; norm_num
    rw [Erased.out_mk]
    exact crFn_spec hm hf h0
  theorem_ := "Mathri.Expm1.F64.AnyMode.WideInst.altDir"

end Mathri.Expm1.F64.AnyMode.WideInst
