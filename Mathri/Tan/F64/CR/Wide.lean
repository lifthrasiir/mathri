/-
The correctly rounded binary64 `tan` (`tanCRvFn`; `vec` for the SPMD versions), in round-to-nearest with FMA: the two-stage
program (`Mathri.Tan.tqFn`) for `2^-26 ≤ |x| < 2^30`, and for any other input (`tanCRwFn`) `x` itself where it is tiny,
or the first stage of the directed modes on the wide reduction (`Mathri.Tan.tanWQT`) with its rounding test, and a
correctly rounded `slow` where that fails: no input runs the second stage only because it is large.
-/
module

public import Mathri.Tan.F64.AnyMode.Wide
public import Mathri.Tan.F64.CR.QuickFn
public import Mathri.Sin.F64.AnyMode.NoFma.Spec
import Mathri.Tan.F64.AnyMode.WideSpec
import Mathri.Tan.F64.CR.Fn
import Mathri.Tan.F64.CR.QuickReal
import Mathri.Tan.F64.CR.QuickKernel
import Mathri.Cos.F64.Fn
import Mathri.Cos.F64.Lower
import Mathri.F64.Err
import Mathri.F64.ModeOut
import Mathri.Tan.F64.TableRot
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.ModeDD
import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The width of the rounding test in round-to-nearest, `328·2^-69`. -/
def wTanWN : Nat := 0x3c24800000000000

/-- The first stage of the directed modes, in round-to-nearest. -/
noncomputable def tanCRz (vec : Bool) (ws : List (BitVec 64)) (x : Binary64) : Binary64 :=
  zivDD .nearest (ExecFloat.Binary.ofNatBits wTanWN) (tanWQT vec ws .nearest x).1 (tanWQT vec ws .nearest x).2

/-- The program of the inputs out of the short path's range. -/
def tanCRwFn (vec : Bool) (ws : List (BitVec 64)) (name sname : String) (slow : Fn1D) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
  (.ite (.ult (v# 0) (.word wAnInf))
    (.ite (.ult (v# 0) (.word wAnLo))
      (.note (.rem "|x| < 2^-27: the result rounds to x.") (.flag .underflow (v# 2) (v# 2)))
      (.let_ "y" (.unpack (ts := [.f64, .f64]) (names := ["q", "t"]) (tanWQTIR vec ws) (zivDDIR wTanWN))
        (.ite (.expect (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64))) (.word wAnInf)) true)
          (v# 0) (.call (ps := [.f64]) sname .cold slow.body (.tcons (v# 3) .tnil) (params := ["x"])))))
    (.note (.rem "Inf or NaN.") (.flag .invalid (v# 2) (.ofBits64 (.word (0x7ff8000000000000#64)))))))⟩

theorem tanCRwFn_run (vec : Bool) (ws : List (BitVec 64)) (name sname : String) (slow : Fn1D) (x : Binary64) :
    (tanCRwFn vec ws name sname slow).run x =
      if alt64Cond wAnInf x then
        if alt64Cond wAnLo x then x
        else if alt64Cond wAnInf (tanCRz vec ws x) then tanCRz vec ws x else slow.run x
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
  have h := tanWQTIR_evalM vec ws .nearest x
  have hs : slow.body.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = slow.run x := by
    rw [← Fn1D.runM_nearest]; rfl
  unfold env3 at h
  rw [← Fn1D.runM_nearest]
  unfold tanCRwFn Fn1D.runM alt64Cond tanCRz
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, h, zivDDIR_evalM, hs]

private theorem wTanWN_val : Fin64 (ExecFloat.Binary.ofNatBits wTanWN : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wTanWN : Binary64) = 328 / 2 ^ 69 := by
  have := of_decodes (w := wTanWN) (q := 328 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

private theorem tqKerM_nearest (ws : List (BitVec 64)) (i : BitVec 32) (rh rl r : Binary64) :
    tqKerM ws .nearest i rh rl r = tqKer ws i rh rl r := by
  have h1 := tqKerIR_evalM ws .nearest i rh rl r
  have h2 := tqKerIR_eval ws i rh rl r
  rw [Exp.evalM_nearest, h2] at h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨a, b, c, -⟩ := h1
  exact (Prod.ext a (Prod.ext b c)).symm

/-- **The quotient in round-to-nearest**, within `292·2^-69` with any reduction that `wRedM_ok` describes: the bound
of the first stage of `mathri_tan_cr`, where in the directed modes the roundings are twice as large. -/
private theorem tanWQ_nearest (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    Fin64 (tanWQ vec T.ws .nearest x).1 ∧ Fin64 (tanWQ vec T.ws .nearest x).2.1 ∧
      Fin64 (tanWQ vec T.ws .nearest x).2.2 ∧
      |val (tanWQ vec T.ws .nearest x).1 + val (tanWQ vec T.ws .nearest x).2.1 * val (tanWQ vec T.ws .nearest x).2.2 -
        Real.tan (val x)| ≤ 292 / 2 ^ 69 * |Real.tan (val x)| ∧
      |val (tanWQ vec T.ws .nearest x).2.1 * val (tanWQ vec T.ws .nearest x).2.2| ≤
        1 / 2 ^ 32 * |Real.tan (val x)| := by
  obtain ⟨K, hidx, frh, frl, hr, hh, hrh0, hρ1, hrel⟩ := wRedM_ok vec .nearest hx hlo
  have hs1 := tnSin_low hx hlo
  have hc1 := Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have rel := tw_rel (onGrid_val hx) hlo
  have e : val x = K * Real.pi / 128 + (val x - K * Real.pi / 128) := by ring
  obtain ⟨hrm, -, -, -, h1le⟩ := tq_cell K hr rfl rfl (congrArg Real.sin e) (congrArg Real.cos e) rfl rfl
  have sb := Real.abs_sin_le_one (val x)
  have cb := Real.abs_cos_le_one (val x)
  have s0 := abs_nonneg (Real.sin (val x))
  have c0 := abs_nonneg (Real.cos (val x))
  have hsc : |Real.sin (val x)| * |Real.sin (val x)| + |Real.cos (val x)| * |Real.cos (val x)| = 1 := by
    rw [abs_mul_abs_self, abs_mul_abs_self]
    have := Real.sin_sq_add_cos_sq (val x); linarith only [this]
  generalize hse : |Real.sin (val x)| = s at *
  generalize hce : |Real.cos (val x)| = c at *
  -- the product is as large as the smaller factor, almost, or not small at all
  have hp : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * a + b * b = 1 → a ≤ 1 / 10 → a ≤ 102 / 100 * (a * b) := fun a b a0 b0 h ha => by
    have hb : 99 / 100 ≤ b := by
      by_contra hb; push Not at hb
      have k1 := mul_le_mul ha ha a0 (by norm_num)
      have k2 := mul_le_mul hb.le hb.le b0 (by norm_num)
      linarith only [k1, k2, h]
    have := mul_le_mul_of_nonneg_left hb a0
    linarith only [this, a0]
  have key : (s ≤ 102 / 100 * (s * c) ∨ c ≤ 102 / 100 * (s * c)) ∨ 1 / 100 ≤ s * c := by
    by_cases h1 : s ≤ 1 / 10
    · exact .inl (.inl (hp s c s0 c0 hsc h1))
    by_cases h2 : c ≤ 1 / 10
    · have := hp c s c0 s0 (by linarith only [hsc]) h2
      exact .inl (.inr (by linarith only [this]))
    · exact .inr (le_trans (by norm_num) (mul_le_mul (not_le.1 h1).le (not_le.1 h2).le (by norm_num) s0))
  have m0 : 0 ≤ 102 / 100 * (s * c) := mul_nonneg (by norm_num) (mul_nonneg s0 c0)
  have hlow : 1 / 2 ^ 61 ≤ 102 / 100 * (s * c) := by
    rcases key with (h | h) | h
    · linarith only [h, hs1]
    · linarith only [h, hc1]
    · linarith only [h, show (1 : ℝ) / 2 ^ 61 ≤ 1 / 100 by norm_num]
  obtain ⟨R, L⟩ := hrel (102 / 100 * (s * c)) (by rw [abs_of_nonneg m0]; linarith only [hrm, m0])
    (by rw [abs_of_nonneg m0]; exact le_trans (by norm_num) hlow)
    (fun h => by
      rw [abs_of_nonneg m0]
      obtain ⟨r1, r2⟩ := rel h
      rcases key with (k | k) | k
      · linarith only [k, r1]
      · linarith only [k, r2]
      · linarith only [k, h])
    (fun _ => by rw [abs_of_nonneg m0]; exact hlow)
  rw [abs_of_nonneg m0] at R L
  have m1 : 0 ≤ s * c := mul_nonneg s0 c0
  obtain ⟨sh, sl, ch, cl, hK, ⟨f0, f1, f2, f3⟩, hS, hC, tS, tC⟩ := tq_row hok hcr hw hidx
  obtain ⟨fr, vr⟩ := addM_spec .nearest frh frl (by
    have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    linarith only [hρ1, this])
  have hrr : |val (ExecFloat.Binary.add (wRedM vec .nearest x).2.1 (wRedM vec .nearest x).2.2 .nearest) -
      (val (wRedM vec .nearest x).2.1 + val (wRedM vec .nearest x).2.2)| ≤
      3 / 2 * (1 / 9007199254740992) * |val (wRedM vec .nearest x).2.1 + val (wRedM vec .nearest x).2.2| +
        1 / 2 ^ 190 := by
    have h := weaken_η (roundAt_err (val (wRedM vec .nearest x).2.1 + val (wRedM vec .nearest x).2.2))
    rw [vr]
    linarith only [h, abs_nonneg (val (wRedM vec .nearest x).2.1 + val (wRedM vec .nearest x).2.2)]
  have sc1 : s * c ≤ 1 := (mul_le_mul sb cb c0 (by norm_num)).trans (by norm_num)
  have H : TqIn sh sl ch cl (wRedM vec .nearest x).2.1 (wRedM vec .nearest x).2.2
      (ExecFloat.Binary.add (wRedM vec .nearest x).2.1 (wRedM vec .nearest x).2.2 .nearest) K (val x)
      (val x - K * Real.pi / 128) :=
    { fsh := f0, fsl := f1, fch := f2, fcl := f3, frh := frh, frl := frl, fr := fr, rowS := hS,
      rowC := hC, tS := tS, tC := tC, hh := hh, hrh0 := hrh0, hρ1 := hρ1,
      hl := by linarith only [L, sc1], hr := hrr, hr0 := hr,
      hsX := congrArg Real.sin e, hcX := congrArg Real.cos e, hs0 := by rw [hse]; exact hs1,
      hc0 := by rw [hce]; exact hc1,
      hD := by rw [hse, hce]; linarith only [R, m1] }
  obtain ⟨fq, frm, fi, -, -, hstrong⟩ := tqQ_spec H
  obtain ⟨r1, r2⟩ := hstrong (by rw [hse, hce]; linarith only [R, m1]) (by rw [hse, hce]; linarith only [L, m1])
  rw [← Real.tan_eq_sin_div_cos] at r1 r2
  unfold tanWQ
  rw [tqKerM_nearest, hK]
  exact ⟨fq, frm, fi, r1, r2⟩

/-- **The rounding test**: NaN or `tan x` rounded to nearest. -/
private theorem tanCRz_spec (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    tanCRz vec T.ws x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound .nearest (Real.tan (val x)) (tanCRz vec T.ws x) := by
  obtain ⟨fq, fr, fi, e1, e2⟩ := tanWQ_nearest vec hok hcr hw hx hlo
  obtain ⟨y1, y2⟩ := tnTan_range hx hlo
  obtain ⟨fE, vE⟩ := wTanWN_val
  have hy0 := abs_nonneg (Real.tan (val x))
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  obtain ⟨ft, vt⟩ := mulM_spec .nearest fr fi (by linarith only [e2, y2, big])
  have et := weaken_η (roundAt_err (val (tanWQ vec T.ws .nearest x).2.1 * val (tanWQ vec T.ws .nearest x).2.2))
  rw [← vt] at et
  unfold tanCRz tanWQT
  generalize tanWQ vec T.ws .nearest x = q at *
  refine zivDD_spec .nearest (B := 293 / 2 ^ 69) fq ft fE vE (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · rw [show val q.1 + val (ExecFloat.Binary.mul q.2.1 q.2.2 .nearest) - Real.tan (val x) =
      (val q.1 + val q.2.1 * val q.2.2 - Real.tan (val x)) +
        (val (ExecFloat.Binary.mul q.2.1 q.2.2 .nearest) - val q.2.1 * val q.2.2) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [e1, et, e2, y1, hy0]
  · have := abs_le_of_sub et
    linarith only [this, e2, y1, hy0]
  · refine le_trans ?_ y1
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-900 : ℤ) ≤ -70)) (by norm_num)
  · refine y2.trans ?_
    exact le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (70 : ℤ) ≤ 900))

/-- **The correctly rounded `tan`**, for a `slow` that is so. -/
theorem tanCRwFn_spec (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) {slow : Fn1D}
    (hs : TanSpec64CR slow.run) (name sname : String) : TanSpec64CR (tanCRwFn vec T.ws name sname slow).run := by
  obtain ⟨s1, -, -⟩ := hs
  have inf : ∀ x : Binary64, alt64Cond wAnInf x ↔ Fin64 x := fun x => by
    refine ⟨anInf_cond, fun h => ?_⟩
    have h := (fin_iff_word64 x).1 h
    have hw := toNatBits_lt64 x
    unfold alt64Cond
    rw [word64_abs_toNat, show wAnInf.toNat = 2047 * 2 ^ 52 from rfl]
    omega
  have lo : ∀ x : Binary64, Fin64 x → val x = 0 → alt64Cond wAnLo x := fun x hx h0 => by
    by_contra h
    have := (anLo_cond hx).2 h
    rw [h0, abs_zero] at this; norm_num at this
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [tanCRwFn_run, ite_eq_left ((inf x).2 hx)]
    by_cases h : alt64Cond wAnLo x
    · rw [ite_eq_left h]
      refine ⟨hx, ?_⟩
      by_cases h0 : val x = 0
      · rw [h0, Real.tan_zero]; exact (roundAt_of_onGrid onGrid_zero).symm
      · exact (roundAt_tan_tiny64 (onGrid_val hx) h0 ((anLo_cond hx).1 h)).symm
    · rw [ite_eq_right h]
      by_cases hz : alt64Cond wAnInf (tanCRz vec T.ws x)
      · rw [ite_eq_left hz]
        have fz := (inf _).1 hz
        have Z := tanCRz_spec vec hok hcr hw hx ((anLo_cond hx).2 h)
        rcases Z with Z | Z
        · exfalso
          rw [Z] at fz
          exact absurd fz (by decide +kernel)
        · refine ⟨fz, ?_⟩
          unfold IsRound at Z
          split_ifs at Z with c1 c2 c3 c3
          · exact Z.2.1
          · exact absurd c3 (by decide)
          · rw [Z] at fz; exact absurd fz (by decide +kernel)
          · exact absurd c3 (by decide)
          · rw [Z] at fz; exact absurd fz (by decide +kernel)
      · rw [ite_eq_right hz]; exact s1 x hx
  · rw [tanCRwFn_run, ite_eq_right (fun h => hx ((inf x).1 h))]
    decide +kernel
  · rw [tanCRwFn_run, ite_eq_left ((inf x).2 hx), ite_eq_left (lo x hx h0)]

/-- The program: the two stages in their range, `tanCRwFn` elsewhere. -/
def tanCRvFn (vec : Bool) (ws : List (BitVec 64)) (name sname wname : String) (slow : Fn1D) : Fn1D := ⟨name,
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64))) (.word (0x3e50000000000000#64)))
      (.word (0x0380000000000000#64))) true)
    (tqFn name ws sname slow).body
    (.call (ps := [.f64]) wname .dontCare (tanCRwFn vec ws wname sname slow).body (.tcons (v# 0) .tnil) (params := ["x"]))⟩

/-- **The correctly rounded binary64 `tan`**, for a `slow` that is so. -/
theorem tanCRvFn_spec (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) {slow : Fn1D}
    (hs : TanSpec64CR slow.run) (name sname wname : String) :
    TanSpec64CR (tanCRvFn vec T.ws name sname wname slow).run := by
  obtain ⟨a1, a2, a3⟩ := tqFn_spec name sname hs hok hcr hw
  obtain ⟨b1, b2, b3⟩ := tanCRwFn_spec vec hok hcr hw hs wname sname
  have key : ∀ x, (tanCRvFn vec T.ws name sname wname slow).run x = (tqFn name T.ws sname slow).run x ∨
      (tanCRvFn vec T.ws name sname wname slow).run x = (tanCRwFn vec T.ws wname sname slow).run x := fun x => by
    unfold tanCRvFn
    change (if _ then (tqFn name T.ws sname slow).run x else (tanCRwFn vec T.ws wname sname slow).run x) = _ ∨
      (if _ then (tqFn name T.ws sname slow).run x else (tanCRwFn vec T.ws wname sname slow).run x) = _
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> rcases key x with h | h <;> rw [h]
  · exact a1 x hx
  · exact b1 x hx
  · exact a2 x hx
  · exact b2 x hx
  · exact a3 x hx h0
  · exact b3 x hx h0

end Mathri.Tan
