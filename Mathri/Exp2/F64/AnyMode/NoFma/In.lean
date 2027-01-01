/-
The interval shell of binary64 `exp2`, `exp` and `exp10` in every rounding mode without FMA.
For `lo ≤ |x| < lo + n` on the words, use the kernel in the caller's mode scaled by `2^ie`,
`h = th·2^ie` and `l = fl·2^ie`, and the two-ended rounding test (`Mathri.F64.endsDD`).
Outside this range, form adjacent words directly at the two extremes (`restIR`). Remaining
inputs and undecided tests use the integer version `P`, which rounds nothing.
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.Alt
public import Mathri.F64.InShellM
public import Mathri.Exp2.F64.Rest
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Mode
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2.NoFmaAlt

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of the width `5·2^-63` of the rounding test. -/
def wEin : Nat := 0x3c24000000000000

/-- The width of the test. -/
private theorem wEin_spec : Fin64 (d64 wEin) ∧ val (d64 wEin) = 5 / 2 ^ 63 := by
  have := of_decodes (w := wEin) (q := 5 / 2 ^ 63) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩
  push_cast; rfl

/-- `h + l` from a kernel program, in the context `[ax, ux, x]`. -/
def hlIR (kerIR : KerIR) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .let_ "y" (v# 2)
  -- [sb, fl, th, y, ax, ux, x]
  (.unpack (names := ["th", "fl", "sb"]) kerIR
  (.note (.rem "h + l = (th + fl) * 2^ie, the factor made from the bits of sb.") <|
    .let_ "p" (scaleIR (.f64 0x3ff0000000000000) (v# 0))
  -- [p, sb, fl, th, …]
  (.tcons (.mul64 (v# 3) (v# 0)) (.tcons (.mul64 (v# 2) (v# 0)) .tnil))))

/-- `h + l`. -/
def hlM (ker : Ker) (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let r := ker m x
  let p := scaleF (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) r.2.2
  (ExecFloat.Binary.mul r.1 p m, ExecFloat.Binary.mul r.2.1 p m)

theorem hlIR_evalM {ker : Ker} {kerIR : KerIR} (hk : Computes ker kerIR) (m : Mode) (x : Binary64) :
    (hlIR kerIR).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((hlM ker m x).1, (hlM ker m x).2, ()) := by
  unfold hlIR hlM env3 scaleF scaleIR
  simp only [Exp.evalM, Env.get]
  erw [hk m]
  rfl

/-- **The double-double of the kernel** is near `F`. -/
theorem hlM_near {ker : Ker} (m : Mode) {x : Binary64} {F : ℝ} (hK : KerAt (ker m x) F)
    (hlo : (2 : ℝ) ^ (-890 : ℤ) ≤ F) (hhi : F ≤ 2 ^ (890 : ℤ)) :
    NearDD (ExecFloat.Binary.ofNatBits wEin) (hlM ker m x).1 (hlM ker m x).2 F (5 / 2 ^ 63)
      (32 / 2 ^ 66) := by
  obtain ⟨ie, V, hie, hsc, fth, ffl, h1, h2, hfl, hv, hVe, -⟩ := hK
  set th := (ker m x).1 with hth
  set fl := (ker m x).2.1 with hfld
  have hfl' : val th / 2 ^ 12 ≤ val th / 4096 := le_of_eq (by norm_num)
  have h27 : 27 * val th / 2 ^ 66 ≤ val th / 2 ^ 61 := by
    have e : val th / 2 ^ 61 = 32 * val th / 2 ^ 66 := by ring
    rw [e]; exact div_le_div_of_nonneg_right (by linarith only [h1]) (by norm_num)
  have hV1 : val th * (4094 / 4096) ≤ V := by
    have a := (abs_le.1 hv).2
    have b := (abs_le.1 hfl).1
    have c : val th / 2 ^ 61 ≤ val th / 4096 :=
      div_le_div_of_nonneg_left (by linarith only [h1]) (by norm_num) (by norm_num)
    linarith only [a, b, c, h27, hfl']
  have hV2 : V ≤ 3 := by
    have a := (abs_le.1 hv).1
    have b := (abs_le.1 hfl).2
    linarith only [a, b, h1, h2, h27, hfl']
  have hV0 : 1 / 2 ≤ V := by linarith only [hV1, h1]
  have h2p : (0 : ℝ) < 2 ^ ie := two_zpow_pos _
  have hFpos : 0 < F := lt_of_lt_of_le (two_zpow_pos _) hlo
  have hie1 : -1000 ≤ ie := by
    by_contra h
    push Not at h
    have a : (2 : ℝ) ^ ie ≤ 2 ^ (-1001 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by bv_omega)
    have b : F ≤ 3 * 2 ^ (-1001 : ℤ) := by
      rw [← hVe]; exact mul_le_mul hV2 a h2p.le (by norm_num)
    have c := hlo.trans b
    norm_num at c
  have hie2 : ie ≤ 892 := by
    by_contra h
    push Not at h
    have a : (2 : ℝ) ^ (893 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) (by bv_omega)
    have b : 1 / 2 * 2 ^ (893 : ℤ) ≤ F := by
      rw [← hVe]; exact mul_le_mul hV0 a (by positivity) (by linarith only [hV0])
    have c := b.trans hhi
    norm_num at c
  -- the factor
  obtain ⟨f1, v1⟩ : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := wOne64_spec
  have hsm : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) (by bv_omega)
  have hsc' := scale_word f1 ie (by rw [v1]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    (by rw [v1, one_mul]; exact hsm)
    (by rw [v1, one_mul]; exact zpow_lt_zpow_right₀ (by norm_num) (by bv_omega))
  rw [v1, one_mul] at hsc'
  have hp : scaleF (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (ker m x).2.2 =
      ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64)) +
        BitVec.ofInt 64 (ie * 2 ^ 52)).toNat := by
    unfold scaleF; rw [hsc]
  rw [← hp] at hsc'
  obtain ⟨fp, vp⟩ := hsc'
  set p := scaleF (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (ker m x).2.2 with hpd
  have big : ∀ a : ℝ, |a| ≤ 3 → |a * 2 ^ ie| ≤ 2 ^ (1023 : ℤ) := fun a ha => by
    rw [abs_mul, abs_of_pos h2p]
    have b : (2 : ℝ) ^ ie ≤ 2 ^ (892 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hie2
    exact (mul_le_mul ha b h2p.le (by norm_num)).trans (by norm_num)
  have hth0 : 0 ≤ val th := by linarith only [h1]
  have htha : |val th| ≤ 3 := by rw [abs_of_nonneg hth0]; linarith only [h2]
  have hfla : |val fl| ≤ 3 := by linarith only [hfl, h2, hfl']
  obtain ⟨fh, vh⟩ := mulM_spec m fth fp (by rw [vp]; exact big _ htha)
  obtain ⟨fll, vl⟩ := mulM_spec m ffl fp (by rw [vp]; exact big _ hfla)
  rw [vp] at vh vl
  -- `h` is exact
  have hh : val (ExecFloat.Binary.mul th p m) = val th * 2 ^ ie := by
    have a1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val th| := by
      rw [abs_of_nonneg hth0]
      exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans h1
    have a2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val th * 2 ^ ie| := by
      rw [abs_of_nonneg (mul_nonneg hth0 h2p.le)]
      exact hsm.trans (le_mul_of_one_le_left h2p.le h1)
    rw [vh, roundAtM_mul_two_zpow m ie (v := val th) a1 a2, roundAtM_of_onGrid m (onGrid_val fth)]
  have el := roundAtM_err m (val fl * 2 ^ ie)
  rw [← vl] at el
  have ehl : (hlM ker m x).1 = ExecFloat.Binary.mul th p m ∧
      (hlM ker m x).2 = ExecFloat.Binary.mul fl p m := ⟨rfl, rfl⟩
  rw [ehl.1, ehl.2]
  set l := val (ExecFloat.Binary.mul fl p m) with hld
  -- the tiny term
  have hF2 : val th * 2 ^ ie * (4094 / 4096) ≤ F := by
    rw [← hVe, show val th * 2 ^ ie * (4094 / 4096) = val th * (4094 / 4096) * 2 ^ ie by ring]
    exact mul_le_mul_of_nonneg_right hV1 h2p.le
  have htiny : 2 * (η : ℝ) ≤ F / 2 ^ 100 := by
    have a : 2 * (η : ℝ) ≤ 2 ^ (-1000 : ℤ) := by
      rw [show (η : ℝ) = 1 / 2 ^ 1075 by norm_num [η]]; norm_num
    have b : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-890 : ℤ) / 2 ^ 100 := by norm_num
    exact a.trans (b.trans (div_le_div_of_nonneg_right hlo (by norm_num)))
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_val]
  have hfle : |val fl * 2 ^ ie| ≤ val th * 2 ^ ie / 4096 := by
    rw [abs_mul, abs_of_pos h2p, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hfl.trans hfl') h2p.le
  have el' : |l - val fl * 2 ^ ie| ≤ val th * 2 ^ ie / 2 ^ 64 + F / 2 ^ 100 := by
    have a : 2 * (u : ℝ) * |val fl * 2 ^ ie| ≤ val th * 2 ^ ie / 2 ^ 64 := by
      rw [hu]
      have := mul_le_mul_of_nonneg_left hfle (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
      refine this.trans (le_of_eq (by ring))
    exact el.trans (add_le_add a htiny)
  have hP : 0 ≤ val th * 2 ^ ie := mul_nonneg hth0 h2p.le
  have hsum : |val th * 2 ^ ie + l - F| ≤ 32 / 2 ^ 66 * F := by
    have e : val th * 2 ^ ie + l - F = (val th + val fl - V) * 2 ^ ie + (l - val fl * 2 ^ ie) := by
      rw [← hVe]; ring
    have a : |(val th + val fl - V) * 2 ^ ie| ≤ 27 * (val th * 2 ^ ie) / 2 ^ 66 := by
      rw [abs_mul, abs_of_pos h2p]
      refine (mul_le_mul_of_nonneg_right hv h2p.le).trans (le_of_eq (by ring))
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [a, el', hF2, hP, hFpos]
  refine ⟨fh, fll, wEin_spec.1, wEin_spec.2, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hh, abs_of_pos hFpos]; exact hsum
  · rw [abs_of_pos hFpos, ← hld]
    have a := abs_le_of_sub el'
    linarith only [a, hfle, hF2, hP, hFpos]
  · rw [abs_of_pos hFpos]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hlo
  · rw [abs_of_pos hFpos]
    exact hhi.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-! ## The program -/

/-- The main range `lo ≤ |x| < lo + n` on the words, in the context `[ax, ux, x]`. -/
def rangeIR (lo n : BitVec 64) : Exp [.u64, .u64, .f64] .bool :=
  .ult (.isub (v# 0) (.word lo)) (.word n)

/-- The integer interval version `P` on `x`, from a context whose variable at `i` is `x`. -/
def intIR (name : String) (P : Exp [.f64] (.tup [.f64, .f64])) {Γ : List Ty} (x : Var Γ .f64) :
    Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) name .cold P (.tcons (.var x) .tnil)

/-- Two adjacent words. Near zero the lower one is one minus the sign bit (in
units of its encoding). At the far ends it is MAX or +0. -/
def outerIR {Γ : List Ty} (u a : Exp Γ .u64) : Exp Γ (.tup [.f64, .f64]) :=
  let sign := Exp.shr u 63
  let small := Exp.isub (.word 0x3ff0000000000000#64) sign
  let large := Exp.and (.isub sign (.word 1#64)) (.word 0x7fefffffffffffff#64)
  .let_ "low" (.ite (.ult a (.word 0x3c70000000000000#64)) small large)
    (.tcons (.ofBits64 (v# 0)) (.tcons (.ofBits64 (.iadd (v# 0) (.word 1#64))) .tnil))

/-- A single wrapping test includes both tails. Zeros and nonfinite inputs
still take the integer version. -/
def restIR (slow : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) :
    Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    (.ite (.ult (.isub (v# 0) (.word 0x40a0000000000000#64)) (.word 0xfbd0000000000000#64))
      (outerIR (v# 1) (v# 0)) slow) slow

private theorem one_bits : ExecFloat.Binary.toNatBits (d64 wOne64) = 0x3ff0000000000000 :=
  toNatBits_ofNatBits_lt _ (by norm_num [wOne64])

/-- The two neighbours of the target around one when its offset from one has sign word `e`. -/
private theorem endsF_one {e : BitVec 64} (h0 : e.toNat % 2 ^ 63 ≠ 0) :
    endsF (d64 wOne64) e = if e.toNat < 2 ^ 63 then
      (ExecFloat.Binary.ofNatBits 0x3ff0000000000000, ExecFloat.Binary.ofNatBits 0x3ff0000000000001)
    else (ExecFloat.Binary.ofNatBits 0x3fefffffffffffff, ExecFloat.Binary.ofNatBits 0x3ff0000000000000) := by
  have ha := and_mask e
  obtain ⟨-, h1, h2⟩ := steps e (e &&& 0x7fffffffffffffff#64) ha
  have hz : (e &&& 0x7fffffffffffffff#64) ≠ 0 := fun h => h0 (by rw [← ha, h]; rfl)
  unfold endsF
  rw [one_bits, ite_eq_left (by decide)]
  split_ifs with h
  · obtain ⟨a, b⟩ := h1 hz h
    rw [b, a]; rfl
  · obtain ⟨a, b⟩ := h2 hz h
    rw [b, a]; rfl

private theorem restIR_eval {slow : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])}
    {hi lo : BitVec 64} {main : Binary64 → Binary64 × BitVec 64}
    (hh : wTiny64.toNat ≤ hi.toNat ∧ hi.toNat ≤ 0x40a0000000000000)
    (hl : lo.toNat ≤ 0xc0a0000000000000) (x : Binary64) {S : Binary64 × Binary64}
    (he : S = e64InShellG hi lo main x)
    (hs : slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = (S.1, S.2, ())) :
    (restIR slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = (S.1, S.2, ()) := by
  simp only [restIR, Exp.evalP, env3, Env.get, decide_eq_true_eq]
  split
  · split
    · rename_i hf ho
      rw [he]
      simp only [outerIR, Exp.evalP, Env.get, decide_eq_true_eq, e64InShellG]
      set u := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      set a := u &&& 0x7fffffffffffffff#64
      rw [BitVec.toNat_sub] at hf ho
      have ha := and_mask u
      change a.toNat = u.toNat % 2 ^ 63 at ha
      have hn : a.toNat < (0x7ff0000000000000#64).toNat := by bv_omega
      rw [ite_eq_left hn]
      by_cases ht : a.toNat < wTiny64.toNat
      · rw [ite_eq_left (lt_of_lt_of_le ht hh.1), ite_eq_left ht, endsF_one (by bv_omega)]
        unfold wTiny64 at ht
        rw [ite_eq_left ht]
        by_cases hp : u.toNat < 2 ^ 63
        · rw [ite_eq_left hp, show u >>> 63 = 0#64 by bv_omega]
          rfl
        · rw [ite_eq_right hp, show u >>> 63 = 1#64 by bv_omega]
          rfl
      · unfold wTiny64 at ht
        have hb : 0x40a0000000000000 ≤ a.toNat := by bv_omega
        rw [ite_eq_right ht, ite_eq_right (not_lt_of_ge (hh.2.trans hb))]
        by_cases hp : u.toNat < (0x8000000000000000#64).toNat
        · rw [ite_eq_left hp, show u >>> 63 = 0#64 by bv_omega]
          rfl
        · rw [ite_eq_right hp, ite_eq_right (show ¬ u.toNat < lo.toNat by bv_omega),
            show u >>> 63 = 1#64 by bv_omega]
          rfl
    · exact hs
  · exact hs

/-- The interval version. -/
def inFnG (title : String) (kerIR : KerIR) (lo n : BitVec 64) (intName : String)
    (P : Exp [.f64] (.tup [.f64, .f64])) (name : String) : Fn1DI :=
  ⟨name, inShellIR title (rangeIR lo n) (hlIR kerIR) wEin
    (intIR intName P (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (restIR (intIR intName P (.succ (.succ .zero))))⟩

/-- **The interval version encloses in every mode** with the integer version as fallback. -/
theorem inFnG_encl (m : Mode) {title intName : String} {ker : Ker} {kerIR : KerIR}
    (hk : Computes ker kerIR) {lo n : BitVec 64} {P : Exp [.f64] (.tup [.f64, .f64])}
    (hP : P.noRnd = true) (name : String) (x : Binary64) {S : Binary64 × Binary64}
    (hS : P.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (S.1, S.2, ()))
    {hi cut : BitVec 64} {main : Binary64 → Binary64 × BitVec 64}
    (he : S = e64InShellG hi cut main x)
    (hh : wTiny64.toNat ≤ hi.toNat ∧ hi.toNat ≤ 0x40a0000000000000)
    (hl : cut.toNat ≤ 0xc0a0000000000000) :
    (inFnG title kerIR lo n intName P name).runM m x =
      if (rangeIR lo n).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true then
        endsDD m (ExecFloat.Binary.ofNatBits wEin) (hlM ker m x).1 (hlM ker m x).2 S
      else S := by
  have hint : ∀ {Γ : List Ty} (i : Var Γ .f64) (ρ : Env Γ), ρ.get i = x →
      (intIR intName P i).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = (S.1, S.2, ()) := by
    intro Γ i ρ h
    simp only [intIR, Exp.evalP, Env.pushT, h]
    exact hS
  have hn : ∀ {Γ : List Ty} (i : Var Γ .f64), (intIR intName P i).noRnd = true := fun i => by
    simp only [intIR, Exp.noRnd, Bool.and_true]
    exact hP
  have h := inShellIR_cases m (title := title) (c := rangeIR lo n) (hl := hlIR kerIR) (wE := wEin)
    (rest := restIR (intIR intName P (.succ (.succ .zero))))
    rfl (hn _) (by simp only [restIR, outerIR, Exp.noRnd, hn, Bool.and_true]) name x (hlIR_evalM hk m x) (S := S) fun d ub lb w =>
      hint (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) _ rfl
  refine h.trans ?_
  split
  · rfl
  · rw [restIR_eval hh hl x he (hint (.succ (.succ .zero)) _ rfl)]

/-- The words of the main range as values. -/
theorem rangeIR_iff {lo n : BitVec 64} (h : lo.toNat + n.toNat ≤ 2 ^ 63) (x : Binary64) :
    (rangeIR lo n).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true ↔
      lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + n.toNat := by
  simp only [rangeIR, env3, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [BitVec.toNat_sub, F64.word64_abs_toNat]
  omega

end Mathri.Exp2.NoFmaAlt
