/-
The fast path of `mathri_cosh_in` without FMA in the caller's rounding mode (`chTryFn`) is right in every mode
wherever its lower end is not NaN: `chTryIn`, its `Mathri.TryIn`. The paths are those of `chNfCR_spec`, ended
by `zEnds`.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.TryEnds
import Mathri.Sinh.F64.AnyMode.NoFma.CrEnd
import Mathri.Sinh.F64.IN.Big
import Mathri.Sinh.F64.AnyMode.NoFma.SinhSpec
import Mathri.Sinh.F64.AnyMode.CoshPath
import Mathri.Sinh.F64.IN.Tiny
import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.Real.Exp
import Mathri.Real.Sinh
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Mode
import Mathri.F64.ModeZiv
import Mathri.F64.Sign
import Mathri.F64.Word

public import Mathri.Sinh.F64.AnyMode.NoFma.CoshTryIn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open Mathri.Exp (acKerNf acKerNfIR acKerNfIR_evalM)
open Mathri.Expm1 (powW armK wNfInf endsW Scales nanB constP constPIR_evalM nanPIR_evalM endsWIR_evalM
  endsW_encl scales_pow scales_comp endsSF_zero encl_maxInf encl_maxNeg)

set_option exponentiation.threshold 2000

/-! ## `cosh` -/

private theorem chTryMidIR_evalM (m : Mode) (k k2 : Binary64 × Binary64 × BitVec 64)
    (na a x : Binary64) (ax : BitVec 64) :
    chTryMidIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons k2.2.2 (.cons k2.2.1 (.cons k2.1 (.cons na (.cons k.2.2 (.cons k.2.1 (.cons k.1
          (.cons a (.cons ax (.cons x .nil)))))))))) =
      let hl := chNfMidHL m k k2
      let z := zEnds m (d64 wNfE60) hl.1 hl.2 (powW (armK k.2.2))
      (z.1, z.2, ()) := by
  unfold chTryMidIR
  simp only [Exp.evalM, Env.get, nfZEndsIR_evalM]
  rfl

/-- The model of `chTryFn`. -/
noncomputable def chTryF (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask
  if ax.toNat < wTryTiny.toNat then endsSF (ExecFloat.Binary.ofNatBits wNfOne) ax
  else if ax.toNat < wTryMax.toNat then
    let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
    if ax.toNat < wNfZCosh.toNat then
      zEnds m (d64 wNfE60) (d64 wOneC) (chNfSmallL m a) (d64 wNfTwo)
    else
      let k := acKerNf m a
      if (d64 wT22 : Binary64) < a then zEnds m (d64 wNfE60) k.1 k.2.1 (powW (armK k.2.2))
      else
        let hl := chNfMidHL m k (acKerNf m (-a))
        zEnds m (d64 wNfE60) hl.1 hl.2 (powW (armK k.2.2))
  else if (ax - wTryOvf).toNat < (wNfInf - wTryOvf).toNat then
    constP 0x7fefffffffffffff 0x7ff0000000000000
  else (nanB, nanB)

private theorem chTryFn_runM (m : Mode) (x : Binary64) : chTryFn.runM m x = chTryF m x := by
  unfold chTryFn chTryF Fn1DI.runM chTryIR
  dsimp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  simp only [Env.get, acKerNfIR_evalM, nfZEndsIR_evalM,
    chTryMidIR_evalM, decide_eq_true_eq,
    Exp.evalM_of_noRnd m _ _ (show (endsSIR (Γ := [.u64, .f64])).noRnd = true from rfl),
    endsSIR_eval,
    constPIR_evalM m _ _ _ _ (by norm_num : (0x7fefffffffffffff : ℕ) < 2 ^ 64)
      (by norm_num : (0x7ff0000000000000 : ℕ) < 2 ^ 64), nanPIR_evalM]
  split_ifs <;> rfl

private theorem ch_run (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 26 ≤ |val x|)
    (h1 : |val x| < 690)
    (c1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000)
    (c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4085900000000000) :
    Right (chTryFn.runM m x) (Real.cosh (val x)) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    simp only [wAbsMask]; exact word64_abs_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have fa := abs_fin hx
  have va := val_abs hx
  have hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f50000000000000 ↔ |val x| < 1 / 2 ^ 10 := by
    have t := Mathri.Expm1.abs_cmp hx (c := 0x3f50000000000000) (T := 1 / 2 ^ 10) (by norm_num)
      (by unfold wordAbs; norm_num)
    exact ⟨t.1, fun h => not_le.1 fun c => not_le.2 h (t.2 (not_lt.2 c))⟩
  have hc : Real.cosh (val x) = Real.cosh (val (ExecFloat.Binary.abs x)) := by
    rw [va, Real.cosh_abs]
  rw [chTryFn_runM]
  unfold chTryF
  dsimp only
  rw [hw, haeq, show wTryTiny.toNat = 0x3e50000000000000 from rfl,
    show wTryMax.toNat = 0x4085900000000000 from rfl,
    show wNfZCosh.toNat = 0x3f50000000000000 from rfl, ite_eq_right c1, ite_eq_left c2, hc]
  split_ifs with c3 c4
  all_goals dsimp only [Right]
  · exact chSmall_cr m (zEnds_rule m) fa
      (va ▸ (le_trans (by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1 / 2 ^ 26) h0)) (va ▸ (hs.1 c3).le)
  · obtain ⟨f22, v22⟩ := t22_spec'
    have a22 := (lt_iff f22 fa).1 c4
    rw [v22] at a22
    have b := big_cr (m := m) (zEnds_rule m) fa a22 (va ▸ h1) (s := 1) (by norm_num)
      (h := (acKerNf m (ExecFloat.Binary.abs x)).1)
      (l := (acKerNf m (ExecFloat.Binary.abs x)).2.1) (by rw [ite_eq_left rfl])
      (by rw [ite_eq_left rfl])
      (chaKerNf m fa (by rw [va, abs_abs]; exact h1.trans (by norm_num))).choose_spec.2.1
      (chaKerNf m fa (by rw [va, abs_abs]; exact h1.trans (by norm_num))).choose_spec.2.2.1
      (s' := 1) (by norm_num)
    rw [one_mul, one_mul, ← Real.cosh_eq] at b
    exact b
  · obtain ⟨f22, v22⟩ := t22_spec'
    have a22 := (lt_iff f22 fa).not.1 c4
    rw [v22, not_lt] at a22
    have g : 1 / 2 ^ 10 ≤ |val x| := not_lt.1 fun c => c3 (hs.2 c)
    exact chMid_cr m (zEnds_rule m) fa (va ▸ g) a22

theorem chTryFn_spec (m : Mode) (x : Binary64)
    (hn : ¬ ExecFloat.Binary.isNaN (chTryFn.runM m x).1 = true) :
    Fin64 x ∧ EnclX (chTryFn.runM m x).1 (chTryFn.runM m x).2 (Real.cosh (val x)) := by
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    simp only [wAbsMask]; exact word64_abs_toNat x
  have hw := toNatBits_lt64 x
  have fin : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 → Fin64 x :=
    fin_of_magword
  have cmp (hx : Fin64 x) {c : Nat} {T : ℝ} (hc : 2 ^ 52 ≤ c) (hT : wordAbs c = T) :
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < c ↔ |val x| < T := by
    have t := Mathri.Expm1.abs_cmp hx hc hT
    exact ⟨t.1, fun h => not_le.1 fun c => not_le.2 h (t.2 (not_lt.2 c))⟩
  by_cases c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
  · have hx := fin (lt_trans c1 (by norm_num))
    have h26 : |val x| < 1 / 2 ^ 26 :=
      (cmp hx (c := 0x3e50000000000000) (by norm_num) (by unfold wordAbs; norm_num)).1 c1
    have run : chTryFn.runM m x = endsSF (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) := by
      rw [chTryFn_runM]
      unfold chTryF
      dsimp only
      rw [hax, show wTryTiny.toNat = 0x3e50000000000000 from rfl, ite_eq_left c1,
        show wNfOne = 0x3ff0000000000000 from rfl,
        show wAbsMask = 0x7fffffffffffffff#64 from rfl]
    rw [run]
    exact ⟨hx, cosh_tiny_encl hx h26⟩
  by_cases c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4085900000000000
  · have hx := fin (lt_trans c2 (by norm_num))
    have h26 : 1 / 2 ^ 26 ≤ |val x| := not_lt.1 fun c =>
      c1 ((cmp hx (c := 0x3e50000000000000) (by norm_num) (by unfold wordAbs; norm_num)).2 c)
    have h690 : |val x| < 690 :=
      (cmp hx (c := 0x4085900000000000) (by norm_num) (by unfold wordAbs; norm_num)).1 c2
    exact ⟨hx, ch_run m hx h26 h690 c1 c2 hn⟩
  have run : chTryFn.runM m x =
      if (2 ^ 64 - 0x4086380000000000 + ExecFloat.Binary.toNatBits x % 2 ^ 63) % 2 ^ 64 <
          0x7ff0000000000000 - 0x4086380000000000 then
        constP 0x7fefffffffffffff 0x7ff0000000000000
      else (nanB, nanB) := by
    rw [chTryFn_runM]
    unfold chTryF
    dsimp only
    rw [hax, BitVec.toNat_sub, hax, show wTryTiny.toNat = 0x3e50000000000000 from rfl,
      show wTryMax.toNat = 0x4085900000000000 from rfl,
      show wTryOvf.toNat = 0x4086380000000000 from rfl,
      show (wNfInf - wTryOvf).toNat = 0x7ff0000000000000 - 0x4086380000000000 from rfl,
      ite_eq_right c1, ite_eq_right c2]
  rw [run] at hn ⊢
  by_cases c3 : (2 ^ 64 - 0x4086380000000000 + ExecFloat.Binary.toNatBits x % 2 ^ 63) % 2 ^ 64 <
      0x7ff0000000000000 - 0x4086380000000000
  swap
  · rw [ite_eq_right c3] at hn
    exact absurd (by decide +kernel : ExecFloat.Binary.isNaN nanB = true) hn
  rw [ite_eq_left c3]
  have hx : Fin64 x := fin (by omega)
  have a : 711 ≤ |val x| := not_lt.1 fun c => by
    have := (cmp hx (c := 0x4086380000000000) (T := 711) (by norm_num)
      (by unfold wordAbs; norm_num)).2 c
    omega
  exact ⟨hx, encl_maxInf (cosh_ovf a)⟩

def chTryIn : Mathri.TryIn where
  F := coshIn
  onRun := CoshSpec64In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn1DI.runM_nearest f
    change CoshSpec64In f.run ↔ CoshSpec64In (f.runM .nearest)
    rw [e]
  fn := chTryFn
  anyMode m f hf := by
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have key (x : Binary64) (hx : ¬ Fin64 x) : (coshIn.progs.orElse
        (coshIn.progs.runM m chTryFn) f) x = f x := by
      refine ite_eq_left ?_
      by_contra c
      exact hx (chTryFn_spec m x c).1
    refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
    · change EnclX (ite _ (f x) (chTryFn.runM m x)).1 (ite _ (f x) (chTryFn.runM m x)).2 _
      split_ifs with c
      · exact h1 x hx
      · exact (chTryFn_spec m x c).2
    · rw [key _ (by decide +kernel)]; exact h2
    · rw [key _ (by decide +kernel)]; exact h3
    · rw [key x (nan_not_fin hx)]; exact h4 x hx
  theorem_ := "Mathri.Sinh.chTryIn"

end Mathri.Sinh
