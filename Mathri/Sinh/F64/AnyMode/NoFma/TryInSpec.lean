/-
The fast path of `mathri_sinh_in` without FMA in the caller's rounding mode (`shaTryFn`) is right in every mode
wherever its lower end is not NaN: `shaTryIn`, its `Mathri.TryIn`. The paths are those of `shaNfCR_spec`, ended
by `zEnds`.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.TryEnds
public import Mathri.Sinh.F64.AnyMode.NoFma.TryIn
import Mathri.Sinh.F64.AnyMode.NoFma.CrEnd
import Mathri.Sinh.F64.IN.Big
import Mathri.Sinh.F64.AnyMode.NoFma.PolySpec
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


@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open Mathri.Exp (acKerNf acKerNfIR acKerNfIR_evalM)
open Mathri.Expm1 (powW armK wNfInf endsW Scales nanB constP constPIR_evalM nanPIR_evalM endsWIR_evalM
  endsW_encl scales_pow scales_comp endsSF_zero encl_maxInf encl_maxNeg)

set_option exponentiation.threshold 2000

/-! ## `sinh` -/

private theorem w_dec {w : Nat} {q : ℚ} {r : ℝ} (h : decodes w q = true) (e : (q : ℝ) = r) :
    Fin64 (d64 w) ∧ val (d64 w) = r := by
  obtain ⟨f, v⟩ := of_decodes (w := w) (q := q) h
  exact ⟨f, v.trans e⟩

private theorem shaTryMidIR_evalM (m : Mode) (k k2 : Binary64 × Binary64 × BitVec 64)
    (na a x : Binary64) (ax ux : BitVec 64) :
    shaTryMidIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons k2.2.2 (.cons k2.2.1 (.cons k2.1 (.cons na (.cons k.2.2 (.cons k.2.1 (.cons k.1
          (.cons a (.cons ax (.cons ux (.cons x .nil))))))))))) =
      let hl := shaNfMidHL m k k2
      (hl.1, hl.2, d64 (shaNfW ax), powW (armK k.2.2), ()) := by
  have w : (if ax.toNat < wNfZ34.toNat then (ExecFloat.Binary.ofNatBits wNfE52 : Binary64)
      else if ax.toNat < wNfZOne.toNat then ExecFloat.Binary.ofNatBits wNfE38
      else ExecFloat.Binary.ofNatBits wNfE60) = d64 (shaNfW ax) := by
    unfold shaNfW d64
    split_ifs <;> rfl
  unfold shaTryMidIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, w]
  rfl

/-- The paths of `sinh` from `2^-26` to `690`. -/
private theorem sha_run (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 26 ≤ |val x|)
    (h1 : |val x| < 690)
    (c1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000)
    (c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4085900000000000) :
    Right (shaTryFn.runM m x) (Real.sinh (val x)) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    simp only [wAbsMask]; exact word64_abs_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have fa := abs_fin hx
  have va := val_abs hx
  have cmp {c : Nat} {T : ℝ} (hc : 2 ^ 52 ≤ c) (hT : wordAbs c = T) :
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < c ↔ |val x| < T := by
    have t := Mathri.Expm1.abs_cmp hx hc hT
    exact ⟨t.1, fun h => not_le.1 fun c => not_le.2 h (t.2 (not_lt.2 c))⟩
  have h38 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fd8000000000000 ↔ |val x| < 3 / 8 :=
    cmp (by norm_num) (by unfold wordAbs; norm_num)
  have hh : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fe0000000000000 ↔ |val x| < 1 / 2 :=
    cmp (by norm_num) (by unfold wordAbs; norm_num)
  have h34 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fe8000000000000 ↔ |val x| < 3 / 4 :=
    cmp (by norm_num) (by unfold wordAbs; norm_num)
  have h11 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 ↔ |val x| < 1 :=
    cmp (by norm_num) (by unfold wordAbs; norm_num)
  -- the sign
  obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := word64_toNat x
  obtain ⟨σ, hσ, hsg, hv⟩ : ∃ σ : ℝ, |σ| = 1 ∧
      (∀ y : Binary64, Fin64 y →
        Fin64 (nfSgn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) y) ∧
        val (nfSgn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) y) = σ * val y) ∧
      Real.sinh (val x) = σ * Real.sinh (val (ExecFloat.Binary.abs x)) := by
    unfold nfSgn
    rw [hux, show wSignB.toNat = 2 ^ 63 from rfl, va]
    by_cases c : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · refine ⟨1, by norm_num, fun y fy => ?_, ?_⟩
      · rw [ite_eq_left c, one_mul]; exact ⟨fy, rfl⟩
      · rw [abs_of_nonneg (s0 c), one_mul]
    · refine ⟨-1, by norm_num, fun y fy => ?_, ?_⟩
      · rw [ite_eq_right c, neg_one_mul]; exact ⟨neg_fin fy, val_neg fy⟩
      · rw [abs_of_nonpos (s1 (not_lt.1 c)), Real.sinh_neg]; ring
  have sgn (y : Binary64) :
      (if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wSignB.toNat) = true
        then y else -y) = nfSgn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) y := by
    unfold nfSgn
    by_cases c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wSignB.toNat
    · rw [decide_eq_true c, ite_eq_left rfl, ite_eq_left c]
    · rw [decide_eq_false c, ite_eq_right Bool.false_ne_true, ite_eq_right c]
  unfold shaTryFn Fn1DI.runM shaTryIR
  dsimp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  simp only [Exp.evalM, Env.get, acKerNfIR_evalM, nfSgnEndsIR_evalM,
    sgn, shaTryMidIR_evalM, shaPolyIR_evalM]
  simp only [decide_eq_true_eq]
  rw [hw, haeq, show wTryTiny.toNat = 0x3e50000000000000 from rfl,
    show wTryMax.toNat = 0x4085900000000000 from rfl,
    show wNfZHalf.toNat = 0x3fe0000000000000 from rfl, ite_eq_right c1, ite_eq_left c2]
  have w : (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < wNfZ38.toNat then (ExecFloat.Binary.ofNatBits wNfE60 : Binary64)
      else ExecFloat.Binary.ofNatBits wNfE59) =
      d64 (shaPolyW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask)) := by
    unfold shaPolyW d64
    rw [hw]
    split_ifs <;> rfl
  rw [w]
  split_ifs with c3 c4
  all_goals dsimp only [Right]
  · have g := shPoly_cr m (zEnds_rule m) fa (va ▸ h0) (va ▸ (hh.1 c3).le) hσ hsg
      (w := shaPolyW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask)) (by
        unfold shaPolyW
        rw [hw, show wNfZ38.toNat = 0x3fd8000000000000 from rfl]
        split_ifs with c5
        · exact .inl ⟨rfl, va ▸ (h38.1 c5).le⟩
        · exact .inr rfl)
    rw [← hv] at g
    exact g
  · obtain ⟨f22, v22⟩ := t22_spec'
    have a22 := (lt_iff f22 fa).1 c4
    rw [v22] at a22
    have k := chaKerNf m fa (by rw [va, abs_abs]; exact h1.trans (by norm_num))
    obtain ⟨f1, v1⟩ := hsg _ k.choose_spec.2.1
    obtain ⟨f2, v2⟩ := hsg _ k.choose_spec.2.2.1
    have pick (y : Binary64) (fy : Fin64 y) :
        val (nfSgn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) y) =
          if σ = 1 then val y else -val y := by
      rw [(hsg y fy).2]
      rcases (abs_eq zero_le_one).1 hσ with e | e
      · rw [ite_eq_left e, e, one_mul]
      · rw [ite_eq_right (by rw [e]; norm_num), e, neg_one_mul]
    have b := big_cr (m := m) (zEnds_rule m) fa a22 (va ▸ h1) (s := σ) hσ
      (pick _ k.choose_spec.2.1) (pick _ k.choose_spec.2.2.1) f1 f2 (s' := -1) (by norm_num)
    rw [neg_one_mul, ← sub_eq_add_neg, ← Real.sinh_eq, ← hv] at b
    exact b
  · obtain ⟨f22, v22⟩ := t22_spec'
    have a22 := (lt_iff f22 fa).not.1 c4
    rw [v22, not_lt] at a22
    have g : 1 / 2 ≤ |val x| := not_lt.1 fun c => c3 (hh.2 c)
    have wd := sinh_width (va ▸ g) (w := shaNfW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      wAbsMask)) (ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask) rfl
      (by rw [hw, va]; exact h34) (by rw [hw, va]; exact h11)
    have b := shMid_cr m (zEnds_rule m) fa (va ▸ le_trans (by norm_num) g) a22 hσ hsg wd
    rw [← hv] at b
    exact b

theorem shaTryFn_spec (m : Mode) (x : Binary64)
    (hn : ¬ ExecFloat.Binary.isNaN (shaTryFn.runM m x).1 = true) :
    Fin64 x ∧ EnclX (shaTryFn.runM m x).1 (shaTryFn.runM m x).2 (Real.sinh (val x)) ∧
      (val x = 0 → shaTryFn.runM m x = (x, x)) := by
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    simp only [wAbsMask]; exact word64_abs_toNat x
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := word64_toNat x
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
    have run : shaTryFn.runM m x = endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) := by
      unfold shaTryFn Fn1DI.runM shaTryIR
      dsimp only [Exp.evalM, Env.get]
      simp only [Env.get, decide_eq_true_eq]
      rw [hax, show wTryTiny.toNat = 0x3e50000000000000 from rfl, ite_eq_left c1]
      simp only [Exp.evalM_of_noRnd m _ _ (show (endsSIR (Γ := [.u64, .u64, .f64])).noRnd =
        true from rfl), endsSIR_eval]
    rw [run]
    refine ⟨hx, sinh_tiny_encl hx h26, fun h => ?_⟩
    exact endsSF_zero x (mag_zero hx h)
  by_cases c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4085900000000000
  · have hx := fin (lt_trans c2 (by norm_num))
    have h26 : 1 / 2 ^ 26 ≤ |val x| := not_lt.1 fun c =>
      c1 ((cmp hx (c := 0x3e50000000000000) (by norm_num) (by unfold wordAbs; norm_num)).2 c)
    have h690 : |val x| < 690 :=
      (cmp hx (c := 0x4085900000000000) (by norm_num) (by unfold wordAbs; norm_num)).1 c2
    refine ⟨hx, sha_run m hx h26 h690 c1 c2 hn, fun h => ?_⟩
    rw [h, abs_zero] at h26
    exact absurd h26 (by norm_num)
  have run : shaTryFn.runM m x =
      if (2 ^ 64 - 0x4086380000000000 + ExecFloat.Binary.toNatBits x % 2 ^ 63) % 2 ^ 64 <
          0x7ff0000000000000 - 0x4086380000000000 then
        if ExecFloat.Binary.toNatBits x < 2 ^ 63 then
          constP 0x7fefffffffffffff 0x7ff0000000000000
        else constP 0xfff0000000000000 0xffefffffffffffff
      else (nanB, nanB) := by
    unfold shaTryFn Fn1DI.runM shaTryIR
    dsimp only [Exp.evalM, Env.get]
    simp only [Env.get, decide_eq_true_eq]
    rw [hax, hux, BitVec.toNat_sub, hax, show wTryTiny.toNat = 0x3e50000000000000 from rfl,
      show wTryMax.toNat = 0x4085900000000000 from rfl,
      show wTryOvf.toNat = 0x4086380000000000 from rfl,
      show (wNfInf - wTryOvf).toNat = 0x7ff0000000000000 - 0x4086380000000000 from rfl,
      show wSignB.toNat = 2 ^ 63 from rfl, ite_eq_right c1, ite_eq_right c2]
    split_ifs <;>
      simp only [constPIR_evalM m _ _ _ _ (by norm_num : (0x7fefffffffffffff : ℕ) < 2 ^ 64)
        (by norm_num : (0x7ff0000000000000 : ℕ) < 2 ^ 64),
        constPIR_evalM m _ _ _ _ (by norm_num : (0xfff0000000000000 : ℕ) < 2 ^ 64)
        (by norm_num : (0xffefffffffffffff : ℕ) < 2 ^ 64), nanPIR_evalM]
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
  have big := sinh_ovf a
  obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
  refine ⟨hx, ?_, fun h => ?_⟩
  swap
  · rw [h, abs_zero] at a
    exact absurd a (by norm_num)
  split_ifs with c4
  · rw [abs_of_nonneg (s0 c4)] at a big
    exact encl_maxInf big
  · have neg := s1 (not_lt.1 c4)
    rw [abs_of_nonpos neg, Real.sinh_neg] at big
    exact encl_maxNeg (le_neg_of_le_neg big)

def shaTryIn : Mathri.TryIn where
  F := sinhIn
  onRun := SinhSpec64In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn1DI.runM_nearest f
    change SinhSpec64In f.run ↔ SinhSpec64In (f.runM .nearest)
    rw [e]
  fn := shaTryFn
  anyMode m f hf := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf
    have key (x : Binary64) (hx : ¬ Fin64 x) : (sinhIn.progs.orElse
        (sinhIn.progs.runM m shaTryFn) f) x = f x := by
      refine ite_eq_left ?_
      by_contra c
      exact hx (shaTryFn_spec m x c).1
    refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
    · change EnclX (ite _ (f x) (shaTryFn.runM m x)).1 (ite _ (f x) (shaTryFn.runM m x)).2 _
      split_ifs with c
      · exact h1 x hx
      · exact (shaTryFn_spec m x c).2.1
    · rw [key _ (by decide +kernel)]; exact h2
    · rw [key _ (by decide +kernel)]; exact h3
    · rw [key x (nan_not_fin hx)]; exact h4 x hx
    · change ite _ (f x) (shaTryFn.runM m x) = (x, x)
      split_ifs with c
      · exact h5 x hx h0
      · exact (shaTryFn_spec m x c).2.2 h0
  theorem_ := "Mathri.Sinh.shaTryIn"

end Mathri.Sinh
