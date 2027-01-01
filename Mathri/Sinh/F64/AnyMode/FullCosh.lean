/-
`cosh` of the directed modes on every input (`Mathri.Sinh.coshFull`), from any program that is faithful
between the trivial results.
-/
module

public import Mathri.Sinh.F64.AnyMode.Full
import Mathri.Sinh.F64.AnyMode.NoFma.Inst
import Mathri.Sinh.F64.AnyMode.NoFma.SinhSpec
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Sinh.F64.TanhSpec
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Real.Sinh
import Mathri.Real.Tanh
import Mathri.Sinh.F64.IN.Tiny

@[expose] public section

namespace Mathri.Sinh

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## `cosh` -/

/-- A program faithful to `cosh` in the directed modes on `2^-26 ≤ |x| < H`, by the words. -/
def CoshNear (H : ℕ) (g : Fn1D) : Prop :=
  ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x → wSinhTinyQ ≤ aw x → aw x < H →
    Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x))

/-- The rest of `cosh`: the program without FMA, and `|x|` for `±∞` and NaN. -/
def coshFar : Fn1D :=
  orFn (chNfFn Mathri.Exp2.F64.AnyMode.Data.T512 "cosh_any_far") (.ofBits64 axE) "cosh_any_far"

/-- `cosh` in the directed modes, `near` below the word `H`. -/
def coshFull (H : ℕ) (near : Fn1D) (name : String) : Fn1D :=
  fullFn wSinhTinyQ H wOvfQ coshValD near coshFar "cosh_any_far" name

private theorem one_val : Fin64 (ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 : BitVec 64).toNat : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 : BitVec 64).toNat : Binary64) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [show (0x3ff0000000000000#64 : BitVec 64).toNat = 0x3ff0000000000000 from rfl, v]; norm_num⟩

private theorem cosh_one_near {t : ℝ} (h : |t| < 1 / 2 ^ 26) : |1 - Real.cosh t| ≤ ulp (Real.cosh t) := by
  have h1 : |t| ≤ 1 := h.le.trans (by norm_num)
  have hc0 := Real.one_le_cosh t
  have ea := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2
  have eb := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -t) (by rwa [abs_neg]))).2
  have ht2 : t ^ 2 ≤ 1 / 2 ^ 52 := by
    have := pow_le_pow_left₀ (abs_nonneg t) h.le 2
    rw [sq_abs] at this
    exact this.trans (by norm_num)
  have hn : (-t) ^ 2 = t ^ 2 := by ring
  have hu := ulp_ge_pow (v := Real.cosh t) (E := 0) (by
    rw [zpow_zero, abs_of_nonneg (zero_le_one.trans hc0)]; exact hc0)
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
  rw [abs_sub_comm, abs_of_nonneg (by linarith only [hc0])]
  refine le_trans ?_ hu
  rw [hn] at eb
  rw [Real.cosh_eq]
  linarith only [ea, eb, ht2]

/-- **`cosh` in the directed modes on every input**: faithful, with its ends. -/
theorem coshFull_spec {H : ℕ} {near : Fn1D} (name : String) (hH : wSinhTinyQ < H ∧ H ≤ 0x4085e00000000000)
    (hn : CoshNear H near) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    CoshSpec64 ((coshFull H near name).runM m) 0 := by
  obtain ⟨hH0, hH1⟩ := hH
  have nf := fun (x : Binary64) (hx : Fin64 x) =>
    Mathri.Sinh.F64.AnyMode.NoFma.Inst.chNfAll_spec Mathri.Exp2.F64.AnyMode.Data.tab512OK hm hx
  have hlt : ∀ {x : Binary64}, Fin64 x → aw x < H → Real.cosh (val x) < 2 ^ 1024 := by
    intro x hx b
    have h700 : |val x| < 700 := by
      have := (word_cmp hx (c := 0x4085e00000000000) (by norm_num)).1 (lt_of_lt_of_le b hH1)
      rwa [show wordAbs 0x4085e00000000000 = 700 by unfold wordAbs; norm_num] at this
    have h1 : Real.cosh (val x) ≤ Real.exp |val x| := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have := Real.exp_le_exp.2 (show -|val x| ≤ |val x| by linarith only [abs_nonneg (val x)])
      linarith only [this]
    have h2 : Real.exp |val x| < Real.exp (1024 * Real.log 2) := Real.exp_lt_exp.2 (by
      have := Real.log_two_gt_d9; norm_num at this; linarith only [this, h700])
    have h3 : Real.exp (1024 * Real.log 2) = 2 ^ 1024 := by
      rw [← Real.log_rpow (by norm_num), Real.exp_log (by positivity)]; norm_num
    linarith only [h1, h2, h3]
  have key : ∀ x : Binary64,
      (Fin64 x → (Real.cosh (val x) < 2 ^ 1024 ∧ Fin64 ((coshFull H near name).runM m x) ∧
          |val ((coshFull H near name).runM m x) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x))) ∨
        (coshFull H near name).runM m x = chNfAll Mathri.Exp2.F64.AnyMode.Data.T512 m x) ∧
      (¬ Fin64 x → (coshFull H near name).runM m x = ExecFloat.Binary.ofNatBits (aw x)) := by
    intro x
    have h := fullFn_cases (val := coshValD) (near := near) (far := coshFar) (farName := "cosh_any_far")
      (name := name) (S := wSinhTinyQ) (H := H) (B := wOvfQ) (by decide) hH0 (by omega) (by decide) (by decide) m x
    change _ ∨ _ ∨ _ ∧ (coshFull H near name).runM m x = _ at h
    rcases h with ⟨a, b, e⟩ | ⟨hx, h, e⟩ | ⟨-, e⟩
    · have hx : Fin64 x := fin_of_aw (by omega)
      refine ⟨fun _ => .inl ⟨hlt hx b, ?_⟩, fun h => absurd hx h⟩
      change (coshFull H near name).runM m x = _ at e
      rw [e]; exact hn m hm x hx a b
    · refine ⟨fun _ => ?_, fun h => absurd hx h⟩
      change (coshFull H near name).runM m x = _ at e
      have hs := smallE_iff m (fun w => ExecFloat.Binary.ofNatBits w) x (S := wSinhTinyQ) (by decide)
      by_cases ht : aw x < wSinhTinyQ
      · left
        have e1 : (coshFull H near name).runM m x =
            ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 : BitVec 64).toNat :=
          e.trans (congrArg (fun b : BitVec 64 => (ExecFloat.Binary.ofNatBits b.toNat : Binary64))
            (ite_eq_left (hs.2 ht)))
        have hv := (word_cmp hx (c := wSinhTinyQ) (by decide)).1 ht
        rw [show wordAbs wSinhTinyQ = 1 / 2 ^ 26 by unfold wordAbs wSinhTinyQ; norm_num] at hv
        refine ⟨hlt hx (ht.trans hH0), ?_⟩
        rw [e1, one_val.2]
        exact ⟨one_val.1, cosh_one_near hv⟩
      · right
        have hb : wOvfQ ≤ aw x := h.resolve_left ht
        have e1 : (coshFull H near name).runM m x =
            ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64 : BitVec 64).toNat :=
          e.trans (congrArg (fun b : BitVec 64 => (ExecFloat.Binary.ofNatBits b.toNat : Binary64))
            (ite_eq_right (mt hs.1 ht)))
        rw [e1, w_inf]
        unfold wOvfQ at hb
        have hl : aw x < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
        have hc : chNfAbs x = ExecFloat.Binary.ofNatBits (aw x) := by
          unfold chNfAbs; rw [word64_abs_toNat]
        have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (ExecFloat.Binary.ofNatBits (aw x) : Binary64))).toNat = aw x := by
          rw [word64_toNat, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by
            change _ < 2 ^ 64; omega)]
        unfold chNfAll shNfHuge
        dsimp only
        rw [hc, hw, show wChTiny.toNat = 0x3e50000000000000 from rfl, show wNfTopH.toNat = 0x408633ce8fb9f87d from rfl,
          show Mathri.Exp.wExpAny.toNat = 0x4085900000000000 from rfl,
          ite_eq_right (by omega : ¬ aw x < 0x3e50000000000000),
          ite_eq_right (by omega : ¬ aw x < 0x4085900000000000),
          ite_eq_left (by omega : 0x408633ce8fb9f87d < aw x)]
        exact (Mathri.Expm1.emNfOvf_eq m).symm
    · change (coshFull H near name).runM m x = _ at e
      refine ⟨fun hx => .inr ?_, fun hx => ?_⟩
      · rw [e]; unfold coshFar; rw [orFn_fin _ _ _ m hx, chNfFn_runM]
      · rw [e]; unfold coshFar; rw [orFn_not _ _ _ m hx]
        exact congrArg (fun n : ℕ => (ExecFloat.Binary.ofNatBits n : Binary64)) (axE_toNat m _ x)
  refine ⟨fun x hx hs => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [one_ulp]
    rcases (key x).1 hx with h | e
    · exact h.2
    · rw [e]; exact (nf x hx).1 hs
  · rcases (key x).1 hx with h' | e
    · exact absurd h'.1 (not_lt.2 h)
    · rw [e]; exact (nf x hx).2 h
  · rw [(key x).2 (nan_not_fin hx)]
    by_contra hc
    have h := sp64_nan_word hx
    have h' := word_not_nan (Bool.eq_false_iff.2 hc)
    have hl : aw x < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
    rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)] at h'
    unfold aw at h' hl
    omega
  · rw [(key inf64).2 (by decide)]; decide +kernel
  · rw [(key ninf64).2 (by decide)]; decide +kernel

end Mathri.Sinh
