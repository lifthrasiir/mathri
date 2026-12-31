/-
`mathri_tanhf_cr` on a table of polynomials (docs/exptab.md) is correctly rounded in every rounding mode,
in front of a program that is:

    2^-5 ≤ |x| < 8:        rnd of the row's polynomial      `Mathri.Sinh.Tanh.cellF`
    2^-12 ≤ |x| < 2^-5:    rnd of an odd polynomial         `Mathri.Sinh.Tanh.smallF`
    otherwise:             the program `slow`

There is no division. The axiom `Mathri.TMD.tanhf_cell` (margin `2^-48·tanh x`) decides the positive inputs
that it does not list, and the negative ones by symmetry (`Mathri.Sinh.Tab.symCell`); the listed inputs, of
both signs, are evaluated in each mode.
-/
module

public import Mathri.Exp2.F32.CR.FastM
public import Mathri.Sinh.F32.CR.TanhKer
public import Mathri.Sinh.F32.CR.TanhRow
public import Mathri.Sinh.F32.CR.Sym
public import Mathri.Sinh.F32.CR.CellPoly.Spec
import Mathri.Sinh.F32.CR.TanhCell
import Mathri.Sinh.F32.CR.TanhSmall
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Sinh.Tanh

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Sinh.Tab
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The two fast paths: `2^-5 ≤ |x| < 8`, `2^-12 ≤ |x| < 2^-5`. -/
def range : Range := ⟨0x3d000000, 0x41000000, 0⟩
def rangeS : Range := ⟨0x39800000, 0x3d000000, 0⟩

/-- The checks of the table and of the listed inputs of the two fast paths. -/
structure TanhOK (T : List (BitVec 64)) (near : List (ℕ × ℕ)) (hard hardS : List (ℕ × List ℕ)) :
    Prop where
  len : T.length = 1024
  rows : ∀ n < 128, rowAt T n
  keys : (near.all fun p => p.1 < 2 ^ 31) = true
  cells : HardOK range true (cellF T) (symNear near) hard
  small : HardOK rangeS true smallF (symNear near) hardS

/-- The MathriIR program. -/
def tanhFn (T : List (BitVec 64)) (slow : Fn1) (name : String) : Fn1 :=
  fast2Fn range (cellIR T) rangeS smallIR slow name

private theorem tanhFn_runM (T : List (BitVec 64)) (slow : Fn1) (name : String) (m : Mode)
    (x : Binary32) : (tanhFn T slow name).runM m x =
      fastF range (cellF T m) (fastF rangeS (smallF m) (slow.runM m) m) m x :=
  fast2Fn_runM m range rangeS (cellIR_evalM T m) (smallIR_evalM m) slow name x

private theorem range_mem {R : Range} {w : ℕ} (h : R.has w = true) :
    R.lo ≤ w % 2 ^ 31 ∧ w % 2 ^ 31 < R.hi := by
  unfold Range.has at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem range_ok : range.ok := by unfold Range.ok range; norm_num
private theorem rangeS_ok : rangeS.ok := by unfold Range.ok rangeS; norm_num

private theorem tanh_pos {x : ℝ} (h : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 h) (Real.cosh_pos _)

private theorem tanh_neg_iff {x : ℝ} : Real.tanh x < 0 ↔ x < 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_neg_iff]
  have h := Real.cosh_pos x
  constructor
  · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
    · exact absurd h2 (not_lt.2 h.le)
    · exact Real.sinh_neg_iff.1 h1
  · exact fun h1 => .inr ⟨Real.sinh_neg_iff.2 h1, h⟩

private theorem tanh_ne {x : ℝ} (h : x ≠ 0) : Real.tanh x ≠ 0 := by
  rcases h.lt_or_gt with h | h
  · exact (tanh_neg_iff.2 h).ne
  · exact (tanh_pos h).ne'

private theorem tanh_abs (x : ℝ) : |Real.tanh x| = Real.tanh |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (not_lt.1 fun h' => absurd (tanh_neg_iff.1 h') (not_lt.2 h))]
  · rw [abs_of_neg h, abs_of_neg (tanh_neg_iff.2 h), Real.tanh_neg]

private theorem tanh_le (x : ℝ) : |Real.tanh x| ≤ 2 ^ (127 : ℤ) :=
  (Real.abs_tanh_lt_one x).le.trans (by norm_num)

/-- **Every nonzero input rounds correctly** if it does in `slow`. -/
private theorem tanh_round {T : List (BitVec 64)} {near : List (ℕ × ℕ)}
    {hard hardS : List (ℕ × List ℕ)} (h : TanhOK T near hard hardS)
    (hax : Mathri.TMD.HypCell Real.tanh 0x39800000 0x41200000 near) (m : Mode) {slow : Fn1}
    (hs : ∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
      F32.IsRound m (Real.tanh (F32.val x)) (slow.runM m x)) (name : String) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.IsRound m (Real.tanh (F32.val x)) ((tanhFn T slow name).runM m x) := by
  rw [tanhFn_runM]
  refine fastF_spec range_ok (P := fun x y => F32.Fin32 x → F32.val x ≠ 0 →
    F32.IsRound m (Real.tanh (F32.val x)) y) (fun x => ?_) (fun x hx hR _ _ _ h0 => ?_) x hx h0
  · refine fastF_spec rangeS_ok (P := fun x y => F32.Fin32 x → F32.val x ≠ 0 →
      F32.IsRound m (Real.tanh (F32.val x)) y) hs (fun x hx hR hlo hhi _ h0 => ?_) x
    rw [show F32.wordAbs32 rangeS.lo = 1 / 4096 by unfold rangeS F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 rangeS.hi = 1 / 32 by unfold rangeS F32.wordAbs32; norm_num] at hhi
    obtain ⟨yf, ye⟩ := smallF_spec m hx hlo hhi
    obtain ⟨w1, w2⟩ := range_mem hR
    exact fast_isRound h.small hR (sgn_iff hx h0 tanh_neg_iff) (tanh_ne h0) (tanh_le _)
      (b := 1 / 2 ^ 48) (b' := 3 / 2 ^ 52) (by norm_num) (by norm_num)
      (symCell tanh_abs h.keys hax hx w1 (w2.trans_le (by decide : rangeS.hi ≤ 0x41200000))) yf ye
  · obtain ⟨w1, w2⟩ := range_mem hR
    obtain ⟨yf, ye⟩ := cellF_spec m h.rows h.len hx w1 w2
    exact fast_isRound h.cells hR (sgn_iff hx h0 tanh_neg_iff) (tanh_ne h0) (tanh_le _)
      (b := 1 / 2 ^ 48) (b' := 15 / 2 ^ 52) (by norm_num) (by norm_num)
      (symCell tanh_abs h.keys hax hx ((by decide : 0x39800000 ≤ range.lo).trans w1)
        (w2.trans_le (by decide : range.hi ≤ 0x41200000))) yf ye

/-- Outside both fast paths the program is `slow`. -/
private theorem tanh_off (T : List (BitVec 64)) (slow : Fn1) (name : String) (m : Mode)
    {x : Binary32} (hx : ¬ (0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41000000)) :
    (tanhFn T slow name).runM m x = slow.runM m x := by
  rw [tanhFn_runM, fastF_off range_ok _ _ (by unfold range; dsimp only; omega),
    fastF_off rangeS_ok _ _ (by unfold rangeS; dsimp only; omega)]

/-- **`tanhf`**, in front of a program that keeps the promise in the mode `m`. -/
theorem tanhFn_spec {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {hard hardS : List (ℕ × List ℕ)}
    (h : TanhOK T near hard hardS)
    (hax : Mathri.TMD.HypCell Real.tanh 0x39800000 0x41200000 near) (m : Mode) {slow : Fn1}
    (hs : TanhSpec32RM m (slow.runM m)) (name : String) :
    TanhSpec32RM m ((tanhFn T slow name).runM m) := by
  refine ⟨fun x hx h0 => tanh_round h hax m hs.1 name hx h0, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [tanh_off _ _ _ _ (by decide)]; exact hs.2.1
  · rw [tanh_off _ _ _ _ (by decide)]; exact hs.2.2.1
  · rw [tanhFn_runM, fastF_nan range_ok _ _ hx, fastF_nan rangeS_ok _ _ hx]; exact hs.2.2.2.1 x hx
  · rw [tanh_off _ _ _ _ (by rw [F32.word_zero hx h0]; decide)]; exact hs.2.2.2.2 x hx h0

open Mathri.CellPoly

/-- Inline the two endpoint cases of the fallback so a mixed vector of very small and
saturated values can finish without a call for each lane. -/
def tanhEndIR (slow : Fn1) : Exp [.u32, .f32] .f32 :=
  let ax : Exp [.u32, .f32] .u32 := .and (v# 0) (.word 0x7fffffff#32)
  .ite (.ult ax (.word 0x39800000#32)) (hcpTinyIR .tanh)
    (.ite (.ult (.isub ax (.word 0x41200000#32)) (.word 0x3e600000#32))
      (hcpBigIR .tanh) (coldIR slow))

/-- The FMA table kernel, with only the middle gap and the nonfinite inputs left cold. -/
def tanhEndFn (T : List (BitVec 64)) (slow : Fn1) (name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0))
    (branchIR range (cellIR T) (branchIR rangeS smallIR (tanhEndIR slow)))⟩

private theorem tanhEndIR_evalM (m : Mode) (W : HCPWords) (E : List (Nat × Nat)) (H : ExHash)
    (s : String) (x : Binary32) :
    (tanhEndIR (hcpFn W .tanh E H s)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      (hcpFn W .tanh E H s).runM m x := by
  have hc : ∀ ux : BitVec 32, (coldIR (hcpFn W .tanh E H s)).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      (hcpFn W .tanh E H s).runM m x := by intro; rfl
  unfold tanhEndIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hc]
  split
  · next ht =>
    unfold hcpFn Fn1.runM hcpIR
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, wHTiny, ht, ite_true]
  · next ht =>
    split
    · next hb =>
      unfold hcpFn Fn1.runM hcpIR
      simp only [Exp.evalM, Env.get, decide_eq_true_eq, wHTiny, ht, ite_false, hcpLim]
      rw [BitVec.toNat_sub] at hb
      have : (0x41200000#32).toNat = 0x41200000 := rfl
      have : (0x7f800000#32).toNat = 0x7f800000 := rfl
      have : (0x3e600000#32).toNat = 0x3e600000 := rfl
      split_ifs <;> first | rfl | omega
    · rfl

theorem tanhEndFn_spec {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {hard hardS : List (ℕ × List ℕ)}
    (h : TanhOK T near hard hardS)
    (hax : Mathri.TMD.HypCell Real.tanh 0x39800000 0x41200000 near) (m : Mode)
    {W : HCPWords} {E : List (Nat × Nat)} {H : ExHash} {s : String}
    (hs : TanhSpec32RM m ((hcpFn W .tanh E H s).runM m)) (name : String) :
    TanhSpec32RM m ((tanhEndFn T (hcpFn W .tanh E H s) name).runM m) := by
  have he : (tanhEndFn T (hcpFn W .tanh E H s) name).runM m =
      (tanhFn T (hcpFn W .tanh E H s) name).runM m := by
    funext x
    rw [tanhFn_runM]
    exact branchIR_evalM m range (cellIR_evalM T m) _ x
      (branchIR_evalM m rangeS (smallIR_evalM m) _ x (tanhEndIR_evalM m W E H s x))
  rw [he]
  exact tanhFn_spec h hax m hs name

end Mathri.Sinh.Tanh
