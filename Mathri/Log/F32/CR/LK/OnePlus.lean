/-
The kernel `LK` at `v = 1 + x` in binary64, for `log1pf`, `log2p1f` and `log10p1f` (docs/log1pf.md):
the program `log1pFn` runs it where `|x| ≥ 2^-7` and `-1 < x < ∞` (`opTest`), on the words, and the
slow program `f` elsewhere and where the bracket test fails.

`1 + x` rounds, by at most `2^-52` of itself, which moves the logarithm by at most `2^-51`
(`log_near`): far below the `2^-43` that `Mathri.Log.LK.lkShell_isRound` leaves. So the program gives
the rounding of `λ·log(1 + x)` where `f` does (`opShell_isRound`), and is `f` on the zeros, `-1`, the
infinities, NaN and the inputs below `-1` (`opShell_else`).
-/
module

public import Mathri.Log.F32.CR.LK.Spec
import Mathri.Log1p.F32.Arg
import Mathri.Log1p.F32.Word
import Mathri.Real.Log2
import Mathri.F64.Err
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- A relative error `δ ≤ 1/4` of the argument is at most `2δ` in the logarithm. -/
theorem log_near {v V δ : ℝ} (hV : 0 < V) (hδ : δ ≤ 1 / 4) (h : |v - V| ≤ δ * V) :
    |Real.log v - Real.log V| ≤ 2 * δ := by
  have hd0 : 0 ≤ δ := by
    by_contra hn
    push Not at hn
    have := mul_neg_of_neg_of_pos hn hV
    linarith only [abs_nonneg (v - V), h, this]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hv : 0 < v := by nlinarith only [h1, hδ, hV]
  rw [← Real.log_div hv.ne' hV.ne']
  have a1 : 1 - δ ≤ v / V := by rw [le_div_iff₀ hV]; linarith only [h1]
  have a2 : v / V ≤ 1 + δ := by rw [div_le_iff₀ hV]; linarith only [h2]
  obtain ⟨b1, b2⟩ := Mathri.Real.log_bounds (div_pos hv hV)
  have c : 1 / (v / V) ≤ 1 + 2 * δ := by
    rw [div_le_iff₀ (div_pos hv hV)]
    nlinarith only [a1, hδ, hd0]
  rw [abs_le]
  constructor <;> linarith only [a1, a2, b1, b2, c, hd0]

/-! ## The program -/

/-- `2^-7 ≤ |x|` and `-1 < x < ∞`. -/
def opTest (x : Binary32) : Bool :=
  if (((wordF x &&& 0x7fffffff#32) - 0x3c000000#32).toNat < (0x43800000#32).toNat) then
    decide ((wordF x).toNat < (0xbf800000#32).toNat) else false

def opTestIR : Exp [.u32, .f32] .bool :=
  .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3c000000#32)) (.word 0x43800000#32))
    (.ult (v# 0) (.word 0xbf800000#32)) (.bconst false)

/-- `1 + x` in binary64. -/
def opArg (m : Mode) (x : Binary32) : Binary64 := add64M m (f64w wOne64) (extM m x)

/-- The logarithm of `1 + x` in the base `W`, with the slow program `f`. -/
def log1pFn (W : Words) (f : Fn1) (slow name : String) : Fn1 :=
  lkFn W opTestIR (.add64 (.f64 wOne64) (.ext (v# 1))) f slow (slowIR slow f (v# 1)) name

theorem log1pFn_runM (m : Mode) (W : Words) (f : Fn1) (slow name : String) :
    (log1pFn W f slow name).runM m = lkShell m W opTest (opArg m) (f.runM m) (f.runM m) :=
  lkFn_runM m W f slow name (fun x => by
    simp only [opTestIR, Exp.evalM, Env.get, decide_eq_true_eq]; rfl) (fun _ => rfl) (fun _ => rfl)

/-! ## The inputs -/

/-- Where the test holds. -/
theorem opTest_spec {x : Binary32} (h : opTest x = true) :
    F32.Fin32 x ∧ -1 < F32.val x ∧ F32.val x ≠ 0 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hn : (wordF x).toNat = ExecFloat.Binary.toNatBits x := by
    unfold wordF; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have ha : (wordF x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.word_abs_toNat _ hw
  unfold opTest at h
  split_ifs at h with h1
  rw [decide_eq_true_eq, hn] at h
  have h1' : (0x3c000000 : ℕ) ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
    rw [BitVec.toNat_sub, ha, show (0x3c000000#32).toNat = 0x3c000000 from rfl,
      show (0x43800000#32).toNat = 0x43800000 from rfl] at h1
    omega
  rw [show (0xbf800000#32).toNat = 0xbf800000 from rfl] at h
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  obtain ⟨s1, s2, s3, -⟩ := F32.val_word_sign x hx
  refine ⟨hx, ?_, s3 (by omega)⟩
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hs | hs
  · linarith only [s1 hs]
  · have := (Mathri.Log1p.ax_lt_iff hx (c := 0x3f800000) (by norm_num)).1 (by omega)
    rw [show F32.wordAbs32 0x3f800000 = 1 by unfold F32.wordAbs32; norm_num] at this
    exact (abs_lt.1 this).1

/-- `1 + x` rounded in the mode `m`. -/
theorem opArg_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x) :
    Fin64 (opArg m x) ∧ |val (opArg m x) - (1 + F32.val x)| ≤ 1 / 2 ^ 51 * (1 + F32.val x) := by
  obtain ⟨fv, vv⟩ := extM_spec m hx
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  have v1' : val (f64w wOne64) = 1 := by rw [v1]; norm_num
  have hg := Mathri.Log1p.gt_neg_one hx h1
  have hi := F32.abs_val_lt x hx
  have hb : |val (f64w wOne64) + val (extM m x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1', vv]
    have := abs_add_le 1 (F32.val x)
    rw [abs_one] at this
    have h2 : (1 : ℝ) + 2 ^ (128 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
      (show (1 : ℝ) + 2 ^ (128 : ℤ) ≤ 2 ^ (129 : ℤ) by norm_num).trans
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    exact this.trans ((add_le_add_right hi.le 1).trans h2)
  obtain ⟨f, e⟩ := addM_err m f1 fv hb
  rw [v1', vv] at e
  refine ⟨f, e.trans ?_⟩
  have hη := η_le
  have hp : (1 : ℝ) / 2 ^ 24 ≤ 1 + F32.val x := by linarith only [hg]
  rw [abs_of_pos (by linarith only [h1]), u_val]
  linarith only [hη, hp, show 2 * ((1 : ℝ) / 2 ^ 200) ≤ 1 / 2 ^ 52 * (1 / 2 ^ 24) by norm_num]

/-- **`1 + x` where the test holds**: in the range of the kernel, and `|x| ≥ 2^-7`. -/
theorem opArg_dom (m : Mode) {x : Binary32} (ht : opTest x = true) :
    Fin64 (opArg m x) ∧ |val (opArg m x) - (1 + F32.val x)| ≤ 1 / 2 ^ 51 * (1 + F32.val x) ∧
      (2 : ℝ) ^ (-150 : ℤ) ≤ val (opArg m x) ∧ val (opArg m x) < (2 : ℝ) ^ (129 : ℤ) ∧
      1 / 2 ^ 7 ≤ |F32.val x| := by
  obtain ⟨hx, h1, -⟩ := opTest_spec ht
  obtain ⟨fa, ea⟩ := opArg_spec m hx h1
  have hg := Mathri.Log1p.gt_neg_one hx h1
  have hi := (abs_lt.1 (F32.abs_val_lt x hx)).2
  have hV : 0 < 1 + F32.val x := by linarith only [h1]
  obtain ⟨e1, e2⟩ := abs_le.1 ea
  refine ⟨fa, ea, ?_, ?_, ?_⟩
  · have : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 / 2 ^ 25 := by
      rw [zpow_neg, one_div]; exact inv_anti₀ (by norm_num) (by norm_num)
    refine this.trans ?_
    linarith only [e1, hg, hV]
  · generalize hB : (2 : ℝ) ^ (128 : ℤ) = B at hi
    have hB' : (2 : ℝ) ^ (129 : ℤ) = 2 * B := by rw [← hB]; norm_num
    have h8 : (8 : ℝ) ≤ B := by rw [← hB]; norm_num
    rw [hB']
    linarith only [e2, hi, h8, hV]
  · by_contra hc
    have k := (Mathri.Log1p.ax_lt_iff hx (c := 0x3c000000) (by norm_num)).2 (by
      rw [show F32.wordAbs32 0x3c000000 = 1 / 2 ^ 7 by unfold F32.wordAbs32; norm_num]
      exact not_le.1 hc)
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have ha : (wordF x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
      F32.word_abs_toNat _ hw
    unfold opTest at ht
    split_ifs at ht with h3
    rw [BitVec.toNat_sub, ha, show (0x3c000000#32).toNat = 0x3c000000 from rfl,
      show (0x43800000#32).toNat = 0x43800000 from rfl] at h3
    omega

/-- **The rounding of `λ·log(1 + x)`**, where `f x` is. -/
theorem opShell_isRound (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {f : Binary32 → Binary32}
    {x : Binary32} (_hx : F32.Fin32 x) (h1 : -1 < F32.val x)
    (hf : F32.IsRound m (lam * Real.log (1 + F32.val x)) (f x)) :
    F32.IsRound m (lam * Real.log (1 + F32.val x)) (lkShell m W opTest (opArg m) f f x) := by
  cases ht : opTest x with
  | false => rw [lkShell_rest m W _ f f ht]; exact hf
  | true =>
    obtain ⟨fa, ea, a1, a2, -⟩ := opArg_dom m ht
    have hn := log_near (by linarith only [h1] : 0 < 1 + F32.val x) (by norm_num) ea
    refine lkShell_isRound m h ht fa a1 a2 ?_ hf
    · have hl : |lam| ≤ 3 / 2 := abs_le.2 ⟨by linarith only [h.lam0], h.lam1⟩
      have := pm hl hn
      rw [show lam * Real.log (1 + F32.val x) - lam * Real.log (val (opArg m x)) =
        -(lam * (Real.log (val (opArg m x)) - Real.log (1 + F32.val x))) by ring, abs_neg]
      exact this.trans (by norm_num)

/-- On the zeros and off the domain the program is `f`. -/
theorem opShell_else (m : Mode) (W : Words) (f : Binary32 → Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ -1 < F32.val x ∧ F32.val x ≠ 0)) :
    lkShell m W opTest (opArg m) f f x = f x :=
  lkShell_rest m W _ f f (by rw [Bool.eq_false_iff]; exact fun ht => h (opTest_spec ht))

end Mathri.Log.LK
