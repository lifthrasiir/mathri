/-
The shell of the binary64 `log2p1` programs (`lpShell64`), on the word `ux` of `x` and `ax`, that
of `|x|`, with an arm `sm` below the word `wt` and `mn` from there to `∞`:

    ax < wt                                  sm x
    ux < 0xbff0… (x > -1, +∞, +NaN):
      finite                                 mn x
      +∞                                     x
      +NaN                                   NaN
    x = -1                                   -∞, divide-by-zero
    otherwise (x < -1, -∞, -NaN)             NaN, invalid

The special inputs for any arms (`lpShell64_ends`), and any property of the arms on a finite nonzero
`x > -1` carries to the shell (`lpShell64_dom`): the main arm sees `x ≥ -1 + 2^-53`.
-/
module

public import Mathri.Log2p1.Spec
public import Mathri.IR
public import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The shell's model. -/
def lpShell64 (wt : ℕ) (sm mn : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wt then sm x
  else if (bits64 x).toNat < 0xbff0000000000000 then
    if (absW x).toNat < 0x7ff0000000000000 then mn x
    else if bits64 x = 0x7ff0000000000000#64 then x else d64 wNaN64
  else if bits64 x = 0xbff0000000000000#64 then d64 0xfff0000000000000
  else d64 wNaN64

/-- The shell, around arms on `[ax, ux, x]`. -/
def lpShell64IR (wt : BitVec 64) (sm mn : Exp [.u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "Small |x| take their own arm, finite x > -1 the main one. +inf is returned,") <|
   .note (.rem "-1 gives -inf, and x < -1 or NaN give NaN.") <|
   .ite (.ult (v# 0) (.word wt)) sm
    (.ite (.ult (v# 1) (.word 0xbff0000000000000#64))
      (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64)) mn
        (.ite (.eq (v# 1) (.word 0x7ff0000000000000#64)) (v# 2)
          (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))
      (.ite (.eq (v# 1) (.word 0xbff0000000000000#64))
        (.flag .divByZero (.f64 0) (.ofBits64 (.word 0xfff0000000000000#64)))
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))

theorem lpShell64IR_eval (wt : BitVec 64) (sm mn : Exp [.u64, .u64, .f64] .f64)
    (smF mnF : Binary64 → Binary64)
    (hsm : ∀ pool x, sm.evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = smF x)
    (hmn : ∀ pool x, mn.evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = mnF x)
    (x : Binary64) :
    (lpShell64IR wt sm mn).eval (.cons x .nil) = lpShell64 wt.toNat smF mnF x := by
  unfold Exp.eval lpShell64IR lpShell64
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hsm, hmn]
  rfl

/-! ## The special inputs -/

private theorem bits_eq (x : Binary64) (c : ℕ) (hc : c < 2 ^ 64) :
    bits64 x = BitVec.ofNat 64 c ↔ ExecFloat.Binary.toNatBits x = c := by
  rw [← BitVec.toNat_inj, sp64_bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

private theorem wa_one : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
private theorem wa_lt1 : wordAbs 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by unfold wordAbs; norm_num

/-- The model on the words. -/
theorem lpShell64_eq (wt : ℕ) (sm mn : Binary64 → Binary64) (x : Binary64) :
    lpShell64 wt sm mn x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < wt then sm x
      else if ExecFloat.Binary.toNatBits x < 0xbff0000000000000 then
        if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 then mn x
        else if ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 then x else d64 wNaN64
      else if ExecFloat.Binary.toNatBits x = 0xbff0000000000000 then d64 0xfff0000000000000
      else d64 wNaN64 := by
  unfold lpShell64
  simp only [sp64_absW, sp64_bits, bits_eq x 0x7ff0000000000000 (by norm_num),
    bits_eq x 0xbff0000000000000 (by norm_num)]

/-- Finite, `≥ -1 + 2^-53`, from the words below `0xbff0…` and `∞`. -/
theorem lp64_dom_of_word {x : Binary64} (h1 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000) :
    Fin64 x ∧ -1 + 1 / 2 ^ 53 ≤ val x := by
  have hx : Fin64 x := by
    show ExecFloat.Binary.isFinite x = true
    rw [fin_iff_word64]; have := toNatBits_lt64 x; omega
  refine ⟨hx, ?_⟩
  obtain ⟨s0, -, -, -⟩ := val_word_sign x hx
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with k | k
  · linarith only [s0 k]
  · by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · have := sp64_abs_le_of hx (c := 2 ^ 52) (by norm_num) hs
      have hm : max (wordAbs (2 ^ 52)) (1 / 2 ^ 55) ≤ 1 / 2 := by
        unfold wordAbs; norm_num
      linarith only [(abs_le.1 (this.trans hm)).1]
    · have hle := sp64_le (a := ExecFloat.Binary.toNatBits x % 2 ^ 63) (c := 0x3fefffffffffffff)
        (by omega) (by omega)
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx (by omega)
      rw [wa_lt1, ← hv] at hle
      linarith only [(abs_le.1 hle).1]

set_option maxRecDepth 8000 in
/-- **The special inputs**, for any arms, when `sm` keeps `±0`. -/
theorem lpShell64_ends {wt : ℕ} (hwt : 2 ^ 52 ≤ wt) (hwt1 : wt ≤ 0x3ff0000000000000)
    {sm mn : Binary64 → Binary64} (hz : ∀ x, Fin64 x → val x = 0 → sm x = x) :
    Log2p1SpecEnds64 (lpShell64 wt sm mn) := by
  have hb := fun x => toNatBits_lt64 x
  refine ⟨fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hn => ?_, ?_, ?_⟩
  · have := sp64_zero hx h0
    rw [lpShell64_eq, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    exact hz x hx h0
  · obtain ⟨s0, -, -, -⟩ := val_word_sign x hx
    have hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra k; linarith only [s0 (by omega), h1]
    obtain ⟨c1, c2, c3⟩ := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
    rw [wa_one] at c1 c2 c3
    have ha : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by
      have hv : |val x| = 1 := by rw [h1]; norm_num
      rcases Nat.lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x3ff0000000000000
        with k | k | k
      · linarith only [c1 k, hv]
      · exact k
      · linarith only [c3 k, hv]
    have := hb x
    rw [lpShell64_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    rfl
  · obtain ⟨s0, -, -, -⟩ := val_word_sign x hx
    have hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra k; linarith only [s0 (by omega), h1]
    obtain ⟨c1, c2, -⟩ := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
    rw [wa_one] at c1 c2
    have hv : 1 < |val x| := by rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
    have ha : 0x3ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      rcases Nat.lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x3ff0000000000000
        with k | k | k
      · linarith only [c1 k, hv]
      · linarith only [c2 k, hv]
      · exact k
    have := hb x
    rw [lpShell64_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact sp64_isNaN_nan
  · have hnf := sp64_nan_not_fin hn
    have hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
      intro k; apply hnf
      show ExecFloat.Binary.isFinite x = true
      rw [fin_iff_word64]; have := hb x; omega
    have hne : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 := by
      intro k
      have := sp64_nan_word hn
      omega
    have := hb x
    rw [lpShell64_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    split_ifs <;> first | exact sp64_isNaN_nan | omega
  · rw [lpShell64_eq]
    have e : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := by decide
    rw [e]
    norm_num
    omega
  · rw [lpShell64_eq]
    have e : ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 := by decide
    rw [e, ite_eq_right_of_eq_false _ _ (eq_false (by norm_num; omega))]
    norm_num
    exact sp64_isNaN_nan

set_option maxRecDepth 8000 in
/-- **On a finite nonzero `x > -1`**, any property of the arms holds of the shell: of `sm` below
`wt`, of `mn` from there. -/
theorem lpShell64_dom {wt : ℕ} (hwt : 2 ^ 52 ≤ wt) (hwt1 : wt ≤ 0x3ff0000000000000)
    {sm mn : Binary64 → Binary64} {Q : Binary64 → Binary64 → Prop}
    (hsm : ∀ x, Fin64 x → -1 < val x → val x ≠ 0 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < wt → Q x (sm x))
    (hmn : ∀ x, Fin64 x → -1 + 1 / 2 ^ 53 ≤ val x →
      wt ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      Q x (mn x))
    {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) (h0 : val x ≠ 0) :
    Q x (lpShell64 wt sm mn x) := by
  rw [lpShell64_eq]
  have hb := toNatBits_lt64 x
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wt
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]; exact hsm x hx h1 h0 hs
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    obtain ⟨-, s1, -, -⟩ := val_word_sign x hx
    have k1 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000 := by
      by_contra k
      have hneg := s1 (by omega)
      have := word_ge hx (c := 0x3ff0000000000000) (by norm_num) (by omega)
      rw [wa_one, abs_of_nonpos hneg] at this
      linarith only [this, h1]
    have k2 := sp64_fin_lt hx
    rw [ite_eq_left_of_eq_true _ _ (eq_true k1), ite_eq_left_of_eq_true _ _
      (eq_true (show ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 by omega))]
    exact hmn x hx (lp64_dom_of_word k1 (by omega)).2 (by omega)

end Mathri.Log2p1
