/-
The binary64 `sinpi_in`, `cospi_in` and `tanpi_in` of every rounding mode without FMA
(`piInNfM_cases`): the shell `Mathri.F64.inShellIR` on `2^-60 ≤ |x| < 2^52` off the exact points, with
the double-double of `Mathri.Pi.F64.AnyMode.NoFma.Fn` and the accurate path of `…_in`, which is in integer
arithmetic. Elsewhere (the exact points, the integers from `2^52`, the arguments below `2^-60`, the
infinities and NaN) the program is that of `…_in` in integer arithmetic, and computes the same.
-/
module

public import Mathri.Pi.F64.AnyMode.NoFma.Spec
public import Mathri.Pi.F64.IN.Spec
public import Mathri.F64.InShellM
public import Mathri.Pi.F64.AnyMode.NoFma.Acc
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.IR.Lin Mathri.Sin Mathri.Tan Mathri.F64 Mathri.TMD FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The exact points, on the words -/

/-- `4(2^52 + F)` for the word `ax` of `|x|`: `|x| = piNfSig ax · 2^(E-1077)`. -/
def piNfSig (ax : BitVec 64) : BitVec 64 := ((ax &&& 0x000fffffffffffff#64) ||| 0x0010000000000000#64) <<< 2

/-- The exponent field the shift is taken from. -/
def piNfC : PiFn → ℕ
  | .tan => 1075
  | _ => 1076

/-- The shift: `2|x|` (`sinpi`, `cospi`) or `4|x|` (`tanpi`) is `piNfSig ax / 2^s`. -/
def piNfSh (fn : PiFn) (ax : BitVec 64) : ℕ := (BitVec.ofNat 64 (piNfC fn) - (ax >>> 52)).toNat % 64

/-- The words below this are not exact points (the shift is above 63). -/
def piNfThr : PiFn → BitVec 64
  | .tan => BitVec.ofNat 64 (1012 * 2 ^ 52)
  | _ => BitVec.ofNat 64 (1013 * 2 ^ 52)

/-- On the main range `[2^-60, 2^52)` and off the exact points. -/
def piNfIn (fn : PiFn) (ax : BitVec 64) : Prop :=
  (ax - BitVec.ofNat 64 (963 * 2 ^ 52)).toNat < (BitVec.ofNat 64 ((1075 - 963) * 2 ^ 52)).toNat ∧
    (ax.toNat < (piNfThr fn).toNat ∨
      (piNfSig ax >>> piNfSh fn ax) <<< piNfSh fn ax ^^^ piNfSig ax ≠ 0#64)

instance (fn : PiFn) (ax : BitVec 64) : Decidable (piNfIn fn ax) := by
  unfold piNfIn; infer_instance

/-- `piNfSig`, in IR. -/
def piNfSigIR {Γ : List Ty} (ax : Exp Γ .u64) : Exp Γ .u64 :=
  .shl (.or (.and ax (.word 0x000fffffffffffff#64)) (.word 0x0010000000000000#64)) 2

/-- The shift of `piNfSh`, in IR. -/
def piNfShIR {Γ : List Ty} (fn : PiFn) (ax : Exp Γ .u64) : Exp Γ .u64 :=
  .isub (.word (BitVec.ofNat 64 (piNfC fn))) (.shr ax 52)

/-- `piNfIn` on `[ax, ux, x]`. -/
def piNfInIR (fn : PiFn) : Exp [.u64, .u64, .f64] .bool :=
  .ite (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 (963 * 2 ^ 52))))
      (.word (BitVec.ofNat 64 ((1075 - 963) * 2 ^ 52))))
    (.ite (.ult (v# 0) (.word (piNfThr fn))) (.bconst true)
      (.ult (.word 0#64)
        (.xor (.shlv (.shrv (piNfSigIR (v# 0)) (piNfShIR fn (v# 0))) (piNfShIR fn (v# 0)))
          (piNfSigIR (v# 0)))))
    (.bconst false)

private theorem pnf_pos (w : BitVec 64) : (0#64).toNat < w.toNat ↔ w ≠ 0#64 := by
  rw [Ne, ← BitVec.toNat_inj]
  exact Nat.pos_iff_ne_zero

theorem piNfInIR_eval (fn : PiFn) (x : Binary64) :
    (piNfInIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true ↔
      piNfIn fn (piAx x) := by
  have e : (piNfInIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      if (piAx x - BitVec.ofNat 64 (963 * 2 ^ 52)).toNat <
          (BitVec.ofNat 64 ((1075 - 963) * 2 ^ 52)).toNat then
        (if (piAx x).toNat < (piNfThr fn).toNat then true
         else decide ((0#64).toNat < ((piNfSig (piAx x) >>> piNfSh fn (piAx x)) <<<
            piNfSh fn (piAx x) ^^^ piNfSig (piAx x)).toNat))
      else false := by
    simp only [piNfInIR, piNfSigIR, piNfShIR, env3, Exp.evalP, Env.get, decide_eq_true_eq]
    rfl
  rw [e]
  unfold piNfIn
  by_cases h1 : (piAx x - BitVec.ofNat 64 (963 * 2 ^ 52)).toNat <
      (BitVec.ofNat 64 ((1075 - 963) * 2 ^ 52)).toNat
  · rw [ite_eq_left h1]
    by_cases h2 : (piAx x).toNat < (piNfThr fn).toNat
    · rw [ite_eq_left h2]; simp only [h1, h2, true_or, and_self]
    · rw [ite_eq_right h2, decide_eq_true_eq, pnf_pos]; simp only [h1, h2, false_or, true_and]
  · rw [ite_eq_right h1]; simp only [h1, false_and, Bool.false_eq_true]

/-- The factor of `|x|` at the exact points. -/
def piNfQ : PiFn → ℝ
  | .tan => 4
  | _ => 2

/-- **The integer test of the exact points** on `[2^-60, 2^52)`, and the integer there. -/
private theorem pnf_exactW (fn : PiFn) {x : Binary64} (hx : Fin64 x)
    (h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52) :
    (piNfIn fn (piAx x) ↔ ∀ n : ℤ, piNfQ fn * |val x| ≠ n) ∧
      (¬ piNfIn fn (piAx x) → piNfQ fn * |val x| =
        ((piNfSig (piAx x) >>> piNfSh fn (piAx x)).toNat : ℤ)) := by
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hwd
  have hax : (piAx x).toNat = w := word64_abs_toNat _
  set E := w / 2 ^ 52 with hE
  set F := w % 2 ^ 52 with hF
  have hE1 : 963 ≤ E := by omega
  have hE2 : E < 1075 := by omega
  have hFb : F < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  set N := (2 ^ 52 + F) * 4 with hN
  have hsig : (piNfSig (piAx x)).toNat = N := by
    unfold piNfSig
    have a : (piAx x &&& 0x000fffffffffffff#64).toNat = F := by
      rw [BitVec.toNat_and, hax]
      change w &&& (2 ^ 52 - 1) = _
      exact Nat.and_two_pow_sub_one_eq_mod _ 52
    have b : (piAx x &&& 0x000fffffffffffff#64 ||| 0x0010000000000000#64).toNat = 2 ^ 52 + F := by
      rw [BitVec.toNat_or, a]
      change F ||| 2 ^ 52 = _
      rw [Nat.or_comm, show 2 ^ 52 = 2 ^ 52 * 1 by norm_num, ← Nat.two_pow_add_eq_or_of_lt hFb]
    rw [BitVec.toNat_shiftLeft, b, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have absx : |val x| = (N : ℝ) * 2 ^ ((E : ℤ) - 1077) := by
    have h52 : 2 ^ 52 ≤ w := le_trans (by norm_num) h1
    have v := val_word hx h52
    have a : |val x| = wordAbs w := by
      have nn : 0 ≤ wordAbs w := by unfold wordAbs; positivity
      rw [v]; split_ifs
      · rw [one_mul, abs_of_nonneg nn]
      · rw [neg_one_mul, abs_neg, abs_of_nonneg nn]
    rw [a]
    unfold wordAbs
    rw [← hE, ← hF, hN, show (E : ℤ) - 1075 = ((E : ℤ) - 1077) + 2 by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast; ring
  set C := piNfC fn with hC
  have hC' : C = 1075 ∨ C = 1076 := by rw [hC]; cases fn <;> simp [piNfC]
  set s := C - E with hs
  have hs1 : 1 ≤ s := by omega
  have qx : piNfQ fn * |val x| = (N : ℝ) / 2 ^ s := by
    have q : piNfQ fn = (2 : ℝ) ^ ((1077 : ℤ) - C) := by
      rw [hC]; cases fn <;> norm_num [piNfQ, piNfC]
    rw [absx, q, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, mul_left_comm,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2
    omega
  have int_iff : (∃ n : ℤ, piNfQ fn * |val x| = n) ↔ 2 ^ s ∣ N := by
    rw [qx]
    constructor
    · rintro ⟨n, hn⟩
      rw [div_eq_iff (by positivity)] at hn
      have : (N : ℤ) = n * 2 ^ s := by exact_mod_cast hn
      exact_mod_cast (show (2 : ℤ) ^ s ∣ (N : ℤ) from ⟨n, by rw [this, mul_comm]⟩)
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [div_eq_iff (by positivity), hc]
      push_cast; ring
  have thr : (piNfThr fn).toNat = (C - 63) * 2 ^ 52 := by rw [hC]; cases fn <;> rfl
  have range : (piAx x - BitVec.ofNat 64 (963 * 2 ^ 52)).toNat <
      (BitVec.ofNat 64 ((1075 - 963) * 2 ^ 52)).toNat := by
    rw [BitVec.toNat_sub, hax, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have big : ¬ w < (C - 63) * 2 ^ 52 → piNfSh fn (piAx x) = s ∧ s ≤ 63 := by
    intro h
    have s63 : s ≤ 63 := by omega
    refine ⟨?_, s63⟩
    unfold piNfSh
    rw [← hC, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hax, ← hE]
    omega
  have shr : ¬ w < (C - 63) * 2 ^ 52 → (piNfSig (piAx x) >>> piNfSh fn (piAx x)).toNat = N / 2 ^ s :=
    fun h => by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsig, (big h).1]
  have zero : ¬ w < (C - 63) * 2 ^ 52 →
      ((piNfSig (piAx x) >>> piNfSh fn (piAx x)) <<< piNfSh fn (piAx x) ^^^ piNfSig (piAx x) = 0#64 ↔
        2 ^ s ∣ N) := by
    intro h
    rw [BitVec.xor_eq_zero_iff, ← BitVec.toNat_inj, BitVec.toNat_shiftLeft, shr h, hsig, (big h).1,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt ((Nat.div_mul_le_self _ _).trans_lt
        (hsig ▸ (piNfSig (piAx x)).isLt))]
    exact ⟨fun e => ⟨N / 2 ^ s, by rw [mul_comm]; exact e.symm⟩, fun d => Nat.div_mul_cancel d⟩
  have small : w < (C - 63) * 2 ^ 52 → ¬ 2 ^ s ∣ N := by
    intro h d
    have s55 : 55 ≤ s := by omega
    have lt : N < 2 ^ s := lt_of_lt_of_le (by omega : N < 2 ^ 55) (Nat.pow_le_pow_right (by norm_num) s55)
    have := Nat.eq_zero_of_dvd_of_lt d lt
    omega
  have iff : piNfIn fn (piAx x) ↔ ¬ 2 ^ s ∣ N := by
    unfold piNfIn
    rw [hax, thr]
    by_cases h : w < (C - 63) * 2 ^ 52
    · exact ⟨fun _ => small h, fun _ => ⟨range, .inl h⟩⟩
    · rw [Ne, zero h]
      exact ⟨fun ⟨_, o⟩ => o.resolve_left h, fun o => ⟨range, .inr o⟩⟩
  refine ⟨iff.trans ((not_congr int_iff).symm.trans not_exists), fun h => ?_⟩
  have d : 2 ^ s ∣ N := not_not.1 (mt iff.2 h)
  have hw' : ¬ w < (C - 63) * 2 ^ 52 := fun c => small c d
  rw [shr hw', qx, Int.cast_natCast, Nat.cast_div d (by positivity)]
  push_cast; rfl

/-! ## The programs -/

/-- The double-double of the program, on `[ax, ux, x]`. -/
def piNfHLIR (ws : List (BitVec 64)) : PiFn → Exp [.u64, .u64, .f64] (.tup [.f64, .f64])
  | .sin => .let_ "y" (piArgIR (v# 2)) <| piRedCall false (v# 0) <|
      anRowCall ws false (v# 4) (v# 2) (v# 1) (v# 0) (.tcons (v# 1) (.tcons (v# 0) .tnil))
  | .cos => .let_ "y" (piArgIR (v# 2)) <| piRedCall false (v# 0) <|
      anRowCall ws false (.iadd (v# 4) (.word 64#32)) (v# 2) (v# 1) (v# 0)
        (.tcons (v# 1) (.tcons (v# 0) .tnil))
  | .tan => .let_ "y" (piArgIR (v# 2)) <| piRedCall false (v# 0) <|
      anRowCall ws false (v# 4) (v# 2) (v# 1) (v# 0) <|
      anRowCall ws false (.iadd (v# 6) (.word 64#32)) (v# 4) (v# 3) (v# 2) <|
      qtNfCall (v# 3) (v# 2) (v# 1) (v# 0) (.tcons (v# 1) (.tcons (v# 0) .tnil))

/-- Its value. -/
noncomputable def piNfHL (ws : List (BitVec 64)) (fn : PiFn) (m : Mode) (x : Binary64) :
    Binary64 × Binary64 :=
  match fn with
  | .sin => piHL ws m false (piArg m x) 0#32
  | .cos => piHL ws m false (piArg m x) 64#32
  | .tan => qtNf m (piHL ws m false (piArg m x) 0#32).1 (piHL ws m false (piArg m x) 0#32).2
      (piHL ws m false (piArg m x) 64#32).1 (piHL ws m false (piArg m x) 64#32).2

theorem piNfHLIR_evalM (ws : List (BitVec 64)) (fn : PiFn) (m : Mode) (pool : Nat → Binary32)
    (x : Binary64) : (piNfHLIR ws fn).evalM m pool (env3 x) =
      ((piNfHL ws fn m x).1, (piNfHL ws fn m x).2, ()) := by
  cases fn <;>
  · simp only [piNfHLIR, env3, Exp.evalM, Env.get, piRedCall_evalM, piArgIR_evalM, anRowCall_evalM,
      qtNfCall_evalM, piNfHL, piHL, BitVec.add_zero]

/-- The accurate path on the shell's context: for `sin` and `cos` that of `…_in`, on the word of `x`;
for `tan` `accSCallTP`, which also takes the word of `ub`. -/
def piNfSlowIR : PiFn → Exp SlowCtx .f64
  | .sin => .let_ "ux" (v# 7) (accZCallP false _)
  | .cos => .let_ "ux" (v# 7) (accZCallP true _)
  | .tan => .let_ "ux" (v# 7) (.let_ "hb" (.bits64 (v# 2)) (accSCallTP _))

/-- The exact values, on `[ax, ux, x]`. -/
def piNfTabIR (fn : PiFn) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Exact point (2|x|, for tanpi 4|x|, an integer): both ends are the value from a table,") <|
  .note (.rem "with the sign of x for the odd functions.") <|
  .let_ "i" (.trunc (.shl (.shrv (piNfSigIR (v# 0)) (piNfShIR fn (v# 0)))
      (match fn with | .tan => 5 | _ => 6))) <|
  .let_ "y" (inPoleIR fn (.ofBits64 (.xor (.table "" (inTab fn) (inIdxIR fn)) (ppSgnIR fn (v# 2)))))
    (.tcons (v# 0) (.tcons (v# 0) .tnil))

/-- Off the main range and at the exact points, on `[ax, ux, x]`. -/
def piNfRestIR (fn : PiFn) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x4330000000000000#64))
      (.ite (.ult (v# 0) (.word 0x3c30000000000000#64)) (inTinyIR fn) (piNfTabIR fn))
      (.note (.rem "|x| >= 2^52, an integer: both ends are the exact value.") <|
        .let_ "r" (ppBigIR fn) (.tcons (v# 0) (.tcons (v# 0) .tnil))))
    nanEndsIR

/-- `sinpi_in`, `cospi_in` or `tanpi_in` from any double-double `hl`, printed as `name`. -/
def piInShFn (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (fn : PiFn) (wE : Nat) (title name : String) : Fn1DI :=
  ⟨name, inShellIR title (piNfInIR fn) hl wE
    (truncEndsIR (piNfSlowIR fn)) (piNfRestIR fn)⟩

/-- The one without FMA. -/
def piInNfFn (ws : List (BitVec 64)) (fn : PiFn) (wE : Nat) (title name : String) : Fn1DI :=
  piInShFn (piNfHLIR ws fn) fn wE title name

private theorem pnf_slow_noRnd (fn : PiFn) : (piNfSlowIR fn).noRnd = true := by
  have sc : ∀ cos, (accZIRP cos [.u64]).noRnd = true := fun _ =>
    compile_noRnd (fun _ e => .ofBits64 e) (fun _ _ h => h) _ _ _
  have tn : (accSIRTP [.u64, .u64]).noRnd = true :=
    compile_noRnd (fun _ e => .ofBits64 e) (fun _ _ h => h) _ _ _
  cases fn <;> simp only [piNfSlowIR, accZCallP, accSCallTP, Exp.noRnd, Bool.and_true, Bool.true_and]
  · exact sc false
  · exact sc true
  · exact tn

private theorem pnf_rest_noRnd (fn : PiFn) : (piNfRestIR fn).noRnd = true := by
  have h : (tinyZIRP [.u64]).noRnd = true :=
    compile_noRnd (fun _ e => .ofBits64 e) (fun _ _ h => h) _ _ _
  have t : ∀ Γ, (tinyZCallP Γ).noRnd = true := fun Γ => by
    simp only [tinyZCallP, Exp.noRnd, Bool.and_true]
    exact h
  cases fn
  case cos => rfl
  all_goals
    simp only [piNfRestIR, inTinyIR, Exp.noRnd, t, Bool.true_and, Bool.and_true]
    rfl

/-- The value of the accurate path, on `x` and the upper end `ub`. -/
def piNfSlowV (fn : PiFn) (x ub : Binary64) : Binary64 :=
  match fn with
  | .sin => (accZCallP false []).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil)
  | .cos => (accZCallP true []).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil)
  | .tan => (accSCallTP []).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub))
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil))

private theorem pnf_slow_eval (fn : PiFn) (x ub : Binary64) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52) (hne : ¬ pifExactPt fn |val x|)
    (hu : Fin64 ub) (hun : |val ub - pifR fn (val x)| ≤ 1 / 2 ^ 50 * |pifR fn (val x)|) :
    TruncOK (piNfSlowV fn x ub) (pifR fn (val x)) := by
  cases fn
  · exact accZCallP_eval false _ _ (word_cons_zero _ _) hx hlo hhi hne
  · exact accZCallP_eval true _ _ (word_cons_zero _ _) hx hlo hhi hne
  · exact accSCallTP_eval _ _ (by rw [Env.word]; exact word_cons_zero _ _) (word_cons_zero _ _)
      hx hlo hhi hne hu hun

private theorem pnf_slow_run (fn : PiFn) (x : Binary64) (d ub lb w l h : Binary64) :
    (piNfSlowIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons d (.cons ub (.cons lb (.cons w (.cons l (.cons h (env3 x))))))) = piNfSlowV fn x ub := by
  cases fn
  · exact accZCallP_top false _ _ _
  · exact accZCallP_top true _ _ _
  · exact accSCallTP_top _ _ _ _

/-- **The shell**: on the main range off the exact points the ends of the double-double, else the
program of the rest. -/
private theorem pnf_run {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])} (fn : PiFn) (wE : Nat)
    (title name : String) (m : Mode) {HL : Binary64 → Binary64 × Binary64}
    (he : ∀ x, hl.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = ((HL x).1, (HL x).2, ()))
    (x : Binary64) (h l : Binary64) (eh : h = (HL x).1) (el : l = (HL x).2) :
    (piInShFn hl fn wE title name).runM m x =
      if piNfIn fn (piAx x) then
        endsDD m (ExecFloat.Binary.ofNatBits wE) h l
          (truncEnds (piNfSlowV fn x (ubDD m
            (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wE) m) h l)))
      else (((piNfRestIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).1,
        ((piNfRestIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).2.1) := by
  subst eh el
  have h := inShellIR_cases_ub m (title := title) (c := piNfInIR fn) (hl := hl) (wE := wE)
    (slow := truncEndsIR (piNfSlowIR fn)) (rest := piNfRestIR fn)
    (by cases fn <;> rfl) (by
      simp only [truncEndsIR, Exp.noRnd, pnf_slow_noRnd, Bool.true_and]; rfl) (pnf_rest_noRnd fn)
    name x (he x)
    (S := truncEnds (piNfSlowV fn x (ubDD m (ExecFloat.Binary.mul (HL x).1
      (ExecFloat.Binary.ofNatBits wE) m) (HL x).1 (HL x).2)))
    (fun d lb => truncEndsIR_eval _ _ (pnf_slow_run fn x _ _ _ _ _ _))
  refine h.trans ?_
  exact ite_congr (propext (piNfInIR_eval fn x)) (fun _ => rfl) (fun _ => rfl)

/-- The index into `inTab` of the integer `k` at an exact point. -/
def piNfIdx : PiFn → ℕ → ℕ
  | .tan, k => k % 8
  | _, k => k % 4

/-- The exact values, as `…_in` computes them. -/
private theorem pnf_tab {fn : PiFn} {x : Binary64} (k : ℕ)
    (hn : (piNfSig (piAx x) >>> piNfSh fn (piAx x)).toNat = k) :
    (piNfTabIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      let r : Binary64 := ExecFloat.Binary.ofNatBits (((inTab fn).getD
        (piNfIdx fn k) 0 ^^^
          ppSgn fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat)
      (r, r, ()) := by
  have key : ∀ (s : ℕ) (mask : BitVec 32) (t M : ℕ), mask.toNat + 1 = M → M = 2 ^ t → s + t ≤ 32 →
      (((((piNfSig (piAx x) >>> piNfSh fn (piAx x)) <<< s).setWidth 32) >>> s) &&& mask).toNat % M =
        k % M := by
    intro s mask t M h1 h2 h3
    have m2 : mask.toNat = 2 ^ t - 1 := by omega
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      hn, m2, Nat.and_two_pow_sub_one_eq_mod, h2, Nat.mod_mod, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show 32 ≤ 64 by norm_num))]
    have e : (2 : ℕ) ^ 32 = 2 ^ (32 - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
    rw [e, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by positivity),
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show t ≤ 32 - s by omega))]
  have tan := key 5 7#32 3 8 rfl (by norm_num) (by norm_num)
  have sc := key 6 3#32 2 4 rfl (by norm_num) (by norm_num)
  cases fn
  all_goals
    simp only [piNfTabIR, inPoleIR, inIdxIR, ppSgnIR, piNfSigIR, piNfShIR, piNfIdx, env3, Exp.evalP, Env.get]
    unfold ppSgn
    dsimp only
  · rw [← sc]; rfl
  · rw [← sc]; rfl
  · rw [← tan]; rfl

/-- **Off the shell** the program computes what `…_in` does. -/
private theorem pnf_rest (fn : PiFn) (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64)
    {x : Binary64} (h : ¬ piNfIn fn (piAx x)) :
    (((piNfRestIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).1,
      ((piNfRestIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).2.1) =
      inFG fn (inMainG fn rest) (inTiny fn) x := by
  have hax : (piAx x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat _
  have e : (piNfRestIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      if (piAx x).toNat < 2047 * 2 ^ 52 then
        (if (piAx x).toNat < 1075 * 2 ^ 52 then
          (if (piAx x).toNat < 963 * 2 ^ 52 then
            (inTinyIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)
          else (piNfTabIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x))
        else (ppBig fn (piAx x) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)),
          ppBig fn (piAx x) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)), ()))
      else nanEndsIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) := by
    cases fn <;>
    · simp only [piNfRestIR, ppBigIR, env3, Exp.evalP, Env.get, decide_eq_true_eq]
      rfl
  rw [e, hax]
  by_cases hf : Fin64 x
  swap
  · have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra c; exact hf ((fin_iff_word64 x).2 c)
    have := toNatBits_lt64 x
    rw [ite_eq_right (by omega)]
    unfold inFG; dsimp only
    rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl,
      ite_eq_right (by omega)]
    rfl
  have hfw := (fin_iff_word64 x).1 hf
  rw [ite_eq_left (by omega)]
  by_cases big : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52
  swap
  · rw [ite_eq_right big, inFG_big fn _ _ hf (by omega)]
    rfl
  rw [ite_eq_left big]
  by_cases tiny : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
  · rw [ite_eq_left tiny, inFG_tiny fn _ _ hf tiny]
    cases fn <;>
      simp only [inTinyIR, inTiny, tinyZF, env3, Exp.evalP, Env.get, endsSIR_eval, tinyZCallP,
        call_top]
    all_goals rfl
  have h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  rw [ite_eq_right tiny, inFG_main fn _ _ hf h1 big]
  obtain ⟨-, haf, hav, hlo, hhi⟩ :=
    ppFG_main fn (fun _ _ => x) (fun _ => x) hf h1 big
  have q := (pnf_exactW fn hf h1 big).2 h
  rw [pnf_tab _ rfl]
  rw [← hav] at hlo hhi q
  generalize (piNfSig (piAx x) >>> piNfSh fn (piAx x)).toNat = k at q ⊢
  cases fn
  · rw [inMain_sc_exact (by decide) rest _ haf hlo hhi (n := k) q,
      show ((k : ℤ) % 4).toNat = k % 4 by omega]
    rfl
  · rw [inMain_sc_exact (by decide) rest _ haf hlo hhi (n := k) q,
      show ((k : ℤ) % 4).toNat = k % 4 by omega]
    rfl
  · rw [inMain_tan_exact rest _ haf hlo hhi (n := k) q,
      show ((k : ℤ) % 8).toNat = k % 8 by omega]
    rfl

/-- **The interval version in the mode `m`**: on each `x` it is what `…_in` computes, or a strict
enclosure of `f(x)` on a finite `x` off the special points. -/
theorem piInShM_cases {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])} (fn : PiFn) (wE : Nat)
    (title name : String) (m : Mode) (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64)
    {HL : Binary64 → Binary64 × Binary64}
    (he : ∀ x, hl.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = ((HL x).1, (HL x).2, ()))
    {e B : ℝ}
    (near : ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 60 ≤ |val x| → ¬ pifExactPt fn |val x| →
      NearDD (ExecFloat.Binary.ofNatBits wE) (HL x).1 (HL x).2 (pifR fn (val x)) e B)
    (x : Binary64) :
    (piInShFn hl fn wE title name).runM m x = inFG fn (inMainG fn rest) (inTiny fn) x ∨
      (Fin64 x ∧ ¬ pifSpecial fn (val x) ∧
        EnclX ((piInShFn hl fn wE title name).runM m x).1
          ((piInShFn hl fn wE title name).runM m x).2 (pifR fn (val x))) := by
  rw [pnf_run _ _ _ _ _ he _ _ _ rfl rfl]
  by_cases h : piNfIn fn (piAx x)
  swap
  · rw [ite_eq_right h]; exact .inl (pnf_rest fn rest h)
  rw [ite_eq_left h]
  right
  have hax : (piAx x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat _
  have range := h.1
  rw [BitVec.toNat_sub, hax, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at range
  have h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52 := by omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨-, -, hav, hlo, hhi⟩ := ppFG_main fn (fun _ _ => x) (fun _ => x) hf h1 h2
  have hlo' : 1 / 2 ^ 60 ≤ |val x| := by
    rwa [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
  have nq := (pnf_exactW fn hf h1 h2).1.1 h
  have hne : ¬ pifExactPt fn |val x| := by
    cases fn <;> exact fun ⟨n, hn⟩ => nq n hn
  have hns : ¬ pifSpecial fn (val x) := by
    intro s
    refine hne ?_
    cases fn
    · obtain ⟨n, hn⟩ := s
      refine ⟨2 * |n|, ?_⟩
      rw [hn]; push_cast; ring
    · obtain ⟨n, hn⟩ := s
      refine ⟨|2 * n + 1|, ?_⟩
      rw [Int.cast_abs, show ((2 * n + 1 : ℤ) : ℝ) = 2 * val x by rw [hn]; push_cast; ring,
        abs_mul, abs_two]
    · obtain ⟨n, hn⟩ := s
      refine ⟨2 * |n|, ?_⟩
      have : |(n : ℝ)| = 2 * |val x| := by rw [← hn, abs_mul, abs_two]
      push_cast; rw [this]; ring
  have nr := near hf hlo' hne
  obtain ⟨fu, hu⟩ := nr.ub_near
  exact ⟨hf, hns, endsDD_enclX m nr (enclX_trunc (pnf_slow_eval fn x _ hf hlo' hhi hne fu hu))⟩

/-- The same without FMA. -/
theorem piInNfM_cases (T : D1Tab) (fn : PiFn) (wE : Nat)
    (title name : String) (m : Mode) (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64)
    {e B : ℝ}
    (near : ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 60 ≤ |val x| → ¬ pifExactPt fn |val x| →
      NearDD (ExecFloat.Binary.ofNatBits wE) (piNfHL T.ws fn m x).1 (piNfHL T.ws fn m x).2
        (pifR fn (val x)) e B)
    (x : Binary64) :
    (piInNfFn T.ws fn wE title name).runM m x = inFG fn (inMainG fn rest) (inTiny fn) x ∨
      (Fin64 x ∧ ¬ pifSpecial fn (val x) ∧
        EnclX ((piInNfFn T.ws fn wE title name).runM m x).1
          ((piInNfFn T.ws fn wE title name).runM m x).2 (pifR fn (val x))) :=
  piInShM_cases fn wE title name m rest (fun x => piNfHLIR_evalM T.ws fn m _ x) near x

/-! ## The double-doubles -/

/-- What a double-double needs of `x` mod 2 off the exact points. -/
theorem pnf_arg (m : Mode) (fn : PiFn) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hne : ¬ pifExactPt fn |val x|) :
    Fin64 (piArg m x) ∧ (∃ j : ℤ, val x = val (piArg m x) + 2 * j) ∧ |val (piArg m x)| < 2 ^ 27 ∧
      (val (piArg m x) = 0 ∨ 1 / 2 ^ 60 ≤ |val (piArg m x)|) ∧
      ∀ n : ℤ, piNfQ fn * val (piArg m x) ≠ n := by
  obtain ⟨fy, ⟨j, hj⟩, hy, hl⟩ := piArg_spec m hx hlo
  refine ⟨fy, ⟨j, hj⟩, hy, hl, fun n hn => ?_⟩
  have key : ∀ q : ℤ, (q : ℝ) * val (piArg m x) = n → ∃ N : ℤ, (q : ℝ) * |val x| = N := by
    intro q h
    rcases abs_choice (val x) with a | a <;> rw [a]
    · exact ⟨n + 2 * q * j, by rw [hj, mul_add, h]; push_cast; ring⟩
    · exact ⟨-(n + 2 * q * j), by rw [hj, mul_neg, mul_add, h]; push_cast; ring⟩
  cases fn
  · exact hne (by simpa [pifExactPt, piNfQ] using key 2 (by exact_mod_cast hn))
  · exact hne (by simpa [pifExactPt, piNfQ] using key 2 (by exact_mod_cast hn))
  · exact hne (by simpa [pifExactPt, piNfQ] using key 4 (by exact_mod_cast hn))

theorem pnf_pow70 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 70 := by
  rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem piNfHL_near_sin {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|) (hne : ¬ pifExactPt .sin |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wAnE) (piNfHL T.ws .sin m x).1 (piNfHL T.ws .sin m x).2
      (pifR .sin (val x)) (384 / 2 ^ 69) (336 / 2 ^ 69) := by
  obtain ⟨fy, ⟨j, hj⟩, hy, hl, nq⟩ := pnf_arg m .sin hx hlo hne
  have es : Real.sin (Real.pi * val x) = Real.sin (Real.pi * val (piArg m x)) := by
    rw [hj, show Real.pi * (val (piArg m x) + 2 * j) =
      Real.pi * val (piArg m x) + j * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
  obtain ⟨-, val_⟩ := sinpi_near hok hcr m false fy hl hy
  obtain ⟨f1, f2, e1, e2, low⟩ := val_ fun n hn => nq (2 * n) (by
    simp only [piNfQ]; rw [hn]; push_cast; ring)
  have a := of_decodes (w := wAnE) (q := 384 / 2 ^ 69) (by decide +kernel)
  push_cast at a
  change NearDD _ _ _ (Real.sin (Real.pi * val x)) _ _
  rw [es]
  exact ⟨f1, f2, a.1, a.2, by norm_num, by norm_num, by norm_num, e1, e2, pnf_pow70.trans low,
    (Real.abs_sin_le_one _).trans (one_le_zpow₀ (by norm_num) (by norm_num))⟩

theorem piNfHL_near_cos {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|) (hne : ¬ pifExactPt .cos |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wAnE) (piNfHL T.ws .cos m x).1 (piNfHL T.ws .cos m x).2
      (pifR .cos (val x)) (384 / 2 ^ 69) (336 / 2 ^ 69) := by
  obtain ⟨fy, ⟨j, hj⟩, hy, hl, nq⟩ := pnf_arg m .cos hx hlo hne
  have es : Real.cos (Real.pi * val x) = Real.cos (Real.pi * val (piArg m x)) := by
    rw [hj, show Real.pi * (val (piArg m x) + 2 * j) =
      Real.pi * val (piArg m x) + j * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  obtain ⟨-, val_⟩ := cospi_near hok hcr m false fy hl hy
  obtain ⟨f1, f2, e1, e2, low⟩ := val_ fun n hn => nq (2 * n + 1) (by
    simp only [piNfQ]; rw [hn]; push_cast; ring)
  have a := of_decodes (w := wAnE) (q := 384 / 2 ^ 69) (by decide +kernel)
  push_cast at a
  change NearDD _ _ _ (Real.cos (Real.pi * val x)) _ _
  rw [es]
  exact ⟨f1, f2, a.1, a.2, by norm_num, by norm_num, by norm_num, e1, e2, pnf_pow70.trans low,
    (Real.abs_cos_le_one _).trans (one_le_zpow₀ (by norm_num) (by norm_num))⟩

theorem piNfHL_near_tan {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|) (hne : ¬ pifExactPt .tan |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wTanE) (piNfHL T.ws .tan m x).1 (piNfHL T.ws .tan m x).2
      (pifR .tan (val x)) (768 / 2 ^ 69) (673 / 2 ^ 69) := by
  obtain ⟨fy, ⟨j, hj⟩, hy, hl, nq⟩ := pnf_arg m .tan hx hlo hne
  have es : Real.tan (Real.pi * val x) = Real.tan (Real.pi * val (piArg m x)) := by
    rw [hj, show Real.pi * (val (piArg m x) + 2 * j) =
      Real.pi * val (piArg m x) + (2 * j : ℤ) * Real.pi by push_cast; ring,
      Real.tan_add_int_mul_pi]
  obtain ⟨-, -, val_⟩ := tanpi_near hok hcr m false fy hl hy
  obtain ⟨f1, f2, e1, e2, low, up⟩ := val_ (fun n hn => nq (2 * n) (by
    simp only [piNfQ]; push_cast; linarith only [hn])) (piNfHL T.ws .tan m x) rfl
  have a := of_decodes (w := wTanE) (q := 768 / 2 ^ 69) (by decide +kernel)
  push_cast at a
  change NearDD _ _ _ (Real.tan (Real.pi * val x)) _ _
  rw [es]
  refine ⟨f1, f2, a.1, a.2, by norm_num, by norm_num, by norm_num, e1,
    e2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), pnf_pow70.trans low,
    up.trans ?_⟩
  rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

end Mathri.Pi
