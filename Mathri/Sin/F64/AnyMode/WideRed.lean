/-
The reduction with FMA in any rounding mode `m`, on all of `2^-27 ≤ |x| < 2^1024`: Cody–Waite
(`Mathri.Sin.anRR`) below `2^29`, and from there Payne–Hanek on `|x|` (`wPH`), whose index and remainder
are negated for a negative `x`. `wRedM_ok` gives what the kernels ask, relative to
`|sin x|` or `|cos x|`; `wRedIR` is the program.
-/
module

public import Mathri.Sin.F64.AnyMode.PHVec
public import Mathri.Sin.F64.AnyMode.PHF
public import Mathri.Sin.F64.AnyMode.Fn
public import Mathri.Sin.F64.AnyMode.Spec
public import Mathri.Sin.F64.FnIR
public import Mathri.Promise.Alt64
import Mathri.Sin.F64.AnyMode.PHVecSpec
import Mathri.Sin.F64.CR.Quick
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `(k, rh, rl)` below `2^29`. -/
noncomputable def anCWM (m : Mode) (x : Binary64) : BitVec 32 × Binary64 × Binary64 :=
  ((near36B (anS m x) >>> 16).setWidth 32, (anRR m (near36K m (anS m x)) x).1,
    (anRR m (near36K m (anS m x)) x).2)

/-- Payne–Hanek on `|x|`: on integers (`anPHFM`), or in binary64 (`phFM`) for a vector (`vec`), where it takes less
than half the time; in scalar code the integers, with their 128-bit products, have the lower latency. -/
noncomputable def wPH (vec : Bool) (m : Mode) (x : Binary64) : BitVec 32 × Binary64 × Binary64 :=
  if vec then phFM phfT m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
  else phRG m (anPHFM m) x

private theorem wPH_spec (vec : Bool) (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ 29 ≤ |val x|) :
    ∃ K : ℤ, ((wPH vec m x).1.toNat : ℤ) % 256 = K % 256 ∧
      Fin64 (wPH vec m x).2.1 ∧ Fin64 (wPH vec m x).2.2 ∧
      |(|val x|) - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (wPH vec m x).2.1| ≤ 1 / 80 ∧
      |val (wPH vec m x).2.2| ≤ 1 / 2 ^ 40 * |(|val x|) - K * Real.pi / 128| + 3 / 5 / 2 ^ 76 ∧
      (val (wPH vec m x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (wPH vec m x).2.1|) ∧
      |val (wPH vec m x).2.1 + val (wPH vec m x).2.2 - (|val x| - K * Real.pi / 128)| ≤
        1 / 2 ^ 68 * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 128 := by
  cases vec
  · obtain ⟨K, a1, a2, a3, a4, a5, a6, a7, a8⟩ := phRG_spec m (anPHFM_ok m) hx (le_trans (by norm_num) hlo)
    exact ⟨K, a1, a2, a3, a4, a5,
      a6.trans (by linarith only [abs_nonneg (|val x| - K * Real.pi / 128)]), a7, a8⟩
  · obtain ⟨K, a1, a2, a3, a4, a5, a6, a7, a8⟩ := phFM_spec m hx hlo
    exact ⟨K, a1, a2, a3, a4, a5, a6.trans (by linarith only []), a7, a8⟩

/-- `(k, rh, rl)` of any finite `x`. -/
noncomputable def wRedM (vec : Bool) (m : Mode) (x : Binary64) : BitVec 32 × Binary64 × Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x41c0000000000000#64).toNat then anCWM m x
  else
    (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
        (wPH vec m x).1 else 0#32 - (wPH vec m x).1,
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
        (wPH vec m x).2.1 else -(wPH vec m x).2.1,
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
        (wPH vec m x).2.2 else -(wPH vec m x).2.2)

/-- What the kernel asks of `(i, rh, rl)` near `r = X - K·π/128`, for a value `s`, `|s| ≥ 2^-61`. -/
structure WRed (R : BitVec 32 × Binary64 × Binary64) (X : ℝ) (K : ℤ) : Prop where
  idx : (R.1.toNat : ℤ) % 256 = K % 256
  frh : Fin64 R.2.1
  frl : Fin64 R.2.2
  hr : |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)
  hh : |val R.2.1| ≤ 1 / 80
  hrh0 : val R.2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val R.2.1|
  hρ1 : |val R.2.1 + val R.2.2| ≤ 1 / 81
  /-- Against any `s` that is not small beside the reduced argument and beside `X`. -/
  rel : ∀ s : ℝ, 99 / 100 * |X - K * Real.pi / 128| ≤ |s| → 1 / 2 ^ 70 ≤ |s| → (|X| < 2 ^ 29 → |X| ≤ 2 ^ 84 * |s|) →
    (2 ^ 29 ≤ |X| → 1 / 2 ^ 61 ≤ |s|) →
    |val R.2.1 + val R.2.2 - (X - K * Real.pi / 128)| ≤ 8 / 2 ^ 69 * |s| ∧ |val R.2.2| ≤ 1 / 2 ^ 15 * |s|

/-- **The reduction in any mode.** -/
theorem wRedM_ok (vec : Bool) (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    ∃ K : ℤ, WRed (wRedM vec m x) (val x) K := by
  have c3 : (0x41c0000000000000#64).toNat = 1052 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  unfold wRedM
  rw [F64.word64_abs_toNat, c3, hux, c4]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1052 * 2 ^ 52
  · simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1052) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1052 : ℕ) - 1023 : ℤ) = 2 ^ 29 by norm_num] at hhi
    obtain ⟨-, -, ⟨fMK, vMK⟩, -⟩ := crRed_consts
    push_cast at vMK
    obtain ⟨fC, vC⟩ := wSh36_val
    have hp : |val x * (5734161139222659 / 140737488355328)| ≤ 2 ^ 35 - 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)]
      linarith only [hhi]
    obtain ⟨fs, vs⟩ := fmaM_val m hx fMK fC (by
      rw [vMK, vC]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 103079215104)]; linarith only [hp, big])
    rw [vMK, vC] at vs
    obtain ⟨K, hidx, fk, vk, hKp, hKb⟩ := near36_spec m fs hp vs
    obtain ⟨frh, frl, hr, hh, hrh0, hρ1, hL, hred⟩ := anRR_spec m hx hhi hlo fk vk hKb hKp
    have hKx : |(K : ℝ)| ≤ 82 * |val x| := by
      by_cases hK0 : K = 0
      · rw [hK0, Int.cast_zero, abs_zero]; positivity
      have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
      have h := abs_sub_abs_le_abs_sub (K : ℝ) (val x * (5734161139222659 / 140737488355328))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h
      linarith only [h, hKp, hK1]
    refine ⟨K, ?_, frh, frl, hr, hh, hrh0, hρ1, fun s hge hs1 hs2 _ => ?_⟩
    · change ((near36B (anS m x) >>> 16).toNat : ℤ) % 2 ^ 32 = _ at hidx
      change ((((near36B (anS m x) >>> 16).setWidth 32).toNat : ℕ) : ℤ) % 256 = _
      rw [BitVec.toNat_setWidth]
      omega
    · have hs2 := hs2 hhi
      have hs0 := abs_nonneg s
      unfold anCWM anS
      constructor
      · linarith only [hred, hge, hKx, hs1, hs2, hs0]
      · linarith only [hL, hge, hKx, hs1, hs2, hs0]
  · simp only [hc, ↓reduceIte]
    obtain ⟨h29, hpos, hneg⟩ := le_abs_of_word hx (T := 1052) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1052 : ℕ) - 1023 : ℤ) = 2 ^ 29 by norm_num] at h29
    have hP := wPH_spec vec m hx h29
    generalize wPH vec m x = P at hP ⊢
    obtain ⟨i, rh, rl⟩ := P
    dsimp only at hP ⊢
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := hP
    have hpi := Real.pi_lt_d2
    have key : ∀ {h l r : ℝ}, |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) → |h + l - r| ≤ 1 / 2 ^ 68 * |r| + 1 / 2 ^ 128 →
        |l| ≤ 1 / 2 ^ 40 * |r| + 3 / 5 / 2 ^ 76 → |h + l| ≤ 1 / 81 ∧ ∀ s : ℝ, 99 / 100 * |r| ≤ |s| →
          1 / 2 ^ 61 ≤ |s| → |h + l - r| ≤ 8 / 2 ^ 69 * |s| ∧ |l| ≤ 1 / 2 ^ 15 * |s| := by
      intro h l r h1 h2 h3
      have a := abs_le_of_sub h2
      refine ⟨by linarith only [a, h1, hpi], fun s s1 s2 => ?_⟩
      have := abs_nonneg s
      constructor
      · linarith only [h2, s1, s2, this]
      · linarith only [h3, s1, s2, this]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · simp only [hs, ↓reduceIte]
      rw [abs_of_nonneg (hpos hs)] at hr hl hred
      obtain ⟨k1, k2⟩ := key hr hred hl
      exact ⟨K, hidx, frh, frl, hr, hh, hrh0, k1, fun s s1 _ _ s4 => k2 s s1 (s4 h29)⟩
    · simp only [hs, ↓reduceIte]
      have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
      have e : |val x| - K * Real.pi / 128 = -(val x - ((-K : ℤ) : ℝ) * Real.pi / 128) := by
        rw [hn]; push_cast; ring
      rw [e, abs_neg] at hr hl hred
      have hred' : |val (-rh) + val (-rl) - (val x - ((-K : ℤ) : ℝ) * Real.pi / 128)| ≤
          1 / 2 ^ 68 * |val x - ((-K : ℤ) : ℝ) * Real.pi / 128| + 1 / 2 ^ 128 := by
        rw [val_neg frh, val_neg frl, ← abs_neg]
        refine le_trans (le_of_eq ?_) hred
        congr 1; ring
      obtain ⟨k1, k2⟩ := key hr hred' (by rwa [val_neg frl, abs_neg])
      refine ⟨-K, ?_, neg_fin frh, neg_fin frl, hr, ?_, ?_, k1, fun s s1 _ _ s4 => k2 s s1 (s4 h29)⟩
      · change (((0#32 - i).toNat : ℕ) : ℤ) % 256 = _
        rw [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]
        have := i.isLt
        omega
      · change |val (-rh)| ≤ _
        rwa [val_neg frh, abs_neg]
      · change val (-rh) = 0 ∨ _ ≤ |val (-rh)|
        rwa [val_neg frh, abs_neg, neg_eq_zero]

/-! ## The program -/

/-- `anCWM`, in the context `[ax, ux, x]`. -/
def anCWMIR : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]) :=
  .note (.rem "Reduction, in any rounding mode: x = k*pi/128 + rh + rl. s = x*128/pi + 1.5*2^36 \
      keeps 16 bits below the integer part; k rounds it to nearest on its word b.") <|
    .let_ "s" (.fma64 (v# 2) (.f64 wMK) (.f64 wSh36))
  (.let_ "b" (.iadd (.bits64 (v# 0)) (.word (0x8000#64)))
  (.let_ "kf" (.sub64 (.ofBits64 (.and (v# 0) (.word (0xffffffffffff0000#64)))) (.f64 wSh36))
  (.note (.rem "pi/128 = P1 + P2 + P3: r1 = x - k*P1 (exact), k*P2 = w + we (exact).") <|
    .let_ "r1" (.fma64 (v# 0) (.f64 wNP1) (v# 5))
  (.let_ "w" (.mul64 (v# 1) (.f64 wP2))
  (.let_ "we" (.fma64 (v# 2) (.f64 wP2) (.neg64 (v# 0)))
  (.let_ "rh" (.sub64 (v# 2) (v# 1))
  (.let_ "rl" (.sub64 (.sub64 (.sub64 (v# 3) (v# 0)) (v# 2)) (.fma64 (v# 4) (.f64 wP3) (v# 1)))
    (.tcons (.trunc (.shr (v# 6) 16)) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))))))

/-- `wPH`, in the context `[ax, …]`. -/
def wPHIR (vec : Bool) {Γ : List Ty} : Exp (.u64 :: Γ) (.tup [.u32, .f64, .f64]) :=
  if vec then phFIR phfT else d1PHRIR

/-- The C name of `wRedIR`. -/
def wRedName (vec : Bool) : String := if vec then "trig64_any_wide_redv" else "trig64_any_wide_red"

/-- `wRedM`, in the context `[ax, ux, x]`. -/
def wRedIR (vec : Bool) : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]) :=
  .ite (.expect (.ult (v# 0) (.word (0x41c0000000000000#64))) true) anCWMIR
    (.unpack (names := ["i", "rh", "rl"]) (ts := [.u32, .f64, .f64]) (wPHIR vec)
      -- [rl, rh, i, ax, ux, x]
      (.note (.rem "That was on |x|: negate the index and the remainder for x < 0.") <|
       .let_ "ni" (.isub (.word 0#32) (v# 2))
      (.let_ "nrh" (.neg64 (v# 2))
      (.let_ "nrl" (.neg64 (v# 2))
        (.tcons (.ite (.ult (v# 7) (.word (0x8000000000000000#64))) (v# 5) (v# 2))
        (.tcons (.ite (.ult (v# 7) (.word (0x8000000000000000#64))) (v# 4) (v# 1))
        (.tcons (.ite (.ult (v# 7) (.word (0x8000000000000000#64))) (v# 3) (v# 0)) .tnil)))))))

private theorem w_ite3 {c : Prop} [Decidable c] {A B C : Type} (p q : A × B × C) :
    (if c then (p.1, p.2.1, p.2.2, ()) else (q.1, q.2.1, q.2.2, ()) : A × B × C × Unit) =
      ((if c then p else q).1, (if c then p else q).2.1, (if c then p else q).2.2, ()) := by
  split_ifs <;> rfl

private theorem anCWMIR_evalM (m : Mode) (x : Binary64) (ax ux : BitVec 64) :
    anCWMIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      ((anCWM m x).1, (anCWM m x).2.1, (anCWM m x).2.2, ()) := by
  simp only [anCWMIR, Exp.evalM, Env.get, anCWM, anRR, anS, near36K, near36B]

set_option maxRecDepth 100000 in
private theorem wPHIR_evalM (vec : Bool) (m : Mode) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (wPHIR vec (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) ρ) =
      ((wPH vec m x).1, (wPH vec m x).2.1, (wPH vec m x).2.2, ()) := by
  cases vec
  · change (d1PHRIR (Γ := Γ)).evalM _ _ _ = ((phRG m (anPHFM m) x).1, (phRG m (anPHFM m) x).2.1, (phRG m (anPHFM m) x).2.2, ())
    simp only [d1PHRIR, Exp.evalM, Env.pushT, Env.get]
    rfl
  · exact phFIR_evalM phfT m _ ρ

/-- **The program computes `wRedM` in every mode.** -/
theorem wRedIR_evalM (vec : Bool) (m : Mode) (x : Binary64) :
    (wRedIR vec).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      ((wRedM vec m x).1, (wRedM vec m x).2.1, (wRedM vec m x).2.2, ()) := by
  rw [wRedM, ← w_ite3, wRedIR]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, anCWMIR_evalM, wPHIR_evalM, Env.pushT,
    List.reverseAux]

end Mathri.Sin
