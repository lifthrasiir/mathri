/-
The binary64 `sin` without FMA with a Cody–Waite reduction, for the `pN` kernels:

    ux = bits(x); ax = ux & 0x7fff…
    ax not finite        → NaN
    |x| < 2^-26          → x                                        (`d1_tiny`)
    |x| < 64             → kernel(k, rh, rl) of Cody–Waite without FMA   (`NfCWOK`)
    otherwise            → ±kernel(k, rh, rl) of Payne–Hanek on |x|     (`nfPH_spec`)

The faithful program without FMA (`nfSinG`) runs Payne–Hanek on every input.
-/
module

public import Mathri.Sin.F64.NoFma.CW
public import Mathri.Sin.F64.NoFma.FnIR
import Mathri.F64.Word
import Mathri.Sin.F64.Core

@[expose] public section

namespace Mathri.NoFma

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats

/-- The whole function, for a Cody–Waite reduction `cw` (`NfCWOK`) and a kernel `ker` (`D1KerOK`). -/
def nfCSinG (cw : Binary64 → Binary64 × Binary64 × Binary64)
    (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x7ff0000000000000#64).toNat then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3e50000000000000#64).toNat then x
    else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x4050000000000000#64).toNat then
      ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cw x).1)).setWidth 32)
        (cw x).2.1 (cw x).2.2
    else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
      ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2
    else -ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- Payne–Hanek's facts on `|x| ≥ 2^-26`, as a kernel takes them at `ε ≥ 2^-62`. -/
theorem nfPH_ker {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) {ε : ℝ}
    (hε : 1 / 2 ^ 62 ≤ ε) :
    ∃ K : ℤ, ((nfPHR x).1.toNat : ℤ) % 256 = K % 256 ∧ Fin64 (nfPHR x).2.1 ∧ Fin64 (nfPHR x).2.2 ∧
      |(|val x|) - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (nfPHR x).2.1| ≤ 1 / 80 ∧
      |val (nfPHR x).2.2| ≤ 1 / 2 ^ 50 * |val (nfPHR x).2.1| + 1 / 2 ^ 70 ∧
      (val (nfPHR x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (nfPHR x).2.1|) ∧
      |val (nfPHR x).2.1 + val (nfPHR x).2.2 - (|val x| - K * Real.pi / 128)| ≤
        ε * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 125 := by
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfPH_spec hx hlo
  refine ⟨K, hidx, frh, frl, hr, hh, ?_, hrh0, ?_⟩
  · have := abs_nonneg (val (nfPHR x).2.1); linarith
  · have := abs_nonneg (|val x| - K * Real.pi / 128)
    have := mul_le_mul_of_nonneg_right hε this
    linarith

/-- The kernel's index word of a Cody–Waite reduction. -/
theorem cw_idx {cw : Binary64 → Binary64 × Binary64 × Binary64} {x : Binary64} {K : ℤ}
    (h : (ExecFloat.Binary.toNatBits (cw x).1 : ℤ) % 256 = K % 256) :
    (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cw x).1)).setWidth 32).toNat : ℤ) % 256 =
      K % 256 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := toNatBits_lt64 (cw x).1
  omega

set_option maxRecDepth 10000 in
/-- **The model is a `sin` within `2^p` ulps** for every kernel within `2^p` ulps, from a
Cody–Waite reduction at least as precise as the kernel asks, `ε ≥ 2^-62`. -/
theorem nfCSinG_spec {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε : ℝ} (hcw : NfCWOK cw ε)
    (hk : D1KerOK ker p ε) (hε : 1 / 2 ^ 62 ≤ ε) (hp : 0 ≤ p) : SinSpec64 (nfCSinG cw ker) p := by
  have hp1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have hax : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    intro x
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hux : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := fun x => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have c3 : (0x4050000000000000#64).toNat = 1029 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  have e7 : (2 : ℝ) ^ ((1029 : ℕ) - 1023 : ℤ) = 64 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    unfold nfCSinG
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    rw [hax, c1, c2, c3, hux, c4]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
    · -- tiny
      simp only [ht, ↓reduceIte]
      have := abs_lt_of_word hx (T := 997) (by norm_num) (by omega)
      rw [e26] at this
      have ht := d1_tiny this
      have hu : 0 ≤ ulp (Real.sin (val x)) := (abs_nonneg _).trans ht
      exact ⟨hx, ht.trans (le_mul_of_one_le_left hu hp1)⟩
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [e26] at hlo
    have hlow := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
    by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1029 * 2 ^ 52
    · -- Cody–Waite
      simp only [hc, ↓reduceIte]
      have hhi := abs_lt_of_word hx (T := 1029) (by norm_num) (by omega)
      rw [e7] at hhi
      obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := hcw hx (le_trans (by norm_num) hlo) (hhi.trans (by norm_num))
      exact hk (K := K) (cw_idx hidx) frh frl hh hl hrh0 (r := val x - K * Real.pi / 128)
        (by congr 1; ring) hr hred hlow
    -- Payne–Hanek
    simp only [hc, ↓reduceIte]
    obtain ⟨-, hpos, hneg⟩ := le_abs_of_word hx (T := 997) (by norm_num) (by omega)
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfPH_ker hx hlo hε
    have hlow' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
      rcases abs_choice (val x) with h | h <;> rw [h]
      · exact hlow
      · rw [Real.sin_neg, abs_neg]; exact hlow
    obtain ⟨hf, he⟩ := hk hidx frh frl hh hl hrh0 (X := (|val x|))
      (r := |val x| - K * Real.pi / 128) (by congr 1; ring) hr hred hlow'
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · simp only [hs, ↓reduceIte]
      rw [abs_of_nonneg (hpos hs)] at he
      exact ⟨hf, he⟩
    · simp only [hs, ↓reduceIte]
      have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
      rw [hn, Real.sin_neg] at he
      refine ⟨neg_fin hf, ?_⟩
      rw [val_neg hf, ← ulp_neg, show -val (ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2) -
        Real.sin (val x) = -(val (ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2) -
          -Real.sin (val x)) by ring, abs_neg]
      exact he
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    unfold nfCSinG
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1]
    simp only [hf1, ↓reduceIte]
    decide
  · -- zeros
    unfold nfCSinG
    have hfw := (fin_iff_word64 x).1 hx
    have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 := by
      by_contra hc
      have := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
      rw [h0, abs_zero] at this
      have : (0 : ℝ) < 2 ^ ((997 : ℕ) - 1023 : ℤ) := two_zpow_pos _
      linarith
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1, c2]
    simp only [hf1, ht, ↓reduceIte]

/-! ## The program -/

/-- Cody–Waite without FMA (`nfCWF`), then the kernel, in the context `[ax, ux, x]`. -/
def nfCWIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "Cody-Waite reduction without FMA, |x| < 64: x = k*pi/128 + rh + rl.") <|
    .let_ "kf0" (.add64 (.mul64 (v# 2) (.f64 wMK)) (.f64 wC))
  (.note (.rem "kf = round(x*128/pi) as a double; the shifter leaves k in the low bits of kf0.") <|
    .let_ "kf" (.sub64 (v# 0) (.f64 wC))
  (.note (.rem "Subtract kf*pi/128 in pieces of the constant.") <|
    .let_ "r1" (.sub64 (v# 4) (.mul64 (v# 0) (.f64 wCW1)))
  (.let_ "w" (.mul64 (v# 1) (.f64 wCW2))
  (.let_ "k" (.trunc (.bits64 (v# 3)))
  (.let_ "rh" (.sub64 (v# 2) (v# 1))
  (.let_ "rl" (.sub64 (.sub64 (.sub64 (v# 3) (v# 0)) (v# 2)) (.mul64 (v# 4) (.f64 wCW3)))
    (kerIR)))))))

theorem nfCWIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) :
    D1CWIR (nfCWIR kerIR) nfCWF ker := by
  intro ax ux x
  simp only [nfCWIR, Exp.evalP, Env.get]
  rw [hk]
  rfl

/-- The short Cody–Waite without FMA (`nfCWF5`), then the kernel, in the context `[ax, ux, x]`. -/
def nfCW5IR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "Short Cody-Waite reduction without FMA, |x| < 64: x = k*pi/128 + rh + rl, rl \
      without the rounding error of rh.") <|
    .let_ "kf0" (.add64 (.mul64 (v# 2) (.f64 wMK)) (.f64 wC))
  (.note (.rem "kf = round(x*128/pi) as a double; the shifter leaves k in the low bits of kf0.") <|
    .let_ "kf" (.sub64 (v# 0) (.f64 wC))
  (.note (.rem "Subtract kf*pi/128 in pieces of the constant.") <|
    .let_ "r1" (.sub64 (v# 4) (.mul64 (v# 0) (.f64 wCW1)))
  (.let_ "w" (.mul64 (v# 1) (.f64 wCW2))
  (.let_ "k" (.trunc (.bits64 (v# 3)))
  (.let_ "rh" (.sub64 (v# 2) (v# 1))
  (.let_ "rl" (.neg64 (.mul64 (v# 4) (.f64 wCW3)))
    (kerIR)))))))

theorem nfCW5IR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) :
    D1CWIR (nfCW5IR kerIR) nfCWF5 ker := by
  intro ax ux x
  simp only [nfCW5IR, Exp.evalP, Env.get]
  rw [hk]
  rfl

/-- The whole program, for a Cody–Waite program (with its kernel) and a kernel program. -/
def nfCIR (cwIR : Exp [.u64, .u64, .f64] .f64)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.note (.rem "ax: the bits of |x|.") <| .let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.ult (v# 0) (.word (0x7ff0000000000000#64))) (.ite (.ult (v# 0) (.word (0x3e50000000000000#64)))
      (.note (.rem "|x| < 2^-26: the result is x.") (.flag .underflow (v# 2) (v# 2)))
      (.note (.rem "\nBelow |x| = 64 Cody-Waite reduction, else Payne-Hanek; then the kernel.") <|
       .ite (.ult (v# 0) (.word (0x4050000000000000#64))) (cwIR) (nfPHIR kerIR)))
      (.note (.rem "\nInfinity or NaN: the result is NaN.")
        (.flag .invalid (v# 2) (.ofBits64 (.word (0x7ff8000000000000#64)))))))

/-- The function of a Cody–Waite program and a kernel program. -/
def nfCFn (name : String) (cwIR : Exp [.u64, .u64, .f64] .f64)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) : Fn1D :=
  ⟨name, nfCIR cwIR kerIR⟩

theorem nfCFn_run {cwIR : Exp [.u64, .u64, .f64] .f64}
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {cw : Binary64 → Binary64 × Binary64 × Binary64} {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hc : D1CWIR cwIR cw ker) (hk : D1KerIR kerIR ker) (name : String) (x : Binary64) :
    (nfCFn name cwIR kerIR).run x = nfCSinG cw ker x := by
  unfold nfCFn Fn1D.run Exp.eval nfCIR
  simp only [Exp.evalP, Env.get, nfPHIR_eval hk, decide_eq_true_eq]
  rw [hc]
  rfl

/-- **The program is a `sin` within `2^p` ulps** for a kernel within `2^p` ulps and a Cody–Waite
reduction as precise as it asks. -/
theorem nfCFn_spec {cwIR : Exp [.u64, .u64, .f64] .f64}
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {cw : Binary64 → Binary64 × Binary64 × Binary64} {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    {p : ℤ} {ε : ℝ} (hc : D1CWIR cwIR cw ker) (hk : D1KerIR kerIR ker) (hcw : NfCWOK cw ε)
    (hok : D1KerOK ker p ε) (hε : 1 / 2 ^ 62 ≤ ε) (hp : 0 ≤ p) (name : String) :
    SinSpec64 (nfCFn name cwIR kerIR).run p := by
  have e : (nfCFn name cwIR kerIR).run = nfCSinG cw ker := funext (nfCFn_run hc hk name)
  rw [e]; exact nfCSinG_spec hcw hok hε hp

end Mathri.NoFma
