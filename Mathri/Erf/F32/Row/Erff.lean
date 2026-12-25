/-
`erff` within `2^p` ulp by binary32 rows (`Mathri.Erf.Row32`, docs/erff.md): 125 cells of either sign,
and from `|x| = 125/32` on `±1`, or NaN for NaN (`erffTail`). `erffRow_spec`: `ErfSpec32 _ p` from the
checks of a table (`ErffRowOK`), with no axiom.
-/
module

public import Mathri.Erf.F32.Row.Spec
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Grid
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Numerics

/-- `±1` for the sign of `x`, or the NaN `x`. -/
def erffTail (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < 0x7f800001 then
    ExecFloat.Binary.ofNatBits ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32) |||
      0x3f800000#32).toNat
  else x

/-- `erffTail` on `[i, s, x]`. -/
def erffTailIR : Exp [.u32, .f32, .f32] .f32 :=
  .ite (.ult (.and (.bits (v# 2)) (.word 0x7fffffff#32)) (.word 0x7f800001#32))
    (.ofBits (.or (.and (.bits (v# 2)) (.word 0x80000000#32)) (.word 0x3f800000#32)))
    (v# 2)

/-- The rows of `erff`, 4 words each. -/
def erffW (T : List (BitVec 32)) : Row32 := ⟨62, 125, 2, T, 4⟩

/-- The program of degree 3. -/
def erffCubFn (f : Bool) (T : List (BitVec 32)) (name : String) : Fn1 :=
  ⟨name, row32IR (magW 4) (magW 4 - 62) 125 (cubIR f 2 T) erffTailIR⟩

/-- The program of degree 1, on the first two words of the same rows. -/
def erffLinFn (f : Bool) (T : List (BitVec 32)) (name : String) : Fn1 :=
  ⟨name, row32IR (magW 4) (magW 4 - 62) 125 (linIR f 2 T) erffTailIR⟩

private theorem tail_eval (i : BitVec 32) (s x : Binary32) :
    erffTailIR.evalP r32Pool (.cons i (.cons s (.cons x .nil))) = erffTail x := by
  simp only [erffTailIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem erffCubFn_run (f : Bool) (T : List (BitVec 32)) (name : String) (x : Binary32) :
    (erffCubFn f T name).run x = (erffW T).fn f Tr.cub 4 erffTail x :=
  row32IR_eval (erffW T) f (by unfold erffW; norm_num) Tr.cub 4
    (fun h i ρ => cubIR_eval (erffW T) f h i ρ) (fun i s => tail_eval i s x)

theorem erffLinFn_run (f : Bool) (T : List (BitVec 32)) (name : String) (x : Binary32) :
    (erffLinFn f T name).run x = (erffW T).fn f Tr.lin 2 erffTail x :=
  row32IR_eval (erffW T) f (by unfold erffW; norm_num) Tr.lin 2
    (fun h i ρ => linIR_eval (erffW T) f h i ρ) (fun i s => tail_eval i s x)

/-- A lower bound of `2^24·ulp y` from one of `|y|`: the end of its binade, from `1/32` on. -/
def up2 (q : ℚ) : ℚ :=
  if 1 / 2 ≤ q then 1 else if 1 / 4 ≤ q then 1 / 2 else if 1 / 8 ≤ q then 1 / 4 else
    if 1 / 16 ≤ q then 1 / 8 else if 1 / 32 ≤ q then 1 / 16 else q

private theorem up2_le {q : ℚ} {y : ℝ} (h : (q : ℝ) ≤ |y|) : (up2 q : ℝ) ≤ 2 ^ 24 * ulp y := by
  have key : ∀ E : ℤ, ∀ r : ℚ, (r : ℝ) = 2 ^ E → r ≤ q → ((2 * r : ℚ) : ℝ) ≤ 2 ^ 24 * ulp y := by
    intro E r hr hq
    have h1 := ulp_ge_pow (v := y) (E := E) (by rw [← hr]; exact ((Rat.cast_le (K := ℝ)).2 hq).trans h)
    rw [zpow_sub₀ (by norm_num), ← hr] at h1
    push_cast
    norm_num at h1 ⊢
    linarith only [h1]
  unfold up2
  split_ifs with k1 k2 k3 k4 k5
  · simpa using key (-1) (1 / 2) (by norm_num) k1
  · exact le_trans (by norm_num) (key (-2) (1 / 4) (by norm_num) k2)
  · exact le_trans (by norm_num) (key (-3) (1 / 8) (by norm_num) k3)
  · exact le_trans (by norm_num) (key (-4) (1 / 16) (by norm_num) k4)
  · exact le_trans (by norm_num) (key (-5) (1 / 32) (by norm_num) k5)
  · have := ulp_ge y
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at this
    linarith only [this, h]

/-- A lower bound of `2^24·ulp (erf y)` for `y` in `[c + a, c + b]`, `c ≠ 0` farther from `0` than `a` and `b`. -/
def erfLow32 (c a b : ℚ) : ℚ :=
  up2 (if 0 < c then (Enclosure.erf (c + a) 60).lo else (Enclosure.erf (-(c + b)) 60).lo)

private theorem erfLow32_le {c a b : ℚ} {x : ℝ} (h1 : a ≤ x - c) (h2 : x - c ≤ b) :
    (erfLow32 c a b : ℝ) ≤ 2 ^ 24 * ulp (erf x) := by
  refine up2_le ?_
  split_ifs with h0
  · have := ((Enclosure.converges_erf (c + a)).contains 60).1
    refine this.trans ((strictMono_erf.monotone ?_).trans (le_abs_self _))
    push_cast; linarith only [h1]
  · have := ((Enclosure.converges_erf (-(c + b))).contains 60).1
    rw [← abs_neg, ← erf_neg]
    refine this.trans ((strictMono_erf.monotone ?_).trans (le_abs_self _))
    push_cast; linarith only [h2]

/-- `±0` lie in a cell and give themselves. -/
def zerosOK (W : Row32) (f : Bool) (t : Tr) (n : ℕ) : Bool :=
  [0, 2 ^ 31].all fun w =>
    decide ((magI 4 W.J (ExecFloat.Binary.ofNatBits w)).toNat < W.N) &&
      decide (ExecFloat.Binary.toNatBits (W.ker f t n (ExecFloat.Binary.ofNatBits w)) = w)

/-- **The checks of a table** for the scheme `t` on `n` words. -/
structure ErffRowOK (f : Bool) (T : List (BitVec 32)) (t : Tr) (n : ℕ) (ρ : ℚ) (p : ℕ) : Prop where
  real : ∀ (h : ℝ) (ws : List ℕ), ws.length = n →
    t.real h (ws.map dq32) = Mathri.Real.pv (ws.map dq32) h
  cells : ∀ i < 125, i ≠ 62 → ∃ C, row32OK (erffW T) t n 0 1 ρ erfLow32 i C = true
  zero : ∀ h : Binary32, Fin32 h → val h ≠ 0 → |val h| ≤ 1 / 32 →
    Fin32 (t.flt32 f h ((erffW T).row n 62#32)) ∧
      |val (t.flt32 f h ((erffW T).row n 62#32)) - erf (val h)| ≤ 2 ^ p * ulp (erf (val h))
  zeros : zerosOK (erffW T) f t n = true
  nonneg : 0 ≤ ρ
  bound : ρ * 2 ^ 24 ≤ 2 ^ p
  two : 2 ≤ p

private theorem one_near : 1 - (Enclosure.erf (125 / 32) 60).lo ≤ 1 / 2 ^ 23 := by decide +kernel

/-- `±1` from `125/32` on. -/
private theorem tail_close {p : ℕ} (hp : 2 ≤ p) {y : ℝ} (hy : 125 / 32 ≤ y) :
    |1 - erf y| ≤ 2 ^ p * ulp (erf y) := by
  have h1 := erf_lt_one y
  have h2 := ((Enclosure.converges_erf (125 / 32)).contains 60).1
  have h3 := (Rat.cast_le (K := ℝ)).2 one_near
  have h4 : erf (125 / 32) ≤ erf y := strictMono_erf.monotone hy
  push_cast at h2 h3
  have h5 := ulp_ge (erf y)
  rw [abs_of_pos (by linarith only [h2, h3, h4] : 0 < erf y),
    show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h5
  have h6 : (4 : ℝ) ≤ 2 ^ p := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp)
  have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ ulp (erf y) by linarith only [h2, h3, h4, h5])
  rw [abs_of_pos (by linarith only [h1])]
  linarith only [h2, h3, h4, h5, h7]

private theorem ulp32_neg' (v : ℝ) : ulp (-v) = ulp v := by
  unfold F32.ulp Formats.BinaryInterchange.Model.ulpAt
  rw [← Formats.Flocq.ulp_abs, abs_neg, Formats.Flocq.ulp_abs]

/-- The tail on a finite `x`. -/
private theorem erffTail_spec {p : ℕ} (hp : 2 ≤ p) {x : Binary32} (hx : Fin32 x)
    (h : 125 / 32 ≤ |val x|) :
    Fin32 (erffTail x) ∧ |val (erffTail x) - erf (val x)| ≤ 2 ^ p * ulp (erf (val x)) := by
  have hw := bits32_lt x
  have hfx := (fin_iff_word x).1 hx
  have hs := val_word_sign x hx
  unfold erffTail
  rw [word_abs_toNat _ hw, ite_eq_left (by omega)]
  have hm : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32 =
      if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0#32 else 0x80000000#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    split_ifs with h
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 31 % 2 = 0 by omega]; rfl
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 31 % 2 = 1 by omega]; rfl
  rw [hm]
  split_ifs with h31
  · obtain ⟨f1, v1⟩ := of_decodes (w := (0#32 ||| 0x3f800000#32).toNat) (q := 1) (by decide +kernel)
    rw [abs_of_nonneg (hs.1 h31)] at h
    refine ⟨f1, ?_⟩
    rw [v1]; push_cast
    exact tail_close hp h
  · obtain ⟨f1, v1⟩ := of_decodes (w := (0x80000000#32 ||| 0x3f800000#32).toNat) (q := -1)
      (by decide +kernel)
    rw [abs_of_nonpos (hs.2.1 (by omega))] at h
    refine ⟨f1, ?_⟩
    have := tail_close hp h
    rw [erf_neg, ulp32_neg'] at this
    rw [v1]; push_cast
    rwa [show -1 - erf (val x) = -(1 - -erf (val x)) by ring, abs_neg]

/-- **`erff` by binary32 rows** keeps `2^p` ulp. -/
theorem erffRow_spec {f : Bool} {T : List (BitVec 32)} {t : Tr} {n : ℕ} {ρ : ℚ} {p : ℕ}
    (h : ErffRowOK f T t n ρ p) : ErfSpec32 ((erffW T).fn f t n erffTail) p := by
  have off : ∀ x : Binary32, ¬ Fin32 x → (erffW T).fn f t n erffTail x = erffTail x := fun x hx =>
    ite_eq_right fun hi => hx (magic_red (Or.inr (Or.inl rfl)) (by unfold erffW; norm_num)
      (by unfold erffW; norm_num) hi).1
  have hzero : ∀ x : Binary32, Fin32 x → val x = 0 → (erffW T).fn f t n erffTail x = x := by
    intro x hx h0
    have hz := h.zeros
    simp only [zerosOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at hz
    have hwz := word_zero hx h0
    have hb := bits32_lt x
    have key : ∀ w, ExecFloat.Binary.toNatBits x = w →
        (magI 4 (erffW T).J (ExecFloat.Binary.ofNatBits w)).toNat < (erffW T).N ∧
          ExecFloat.Binary.toNatBits ((erffW T).ker f t n (ExecFloat.Binary.ofNatBits w)) = w →
        (erffW T).fn f t n erffTail x = x := by
      intro w hw ⟨h1, h2⟩
      rw [← hw, ExecFloat.Binary.ofNatBits_toNatBits] at h1 h2
      unfold Row32.fn
      rw [show (erffW T).w = 4 from rfl]
      rw [ite_eq_left h1, ← ExecFloat.Binary.ofNatBits_toNatBits ((erffW T).ker f t n x), h2,
        ExecFloat.Binary.ofNatBits_toNatBits]
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨
      ExecFloat.Binary.toNatBits x = 2 ^ 31) with e | e
    · exact key _ e hz.1
    · exact key _ e hz.2
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, hzero⟩
  · rw [zpow_natCast]
    by_cases h0 : val x = 0
    · rw [hzero x hx h0, h0, erf_zero, sub_zero, abs_zero]
      exact ⟨hx, mul_nonneg (by positivity) (le_trans (by positivity) (ulp_ge _))⟩
    unfold Row32.fn
    split_ifs with hi
    · by_cases h62 : (magI 4 (erffW T).J x).toNat = 62
      · obtain ⟨-, -, -, hd, hf, hv⟩ := magic_red (k := 4) (J := (erffW T).J) (N := (erffW T).N)
          (Or.inr (Or.inl rfl)) (by unfold erffW; norm_num) (by unfold erffW; norm_num) hi
        have hc : ((((magI 4 (erffW T).J x).toNat : ℤ) - (erffW T).J : ℤ) : ℝ) / 2 ^ 4 = 0 := by
          rw [h62]; unfold erffW; norm_num
        rw [hc, sub_zero] at hd hv
        have hib : magI 4 (erffW T).J x = 62#32 := by
          apply BitVec.eq_of_toNat_eq; rw [h62]; rfl
        have := h.zero _ hf (by rw [hv]; exact h0) (by rw [hv]; exact hd.trans (by norm_num))
        unfold Row32.ker
        rw [show (erffW T).w = 4 from rfl]
        rw [hib]
        rwa [hv] at this
      · obtain ⟨C, hC⟩ := h.cells _ hi h62
        obtain ⟨yf, a, b, ha, hb, hy⟩ := row32_cell f h.real rfl (by unfold erffW; norm_num)
          (by unfold erffW; norm_num) hi hC
        push_cast at hy
        rw [zero_add, one_mul] at hy
        have hl := erfLow32_le ha hb
        have h0' : (0 : ℝ) ≤ ρ := by exact_mod_cast h.nonneg
        have hb' : (ρ : ℝ) * 2 ^ 24 ≤ 2 ^ p := by
          have := (Rat.cast_le (K := ℝ)).2 h.bound; push_cast at this; exact this
        have hu : 0 ≤ ulp (erf (val x)) := le_trans (by positivity) (ulp_ge _)
        have k1 := mul_le_mul_of_nonneg_left hl h0'
        have k2 := mul_le_mul_of_nonneg_right hb' hu
        exact ⟨yf, by linarith only [hy, k1, k2]⟩
    · refine erffTail_spec h.two hx ?_
      by_contra hc
      exact hi (magic_lt hx (not_le.1 hc))
  · rw [off x (nan_not_fin hx)]
    unfold erffTail
    rw [word_abs_toNat _ (bits32_lt x), ite_eq_right (by
      have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800001 := fun hc => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc with e | e
        · have hb := bits32_lt x
          exact nan_not_fin hx ((fin_iff_word x).2 (by omega))
        · have hb := bits32_lt x
          have hd : ExecFloat.Binary.toNatBits x = 0x7f800000 ∨
              ExecFloat.Binary.toNatBits x = 0xff800000 := by omega
          rw [← ExecFloat.Binary.ofNatBits_toNatBits x] at hx
          rcases hd with d | d <;> rw [d] at hx <;> revert hx <;> decide
      exact h1)]
    exact hx
  · rw [off _ (by decide)]; decide
  · rw [off _ (by decide)]; decide

end Mathri.Erf
