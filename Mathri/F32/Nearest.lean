/-
The reduction of a binary32 argument to a multiple of `2^-s` in every rounding mode, as two
operations of `c/prelude.h` (`Mathri.IR.Prim`). In round-to-nearest `x + C - C` with
`C = 1.5·2^(23-s)` gives the nearest multiple of `2^-s`; in another mode it gives the next one below or
above. The processors have an instruction that rounds to nearest whatever the mode (`frintn`,
`roundss` with its rounding in the instruction), and with it

* `mathri_nearf(x, s)` (`nearF s x`) is that multiple `k·2^-s`, a zero with the sign of `x`;
* `mathri_neari(x, s)` (`nearI s x`) is `k mod 128`.

Their meaning is given by the sum in round-to-nearest, for `|x| < 2^(22-s)`. Beyond, where no program
may use the result, it is a constant nothing is known of (`nearOutF`, `nearOutI`): the processors differ
there.

`near_spec` is what a reduction needs, and `near_sub` that the remainder `x - k·2^-s` is exact in
every mode.
-/
module

public import Mathri.IR.Prims
public import Mathri.IR.Mode
public import Mathri.F32.Ops
public import Mathri.F32.Word
import Mathri.F32.Step
import Mathri.F32.EFT
import Mathri.F32.Decode
import Mathri.F32.Sign
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Prim wordF)

/-- The results outside the range. -/
opaque nearOutF : ℕ → Binary32 → Binary32
opaque nearOutI : ℕ → Binary32 → BitVec 32

/-- `1.5·2^(23-s)`. -/
def nearC (s : ℕ) : ℕ := (150 - s) * 2 ^ 23 + 2 ^ 22

/-- The word of `2^(22-s)`. -/
def nearEnd (s : ℕ) : ℕ := (149 - s) * 2 ^ 23

/-- `|x| < 2^(22-s)`. -/
def nearIn (s : ℕ) (x : Binary32) : Bool :=
  decide ((wordF x &&& 0x7fffffff#32).toNat < nearEnd s)

/-- `x + C`, to nearest. -/
def nearK (s : ℕ) (x : Binary32) : Binary32 := x + ExecFloat.Binary.ofNatBits (nearC s)

/-- The nearest multiple of `2^-s`, with the sign of `x`. -/
def nearF (s : ℕ) (x : Binary32) : Binary32 :=
  if nearIn s x then
    sgnOr (ExecFloat.Binary.abs (nearK s x - ExecFloat.Binary.ofNatBits (nearC s))) (wordF x)
  else nearOutF s x

/-- The nearest multiple of `2^-s`, divided by `2^-s`, modulo 128. -/
def nearI (s : ℕ) (x : Binary32) : BitVec 32 :=
  if nearIn s x then wordF (nearK s x) &&& 127#32 else nearOutI s x

/-- `mathri_nearf(x, s)`. -/
def nearfP (s : ℕ) : Prim [.f32] .f32 where
  name := "nearf"
  imms := [s]
  sem := fun (x, _) => nearF s x

/-- `mathri_neari(x, s)`. -/
def neariP (s : ℕ) : Prim [.f32] .u32 where
  name := "neari"
  imms := [s]
  sem := fun (x, _) => nearI s x

/-! ## What they compute -/

private theorem c_dec {s : ℕ} (hs : s = 6 ∨ s = 7) :
    Fin32 (ExecFloat.Binary.ofNatBits (nearC s) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (nearC s) : Binary32) = ((12582912 : ℤ) : ℝ) * 2 ^ (-(s : ℤ)) := by
  rcases hs with rfl | rfl
  · obtain ⟨a, b⟩ := of_decodes (w := 0x48400000) (q := 196608) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩
  · obtain ⟨a, b⟩ := of_decodes (w := 0x47c00000) (q := 98304) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩

theorem nearIn_iff {s : ℕ} (hs : s = 6 ∨ s = 7) {x : Binary32} (hx : Fin32 x) :
    nearIn s x = true ↔ |val x| < 2 ^ (22 - s) := by
  have hc : 2 ^ 23 ≤ nearEnd s := by rcases hs with rfl | rfl <;> decide
  have e : wordAbs32 (nearEnd s) = 2 ^ (22 - s) := by
    rcases hs with rfl | rfl <;> norm_num [wordAbs32, nearEnd]
  rw [nearIn, decide_eq_true_eq, show wordF x = wordOf x from rfl, ax_toNat, ← e]
  obtain ⟨a, b, d⟩ := word_cmp32 hx hc
  refine ⟨a, fun h => ?_⟩
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) (nearEnd s) with e | e | e
  · exact e
  · exact absurd h (b e).not_lt
  · exact absurd h (d e).not_gt

/-- **The reduction**: `nearF s x = K·2^-s` with `K` nearest to `x·2^s`, and `nearI s x = K mod 128`. -/
theorem near_spec {s : ℕ} (hs : s = 6 ∨ s = 7) {x : Binary32} (hx : Fin32 x)
    (hb : |val x| < 2 ^ (22 - s)) :
    ∃ K : ℤ, Fin32 (nearF s x) ∧ val (nearF s x) = K * 2 ^ (-(s : ℤ)) ∧ |val x * 2 ^ s - K| ≤ 1 / 2 ∧
      ((nearI s x).toNat : ℤ) = K % 128 ∧ (nearI s x).toNat < 128 := by
  obtain ⟨hC, vC⟩ := c_dec hs
  have hin := (nearIn_iff hs hx).2 hb
  have hbz : |val x * 2 ^ s| < 4194304 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s)]
    rcases hs with rfl | rfl <;> norm_num at hb ⊢ <;> linarith only [hb]
  obtain ⟨b1, b2⟩ := abs_lt.1 hbz
  have hb16 : |val x| < 65536 := by
    rcases hs with rfl | rfl <;> norm_num at hb ⊢ <;> linarith only [hb]
  have hkf : Fin32 (nearK s x) := add_fin hx hC (by
    rw [vC]
    have h1 := abs_add_le (val x) (((12582912 : ℤ) : ℝ) * 2 ^ (-(s : ℤ)))
    have h2 : |((12582912 : ℤ) : ℝ) * 2 ^ (-(s : ℤ))| ≤ 196608 := by
      rcases hs with rfl | rfl <;> norm_num [abs_of_pos]
    rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ (127 : ℕ) by norm_num]
    linarith only [h1, h2, hb16])
  have hkv := add_val hkf
  rw [vC] at hkv
  have hs100 : s ≤ 100 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨K, df, dv, hK, hw, -⟩ := step_spec (s := s) hs100 hC vC hkf hkv
    (by push_cast; linarith only [b1]) (by push_cast; linarith only [b2]) (by omega) (by omega)
  have hp : (0 : ℝ) < 2 ^ (-(s : ℤ)) := by positivity
  have hps : (0 : ℝ) < 2 ^ s := by positivity
  have hsg := val_word_sign x hx
  have hF : nearF s x = sgnOr (ExecFloat.Binary.abs (nearK s x - ExecFloat.Binary.ofNatBits (nearC s))) (wordOf x) := by
    unfold nearF; rw [hin]; rfl
  have hI : nearI s x = wordOf (nearK s x) &&& 127#32 := by unfold nearI; rw [hin]; rfl
  have hIn : (nearI s x).toNat = ExecFloat.Binary.toNatBits (nearK s x) % 128 := by
    rw [hI, BitVec.toNat_and, wordOf_toNat, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have ha := abs_fin df
  have hav := val_abs df
  rw [dv, abs_mul, abs_of_pos hp] at hav
  refine ⟨K, ?_, ?_, hK, ?_, by rw [hIn]; exact Nat.mod_lt _ (by norm_num)⟩
  · rw [hF, sgnOr_eq]; split_ifs
    · exact ha
    · exact neg_fin ha
  · rw [hF, sgnOr_eq]
    obtain ⟨k1, k2⟩ := abs_le.1 hK
    split_ifs with h
    · rw [hav]
      have h0 := mul_nonneg (hsg.1 h) hps.le
      have : (-1 : ℝ) < K := by linarith only [k2, h0]
      have : (-1 : ℤ) < K := by exact_mod_cast this
      rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ K))]
    · rw [val_neg ha, hav]
      have h0 := mul_nonpos_of_nonpos_of_nonneg (hsg.2.1 (not_lt.1 h)) hps.le
      have : (K : ℝ) < 1 := by linarith only [k1, h0]
      have : K < 1 := by exact_mod_cast this
      rw [abs_of_nonpos (by exact_mod_cast (by omega : K ≤ 0)), neg_mul, neg_neg]
  · rw [hIn]; push_cast; rw [hw]; omega

/-- **The remainder is exact in every mode.** -/
theorem near_sub (m : Mode) {s : ℕ} (hs : s ≤ 100) {x d : Binary32} {K : ℤ} (hx : Fin32 x)
    (hd : Fin32 d) (vd : val d = K * 2 ^ (-(s : ℤ))) (hK : |val x * 2 ^ s - K| ≤ 1 / 2) :
    Fin32 (ExecFloat.Binary.sub x d m) ∧
      val (ExecFloat.Binary.sub x d m) = val x - K * 2 ^ (-(s : ℤ)) ∧
      |val (ExecFloat.Binary.sub x d m)| ≤ 1 / 2 * 2 ^ (-(s : ℤ)) := by
  obtain ⟨rf, rv, rb⟩ := step_sub hs hx hd vd hK
  have hg : OnGrid (val x - val d) := by rw [vd, ← rv]; exact onGrid_val rf
  have hp : (2 : ℝ) ^ (-(s : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hr : |val x - val d| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [vd, ← rv]; exact Model.abs_toReal_le_posMaxFinite_of_isFinite _ rf
  have h : Fin32 (ExecFloat.Binary.sub x d m) ∧
      val (ExecFloat.Binary.sub x d m) = Model.roundAt fmt (val x - val d) m := by
    unfold Fin32 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_sub]
    exact Model.sub_finite_roundAt fmt_ieee hx hd hr
  have e : val (ExecFloat.Binary.sub x d m) = val x - K * 2 ^ (-(s : ℤ)) := by
    rw [h.2, Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 hg) m, vd]
  exact ⟨h.1, e, by rw [e, ← rv]; exact rb⟩

end Mathri.F32
