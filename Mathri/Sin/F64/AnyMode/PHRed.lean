/-
The signed Payne–Hanek reduction with FMA in any rounding mode `m`, for `2^-26 ≤ |x| < 2^1024`: as
`Mathri.Sin.F64.AnyMode.NoFma.Red`, on `|x|`, the index and the remainder negated for a negative `x`. Its program
is `Mathri.Sin.d1PHRIR` itself, run in the mode `m`.
-/
module

public import Mathri.Sin.F64.FnIR
public import Mathri.Sin.F64.AnyMode.PHFDir
public import Mathri.IR.Mode
public import Mathri.F64.InShellM
import all Mathri.Sin.F64.AnyMode.NoFma.Red
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.NoFma (nf_word)

/-- The Payne–Hanek reduction from the word of `x`, in the mode `m`: `(k, rh, rl)`. -/
noncomputable def d1PHRM (m : Mode) (x : Binary64) : BitVec 32 × Binary64 × Binary64 :=
  let I := d1PHI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
  let F := d1PHFM m (cvt64M m I.2.1) (cvt64M m I.2.2.1) (cvt64M m I.2.2.2)
  (I.1, F.1, F.2)

set_option maxRecDepth 20000 in
/-- **The Payne–Hanek reduction with FMA in any mode** for `|x| ≥ 2^-26`, of `X = |x|`. -/
private theorem d1PHM_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    ∃ K : ℤ, ((d1PHRM m x).1.toNat : ℤ) % 256 = K % 256 ∧
      Fin64 (d1PHRM m x).2.1 ∧ Fin64 (d1PHRM m x).2.2 ∧
      |(|val x|) - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (d1PHRM m x).2.1| ≤ 1 / 80 ∧
      |val (d1PHRM m x).2.2| ≤ 23 / 10 / 2 ^ 52 * |(|val x|) - K * Real.pi / 128| + 3 / 5 / 2 ^ 76 ∧
      (val (d1PHRM m x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (d1PHRM m x).2.1|) ∧
      |val (d1PHRM m x).2.1 + val (d1PHRM m x).2.2 - (|val x| - K * Real.pi / 128)| ≤
        1 / 2 ^ 68 * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 128 := by
  obtain ⟨hE1, hE2, habs⟩ := nf_word hx hlo
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 64 % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨k1, k2, k3, k4⟩ := d1PH_int (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    0x7fffffffffffffff#64) (by rw [hax]; omega) (by rw [hax]; omega)
  unfold d1PHRM
  dsimp only
  generalize d1PHI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) = I
    at k1 k2 k3 k4 ⊢
  rw [hax, show ExecFloat.Binary.toNatBits x % 2 ^ 64 % 2 ^ 63 % 2 ^ 52 =
      ExecFloat.Binary.toNatBits x % 2 ^ 52 by omega,
    show ExecFloat.Binary.toNatBits x % 2 ^ 64 % 2 ^ 63 / 2 ^ 52 =
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 by omega] at k1 k2 k3 k4
  have hf52 := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 2 ^ 52 > 0 by norm_num)
  generalize ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = E at hE1 hE2 habs k1 k2 k3 k4
  generalize ExecFloat.Binary.toNatBits x % 2 ^ 52 = f at hf52 habs k1 k2 k3 k4
  -- the integer identity
  obtain ⟨K, hK, hid⟩ := d1_ident (f + 2 ^ 52) d1Bn (2046 - E)
  have hG := Nat.mod_lt ((f + 2 ^ 52) * (d1Bn / 2 ^ (2046 - E) % 2 ^ 192) + 2 ^ 183)
    (show 2 ^ 192 > 0 by positivity)
  generalize ((f + 2 ^ 52) * (d1Bn / 2 ^ (2046 - E) % 2 ^ 192) + 2 ^ 183) % 2 ^ 192 = G
    at k1 k2 k3 k4 hK hid hG
  refine ⟨K, by rw [k1, ← hK]; omega, ?_⟩
  -- the conversions and the floating-point steps
  have hL := Nat.mod_lt G (show 2 ^ 184 > 0 by positivity)
  obtain ⟨hf2, hv2⟩ := cvt64M_small m (a := I.2.1) (by rw [k2]; omega)
  obtain ⟨hf1, hv1⟩ := cvt64M_small m (a := I.2.2.1) (by rw [k3]; omega)
  obtain ⟨hf0, hv0⟩ := cvt64M_small m (a := I.2.2.2) (by rw [k4]; omega)
  obtain ⟨hrhf, hrlf, hrh, hrl, hrh0, herr⟩ := d1PHFM_spec m hf2 hf1 hf0 hv2 hv1 hv0
    (by rw [k2]; omega) (by rw [k3]; omega) (by rw [k4]; omega)
  refine ⟨hrhf, hrlf, ?_⟩
  generalize (d1PHFM m (cvt64M m I.2.1) (cvt64M m I.2.2.1) (cvt64M m I.2.2.2)).1 = rh
    at hrhf hrh hrl hrh0 herr ⊢
  generalize (d1PHFM m (cvt64M m I.2.1) (cvt64M m I.2.2.1) (cvt64M m I.2.2.2)).2 = rl
    at hrlf hrl herr ⊢
  rw [k2, k3, k4] at herr
  -- the real reduction
  generalize G % 2 ^ 184 = L at hL hid herr
  have hpow : (2 : ℝ) ^ ((E : ℤ) - 1075) * 128 * 2 ^ (2046 - E) * 2 ^ 184 = 2 ^ 1162 := by
    have h : (2 : ℝ) ^ ((E : ℤ) - 1075) * 2 ^ (7 : ℤ) * 2 ^ (((2046 - E : ℕ) : ℤ)) * 2 ^ (184 : ℤ) =
        2 ^ (1162 : ℤ) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1; omega
    rw [zpow_natCast, show (2 : ℝ) ^ (7 : ℤ) = 128 by norm_num] at h
    rw [show (2 : ℝ) ^ (184 : ℤ) = 2 ^ (184 : ℕ) from zpow_natCast 2 184,
      show (2 : ℝ) ^ (1162 : ℤ) = 2 ^ (1162 : ℕ) from zpow_natCast 2 1162] at h
    exact h
  have hX : |val x| * 128 * 2 ^ (2046 - E) * 2 ^ 184 = ((f + 2 ^ 52 : ℕ) : ℝ) * 2 ^ 1162 := by
    rw [habs, ← hpow, add_comm (2 ^ 52) f]; ring
  have hid' : ((f + 2 ^ 52 : ℕ) : ℝ) * d1Bn + 2 ^ (2046 - E) * (2 ^ 184 / 2) =
      K * (2 ^ (2046 - E) * 2 ^ 184) + L * 2 ^ (2046 - E) +
        ((f + 2 ^ 52 : ℕ) : ℝ) * ((d1Bn % 2 ^ (2046 - E) : ℕ) : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hid
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [show (2 : ℝ) ^ 184 / 2 = 2 ^ 183 by norm_num]
    push_cast
    linarith only [h]
  obtain ⟨ε, hε0, hε1, hred⟩ := d1PH_red (T := 2 ^ 1162) (A := 2 ^ 184) (by positivity) hX
    d1Bn_bounds.1 d1Bn_bounds.2 hid' (Nat.mod_lt _ (by positivity)) (by omega)
  -- the chunks
  have hdec : L = L / 2 ^ 131 * 2 ^ 131 + L / 2 ^ 79 % 2 ^ 52 * 2 ^ 79 +
      L / 2 ^ 27 % 2 ^ 52 * 2 ^ 27 +
      L % 2 ^ 27 := by omega
  have hρ : L % 2 ^ 27 < 2 ^ 27 := Nat.mod_lt _ (by positivity)
  generalize L / 2 ^ 131 = n2 at hdec herr
  generalize L / 2 ^ 79 % 2 ^ 52 = n1 at hdec herr
  generalize L / 2 ^ 27 % 2 ^ 52 = n0 at hdec herr
  generalize L % 2 ^ 27 = ρ at hdec hρ
  have hdec' : (L : ℝ) / 2 ^ 184 =
      (n2 : ℝ) / 2 ^ 53 + n1 / 2 ^ 105 + n0 / 2 ^ 157 + ρ / 2 ^ 184 := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hdec
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [h]; ring
  have hρ' : (ρ : ℝ) / 2 ^ 184 ≤ 1 / 2 ^ 157 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (ρ : ℝ) ≤ 2 ^ 27 := by exact_mod_cast hρ.le
    linarith only [this]
  have hρ0 : (0 : ℝ) ≤ ρ / 2 ^ 184 := by positivity
  have hL' : (L : ℝ) / 2 ^ 184 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hL.le
  have hL0 : (0 : ℝ) ≤ L / 2 ^ 184 := by positivity
  have hε1' : ε ≤ 1 / 2 ^ 131 := by
    have : (2 : ℝ) ^ 53 / 2 ^ 184 = 1 / 2 ^ 131 := by norm_num
    linarith only [hε1, this]
  obtain ⟨hA, hB⟩ := nfPHM_fin (X := |val x|) (K := (K : ℝ)) (ε := ε + ρ / 2 ^ 184)
    (y := val rh + val rl) (by rw [hred, hdec']; ring) (by linarith only [hε0, hρ0])
    (by linarith only [hε1', hρ']) (by
      rw [show (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157 + (ε + ρ / 2 ^ 184) =
        L / 2 ^ 184 - 1 / 2 + ε by rw [hdec']; ring, abs_le]
      constructor <;> linarith only [hL', hL0, hε0, hε1']) herr
  push_cast
  refine ⟨hA, hrh, ?_, hrh0, hB⟩
  -- `rl` against `r`
  generalize |val x| - (K : ℝ) * Real.pi / 128 = r at hB ⊢
  have h1 := abs_le_of_sub hB
  have h2 : |val rh| ≤ |val rh + val rl| + |val rl| := by
    have := abs_sub (val rh + val rl) (val rl); rwa [add_sub_cancel_right] at this
  linarith only [h1, h2, hrl, abs_nonneg r, abs_nonneg (val rh)]

/-- The index, `rh` and `rl`, of `x` with its sign. -/
noncomputable def phRed (m : Mode) (x : Binary64) : BitVec 32 × Binary64 × Binary64 :=
  (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
      (d1PHRM m x).1 else 0#32 - (d1PHRM m x).1,
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
      (d1PHRM m x).2.1 else -(d1PHRM m x).2.1,
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
      (d1PHRM m x).2.2 else -(d1PHRM m x).2.2)

/-- **The reduction in any mode.** -/
theorem phRed_ok (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    ∃ K : ℤ, ((phRed m x).1.toNat : ℤ) % 256 = K % 256 ∧ Fin64 (phRed m x).2.1 ∧
      Fin64 (phRed m x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (phRed m x).2.1| ≤ 1 / 80 ∧
      |val (phRed m x).2.2| ≤ 23 / 10 / 2 ^ 52 * |val x - K * Real.pi / 128| + 3 / 5 / 2 ^ 76 ∧
      (val (phRed m x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (phRed m x).2.1|) ∧
      |val (phRed m x).2.1 + val (phRed m x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 68 * |val x - K * Real.pi / 128| + 1 / 2 ^ 128 := by
  have hw := toNatBits_lt64 x
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  unfold phRed
  rw [hux, c4]
  obtain ⟨hpos, hneg, -, -⟩ := val_word_sign x hx
  have hP := d1PHM_spec m hx hlo
  generalize d1PHRM m x = P at hP ⊢
  obtain ⟨i, rh, rl⟩ := P
  dsimp only at hP ⊢
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := hP
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · simp only [hs, ↓reduceIte]
    rw [abs_of_nonneg (hpos hs)] at hr hl hred
    exact ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩
  · simp only [hs, ↓reduceIte]
    have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
    have e : |val x| - K * Real.pi / 128 = -(val x - ((-K : ℤ) : ℝ) * Real.pi / 128) := by
      rw [hn]; push_cast; ring
    rw [e, abs_neg] at hr hl hred
    refine ⟨-K, ?_, neg_fin frh, neg_fin frl, hr, ?_, ?_, ?_, ?_⟩
    · rw [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]
      have := i.isLt
      omega
    · rwa [val_neg frh, abs_neg]
    · rwa [val_neg frl, abs_neg]
    · rwa [val_neg frh, abs_neg, neg_eq_zero]
    · rw [val_neg frh, val_neg frl, ← abs_neg]
      refine le_trans (le_of_eq ?_) hred
      congr 1; ring

/-! ## The program -/

/-- The reduction, on `[ax, ux, x]`. -/
def phRedIR : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]) :=
  .unpack (names := ["i", "rh", "rl"]) (ts := [.u32, .f64, .f64]) d1PHRIR
    -- [rl, rh, i, ax, ux, x]
    (.note (.rem "That was on |x|: negate the index and the remainder for x < 0.") <|
     .let_ "ni" (.isub (.word 0#32) (v# 2))
    (.let_ "nrh" (.neg64 (v# 2))
    (.let_ "nrl" (.neg64 (v# 2))
      (.tcons (.ite (.ult (v# 7) (.word (0x8000000000000000#64))) (v# 5) (v# 2))
      (.tcons (.ite (.ult (v# 7) (.word (0x8000000000000000#64))) (v# 4) (v# 1))
      (.tcons (.ite (.ult (v# 7) (.word (0x8000000000000000#64))) (v# 3) (v# 0)) .tnil))))))

set_option maxRecDepth 100000 in
private theorem d1PHRIR_evalM (m : Mode) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (d1PHRIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) ρ) =
      ((d1PHRM m x).1, (d1PHRM m x).2.1, (d1PHRM m x).2.2, ()) := by
  simp only [d1PHRIR, Exp.evalM, Env.pushT, Env.get]
  rfl

theorem phRedIR_evalM (m : Mode) (x : Binary64) :
    phRedIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((phRed m x).1, (phRed m x).2.1, (phRed m x).2.2, ()) := by
  simp only [phRedIR, env3, Exp.evalM, Env.get, decide_eq_true_eq, d1PHRIR_evalM, Env.pushT, List.reverseAux, phRed]

end Mathri.Sin
