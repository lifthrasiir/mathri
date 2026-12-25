/-
`log1pf`, `log2p1f` and `log10p1f`, with FMA or without (`nf`), on all of `2^-120 ≤ |x|`, `-1 < x < ∞`, for code that cannot
afford a cold call on small arguments (docs/log1pf.md): the kernel `LK` at `1 + x`
(`Mathri.Log.F32.CR.LK.OnePlus`) from `2^-7` on, and the small arm (`Mathri.Log1p.F32.CR.LK.Small`)
below. In any rounding mode:

    |x| ≥ 2^-7:   k = the kernel at 1 + x       a = k,            b = k + 2^-38
    otherwise:    k = the polynomial at x       a = k - k·2^-41,  b = k + k·2^-41
    rnd a, if rnd b is the same word, else f(x)

and `x` at `x = ±0`, `f(x)` elsewhere; `f` is a slow program for every input, called cold. In SPMD code
an arm runs only for vectors with a lane in it. `armShell_isRound`: the rounding of `λ·log(1 + x)` where
`f` gives it.

`armInF`: the interval version on the same `k`, in round-to-nearest, with the ends of
`Mathri.Log1p.F32.IN.LK` from `2^-7` on and `(float)(k ∓ w0)` below, and the neighbour test.
-/
module

public import Mathri.Log1p.F32.CR.LK.Small
public import Mathri.Log1p.F32.CR.LK.Ker
public import Mathri.Log1p.F32.IN.LK
import Mathri.Log1p.F32.Word
import Mathri.Log1p.Real
import Mathri.Log.F32.CR.LK.Err
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F32.EFT
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `2^-41` and `-2^-41`. -/
def wSmE : Nat := 0x3d60000000000000
def wSmN : Nat := 0xbd60000000000000

/-! ## The Lean model -/

/-- `2^-120 ≤ |x|` and `-1 < x < ∞`. -/
def armTest (x : Binary32) : Bool :=
  if ((wordF x &&& 0x7fffffff#32) - 0x03800000#32).toNat < (0x7c000000#32).toNat then
    decide ((wordF x).toNat < (0xbf800000#32).toNat) else false

/-- `|x| < 2^-7`. -/
def armSmall (x : Binary32) : Bool :=
  decide ((wordF x &&& 0x7fffffff#32).toNat < (0x3c000000#32).toNat)

section
variable (nf : Bool) (m : Mode) (W : Words) (S : SmWords)

/-- The kernel of `x`'s arm. -/
def armKer (x : Binary32) : Binary64 :=
  if armSmall x then smKerM nf m S (extM m x) else kerM nf m W (opArg m x)

/-- The two ends. -/
def armLo (x : Binary32) : Binary64 :=
  if armSmall x then lpMaM nf m (armKer nf m W S x) (f64w wSmN) (armKer nf m W S x) else armKer nf m W S x

def armHi (x : Binary32) : Binary64 :=
  if armSmall x then lpMaM nf m (armKer nf m W S x) (f64w wSmE) (armKer nf m W S x)
  else lkHiM m (armKer nf m W S x)

/-- The program. -/
def armShell (f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if armTest x then
    if rndM m (armLo nf m W S x) = rndM m (armHi nf m W S x) then rndM m (armLo nf m W S x) else f x
  else if (wordF x &&& 0x7fffffff#32) = 0#32 then x else f x

end

/-- The ends of the interval. -/
def armInEnds (nf : Bool) (W : Words) (S : SmWords) (x : Binary32) : Binary32 × Binary32 :=
  if armSmall x then
    (rndF (armKer nf .nearest W S x - nbrHalf wNbrLP (armKer nf .nearest W S x)),
      rndF (armKer nf .nearest W S x + nbrHalf wNbrLP (armKer nf .nearest W S x)))
  else lpInEnds (armKer nf .nearest W S x)

/-- The interval in round-to-nearest, around `slow`. -/
def armInF (nf : Bool) (W : Words) (S : SmWords) (slow : Binary32 → Binary32 × Binary32) (x : Binary32) :
    Binary32 × Binary32 :=
  if armTest x then F32.nbrSel32 (armInEnds nf W S x) (slow x)
  else if (wordF x &&& 0x7fffffff#32) = 0#32 then (x, x) else slow x

/-! ## The inputs -/

private theorem wordF_nat (x : Binary32) : (wordF x).toNat = ExecFloat.Binary.toNatBits x := by
  unfold wordF
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x)]

private theorem wordF_abs (x : Binary32) :
    (wordF x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  F32.word_abs_toNat _ (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow

/-- Where the test holds, and which arm it is. -/
theorem armTest_spec {x : Binary32} (h : armTest x = true) :
    F32.Fin32 x ∧ -1 < F32.val x ∧ 1 / 2 ^ 120 ≤ |F32.val x| ∧
      (armSmall x = true → |F32.val x| ≤ 1 / 2 ^ 7) ∧ (armSmall x = false → opTest x = true) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  unfold armTest at h
  split_ifs at h with h1
  rw [decide_eq_true_eq, wordF_nat, show (0xbf800000#32).toNat = 0xbf800000 from rfl] at h
  have h1' : (0x03800000 : ℕ) ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
    rw [BitVec.toNat_sub, wordF_abs, show (0x03800000#32).toNat = 0x03800000 from rfl,
      show (0x7c000000#32).toNat = 0x7c000000 from rfl] at h1
    omega
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  refine ⟨hx, ?_, ?_, fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨s1, -⟩ := F32.val_word_sign x hx
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hs | hs
    · linarith only [s1 hs]
    · have := (Mathri.Log1p.ax_lt_iff hx (c := 0x3f800000) (by norm_num)).1 (by omega)
      rw [show F32.wordAbs32 0x3f800000 = 1 by unfold F32.wordAbs32; norm_num] at this
      exact (abs_lt.1 this).1
  · by_contra hc
    have := (Mathri.Log1p.ax_lt_iff hx (c := 0x03800000) (by norm_num)).2 (by
      rw [show F32.wordAbs32 0x03800000 = 1 / 2 ^ 120 by unfold F32.wordAbs32; norm_num]
      exact not_le.1 hc)
    omega
  · unfold armSmall at hs
    rw [decide_eq_true_eq, wordF_abs, show (0x3c000000#32).toNat = 0x3c000000 from rfl] at hs
    have := (Mathri.Log1p.ax_lt_iff hx (c := 0x3c000000) (by norm_num)).1 hs
    rw [show F32.wordAbs32 0x3c000000 = 1 / 2 ^ 7 by unfold F32.wordAbs32; norm_num] at this
    exact this.le
  · unfold armSmall at hs
    rw [decide_eq_false_iff_not, wordF_abs, show (0x3c000000#32).toNat = 0x3c000000 from rfl] at hs
    unfold opTest
    rw [ite_eq_left (by
      rw [BitVec.toNat_sub, wordF_abs, show (0x3c000000#32).toNat = 0x3c000000 from rfl,
        show (0x43800000#32).toNat = 0x43800000 from rfl]
      omega), decide_eq_true_eq, wordF_nat]
    exact h

/-- The zeros, by the word. -/
theorem armZero_iff {x : Binary32} : (wordF x &&& 0x7fffffff#32) = 0#32 ↔ F32.Fin32 x ∧ F32.val x = 0 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have e : (wordF x &&& 0x7fffffff#32) = 0#32 ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    rw [← wordF_abs]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩
  rw [e]
  constructor
  · intro h
    have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    exact ⟨hx, (F32.val_word_sign x hx).2.2.2 h⟩
  · rintro ⟨hx, h0⟩
    by_contra h
    exact (F32.val_word_sign x hx).2.2.1 h h0

/-! ## Correct rounding -/

/-- The size of the small arm, and its kernel against the result. -/
private theorem small_ker (nf : Bool) (m : Mode) {W : Words} {S : SmWords} {lam : ℝ} (hS : SmOK lam S)
    {x : Binary32} (ht : armTest x = true) (hs : armSmall x = true) :
    ∃ B : ℝ, 2 / 5 / 2 ^ 120 ≤ B ∧ B ≤ 1 / 2 ^ 6 ∧ Fin64 (armKer nf m W S x) ∧
      |val (armKer nf m W S x) - lam * Real.log (1 + F32.val x)| ≤ 6 / 10 / 2 ^ 41 * B ∧
      99 / 100 * B ≤ |val (armKer nf m W S x)| ∧ |val (armKer nf m W S x)| ≤ 101 / 100 * B := by
  obtain ⟨hx, -, h2, h3, -⟩ := armTest_spec ht
  replace h3 := h3 hs
  obtain ⟨fX, vX⟩ := extM_spec m hx
  have h := smKerM_spec nf m hS fX (by rw [vX]; exact h2) (by rw [vX]; exact h3)
  rw [vX] at h
  have l0 := hS.lam0
  have l1 := hS.lam1
  unfold armKer
  rw [ite_eq_left hs]
  refine ⟨lam * |F32.val x|, ?_, ?_, h⟩
  · have := mul_le_mul l0 h2 (by positivity) (by linarith only [l0]); linarith only [this]
  · have := mul_le_mul l1 h3 (abs_nonneg _) (by norm_num); linarith only [this]

private theorem p149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 140 := by
  rw [show (1 : ℝ) / 2 ^ 140 = 2 ^ (-140 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- One end of the small arm. -/
private theorem small_end (nf : Bool) (m : Mode) {k : Binary64} {w : ℕ} {σ : ℚ} (hw : decodes w (σ / 2 ^ 41) = true)
    (hσ : |(σ : ℝ)| = 1) {B : ℝ} (hB : 2 / 5 / 2 ^ 120 ≤ B) (hB1 : B ≤ 1 / 2 ^ 6) (fk : Fin64 k)
    (hk : |val k| ≤ 101 / 100 * B) : Fin64 (lpMaM nf m k (f64w w) k) ∧
      |val (lpMaM nf m k (f64w w) k) - (val k + σ * val k / 2 ^ 41)| ≤ 1 / 2 ^ 50 * B := by
  obtain ⟨fw, vw⟩ := of_decodes hw
  push_cast at vw
  have h1 : |val (f64w w)| ≤ 1 := by
    rw [show val (f64w w) = (σ : ℝ) / 2 ^ 41 from vw, abs_div, hσ]; norm_num
  have k1 : |val k| ≤ 1 := by linarith only [hk, hB1]
  obtain ⟨f, e⟩ := rm_lpMa nf m fk fw fk k1 h1 k1 (by norm_num)
  refine ⟨f, ?_⟩
  rw [show val (f64w w) = (σ : ℝ) / 2 ^ 41 from vw] at e
  have p : |val k * ((σ : ℝ) / 2 ^ 41)| ≤ |val k| / 2 ^ 41 := by
    rw [abs_mul, abs_div, hσ, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 41)]
    exact le_of_eq (by ring)
  have t := abs_add_le (val k * ((σ : ℝ) / 2 ^ 41)) (val k)
  have hη := η_le
  rw [show val k + σ * val k / 2 ^ 41 = val k * ((σ : ℝ) / 2 ^ 41) + val k by ring]
  linarith only [e, t, p, hη, hk, hB]

/-- **The two ends** lie around the result. -/
private theorem arm_ends (nf : Bool) (m : Mode) {W : Words} {S : SmWords} {lam : ℝ} (hW : OK lam W) (hS : SmOK lam S)
    {x : Binary32} (ht : armTest x = true) :
    Fin64 (armLo nf m W S x) ∧ Fin64 (armHi nf m W S x) ∧
      ((val (armLo nf m W S x) ≤ lam * Real.log (1 + F32.val x) ∧
          lam * Real.log (1 + F32.val x) ≤ val (armHi nf m W S x)) ∨
        (val (armHi nf m W S x) ≤ lam * Real.log (1 + F32.val x) ∧
          lam * Real.log (1 + F32.val x) ≤ val (armLo nf m W S x))) ∧
      |val (armLo nf m W S x)| ≤ 200 ∧ |val (armHi nf m W S x)| ≤ 200 ∧
      (2 : ℝ) ^ (-149 : ℤ) ≤ |val (armLo nf m W S x)| := by
  obtain ⟨hx, h1, -, -, hop⟩ := armTest_spec ht
  have hp := p149
  cases hs : armSmall x with
  | true =>
    obtain ⟨B, hB, hB1, fk, ek, k0, k1⟩ := small_ker nf m (W := W) hS ht hs
    obtain ⟨fa, ea⟩ := small_end nf m (w := wSmN) (σ := -1) (by decide +kernel) (by norm_num) hB hB1 fk k1
    obtain ⟨fb, eb⟩ := small_end nf m (w := wSmE) (σ := 1) (by decide +kernel) (by norm_num) hB hB1 fk k1
    unfold armLo armHi
    rw [ite_eq_left hs, ite_eq_left hs]
    generalize armKer nf m W S x = k at *
    generalize lam * Real.log (1 + F32.val x) = Y at *
    set a := val (lpMaM nf m k (f64w wSmN) k)
    set b := val (lpMaM nf m k (f64w wSmE) k)
    push_cast at ea eb
    obtain ⟨a1, a2⟩ := abs_le.1 ea
    obtain ⟨b1, b2⟩ := abs_le.1 eb
    obtain ⟨y1, y2⟩ := abs_le.1 ek
    have sa := abs_sub_abs_le_abs_sub (val k + -1 * val k / 2 ^ 41) a
    rw [abs_sub_comm] at sa
    have e : |val k + -1 * val k / 2 ^ 41| = (1 - 1 / 2 ^ 41) * |val k| := by
      rw [show val k + -1 * val k / 2 ^ 41 = (1 - 1 / 2 ^ 41) * val k by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 41)]
    have ua := abs_le_of_sub ea
    have ub := abs_le_of_sub eb
    have e' : |val k + 1 * val k / 2 ^ 41| = (1 + 1 / 2 ^ 41) * |val k| := by
      rw [show val k + 1 * val k / 2 ^ 41 = (1 + 1 / 2 ^ 41) * val k by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 41)]
    rw [e] at sa ua
    rw [e'] at ub
    refine ⟨fa, fb, ?_, by linarith only [ua, k1, hB1, hB], by linarith only [ub, k1, hB1, hB],
      hp.trans (by linarith only [sa, ea, k0, hB])⟩
    rcases le_total 0 (val k) with h0 | h0
    · rw [abs_of_nonneg h0] at k0
      left; constructor <;> linarith only [a2, b1, y1, y2, k0, hB]
    · rw [abs_of_nonpos h0] at k0
      right; constructor <;> linarith only [a1, b2, y1, y2, k0, hB]
  | false =>
    have hs' : ¬ armSmall x = true := by rw [hs]; exact Bool.false_ne_true
    obtain ⟨fa, ea, a1, a2, h7⟩ := opArg_dom m (hop hs)
    obtain ⟨fr, hb, k1, k2⟩ := kerM_spec nf m hW fa a1 a2
    obtain ⟨fh, eh⟩ := lkHiM_spec m fr hb
    have hV : 0 < 1 + F32.val x := by linarith only [h1]
    have hn' := log_near hV (by norm_num) ea
    have hl : |lam| ≤ 3 / 2 := abs_le.2 ⟨by linarith only [hW.lam0], hW.lam1⟩
    have hd := pm hl hn'
    rw [mul_sub] at hd
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    obtain ⟨e1, e2⟩ := abs_le.1 eh
    have h8 := Mathri.Log1p.log1p_abs_ge h1 (by norm_num) h7 (by norm_num)
    have hY : 1 / 2 ^ 10 ≤ |lam * Real.log (1 + F32.val x)| := by
      rw [abs_mul, abs_of_pos (by linarith only [hW.lam0] : 0 < lam)]
      have := mul_le_mul hW.lam0 h8 (by norm_num) (by linarith only [hW.lam0])
      exact le_trans (by norm_num) this
    have ek : armKer nf m W S x = kerM nf m W (opArg m x) := by unfold armKer; rw [ite_eq_right hs']
    unfold armLo armHi
    rw [ite_eq_right hs', ite_eq_right hs', ek]
    set r := val (kerM nf m W (opArg m x))
    have g1 : r ≤ lam * Real.log (1 + F32.val x) := by linarith only [k1, d2]
    have g2 : lam * Real.log (1 + F32.val x) ≤ r + 1 / 2 ^ 38 - 1 / 2 ^ 44 := by linarith only [k2, d1]
    refine ⟨fr, fh, .inl ⟨g1, by linarith only [g2, e1]⟩, by linarith only [hb], ?_, ?_⟩
    · have := abs_le_of_sub eh
      have t := abs_add_le r (1 / 2 ^ 38)
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 38)] at t
      linarith only [this, t, hb]
    · have := abs_sub_abs_le_abs_sub (lam * Real.log (1 + F32.val x)) r
      have t : |lam * Real.log (1 + F32.val x) - r| ≤ 1 / 2 ^ 38 := by
        rw [abs_le]; constructor <;> linarith only [g1, g2]
      exact hp.trans (by linarith only [this, t, hY])

/-- **The rounding of `λ·log(1 + x)`**, where `f x` is. -/
theorem armShell_isRound (nf : Bool) (m : Mode) {W : Words} {S : SmWords} {lam : ℝ} (hW : OK lam W) (hS : SmOK lam S)
    {f : Binary32 → Binary32} {x : Binary32} (h0 : F32.val x ≠ 0)
    (hf : F32.IsRound m (lam * Real.log (1 + F32.val x)) (f x)) :
    F32.IsRound m (lam * Real.log (1 + F32.val x)) (armShell nf m W S f x) := by
  unfold armShell
  by_cases ht : armTest x = true
  · rw [ite_eq_left ht]
    split_ifs with he
    · obtain ⟨fa, fb, h, ba, bb, hz⟩ := arm_ends nf m hW hS ht
      have b127 : (200 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
      exact isRound_of_eq m fa fb h (ba.trans b127) (bb.trans b127) hz he
    · exact hf
  · rw [ite_eq_right ht, ite_eq_right (fun h => h0 (armZero_iff.1 h).2)]
    exact hf

/-- On the zeros and off the domain the program is `f`, if `f` is the identity on the zeros. -/
theorem armShell_else (nf : Bool) (m : Mode) (W : Words) (S : SmWords) {f : Binary32 → Binary32} {x : Binary32}
    (hz : F32.Fin32 x → F32.val x = 0 → f x = x)
    (h : ¬ (F32.Fin32 x ∧ -1 < F32.val x ∧ F32.val x ≠ 0)) : armShell nf m W S f x = f x := by
  unfold armShell
  rw [ite_eq_right (fun ht => by
    obtain ⟨hx, h1, h2, -⟩ := armTest_spec ht
    exact h ⟨hx, h1, fun h0 => by rw [h0, abs_zero] at h2; norm_num at h2⟩)]
  split_ifs with h0
  · obtain ⟨hx, hv⟩ := armZero_iff.1 h0
    exact (hz hx hv).symm
  · rfl

/-! ## The interval -/

/-- The small arm's ends enclose strictly when they pass the neighbour test. -/
private theorem smallIn_spec {k : Binary64} {B Y : ℝ} (hB : 2 / 5 / 2 ^ 120 ≤ B) (hB1 : B ≤ 1 / 2 ^ 6)
    (fk : Fin64 k) (ek : |val k - Y| ≤ 6 / 10 / 2 ^ 41 * B) (k0 : 99 / 100 * B ≤ |val k|)
    (k1 : |val k| ≤ 101 / 100 * B)
    (ht : F32.nbrOK32 (rndF (k - nbrHalf wNbrLP k)) (rndF (k + nbrHalf wNbrLP k))) :
    F32.EnclX (rndF (k - nbrHalf wNbrLP k)) (rndF (k + nbrHalf wNbrLP k)) Y := by
  have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val k| := by
    have : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-125 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-125 : ℤ) = 1 / 2 ^ 125 by norm_num] at this
    linarith only [this, k0, hB]
  obtain ⟨fw, i, vw, i1, i2⟩ := nbrHalf_spec' (k := 24) (by norm_num) (K := wNbrLP) (D := 2 ^ 43)
    (by decide) (by norm_num) (by norm_num) fk h900
  have vw' : val (nbrHalf wNbrLP k) = 2 ^ i * (1 - 1 / 2 ^ 10) := by rw [vw]; norm_num
  have hq := two_zpow_pos i
  norm_num at i2
  set w := nbrHalf wNbrLP k
  have w0 : 0 ≤ val w := by rw [vw']; exact mul_nonneg hq.le (by norm_num)
  have w1 : val w ≤ 2 ^ i := by rw [vw']; linarith only [hq]
  have a1 := abs_sub (val k) (val w)
  have a2 := abs_add_le (val k) (val w)
  rw [abs_of_nonneg w0] at a1 a2
  obtain ⟨f2, v2⟩ := sub_ok fk fw (by linarith only [a1, k1, hB1, w1, i1])
  obtain ⟨f3, v3⟩ := add_ok fk fw (by linarith only [a2, k1, hB1, w1, i1])
  have e2 := rn_err (val k - val w)
  have e3 := rn_err (val k + val w)
  rw [← v2] at e2
  rw [← v3] at e3
  -- `2^-200` against `2^i`
  have hi0 : 1 / 2 ^ 150 ≤ (2 : ℝ) ^ i := by linarith only [i2, k0, hB]
  set A := val (k - w)
  set D := val (k + w)
  have hA : |A - (val k - val w)| ≤ 1 / 2 ^ 20 * 2 ^ i := by linarith only [e2, a1, i2, w1, hi0]
  have hD : |D - (val k + val w)| ≤ 1 / 2 ^ 20 * 2 ^ i := by linarith only [e3, a2, i2, w1, hi0]
  have hmax : ∀ {z : Binary64}, Fin64 z → |val z| ≤ 181 →
      F32.Fin32 (rndF z) ∧ F32.val (rndF z) = Model.roundAt F32.fmt (val z) := fun fz hz =>
    rnd_spec_max fz (hz.trans (by rw [F32.posMax_eq]; norm_num))
  have bA := abs_le_of_sub hA
  have bD := abs_le_of_sub hD
  obtain ⟨g1, u1⟩ := hmax f2 (by linarith only [bA, a1, k1, hB1, w1, i1])
  obtain ⟨g2, u2⟩ := hmax f3 (by linarith only [bD, a2, k1, hB1, w1, i1])
  have hA0 : 1 / 2 ^ 122 ≤ |A| := by
    have h1 := abs_sub_abs_le_abs_sub (val k - val w) A
    rw [abs_sub_comm _ A] at h1
    have h2 := abs_sub_abs_le_abs_sub (val k) (val w)
    rw [abs_of_nonneg w0] at h2
    linarith only [h1, h2, hA, w1, i1, k0, hB]
  have hn : (2 : ℝ) ^ (-126 : ℤ) ≤ |F32.val (rndF (k - w))| := by
    have hs : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 2 ^ 122 := by
      rw [show (1 : ℝ) / 2 ^ 122 = 2 ^ (-122 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine hs.trans ?_
    have G : ∀ n : ℤ, |n| ≤ 2 ^ 24 → F32.OnGrid ((n : ℝ) * 2 ^ (-122 : ℤ)) := fun n hn =>
      F32.onGrid_of_int_le n _ hn (by norm_num)
    have z12 : (2 : ℝ) ^ (-122 : ℤ) = 1 / 2 ^ 122 := by norm_num
    rw [u1]
    rcases le_abs.1 hA0 with h | h
    · have k := F32.round_nearest (G 1 (by norm_num)) A
      rw [z12] at k; push_cast at k
      rw [abs_of_nonpos (by linarith only [h] : 1 * (1 / 2 ^ 122) - A ≤ 0)] at k
      have := (abs_le.1 k).1
      exact le_abs.2 (.inl (by linarith only [this]))
    · have k := F32.round_nearest (G (-1) (by norm_num)) A
      rw [z12] at k; push_cast at k
      rw [abs_of_nonneg (by linarith only [h] : 0 ≤ -1 * (1 / 2 ^ 122) - A)] at k
      have := (abs_le.1 k).2
      exact le_abs.2 (.inr (by linarith only [this]))
  refine (F32.nbr32_core (i := i) (δ := 1 / 2 ^ 10) (V := val k) (w := val w)
    (e := 6 / 10 / 2 ^ 41 * B) g1 g2 hn ht u1 u2 hA hD vw' (by norm_num) ek ?_).1
  linarith only [i2, k0, hq]

/-- **The interval on `x`**, from a slow one that encloses strictly. -/
theorem armInF_spec (nf : Bool) {W : Words} {S : SmWords} {lam : ℝ} (hW : OK lam W) (hS : SmOK lam S)
    {slow : Binary32 → Binary32 × Binary32} {x : Binary32} (h0 : F32.val x ≠ 0)
    (hs : F32.EnclX (slow x).1 (slow x).2 (lam * Real.log (1 + F32.val x))) :
    F32.EnclX (armInF nf W S slow x).1 (armInF nf W S slow x).2 (lam * Real.log (1 + F32.val x)) := by
  unfold armInF
  by_cases ht : armTest x = true
  · rw [ite_eq_left ht]
    refine F32.nbrSel32_enclX (fun hn => ?_) hs
    obtain ⟨-, h1, -, -, hop⟩ := armTest_spec ht
    cases hm : armSmall x with
    | true =>
      unfold armInEnds at hn ⊢
      rw [ite_eq_left hm] at hn ⊢
      obtain ⟨B, hB, hB1, fk, ek, k0, k1⟩ := small_ker nf .nearest (W := W) hS ht hm
      exact smallIn_spec hB hB1 fk ek k0 k1 hn
    | false =>
      have hm' : ¬ armSmall x = true := by rw [hm]; exact Bool.false_ne_true
      unfold armInEnds at hn ⊢
      rw [ite_eq_right hm'] at hn ⊢
      have e : armKer nf .nearest W S x = kerM nf .nearest W (opArg .nearest x) := by
        unfold armKer; rw [ite_eq_right hm']
      rw [e] at hn ⊢
      obtain ⟨fa, -, a1, a2, -⟩ := opArg_dom .nearest (hop hm)
      obtain ⟨fr, hb, k1, k2⟩ := kerM_spec nf .nearest hW fa a1 a2
      exact lpInEnds_log hW (hop hm) fr hb k1 k2 hn
  · rw [ite_eq_right ht, ite_eq_right (fun h => h0 (armZero_iff.1 h).2)]
    exact hs

/-- Elsewhere the interval is `slow`, if that is `[x, x]` on the zeros. -/
theorem armInF_else (nf : Bool) (W : Words) (S : SmWords) {slow : Binary32 → Binary32 × Binary32} {x : Binary32}
    (hz : F32.Fin32 x → F32.val x = 0 → slow x = (x, x))
    (h : ¬ (F32.Fin32 x ∧ -1 < F32.val x ∧ F32.val x ≠ 0)) : armInF nf W S slow x = slow x := by
  unfold armInF
  rw [ite_eq_right (fun ht => by
    obtain ⟨hx, h1, h2, -⟩ := armTest_spec ht
    exact h ⟨hx, h1, fun h0 => by rw [h0, abs_zero] at h2; norm_num at h2⟩)]
  split_ifs with h0
  · obtain ⟨hx, hv⟩ := armZero_iff.1 h0
    exact (hz hx hv).symm
  · rfl

end Mathri.Log.LK
