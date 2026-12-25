/-
`hypotf` within 2 ulp: `√(X² + Z²)` in binary32, without FMA, on the arguments scaled by the power of two that
brings the larger into `[1/2, 1)`. With `h ≥ l` the words of `|x|` and `|y|` and `2^E ≤ |h| < 2^(E+1)`:

    m = max(l, h - 24·2^23)                    (2^-24·|h| for a smaller |l|)
    X = -|h|·2^-(E+1), Z = -|m|·2^-(E+1)       (one word added to both; the signs vanish in the squares)
    √(X² + Z²)·2^(E+1)                         (the exponent added to the word of the root)

where `m` is normal and the result finite; elsewhere, for a subnormal `|l|` beside `|h| < 2^-101`, an overflow,
an infinity or a NaN, the program of `hypotf_cr` without FMA, called cold. The scaling costs a few steps on
words, and every pair takes the same time: no square underflows (x86 takes a hundred cycles for a
subnormal), and the vector versions never run two programs on one vector.

The three roundings below the root give `r = S·(1 + e)²`, `|e| ≤ u`, so `√r` is within `u·H` of
`H = √(X² + Z²)` (`Mathri.Hypot.sqrt_sum_real`); `Z = 2^-24·X` moves `H` by less than `2^-49·X`; and what is
within one unit rounds to within two (`Mathri.F32.rn_two`).
-/
module

public import Mathri.Hypot.F32.CR.Spec
public import Mathri.Hypot.F32.CR.Fn
public import Mathri.Hypot.F32.Words
public import Mathri.Hypot.Promise
import Mathri.Hypot.SumReal
import Mathri.F32.Tight
import Mathri.F32.RoundUlp
import Mathri.F32.EFT
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.IR Mathri.Hypot Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-! ## The program -/

/-- `24·2^23`. -/
def wClampP1 : BitVec 32 := 0x0c000000#32

/-- The word added to those of the arguments: `-2^-(E+1)`'s, less that of `1`. -/
def kP1 (h : BitVec 32) : BitVec 32 := 0xbf000000#32 - (h &&& 0x7f800000#32)

/-- `X` from `h`, `Z` from `m`. -/
def sP1 (w h : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits (w + kP1 h).toNat

/-- `RN(RN(x²) + RN(y²))`. -/
def sR (x y : Binary32) : Binary32 := x * x + y * y

/-- The word of the result. -/
def oP1 (m h : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.sqrt (sR (sP1 h h) (sP1 m h)))) -
    (kP1 h + 0x80000000#32)

/-- The test: `m` is normal and the result finite. -/
def p1Range (m o : BitVec 32) : Prop :=
  ((m - 0x00800000#32) ||| (o + 0x00800000#32)).toNat < (0x80000000#32).toNat

instance (m o : BitVec 32) : Decidable (p1Range m o) := by unfold p1Range; infer_instance

/-- `m` of the arguments. -/
def mP1 (x y : Binary32) : BitVec 32 := clampW wClampP1 (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))

/-- The model. -/
def hypotfP1 (x y : Binary32) : Binary32 :=
  if p1Range (mP1 x y) (oP1 (mP1 x y) (hiW (wAbs x) (wAbs y))) then
    ExecFloat.Binary.ofNatBits (oP1 (mP1 x y) (hiW (wAbs x) (wAbs y))).toNat
  else hypotfCR x y

/-- The cold call. -/
def crSlowIR {Γ : List Ty} (x y : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32, .f32]) (params := ["x", "y"]) "hypotf_cr_slow" .cold (hShellIR crKerIR) (.tcons x (.tcons y .tnil))

/-- The program on the sorted words, in the context `[l, h, c, wy, wx, y, x]`. -/
def p1BodyIR : Exp SCtx .f32 :=
  -- m: [m, l, h, …]
  .let_ "m" (.note (.rem "\nh scaled into [1, 2) through the exponent, l with it; a tiny l is raised.") <|
      clampIR wClampP1 (v# 0) (v# 1))
  -- k: [k, m, l, h, …]
  (.let_ "k" (.isub (.word 0xbf000000#32) (.and (v# 2) (.word 0x7f800000#32)))
  -- Z: [Z, k, m, l, h, …]
  (.let_ "Z" (.ofBits (.iadd (v# 1) (v# 0)))
  -- X: [X, Z, k, m, l, h, …]
  (.let_ "X" (.ofBits (.iadd (v# 4) (v# 1)))
  -- o: [o, X, Z, k, m, l, h, c, wy, wx, y, x]
  (.let_ "o" (.note (.rem "The root, scaled back; subnormal and overflowing ones go to the slow path.") <|
      .isub (.bits (.sqrt (.add (.mul (v# 0) (v# 0)) (.mul (v# 1) (v# 1)))))
      (.iadd (v# 2) (.word 0x80000000#32)))
  (.ite (.expect (.ult (.or (.isub (v# 4) (.word 0x00800000#32)) (.iadd (v# 0) (.word 0x00800000#32)))
      (.word 0x80000000#32)) true)
    (.ofBits (v# 0)) (crSlowIR (v# 11) (v# 10)))))))

/-- The program. -/
def p1Fn (name : String) : Fn2 := ⟨name, sortIR p1BodyIR⟩

private theorem slow_eval (x y : Binary32) :
    (hShellIR crKerIR).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      hypotfCR x y := hShellIR_run crKerIR_eval x y

private theorem crSlowIR_eval {Γ : List Ty} (x y : Exp Γ .f32) (ρ : Env Γ) :
    (crSlowIR x y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      hypotfCR (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold crSlowIR
  simp only [Exp.evalP, Env.pushT]
  exact slow_eval _ _

theorem p1Fn_run (name : String) (x y : Binary32) : (p1Fn name).run x y = hypotfP1 x y := by
  rw [Fn2.run, show (p1Fn name).body = sortIR _ from rfl, Exp.eval, sortIR_eval]
  unfold p1BodyIR sEnv clampIR hypotfP1 mP1
  generalize loW (wAbs x) (wAbs y) = l
  generalize hiW (wAbs x) (wAbs y) = h
  simp only [Exp.evalP, Env.get, crSlowIR_eval, decide_eq_true_eq]
  unfold p1Range oP1 sP1 sR kP1 clampW
  exact if_congr Iff.rfl rfl rfl

/-! ## The scaled kernel -/

private theorem hu24 : u = 1 / 2 ^ 24 := by rw [u_eq]; norm_num

private theorem rn_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ Model.roundAt fmt v := by
  have := Model.roundAt_mono fmt hv
  rwa [show Model.roundAt fmt 0 = 0 from roundAt_of_onGrid onGrid_zero] at this

private theorem grid_pow (k : ℤ) (h : -10 ≤ k) : OnGrid ((2 : ℝ) ^ k) :=
  ⟨1, k, by norm_num, by norm_num, by omega⟩

private theorem rn_le_of {v g : ℝ} (hg : OnGrid g) (h : v ≤ g) : Model.roundAt fmt v ≤ g := by
  have := Model.roundAt_mono fmt h
  rwa [roundAt_of_onGrid hg] at this

private theorem le_rn_of {v g : ℝ} (hg : OnGrid g) (h : g ≤ v) : g ≤ Model.roundAt fmt v := by
  have := Model.roundAt_mono fmt h
  rwa [roundAt_of_onGrid hg] at this

private theorem g4 : OnGrid (1 / 4) := by have := grid_pow (-2) (by norm_num); norm_num at this ⊢; exact this
private theorem g2 : OnGrid (1 / 2) := by have := grid_pow (-1) (by norm_num); norm_num at this ⊢; exact this
private theorem g1 : OnGrid 1 := by simpa using grid_pow 0 (by norm_num)
private theorem g32 : OnGrid (3 / 2) := ⟨3, -1, by norm_num, by norm_num, by norm_num⟩

/-- The rounded sum of the squares, `1/2 ≤ |X| ≤ 1` and `|Z| ≤ |X|`. -/
private theorem sR_spec {X Z : Binary32} (fX : Fin32 X) (fZ : Fin32 Z) (h1 : 1 / 2 ≤ |val X|)
    (h2 : |val X| ≤ 1) (h3 : |val Z| ≤ |val X|) :
    Fin32 (sR X Z) ∧ 1 / 4 ≤ val (sR X Z) ∧
      |Real.sqrt (val (sR X Z)) - norm (val X) (val Z)| ≤ 1 / 2 ^ 24 * norm (val X) (val Z) := by
  have q1 : 1 / 4 ≤ val X ^ 2 := by
    rw [← sq_abs]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 2)
  have q2 : val X ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
  have q3 : val Z ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h3.trans h2)
  have q0 : 0 ≤ val Z ^ 2 := sq_nonneg _
  have big : (8 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have f1 : Fin32 (X * X) := mul_fin fX fX (by
    rw [← sq, abs_of_nonneg (sq_nonneg _)]; linarith only [q2, big])
  have f2 : Fin32 (Z * Z) := mul_fin fZ fZ (by
    rw [← sq, abs_of_nonneg (sq_nonneg _)]; linarith only [q3, big])
  have v1 : val (X * X) = Model.roundAt fmt (val X ^ 2) := by rw [mul_val f1, sq]
  have v2 : val (Z * Z) = Model.roundAt fmt (val Z ^ 2) := by rw [mul_val f2, sq]
  have p1 : 1 / 4 ≤ val (X * X) := v1 ▸ le_rn_of g4 q1
  have p1' : val (X * X) ≤ 1 := v1 ▸ rn_le_of g1 q2
  have p2 : 0 ≤ val (Z * Z) := v2 ▸ rn_nonneg q0
  have p2' : val (Z * Z) ≤ 1 := v2 ▸ rn_le_of g1 q3
  have fr : Fin32 (sR X Z) := add_fin f1 f2 (by
    rw [abs_of_nonneg (add_nonneg (by linarith only [p1]) p2)]; linarith only [p1', p2', big])
  have vr : val (sR X Z) = Model.roundAt fmt (val (X * X) + val (Z * Z)) := add_val fr
  have r1 : 1 / 4 ≤ val (sR X Z) := vr ▸ le_rn_of g4 (by linarith only [p1, p2])
  have e1 := round_err (val X ^ 2)
  have e2 := round_err (val Z ^ 2)
  rw [← v1, abs_of_nonneg (sq_nonneg (val X)), hu24] at e1
  rw [← v2, abs_of_nonneg q0, hu24] at e2
  have e3 := rn_tight (z := val (X * X) + val (Z * Z)) (by
    rw [abs_of_nonneg (add_nonneg (by linarith only [p1]) p2)]
    exact (show (2 : ℝ) ^ (-125 : ℤ) ≤ 1 / 4 by norm_num).trans (by linarith only [p1, p2]))
  rw [← vr] at e3
  have hη : 8 * η ≤ 1 / 2 ^ 24 * (1 / 2 ^ 24) * (val X ^ 2 + val Z ^ 2) := by
    have : 8 * η ≤ 1 / 2 ^ 24 * (1 / 2 ^ 24) * (1 / 4) := by rw [η_eq]; norm_num
    linarith only [this, q1, q0]
  exact ⟨fr, r1, sqrt_sum_real (sq_nonneg _) q0 (by norm_num) (by norm_num) (two_zpow_pos _).le e1 e2
    (e3.trans (le_of_eq (by congr 1; norm_num))) hη⟩

/-- **The scaled root**, `N` the norm of `X` and `Z` or within `2^-49` of it below 1. -/
private theorem root_spec {X Z : Binary32} {N : ℝ} (fX : Fin32 X) (fZ : Fin32 Z) (h1 : 1 / 2 ≤ |val X|)
    (h2 : |val X| ≤ 1) (h3 : |val Z| ≤ |val X|) (hN1 : 1 / 2 ≤ N)
    (hN : N = norm (val X) (val Z) ∨
      (|N - norm (val X) (val Z)| ≤ 1 / 2 ^ 49 ∧ N ≤ 1 - 1 / 2 ^ 24 + 1 / 2 ^ 49)) :
    Fin32 (ExecFloat.Binary.sqrt (sR X Z)) ∧ 1 / 2 ≤ val (ExecFloat.Binary.sqrt (sR X Z)) ∧
      val (ExecFloat.Binary.sqrt (sR X Z)) ≤ 3 / 2 ∧
      |val (ExecFloat.Binary.sqrt (sR X Z)) - N| ≤ 2 * ulp N := by
  obtain ⟨fr, r1, e⟩ := sR_spec fX fZ h1 h2 h3
  have r0 : 0 ≤ val (sR X Z) := by linarith only [r1]
  have vT := sqrt_val fr r0
  have hN3 : norm (val X) (val Z) ≤ 29 / 20 := by
    unfold norm
    rw [Real.sqrt_le_left (by norm_num), ← sq_abs (val X), ← sq_abs (val Z)]
    have a := pow_le_pow_left₀ (abs_nonneg _) h2 2
    have b := pow_le_pow_left₀ (abs_nonneg _) (h3.trans h2) 2
    linarith only [a, b]
  have s1 : 1 / 2 ≤ Real.sqrt (val (sR X Z)) := Real.le_sqrt_of_sq_le (by linarith only [r1])
  have e' := abs_le.1 e
  refine ⟨sqrt_fin fr r0, vT ▸ le_rn_of g2 s1, vT ▸ rn_le_of g32 (by linarith only [e'.2, hN3]), ?_⟩
  rw [vT]
  refine rn_two ?_
  have hNa : |N| = N := abs_of_nonneg (by linarith only [hN1])
  rcases hN with hN | ⟨hN, hN2⟩
  · have hu := ulp_ge N
    rw [hNa, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
    rw [← hN] at e
    exact e.trans hu
  · have hu := ulp_ge_pow (v := N) (E := -1) (by rw [hNa]; norm_num at hN1 ⊢; exact hN1)
    refine le_trans ?_ hu
    rw [show (2 : ℝ) ^ ((-1 : ℤ) - 23) = 1 / 2 ^ 24 by norm_num]
    have n' := abs_le.1 hN
    rw [abs_le]; constructor <;> linarith only [n'.1, n'.2, e'.1, e'.2, hN2]

/-! ## Words -/

/-- A finite word of either sign with a nonzero exponent field. -/
private theorem abs_word {n : ℕ} (h : n < 2 ^ 32) (h1 : 2 ^ 23 ≤ n % 2 ^ 31)
    (h2 : n % 2 ^ 31 < 0x7f800000) :
    Fin32 (ExecFloat.Binary.ofNatBits n : Binary32) ∧
      |val (ExecFloat.Binary.ofNatBits n : Binary32)| = wordAbs32 (n % 2 ^ 31) := by
  have e := bits_lt32 n h
  have f : Fin32 (ExecFloat.Binary.ofNatBits n : Binary32) := (fin_iff_word _).2 (by rw [e]; omega)
  exact ⟨f, by rw [abs_val_word f (by rw [e]; exact h1), e]⟩

private theorem and_exp (h : BitVec 32) (hh : h.toNat < 2 ^ 31) :
    (h &&& 0x7f800000#32).toNat = h.toNat / 2 ^ 23 * 2 ^ 23 := by
  have e : h.toNat &&& ((2 ^ 8 - 1) <<< 23) = ((h.toNat >>> 23) &&& (2 ^ 8 - 1)) <<< 23 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hi : 23 ≤ i
    · simp only [hi, decide_true, Bool.true_and, Nat.add_sub_cancel' hi]
    · simp only [hi, decide_false, Bool.false_and, Bool.and_false]
  rw [BitVec.toNat_and, show (0x7f800000#32).toNat = (2 ^ 8 - 1) <<< 23 from rfl, e,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem kP1_toNat {h : BitVec 32} (hh : h.toNat < 2 ^ 31) :
    (kP1 h).toNat = 382 * 2 ^ 23 - h.toNat / 2 ^ 23 * 2 ^ 23 := by
  unfold kP1
  rw [BitVec.toNat_sub, and_exp h hh, show (0xbf000000#32).toNat = 382 * 2 ^ 23 from rfl]
  omega

/-- A scaled argument: a normal word at most 24 exponents below `h`. -/
private theorem arg_spec {w h : BitVec 32} (hh : h.toNat < 2 ^ 31) (h1 : 2 ^ 23 ≤ w.toNat)
    (h2 : w.toNat ≤ h.toNat) (h3 : h.toNat ≤ w.toNat + 24 * 2 ^ 23) :
    Fin32 (sP1 w h) ∧
      |val (sP1 w h)| = wordVal w.toNat * 2 ^ (126 - ((h.toNat / 2 ^ 23 : ℕ) : ℤ)) := by
  have hk := kP1_toNat hh
  have ht : (w + kP1 h).toNat = 382 * 2 ^ 23 - h.toNat / 2 ^ 23 * 2 ^ 23 + w.toNat := by
    rw [BitVec.toNat_add, hk]; omega
  obtain ⟨f, v⟩ := abs_word (n := 382 * 2 ^ 23 - h.toNat / 2 ^ 23 * 2 ^ 23 + w.toNat) (by omega) (by omega)
    (by omega)
  unfold sP1
  rw [ht]
  refine ⟨f, ?_⟩
  rw [v, wordVal_normal h1]
  exact wordAbs32_shift (by omega) (by omega)

/-- `X` is in `[1/2, 1)`. -/
private theorem x_range {h : BitVec 32} (h1 : 2 ^ 23 ≤ h.toNat) :
    1 / 2 ≤ wordVal h.toNat * 2 ^ (126 - ((h.toNat / 2 ^ 23 : ℕ) : ℤ)) ∧
      wordVal h.toNat * 2 ^ (126 - ((h.toNat / 2 ^ 23 : ℕ) : ℤ)) ≤ 1 - 1 / 2 ^ 24 := by
  rw [wordVal_normal h1]
  unfold wordAbs32
  rw [mul_assoc, ← zpow_add₀ (by norm_num), show ((h.toNat / 2 ^ 23 : ℕ) : ℤ) - 150 +
    (126 - ((h.toNat / 2 ^ 23 : ℕ) : ℤ)) = -24 by ring]
  have a : ((2 ^ 23 : ℕ) : ℝ) ≤ ((2 ^ 23 + h.toNat % 2 ^ 23 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right _ _
  have b : ((2 ^ 23 + h.toNat % 2 ^ 23 : ℕ) : ℝ) ≤ ((2 ^ 24 - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ^ 23 + h.toNat % 2 ^ 23 ≤ 2 ^ 24 - 1)
  generalize ((2 ^ 23 + h.toNat % 2 ^ 23 : ℕ) : ℝ) = m at a b
  norm_num at a b ⊢
  constructor <;> linarith only [a, b]

private theorem norm_scale {a b s : ℝ} (hs : 0 ≤ s) : norm (a * s) (b * s) = norm a b * s := by
  unfold norm
  rw [show (a * s) ^ 2 + (b * s) ^ 2 = (a ^ 2 + b ^ 2) * s ^ 2 by ring,
    Real.sqrt_mul' _ (sq_nonneg s), Real.sqrt_sq hs]

private theorem norm_abs (a b : ℝ) : norm |a| |b| = norm a b := by
  unfold norm; rw [sq_abs, sq_abs]

/-- Scaling back: the exponent added to the word of `R ∈ [1/2, 3/2]`. -/
private theorem back_spec {R : Binary32} {h o : BitVec 32} (hh : h.toNat < 2 ^ 31) (g1 : 2 ^ 23 ≤ h.toNat)
    (ho : o = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits R) - (kP1 h + 0x80000000#32))
    (hr : (o + 0x00800000#32).toNat < 2 ^ 31) (fR : Fin32 R) (h1 : 1 / 2 ≤ val R) (h3 : val R ≤ 3 / 2) :
    h.toNat < 0x7f800000 ∧ Fin32 (ExecFloat.Binary.ofNatBits o.toNat : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits o.toNat : Binary32) *
        2 ^ (126 - ((h.toNat / 2 ^ 23 : ℕ) : ℤ)) = val R := by
  have hk := kP1_toNat hh
  obtain ⟨w0, w1⟩ := word_pos fR (by linarith only [h1])
  have vR := val_eq_wordVal fR (by omega)
  obtain ⟨n, hn⟩ : ∃ n, n = ExecFloat.Binary.toNatBits R := ⟨_, rfl⟩
  rw [← hn] at vR w0 w1 ho
  have n1 : 126 * 2 ^ 23 ≤ n := by
    by_contra hc
    have := wordVal_lt (not_le.1 hc)
    rw [wordVal_normal (n := 126 * 2 ^ 23) (by norm_num), show wordAbs32 (126 * 2 ^ 23) = 1 / 2 by
      unfold wordAbs32; norm_num, ← vR] at this
    exact absurd h1 (not_le.2 this)
  have n2 : n < 128 * 2 ^ 23 := by
    by_contra hc
    have := wordVal_le (not_lt.1 hc)
    rw [wordVal_normal (n := 128 * 2 ^ 23) (by norm_num), show wordAbs32 (128 * 2 ^ 23) = 2 by
      unfold wordAbs32; norm_num, ← vR] at this
    linarith only [this, h3]
  have e : o.toNat = n + h.toNat / 2 ^ 23 * 2 ^ 23 - 126 * 2 ^ 23 := by
    rw [ho, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hk, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_add, e, show (0x00800000#32).toNat = 2 ^ 23 from rfl] at hr
  rw [e]
  have hf := fin_of_word (n := n + h.toNat / 2 ^ 23 * 2 ^ 23 - 126 * 2 ^ 23) (by omega)
  have hb := bits_lt32 (n + h.toNat / 2 ^ 23 * 2 ^ 23 - 126 * 2 ^ 23) (by omega)
  refine ⟨by omega, hf, ?_⟩
  rw [val_eq_wordVal hf (by rw [hb]; omega), hb, vR, wordVal_normal (by omega), wordVal_normal (by omega)]
  exact (wordAbs32_shift (by omega) (by omega)).symm

/-- `ulp` under a scaling between normal reals. -/
private theorem ulp_scale {N : ℝ} {k : ℤ} (h1 : 1 / 2 ≤ N * 2 ^ k) (h4 : N * 2 ^ k < 2) :
    ulp (N * 2 ^ k) ≤ ulp N * 2 ^ k := by
  have hk := two_zpow_pos k
  have h0 : 0 < N * 2 ^ k := by linarith only [h1]
  have hN : 0 < N := (mul_pos_iff_of_pos_right hk).1 h0
  have key : ∀ E : ℤ, (2 : ℝ) ^ E ≤ N * 2 ^ k → N * 2 ^ k < 2 ^ (E + 1) → -126 ≤ E →
      ulp (N * 2 ^ k) ≤ ulp N * 2 ^ k := by
    intro E a b hE
    have : (2 : ℝ) ^ (E - k) ≤ |N| := by
      rw [abs_of_pos hN, zpow_sub₀ (by norm_num), div_le_iff₀ hk]; exact a
    have h := mul_le_mul_of_nonneg_right (ulp_ge_pow this) hk.le
    rw [← zpow_add₀ (by norm_num), show E - k - 23 + k = E - 23 by ring] at h
    exact (ulp_le_pow h0.ne' (by rwa [abs_of_pos h0]) hE).trans h
  rcases lt_or_ge (N * 2 ^ k) 1 with h | h
  · exact key (-1) (by norm_num at h1 ⊢; exact h1) (by simpa using h) (by norm_num)
  · exact key 0 (by simpa using h) (by simpa using h4) (by norm_num)

/-- **The kernel** is within 2 ulp on the range. -/
theorem p1_spec {l h m : BitVec 32} (hm : m = clampW wClampP1 l h) (hlh : l.toNat ≤ h.toNat)
    (hh : h.toNat < 2 ^ 31) (hr : p1Range m (oP1 m h)) :
    h.toNat < 0x7f800000 ∧ 0 < h.toNat ∧
    Fin32 (ExecFloat.Binary.ofNatBits (oP1 m h).toNat : Binary32) ∧
      |val (ExecFloat.Binary.ofNatBits (oP1 m h).toNat : Binary32) -
          norm (wordVal h.toNat) (wordVal l.toNat)| ≤
        2 ^ (1 : ℤ) * ulp (norm (wordVal h.toNat) (wordVal l.toNat)) := by
  have hc := clampW_spec (K := wClampP1) (k := 24) rfl (by norm_num) hlh hh
  rw [← hm] at hc
  have hmh : m.toNat ≤ h.toNat := by rcases hc with ⟨e, -⟩ | ⟨e, -, -⟩ <;> rw [e] <;> omega
  have hhm : h.toNat ≤ m.toNat + 24 * 2 ^ 23 := by
    rcases hc with ⟨e, c⟩ | ⟨e, -, -⟩ <;> rw [e] <;> omega
  -- the test
  unfold p1Range at hr
  rw [BitVec.toNat_or, show (0x80000000#32).toNat = 2 ^ 31 from rfl] at hr
  have r1 := Nat.left_le_or.trans_lt hr
  have r2 := Nat.right_le_or.trans_lt hr
  rw [BitVec.toNat_sub, show (0x00800000#32).toNat = 2 ^ 23 from rfl] at r1
  have m1 : 2 ^ 23 ≤ m.toNat := by omega
  obtain ⟨fX, vX⟩ := arg_spec hh (m1.trans hmh) le_rfl (by omega)
  obtain ⟨fZ, vZ⟩ := arg_spec hh m1 hmh hhm
  obtain ⟨x1, x2⟩ := x_range (m1.trans hmh)
  rw [← vX] at x1 x2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 ^ (126 - ((h.toNat / 2 ^ 23 : ℕ) : ℤ)) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ two_zpow_pos _
  rw [← hs] at vX vZ
  have hL : wordVal l.toNat * s ≤ |val (sP1 h h)| := by
    rw [vX]; exact mul_le_mul_of_nonneg_right (wordVal_le hlh) hs0.le
  have hL0 : 0 ≤ wordVal l.toNat * s := mul_nonneg (wordVal_nonneg _) hs0.le
  have hZ3 : |val (sP1 m h)| ≤ |val (sP1 h h)| := by
    rw [vX, vZ]; exact mul_le_mul_of_nonneg_right (wordVal_le hmh) hs0.le
  -- the norm, scaled
  obtain ⟨N, hN⟩ : ∃ N, N = norm (wordVal h.toNat) (wordVal l.toNat) := ⟨_, rfl⟩
  have hNs : N * s = Real.sqrt (|val (sP1 h h)| ^ 2 + (wordVal l.toNat * s) ^ 2) := by
    rw [hN, ← norm_scale hs0.le, ← vX]; rfl
  have hsq : ∀ b : ℝ, |val (sP1 h h)| ≤ Real.sqrt (|val (sP1 h h)| ^ 2 + b ^ 2) := fun b =>
    Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg b])
  have hN1 : 1 / 2 ≤ N * s := by rw [hNs]; exact x1.trans (hsq _)
  have hN4 : N * s < 2 := by
    rw [hNs, Real.sqrt_lt' (by norm_num)]
    have a := pow_le_pow_left₀ (abs_nonneg _) x2 2
    have b := pow_le_pow_left₀ hL0 (hL.trans x2) 2
    norm_num at a b ⊢
    linarith only [a, b]
  have small : ∀ b : ℝ, 0 ≤ b → b ≤ |val (sP1 h h)| / 2 ^ 24 →
      Real.sqrt (|val (sP1 h h)| ^ 2 + b ^ 2) ≤ |val (sP1 h h)| + 1 / 2 ^ 49 := fun b b0 b1 => by
    rw [Real.sqrt_le_left (by linarith only [x1])]
    have k := pow_le_pow_left₀ b0 b1 2
    generalize |val (sP1 h h)| = X at x1 x2 k ⊢
    have k2 : X * X ≤ X := mul_le_of_le_one_left (by linarith only [x1]) (by linarith only [x2])
    have e : (X / 2 ^ 24) ^ 2 = X * X / 2 ^ 48 := by ring
    rw [e] at k
    have e2 : (X + 1 / 2 ^ 49) ^ 2 = X ^ 2 + X / 2 ^ 48 + 1 / 2 ^ 98 := by ring
    rw [e2]
    linarith only [k, k2]
  obtain ⟨fR, R1, R3, eR⟩ := root_spec (N := N * s) fX fZ x1 (by linarith only [x2]) hZ3 hN1 (by
    rcases hc with ⟨e, -⟩ | ⟨e, c1, c2⟩
    · left; rw [hNs, ← norm_abs, vZ, e]; rfl
    · right
      -- `|Z| = 2^-24·|X|`
      have hZX : |val (sP1 m h)| = |val (sP1 h h)| / 2 ^ 24 := by
        rw [vX, vZ, wordVal_normal m1, wordVal_normal (m1.trans hmh),
          wordAbs32_shift (a := h.toNat) (b := m.toNat) (k := -24) (by omega) (by omega)]
        norm_num; ring
      have hlZ : wordVal l.toNat * s ≤ |val (sP1 h h)| / 2 ^ 24 := by
        rw [← hZX, vZ]; exact mul_le_mul_of_nonneg_right (wordVal_lt c2).le hs0.le
      have a := small _ hL0 hlZ
      have b := small (|val (sP1 m h)|) (abs_nonneg _) hZX.le
      have c := hsq (wordVal l.toNat * s)
      have d := hsq (|val (sP1 m h)|)
      rw [← norm_abs]
      unfold norm
      rw [hNs]
      refine ⟨by rw [abs_le]; constructor <;> linarith only [a, b, c, d], ?_⟩
      linarith only [a, x2])
  obtain ⟨hf, fB, vB⟩ := back_spec (o := oP1 m h) hh (m1.trans hmh) rfl r2 fR R1 R3
  rw [← hs] at vB
  rw [← hN]
  refine ⟨hf, by omega, fB, ?_⟩
  rw [← vB, ← sub_mul, abs_mul, abs_of_pos hs0] at eR
  have hu : ulp (N * s) ≤ ulp N * s := by rw [hs] at hN1 hN4 ⊢; exact ulp_scale hN1 hN4
  rw [zpow_one]
  refine le_of_mul_le_mul_right (eR.trans ?_) hs0
  linarith only [hu]

/-! ## The promise -/

/-- `hypotf_cr` is within 2 ulp. -/
private theorem hypotfCR_p1 : HypotSpec32 hypotfCR 1 := by
  obtain ⟨h1, h2, h3⟩ := hypotfCR_spec
  refine ⟨fun x y hx hy => ?_, h3⟩
  by_cases hl : norm (val x) (val y) < ovf32
  · exact .inl (F32.close_of_rn (h1 x y hx hy hl) (by norm_num))
  · have hl := not_lt.1 hl
    refine .inr ⟨h2 x y hx hy hl, ?_⟩
    have := mul_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) 1).le
      (ulp32_nonneg (norm (val x) (val y)))
    linarith only [this, hl, max32_lt_ovf32]

private theorem hi_lt (x y : Binary32) : (hiW (wAbs x) (wAbs y)).toNat < 2 ^ 31 := by
  unfold hiW; split_ifs <;> rw [wAbs_toNat] <;> omega

/-- In the range both arguments are finite, and not both zero. -/
private theorem range_fin {x y : Binary32}
    (h : p1Range (mP1 x y) (oP1 (mP1 x y) (hiW (wAbs x) (wAbs y)))) :
    Fin32 x ∧ Fin32 y ∧ ¬ (val x = 0 ∧ val y = 0) := by
  obtain ⟨h', h0, -⟩ := p1_spec rfl (lo_le_hi _ _) (hi_lt x y) h
  obtain ⟨fx, fy⟩ := (fin_iff_hi x y).1 h'
  refine ⟨fx, fy, fun ⟨zx, zy⟩ => ?_⟩
  have e := norm_sorted fx fy
  have p : 0 < wordVal (hiW (wAbs x) (wAbs y)).toNat :=
    (wordVal_nonneg 0).trans_lt (wordVal_lt h0)
  rw [zx, zy] at e
  have q : (0 : ℝ) < norm (wordVal (hiW (wAbs x) (wAbs y)).toNat)
      (wordVal (loW (wAbs x) (wAbs y)).toNat) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos p 2) (sq_nonneg _))
  rw [← e] at q
  simp [norm] at q

/-- **`hypotf` within 2 ulp**, with no axiom. -/
theorem p1Fn_spec (name : String) : HypotSpec32 (p1Fn name).run 1 := by
  rw [show (p1Fn name).run = hypotfP1 from funext₂ (p1Fn_run name)]
  obtain ⟨h1, h2, h3, h4⟩ := hypotfCR_p1
  have off : ∀ {x y : Binary32}, ¬ p1Range (mP1 x y) (oP1 (mP1 x y) (hiW (wAbs x) (wAbs y))) →
      hypotfP1 x y = hypotfCR x y := fun h => by unfold hypotfP1; rw [ite_eq_right h]
  have ninf : ∀ {x : Binary32}, IsInf32 x → ¬ Fin32 x := by
    rintro x (h | h) <;> subst h <;> decide
  have nnan : ∀ {x : Binary32}, ExecFloat.Binary.isNaN x = true → ¬ Fin32 x := fun {x} hx h => by
    have h1 := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
    exact Bool.false_ne_true (h1.symm.trans h)
  refine ⟨fun x y fx fy => ?_, fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩
  · by_cases hr : p1Range (mP1 x y) (oP1 (mP1 x y) (hiW (wAbs x) (wAbs y)))
    · unfold hypotfP1
      rw [ite_eq_left hr, norm_sorted fx fy]
      exact .inl (p1_spec rfl (lo_le_hi _ _) (hi_lt x y) hr).2.2
    · rw [off hr]; exact h1 x y fx fy
  · rw [off fun hr => h.elim (fun h => ninf h (range_fin hr).1) fun h => ninf h (range_fin hr).2.1]
    exact h2 x y h
  · rw [off fun hr => h.elim (fun h => nnan h (range_fin hr).1) fun h => nnan h (range_fin hr).2.1]
    exact h3 x y h h'
  · rw [off fun hr => (range_fin hr).2.2 ⟨hx, hy⟩]; exact h4 x y fx fy hx hy

end Mathri.Hypot.F32
