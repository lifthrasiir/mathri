/-
`mathri_hypot3f_in` in the caller's rounding mode, for `Mathri.TryIn`. With `X = |x|`, `Y = |y|`,
`Z = |z|` in binary64, for `2^-124 ≤ max(X, Y, Z) < 1.5·2^126`:

    k = √((X² + Y²) + Z²);  the two binary32 around k, unless k is within 64 of its last places of one

Where that test fails, and for the other arguments (`axisIR`, on the words): if the other two are below
`2^-12` of the largest magnitude, the ends are next to it; else NaN, and the program of round-to-nearest
takes the arguments. One program, without FMA, for both builds.
-/
module

public import Mathri.Promise.TryIn
public import Mathri.Special.Hypot3.Promise
public import Mathri.Special.Hypot3.F32.IN.AnyFn
public import Mathri.Special.F32.RootTry
import Mathri.IR.ModeIn
import Mathri.F32.Class
import Mathri.F32.CellWords
import Mathri.F32.EndsX
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Special.Hypot3.F32.IN.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (truncF nanEnds EnclX)
open Mathri.Special.RootTry

set_option exponentiation.threshold 2000

/-! ## The proof -/

/-- What the program returns where it is not NaN. -/
def Right (x y z : Binary32) (p : Binary32 × Binary32) : Prop :=
  F32.Fin32 x ∧ F32.Fin32 y ∧ F32.Fin32 z ∧ ¬(F32.val x = 0 ∧ F32.val y = 0 ∧ F32.val z = 0) ∧
    EnclX p.1 p.2 (norm3 (F32.val x) (F32.val y) (F32.val z))

private theorem aw_toNat (x : Binary32) : (aw x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  F32.word_abs_toNat _ (F32.bits32_lt x)

private theorem max_toNat (a b : BitVec 32) : (maxW a b).toNat = max a.toNat b.toNat := by
  unfold maxW
  by_cases h : a.toNat < b.toNat
  · rw [ite_eq_left (decide_eq_true h)]; omega
  · rw [ite_eq_right (fun c => h (of_decide_eq_true c))]; omega

private theorem min_toNat (a b : BitVec 32) : (minW a b).toNat = min a.toNat b.toNat := by
  unfold minW
  by_cases h : a.toNat < b.toNat
  · rw [ite_eq_left (decide_eq_true h)]; omega
  · rw [ite_eq_right (fun c => h (of_decide_eq_true c))]; omega

/-- The largest word `M` and the second `D`: the squares of the values are `M²` and two of at most `D`. -/
private theorem sorted (a b c : ℕ) (f : ℕ → ℝ) :
    ∃ p q, p ≤ max (min a b) (min (max a b) c) ∧ q ≤ max (min a b) (min (max a b) c) ∧
      (p = max (min a b) (min (max a b) c) ∨ q = max (min a b) (min (max a b) c)) ∧
      f a + f b + f c = f (max (max a b) c) + f p + f q := by
  have h : max (max a b) c = a ∨ max (max a b) c = b ∨ max (max a b) c = c := by omega
  rcases h with h | h | h <;> rw [h]
  · exact ⟨b, c, by omega, by omega, by omega, by ring⟩
  · exact ⟨a, c, by omega, by omega, by omega, by ring⟩
  · exact ⟨a, b, by omega, by omega, by omega, by ring⟩

private theorem wv0 : F32.wordVal 0 = 0 := by norm_num [F32.wordVal]

private theorem wv_nonneg (n : ℕ) : 0 ≤ F32.wordVal n := wv0 ▸ F32.wordVal_le (Nat.zero_le n)

private theorem axis_spec (x y z : Binary32) :
    ExecFloat.Binary.isNaN (axisF (aw x) (aw y) (aw z)).1 = true ∨
      Right x y z (axisF (aw x) (aw y) (aw z)) := by
  unfold axisF endF
  set a := maxW (aw x) (aw y) with ha
  set m := maxW a (aw z) with hm
  set md := maxW (minW (aw x) (aw y)) (minW a (aw z)) with hd
  by_cases h1 : decide ((md + 0x067fffff#32).toNat < m.toNat) = true
  swap
  · rw [ite_eq_right h1]; exact Or.inl F32.nanEnds_nan
  rw [ite_eq_left h1]
  by_cases h2 : decide (m.toNat < 0x7f7fffff) = true
  swap
  · rw [ite_eq_right h2]; exact Or.inl F32.nanEnds_nan
  rw [ite_eq_left h2]
  right
  have mN : m.toNat = max (max (ExecFloat.Binary.toNatBits x % 2 ^ 31)
      (ExecFloat.Binary.toNatBits y % 2 ^ 31)) (ExecFloat.Binary.toNatBits z % 2 ^ 31) := by
    rw [hm, ha, max_toNat, max_toNat, aw_toNat, aw_toNat, aw_toNat]
  have dN : md.toNat = max (min (ExecFloat.Binary.toNatBits x % 2 ^ 31)
      (ExecFloat.Binary.toNatBits y % 2 ^ 31))
      (min (max (ExecFloat.Binary.toNatBits x % 2 ^ 31) (ExecFloat.Binary.toNatBits y % 2 ^ 31))
        (ExecFloat.Binary.toNatBits z % 2 ^ 31)) := by
    rw [hd, ha, max_toNat, min_toNat, min_toNat, max_toNat, aw_toNat, aw_toNat, aw_toNat]
  rw [decide_eq_true_eq] at h2
  have dm : md.toNat ≤ m.toNat := by rw [mN, dN]; omega
  rw [decide_eq_true_eq, BitVec.toNat_add, show (0x067fffff#32).toNat = 0x067fffff from rfl] at h1
  have g : md.toNat + 13 * 2 ^ 23 ≤ m.toNat := by omega
  obtain ⟨fx, vx⟩ := abs_word (x := x) (by omega)
  obtain ⟨fy, vy⟩ := abs_word (x := y) (by omega)
  obtain ⟨fz, vz⟩ := abs_word (x := z) (by omega)
  obtain ⟨p, q, hp, hq, hpq, e⟩ := sorted (ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (ExecFloat.Binary.toNatBits y % 2 ^ 31) (ExecFloat.Binary.toNatBits z % 2 ^ 31)
    (fun n => F32.wordVal n ^ 2)
  rw [← mN] at e
  rw [← dN] at hp hq hpq
  have S : F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2 =
      F32.wordVal m.toNat ^ 2 + F32.wordVal p ^ 2 + F32.wordVal q ^ 2 := by
    rw [← sq_abs (F32.val x), ← sq_abs (F32.val y), ← sq_abs (F32.val z), vx, vy, vz]; exact e
  have M0 : 0 < F32.wordVal m.toNat := wv0 ▸ F32.wordVal_lt (show 0 < m.toNat by omega)
  have nz : ¬(F32.val x = 0 ∧ F32.val y = 0 ∧ F32.val z = 0) := by
    rintro ⟨ex, ey, ez⟩
    rw [ex, ey, ez] at S
    have s1 := pow_pos M0 2
    have s2 := sq_nonneg (F32.wordVal p)
    have s3 := sq_nonneg (F32.wordVal q)
    rw [zero_pow (by norm_num)] at S
    linarith only [S, s1, s2, s3]
  refine ⟨fx, fy, fz, nz, ?_⟩
  rw [norm3, S]
  have f : F32.Fin32 (ExecFloat.Binary.ofNatBits m.toNat) := F32.fin_of_word (by omega)
  have v : F32.val (ExecFloat.Binary.ofNatBits m.toNat : Binary32) = F32.wordVal m.toNat := by
    have t := F32.toNatBits_ofNatBits32 m.toNat (by omega)
    rw [F32.val_eq_wordVal f (by rw [t]; omega), t]
  by_cases h3 : md = 0#32
  · rw [ite_eq_left (decide_eq_true h3)]
    have d0 : md.toNat = 0 := by rw [h3]; rfl
    rw [show p = 0 by omega, show q = 0 by omega, wv0, zero_pow (by norm_num), add_zero, add_zero,
      Real.sqrt_sq M0.le, ← v]
    exact F32.enclX_self f
  rw [ite_eq_right (fun c => h3 (of_decide_eq_true c))]
  have d0 : 0 < md.toNat := Nat.pos_of_ne_zero fun c => h3 (BitVec.eq_of_toNat_eq (by rw [c]; rfl))
  have m1 : (m + 1#32).toNat = m.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl]; omega
  have G := gap g
  have P : F32.wordVal p < F32.wordVal m.toNat / 4096 := lt_of_le_of_lt (F32.wordVal_le hp) G
  have Q : F32.wordVal q < F32.wordVal m.toNat / 4096 := lt_of_le_of_lt (F32.wordVal_le hq) G
  have U := succ_gap (a := m.toNat) (by omega)
  -- one of the two smaller ones is `md > 0`
  have pos : 0 < F32.wordVal p ^ 2 + F32.wordVal q ^ 2 := by
    have D : md.toNat ≤ p ∨ md.toNat ≤ q := hpq.imp ge_of_eq ge_of_eq
    have W : 0 < F32.wordVal md.toNat := wv0 ▸ F32.wordVal_lt d0
    rcases D with D | D
    · have s1 := pow_pos (lt_of_lt_of_le W (F32.wordVal_le D)) 2
      have s2 := sq_nonneg (F32.wordVal q)
      linarith only [s1, s2]
    · have s1 := pow_pos (lt_of_lt_of_le W (F32.wordVal_le D)) 2
      have s2 := sq_nonneg (F32.wordVal p)
      linarith only [s1, s2]
  have p0 := wv_nonneg p
  have q0 := wv_nonneg q
  set M := F32.wordVal m.toNat with hM
  have lo : M < Real.sqrt (M ^ 2 + F32.wordVal p ^ 2 + F32.wordVal q ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith only [pos])
  have hi : Real.sqrt (M ^ 2 + F32.wordVal p ^ 2 + F32.wordVal q ^ 2) < F32.wordVal (m.toNat + 1) := by
    refine lt_of_lt_of_le ?_ U
    have u0 : 0 < M + M / 2 ^ 24 := by positivity
    rw [Real.sqrt_lt' u0]
    have s1 := pow_lt_pow_left₀ P p0 (n := 2) (by norm_num)
    have s2 := pow_lt_pow_left₀ Q q0 (n := 2) (by norm_num)
    have s3 := pow_pos M0 2
    have e : (M + M / 2 ^ 24) ^ 2 = M ^ 2 * (1 + 1 / 2 ^ 24) ^ 2 := by ring
    rw [div_pow] at s1 s2
    rw [e]
    linarith only [s1, s2, s3]
  have r := F32.enclX_words (W := m.toNat) (by omega) lo hi false
  simp only [Bool.false_eq_true, ite_false] at r
  rw [m1]
  exact r

private theorem ok_max (w : BitVec 32) (h : okW w = true) :
    0x01800000 ≤ w.toNat ∧ w.toNat < 0x7ec00000 := by
  unfold okW at h
  rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_sub,
    show (0x01800000#32).toNat = 0x01800000 from rfl,
    show (0x7d400000#32).toNat = 0x7d400000 from rfl] at h
  have := w.isLt
  omega

/-- The sum of the three squares in the mode `m`. -/
private noncomputable def sumM (m : Mode) (a b c : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.mul a a m) (ExecFloat.Binary.mul b b m) m)
    (ExecFloat.Binary.mul c c m) m

private theorem sum_spec (m : Mode) {x y z : Binary32} (fx : F32.Fin32 x) (fy : F32.Fin32 y)
    (fz : F32.Fin32 z) (Xt : |F32.val x| ≤ 3 / 2 * 2 ^ 126) (Yt : |F32.val y| ≤ 3 / 2 * 2 ^ 126)
    (Zt : |F32.val z| ≤ 3 / 2 * 2 ^ 126) :
    Fin64 (sumM m (x64 m x) (x64 m y) (x64 m z)) ∧
      |val (sumM m (x64 m x) (x64 m y) (x64 m z)) - (F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2)| ≤
        8 * u * (F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2) := by
  have ext : ∀ v : Binary32, F32.Fin32 v → Fin64 (x64 m v) ∧ val (x64 m v) = |F32.val v| := by
    intro v f
    obtain ⟨g, e⟩ := extM_spec m (F32.abs_fin f)
    exact ⟨g, e.trans (F32.val_abs f)⟩
  obtain ⟨fa, va⟩ := ext x fx
  obtain ⟨fb, vb⟩ := ext y fy
  obtain ⟨fc, vc⟩ := ext z fz
  have small : ∀ v : Binary32, F32.Fin32 v → |F32.val v| = 0 ∨ 1 / 2 ^ 149 ≤ |F32.val v| := by
    intro v f
    have h31 : ExecFloat.Binary.toNatBits v % 2 ^ 31 < 0x7f800000 := by
      have t := F32.abs_fin f
      rw [F32.Fin32, F32.fin_iff_word, F32.toNatBits_abs32] at t
      omega
    rw [(abs_word h31).2]
    rcases Nat.eq_zero_or_pos (ExecFloat.Binary.toNatBits v % 2 ^ 31) with e | e
    · rw [e]; exact Or.inl wv0
    · have t := F32.wordVal_le (show 1 ≤ ExecFloat.Binary.toNatBits v % 2 ^ 31 from e)
      rw [show F32.wordVal 1 = 1 / 2 ^ 149 by
        rw [F32.wordVal, ite_eq_left (by norm_num), Nat.cast_one, one_mul,
          show (-149 : ℤ) = -((149 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, one_div]] at t
      exact Or.inr t
  have sqb : ∀ v : Binary32, F32.Fin32 v → F32.val v ^ 2 = 0 ∨ 1 / 2 ^ 298 ≤ F32.val v ^ 2 := by
    intro v f
    rw [← sq_abs]
    rcases small v f with e | e
    · exact Or.inl (by rw [e, zero_pow (by norm_num)])
    · have t := pow_le_pow_left₀ (by positivity) e 2
      rw [show ((1 : ℝ) / 2 ^ 149) ^ 2 = 1 / 2 ^ 298 by norm_num] at t
      exact Or.inr t
  have top2 : ∀ t : ℝ, 0 ≤ t → t ≤ 2 ^ 300 → |t| ≤ 2 ^ (1023 : ℤ) := fun t h0 h1 => by
    have : (2 : ℝ) ^ 300 ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [abs_of_nonneg h0]; exact h1.trans this
  -- the squares
  have sq : ∀ v : Binary32, ∀ a : Binary64, F32.Fin32 v → Fin64 a → val a = |F32.val v| →
      |F32.val v| ≤ 3 / 2 * 2 ^ 126 → Fin64 (ExecFloat.Binary.mul a a m) ∧
        (1 - 1 / 2 ^ 52) * F32.val v ^ 2 ≤ val (ExecFloat.Binary.mul a a m) ∧
        val (ExecFloat.Binary.mul a a m) ≤ (1 + 1 / 2 ^ 52) * F32.val v ^ 2 := by
    intro v a f fa va vt
    have e : val a * val a = F32.val v ^ 2 := by rw [va, ← pow_two, sq_abs]
    have le : F32.val v ^ 2 ≤ 2 ^ 255 := by
      have t := pow_le_pow_left₀ (abs_nonneg _) vt 2
      rw [sq_abs] at t
      exact t.trans (by norm_num)
    obtain ⟨g, w⟩ := mulM_spec m fa fa (by
      rw [e]
      exact top2 _ (sq_nonneg _) (le.trans (by norm_num)))
    rw [e] at w
    have r := round_bounds m (z := F32.val v ^ 2) ((sqb v f).imp_right fun h => by
      have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 298 := by norm_num
      exact this.trans h)
    rw [← w] at r
    exact ⟨g, r⟩
  obtain ⟨g1, l1, u1⟩ := sq x _ fx fa va Xt
  obtain ⟨g2, l2, u2⟩ := sq y _ fy fb vb Yt
  obtain ⟨g3, l3, u3⟩ := sq z _ fz fc vc Zt
  set P := val (ExecFloat.Binary.mul (x64 m x) (x64 m x) m) with hP
  set Q := val (ExecFloat.Binary.mul (x64 m y) (x64 m y) m) with hQ
  set R := val (ExecFloat.Binary.mul (x64 m z) (x64 m z) m) with hR
  -- the sums
  have zb : ∀ t T : ℝ, (1 - 1 / 2 ^ 52) * T ≤ t → (T = 0 ∨ 1 / 2 ^ 298 ≤ T) →
      t ≤ (1 + 1 / 2 ^ 52) * T → t = 0 ∨ 1 / 2 ^ 300 ≤ t := by
    intro t T l h u
    rcases h with h | h
    · rw [h, mul_zero] at l u
      exact Or.inl (le_antisymm u l)
    · have : (1 : ℝ) / 2 ^ 300 ≤ (1 - 1 / 2 ^ 52) * (1 / 2 ^ 298) := by norm_num
      exact Or.inr (this.trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans l))
  have Pb := zb P _ l1 (sqb x fx) u1
  have Qb := zb Q _ l2 (sqb y fy) u2
  have Rb := zb R _ l3 (sqb z fz) u3
  have nn : ∀ t : ℝ, t = 0 ∨ 1 / 2 ^ 300 ≤ t → 0 ≤ t := fun t h =>
    h.elim (fun e => e.ge) fun h => le_trans (by positivity) h
  have P0 := nn P Pb
  have Q0 := nn Q Qb
  have R0 := nn R Rb
  have weak : ∀ t : ℝ, t = 0 ∨ 1 / 2 ^ 300 ≤ t → t = 0 ∨ 1 / 2 ^ 301 ≤ t := fun t h =>
    h.imp_right fun h => le_trans (by norm_num) h
  have add0 : ∀ s t : ℝ, s = 0 ∨ 1 / 2 ^ 300 ≤ s → t = 0 ∨ 1 / 2 ^ 300 ≤ t →
      s + t = 0 ∨ 1 / 2 ^ 300 ≤ s + t := by
    intro s t hs ht
    rcases hs with hs | hs
    · rw [hs, zero_add]; exact ht
    · exact Or.inr (by linarith only [hs, nn t ht])
  have far : ∀ t : ℝ, t = 0 ∨ 1 / 2 ^ 301 ≤ t → t = 0 ∨ 1 / 2 ^ 1000 ≤ t := fun t h =>
    h.imp_right fun h => by
      have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 301 := by norm_num
      exact this.trans h
  have bnd : ∀ v : Binary32, |F32.val v| ≤ 3 / 2 * 2 ^ 126 → F32.val v ^ 2 ≤ 2 ^ 254 * (9 / 16) := by
    intro v h
    have t := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at t
    exact t.trans (by norm_num)
  have Xs := bnd x Xt
  have Ys := bnd y Yt
  have Zs := bnd z Zt
  have Pt : P ≤ 2 ^ 260 := by
    refine u1.trans (le_trans (mul_le_mul_of_nonneg_left Xs (by norm_num)) (by norm_num))
  have Qt : Q ≤ 2 ^ 260 := by
    refine u2.trans (le_trans (mul_le_mul_of_nonneg_left Ys (by norm_num)) (by norm_num))
  have Rt : R ≤ 2 ^ 260 := by
    refine u3.trans (le_trans (mul_le_mul_of_nonneg_left Zs (by norm_num)) (by norm_num))
  have p260 : (2 : ℝ) ^ 260 + 2 ^ 260 ≤ 2 ^ 270 := by norm_num
  have p270 : (2 : ℝ) ^ 270 ≤ 2 ^ 300 := by norm_num
  obtain ⟨g4, w4⟩ := addM_spec m g1 g2 (by
    rw [← hP, ← hQ]
    exact top2 _ (by linarith only [P0, Q0]) (by linarith only [Pt, Qt, p260, p270]))
  rw [← hP, ← hQ] at w4
  have r4 := round_bounds m (far _ (weak _ (add0 P Q Pb Qb)))
  rw [← w4] at r4
  set T := val (ExecFloat.Binary.add (ExecFloat.Binary.mul (x64 m x) (x64 m x) m)
    (ExecFloat.Binary.mul (x64 m y) (x64 m y) m) m) with hT
  have Tb : T = 0 ∨ 1 / 2 ^ 301 ≤ T := by
    rcases add0 P Q Pb Qb with h | h
    · rw [h, mul_zero, mul_zero] at r4; exact Or.inl (le_antisymm r4.2 r4.1)
    · have : (1 : ℝ) / 2 ^ 301 ≤ (1 - 1 / 2 ^ 52) * (1 / 2 ^ 300) := by norm_num
      exact Or.inr (this.trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans r4.1))
  have T0 : 0 ≤ T := Tb.elim (fun e => e.ge) fun h => le_trans (by positivity) h
  have Tt : T ≤ 2 ^ 270 := by
    refine r4.2.trans ?_
    have : (1 + 1 / 2 ^ 52) * ((2 : ℝ) ^ 260 + 2 ^ 260) ≤ 2 ^ 270 := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add Pt Qt) (by norm_num)) this
  obtain ⟨g5, w5⟩ := addM_spec m g4 g3 (by
    rw [← hT, ← hR]
    have : (2 : ℝ) ^ 270 + 2 ^ 260 ≤ 2 ^ 300 := by norm_num
    exact top2 _ (by linarith only [T0, R0]) (by linarith only [Tt, Rt, this]))
  rw [← hT, ← hR] at w5
  have r5 := round_bounds m (z := T + R) (far _ (by
    rcases Rb with h | h
    · rw [h, add_zero]; exact Tb
    · exact Or.inr (le_trans (by norm_num : (1 : ℝ) / 2 ^ 301 ≤ 1 / 2 ^ 300) (by linarith only [h, T0]))))
  rw [← w5] at r5
  unfold sumM
  set S := F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2 with hS
  have Sp : 0 ≤ S := by rw [hS]; positivity
  refine ⟨g5, ?_⟩
  have sx := sq_nonneg (F32.val x)
  have sy := sq_nonneg (F32.val y)
  have sz := sq_nonneg (F32.val z)
  have a1 : (1 - 1 / 2 ^ 52) ^ 2 * (F32.val x ^ 2 + F32.val y ^ 2) ≤ T := by
    have := mul_le_mul_of_nonneg_left (add_le_add l1 l2) (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 52 by norm_num)
    refine le_trans (le_of_eq (by ring)) (this.trans r4.1)
  have a2 : T ≤ (1 + 1 / 2 ^ 52) ^ 2 * (F32.val x ^ 2 + F32.val y ^ 2) := by
    have := mul_le_mul_of_nonneg_left (add_le_add u1 u2) (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 52 by norm_num)
    refine r4.2.trans (this.trans (le_of_eq (by ring)))
  have c1 : (1 - 1 / 2 ^ 52) ^ 2 * F32.val z ^ 2 ≤ R := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ sz) l3
    norm_num
  have c2 : R ≤ (1 + 1 / 2 ^ 52) ^ 2 * F32.val z ^ 2 := by
    refine u3.trans (mul_le_mul_of_nonneg_right ?_ sz)
    norm_num
  have lo : (1 - 1 / 2 ^ 52) ^ 2 * S ≤ T + R := by rw [hS]; linarith only [a1, c1]
  have hi : T + R ≤ (1 + 1 / 2 ^ 52) ^ 2 * S := by rw [hS]; linarith only [a2, c2]
  have l := mul_le_mul_of_nonneg_left lo (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 52 by norm_num)
  have h := mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 52 by norm_num)
  have k1 : 1 - 8 / 2 ^ 53 ≤ (1 - 1 / 2 ^ 52 : ℝ) * (1 - 1 / 2 ^ 52) ^ 2 := by norm_num
  have k2 : (1 + 1 / 2 ^ 52 : ℝ) * (1 + 1 / 2 ^ 52) ^ 2 ≤ 1 + 8 / 2 ^ 53 := by norm_num
  have m1 := mul_le_mul_of_nonneg_right k1 Sp
  have m2 := mul_le_mul_of_nonneg_right k2 Sp
  rw [show u = 1 / 2 ^ 53 by norm_num [u], abs_le]
  constructor <;> linarith only [l, h, m1, m2, r5.1, r5.2]

private theorem ker_spec (m : Mode) {x y z : Binary32}
    (h : okW (maxW (maxW (aw x) (aw y)) (aw z)) = true) (w : Binary32 × Binary32) :
    truncF 64#32 (kerM m (x64 m x) (x64 m y) (x64 m z)) w = w ∨
      Right x y z (truncF 64#32 (kerM m (x64 m x) (x64 m y) (x64 m z)) w) := by
  have c := ok_max (maxW (maxW (aw x) (aw y)) (aw z)) h
  rw [max_toNat, max_toNat, aw_toNat, aw_toNat, aw_toNat] at c
  obtain ⟨c1, c2⟩ := c
  obtain ⟨fx, vx⟩ := abs_word (x := x) (by omega)
  obtain ⟨fy, vy⟩ := abs_word (x := y) (by omega)
  obtain ⟨fz, vz⟩ := abs_word (x := z) (by omega)
  -- the values
  have top : ∀ v : Binary32, ExecFloat.Binary.toNatBits v % 2 ^ 31 < 0x7ec00000 →
      F32.wordVal (ExecFloat.Binary.toNatBits v % 2 ^ 31) ≤ 3 / 2 * 2 ^ 126 := fun v hv => by
    have t := F32.wordVal_le hv.le
    rwa [show F32.wordVal 0x7ec00000 = 3 / 2 * 2 ^ 126 by norm_num [F32.wordVal, F32.wordAbs32]] at t
  have Xt : |F32.val x| ≤ 3 / 2 * 2 ^ 126 := vx ▸ top x (by omega)
  have Yt : |F32.val y| ≤ 3 / 2 * 2 ^ 126 := vy ▸ top y (by omega)
  have Zt : |F32.val z| ≤ 3 / 2 * 2 ^ 126 := vz ▸ top z (by omega)
  set S := F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2 with hS
  -- the largest magnitude
  have big : ∃ t : ℝ, (1 / 2 ^ 124 : ℝ) ≤ t ∧ t ^ 2 ≤ S := by
    have M : ∀ v : Binary32, F32.Fin32 v → 0x01800000 ≤ ExecFloat.Binary.toNatBits v % 2 ^ 31 →
        ExecFloat.Binary.toNatBits v % 2 ^ 31 < 0x7f800000 → (1 / 2 ^ 124 : ℝ) ≤ |F32.val v| := by
      intro v _ h h'
      have t := F32.wordVal_le h
      rwa [← (abs_word h').2, show F32.wordVal 0x01800000 = 1 / 2 ^ 124 by
        norm_num [F32.wordVal, F32.wordAbs32]] at t
    have sx := sq_nonneg (F32.val x)
    have sy := sq_nonneg (F32.val y)
    have sz := sq_nonneg (F32.val z)
    rcases (le_max_iff.1 c1) with h | h
    rcases (le_max_iff.1 h) with h | h
    · exact ⟨_, M x fx h (by omega), by rw [sq_abs, hS]; linarith only [sy, sz]⟩
    · exact ⟨_, M y fy h (by omega), by rw [sq_abs, hS]; linarith only [sx, sz]⟩
    · exact ⟨_, M z fz h (by omega), by rw [sq_abs, hS]; linarith only [sx, sy]⟩
  obtain ⟨t, t0, t1⟩ := big
  have S0 : (1 / 2 ^ 124) ^ 2 ≤ S := (pow_le_pow_left₀ (by positivity) t0 2).trans t1
  have S1 : S ≤ (29 / 10 * 2 ^ 126) ^ 2 := by
    have q : ∀ v : Binary32, |F32.val v| ≤ 3 / 2 * 2 ^ 126 → F32.val v ^ 2 ≤ 9 / 4 * (2 ^ 126) ^ 2 :=
      fun v h => by
        have t := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs] at t
        exact t.trans (le_of_eq (by ring))
    have h1 := q x Xt
    have h2 := q y Yt
    have h3 := q z Zt
    have k := sq_nonneg ((2 : ℝ) ^ 126)
    rw [hS, mul_pow]
    linarith only [h1, h2, h3, k]
  have Sp : 0 ≤ S := le_trans (by positivity) S0
  obtain ⟨g5, hp⟩ := sum_spec m fx fy fz Xt Yt Zt
  rw [← hS] at hp
  change truncF 64#32 (ExecFloat.Binary.sqrt (sumM m (x64 m x) (x64 m y) (x64 m z)) m) w = w ∨
    Right x y z (truncF 64#32 (ExecFloat.Binary.sqrt (sumM m (x64 m x) (x64 m y) (x64 m z)) m) w)
  refine (root_ends m g5 S0 S1 hp w).imp_right fun e => ⟨fx, fy, fz, ?_, ?_⟩
  · rintro ⟨ex, ey, ez⟩
    have h0 : S = 0 := by rw [hS, ex, ey, ez]; norm_num
    rw [h0] at S0
    exact absurd S0 (by norm_num)
  · rw [norm3, ← hS]; exact e

/-- **Right or NaN**, in every mode. -/
theorem in_spec (m : Mode) (x y z : Binary32) :
    ExecFloat.Binary.isNaN (inM m x y z).1 = true ∨ Right x y z (inM m x y z) := by
  unfold inM
  split_ifs with h
  · rcases ker_spec m h (axisF (aw x) (aw y) (aw z)) with e | e
    · rw [e]; exact axis_spec x y z
    · exact Or.inr e
  · exact axis_spec x y z

/-- The special inputs, for a program that is `e` or has three finite arguments, not all zero. -/
private theorem ends_of {e g : Binary32 → Binary32 → Binary32 → Binary32} (he : Ends32 e)
    (h : ∀ x y z, g x y z = e x y z ∨ (F32.Fin32 x ∧ F32.Fin32 y ∧ F32.Fin32 z ∧
      ¬(F32.val x = 0 ∧ F32.val y = 0 ∧ F32.val z = 0))) : Ends32 g := by
  obtain ⟨h1, h2, h3⟩ := he
  have inf : ∀ v : Binary32, Mathri.Hypot.IsInf32 v → ¬F32.Fin32 v := by
    rintro v (rfl | rfl) f
    · exact absurd f (by unfold F32.Fin32; decide +kernel)
    · exact absurd f (by unfold F32.Fin32; decide +kernel)
  have nan : ∀ v : Binary32, ExecFloat.Binary.isNaN v = true → ¬F32.Fin32 v := fun v hv f =>
    Bool.false_ne_true ((Mathri.F32.not_nan_of_fin f).symm.trans hv)
  refine ⟨fun x y z a => ?_, fun x y z a b => ?_, fun x y z a b c d e' f => ?_⟩
  · rcases h x y z with e | ⟨fx, fy, fz, -⟩
    · rw [e]; exact h1 x y z a
    · rcases a with a | a | a
      exacts [(inf x a fx).elim, (inf y a fy).elim, (inf z a fz).elim]
  · rcases h x y z with e | ⟨fx, fy, fz, -⟩
    · rw [e]; exact h2 x y z a b
    · rcases a with a | a | a
      exacts [(nan x a fx).elim, (nan y a fy).elim, (nan z a fz).elim]
  · rcases h x y z with h | ⟨-, -, -, n⟩
    · rw [h]; exact h3 x y z a b c d e' f
    · exact (n ⟨d, e', f⟩).elim

/-- The `TryIn` of `mathri_hypot3f_in`, without FMA. -/
def hypot3fTryIn : TryIn where
  F := hypot3fIn
  onRun := Spec32In
  promise_iff f := by
    have e : f.runM .nearest = f.run := by
      funext x y z; simp only [Fn3I.runM, Fn3I.run, Exp.evalM_nearest]
    change Spec32In f.run ↔ Spec32In (f.runM .nearest)
    rw [e]
  fn := inFn
  anyMode m f hf := by
    change Spec32In (fun x y z =>
      if ExecFloat.Binary.isNaN (inFn.runM m x y z).1 then f x y z else inFn.runM m x y z)
    simp only [inFn_runM]
    obtain ⟨h1, h2, h3⟩ := hf
    have key : ∀ x y z : Binary32,
        (if ExecFloat.Binary.isNaN (inM m x y z).1 then f x y z else inM m x y z) = f x y z ∨
          ((if ExecFloat.Binary.isNaN (inM m x y z).1 then f x y z else inM m x y z) = inM m x y z ∧
            Right x y z (inM m x y z)) := by
      intro x y z
      split_ifs with n
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, (in_spec m x y z).resolve_left n⟩
    refine ⟨fun x y z fx fy fz => ?_, ends_of h2 fun x y z => ?_, ends_of h3 fun x y z => ?_⟩
    · rcases key x y z with e | ⟨e, -, -, -, -, c⟩
      · simp only [e]; exact h1 x y z fx fy fz
      · simp only [e]; exact c
    · rcases key x y z with e | ⟨-, a, b, c, d, -⟩
      · exact Or.inl (by simp only [e])
      · exact Or.inr ⟨a, b, c, d⟩
    · rcases key x y z with e | ⟨-, a, b, c, d, -⟩
      · exact Or.inl (by simp only [e])
      · exact Or.inr ⟨a, b, c, d⟩
  theorem_ := "Mathri.Special.Hypot3.F32.IN.AnyMode.hypot3fTryIn"

end Mathri.Special.Hypot3.F32.IN.AnyMode
