/-
The frame of the binary64 `atan2` and `atan2pi` with FMA (`flatIR`): one test, the kernel when
`|y/x|` is within about `2^±55`, whatever the magnitudes, and `rest` elsewhere. The kernel gets the
operands with the exponent of the larger one traded for that of `1/2` (`k`, subtracted from the
words), which is exact and leaves the angle alone (`flat_near`). `rest` is inline: SPMD code, which
evaluates both sides on vectors, then goes lane by lane for almost no input.
-/
module

public import Mathri.IR.Mode64
public import Mathri.F64.Word
public import Mathri.Real.Atan2
import Mathri.F64.Sign
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `[hi, lo, inv, ax, ay, ux, uy, x, y]`: the words of the larger and the smaller magnitude, whether
`|y| > |x|`, the words of `|x|`, `|y|`, `x`, `y`, and the operands. -/
abbrev Flat : List Ty := [.u64, .u64, .bool, .u64, .u64, .u64, .u64, .f64, .f64]

/-- `Flat` below `k`. -/
abbrev FlatK : List Ty := .u64 :: Flat

/-- The sign is clear when `56·2^52 ≤ hi < 2047·2^52` and `hi - lo ≤ 55·2^52`. -/
def flatT (lo hi : BitVec 64) : BitVec 64 :=
  ((hi - 0x0380000000000000#64) ||| (0x7fefffffffffffff#64 - hi)) ||| (0x0370000000000000#64 - (hi - lo))

/-- What the exponents lose: that of `hi` becomes that of `1/2`. -/
def flatK (hi : BitVec 64) : BitVec 64 := ((hi >>> 52) <<< 52) - 0x3fe0000000000000#64

/-- The words, on `[x, y]`. -/
def flatLetsIR {τ : Ty} (b : Exp Flat τ) : Exp [.f64, .f64] τ :=
  -- [uy, x, y], [ux, uy, x, y], [ay, ux, uy, x, y], [ax, ay, ux, uy, x, y]
  .let_ "uy" (.note (.rem "The words of y and x and of |y| and |x|; lo, hi: the smaller and the larger.")
      (.bits64 (v# 1)))
  (.let_ "ux" (.bits64 (v# 1))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  -- [inv, …], [lo, inv, …], [hi, lo, inv, …]
  (.let_ "inv" (.ult (v# 0) (v# 1))
  (.let_ "lo" (.ite (v# 0) (v# 1) (v# 2))
  (.let_ "hi" (.ite (v# 1) (v# 3) (v# 2)) b))))))

/-- `near` below `k`, or `rest`, on `[x, y]`. -/
def flatIR {τ : Ty} (near : Exp FlatK τ) (rest : Exp Flat τ) : Exp [.f64, .f64] τ :=
  flatLetsIR (.ite (.expect (.ult (.or (.or (.isub (v# 0) (.word 0x0380000000000000#64))
        (.isub (.word 0x7fefffffffffffff#64) (v# 0)))
        (.isub (.word 0x0370000000000000#64) (.isub (v# 0) (v# 1)))) (.word 0x8000000000000000#64)) true)
    (.let_ "k"
        (.note (.rem "|y/x| within about 2^+-55: less k, the exponent of hi less that of 1/2, both words")
        (.note (.rem "scale alike, and the angle stays.")
        (.isub (.shl (.shr (v# 0) 52) 52) (.word 0x3fe0000000000000#64)))) near)
    rest)

/-- The words of the smaller and the larger magnitude. -/
def flatLo (y x : Binary64) : BitVec 64 := if (absW x).toNat < (absW y).toNat then absW x else absW y
def flatHi (y x : Binary64) : BitVec 64 := if (absW x).toNat < (absW y).toNat then absW y else absW x

/-- The context of `rest`. -/
def flatEnv (y x : Binary64) : Env Flat :=
  .cons (flatHi y x) (.cons (flatLo y x) (.cons (decide ((absW x).toNat < (absW y).toNat))
    (.cons (absW x) (.cons (absW y) (.cons (bits64 x) (.cons (bits64 y) (.cons x (.cons y .nil))))))))

theorem flatIR_eval {τ : Ty} (near : Exp FlatK τ) (rest : Exp Flat τ) (y x : Binary64) :
    (flatIR near rest).eval (.cons x (.cons y .nil)) =
      if (flatT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat then
        near.eval (.cons (flatK (flatHi y x)) (flatEnv y x))
      else rest.eval (flatEnv y x) := by
  unfold Exp.eval flatEnv flatLo flatHi flatT flatK
  simp only [flatIR, flatLetsIR, Exp.evalP, Env.get, decide_eq_true_eq]

/-- The program `S`, inlined. -/
def restIR {τ : Ty} (S : Exp [.f64, .f64] τ) (name : String) : Exp Flat τ :=
  .call (ps := [.f64, .f64]) (params := ["y", "x"]) name .hot S (.tcons (v# 8) (.tcons (v# 7) .tnil))

theorem restIR_eval {τ : Ty} (S : Exp [.f64, .f64] τ) (name : String) (y x : Binary64) :
    (restIR S name).eval (flatEnv y x) = S.eval (.cons x (.cons y .nil)) := rfl

/-! ## The scaling -/

theorem bits_d64 (w : BitVec 64) : bits64 (d64 w.toNat) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [sp64_bits, toNatBits_ofNatBits_lt _ w.isLt]

theorem clear_or {a b : BitVec 64} (h : (a ||| b).toNat < (0x8000000000000000#64).toNat) :
    a.toNat < (0x8000000000000000#64).toNat ∧ b.toNat < (0x8000000000000000#64).toNat := by
  rw [BitVec.toNat_or] at h
  exact ⟨lt_of_le_of_lt Nat.left_le_or h, lt_of_le_of_lt Nat.right_le_or h⟩

private theorem flatT_spec {lo hi : BitVec 64} (h1 : hi.toNat < 2 ^ 63)
    (h : (flatT lo hi).toNat < (0x8000000000000000#64).toNat) :
    56 * 2 ^ 52 ≤ hi.toNat ∧ hi.toNat < 2047 * 2 ^ 52 ∧ hi.toNat ≤ lo.toNat + 55 * 2 ^ 52 := by
  obtain ⟨h3, k3⟩ := clear_or h
  obtain ⟨k1, k2⟩ := clear_or h3
  clear h h3
  refine ⟨?_, ?_, ?_⟩
  · clear k2 k3; bv_omega
  · clear k1 k3; bv_omega
  · clear k1 k2; bv_omega

private theorem wordAbs_scale {w k : ℕ} (e : ℤ) (h : (k : ℤ) = w + e * 2 ^ 52) :
    wordAbs k = wordAbs w * 2 ^ e := by
  have h1 : k % 2 ^ 52 = w % 2 ^ 52 := by omega
  have h2 : ((k / 2 ^ 52 : ℕ) : ℤ) = ((w / 2 ^ 52 : ℕ) : ℤ) + e := by omega
  unfold wordAbs
  rw [h1, h2, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

private theorem val_d64 {w : ℕ} (hw : w < 2 ^ 64) (h1 : 2 ^ 52 ≤ w % 2 ^ 63)
    (h2 : w % 2 ^ 63 < 2047 * 2 ^ 52) :
    Fin64 (d64 w) ∧ val (d64 w) = (if w < 2 ^ 63 then 1 else -1) * wordAbs (w % 2 ^ 63) := by
  have e := toNatBits_ofNatBits_lt w hw
  have f : Fin64 (d64 w) := (fin_iff_word64 _).2 (by rw [e]; omega)
  exact ⟨f, by rw [val_word f (by rw [e]; exact h1), e]⟩

private theorem flatK_eq (a : BitVec 64) :
    flatK a = BitVec.ofNat 64 (a.toNat / 2 ^ 52 * 2 ^ 52) - 0x3fe0000000000000#64 := by
  have h : (a >>> 52) <<< 52 = BitVec.ofNat 64 (a.toNat / 2 ^ 52 * 2 ^ 52) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  unfold flatK
  rw [h]

private theorem flatK_toNat {E : ℕ} (h : E < 2047) :
    (BitVec.ofNat 64 (E * 2 ^ 52) - 0x3fe0000000000000#64).toNat =
      (E * 2 ^ 52 + 2 ^ 64 - 1022 * 2 ^ 52) % 2 ^ 64 := by
  have hK : (BitVec.ofNat 64 (E * 2 ^ 52)).toNat = E * 2 ^ 52 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  generalize BitVec.ofNat 64 (E * 2 ^ 52) = K at hK; bv_omega

/-- Trading the exponents scales a normal operand exactly. -/
private theorem scale_val {a : Binary64} {k : BitVec 64} {E : ℕ} (h1 : 2 ^ 52 ≤ (absW a).toNat)
    (h2 : (absW a).toNat < 2047 * 2 ^ 52) (hE : E < 2047)
    (hk : k = BitVec.ofNat 64 (E * 2 ^ 52) - 0x3fe0000000000000#64)
    (h3 : (E + 1) * 2 ^ 52 ≤ (absW a).toNat + 1022 * 2 ^ 52)
    (h4 : (absW a).toNat + 1022 * 2 ^ 52 < (E + 2047) * 2 ^ 52) :
    Fin64 a ∧ val a ≠ 0 ∧ Fin64 (d64 (bits64 a - k).toNat) ∧
      val (d64 (bits64 a - k).toNat) = 2 ^ (1022 - (E : ℤ)) * val a ∧
      absW (d64 (bits64 a - k).toNat) = absW a - k ∧
      bits64 (d64 (bits64 a - k).toNat) >>> 63 = bits64 a >>> 63 := by
  have ha := sp64_absW a
  rw [ha] at h1 h2 h3 h4
  have hw := toNatBits_lt64 a
  have fa : Fin64 a := (fin_iff_word64 a).2 (by omega)
  have va := val_word fa h1
  have a0 := val_ne_zero_of_word fa (by omega)
  have hb := sp64_bits a
  generalize ExecFloat.Binary.toNatBits a = w at *
  have hK : (BitVec.ofNat 64 (E * 2 ^ 52)).toNat = E * 2 ^ 52 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e1 : (bits64 a - k).toNat = w + 1022 * 2 ^ 52 - E * 2 ^ 52 := by
    rw [hk]; generalize BitVec.ofNat 64 (E * 2 ^ 52) = K at hK; bv_omega
  obtain ⟨ff, vf⟩ := val_d64 (w := w + 1022 * 2 ^ 52 - E * 2 ^ 52) (by omega) (by omega) (by omega)
  have ef : ExecFloat.Binary.toNatBits (d64 (w + 1022 * 2 ^ 52 - E * 2 ^ 52)) =
      w + 1022 * 2 ^ 52 - E * 2 ^ 52 := toNatBits_ofNatBits_lt _ (by omega)
  have ka : k.toNat = (E * 2 ^ 52 + 2 ^ 64 - 1022 * 2 ^ 52) % 2 ^ 64 := by
    rw [hk]; exact flatK_toNat hE
  rw [e1]
  refine ⟨fa, a0, ff, ?_, ?_, ?_⟩
  · rw [vf, va, wordAbs_scale (w := w % 2 ^ 63) (1022 - (E : ℤ)) (by omega)]
    have : w + 1022 * 2 ^ 52 - E * 2 ^ 52 < 2 ^ 63 ↔ w < 2 ^ 63 := by omega
    simp only [this]
    ring
  · apply BitVec.eq_of_toNat_eq
    rw [sp64_absW, ef, BitVec.toNat_sub, ha, ka]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, sp64_bits, ef, hb, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    omega

theorem atan2R_scale {c : ℝ} (hc : 0 < c) (y x : ℝ) : atan2R (c * y) (c * x) = atan2R y x := by
  unfold atan2R
  rw [mul_div_mul_left _ _ hc.ne']
  have hn : ∀ t : ℝ, c * t < 0 ↔ t < 0 := fun t => by
    rw [← not_le, ← not_le, mul_nonneg_iff_of_pos_left hc]
  simp only [mul_pos_iff_of_pos_left hc, hn, mul_nonneg_iff_of_pos_left hc]

theorem flatLo_le (y x : Binary64) : (flatLo y x).toNat ≤ (flatHi y x).toNat := by
  unfold flatLo flatHi; split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem absW_lt (a : Binary64) : (absW a).toNat < 2 ^ 63 := by
  rw [sp64_absW]; exact Nat.mod_lt _ (by norm_num)

private theorem expo {h : ℕ} (h1 : 56 * 2 ^ 52 ≤ h) (h2 : h < 2047 * 2 ^ 52) :
    h / 2 ^ 52 * 2 ^ 52 ≤ h ∧ h < (h / 2 ^ 52 + 1) * 2 ^ 52 ∧ 56 ≤ h / 2 ^ 52 ∧ h / 2 ^ 52 < 2047 := by
  omega

private theorem scaled_nat {a h e : ℕ} (hE1 : e ≤ h) (hE2 : h < e + 2 ^ 52) (hE3 : 56 * 2 ^ 52 ≤ e)
    (hE4 : e + 2 ^ 52 ≤ 2047 * 2 ^ 52) (k1 : a ≤ h) (k2 : h ≤ a + 55 * 2 ^ 52) :
    2 ^ 52 ≤ a ∧ a < 2047 * 2 ^ 52 ∧ e + 2 ^ 52 ≤ a + 1022 * 2 ^ 52 ∧
      a + 1022 * 2 ^ 52 < e + 2047 * 2 ^ 52 ∧
      (2 ^ 64 - (e + 2 ^ 64 - 1022 * 2 ^ 52) % 2 ^ 64 + a) % 2 ^ 64 = a + 1022 * 2 ^ 52 - e := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem scaled_nat2 {a b h E : ℕ} (hE1 : E * 2 ^ 52 ≤ h) (hE2 : h < (E + 1) * 2 ^ 52)
    (b1 : a ≤ h) (b2 : b ≤ h) (b3 : h ≤ a + 55 * 2 ^ 52) (b4 : h ≤ b + 55 * 2 ^ 52) :
    967 * 2 ^ 52 ≤ b + 1022 * 2 ^ 52 - E * 2 ^ 52 ∧ b + 1022 * 2 ^ 52 - E * 2 ^ 52 < 1023 * 2 ^ 52 ∧
    967 * 2 ^ 52 ≤ a + 1022 * 2 ^ 52 - E * 2 ^ 52 ∧ a + 1022 * 2 ^ 52 - E * 2 ^ 52 < 1023 * 2 ^ 52 ∧
    (a + 1022 * 2 ^ 52 - E * 2 ^ 52 < b + 1022 * 2 ^ 52 - E * 2 ^ 52 ↔ a < b) ∧
    a + 1022 * 2 ^ 52 - E * 2 ^ 52 ≤ b + 1022 * 2 ^ 52 - E * 2 ^ 52 + 55 * 2 ^ 52 ∧
    b + 1022 * 2 ^ 52 - E * 2 ^ 52 ≤ a + 1022 * 2 ^ 52 - E * 2 ^ 52 + 55 * 2 ^ 52 := by
  norm_num only at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

set_option maxRecDepth 8000 in
/-- **The scaled operands** `y'`, `x'` have the angle of the operands, and their words. -/
theorem flat_near {y x : Binary64}
    (h : (flatT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat) :
    Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ ∃ y' x' : Binary64, Fin64 y' ∧ Fin64 x' ∧
      val y' ≠ 0 ∧ val x' ≠ 0 ∧ atan2R (val y') (val x') = atan2R (val y) (val x) ∧
      absW y' = absW y - flatK (flatHi y x) ∧ absW x' = absW x - flatK (flatHi y x) ∧
      bits64 y' >>> 63 = bits64 y >>> 63 ∧ bits64 x' >>> 63 = bits64 x >>> 63 ∧
      967 * 2 ^ 52 ≤ (absW y').toNat ∧ (absW y').toNat < 1023 * 2 ^ 52 ∧
      967 * 2 ^ 52 ≤ (absW x').toNat ∧ (absW x').toNat < 1023 * 2 ^ 52 ∧
      ((absW x').toNat < (absW y').toNat ↔ (absW x).toNat < (absW y).toNat) ∧
      (absW x').toNat ≤ (absW y').toNat + 55 * 2 ^ 52 ∧ (absW y').toNat ≤ (absW x').toNat + 55 * 2 ^ 52 := by
  have hm : (flatHi y x).toNat < 2 ^ 63 := by unfold flatHi; split_ifs <;> exact absW_lt _
  obtain ⟨h1, h2, h3⟩ := flatT_spec hm h
  clear h
  have hb : (absW x).toNat ≤ (flatHi y x).toNat ∧ (absW y).toNat ≤ (flatHi y x).toNat ∧
      (flatHi y x).toNat ≤ (absW x).toNat + 55 * 2 ^ 52 ∧
      (flatHi y x).toNat ≤ (absW y).toNat + 55 * 2 ^ 52 := by
    unfold flatHi flatLo at *
    split_ifs at * with hc <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have hk := flatK_eq (flatHi y x)
  generalize flatHi y x = hi at *
  obtain ⟨hE1, hE2, hE3, hE4⟩ := expo h1 h2
  generalize hi.toNat / 2 ^ 52 = E at *
  have hc := two_zpow_pos (1022 - (E : ℤ))
  have hK : (flatK hi).toNat = _ := (congrArg BitVec.toNat hk).trans (flatK_toNat hE4)
  have key : ∀ a : BitVec 64, a.toNat ≤ hi.toNat → hi.toNat ≤ a.toNat + 55 * 2 ^ 52 →
      2 ^ 52 ≤ a.toNat ∧ a.toNat < 2047 * 2 ^ 52 ∧ (E + 1) * 2 ^ 52 ≤ a.toNat + 1022 * 2 ^ 52 ∧
        a.toNat + 1022 * 2 ^ 52 < (E + 2047) * 2 ^ 52 ∧
        (a - flatK hi).toNat = a.toNat + 1022 * 2 ^ 52 - E * 2 ^ 52 := by
    intro a k1 k2
    have m1 := Nat.mul_le_mul_right (2 ^ 52) hE3
    have m2 := Nat.mul_le_mul_right (2 ^ 52) (Nat.succ_le_of_lt hE4)
    rw [Nat.succ_mul] at m2
    obtain ⟨n1, n2, n3, n4, n5⟩ := scaled_nat hE1 (by rwa [Nat.succ_mul] at hE2) m1 m2 k1 k2
    exact ⟨n1, n2, by rw [Nat.succ_mul]; exact n3, by rw [Nat.add_mul]; exact n4, by rw [BitVec.toNat_sub, hK]; exact n5⟩
  obtain ⟨p1, p2, p4, p5, p6⟩ := key _ b2 b4
  obtain ⟨q1, q2, q4, q5, q6⟩ := key _ b1 b3
  obtain ⟨fy, y0, fy', vy, wy, sy⟩ := scale_val p1 p2 hE4 hk p4 p5
  obtain ⟨fx, x0, fx', vx, wx, sx⟩ := scale_val q1 q2 hE4 hk q4 q5
  refine ⟨fy, fx, y0, x0, _, _, fy', fx', ?_, ?_, ?_, wy, wx, sy, sx, ?_⟩
  · rw [vy]; exact mul_ne_zero hc.ne' y0
  · rw [vx]; exact mul_ne_zero hc.ne' x0
  · rw [vy, vx]; exact atan2R_scale hc _ _
  · rw [wy, wx, p6, q6]
    exact scaled_nat2 hE1 hE2 b1 b2 b3 b4

end Mathri.Atan2
