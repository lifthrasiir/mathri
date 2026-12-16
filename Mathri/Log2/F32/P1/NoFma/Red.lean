/-
The point `c` of the FMA-free binary32 `log2f_p1` and `logf_p1` (`Mathri.Log2.lqnCw`): on the word
`zw` of `z` in the interval `j` (`Mathri.Log2.lq32_red_word`), the word of `c` is `lqnCword j`
(`lqn32_cw`): `1` on the intervals `72..78`, else the midpoint of the interval, which lies in the
binade of `z`. Either way `z - c` is a grid point, so that the program's difference is exact
(`lqn32_sub_grid`).
-/
module

public import Mathri.Log2.F32.P1.NoFma.Kernel
import Mathri.F32.Grid
import Mathri.Log2.F32.P1.Core

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `c` that the program computes. -/
theorem lqn32_cw {zw j : ℕ} (hj : j < 128) (h1 : wOff32 + j * 2 ^ 16 ≤ zw)
    (h2 : zw < wOff32 + (j + 1) * 2 ^ 16) :
    (lqnCw (BitVec.ofNat 32 zw)).toNat = lqnCword j := by
  have hoff : wOff32 = 1060339712 := rfl
  have hz : (BitVec.ofNat 32 zw).toNat = zw := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsub : (BitVec.ofNat 32 zw - wC1Lo32).toNat = (zw + 2 ^ 32 - 0x3f7b8000) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, hz, show wC1Lo32.toNat = 0x3f7b8000 from rfl]; omega
  have hone : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (d32 wOne32))).toNat = wOne32 := by
    decide +kernel
  unfold lqnCw lqnCword lqnOne
  by_cases hc : 72 ≤ j ∧ j < 79
  · have : (BitVec.ofNat 32 zw - wC1Lo32).toNat < wC1W32.toNat := by
      rw [hsub, show wC1W32.toNat = 0x70000 from rfl]; omega
    rw [ite_eq_left (decide_eq_true this), hone, ite_eq_left (by simp [hc.1, hc.2])]
  · have : ¬ (BitVec.ofNat 32 zw - wC1Lo32).toNat < wC1W32.toNat := by
      rw [hsub, show wC1W32.toNat = 0x70000 from rfl]; omega
    rw [ite_eq_right (by simpa using this), ite_eq_right (by simpa using hc)]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, hz,
      show (0x8000#32).toNat = 0x8000 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega

/-- The word of `c` is a positive normal word, of value `lqnC j`. -/
theorem lqn32_cval {j : ℕ} (hj : j < 128) :
    Fin32 (ExecFloat.Binary.ofNatBits (lqnCword j) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (lqnCword j) : Binary32) = (lqnC j : ℝ) := by
  have hoff : wOff32 = 1060339712 := rfl
  have hw : 2 ^ 23 ≤ lqnCword j ∧ lqnCword j < 0x7f800000 := by
    unfold lqnCword wOne32; split <;> omega
  obtain ⟨f, v⟩ := f32_word hw.1 hw.2
  exact ⟨f, by rw [v, wordAbs32_eq]; rfl⟩

/-- Two words in the same binade differ by a grid point. -/
private theorem wordAbs32_sub_grid {a b : ℕ} (he : a / 2 ^ 23 = b / 2 ^ 23) (h1 : 2 ^ 23 ≤ a) :
    OnGrid (wordAbs32 a - wordAbs32 b) := by
  unfold wordAbs32
  rw [he, ← sub_mul]
  have e : ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) - ((2 ^ 23 + b % 2 ^ 23 : ℕ) : ℝ) =
      (((a % 2 ^ 23 : ℕ) : ℤ) - ((b % 2 ^ 23 : ℕ) : ℤ) : ℤ) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_add]; ring
  rw [e]
  refine onGrid_of_int _ _ ?_ ?_
  · have ha := Nat.mod_lt a (show 0 < 2 ^ 23 by norm_num)
    have hb := Nat.mod_lt b (show 0 < 2 ^ 23 by norm_num)
    rw [abs_lt]; constructor <;> omega
  · have : 1 ≤ b / 2 ^ 23 := by omega
    omega

/-- `z - c` is a grid point, and `|z/c - 1|` small: `z - c` is exact. -/
theorem lqn32_sub_grid {zw j : ℕ} (hj : j < 128) (h1 : wOff32 + j * 2 ^ 16 ≤ zw)
    (h2 : zw < wOff32 + (j + 1) * 2 ^ 16) (hn : |wordAbs32 zw - lqnC j| ≤ 1 / 4 ∨ lqnOne j = false) :
    OnGrid (wordAbs32 zw - lqnC j) := by
  have hoff : wOff32 = 1060339712 := rfl
  by_cases ho : lqnOne j = true
  · have hc : (lqnC j : ℝ) = 1 := by
      unfold lqnC lqnCword; rw [ite_eq_left ho]; norm_num [wordAbs32Q, wOne32]
    rcases hn with hn | hn
    · rw [hc] at hn ⊢
      have hg : OnGrid (wordAbs32 zw) := by
        rw [← (f32_word (a := zw) (by omega) (by omega)).2]
        exact onGrid_val (f32_word (a := zw) (by omega) (by omega)).1
      exact near1_sub_grid32 hg hn
    · rw [ho] at hn; exact absurd hn (by decide)
  · have ho' : lqnOne j = false := by simpa using ho
    have hcw : lqnCword j = wOff32 + j * 2 ^ 16 + 2 ^ 15 := by
      unfold lqnCword; rw [ite_eq_right ho]
    have hl : ¬ (72 ≤ j ∧ j < 79) := by
      intro h; apply ho; unfold lqnOne; simp [h.1, h.2]
    unfold lqnC
    rw [← wordAbs32_eq, hcw]
    refine wordAbs32_sub_grid ?_ (by omega)
    rw [hoff]
    by_cases hj76 : j < 76
    · have a1 : zw / 2 ^ 23 = 126 := by omega
      have a2 : (1060339712 + j * 2 ^ 16 + 2 ^ 15) / 2 ^ 23 = 126 := by omega
      rw [a1, a2]
    · have a1 : zw / 2 ^ 23 = 127 := by omega
      have a2 : (1060339712 + j * 2 ^ 16 + 2 ^ 15) / 2 ^ 23 = 127 := by omega
      rw [a1, a2]

/-! ## The reduction of the program -/

/-- The index `u >> 16` of the tables. -/
def lqnIw (x : Binary32) : BitVec 32 := (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAdd32) >>> 16
/-- `kk = u >> 23`. -/
def lqnKk (x : Binary32) : BitVec 32 := (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAdd32) >>> 23
/-- The word of `z`. -/
def lqnZw (x : Binary32) : BitVec 32 :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - (lqnKk x <<< 23)) + 0x40000000#32
/-- `w = (z - c)·R[j]`. -/
def lqnW (N : LQN32Words) (tab : Bool) (x : Binary32) : Binary32 :=
  ((ExecFloat.Binary.ofNatBits (lqnZw x).toNat : Binary32) -
    (ExecFloat.Binary.ofNatBits (lqnCwT N tab (lqnZw x) (lqnIw x)).toNat : Binary32)) *
    lq32Tab N.R (lqnIw x)
/-- `kf = kk - 128`. -/
def lqnKf (x : Binary32) : Binary32 := cvtF ((lqnKk x).setWidth 64) - d32 w128f

/-- The fast path, through the parts above. -/
theorem lqn32Fast_eq (N : LQN32Words) (tab : Bool) (x : Binary32) :
    lqn32Fast N tab x =
      if N.b2 then
        (lqnKf x + lq32Tab N.Lh (lqnIw x)) + (lqnW N tab x * d32 N.c0h + (lqnW N tab x * d32 N.c0l +
          (lqnW N tab x * lqnW N tab x * lqnQ N.P (lqnW N tab x) + lq32Tab N.Ll (lqnIw x))))
      else
        (lqnKf x * d32 N.P.wCH + lq32Tab N.Lh (lqnIw x)) + (lqnW N tab x +
          (lqnW N tab x * lqnW N tab x * lqnQ N.P (lqnW N tab x) +
            (lqnKf x * d32 N.P.wCL + lq32Tab N.Ll (lqnIw x)))) := by
  unfold lqn32Fast; cases N.b2 <;> rfl

/-- **The reduction**: `x = z·2^k`, the entry `j` of `z`, `c` and `w ≈ w* = z/c - 1`, `w = w*`
where `c = 1`. -/
theorem lqn32_red {b2 : Bool} {N : LQN32Words} (hT : lqn32TabOK b2 N.R N.Lh N.Ll = true)
    (hC : lqnCTabOK N.C = true) (tab : Bool) {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) :
    ∃ (j : ℕ) (k : ℤ) (z : ℝ) (lh ll : ℚ),
      (∀ T : List (BitVec 32), T.length = 128 →
        lq32Tab T (lqnIw x) = ExecFloat.Binary.ofNatBits (T.getD j 0).toNat) ∧
      N.Lh.length = 128 ∧ N.Ll.length = 128 ∧
      Fin32 (ExecFloat.Binary.ofNatBits (N.Lh.getD j 0).toNat : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (N.Lh.getD j 0).toNat : Binary32) = lh ∧
      Fin32 (ExecFloat.Binary.ofNatBits (N.Ll.getD j 0).toNat : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (N.Ll.getD j 0).toNat : Binary32) = ll ∧
      (∃ n : ℤ, (lh : ℝ) = n / 2 ^ 16) ∧ |(lh : ℝ)| ≤ 52 / 100 ∧ |(ll : ℝ)| ≤ 1 / 2 ^ 17 ∧
      |(lh : ℝ) + ll - (-Real.log (1 / lqnC j : ℚ) / baseL b2)| ≤ 1 / 2 ^ 40 ∧
      (0 : ℝ) < ((1 / lqnC j : ℚ) : ℝ) ∧ Fin32 (lqnKf x) ∧ val (lqnKf x) = k ∧ |(k : ℝ)| ≤ 128 ∧
      z * 2 ^ k = val x ∧ 7 / 10 ≤ z ∧ z ≤ 141 / 100 ∧
      Fin32 (lqnW N tab x) ∧
      |val (lqnW N tab x) - (z * ((1 / lqnC j : ℚ) : ℝ) - 1)| ≤
        2001 / 1000 * (1 / 2 ^ 24) * |z * ((1 / lqnC j : ℚ) : ℝ) - 1| + 1 / 2 ^ 150 ∧
      -(9 / 512) ≤ val (lqnW N tab x) ∧ val (lqnW N tab x) ≤ 5 / 256 ∧
      |z * ((1 / lqnC j : ℚ) : ℝ) - 1| ≤ 5 / 256 ∧
      (lqnOne j = true → lh = 0 ∧ ll = 0 ∧ ((1 / lqnC j : ℚ) : ℝ) = 1 ∧
        val (lqnW N tab x) = z - 1 ∧ ∃ n : ℤ, z - 1 = n * 2 ^ (-24 : ℤ) ∧ |n| ≤ 2 ^ 19) ∧
      (lqnOne j = false → (z ≤ 1 - 1 / 57 ∨ 1 + 1 / 57 ≤ z) ∧
        |z * ((1 / lqnC j : ℚ) : ℝ) - 1| ≤ |Real.log z| / 5 ∧
        |z * ((1 / lqnC j : ℚ) : ℝ) - 1| ≤ 1 / 256) := by
  obtain ⟨-, hxv⟩ := f32_self h1 h2
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ :=
    lq32_red_word (ExecFloat.Binary.toNatBits x) h1 h2
  rw [← hxv] at hzx
  obtain ⟨hRl, hLhl, hLll, hTb⟩ := lqn32Tab_spec hT
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hTb j hj
  obtain ⟨hE1, hEone, hEother⟩ := lqn32Entry_r hE
  obtain ⟨zl7, zh141, hc0, -, hnl, hlh, hll, hlam, hone, hother⟩ := lq32Entry_spec hE1
  have hTab : ∀ T : List (BitVec 32), T.length = 128 →
      lq32Tab T (lqnIw x) = ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold lq32Tab lqnIw; rw [hTl, hjj]
  have hoff : wOff32 = 1060339712 := rfl
  -- `z`
  obtain ⟨fZ, vZ⟩ := f32_word (a := zw) (by omega) (by omega)
  set z := wordAbs32 zw with hzd
  have hzlo : (zLo32 j : ℝ) ≤ z := by
    unfold zLo32; rw [← wordAbs32_eq]; exact wordAbs32_le hz1
  have hzhi : z ≤ (zHi32 j : ℝ) := by
    unfold zHi32; rw [← wordAbs32_eq]; exact wordAbs32_le hz2.le
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz141 : z ≤ 141 / 100 := hzhi.trans zh141
  -- `k`
  obtain ⟨hkf, hkv0⟩ := lq32_kf hkk hq3
  have hkb : |(((q : ℤ) - 128 : ℤ) : ℝ)| ≤ 128 := by
    rw [← Int.cast_abs]
    have : |(q : ℤ) - 128| ≤ 128 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  -- `c`
  have hzwB : lqnZw x = BitVec.ofNat 32 zw := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← hzw]; unfold lqnZw lqnKk
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  have hcw : (lqnCwT N tab (BitVec.ofNat 32 zw) (lqnIw x)).toNat = lqnCword j := by
    unfold lqnCwT
    cases tab
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact lqn32_cw hj hz1 hz2
    · simp only [lqnCTabOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hC
      simp only [↓reduceIte]
      unfold lqnIw; rw [hC.1, hjj]; exact hC.2 j hj
  obtain ⟨fC, vC⟩ := lqn32_cval hj
  set c : ℝ := (lqnC j : ℝ) with hcd
  have hcq : ((1 / lqnC j : ℚ) : ℝ) = 1 / c := by rw [hcd]; push_cast; ring
  have hcpos : 0 < c := by
    have := hc0; rw [hcq] at this; exact one_div_pos.1 this
  set ws := z * ((1 / lqnC j : ℚ) : ℝ) - 1 with hwsd
  have hdws : z - c = ws * c := by rw [hwsd, hcq]; field_simp
  -- `d = z - c`, exact
  have hW : lqnW N tab x = ((ExecFloat.Binary.ofNatBits zw : Binary32) -
      (ExecFloat.Binary.ofNatBits (lqnCword j) : Binary32)) *
      ExecFloat.Binary.ofNatBits (N.R.getD j 0).toNat := by
    unfold lqnW; rw [hTab _ hRl, hzwB, hcw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the central intervals: `c = R = 1`
  have hcen : lqnOne j = true → lqnC j = 1 ∧ r = 1 := fun ho => by
    refine ⟨?_, hEone ho⟩
    unfold lqnC lqnCword; rw [ite_eq_left ho]; norm_num [wordAbs32Q, wOne32]
  have hcen' : lqnOne j = true → c = 1 ∧ (r : ℝ) = 1 ∧ ((1 / lqnC j : ℚ) : ℝ) = 1 ∧
      lh = 0 ∧ ll = 0 ∧ -(9 / 512) ≤ z - 1 ∧ z - 1 ≤ 5 / 256 := fun ho => by
    obtain ⟨h1, h2⟩ := hcen ho
    have h3 : (1 / lqnC j : ℚ) = 1 := by rw [h1]; norm_num
    obtain ⟨l1, l2, l3⟩ := hone h3
    refine ⟨by rw [hcd, h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num, l1, l2,
      (l3 z hzlo hzhi).1, (l3 z hzlo hzhi).2⟩
  -- `d = z - c`, exact
  have hdg : OnGrid (z - c) := by
    refine lqn32_sub_grid hj hz1 hz2 ?_
    cases ho : lqnOne j
    · exact Or.inr rfl
    · left
      obtain ⟨e1, -, -, -, -, l1, l2⟩ := hcen' ho
      rw [show (lqnC j : ℝ) = c from rfl, e1]
      exact abs_le.2 ⟨by linarith only [l1], by linarith only [l2]⟩
  have fD := sub_fin fZ fC (by rw [vZ, vC]; exact big32 (by
    have := abs_sub z c
    rw [abs_of_pos (show (0 : ℝ) < z by linarith only [hz7]), abs_of_pos hcpos] at this
    have hc141 : c ≤ 3 / 2 := by
      have hw : lqnCword j ≤ 1068695552 := by
        unfold lqnCword; split
        · decide
        · rw [hoff]; omega
      have := wordAbs32_le hw
      rw [wordAbs32_eq, show ((wordAbs32Q (lqnCword j) : ℚ) : ℝ) = c from rfl] at this
      have e : wordAbs32 1068695552 ≤ 3 / 2 := by unfold wordAbs32; norm_num
      linarith only [this, e]
    linarith only [this, hz141, hc141]))
  have vD : val ((ExecFloat.Binary.ofNatBits zw : Binary32) -
      (ExecFloat.Binary.ofNatBits (lqnCword j) : Binary32)) = z - c := by
    rw [sub_exact fD (by rw [vZ, vC]; exact hdg), vZ, vC]
  -- `ws`
  have hws256 : |ws| ≤ 5 / 256 := by
    cases ho : lqnOne j
    · have hne : (1 / lqnC j : ℚ) ≠ 1 := (hEother ho).1
      exact ((hother hne z hzlo hzhi).1).trans (by norm_num)
    · obtain ⟨-, -, e3, -, -, l1, l2⟩ := hcen' ho
      rw [hwsd, e3, mul_one]; exact abs_le.2 ⟨by linarith only [l1], l2⟩
  -- `w`
  have hcr : |c * r - 1| ≤ 1 / 2 ^ 24 := by
    cases ho : lqnOne j
    · exact (hEother ho).2.1
    · obtain ⟨e1, e2, -⟩ := hcen' ho
      rw [e1, e2]; norm_num
  have hdr : |(z - c) * r - ws| ≤ 1 / 2 ^ 24 * |ws| := by
    rw [hdws, show ws * c * r - ws = ws * (c * r - 1) by ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hcr (abs_nonneg _)
  have hdrb : |(z - c) * r| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub ((z - c) * r) ws
    have h0 := abs_nonneg ws
    linarith only [this, hdr, hws256, h0]
  have fW0 := mul_fin fD fR (by rw [vD, vR]; exact big32 (by linarith only [hdrb]))
  have eW := mul_err fW0
  rw [uη32, vD, vR, ← hW] at eW
  have fW : Fin32 (lqnW N tab x) := by rw [hW]; exact fW0
  have hwerr : |val (lqnW N tab x) - ws| ≤ 2001 / 1000 * (1 / 2 ^ 24) * |ws| + 1 / 2 ^ 150 := by
    have := abs_sub_le (val (lqnW N tab x)) ((z - c) * r) ws
    have h1 : |(z - c) * r| ≤ |ws| + 1 / 2 ^ 24 * |ws| := by
      have := abs_sub_abs_le_abs_sub ((z - c) * r) ws; linarith only [this, hdr]
    have h0 := abs_nonneg ws
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [this, eW, hdr, h2, h0, hws256]
  -- the central intervals: `w = z - 1`, a multiple of `2^-24`
  have hcen2 : lqnOne j = true → lh = 0 ∧ ll = 0 ∧ ((1 / lqnC j : ℚ) : ℝ) = 1 ∧
      val (lqnW N tab x) = z - 1 ∧ ∃ n : ℤ, z - 1 = n * 2 ^ (-24 : ℤ) ∧ |n| ≤ 2 ^ 19 := fun ho => by
    obtain ⟨e1, e2, e3, l1, l2, l3, l4⟩ := hcen' ho
    refine ⟨by exact_mod_cast l1, by exact_mod_cast l2, e3, ?_, ?_⟩
    · rw [hW, mul_val fW0, vD, vR, e1, e2, mul_one]
      exact roundAt_of_onGrid (by rw [← e1]; exact hdg)
    · have hg : OnGrid z := by rw [← vZ]; exact onGrid_val fZ
      obtain ⟨m, hm⟩ := exists_int_of_le hg (-1) (by
        rw [abs_of_pos (by linarith only [hz7])]; norm_num; linarith only [hz7])
      rw [show (-1 : ℤ) - 23 = -24 by norm_num] at hm
      refine ⟨m - 2 ^ 24, ?_, ?_⟩
      · rw [hm, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; push_cast; ring
      have e : ((m - 2 ^ 24 : ℤ) : ℝ) = 2 ^ 24 * (z - 1) := by
        rw [hm, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; push_cast; ring
      have : |((m - 2 ^ 24 : ℤ) : ℝ)| ≤ 2 ^ 19 := by
        rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 24)]
        have h := abs_le.2 ⟨by linarith only [l3], l4⟩
        have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2 ^ 24); linarith only [this]
      exact_mod_cast this
  -- the other intervals
  have hoth : lqnOne j = false → (z ≤ 1 - 1 / 57 ∨ 1 + 1 / 57 ≤ z) ∧ |ws| ≤ |Real.log z| / 5 ∧
      |ws| ≤ 1 / 256 := fun ho => by
    obtain ⟨hne, -, hlog⟩ := hEother ho
    obtain ⟨a1, a2⟩ := hother hne z hzlo hzhi
    refine ⟨a2, ?_, a1⟩
    have := hlog z hzlo hzhi
    rw [hwsd, hcq]; rw [hcd] at this; exact this
  -- `w` in `[-9/512, 5/256]`
  have hwm : -(9 / 512) ≤ val (lqnW N tab x) ∧ val (lqnW N tab x) ≤ 5 / 256 := by
    cases ho : lqnOne j
    · have h := (hoth ho).2.2
      have := abs_sub_abs_le_abs_sub (val (lqnW N tab x)) ws
      have h0 := abs_nonneg ws
      have h3 : |val (lqnW N tab x)| ≤ 1 / 255 := by linarith only [this, hwerr, h, h0]
      exact ⟨by linarith only [(abs_le.1 h3).1], by linarith only [(abs_le.1 h3).2]⟩
    · obtain ⟨-, -, -, -, -, l3, l4⟩ := hcen' ho
      rw [(hcen2 ho).2.2.2.1]; exact ⟨l3, l4⟩
  refine ⟨j, (q : ℤ) - 128, z, lh, ll, hTab, hLhl, hLll, fLh, vLh, fLl, vLl, hnl, hlh, hll, hlam,
    hc0, hkf, by unfold lqnKf lqnKk; rw [hkv0]; push_cast; ring, hkb, hzx, hz7, hz141, fW, hwerr, hwm.1, hwm.2, hws256,
    hcen2, hoth⟩

end Mathri.Log2
