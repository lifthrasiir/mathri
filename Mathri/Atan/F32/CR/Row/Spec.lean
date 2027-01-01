/-
The rounding of `Mathri.Atan.Row.model` on `2^-5 ≤ |x| < 4`, in every mode: when the kernel and `κ·arctan|x|` lie in
one cell of the 25-bit grid, the result is the rounding of `κ·arctan x` (`model_isRound`). The
listed inputs of an axiom are checked by evaluation in each mode (`nearOK`). Elsewhere the model is the
slow path's (`model_slow`) or `outerF` (`model_ends`).
-/
module

public import Mathri.Atan.F32.CR.Row.Red
public import Mathri.F32.CellPoly
public import Mathri.F32.CellNeg
public import Mathri.F32.Dual
import Mathri.F64.Bits
import Mathri.F64.Normal
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F32.Sign
import Mathri.F32.Bits
import Mathri.F32.Interval
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan.Row

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf)

/-- The kernel depends on the magnitude of `x` alone. -/
theorem ker_mag (m : Mode) (T : List (BitVec 64)) (aw : BitVec 32) {W : BitVec 64} {n : ℕ} (hn : n < 2 ^ 63)
    (hW : W.toNat % 2 ^ 63 = n) : ker m T aw W = ker m T aw (BitVec.ofNat 64 n) := by
  have hm : ∀ V : BitVec 64, V.toNat % 2 ^ 63 = n → V &&& 0x7fffffffffffffff#64 = BitVec.ofNat 64 n := by
    intro V hV
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    refine Eq.trans ?_ (show n = _ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)])
    exact (Nat.and_two_pow_sub_one_eq_mod _ 63).trans hV
  have hc : ∀ V : BitVec 64, V &&& 0x7fff000000000000#64 =
      (V &&& 0x7fffffffffffffff#64) &&& 0x7fff000000000000#64 := by
    intro V; rw [BitVec.and_assoc]; rfl
  have h1 := hm W hW
  have h2 := hm (BitVec.ofNat 64 n) (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn])
  unfold ker inputs magn centre
  rw [hc W, hc (BitVec.ofNat 64 n), h1, h2]

/-- `y > 0` with the sign of `W`. -/
theorem withSign_val {y : Binary64} (hy : Fin64 y) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y)
    (W : BitVec 64) :
    Fin64 (withSign W y) ∧ val (withSign W y) = if W.toNat < 2 ^ 63 then val y else -val y := by
  have h0 : 0 < val y := lt_of_lt_of_le (by positivity) h
  obtain ⟨n1, n2⟩ := normal_word hy h0 h
  obtain ⟨n, hn⟩ : ∃ n, ExecFloat.Binary.toNatBits y = n := ⟨_, rfl⟩
  rw [hn] at n1 n2
  have ey : y = ExecFloat.Binary.ofNatBits n := by rw [← hn, ExecFloat.Binary.ofNatBits_toNatBits]
  have hw : (word64 y ||| (W &&& 0x8000000000000000#64)).toNat =
      if W.toNat < 2 ^ 63 then n else n + 2 ^ 63 := by
    have hs : W.toNat &&& 2 ^ 63 = if W.toNat < 2 ^ 63 then 0 else 2 ^ 63 := by
      rw [Nat.and_two_pow]
      split_ifs with hc
      · rw [Nat.testBit_eq_false_of_lt hc]; rfl
      · have : W.toNat.testBit 63 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have := W.isLt
          simp only [decide_eq_true_eq]; omega
        rw [this]; rfl
    have hy64 : (word64 y).toNat = n := by
      rw [word64, BitVec.toNat_ofNat, hn, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_or, BitVec.toNat_and, hy64]
    change n ||| (W.toNat &&& 2 ^ 63) = _
    rw [hs]
    split_ifs
    · rw [Nat.or_zero]
    · rw [Nat.or_comm]
      have := Nat.shiftLeft_add_eq_or_of_lt (by omega : n < 2 ^ 63) 1
      rw [Nat.shiftLeft_eq, one_mul] at this
      rw [← this, Nat.add_comm]
  unfold withSign
  rw [hw]
  split_ifs with hc
  · rw [← ey]; exact ⟨hy, rfl⟩
  · have e : ∀ s : Bool, (if s then 2 ^ 63 else 0) + n / 2 ^ 52 * 2 ^ 52 + n % 2 ^ 52 =
        n + (if s then 2 ^ 63 else 0) := fun s => by split_ifs <;> omega
    obtain ⟨f1, v1⟩ := val_ofNatBits_normal true (n / 2 ^ 52) (n % 2 ^ 52) (by omega) (by omega)
      (Nat.mod_lt _ (by norm_num))
    obtain ⟨-, v0⟩ := val_ofNatBits_normal false (n / 2 ^ 52) (n % 2 ^ 52) (by omega) (by omega)
      (Nat.mod_lt _ (by norm_num))
    rw [e] at f1 v1 v0
    simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] at f1 v1 v0
    refine ⟨f1, ?_⟩
    rw [ey, v1, v0]; ring

/-- The listed inputs of the range: the kernel lies in the listed cell. -/
def nearOK (T : List (BitVec 64)) (near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (p.1 < 0x3d000000) || decide (0x40800000 ≤ p.1) ||
    allModes.all fun m => cpInCell p.2 (ker m T (BitVec.ofNat 32 p.1) (BitVec.ofNat 64 (mag64 p.1)))

theorem mag64_lt {w : ℕ} (h : w < 0x40800000) : mag64 w < 2 ^ 63 := by unfold mag64; omega

/-- **A listed input.** -/
theorem nearOK_spec (m : Mode) {T : List (BitVec 64)} {near : List (ℕ × ℕ)} (h : nearOK T near = true) {w n : ℕ}
    (hl : near.lookup w = some n) (hw0 : 0x3d000000 ≤ w) (hw1 : w < 0x40800000) :
    F32.g25 n < val (ker m T (BitVec.ofNat 32 w) (BitVec.ofNat 64 (mag64 w))) ∧
      val (ker m T (BitVec.ofNat 32 w) (BitVec.ofNat 64 (mag64 w))) < F32.g25 (n + 1) := by
  have h1 := List.all_eq_true.1 h _ (mem_of_lookup hl)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  have := cpInCell_spec (List.all_eq_true.1 (h1.resolve_left (by omega)) m (mem_allModes m))
  exact ⟨this.2.1, this.2.2.1⟩

/-- The range of the fast path, on the word of the magnitude. -/
theorem range_iff (aw : BitVec 32) : (aw - 0x3d000000#32).toNat < (0x03800000#32).toNat ↔
    0x3d000000 ≤ aw.toNat ∧ aw.toNat < 0x40800000 := by bv_omega

/-- The kernel's value `y` and the function's `A` lie in one cell of the 25-bit grid, and `y` is of an
ordinary size. -/
def InCell (y A : ℝ) : Prop :=
  (2 : ℝ) ^ (-1022 : ℤ) ≤ y ∧ y ≤ F32.maxR ∧
    ∃ n : ℕ, F32.g25 n < y ∧ y < F32.g25 (n + 1) ∧ F32.g25 n < A ∧ A < F32.g25 (n + 1)

theorem abs32_ge {w : ℕ} (hw : 0x3d000000 ≤ w) : 1 / 2 ^ 5 ≤ abs32 w := by
  unfold abs32
  have e1 : (-28 : ℤ) ≤ ((w / 2 ^ 23 : ℕ) : ℤ) - 150 := by omega
  have e2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) e1
  have e3 : (2 ^ 23 : ℝ) ≤ ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) := by
    push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w % 2 ^ 23)]
  calc (1 : ℝ) / 2 ^ 5 = 2 ^ 23 * 2 ^ (-28 : ℤ) := by norm_num
    _ ≤ _ := mul_le_mul e3 e2 (by positivity) (by positivity)

theorem abs32_lt {w : ℕ} (hw : w < 0x40800000) : abs32 w < 4 := by
  unfold abs32
  have e1 : ((w / 2 ^ 23 : ℕ) : ℤ) - 150 ≤ -22 := by omega
  have e2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) e1
  have e3 : ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) < 2 ^ 24 := by
    exact_mod_cast (by omega : 2 ^ 23 + w % 2 ^ 23 < 2 ^ 24)
  calc _ < (2 : ℝ) ^ 24 * 2 ^ (-22 : ℤ) := mul_lt_mul e3 e2 (by positivity) (by positivity)
    _ = 4 := by norm_num

private theorem size {M : ℕ} (hM : 1 ≤ M) {κ : ℝ} (h0 : 1 / 4 ≤ κ) (h1 : κ ≤ 1) {w : ℕ}
    (hw : 0x3d000000 ≤ w) {y : ℝ} (hy : |y - κ * arctan (abs32 w)| ≤ 1 / 2 ^ M * (κ * arctan (abs32 w))) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ y ∧ y ≤ F32.maxR := by
  have ha := abs32_ge hw
  have g1 := (Mathri.Real.div_one_add_sq_le_arctan (x := 1 / 2 ^ 5) (by norm_num)).trans
    (arctan_mono ha)
  have g2 : (1 / 64 : ℝ) ≤ arctan (abs32 w) := le_trans (by norm_num) g1
  have g3 : arctan (abs32 w) ≤ 2 := by
    have := arctan_lt_pi_div_two (abs32 w); have := pi_lt_four; linarith
  have g4 : 1 / 256 ≤ κ * arctan (abs32 w) := by
    calc (1 / 256 : ℝ) = 1 / 4 * (1 / 64) := by norm_num
      _ ≤ _ := mul_le_mul h0 g2 (by norm_num) (by linarith only [h0])
  have g5 : κ * arctan (abs32 w) ≤ 2 := by
    calc κ * arctan (abs32 w) ≤ 1 * 2 := mul_le_mul h1 g3 (by linarith only [g2]) (by norm_num)
      _ = 2 := one_mul _
  have g6 : (1 : ℝ) / 2 ^ M ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hM
  have g7 := mul_le_mul_of_nonneg_right g6 (by linarith only [g4] : 0 ≤ κ * arctan (abs32 w))
  obtain ⟨a, b⟩ := abs_le.1 hy
  constructor
  · calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-9 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 512 := by norm_num
      _ ≤ y := by linarith only [a, g4, g7]
  · have : (4 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    linarith only [b, g5, g7, this]

/-- A listed input or one whose cell has room for the error. -/
theorem inCell_of_near (m : Mode) {M : ℕ} {k0 : ℤ} {ek : ℕ} {T : List (BitVec 64)}
    (h : ∀ i < 112, rowOK M k0 ek T i = true) {κ : ℝ} (hκ : |κ * 2 ^ 256 - k0| ≤ (ek : ℝ))
    (hM : 1 ≤ M) (h0 : 1 / 4 ≤ κ) (h1 : κ ≤ 1) {near : List (ℕ × ℕ)} (hN : nearOK T near = true) {w : ℕ}
    (hw0 : 0x3d000000 ≤ w) (hw1 : w < 0x40800000)
    (hax : match near.lookup w with
      | some n => F32.g25 n < κ * arctan (abs32 w) ∧ κ * arctan (abs32 w) < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < κ * arctan (abs32 w) - 1 / 2 ^ M * (κ * arctan (abs32 w)) ∧
          κ * arctan (abs32 w) + 1 / 2 ^ M * (κ * arctan (abs32 w)) < F32.g25 (n + 1)) :
    Fin64 (ker m T (BitVec.ofNat 32 w) (BitVec.ofNat 64 (mag64 w))) ∧
      InCell (val (ker m T (BitVec.ofNat 32 w) (BitVec.ofNat 64 (mag64 w)))) (κ * arctan (abs32 w)) := by
  have e : (BitVec.ofNat 32 w).toNat = w := by rw [BitVec.toNat_ofNat]; omega
  have hm := mag64_lt hw1
  have ha := ker_acc m h hκ (by linarith only [h0]) h1 (aw := BitVec.ofNat 32 w) (by rw [e]; exact hw0) (by rw [e]; exact hw1)
    (W := BitVec.ofNat 64 (mag64 w)) (by rw [BitVec.toNat_ofNat, e]; omega)
  rw [e] at ha
  obtain ⟨fy, hA, hy⟩ := ha
  obtain ⟨s1, s2⟩ := size hM h0 h1 hw0 hy
  refine ⟨fy, s1, s2, ?_⟩
  cases hl : near.lookup w with
  | some n =>
    rw [hl] at hax
    obtain ⟨a, b⟩ := nearOK_spec m hN hl hw0 hw1
    exact ⟨n, a, b, hax.1, hax.2⟩
  | none =>
    rw [hl] at hax
    obtain ⟨n, a, b⟩ := hax
    have hb : 0 < 1 / 2 ^ M * (κ * arctan (abs32 w)) := by positivity
    obtain ⟨c, d⟩ := abs_le.1 hy
    exact ⟨n, by linarith only [a, c], by linarith only [b, d], by linarith only [a, hb],
      by linarith only [b, hb]⟩

/-- **The fast path rounds `κ·arctan x`**, when `κ·arctan|x|` is in one cell with its kernel. -/
theorem model_isRound (m : Mode) {T : List (BitVec 64)} {E : Ends} {κ : ℝ} (h0 : 0 < κ)
    (slow : Binary32 → Binary32) {x : Binary32} (hx : F32.Fin32 x)
    (hC : ∀ w, ExecFloat.Binary.toNatBits x % 2 ^ 31 = w →
      Fin64 (ker m T (BitVec.ofNat 32 w) (BitVec.ofNat 64 (mag64 w))) ∧
      InCell (val (ker m T (BitVec.ofNat 32 w) (BitVec.ofNat 64 (mag64 w)))) (κ * arctan (abs32 w)))
    (hw0 : 0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000) :
    F32.IsRound m (κ * arctan (F32.val x)) (model m T E slow x) := by
  obtain ⟨w, hw⟩ : ∃ w, ExecFloat.Binary.toNatBits x % 2 ^ 31 = w := ⟨_, rfl⟩
  rw [hw] at hw0 hw1
  have haw : (wordOf x &&& 0x7fffffff#32) = BitVec.ofNat 32 w := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.ax_toNat, hw, BitVec.toNat_ofNat]; omega
  obtain ⟨hv, hm, hs⟩ := word_ext hx hw (by omega)
  have hW : (word64 (extF x)).toNat = ExecFloat.Binary.toNatBits (extF x) := by
    rw [word64, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 _)
  have hk := ker_mag m T (BitVec.ofNat 32 w) (mag64_lt hw1) (W := word64 (extF x)) (by rw [hW, hm])
  obtain ⟨fy, s1, s2, n, y1, y2, a1, a2⟩ := hC w hw
  have hr : model m T E slow x = rndM m (withSign (word64 (extF x))
      (ker m T (BitVec.ofNat 32 w) (BitVec.ofNat 64 (mag64 w)))) := by
    unfold model
    dsimp only
    rw [extM_eq m hx, ite_eq_left ((range_iff _).2 (by rw [F32.ax_toNat, hw]; exact ⟨hw0, hw1⟩)), haw, hk]
  rw [hr]
  set y := ker m T (BitVec.ofNat 32 w) (BitVec.ofNat 64 (mag64 w))
  set A := κ * arctan (abs32 w) with hA
  have hy0 : 0 < val y := lt_of_lt_of_le (by positivity) s1
  have ha0 : 0 < abs32 w := lt_of_lt_of_le (by norm_num) (abs32_ge hw0)
  have hA0 : 0 < A := mul_pos h0 (arctan_pos.2 ha0)
  obtain ⟨fz, vz⟩ := withSign_val fy s1 (word64 (extF x))
  rw [hW] at vz
  have hsx := F32.val_word_sign x hx
  -- `κ·arctan x = ±A`
  have hvA : κ * arctan (F32.val x) = if ExecFloat.Binary.toNatBits (extF x) < 2 ^ 63 then A else -A := by
    split_ifs with h
    · rw [hA, ← hv, abs_of_nonneg (hsx.1 (hs.1 h))]
    · rw [hA, ← hv, abs_of_nonpos (hsx.2.1 (by have := mt hs.2 h; omega)), arctan_neg]; ring
  have az : |val (withSign (word64 (extF x)) y)| = val y := by
    rw [vz]; split_ifs <;> simp only [abs_neg, abs_of_pos hy0]
  have aA : |κ * arctan (F32.val x)| = A := by
    rw [hvA]; split_ifs <;> simp only [abs_neg, abs_of_pos hA0]
  refine F32.isRound_of_cell_signed m n fz ?_ ?_ (az ▸ s2) (az ▸ y1) (az ▸ y2) (aA ▸ a1)
    (aA ▸ a2)
  · intro h; rw [h, abs_zero] at az; exact hy0.ne az
  · rw [vz, hvA]
    split_ifs
    · exact iff_of_false (not_lt.2 hy0.le) (not_lt.2 hA0.le)
    · exact iff_of_true (neg_neg_of_pos hy0) (neg_neg_of_pos hA0)

/-- The magnitude `w` as a binary32. -/
theorem abs32_word {w : ℕ} (hw0 : 0x3d000000 ≤ w) (hw1 : w < 0x40800000) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = abs32 w ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w := by
  have e : w = (if (false : Bool) then 2 ^ 31 else 0) + w / 2 ^ 23 * 2 ^ 23 + w % 2 ^ 23 := by
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
  obtain ⟨hf, hv⟩ := F32.val32_ofNatBits_normal false (w / 2 ^ 23) (w % 2 ^ 23) (by omega)
    (by omega) (Nat.mod_lt _ (by norm_num))
  rw [← e] at hf hv
  refine ⟨hf, ?_, F32.bits_lt32 w (by omega)⟩
  rw [hv, abs32]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]

/-- Off the range of the rows, between the ends or not finite, the result is the slow path's. -/
theorem model_slow (m : Mode) (T : List (BitVec 64)) {E : Ends} (slow : Binary32 → Binary32) {x : Binary32}
    (h : ¬ (0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000)) (hE : Mid E (wordOf x &&& 0x7fffffff#32)) :
    model m T E slow x = slow x := by
  unfold model
  dsimp only
  rw [ite_eq_right (fun hc => h (by have := (range_iff _).1 hc; rwa [F32.ax_toNat] at this)),
    ite_eq_left hE]

/-- On a tiny or a huge argument. -/
theorem model_ends (m : Mode) (T : List (BitVec 64)) {E : Ends} (slow : Binary32 → Binary32) {x : Binary32}
    (h : ¬ (0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000)) (hE : ¬ Mid E (wordOf x &&& 0x7fffffff#32)) :
    model m T E slow x = outerF m E x := by
  unfold model
  dsimp only
  rw [ite_eq_right (fun hc => h (by have := (range_iff _).1 hc; rwa [F32.ax_toNat] at this)),
    ite_eq_right hE]

/-- `Mid` on the word of a magnitude. -/
theorem mid_iff {E : Ends} (h : E.lo.toNat ≤ E.hi.toNat) (x : Binary32) :
    Mid E (wordOf x &&& 0x7fffffff#32) ↔
      E.lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < E.hi.toNat ∨
      0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  unfold Mid
  have hw := F32.ax_toNat x
  have h1 := E.lo.isLt
  have h2 := E.hi.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, hw, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
  omega

end Mathri.Atan.Row
