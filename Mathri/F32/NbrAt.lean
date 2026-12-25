/-
The binary32 neighbour test (`Mathri.F32.Nbr`) with `w` from another binary64 than the kernel value:
`lo = (float)(y - w)`, `hi = (float)(y + w)`, `w = nbrHalf K s` a little less than half a binary32 unit
of the binade of `s`, for `y/3 ≤ |s| ≤ 3y/2`. Where the exponent of the result follows from that of the
argument (`√v`, `1/√v`), `s` is a power of two made from the argument's word beside the kernel, without
waiting for `y` and its way through the integer registers.

* `sqrtScale v`, `rsqrtScale v`: `2^e` with `2^e ≤ √v < 2^(e+1)`, and with `2^e < 1/√v ≤ 2^(e+1)`.
* `nbrF32SIR`: the test as MathriIR, `w` in scope.
-/
module

public import Mathri.F32.NbrIR
public import Mathri.F64.Scale
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.EFT
import Mathri.F32.EndsX
import Mathri.F32.Interval
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Real.Nbr

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (rndF nbrHalf)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The ends of `y`, `w` from the binade of `s`. -/
def nbrF32S (K : BitVec 64) (s y : Binary64) : Binary32 × Binary32 :=
  (rndF (y - nbrHalf K s), rndF (y + nbrHalf K s))

/-- The ends of `y` when their roundings to binary32 are finite. -/
private theorem nbr_enclX32_fin {K : BitVec 64} {D : ℕ} (hK : K.toNat = 24 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {s y : Binary64} {Y ε : ℝ} (fs : F64.Fin64 s) (fy : F64.Fin64 y)
    (hs1 : |F64.val y| ≤ 3 * |F64.val s|) (hs2 : |F64.val s| ≤ 3 / 2 * |F64.val y|)
    (hy1 : (2 : ℝ) ^ (-125 : ℤ) ≤ |F64.val y|) (hy2 : |F64.val y| ≤ 2 ^ (1000 : ℤ))
    (hV : |F64.val y - Y| ≤ ε * |F64.val y|)
    (hε : (ε + 1 / 2 ^ 52) * |F64.val y| ≤ (D : ℝ) / 2 ^ 78 * |F64.val s|)
    (h : nbrOK32 (nbrF32S K s y).1 (nbrF32S K s y).2)
    (hmax : ∀ a b : Binary64, F64.Fin64 a → F64.Fin64 b →
      |F64.val a| ≤ |F64.val y| * (1 + 1 / 2 ^ 20) → |F64.val b| ≤ |F64.val y| * (1 + 1 / 2 ^ 20) →
      (0 < F64.val y → 0 < F64.val a ∧ 0 < F64.val b) → nbrOK32 (rndF a) (rndF b) →
      (Fin32 (rndF a) ∧ val (rndF a) = Model.roundAt fmt (F64.val a)) ∧
        Fin32 (rndF b) ∧ val (rndF b) = Model.roundAt fmt (F64.val b)) :
    (EnclX (nbrF32S K s y).1 (nbrF32S K s y).2 Y ∧ val (nbrF32S K s y).1 < Y ∧
      Y < val (nbrF32S K s y).2) ∧ Fin32 (nbrF32S K s y).1 ∧ Fin32 (nbrF32S K s y).2 := by
  obtain ⟨fw, i, vw, i1, i2⟩ := F64.nbrHalf_spec' (k := 24) (by norm_num) hK hD0 hD fs
    (by
      have : (2 : ℝ) ^ (-900 : ℤ) * 3 ≤ 2 ^ (-125 : ℤ) := by norm_num
      linarith only [this, hy1, hs1])
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hDr' : (D : ℝ) ≤ 2 ^ 51 := by exact_mod_cast hD
  have hi := two_zpow_pos i
  have hy0 : 0 < |F64.val y| := (two_zpow_pos _).trans_le hy1
  have hw0 : 0 ≤ F64.val (nbrHalf K s) := by
    rw [vw]; exact mul_nonneg hi.le (by linarith only [hDr'])
  have hw1 : F64.val (nbrHalf K s) ≤ |F64.val y| / 2 ^ 23 := by
    have := mul_le_mul_of_nonneg_left (by linarith only [hDr] : 1 - (D : ℝ) / 2 ^ 53 ≤ 1) hi.le
    rw [← vw] at this
    linarith only [this, i1, hs2, hy0]
  have hw2 : |F64.val (nbrHalf K s)| ≤ |F64.val y| / 2 ^ 23 := by rwa [abs_of_nonneg hw0]
  have hbig : (2 : ℝ) ^ (1000 : ℤ) * 2 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hη : F64.η ≤ |F64.val y| / 2 ^ 100 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hy1 (by norm_num))
    unfold F64.η; norm_num
  have key : ∀ z : ℝ, |z| ≤ |F64.val y| + |F64.val y| / 2 ^ 23 →
      |Model.roundAt F64.fmt z - z| ≤ 1 / 2 ^ 52 * |F64.val y| := by
    intro z hz
    have e := F64.roundAt_err z
    rw [F64.u_val] at e
    exact e.trans (by linarith only [hz, hη, hy0])
  have a1 := (abs_sub (F64.val y) (F64.val (nbrHalf K s))).trans (add_le_add le_rfl hw2)
  have a2 := (abs_add_le (F64.val y) (F64.val (nbrHalf K s))).trans (add_le_add le_rfl hw2)
  have fl : F64.Fin64 (y - nbrHalf K s) := F64.sub_fin fy fw
    (a1.trans (by linarith only [hy2, hbig, hy0]))
  have fh : F64.Fin64 (y + nbrHalf K s) := F64.add_fin fy fw
    (a2.trans (by linarith only [hy2, hbig, hy0]))
  have e1 := key _ a1
  have e2 := key _ a2
  rw [← F64.sub_val fl] at e1
  rw [← F64.add_val fh] at e2
  have b1 := abs_sub_abs_le_abs_sub (F64.val (y - nbrHalf K s)) (F64.val y - F64.val (nbrHalf K s))
  have b2 := abs_sub_abs_le_abs_sub (F64.val (y + nbrHalf K s)) (F64.val y + F64.val (nbrHalf K s))
  have n1 := (abs_le.1 e1).1
  have n2 := (abs_le.1 e2).1
  obtain ⟨⟨gl, vl⟩, gh, vh⟩ := hmax _ _ fl fh (by linarith only [b1, e1, a1, hy0])
    (by linarith only [b2, e2, a2, hy0]) (fun p => by
      rw [abs_of_pos p] at n1 n2 hw1
      exact ⟨by linarith only [n1, hw1, p], by linarith only [n2, hw0, p]⟩) h
  unfold nbrF32S at h ⊢
  refine ⟨nbr32_core (δ := (D : ℝ) / 2 ^ 53) (V := F64.val y) (w := F64.val (nbrHalf K s))
    (e := ε * |F64.val y|) (ε := 1 / 2 ^ 52 * |F64.val y|) (i := i) gl gh ?_ h vl vh e1 e2 vw
    (by linarith only [hDr']) hV ?_, gl, gh⟩
  · -- `lo` is normal: a grid value of magnitude below `2^-126` is no nearest to one above it
    by_contra hc
    rw [not_le] at hc
    have d1 : |F64.val y| - |F64.val y| / 2 ^ 23 ≤ |F64.val y - F64.val (nbrHalf K s)| := by
      have := abs_sub_abs_le_abs_sub (F64.val y) (F64.val (nbrHalf K s))
      linarith only [this, hw2]
    have d2 := abs_sub_abs_le_abs_sub (F64.val y - F64.val (nbrHalf K s))
      (F64.val (y - nbrHalf K s))
    rw [abs_sub_comm (F64.val y - _)] at d2
    have c : (2 : ℝ) ^ (-125 : ℤ) = 2 * 2 ^ (-126 : ℤ) := by norm_num
    have h0 := round_nearest onGrid_zero (F64.val (y - nbrHalf K s))
    have hh := halfUlp_le (F64.val (y - nbrHalf K s))
    have hr := (Model.abs_roundAt_sub_le fmt (F64.val (y - nbrHalf K s))).trans hh
    rw [← vl, u_eq] at hr
    have hη32 : η = 2 ^ (-126 : ℤ) / 2 ^ 24 := by rw [η_eq]; norm_num
    rw [hη32] at hr
    have d3 := abs_sub_abs_le_abs_sub (F64.val (y - nbrHalf K s)) (val (rndF (y - nbrHalf K s)))
    rw [abs_sub_comm] at d3
    have hp := two_zpow_pos (-126)
    rw [c] at hy1
    generalize (2 : ℝ) ^ (-126 : ℤ) = p at hr hc hy1 hp
    linarith only [hr, d1, d2.trans e1, d3, hc, hy1, hp, hy0]
  · have h1 := hε
    have h2 := mul_lt_mul_of_pos_left i2 (by positivity : 0 < (D : ℝ) / 2 ^ 78)
    norm_num at h2
    linarith only [h1, h2]

/-- **The ends of `y`** enclose strictly when they pass the neighbour test, for `y` within `ε·|y|` of
`Y`, in the normal range of binary32 and below `3·2^126`, and `s` near `y`. -/
theorem nbr_enclX32S {K : BitVec 64} {D : ℕ} (hK : K.toNat = 24 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {s y : Binary64} {Y ε : ℝ} (fs : F64.Fin64 s) (fy : F64.Fin64 y)
    (hs1 : |F64.val y| ≤ 3 * |F64.val s|) (hs2 : |F64.val s| ≤ 3 / 2 * |F64.val y|)
    (hy1 : (2 : ℝ) ^ (-125 : ℤ) ≤ |F64.val y|) (hy2 : |F64.val y| ≤ 3 * 2 ^ (126 : ℤ))
    (hV : |F64.val y - Y| ≤ ε * |F64.val y|)
    (hε : (ε + 1 / 2 ^ 52) * |F64.val y| ≤ (D : ℝ) / 2 ^ 78 * |F64.val s|)
    (h : nbrOK32 (nbrF32S K s y).1 (nbrF32S K s y).2) :
    EnclX (nbrF32S K s y).1 (nbrF32S K s y).2 Y :=
  have hmax : ∀ z : Binary64, F64.Fin64 z → |F64.val z| ≤ |F64.val y| * (1 + 1 / 2 ^ 20) →
      Fin32 (rndF z) ∧ val (rndF z) = Model.roundAt fmt (F64.val z) := fun z fz hz =>
    F64.rnd_spec_max fz (hz.trans (by
      have : (3 : ℝ) * 2 ^ (126 : ℤ) * (1 + 1 / 2 ^ 20) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
      rw [posMax_eq]; linarith only [hy2, this]))
  (nbr_enclX32_fin hK hD0 hD fs fy hs1 hs2 hy1 (hy2.trans (by norm_num)) hV hε h
    fun a b fa fb ha hb _ _ => ⟨hmax a fa ha, hmax b fb hb⟩).1.1

/-- **The same for a positive `y` of any size**: an end past the largest finite binary32 is `+∞`, which
has no neighbour in its binade. -/
theorem nbr_enclX32P {K : BitVec 64} {D : ℕ} (hK : K.toNat = 24 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {s y : Binary64} {Y ε : ℝ} (fs : F64.Fin64 s) (fy : F64.Fin64 y)
    (hs1 : |F64.val y| ≤ 3 * |F64.val s|) (hs2 : |F64.val s| ≤ 3 / 2 * |F64.val y|)
    (hy1 : (2 : ℝ) ^ (-125 : ℤ) ≤ F64.val y) (hy2 : F64.val y ≤ 2 ^ (1000 : ℤ))
    (hV : |F64.val y - Y| ≤ ε * |F64.val y|)
    (hε : (ε + 1 / 2 ^ 52) * |F64.val y| ≤ (D : ℝ) / 2 ^ 78 * |F64.val s|)
    (h : nbrOK32 (nbrF32S K s y).1 (nbrF32S K s y).2) :
    (EnclX (nbrF32S K s y).1 (nbrF32S K s y).2 Y ∧ val (nbrF32S K s y).1 < Y ∧
      Y < val (nbrF32S K s y).2) ∧ Fin32 (nbrF32S K s y).1 ∧ Fin32 (nbrF32S K s y).2 := by
  have y0 : 0 < F64.val y := (two_zpow_pos _).trans_le hy1
  have ya : |F64.val y| = F64.val y := abs_of_pos y0
  -- the end of a positive value is finite, or `+∞`
  have hend : ∀ z : Binary64, F64.Fin64 z → 0 < F64.val z →
      (Fin32 (rndF z) ∧ val (rndF z) = Model.roundAt fmt (F64.val z)) ∨
        ExecFloat.Binary.toNatBits (rndF z) = 0x7f800000 := fun z fz z0 => by
    rcases lt_or_ge (F64.val z) 340282356779733661637539395458142568448 with hz | hz
    · exact .inl (F64.rnd_spec_ovf fz z0.le hz)
    · right; rw [F64.rnd_inf fz hz]; decide
  refine nbr_enclX32_fin hK hD0 hD fs fy hs1 hs2 (by rwa [ya]) (by rwa [ya]) hV hε h
    fun a b fa fb _ _ h0 hn => ?_
  obtain ⟨a0, b0⟩ := h0 y0
  obtain ⟨hw, hd⟩ := nbrOK32_words hn
  have small : ∀ {z : Binary32}, Fin32 z → ExecFloat.Binary.toNatBits z / 2 ^ 23 % 256 ≠ 255 :=
    fun f => (fin_iff_word _).1 f
  rcases hend a fa a0 with ga | ga <;> rcases hend b fb b0 with gb | gb
  · exact ⟨ga, gb⟩
  · have := small ga.1; rw [hw, gb] at this; exact absurd (by norm_num) this
  · have := small gb.1; rw [← hw, ga] at this; exact absurd (by norm_num) this
  · rw [ga, gb] at hd; omega

/-! ## The scale from the argument's word -/

/-- `q = ⌊(E - 1)/2⌋` in the exponent field, `E` that of the word `w`. -/
def halfExp (w : BitVec 64) : BitVec 64 := ((w - 0x10000000000000#64) >>> 53) <<< 52

/-- The power of two at or below `√v`, `w` the word of `v`. -/
def sqrtScale (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (halfExp w + 0x2000000000000000#64).toNat

/-- The power of two below `1/√v`, `w` the word of `v`. -/
def rsqrtScale (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (0x5fd0000000000000#64 - halfExp w).toNat

private theorem halfExp_toNat {n : ℕ} (h1 : 2 ^ 52 ≤ n) (h2 : n < 2047 * 2 ^ 52) :
    (halfExp (BitVec.ofNat 64 n)).toNat = (n / 2 ^ 52 - 1) / 2 * 2 ^ 52 := by
  unfold halfExp
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_sub,
    show (0x10000000000000#64).toNat = 2 ^ 52 from rfl, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem pow_le_sqrt {k E : ℤ} {v : ℝ} (h : (2 : ℝ) ^ E ≤ v) (hk : k + k ≤ E) :
    (2 : ℝ) ^ k ≤ Real.sqrt v :=
  Real.le_sqrt_of_sq_le (by
    rw [sq, ← zpow_add₀ (by norm_num)]
    exact (zpow_le_zpow_right₀ (by norm_num) hk).trans h)

private theorem sqrt_le_pow {k E : ℤ} {v : ℝ} (h : v < (2 : ℝ) ^ E) (hk : E ≤ k + k) :
    Real.sqrt v ≤ (2 : ℝ) ^ k := by
  rw [Real.sqrt_le_left (two_zpow_pos _).le, sq, ← zpow_add₀ (by norm_num)]
  exact h.le.trans (zpow_le_zpow_right₀ (by norm_num) hk)

/-- A power of two by its exponent field. -/
private theorem pow_val {E : ℕ} (h1 : 0 < E) (h2 : E < 2047) :
    F64.Fin64 (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) ∧
      F64.val (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) = 2 ^ ((E : ℤ) - 1023) := by
  obtain ⟨f, v⟩ := F64.val_ofNatBits_normal false E 0 h1 h2 (by norm_num)
  simp only [Bool.false_eq_true, ite_false, zero_add, add_zero, one_mul] at f v
  refine ⟨f, v.trans ?_⟩
  rw [show ((2 ^ 52 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

/-- The square of a power of two against a normal `v`. -/
private theorem exp_split {v : Binary64} (fv : F64.Fin64 v) (hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ F64.val v) :
    ∃ E : ℕ, 0 < E ∧ E < 2047 ∧ ExecFloat.Binary.toNatBits v / 2 ^ 52 = E ∧
      2 ^ 52 ≤ ExecFloat.Binary.toNatBits v ∧ ExecFloat.Binary.toNatBits v < 2047 * 2 ^ 52 ∧
      (2 : ℝ) ^ ((E : ℤ) - 1023) ≤ F64.val v ∧ F64.val v < 2 ^ ((E : ℤ) - 1022) := by
  obtain ⟨h1, h2, h3⟩ := F64.pos_word fv hv
  have h4 := (F64.fin_iff_word64 v).1 fv
  have hb := F64.wordAbs_bounds (ExecFloat.Binary.toNatBits v)
  rw [← h3] at hb
  exact ⟨_, by omega, by omega, rfl, h2, by omega, hb.1, hb.2⟩

/-- **`2^e ≤ √v < 2^(e+1)`** for `2^e = sqrtScale v`. -/
theorem sqrtScale_spec {v : Binary64} (fv : F64.Fin64 v) (hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ F64.val v) :
    F64.Fin64 (sqrtScale (F64.bits64 v)) ∧ 0 < F64.val (sqrtScale (F64.bits64 v)) ∧
      F64.val (sqrtScale (F64.bits64 v)) ≤ Real.sqrt (F64.val v) ∧
      Real.sqrt (F64.val v) ≤ 2 * F64.val (sqrtScale (F64.bits64 v)) := by
  obtain ⟨E, e0, e1, hE, n1, n2, b1, b2⟩ := exp_split fv hv
  have hw : (halfExp (F64.bits64 v) + 0x2000000000000000#64).toNat = ((E - 1) / 2 + 512) * 2 ^ 52 := by
    rw [BitVec.toNat_add, halfExp_toNat n1 n2, hE,
      show (0x2000000000000000#64).toNat = 512 * 2 ^ 52 from rfl]
    omega
  obtain ⟨f, vs⟩ := pow_val (E := (E - 1) / 2 + 512) (by omega) (by omega)
  unfold sqrtScale
  rw [hw]
  rw [vs]
  refine ⟨f, two_zpow_pos _, pow_le_sqrt b1 (by omega), ?_⟩
  rw [← zpow_one_add₀ (by norm_num)]
  exact sqrt_le_pow b2 (by omega)

/-- **`2^e ≤ 1/√v ≤ 2^(e+1)`** for `2^e = rsqrtScale v`. -/
theorem rsqrtScale_spec {v : Binary64} (fv : F64.Fin64 v) (hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ F64.val v) :
    F64.Fin64 (rsqrtScale (F64.bits64 v)) ∧ 0 < F64.val (rsqrtScale (F64.bits64 v)) ∧
      F64.val (rsqrtScale (F64.bits64 v)) ≤ (Real.sqrt (F64.val v))⁻¹ ∧
      (Real.sqrt (F64.val v))⁻¹ ≤ 2 * F64.val (rsqrtScale (F64.bits64 v)) := by
  obtain ⟨E, e0, e1, hE, n1, n2, b1, b2⟩ := exp_split fv hv
  have hw : (0x5fd0000000000000#64 - halfExp (F64.bits64 v)).toNat =
      (1533 - (E - 1) / 2) * 2 ^ 52 := by
    rw [BitVec.toNat_sub, halfExp_toNat n1 n2, hE,
      show (0x5fd0000000000000#64).toNat = 1533 * 2 ^ 52 from rfl]
    omega
  obtain ⟨f, vs⟩ := pow_val (E := 1533 - (E - 1) / 2) (by omega) (by omega)
  have hv0 : 0 < F64.val v := (two_zpow_pos _).trans_le hv
  have hs0 := Real.sqrt_pos.2 hv0
  unfold rsqrtScale
  rw [hw]
  rw [vs]
  refine ⟨f, two_zpow_pos _, ?_, ?_⟩
  · rw [le_inv_comm₀ (two_zpow_pos _) hs0, ← zpow_neg]
    exact sqrt_le_pow b2 (by omega)
  · rw [← zpow_one_add₀ (by norm_num), inv_le_comm₀ hs0 (two_zpow_pos _), ← zpow_neg]
    exact pow_le_sqrt b1 (by omega)

/-! ## MathriIR -/

/-- `halfExp` of the word `w`. -/
def halfExpIR {Γ : List Ty} (w : Exp Γ .u64) : Exp Γ .u64 :=
  .shl (.shr (.isub w (.word 0x10000000000000#64)) 53) 52

def sqrtScaleIR {Γ : List Ty} (w : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.iadd (halfExpIR w) (.word 0x2000000000000000#64))

def rsqrtScaleIR {Γ : List Ty} (w : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.isub (.word 0x5fd0000000000000#64) (halfExpIR w))

/-- The ends of `y`, `w` from the binade of `s`, `slow` in the context `[hi, lo, w, …]`. -/
def nbrF32SIR {Γ : List Ty} (K : BitVec 64) (s y : Var Γ .f64)
    (slow : Exp (.f32 :: .f32 :: .f64 :: Γ) (.tup [.f32, .f32])) : Exp Γ (.tup [.f32, .f32]) :=
  .let_ "w" (Mathri.F64.nbrHalfIR K (.var s))
  (.let_ "lo" (.rnd (.sub64 (.var y.succ) (v# 0)))
  (.let_ "hi" (.rnd (.add64 (.var y.succ.succ) (v# 1)))
  (.ite (.expect (.eq (.or (.and (.iadd (.isub (.bits (v# 0)) (.bits (v# 1))) (.word 1#32))
      (.word 0xfffffffd#32))
      (.shr (.xor (.bits (v# 1)) (.bits (v# 0))) 23)) (.word 0#32)) true)
    (.tcons (v# 1) (.tcons (v# 0) .tnil)) slow)))

theorem nbrF32SIR_eval {Γ : List Ty} (K : BitVec 64) (s y : Var Γ .f64)
    {slow : Exp (.f32 :: .f32 :: .f64 :: Γ) (.tup [.f32, .f32])} (ρ : Env Γ)
    {z : Binary32 × Binary32}
    (hz : ∀ a b c, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c ρ))) = (z.1, z.2, ())) :
    (nbrF32SIR K s y slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSel32 (nbrF32S K (ρ.get s) (ρ.get y)) z).1,
        (nbrSel32 (nbrF32S K (ρ.get s) (ρ.get y)) z).2, ()) := by
  simp only [nbrF32SIR, Mathri.F64.nbrHalfIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSel32 nbrF32S nbrOK32 nbrHalf rndF
  dsimp only
  split_ifs <;> rfl

end Mathri.F32
