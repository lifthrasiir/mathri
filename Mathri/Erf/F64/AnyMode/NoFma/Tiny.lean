/-
What the programs of the FMA-free binary64 `erf` in the caller's mode compute (docs/erf.md): the reduction to the
rows, the tiny pair, and the models of `Mathri.Erf.erfNfDirFn` and `Mathri.Erf.erfNfInFn`.
-/
module

public import Mathri.Erf.F64.AnyMode.NoFma.Err
public import Mathri.Erf.F64.AnyMode.NoFma.Fn
public import Mathri.F64.ModeEnds
public import Mathri.F64.TinyStep
public import Mathri.F64.Hi26
public import Mathri.IR.ModeIn
import Mathri.Erf.F32.CR.Estrin.Row0
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.EndsS

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_neg)

set_option exponentiation.threshold 2000

/-! ## The reduction -/

/-- The integer nearest to `16·a`, from the word of `a`. -/
def nfJ (am : BitVec 64) : BitVec 64 :=
  if am.toNat < nfJ0 then 0#64
  else (((am &&& 0xfffffffffffff#64 ||| 0x10000000000000#64) >>>
    ((1070#64 - (am >>> 52)).toNat % 64)) + 1#64) >>> 1

theorem nfJ_toNat {am : BitVec 64} (h1 : nfJ0 ≤ am.toNat) (h2 : am.toNat < wBig64) :
    (nfJ am).toNat = ((2 ^ 52 + am.toNat % 2 ^ 52) / 2 ^ (1070 - am.toNat / 2 ^ 52) + 1) / 2 := by
  unfold nfJ0 at h1; unfold wBig64 at h2
  unfold nfJ
  rw [ite_eq_right (by unfold nfJ0; omega)]
  have e1 : (am >>> 52).toNat = am.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hq : 1017 ≤ am.toNat / 2 ^ 52 ∧ am.toNat / 2 ^ 52 ≤ 1025 := by omega
  have e2 : (1070#64 - (am >>> 52)).toNat % 64 = 1070 - am.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_sub, e1, BitVec.toNat_ofNat]; omega
  have e3 : (am &&& 0xfffffffffffff#64 ||| 0x10000000000000#64).toNat = 2 ^ 52 + am.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_or, BitVec.toNat_and,
      show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x10000000000000#64).toNat = 2 ^ 52 from rfl, Nat.or_comm]
    have := Nat.two_pow_add_eq_or_of_lt (i := 52) (b := am.toNat % 2 ^ 52) (Nat.mod_lt _ (by norm_num)) 1
    rw [Nat.mul_one] at this
    exact this.symm
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, e2, e3, show (1#64).toNat = 1 from rfl]
  have : (2 ^ 52 + am.toNat % 2 ^ 52) / 2 ^ (1070 - am.toNat / 2 ^ 52) + 1 < 2 ^ 64 := by
    have := Nat.div_le_self (2 ^ 52 + am.toNat % 2 ^ 52) (2 ^ (1070 - am.toNat / 2 ^ 52))
    have := Nat.mod_lt am.toNat (show 0 < 2 ^ 52 by norm_num)
    omega
  rw [Nat.mod_eq_of_lt this, pow_one]

private theorem sword (j : ℕ) (hj : j < 96) :
    Fin64 (f64w (rwM + j)) ∧ val (f64w (rwM + j)) = 422212465065984 + j / 16 := by
  have h := val_ofNatBits_normal false 1071 (2 ^ 51 + j) (by norm_num) (by norm_num) (by omega)
  have e : (if false = true then 2 ^ 63 else 0) + 1071 * 2 ^ 52 + (2 ^ 51 + j) = rwM + j := by
    simp only [Bool.false_eq_true, ite_false, rwM]; omega
  rw [e] at h
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [Bool.false_eq_true, ite_false, one_mul]
  rw [show ((1071 : ℕ) : ℤ) - 1075 = -4 by norm_num, show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num]
  push_cast; ring

/-- **The reduction**, in every mode. -/
theorem nf_red (m : Mode) {am : BitVec 64} (h1 : wTiny64 ≤ am.toNat) (h2 : am.toNat < wBig64) :
    let a := f64w am.toNat
    let z := sub64M m a (sub64M m (f64w (nfJ am + BitVec.ofNat 64 rwM).toNat) (f64w rwM))
    Fin64 a ∧ val a = wordAbs am.toNat ∧ 1 / 2 ^ 30 ≤ val a ∧ val a < 95 / 16 ∧
      ∃ j : ℕ, j < 96 ∧ (nfJ am).toNat = j ∧ |val a - j / 16| ≤ 1 / 32 ∧
        Fin64 z ∧ val z = val a - j / 16 ∧ ∃ k : ℤ, val z * 2 ^ 112 = k := by
  intro a z
  unfold wTiny64 at h1
  unfold wBig64 at h2
  have fa : Fin64 a := by
    unfold a f64w Fin64
    rw [fin_iff_word64, toNatBits_ofNatBits64 _ am.isLt]; omega
  have va : val a = wordAbs am.toNat := by
    have hv := val_word fa (by rw [show ExecFloat.Binary.toNatBits a = am.toNat from
      toNatBits_ofNatBits64 _ am.isLt]; omega)
    rw [show ExecFloat.Binary.toNatBits a = am.toNat from toNatBits_ofNatBits64 _ am.isLt] at hv
    rw [hv, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)]
  have lo : (1 : ℝ) / 2 ^ 30 ≤ val a := by
    have e : wordAbs 0x3e10000000000000 = 1 / 2 ^ 30 := by unfold wordAbs; norm_num
    rw [va, ← e]
    rcases eq_or_lt_of_le h1 with h | h
    · rw [← h]
    · exact (wordAbs_lt (by norm_num) h).le
  have hi : val a < 95 / 16 := by
    have e : wordAbs 0x4017c00000000000 = 95 / 16 := by unfold wordAbs; norm_num
    rw [va, ← e]
    exact wordAbs_lt (by omega) h2
  refine ⟨fa, va, lo, hi, ?_⟩
  obtain ⟨j, hj, hd⟩ : ∃ j : ℕ, (nfJ am).toNat = j ∧ |val a - j / 16| ≤ 1 / 32 := by
    refine ⟨_, rfl, ?_⟩
    by_cases hs : am.toNat < nfJ0
    · have : nfJ am = 0#64 := by unfold nfJ; exact ite_eq_left hs
      rw [this]
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, zero_div, sub_zero]
      have e : wordAbs nfJ0 = 1 / 2 ^ 6 := by unfold wordAbs nfJ0; norm_num
      have := wordAbs_lt (a := am.toNat) (c := nfJ0) (by omega) hs
      rw [e, ← va] at this
      rw [abs_of_nonneg (le_trans (by positivity) lo)]
      linarith only [this, show (1 : ℝ) / 2 ^ 6 ≤ 1 / 32 by norm_num]
    · rw [nfJ_toNat (not_lt.1 hs) h2]
      set A := am.toNat with hA
      unfold nfJ0 at hs
      set sh := 1070 - A / 2 ^ 52 with hsh
      set M := 2 ^ 52 + A % 2 ^ 52 with hM
      set q := M / 2 ^ sh with hq
      have eq : A / 2 ^ 52 = 1070 - sh := by omega
      have vA : val a = M * (2 : ℝ) ^ (((1070 - sh : ℕ) : ℤ) - 1075) := by
        rw [va]; unfold wordAbs; rw [eq, hM]
      have h32 : 32 * val a = (M : ℝ) / 2 ^ sh := by
        have es : sh ≤ 1070 := by omega
        rw [vA, show (((1070 - sh : ℕ) : ℤ) - 1075) = -(sh : ℤ) + -5 by push_cast [es]; ring,
          zpow_add₀ (by norm_num), zpow_neg, zpow_natCast,
          show (2 : ℝ) ^ (-5 : ℤ) = 1 / 32 by norm_num]
        field_simp
      have d1 : (q : ℝ) ≤ (M : ℝ) / 2 ^ sh := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self M (2 ^ sh)
      have d2 : (M : ℝ) / 2 ^ sh < q + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        have := Nat.lt_div_mul_add (a := M) (b := 2 ^ sh) (by positivity)
        have h' : M < (q + 1) * 2 ^ sh := by rw [add_mul, one_mul, hq]; exact this
        exact_mod_cast h'
      have hj2 : 2 * ((q + 1) / 2) = q ∨ 2 * ((q + 1) / 2) = q + 1 := by omega
      set J := (q + 1) / 2 with hJ
      have key : |32 * val a - 2 * J| ≤ 1 := by
        rw [h32, abs_le]
        rcases hj2 with h | h
        · have h' : (2 : ℝ) * J = q := by exact_mod_cast h
          rw [h']; constructor <;> linarith only [d1, d2]
        · have h' : (2 : ℝ) * J = q + 1 := by exact_mod_cast h
          rw [h']; constructor <;> linarith only [d1, d2]
      rw [abs_le] at key ⊢
      constructor <;> linarith only [key.1, key.2]
  have hj96 : j < 96 := by
    have h := (abs_le.1 hd).1
    have : (j : ℝ) < 96 := by linarith only [h, hi]
    exact_mod_cast this
  obtain ⟨fM, vM⟩ : Fin64 (f64w rwM) ∧ val (f64w rwM) = 422212465065984 := by
    have h := sword 0 (by norm_num)
    rw [Nat.add_zero] at h
    exact ⟨h.1, h.2.trans (by push_cast; ring)⟩
  have ew : (nfJ am + BitVec.ofNat 64 rwM).toNat = rwM + j := by
    rw [BitVec.toNat_add, hj, BitVec.toNat_ofNat]; unfold rwM; omega
  obtain ⟨fs, vs⟩ := sword j hj96
  rw [← ew] at fs vs
  have gj : OnGrid ((j : ℝ) / 16) := by
    have := onGrid_of_int (j : ℤ) (-4) (by rw [Nat.abs_cast]; omega) (by norm_num)
    rwa [show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num, ← div_eq_mul_one_div, Int.cast_natCast] at this
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ (7 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hjr : (j : ℝ) ≤ 96 := by exact_mod_cast hj96.le
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨fd, vd⟩ := subM_exact m fs fM (by
    rw [vs, vM, show (422212465065984 : ℝ) + j / 16 - 422212465065984 = j / 16 by ring,
      abs_of_nonneg (by positivity)]
    linarith only [hjr, big]) (by
    rw [vs, vM, show (422212465065984 : ℝ) + j / 16 - 422212465065984 = j / 16 by ring]; exact gj)
  have ed : val (sub64M m (f64w (nfJ am + BitVec.ofNat 64 rwM).toNat) (f64w rwM)) = j / 16 := by
    change val (sub64M m _ _) = _ at vd
    rw [vd, vs, vM]; ring
  have gz : OnGrid (val a - j / 16) := by
    rcases Nat.eq_zero_or_pos j with h0 | hjp
    · rw [h0, Nat.cast_zero, zero_div, sub_zero]; exact onGrid_val fa
    · have h1j : (1 : ℝ) ≤ j := by exact_mod_cast hjp
      obtain ⟨d1, d2⟩ := abs_le.1 hd
      rw [← sterbenz (onGrid_val fa) gj (by linarith only [d2, h1j]) (by linarith only [d1, h1j])]
      exact onGrid_roundAt _
  obtain ⟨fz, vz⟩ := subM_exact m fa fd (by
    change |val a - val (sub64M m _ _)| ≤ _
    rw [ed]; linarith only [hd, big]) (by change OnGrid (val a - val (sub64M m _ _)); rw [ed]; exact gz)
  have vz' : val z = val a - j / 16 := by
    change val (sub64M m _ _) = _ at vz
    change val (sub64M m _ _) = _
    rw [vz, ed]
  refine ⟨j, hj96, hj, hd, fz, vz', ?_⟩
  have g := row_grid (a := val a) (onGrid_val fa) (by
    rw [abs_of_nonneg (le_trans (by positivity) lo)]
    exact le_trans (by norm_num) lo) j
  rw [vz']; exact g

/-! ## The rows -/

/-- `h`, `r` and the factor of the width, from the word of `a`. -/
def nfRow (f : Bool) (m : Mode) (T : List (BitVec 64)) (am : BitVec 64) : Binary64 × Binary64 × Binary64 :=
  let z := sub64M m (f64w am.toNat) (sub64M m (f64w (nfJ am + BitVec.ofNat 64 rwM).toNat) (f64w rwM))
  let r := (nfJ am).setWidth 32 <<< 4
  let p := rowKerM f m (rowW T r r) z z
  (p.1, p.2, nfK m (f64w (rwAt T r 12)))

/-- **The rows' pair**, for `|x|` in `[2^-30, 95/16)`. -/
theorem nfRow_near (f : Bool) (m : Mode) {T : List (BitVec 64)} (hT : NfRowsOK f T) {am : BitVec 64}
    (h1 : wTiny64 ≤ am.toNat) (h2 : am.toNat < wBig64) :
    ∃ e B, NearDD (nfRow f m T am).2.2 (nfRow f m T am).1 (nfRow f m T am).2.1 (erf (wordAbs am.toNat)) e B := by
  obtain ⟨fa, va, lo, hi, j, hj, hJ, hd, fz, vz, gz⟩ := nf_red m h1 h2
  have er : (nfJ am).setWidth 32 <<< 4 = BitVec.ofNat 32 j <<< 4 := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hJ, BitVec.toNat_ofNat]
  unfold nfRow
  dsimp only
  rw [er, ← va]
  set z := sub64M m (f64w am.toNat) (sub64M m (f64w (nfJ am + BitVec.ofNat 64 rwM).toNat) (f64w rwM))
  have hz : |val z| ≤ 1 / 32 := by rw [vz]; exact hd
  rcases Nat.eq_zero_or_pos j with h0 | hj1
  · obtain ⟨N, n, mm, e₁, h⟩ := hT.zero
    have ez : val z = val (f64w am.toNat) := by
      rw [vz, h0, Nat.cast_zero, zero_div, sub_zero]
    rw [h0, ← ez]
    obtain ⟨e, B, -, -, H⟩ := nfZero_near f m (nfK_near m) h fz (by
      rw [ez, abs_of_nonneg (le_trans (by positivity) lo)]; exact lo) hz gz
    exact ⟨e, B, H⟩
  · obtain ⟨C, hp, hk⟩ := hT.cells j hj1 hj
    obtain ⟨e', B, -, -, h⟩ := nfCell_near f m (j := j) (nfK_near m) hp hk fz hz gz
    have e : (j : ℝ) / 16 + val z = val (f64w am.toNat) := by rw [vz]; ring
    rw [e] at h
    exact ⟨e', B, h⟩

/-! ## The tiny pair -/

/-- The scale of the pair, and its inverse. -/
def nfSc_ (at_ : BitVec 64) : Binary64 := if at_.toNat < nfSc then f64w nfUp else f64w 0x3ff0000000000000
def nfIk (at_ : BitVec 64) : Binary64 := if at_.toNat < nfSc then f64w nfDn else f64w 0x3ff0000000000000

/-- The pair of `k·erf x`. -/
noncomputable def nfTiny (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let at_ := bits64 x &&& 0x7fffffffffffffff#64
  let X := mul64M m x (nfSc_ at_)
  let u := if at_.toNat < nfCu then f64w 0 else x
  let Xh := hi26 X
  (mul64M m (f64w nfC1) Xh,
    add64M m (mul64M m (f64w nfC1) (sub64M m X Xh))
      (sub64M m (mul64M m (f64w nfC2) X) (mul64M m (mul64M m u u) (mul64M m X (f64w nfC3)))))

/-! ### `hi26` of either sign -/

private theorem xor63 (w : ℕ) (hw : w < 2 ^ 63) :
    (BitVec.ofNat 64 (w + 2 ^ 63) &&& wHalf26).toNat = (BitVec.ofNat 64 w &&& wHalf26).toNat + 2 ^ 63 := by
  have h : ∀ v : ℕ, v < 2 ^ 64 → (BitVec.ofNat 64 v &&& wHalf26).toNat = v / 2 ^ 27 * 2 ^ 27 := by
    intro v hv
    have e : BitVec.ofNat 64 v &&& wHalf26 = (BitVec.ofNat 64 v >>> 27) <<< 27 := by
      have hm : ∀ i : Fin 64, wHalf26.getLsbD i.val = decide (27 ≤ i.val) := by decide
      refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
      rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hm ⟨i, hi⟩]
      by_cases hh : 27 ≤ i
      · simp [hh, hi, show ¬ i < 27 by omega, Nat.add_sub_cancel' hh]
      · simp [hh, show i < 27 by omega]
    rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega)]
  rw [h _ (by omega), h _ (by omega)]; omega

/-- The high half of `-y` for a positive normal `y`, as words. -/
private theorem hi26_signed {x : Binary64} (fx : Fin64 x) (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val x|) :
    ∃ (σ : ℝ) (M : ℕ) (E : ℤ), (σ = 1 ∨ σ = -1) ∧ val x = σ * ((M : ℝ) * 2 ^ E) ∧ 2 ^ 52 ≤ M ∧ M < 2 ^ 53 ∧
      -1074 ≤ E ∧ E ≤ 971 ∧ Fin64 (hi26 x) ∧ val (hi26 x) = σ * (((M / 2 ^ 27 : ℕ) : ℝ) * 2 ^ (E + 27)) := by
  obtain ⟨p1, p2, p3, p4⟩ := val_word_sign x fx
  have hw := toNatBits_lt64 x
  set w := ExecFloat.Binary.toNatBits x with hwd
  by_cases hs : w < 2 ^ 63
  · have hv : 0 ≤ val x := p1 hs
    rw [abs_of_nonneg hv] at h0
    obtain ⟨M, E, a1, a2, a3, a4, a5, a6, a7⟩ := hi26_spec fx h0
    exact ⟨1, M, E, .inl rfl, by rw [one_mul]; exact a1, a2, a3, a4, a5, a6, by rw [one_mul]; exact a7⟩
  · have hv : val x ≤ 0 := p2 (not_lt.1 hs)
    rw [abs_of_nonpos hv] at h0
    set y : Binary64 := ExecFloat.Binary.ofNatBits (w - 2 ^ 63) with hy
    have ex : x = ExecFloat.Binary.ofNatBits w := by rw [hwd, ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨n1, n2⟩ := neg_word (w := w) (not_lt.1 hs) hw
    rw [← ex] at n1 n2
    have fy : Fin64 y := n1.1 fx
    have vy : val x = -val y := n2 fx
    have ty : ExecFloat.Binary.toNatBits y = w - 2 ^ 63 := toNatBits_ofNatBits64 _ (by omega)
    obtain ⟨M, E, a1, a2, a3, a4, a5, a6, a7⟩ := hi26_spec fy (by linarith only [h0, vy])
    have eh : (BitVec.ofNat 64 w &&& wHalf26).toNat =
        (BitVec.ofNat 64 (w - 2 ^ 63) &&& wHalf26).toNat + 2 ^ 63 := by
      have := xor63 (w - 2 ^ 63) (by omega)
      rwa [show w - 2 ^ 63 + 2 ^ 63 = w by omega] at this
    have hlt : (BitVec.ofNat 64 w &&& wHalf26).toNat < 2 ^ 64 := BitVec.isLt _
    obtain ⟨m1, m2⟩ := neg_word (w := (BitVec.ofNat 64 w &&& wHalf26).toNat) (by rw [eh]; omega) hlt
    rw [eh, Nat.add_sub_cancel] at m1 m2
    have e1 : hi26 x = ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (w - 2 ^ 63) &&& wHalf26).toNat + 2 ^ 63) := by
      unfold hi26; rw [← hwd, eh]
    have e2 : hi26 y = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (w - 2 ^ 63) &&& wHalf26).toNat := by
      unfold hi26; rw [ty]
    rw [← e1, ← e2] at m1 m2
    have f2 : Fin64 (hi26 x) := m1.2 a6
    refine ⟨-1, M, E, .inr rfl, by rw [vy, a1]; ring, a2, a3, a4, a5, f2, ?_⟩
    rw [m2 f2, a7]; ring

private theorem w_c1 : Fin64 (f64w nfC1) ∧ val (f64w nfC1) = 18931061 / 2 ^ 24 := by
  have := of_decodes (w := nfC1) (q := 18931061 / 2 ^ 24) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩; push_cast; ring

private theorem w_c2 : Fin64 (f64w nfC2) ∧ val (f64w nfC2) = dq nfC2 :=
  of_decodes (decodes_dq (by decide +kernel))
private theorem w_c3 : Fin64 (f64w nfC3) ∧ val (f64w nfC3) = dq nfC3 :=
  of_decodes (decodes_dq (by decide +kernel))

/-- `c1 = nfC1 + nfC2`. -/
def nfC : ℚ := 18931061 / 2 ^ 24 + dq nfC2

private theorem c2_bounds : 0 ≤ dq nfC2 ∧ dq nfC2 ≤ 1 / 2 ^ 29 := by decide +kernel
private theorem c3_bounds : 0 ≤ dq nfC3 ∧ dq nfC3 ≤ 1 / 2 := by decide +kernel

private theorem small1 : erfSmallErr [nfC, -dq nfC3] (1 / 2 ^ 60) 4 100 1 ≤ 1 / 2 ^ 75 := by decide +kernel
private theorem small2 : erfSmallErr [nfC] (1 / 2 ^ 200) 2 100 1 ≤ 1 / 2 ^ 75 := by decide +kernel

private theorem w_up : Fin64 (f64w nfUp) ∧ val (f64w nfUp) = 2 ^ (600 : ℤ) := by
  have h := val_ofNatBits_normal false 1623 0 (by norm_num) (by norm_num) (by norm_num)
  have e : (if false = true then 2 ^ 63 else 0) + 1623 * 2 ^ 52 + 0 = nfUp := by
    simp [nfUp]
  rw [e] at h
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [Bool.false_eq_true, ite_false, one_mul, Nat.add_zero]
  rw [show ((1623 : ℕ) : ℤ) - 1075 = 600 - 52 by norm_num, zpow_sub₀ (by norm_num)]
  push_cast; field_simp; norm_num

private theorem w_dn : Fin64 (f64w nfDn) ∧ val (f64w nfDn) = 2 ^ (-600 : ℤ) := by
  have h := val_ofNatBits_normal false 423 0 (by norm_num) (by norm_num) (by norm_num)
  have e : (if false = true then 2 ^ 63 else 0) + 423 * 2 ^ 52 + 0 = nfDn := by
    simp [nfDn]
  rw [e] at h
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [Bool.false_eq_true, ite_false, one_mul, Nat.add_zero]
  rw [show ((423 : ℕ) : ℤ) - 1075 = -600 - 52 by norm_num, zpow_sub₀ (by norm_num)]
  push_cast; field_simp; norm_num

private theorem w_1 : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at this; exact this

private theorem w_z : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at this; exact this

/-- The scale of a tiny `x`: a power `2^k`, `k` zero or `600`. -/
theorem nf_scale {x : Binary64} (hx : Fin64 x) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x|)
    (h2 : |val x| < 1 / 2 ^ 30) :
    ∃ k : ℤ, (k = 0 ∨ k = 600) ∧
      Fin64 (nfSc_ (bits64 x &&& 0x7fffffffffffffff#64)) ∧
      val (nfSc_ (bits64 x &&& 0x7fffffffffffffff#64)) = 2 ^ k ∧
      Fin64 (nfIk (bits64 x &&& 0x7fffffffffffffff#64)) ∧
      val (nfIk (bits64 x &&& 0x7fffffffffffffff#64)) = 2 ^ (-k) ∧
      (2 : ℝ) ^ (-422 : ℤ) ≤ |val x| * 2 ^ k ∧ |val x| * 2 ^ k ≤ 2 ^ (200 : ℤ) := by
  have hat : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  have e400 : wordAbs nfSc = (2 : ℝ) ^ (-400 : ℤ) := by
    unfold wordAbs nfSc; norm_num
  have hc := word_cmp hx (c := nfSc) (by unfold nfSc; norm_num)
  rw [e400, ← hat] at hc
  have hsmall : |val x| < 1 / 2 ^ 30 := h2
  unfold nfSc_ nfIk
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfSc
  · simp only [h, ite_true]
    have hx4 := hc.1 h
    refine ⟨600, .inr rfl, w_up.1, w_up.2, w_dn.1, w_dn.2, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right h1 (two_zpow_pos 600).le
      rwa [← zpow_add₀ (by norm_num)] at this
    · have := mul_le_mul_of_nonneg_right hx4.le (two_zpow_pos 600).le
      rwa [← zpow_add₀ (by norm_num)] at this
  · simp only [h, ite_false]
    have hx4 : (2 : ℝ) ^ (-400 : ℤ) ≤ |val x| := by
      rcases eq_or_lt_of_le (not_lt.1 h) with h' | h'
      · exact (hc.2.1 h'.symm).ge
      · exact (hc.2.2 h').le
    refine ⟨0, .inl rfl, w_1.1, by rw [w_1.2, zpow_zero], w_1.1, by rw [w_1.2, neg_zero, zpow_zero], ?_, ?_⟩
    · rw [zpow_zero, mul_one]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hx4
    · rw [zpow_zero, mul_one]
      exact hsmall.le.trans (le_trans (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1) (one_le_zpow₀ (by norm_num) (by norm_num)))

private theorem rerr (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ |z| / 2 ^ 52 + 2 * η := by
  have h := roundAtM_err m z
  rw [u_eq] at h
  linarith only [h, abs_nonneg z]

/-- Where `x³` is dropped, from the word of `x`. -/
private theorem cu_cmp {x : Binary64} (hx : Fin64 x) :
    (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
    (((bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu → |val x| < (2 : ℝ) ^ (-100 : ℤ)) ∧
      ((bits64 x &&& 0x7fffffffffffffff#64).toNat = nfCu → |val x| = (2 : ℝ) ^ (-100 : ℤ)) ∧
      (nfCu < (bits64 x &&& 0x7fffffffffffffff#64).toNat → (2 : ℝ) ^ (-100 : ℤ) < |val x|)) := by
  have hat : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  have e100 : wordAbs nfCu = (2 : ℝ) ^ (-100 : ℤ) := by unfold wordAbs nfCu; norm_num
  have hc := word_cmp hx (c := nfCu) (by unfold nfCu; norm_num)
  rw [e100, ← hat] at hc
  exact ⟨hat, hc⟩

/-- The cubic term `u²·q` of the tiny pair, `u = x` where it does not underflow. -/
private theorem cube_ok (m : Mode) {x : Binary64} (hx : Fin64 x) (h2 : |val x| < 1 / 2 ^ 30) {k : ℤ}
    (hk : k = 0 ∨ k = 600) (vsc : val (nfSc_ (bits64 x &&& 0x7fffffffffffffff#64)) = 2 ^ k)
    {X q : Binary64} (vX : val X = val x * 2 ^ k) (fq : Fin64 q)
    (eq_ : |val q - val X * val (f64w nfC3)| ≤ |val X * val (f64w nfC3)| / 2 ^ 52 + 2 * η) {A : ℝ}
    (A0 : 0 < A) (hA : A = |val x| * 2 ^ k) (a3 : |val X * val (f64w nfC3)| ≤ A / 2) (aq : |val q| ≤ A)
    (hη : 2 * η ≤ A / 2 ^ 120) (bigA : A * 4 ≤ 2 ^ (1023 : ℤ)) :
    ∃ c : ℝ, (Fin64 (mul64M m (mul64M m (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu then f64w 0 else x)
          (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu then f64w 0 else x)) q) ∧
        val (mul64M m (mul64M m (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu then f64w 0 else x)
          (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu then f64w 0 else x)) q) = c) ∧
      |c - (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu then 0 else val x ^ 3 * val (f64w nfC3))| ≤
        A / 2 ^ 90 ∧ |c| ≤ A / 2 ^ 58 := by
  have one1023 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨hat, hc⟩ := cu_cmp hx
  set u := (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu then f64w 0 else x) with hud
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu
  · have eu : u = f64w 0 := ite_eq_left h
    have uu := mulM_exact m w_z.1 w_z.1 (by rw [w_z.2]; simp) (by rw [w_z.2, mul_zero]; exact onGrid_zero)
    rw [w_z.2, mul_zero] at uu
    have c0 := mulM_exact m uu.1 fq (by
      rw [uu.2, zero_mul, abs_zero]; exact (two_zpow_pos _).le) (by
      rw [uu.2, zero_mul]; exact onGrid_zero)
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [eu]
      refine ⟨c0.1, c0.2.trans ?_⟩
      rw [uu.2, zero_mul]
    · rw [ite_eq_left h, sub_zero, abs_zero]; positivity
    · rw [abs_zero]; positivity
  · have eu : u = x := ite_eq_right h
    have hx100 : (2 : ℝ) ^ (-100 : ℤ) ≤ |val x| := by
      rcases eq_or_lt_of_le (not_lt.1 h) with h' | h'
      · exact (hc.2.1 h'.symm).ge
      · exact (hc.2.2 h').le
    have k0 : k = 0 := by
      rcases hk with h' | h'
      · exact h'
      · exfalso
        have : val (nfSc_ (bits64 x &&& 0x7fffffffffffffff#64)) = 1 := by
          unfold nfSc_
          rw [ite_eq_right (show ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfSc by
            unfold nfSc; unfold nfCu at h; omega), w_1.2]
        rw [vsc, h'] at this
        have c : (1 : ℝ) < 2 ^ (600 : ℤ) := one_lt_zpow₀ (by norm_num) (by norm_num)
        linarith only [this, c]
    have Ax : A = |val x| := by rw [hA, k0, zpow_zero, mul_one]
    have vXx : val X = val x := by rw [vX, k0, zpow_zero, mul_one]
    have xs : |val x * val x| ≤ 1 / 2 ^ 60 := by
      rw [abs_mul]
      exact (mul_le_mul h2.le h2.le (abs_nonneg _) (by norm_num)).trans (le_of_eq (by norm_num))
    have x200 : (2 : ℝ) ^ (-200 : ℤ) ≤ |val x * val x| := by
      rw [abs_mul, show (-200 : ℤ) = -100 + -100 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul hx100 hx100 (two_zpow_pos _).le (abs_nonneg _)
    obtain ⟨fuu, vuu⟩ := mulM_spec m hx hx (xs.trans (le_trans (by norm_num) one1023))
    have euu := rerr m (val x * val x)
    rw [← vuu] at euu
    set uu := ExecFloat.Binary.mul x x m with huu
    have hηx : 2 * η ≤ |val x * val x| / 2 ^ 100 := by
      have h4 : η ≤ 1 / 2 ^ 600 := by
        rw [show (1 : ℝ) / 2 ^ 600 = 2 ^ (-600 : ℤ) by rw [zpow_neg, one_div]; rfl]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      refine le_trans ?_ (div_le_div_of_nonneg_right x200 (by norm_num))
      rw [show (-200 : ℤ) = -(200 : ℕ) by norm_num, zpow_neg, zpow_natCast]
      have h3 : (2 : ℝ) * (1 / 2 ^ 600) ≤ (2 ^ 200 : ℝ)⁻¹ / 2 ^ 100 := by norm_num
      linarith only [h3, h4]
    have auu : |val uu| ≤ 1 / 2 ^ 59 := by
      have h := abs_le_of_sub euu
      linarith only [h, xs, hηx]
    have hp : |val uu * val q| ≤ A / 2 ^ 59 := by
      rw [abs_mul]
      exact (mul_le_mul auu aq (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
    obtain ⟨fc, vc⟩ := mulM_spec m fuu fq (hp.trans (by linarith only [bigA, A0]))
    have ec := rerr m (val uu * val q)
    rw [← vc] at ec
    refine ⟨val (mul64M m (mul64M m u u) q), ?_, ?_, ?_⟩
    · rw [eu]; exact ⟨fc, rfl⟩
    · rw [ite_eq_right h, eu]
      change |val (ExecFloat.Binary.mul uu q m) - _| ≤ _
      have t1 : |val uu * val q - val x ^ 3 * val (f64w nfC3)| ≤ A / 2 ^ 100 := by
        have e : val uu * val q - val x ^ 3 * val (f64w nfC3) =
            (val uu - val x * val x) * val q + val x * val x * (val q - val X * val (f64w nfC3)) := by
          rw [vXx]; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul (val x * val x)]
        have b1 : |val uu - val x * val x| ≤ 1 / 2 ^ 110 := by
          refine euu.trans ?_
          linarith only [xs, hηx]
        have b2 : |val q - val X * val (f64w nfC3)| ≤ A / 2 ^ 51 := by
          refine eq_.trans ?_
          linarith only [a3, hη, A0]
        have m1' := mul_le_mul b1 aq (abs_nonneg _) (by norm_num)
        have m2' := mul_le_mul xs b2 (abs_nonneg _) (by norm_num)
        have : (1 : ℝ) / 2 ^ 110 * A + 1 / 2 ^ 60 * (A / 2 ^ 51) ≤ A / 2 ^ 100 := by
          have e : (1 : ℝ) / 2 ^ 110 * A + 1 / 2 ^ 60 * (A / 2 ^ 51) = A * (1 / 2 ^ 110 + 1 / 2 ^ 111) := by ring
          rw [e, div_eq_mul_one_div A]
          exact mul_le_mul_of_nonneg_left (by norm_num) A0.le
        linarith only [m1', m2', this]
      have t2' : |val (ExecFloat.Binary.mul uu q m) - val uu * val q| ≤ A / 2 ^ 100 := by
        refine ec.trans ?_
        linarith only [hp, hη, A0]
      have tri := abs_sub_le (val (ExecFloat.Binary.mul uu q m)) (val uu * val q) (val x ^ 3 * val (f64w nfC3))
      linarith only [tri, t1, t2', A0]
    · rw [eu]
      change |val (ExecFloat.Binary.mul uu q m)| ≤ _
      have h := abs_le_of_sub ec
      linarith only [h, hp, hη, A0]

/-- The pair's value `nfC·X - c3·x³` against `2^k·erf x`. -/
private theorem tiny_erf {x : Binary64} (hx : Fin64 x) (h2 : |val x| < 1 / 2 ^ 30) {k : ℤ}
    (hk : k = 0 ∨ k = 600) (vsc : val (nfSc_ (bits64 x &&& 0x7fffffffffffffff#64)) = 2 ^ k)
    {X : Binary64} (vX : val X = val x * 2 ^ k) {A : ℝ} (hA : A = |val x| * 2 ^ k) (hx0 : val x ≠ 0) :
    |2 ^ k * erf (val x) - ((nfC : ℝ) * val X -
      (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu then 0 else val x ^ 3 * val (f64w nfC3)))| ≤
      A / 2 ^ 75 := by
  have p2k := two_zpow_pos k
  obtain ⟨hat, hc⟩ := cu_cmp hx
  obtain ⟨-, vc3⟩ := w_c3
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu
  · rw [ite_eq_left h, sub_zero]
    have hx100 := hc.1 h
    have hw : val x ^ 2 ≤ ((1 / 2 ^ 200 : ℚ) : ℝ) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) hx100.le 2).trans (le_of_eq ?_)
      rw [show (-100 : ℤ) = -(100 : ℕ) by norm_num, zpow_neg, zpow_natCast]; push_cast; norm_num
    have hq := erf_quot (qs := [nfC]) (W := 1 / 2 ^ 200) (N := 2) (n := 100) (m := 1) (by norm_num) hx0 hw
    have hs := (Rat.cast_le (K := ℝ)).2 small2
    simp only [pv_cons, pv_nil, mul_zero, add_zero] at hq
    have := hq.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    push_cast at this
    have e : 2 ^ k * erf (val x) - (nfC : ℝ) * val X = -(2 ^ k * (val x * (nfC : ℝ) - erf (val x))) := by
      rw [vX]; ring
    rw [e, abs_neg, abs_mul, abs_of_pos p2k]
    refine (mul_le_mul_of_nonneg_left this p2k.le).trans (le_of_eq ?_)
    rw [hA]; ring
  · rw [ite_eq_right h]
    have k0 : k = 0 := by
      rcases hk with h' | h'
      · exact h'
      · exfalso
        have : val (nfSc_ (bits64 x &&& 0x7fffffffffffffff#64)) = 1 := by
          unfold nfSc_
          rw [ite_eq_right (show ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfSc by
            unfold nfSc; unfold nfCu at h; omega), w_1.2]
        rw [vsc, h'] at this
        have c : (1 : ℝ) < 2 ^ (600 : ℤ) := one_lt_zpow₀ (by norm_num) (by norm_num)
        linarith only [this, c]
    have Ax : A = |val x| := by rw [hA, k0, zpow_zero, mul_one]
    have vXx : val X = val x := by rw [vX, k0, zpow_zero, mul_one]
    have hw : val x ^ 2 ≤ ((1 / 2 ^ 60 : ℚ) : ℝ) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h2.le 2).trans (le_of_eq ?_)
      push_cast; norm_num
    have hq := erf_quot (qs := [nfC, -dq nfC3]) (W := 1 / 2 ^ 60) (N := 4) (n := 100) (m := 1) (by norm_num)
      hx0 hw
    have hs := (Rat.cast_le (K := ℝ)).2 small1
    simp only [pv_cons, pv_nil, mul_zero, add_zero] at hq
    have := hq.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    push_cast at this
    rw [k0, zpow_zero, one_mul, vXx, vc3, Ax, abs_sub_comm]
    have e : (nfC : ℝ) * val x - val x ^ 3 * (dq nfC3 : ℝ) - erf (val x) =
        val x * ((nfC : ℝ) + val x ^ 2 * -(dq nfC3 : ℝ)) - erf (val x) := by ring
    rw [e]
    exact this.trans (le_of_eq (by ring))

private theorem tiny_abs {x : Binary64} (h2 : |val x| < 1 / 2 ^ 30) (hx0 : val x ≠ 0) :
    |val x| ≤ |erf (val x)| ∧ |erf (val x)| ≤ 2 * |val x| := by
  have hw : val x ^ 2 ≤ ((1 / 2 ^ 60 : ℚ) : ℝ) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h2.le 2).trans (le_of_eq ?_)
    push_cast; norm_num
  have hq := erf_quot (qs := [nfC, -dq nfC3]) (W := 1 / 2 ^ 60) (N := 4) (n := 100) (m := 1) (by norm_num)
    hx0 hw
  have hs := (Rat.cast_le (K := ℝ)).2 small1
  simp only [pv_cons, pv_nil, mul_zero, add_zero] at hq
  have h := hq.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  push_cast at h
  have c1l : (9 / 8 : ℝ) ≤ nfC := by
    have : (9 / 8 : ℚ) ≤ nfC := by decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this
  have c1u : (nfC : ℝ) ≤ 8 / 7 := by
    have : nfC ≤ 8 / 7 := by decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this
  have c3l : (0 : ℝ) ≤ dq nfC3 := by exact_mod_cast c3_bounds.1
  have c3u : (dq nfC3 : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 c3_bounds.2; push_cast at this; exact this
  have x2 : val x ^ 2 ≤ 1 / 2 ^ 60 := by
    have := hw; push_cast at this; exact this
  set p := (nfC : ℝ) + val x ^ 2 * -(dq nfC3 : ℝ) with hp
  have pl : 17 / 16 ≤ p := by
    have h' := mul_le_mul x2 c3u c3l (by norm_num)
    have : (17 / 16 : ℝ) ≤ 9 / 8 - 1 / 2 ^ 60 * (1 / 2) := by norm_num
    linarith only [h', this, c1l, hp]
  have pu : p ≤ 8 / 7 := by
    have := mul_nonneg (sq_nonneg (val x)) c3l
    linarith only [this, c1u, hp]
  have ap : |val x * p| = |val x| * p := by rw [abs_mul, abs_of_nonneg (show 0 ≤ p by linarith only [pl])]
  have l := mul_le_mul_of_nonneg_left pl (abs_nonneg (val x))
  have u' := mul_le_mul_of_nonneg_left pu (abs_nonneg (val x))
  have t1 := abs_sub_abs_le_abs_sub (val x * p) (erf (val x))
  have t2 := abs_sub_abs_le_abs_sub (erf (val x)) (val x * p)
  rw [abs_sub_comm] at t2
  rw [ap] at t1 t2
  have z := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 75 ≤ 1 / 100 by norm_num) (abs_nonneg (val x))
  constructor <;> linarith only [t1, t2, h, z, l, u', abs_nonneg (val x)]

/-- **The tiny pair** is near `2^k·erf x`. -/
theorem nfTiny_near (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x|)
    (h2 : |val x| < 1 / 2 ^ 30) :
    ∃ k : ℤ, (k = 0 ∨ k = 600) ∧
      Fin64 (nfIk (bits64 x &&& 0x7fffffffffffffff#64)) ∧
      val (nfIk (bits64 x &&& 0x7fffffffffffffff#64)) = 2 ^ (-k) ∧
      |erf (val x)| * 2 ^ k ≤ 2 ^ (210 : ℤ) ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |erf (val x)| ∧
      NearDD (f64w nfEt) (nfTiny m x).1 (nfTiny m x).2 (2 ^ k * erf (val x)) (1 / 2 ^ 63) (1 / 2 ^ 66) := by
  obtain ⟨k, hk, fsc, vsc, fik, vik, lo, hi⟩ := nf_scale hx h1 h2
  have x0 : 0 < |val x| := (two_zpow_pos _).trans_le h1
  have hx0 : val x ≠ 0 := abs_pos.1 x0
  have p2k := two_zpow_pos k
  set A := |val x| * 2 ^ k with hA
  have A0 : 0 < A := mul_pos x0 p2k
  have big : (2 : ℝ) ^ (200 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have bigA : A * 4 ≤ 2 ^ (1023 : ℤ) := (mul_le_mul_of_nonneg_right hi (by norm_num)).trans big
  have one1023 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have hη : 2 * η ≤ A / 2 ^ 120 := by
    have e : 2 * η ≤ (2 : ℝ) ^ (-422 : ℤ) / 2 ^ 120 := by
      rw [show (-422 : ℤ) = -(422 : ℕ) by norm_num, zpow_neg, zpow_natCast]
      have := η_le
      have h3 : (2 : ℝ) * (1 / 2 ^ 600) ≤ (2 ^ 422 : ℝ)⁻¹ / 2 ^ 120 := by norm_num
      have h4 : η ≤ 1 / 2 ^ 600 := by
        rw [show (1 : ℝ) / 2 ^ 600 = 2 ^ (-600 : ℤ) by rw [zpow_neg, one_div]; rfl]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [h3, h4]
    exact e.trans (div_le_div_of_nonneg_right lo (by norm_num))
  -- `X`
  obtain ⟨fX, vX⟩ : Fin64 (mul64M m x (nfSc_ (bits64 x &&& 0x7fffffffffffffff#64))) ∧
      val (mul64M m x (nfSc_ (bits64 x &&& 0x7fffffffffffffff#64))) = val x * 2 ^ k := by
    have g : OnGrid (val x * 2 ^ k) := by
      rcases hk with h | h
      · rw [h, zpow_zero, mul_one]; exact onGrid_val hx
      · obtain ⟨mx, ex, hv, hm, he⟩ := onGrid_val hx
        exact ⟨mx, ex + k, by rw [hv, zpow_add₀ (by norm_num)]; ring, hm, by omega⟩
    have hb : |val x * val (nfSc_ (bits64 x &&& 0x7fffffffffffffff#64))| ≤ 2 ^ (1023 : ℤ) := by
      rw [vsc, abs_mul, abs_of_pos p2k, ← hA]
      linarith only [bigA, A0]
    have h := mulM_exact m hx fsc hb (by rw [vsc]; exact g)
    exact ⟨h.1, h.2.trans (by rw [vsc])⟩
  set X := mul64M m x (nfSc_ (bits64 x &&& 0x7fffffffffffffff#64)) with hXd
  have aX : |val X| = A := by rw [vX, abs_mul, abs_of_pos p2k]
  obtain ⟨σ, M, E, hσ, vXs, m0, m1, e0, e1, fh, vh⟩ := hi26_signed fX (by
    rw [aX]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) lo)
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have AM : A = (M : ℝ) * 2 ^ E := by
    rw [← aX, vXs, abs_mul, hσa, one_mul,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (two_zpow_pos _).le)]
  have pE := two_zpow_pos E
  set K := M / 2 ^ 27 with hK
  set R := M % 2 ^ 27 with hR
  have hM : M = 2 ^ 27 * K + R := (Nat.div_add_mod M (2 ^ 27)).symm
  have vh2 : val (hi26 X) = σ * (((2 ^ 27 * K : ℕ) : ℝ) * 2 ^ E) := by
    rw [vh, zpow_add₀ (by norm_num), Nat.cast_mul,
      show (((2 ^ 27 : ℕ)) : ℝ) = 2 ^ (27 : ℤ) by norm_num]
    ring
  have vl : val X - val (hi26 X) = σ * ((R : ℝ) * 2 ^ E) := by
    rw [vXs, vh2, hM, Nat.cast_add]; ring
  have hR1 : R < 2 ^ 27 := Nat.mod_lt _ (by norm_num)
  have hK1 : K < 2 ^ 26 := by omega
  have hE : -500 ≤ E := by
    by_contra c
    have h2' : (M : ℝ) < 2 ^ 53 := by exact_mod_cast m1
    have h3 : A < 2 ^ 53 * 2 ^ E := by rw [AM]; exact mul_lt_mul_of_pos_right h2' pE
    have h4 : (2 : ℝ) ^ 53 * 2 ^ E ≤ 2 ^ (-422 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [lo, h3, h4]
  have sg : ∀ n : ℕ, ∃ i : ℤ, σ * (n : ℝ) = i ∧ |i| = n := by
    intro n
    rcases hσ with h | h
    · exact ⟨n, by rw [h]; push_cast; ring, Nat.abs_cast n⟩
    · exact ⟨-n, by rw [h]; push_cast; ring, by rw [abs_neg, Nat.abs_cast]⟩
  have aR : (R : ℝ) * 2 ^ E ≤ A / 2 ^ 25 := by
    rw [le_div_iff₀ (by positivity), AM]
    have h : R * 2 ^ 25 ≤ M := by omega
    have h' : (R : ℝ) * 2 ^ 25 ≤ M := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h' pE.le
    linarith only [this]
  have aH : |val (hi26 X)| ≤ A := by
    rw [vh2, abs_mul, hσa, one_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) pE.le), AM]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ^ 27 * K ≤ M by omega)) pE.le
  obtain ⟨fc1, vc1⟩ := w_c1
  obtain ⟨fc2, vc2⟩ := w_c2
  obtain ⟨fc3, vc3⟩ := w_c3
  -- `h = C1·Xh`, exact
  have gh : OnGrid (val (f64w nfC1) * val (hi26 X)) := by
    obtain ⟨i, hi1, hi2⟩ := sg (18931061 * K)
    have e : val (f64w nfC1) * val (hi26 X) = (i : ℝ) * 2 ^ (E + 3) := by
      rw [vc1, vh2, ← hi1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
    rw [e]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [hi2]; exact_mod_cast (show 18931061 * K < 2 ^ 53 by omega)
  have c1b : |val (f64w nfC1)| ≤ 2 := by rw [vc1]; norm_num
  obtain ⟨fhh, vhh⟩ := mulM_exact m fc1 fh (by
    rw [abs_mul]
    refine (mul_le_mul c1b aH (abs_nonneg _) (by norm_num)).trans (by linarith only [bigA, A0])) gh
  -- `Xl`, exact
  have gl : OnGrid (val X - val (hi26 X)) := by
    obtain ⟨i, hi1, hi2⟩ := sg R
    have e : val X - val (hi26 X) = (i : ℝ) * 2 ^ E := by rw [vl, ← hi1]; ring
    rw [e]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [hi2]; exact_mod_cast (hR1.trans (by norm_num : 2 ^ 27 < 2 ^ 53))
  have aXl : |val X - val (hi26 X)| ≤ A / 2 ^ 25 := by
    rw [vl, abs_mul, hσa, one_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) pE.le)]; exact aR
  obtain ⟨fXl, vXl⟩ := subM_exact m fX fh (by
    refine aXl.trans ?_; linarith only [bigA, A0]) gl
  set Xl := sub64M m X (hi26 X) with hXld
  change val Xl = _ at vXl
  have gt1 : OnGrid (val (f64w nfC1) * val Xl) := by
    obtain ⟨i, hi1, hi2⟩ := sg (18931061 * R)
    have e : val (f64w nfC1) * val Xl = (i : ℝ) * 2 ^ (E - 24) := by
      rw [vXl, vl, vc1, ← hi1, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (2 : ℝ) ^ (24 : ℤ) = 2 ^ 24 by norm_num]; push_cast; ring
    rw [e]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [hi2]; exact_mod_cast (show 18931061 * R < 2 ^ 53 by omega)
  have at1 : |val (f64w nfC1) * val Xl| ≤ A / 2 ^ 24 := by
    rw [abs_mul, vXl]
    refine (mul_le_mul c1b aXl (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  obtain ⟨ft1, vt1⟩ := mulM_exact m fc1 fXl (by
    exact at1.trans (by linarith only [bigA, A0])) gt1
  -- `C2·X`
  have c2a : |val (f64w nfC2)| ≤ 1 / 2 ^ 29 := by
    rw [vc2, abs_of_nonneg (by exact_mod_cast c2_bounds.1)]
    have := (Rat.cast_le (K := ℝ)).2 c2_bounds.2; push_cast at this; exact this
  have a2 : |val (f64w nfC2) * val X| ≤ A / 2 ^ 29 := by
    rw [abs_mul, aX]
    exact (mul_le_mul_of_nonneg_right c2a A0.le).trans (le_of_eq (by ring))
  obtain ⟨ft2, vt2⟩ := mulM_spec m fc2 fX (a2.trans (by linarith only [bigA, A0]))
  have e2 := rerr m (val (f64w nfC2) * val X)
  rw [← vt2] at e2
  set t2 := mul64M m (f64w nfC2) X with ht2
  change |val t2 - _| ≤ _ at e2
  -- the cubic term
  set u := (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu then f64w 0 else x) with hud
  have hat : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  have e100 : wordAbs nfCu = (2 : ℝ) ^ (-100 : ℤ) := by unfold wordAbs nfCu; norm_num
  have hc := word_cmp hx (c := nfCu) (by unfold nfCu; norm_num)
  rw [e100, ← hat] at hc
  have c3a : |val (f64w nfC3)| ≤ 1 / 2 := by
    rw [vc3, abs_of_nonneg (by exact_mod_cast c3_bounds.1)]
    have := (Rat.cast_le (K := ℝ)).2 c3_bounds.2; push_cast at this; exact this
  have a3 : |val X * val (f64w nfC3)| ≤ A / 2 := by
    rw [abs_mul, aX]
    exact (mul_le_mul_of_nonneg_left c3a A0.le).trans (le_of_eq (by ring))
  obtain ⟨fq, vq⟩ := mulM_spec m fX fc3 (a3.trans (by linarith only [bigA, A0]))
  have eq_ := rerr m (val X * val (f64w nfC3))
  rw [← vq] at eq_
  set q := mul64M m X (f64w nfC3) with hqd
  change |val q - _| ≤ _ at eq_
  have aq : |val q| ≤ A := by
    have h := abs_le_of_sub eq_
    linarith only [h, a3, hη, A0]
  -- the cube
  obtain ⟨cub, fcub, ecub, acub⟩ := cube_ok m hx h2 hk vsc vX fq eq_ A0 hA a3 aq hη bigA
  rw [← hud] at fcub
  set c := mul64M m (mul64M m u u) q with hcd
  have vc : val c = cub := fcub.2
  -- `t3 = t2 − c`
  have a2' : |val t2| ≤ A / 2 ^ 28 := by
    have h := abs_le_of_sub e2
    linarith only [h, a2, hη, A0]
  have s3 : |val t2 - val c| ≤ A / 2 ^ 27 := by
    rw [vc]
    have h := abs_sub (val t2) cub
    linarith only [h, a2', acub, A0]
  obtain ⟨ft3, vt3⟩ := subM_spec m ft2 fcub.1 (s3.trans (by linarith only [bigA, A0]))
  have e3 := rerr m (val t2 - val c)
  rw [← vt3] at e3
  set t3 := sub64M m t2 c with ht3
  change |val t3 - _| ≤ _ at e3
  have a3' : |val t3| ≤ A / 2 ^ 26 := by
    have h := abs_le_of_sub e3
    linarith only [h, s3, hη, A0]
  -- `l = t1 + t3`
  set t1 := mul64M m (f64w nfC1) Xl with ht1
  change Fin64 t1 at ft1
  change val t1 = _ at vt1
  have s4 : |val t1 + val t3| ≤ A / 2 ^ 23 := by
    rw [vt1]
    have h := abs_add_le (val (f64w nfC1) * val Xl) (val t3)
    linarith only [h, at1, a3', A0]
  obtain ⟨fl, vl4⟩ := addM_spec m ft1 ft3 (s4.trans (by linarith only [bigA, A0]))
  have e4 := rerr m (val t1 + val t3)
  rw [← vl4] at e4
  have el : (nfTiny m x).2 = add64M m t1 t3 := rfl
  have eh : (nfTiny m x).1 = mul64M m (f64w nfC1) (hi26 X) := rfl
  set l := add64M m t1 t3 with hl
  change |val l - _| ≤ _ at e4
  have al : |val l| ≤ A / 2 ^ 22 := by
    have h := abs_le_of_sub e4
    linarith only [h, s4, hη, A0]
  -- against `erf`
  have herf := tiny_erf hx h2 hk vsc vX hA hx0
  -- the sum
  have err : |val (nfTiny m x).1 + val (nfTiny m x).2 - 2 ^ k * erf (val x)| ≤ A / 2 ^ 70 := by
    rw [eh, el]
    change |val (ExecFloat.Binary.mul (f64w nfC1) (hi26 X) m) + val l - _| ≤ _
    rw [vhh]
    have hsum : val (f64w nfC1) * val (hi26 X) + val (f64w nfC1) * val Xl + val (f64w nfC2) * val X =
        (nfC : ℝ) * val X := by
      rw [vXl, vc1, vc2]; unfold nfC; push_cast; ring
    have b2 : |val t2 - val (f64w nfC2) * val X| ≤ A / 2 ^ 75 := by
      refine e2.trans ?_; linarith only [a2, hη, A0]
    have b3 : |val t3 - (val t2 - val c)| ≤ A / 2 ^ 75 := by
      refine e3.trans ?_; linarith only [s3, hη, A0]
    have b4 : |val l - (val t1 + val t3)| ≤ A / 2 ^ 73 := by
      refine e4.trans ?_; linarith only [s4, hη, A0]
    have b5 : |val c - (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu then 0
        else val x ^ 3 * val (f64w nfC3))| ≤ A / 2 ^ 90 := by rw [vc]; exact ecub
    set Q : ℝ := (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfCu then 0
        else val x ^ 3 * val (f64w nfC3))
    have e : val (f64w nfC1) * val (hi26 X) + val l - 2 ^ k * erf (val x) =
        (val l - (val t1 + val t3)) + (val t3 - (val t2 - val c)) + (val t2 - val (f64w nfC2) * val X) -
          (val c - Q) - (2 ^ k * erf (val x) - ((nfC : ℝ) * val X - Q)) := by
      rw [← hsum, vt1]; ring
    rw [e]
    have t1' := abs_add_le (val l - (val t1 + val t3)) (val t3 - (val t2 - val c))
    have t2' := abs_add_le ((val l - (val t1 + val t3)) + (val t3 - (val t2 - val c)))
      (val t2 - val (f64w nfC2) * val X)
    have t3' := abs_sub ((val l - (val t1 + val t3)) + (val t3 - (val t2 - val c)) +
      (val t2 - val (f64w nfC2) * val X)) (val c - Q)
    have t4' := abs_sub ((val l - (val t1 + val t3)) + (val t3 - (val t2 - val c)) +
      (val t2 - val (f64w nfC2) * val X) - (val c - Q)) (2 ^ k * erf (val x) - ((nfC : ℝ) * val X - Q))
    have n : A / 2 ^ 73 + A / 2 ^ 75 + A / 2 ^ 75 + A / 2 ^ 90 + A / 2 ^ 75 ≤ A / 2 ^ 70 := by
      simp only [div_eq_mul_one_div A, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by norm_num) A0.le
    linarith only [t1', t2', t3', t4', b2, b3, b4, b5, herf, n]
  -- `|erf x|`
  have herf1 := tiny_abs h2 hx0
  have av : |2 ^ k * erf (val x)| = |erf (val x)| * 2 ^ k := by
    rw [abs_mul, abs_of_pos p2k, mul_comm]
  have Av : A ≤ |2 ^ k * erf (val x)| := by
    rw [av, hA]; exact mul_le_mul_of_nonneg_right herf1.1 p2k.le
  have vA : |erf (val x)| * 2 ^ k ≤ 2 * A := by
    rw [hA]
    have := mul_le_mul_of_nonneg_right herf1.2 p2k.le
    linarith only [this]
  have v210 : |erf (val x)| * 2 ^ k ≤ 2 ^ (210 : ℤ) := by
    have e : (2 : ℝ) * 2 ^ (200 : ℤ) ≤ 2 ^ (210 : ℤ) := by
      rw [show (210 : ℤ) = 200 + 10 by norm_num, zpow_add₀ (by norm_num), mul_comm (2 ^ (200 : ℤ) : ℝ)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le
    linarith only [vA, hi, e]
  refine ⟨k, hk, fik, vik, v210, h1.trans herf1.1, ?_⟩
  have fEt : Fin64 (f64w nfEt) ∧ val (f64w nfEt) = 1 / 2 ^ 63 := by
    have := of_decodes (w := nfEt) (q := 1 / 2 ^ 63) (by decide +kernel)
    refine ⟨this.1, this.2.trans ?_⟩; push_cast; ring
  refine ⟨?_, ?_, fEt.1, fEt.2, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [eh]; exact fhh
  · rw [el]; exact fl
  · refine err.trans ?_
    have h := mul_le_mul_of_nonneg_left Av (show (0 : ℝ) ≤ 1 / 2 ^ 70 by positivity)
    have h' := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 66 by norm_num)
      (abs_nonneg (2 ^ k * erf (val x)))
    linarith only [h, h']
  · rw [el]
    refine al.trans ?_
    have h := mul_le_mul_of_nonneg_left Av (show (0 : ℝ) ≤ 1 / 4000 by norm_num)
    have h' : A / 2 ^ 22 ≤ 1 / 4000 * A := by
      rw [div_eq_mul_one_div, mul_comm (1 / 4000 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by norm_num) A0.le
    linarith only [h, h']
  · refine le_trans ?_ Av
    refine le_trans ?_ lo
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [av]
    exact v210.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

end Mathri.Erf
