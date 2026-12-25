/-
`log v` of the binary32 `v = |t|` or `1` in `mathri_lgammaf_cr`'s cells (docs/lgamma.md), to nearest,
for `2^-18 ≤ v ≤ 1`, from the word `w` of `v` and one table of 32 pairs `(ic, lc)`:

    e = w + (2^31 - B),  B = word(0.6953125)
    k = (e >> 23) - 256,  z = B + (e mod 2^23) as a binary32:   v = 2^k·z,  0.695 ≤ z < 1.391
    m = (e >> 18) & 31,   r = fma(z, ic[m], -1)                 exact, |r| ≤ 1/63
    log v ≈ (fma(k, LN2, lc[m]) + r) + r²·q(r)                  lc = -log ic, q of degree 5

The interval around `1` has `ic = 1`, `lc = 0`: `v = 1` gives exactly `0`. The subtraction from the
cell's value `L` is part of the scheme. `lg_red` is the reduction; `Mathri.Lgamma.lgfOut_spec`
(`Mathri.Lgamma.F32.CR.Estrin.LogErr`) bounds `L - log v` as computed.
-/
module

public import Mathri.Erf.Estrin
public import Mathri.Erf.ChebBnd
public import Mathri.Real.LogGammaTM1
public import Mathri.Real.Exp2
public import FloatLib.Numerics.Enclosure.Elementary.Image
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F64.Err
import Mathri.F64.Ops
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Erf Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

/-! ## The words -/

/-- `B = word(0.6953125)`. -/
def lgB0 : ℕ := 0x3f320000

/-- `e`. -/
def lgfE (w : BitVec 32) : BitVec 32 := w + 0x40ce0000#32

/-- `k` as a binary64: `k + 256` in the low bits of `2^52`, minus `2^52 + 256`. -/
def lgK (w : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (((lgfE w >>> 23).setWidth 64) + 0x4330000000000000#64).toNat -
    f64w 0x4330000000000100

/-- `z`. -/
def lgZ (w : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits ((lgfE w &&& 0x7fffff#32) + 0x3f320000#32).toNat

/-- The table's index of `ic[m]` (`j = 0`) and `lc[m]` (`j = 1`). -/
def lgIx (w : BitVec 32) (j : ℕ) : BitVec 32 :=
  ((lgfE w >>> 17) &&& 62#32) + BitVec.ofNat 32 j

/-- A table entry. -/
def lgTab (T : List (BitVec 64)) (w : BitVec 32) (j : ℕ) : ℕ :=
  (T.getD ((lgIx w j).toNat % T.length) 0).toNat

/-! ## The scheme -/

/-- `q`, of degree 5. -/
def lgQ : Tr :=
  .fma .h2 (.fma .h2 (.fma .h (.c 5) (.c 4)) (.fma .h (.c 3) (.c 2))) (.fma .h (.c 1) (.c 0))

theorem lgQ_real (h : ℝ) {cs : List ℚ} (hl : cs.length = 6) : lgQ.real h cs = pv cs h := by
  match cs, hl with
  | [q0, q1, q2, q3, q4, q5], _ =>
    simp only [lgQ, Tr.h2, Tr.real, pv_cons, pv_nil, List.getD_cons_zero, List.getD_cons_succ]
    ring

/-- `log 2`, rounded. -/
def wLN2 : ℕ := 0x3fe62e42fefa39ef

/-- `r`. -/
def lgfR (T : List (BitVec 64)) (w : BitVec 32) : Binary64 :=
  ExecFloat.Binary.fma (extF (lgZ w)) (f64w (lgTab T w 0)) (f64w 0xbff0000000000000)

/-- `L - log v`. -/
def lgfOut (T : List (BitVec 64)) (Q : List ℕ) (w : BitVec 32) (L : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-(lgfR T w * lgfR T w)) (lgQ.flt (lgfR T w) Q)
    (L - (ExecFloat.Binary.fma (lgK w) (f64w wLN2) (f64w (lgTab T w 1)) + lgfR T w))

/-! ## The checks -/

/-- `word(a)` as a rational, for `2^-1 ≤ a < 2`. -/
def wq (a : ℕ) : ℚ := (2 ^ 23 + a % 2 ^ 23 : ℕ) * 2 ^ (a / 2 ^ 23) / 2 ^ 150

/-- The check of the pair `m`: `ic` a multiple of `2^-10`, `|z·ic - 1| ≤ 1/63` at the ends of its
interval, and `lc` within `2^-54` of `-log ic`. -/
def lgRowOK (T : List (BitVec 64)) (m : ℕ) : Bool :=
  let a := (T.getD (2 * m) 0).toNat
  let b := (T.getD (2 * m + 1) 0).toNat
  isFinW a && isFinW b && decide (0 < dq a) && decide ((dq a * 2 ^ 10).den = 1) &&
    decide (dq a ≤ 2) &&
    decide (-1 / 63 ≤ wq (lgB0 + m * 2 ^ 18) * dq a - 1) &&
    decide (wq (lgB0 + (m + 1) * 2 ^ 18) * dq a - 1 ≤ 1 / 63) &&
    decide (-dq b - 1 / 2 ^ 54 ≤ (Enclosure.log (dq a) 70).lo) &&
    decide ((Enclosure.log (dq a) 70).hi ≤ -dq b + 1 / 2 ^ 54) && decide (|dq b| ≤ 1 / 2)

/-- The check of `q`: `r + r²·q(r)` against `log (1 + r)`, their difference close to `A/2^160` and
that small on each of 33 parts, and the rounding errors of `q`. -/
def lgQOK (Q : List ℕ) (A : List ℤ) : Bool :=
  Q.all isFinW && decide (Q.length = 6) && lgQ.ok (-1 / 63) (1 / 63) (Q.map dq) &&
    decide ((lgQ.bnd (-1 / 63) (1 / 63) (Q.map dq)).mag ≤ 1) &&
    decide ((lgQ.bnd (-1 / 63) (1 / 63) (Q.map dq)).e ≤ 1 / 2 ^ 50) &&
    decide (pabs (padd (padd (0 :: 1 :: Q.map dq) (psmul (-1) (lnTM1 1 (1 / 63) 10).p))
      (psmul (-1) (A.map fun z : ℤ => (z : ℚ) / 2 ^ 160))) (1 / 63) +
        (lnTM1 1 (1 / 63) 10).e ≤ 1 / 2 ^ 54) &&
    (List.range 33).all (chebZOK A 160 11 33 (1 / 2 ^ 54))

/-- The checks. -/
structure LgOK (T : List (BitVec 64)) (Q : List ℕ) : Prop where
  len : T.length = 64
  rows : (List.range 32).all (lgRowOK T) = true
  q : ∃ A, lgQOK Q A = true

/-! ## The reduction -/

private theorem wq_eq (a : ℕ) : ((wq a : ℚ) : ℝ) = F32.wordAbs32 a := by
  unfold wq F32.wordAbs32
  generalize a / 2 ^ 23 = E
  generalize 2 ^ 23 + a % 2 ^ 23 = F
  have e : (2 : ℝ) ^ ((E : ℤ) - 150) = 2 ^ E / 2 ^ 150 := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_cast
  rw [e]; push_cast; ring

private def lgKv (j : ℕ) : Binary64 :=
  ExecFloat.Binary.ofNatBits (0x4330000000000000 + (256 - j)) - f64w 0x4330000000000100

private theorem lgK_ok : (List.range 19).all (fun j =>
    decide (ExecFloat.Binary.toRat? (lgKv j) = some (-(j : ℚ)))) = true := by decide +kernel

private theorem lgKv_spec {j : ℕ} (hj : j ≤ 18) : Fin64 (lgKv j) ∧ val (lgKv j) = -(j : ℝ) := by
  have h := of_decide_eq_true (List.all_eq_true.1 lgK_ok j (List.mem_range.2 (by omega)))
  exact ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (lgKv j)) h,
    by rw [val, ExecFloat.Binary.toReal_of_toRat?_eq_some h]; push_cast; rfl⟩

private theorem and62 (x : ℕ) : x &&& 62 = 2 * (x % 64 / 2) := by
  have h62 : ∀ y < 64, y &&& 62 = 2 * (y / 2) := by decide
  have h : x &&& 62 = (x &&& (2 ^ 6 - 1)) &&& 62 := by
    rw [Nat.and_assoc, show (2 ^ 6 - 1) &&& 62 = 62 from rfl]
  rw [h, Nat.and_two_pow_sub_one_eq_mod, h62 _ (Nat.mod_lt _ (by norm_num))]

/-- The words. -/
private theorem lg_bits {T : List (BitVec 64)} (hT : T.length = 64) {n : ℕ} (n1 : 0x36800000 ≤ n)
    (n2 : n ≤ 0x3f800000) : ∃ j m ρ : ℕ, j ≤ 18 ∧ m < 32 ∧ m * 2 ^ 18 ≤ ρ ∧ ρ < (m + 1) * 2 ^ 18 ∧
      lgB0 + ρ = n + j * 2 ^ 23 ∧ lgK (BitVec.ofNat 32 n) = lgKv j ∧
      lgZ (BitVec.ofNat 32 n) = ExecFloat.Binary.ofNatBits (lgB0 + ρ) ∧
      lgTab T (BitVec.ofNat 32 n) 0 = (T.getD (2 * m) 0).toNat ∧
      lgTab T (BitVec.ofNat 32 n) 1 = (T.getD (2 * m + 1) 0).toNat := by
  obtain ⟨e, he⟩ : ∃ e, e = n + 0x40ce0000 := ⟨_, rfl⟩
  have heq : lgfE (BitVec.ofNat 32 n) = BitVec.ofNat 32 e := by
    rw [he, BitVec.ofNat_add, lgfE]
  have he32 : e < 2 ^ 32 := by omega
  have hsh : ∀ k, (BitVec.ofNat 32 e >>> k).toNat = e / 2 ^ k := fun k => by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he32, Nat.shiftRight_eq_div_pow]
  have hix : ∀ i < 2, (lgIx (BitVec.ofNat 32 n) i).toNat % T.length =
      2 * (e % 2 ^ 23 / 2 ^ 18) + i := by
    intro i hi
    have h62 : (62#32).toNat = 62 := rfl
    unfold lgIx
    rw [heq, BitVec.toNat_add, BitVec.toNat_and, hsh, h62, and62, BitVec.toNat_ofNat, hT]
    omega
  refine ⟨256 - e / 2 ^ 23, e % 2 ^ 23 / 2 ^ 18, e % 2 ^ 23, by omega, by omega, by omega, by omega,
    by unfold lgB0; omega, ?_, ?_, ?_, ?_⟩
  · have ht : (((BitVec.ofNat 32 e >>> 23).setWidth 64) + 0x4330000000000000#64).toNat =
        0x4330000000000000 + (256 - (256 - e / 2 ^ 23)) := by
      rw [BitVec.toNat_add, BitVec.toNat_setWidth, hsh, BitVec.toNat_ofNat]; omega
    unfold lgK lgKv; rw [heq, ht]
  · have ht : ((BitVec.ofNat 32 e &&& 0x7fffff#32) + 0x3f320000#32).toNat = lgB0 + e % 2 ^ 23 := by
      have h23 : (0x7fffff#32).toNat = 2 ^ 23 - 1 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he32, h23,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
      unfold lgB0; omega
    unfold lgZ; rw [heq, ht]
  · unfold lgTab; rw [hix 0 (by norm_num), Nat.add_zero]
  · unfold lgTab; rw [hix 1 (by norm_num)]

/-- A word of `z`: a binary32 of `24` bits. -/
private theorem lgZ_val {ρ : ℕ} (hρ : ρ < 2 ^ 23) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits (lgB0 + ρ) : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits (lgB0 + ρ) : Binary32) = F32.wordAbs32 (lgB0 + ρ) ∧
      ∃ d : ℕ, F32.wordAbs32 (lgB0 + ρ) * 2 ^ 24 = d := by
  obtain ⟨w, hw⟩ : ∃ w, w = lgB0 + ρ := ⟨_, rfl⟩
  have hw1 : 0x3f320000 ≤ w ∧ w < 0x3fb20000 := by unfold lgB0 at hw; omega
  rw [← hw]
  have hzb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w :=
    F32.toNatBits_ofNatBits32 _ (by omega)
  have hzf : F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) :=
    (F32.fin_iff_word _).2 (by rw [hzb]; omega)
  refine ⟨hzf, ?_, ?_⟩
  · rw [F32.val_of_word _ hzf (by rw [hzb]; omega), hzb, ite_eq_right (by omega), one_mul,
      F32.wordAbs32, show w / 2 ^ 23 % 256 = w / 2 ^ 23 by omega]
  · have hE : w / 2 ^ 23 = 126 ∨ w / 2 ^ 23 = 127 := by omega
    unfold F32.wordAbs32
    generalize 2 ^ 23 + w % 2 ^ 23 = F
    rcases hE with hE | hE <;> rw [hE]
    · refine ⟨F, ?_⟩
      rw [show (((126 : ℕ) : ℤ) - 150) = -24 by norm_num,
        show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; field_simp
    · refine ⟨2 * F, ?_⟩
      rw [show (((127 : ℕ) : ℤ) - 150) = -23 by norm_num,
        show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num]; push_cast; ring

private theorem wordAbs32_add (n j : ℕ) :
    F32.wordAbs32 (n + j * 2 ^ 23) = F32.wordAbs32 n * 2 ^ j := by
  unfold F32.wordAbs32
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by norm_num)]
  generalize n / 2 ^ 23 = E
  generalize 2 ^ 23 + n % 2 ^ 23 = F
  have e : (((E + j : ℕ) : ℤ) - 150) = ((E : ℤ) - 150) + (j : ℤ) := by push_cast; ring
  rw [e, zpow_add₀ (by norm_num), zpow_natCast, mul_assoc]

/-- **The reduction**: `v = 2^-j·z`. -/
theorem lg_red {T : List (BitVec 64)} {Q : List ℕ} (h : LgOK T Q) {v : Binary32}
    (hv : F32.Fin32 v) (h1 : 1 / 2 ^ 18 ≤ F32.val v) (h2 : F32.val v ≤ 1) :
    ∃ j : ℕ, j ≤ 18 ∧ ∃ ic lc : ℚ, 0 < ic ∧ |(lc : ℝ) + Real.log ic| ≤ 1 / 2 ^ 54 ∧ |lc| ≤ 1 / 2 ∧
      let w := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v)
      Fin64 (lgK w) ∧ val (lgK w) = -(j : ℝ) ∧
      Fin64 (f64w (lgTab T w 1)) ∧ val (f64w (lgTab T w 1)) = lc ∧
      Fin64 (lgfR T w) ∧ |val (lgfR T w)| ≤ 1 / 63 ∧
      F32.val v * ic = (1 + val (lgfR T w)) / 2 ^ j := by
  have hw := F32.bits32_lt v
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign v hv
  have hpos : ExecFloat.Binary.toNatBits v < 2 ^ 31 := by
    by_contra hc; push Not at hc
    have := hs2 hc; have h3 : (0 : ℝ) < 1 / 2 ^ 18 := by norm_num
    linarith only [this, h1, h3]
  have hv0 : 0 < F32.val v := lt_of_lt_of_le (by norm_num) h1
  set n := ExecFloat.Binary.toNatBits v with hn
  -- the range of the word
  have n1 : 0x36800000 ≤ n := by
    by_contra hc; push Not at hc
    have := (F32.word_cmp32 hv (c := 0x36800000) (by norm_num)).1 (by rw [← hn]; omega)
    rw [abs_of_pos hv0, show F32.wordAbs32 0x36800000 = 1 / 2 ^ 18 by
      unfold F32.wordAbs32; norm_num] at this
    linarith only [this, h1]
  have n2 : n ≤ 0x3f800000 := by
    by_contra hc; push Not at hc
    have := (F32.word_cmp32 hv (c := 0x3f800000) (by norm_num)).2.2 (by rw [← hn]; omega)
    rw [abs_of_pos hv0, show F32.wordAbs32 0x3f800000 = 1 by unfold F32.wordAbs32; norm_num] at this
    linarith only [this, h2]
  obtain ⟨j, m, ρ, hj, hm32, m1, m2, x1, hKe, hZe, ht0, ht1⟩ := lg_bits h.len n1 n2
  have hρl : ρ < 2 ^ 23 := by omega
  -- the pair of the table
  have hrow := List.all_eq_true.1 h.rows m (List.mem_range.2 hm32)
  simp only [lgRowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fa, fb⟩, a0⟩, aden⟩, a2⟩, l1⟩, l2⟩, g1⟩, g2⟩, b2⟩ := hrow
  set a := (T.getD (2 * m) 0).toNat
  set b := (T.getD (2 * m + 1) 0).toNat
  obtain ⟨faf, fav⟩ := of_decodes (decodes_dq fa)
  obtain ⟨fbf, fbv⟩ := of_decodes (decodes_dq fb)
  obtain ⟨hKf, hKv⟩ := lgKv_spec hj
  obtain ⟨hzf, hzv, d, hd⟩ := lgZ_val hρl
  rw [← hZe] at hzf hzv
  have hvv : F32.val v = F32.wordAbs32 n := by
    rw [F32.val_of_word _ hv (by rw [← hn]; omega), ← hn, ite_eq_right (by omega), one_mul]
    unfold F32.wordAbs32
    rw [show n / 2 ^ 23 % 256 = n / 2 ^ 23 by omega]
  have hzn : F32.wordAbs32 (lgB0 + ρ) = F32.wordAbs32 n * 2 ^ j := by
    rw [x1, wordAbs32_add]
  -- `z` in its interval
  have z1 : ((wq (lgB0 + m * 2 ^ 18) : ℚ) : ℝ) ≤ F32.wordAbs32 (lgB0 + ρ) := by
    rw [wq_eq]
    rcases m1.eq_or_lt with h | h
    · rw [h]
    · exact (F32.wordAbs32_lt (by omega)).le
  have z2 : F32.wordAbs32 (lgB0 + ρ) ≤ ((wq (lgB0 + (m + 1) * 2 ^ 18) : ℚ) : ℝ) := by
    rw [wq_eq]; exact (F32.wordAbs32_lt (by omega)).le
  generalize wq (lgB0 + m * 2 ^ 18) = zl at l1 z1
  generalize wq (lgB0 + (m + 1) * 2 ^ 18) = zh at l2 z2
  set z := F32.wordAbs32 (lgB0 + ρ) with hz
  have a0R : (0 : ℝ) < dq a := by exact_mod_cast a0
  have hr : |z * dq a - 1| ≤ 1 / 63 := by
    have l1' := (Rat.cast_le (K := ℝ)).2 l1
    have l2' := (Rat.cast_le (K := ℝ)).2 l2
    push_cast at l1' l2'
    have m1 := mul_le_mul_of_nonneg_right z1 a0R.le
    have m2 := mul_le_mul_of_nonneg_right z2 a0R.le
    rw [abs_le]; constructor
    · linarith only [l1', m1]
    · linarith only [l2', m2]
  -- `r` is exact
  obtain ⟨zf, zv⟩ := ext_spec hzf
  rw [hzv] at zv
  obtain ⟨of1, ov1⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  push_cast at ov1
  have hRd : lgfR T (BitVec.ofNat 32 n) = ExecFloat.Binary.fma (extF (lgZ (BitVec.ofNat 32 n)))
      (f64w a) (f64w 0xbff0000000000000) := by unfold lgfR; rw [ht0]
  have hsum : val (extF (lgZ (BitVec.ofNat 32 n))) * val (f64w a) + val (f64w 0xbff0000000000000) =
      z * dq a - 1 := by unfold f64w; rw [zv, fav, ov1]; ring
  have hRf : Fin64 (lgfR T (BitVec.ofNat 32 n)) := by
    rw [hRd]; exact fma_fin zf faf of1 (by rw [hsum]; exact hr.trans ((by norm_num : (1 : ℝ) / 63 ≤ 2 ^ 64).trans two64_le))
  have hgrid : OnGrid (z * dq a - 1) := by
    obtain ⟨c, hc⟩ : ∃ c : ℤ, (dq a : ℝ) * 2 ^ 10 = c :=
      ⟨(dq a * 2 ^ 10).num, by
        have := (Rat.den_eq_one_iff _).1 aden
        have h3 : (((dq a * 2 ^ 10).num : ℚ) : ℝ) = ((dq a * 2 ^ 10 : ℚ) : ℝ) := by rw [this]
        push_cast at h3; exact h3.symm⟩
    have e2 : z * dq a - 1 = ((d * c - 2 ^ 34 : ℤ) : ℝ) * 2 ^ (-34 : ℤ) := by
      push_cast; rw [← hc, ← hd]
      rw [show (2 : ℝ) ^ (-34 : ℤ) = 1 / 2 ^ 34 by norm_num]; field_simp; ring
    rw [e2]
    refine onGrid_of_int_le _ _ ?_ (by norm_num)
    have h3 : |((d * c - 2 ^ 34 : ℤ) : ℝ)| ≤ 2 ^ 53 := by
      have h4 : ((d * c - 2 ^ 34 : ℤ) : ℝ) = (z * dq a - 1) * 2 ^ 34 := by
        push_cast; rw [← hc, ← hd]; ring
      rw [h4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 34)]
      exact (mul_le_mul_of_nonneg_right hr (by norm_num)).trans (by norm_num)
    rw [← Int.cast_abs] at h3; exact_mod_cast h3
  have hRv : val (lgfR T (BitVec.ofNat 32 n)) = z * dq a - 1 := by
    rw [hRd] at hRf ⊢; rw [fma_exact hRf (by rw [hsum]; exact hgrid), hsum]
  refine ⟨j, hj, dq a, dq b, a0, ?_, b2, by rw [hKe]; exact hKf, by rw [hKe]; exact hKv, by rw [ht1]; exact fbf, by rw [ht1]; exact fbv,
    hRf, by rw [hRv]; exact hr, ?_⟩
  · have hl := (Enclosure.converges_log a0).contains 70
    have g1' := (Rat.cast_le (K := ℝ)).2 g1
    have g2' := (Rat.cast_le (K := ℝ)).2 g2
    push_cast at g1' g2'
    rw [abs_le]; constructor
    · linarith only [hl.1, g1']
    · linarith only [hl.2, g2']
  · rw [hRv, hvv, hzn]; field_simp; ring

/-- `log (1 + r)` from `q`. -/
theorem lgQ_spec {Q : List ℕ} (h : ∃ A, lgQOK Q A = true) {r : Binary64} (hf : Fin64 r)
    (hr : |val r| ≤ 1 / 63) : Fin64 (lgQ.flt r Q) ∧ ∃ q : ℝ, |q| ≤ 1 ∧
      |val (lgQ.flt r Q) - q| ≤ 1 / 2 ^ 50 ∧
      |val r + val r ^ 2 * q - Real.log (1 + val r)| ≤ 1 / 2 ^ 53 := by
  obtain ⟨A, h⟩ := h
  simp only [lgQOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfin, hl⟩, hT⟩, hm⟩, he⟩, hp⟩, hch⟩ := h
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have hh := Tr.spec hf (a := -1 / 63) (b := 1 / 63) (by push_cast; linarith only [r1])
    (by push_cast; exact r2) (getD_dq hfin) lgQ hT
  have hma := hh.abs_le.1
  obtain ⟨yf, -, -, ye⟩ := hh
  rw [lgQ_real _ (by simpa using hl)] at ye hma
  have hm' := (Rat.cast_le (K := ℝ)).2 hm
  have he' := (Rat.cast_le (K := ℝ)).2 he
  have hp' := (Rat.cast_le (K := ℝ)).2 hp
  push_cast at hm' he' hp'
  refine ⟨yf, _, hma.trans hm', ye.trans he', ?_⟩
  have t1 := tm1_lnTM1 (a := 1) (r := 1 / 63) one_ne_zero (by norm_num) (by norm_num) 10 (val r)
    (by push_cast; exact hr)
  have t2 := abs_pv_le (r := 1 / 63) (s := val r) (by push_cast; exact hr)
    (padd (padd (0 :: 1 :: Q.map dq) (psmul (-1) (lnTM1 1 (1 / 63) 10).p))
      (psmul (-1) (A.map fun z : ℤ => (z : ℚ) / 2 ^ 160)))
  obtain ⟨z1, z2⟩ := toZ_fix A
  obtain ⟨t, ht, p1, p2⟩ : ∃ t : ℕ, t < 33 ∧ (2 * t - (33 : ℕ) : ℝ) / 2 ^ 11 ≤ val r ∧
      val r ≤ (2 * t + 2 - (33 : ℕ)) / 2 ^ 11 := by
    have v0 : 0 ≤ (val r * 2048 + 33) / 2 := by linarith only [r1]
    have f1 := Nat.floor_le v0
    have f2 := Nat.lt_floor_add_one ((val r * 2048 + 33) / 2)
    refine ⟨⌊(val r * 2048 + 33) / 2⌋₊, (Nat.floor_lt v0).2 (by push_cast; linarith only [r2]), ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]; push_cast; linarith only [f1]
    · rw [le_div_iff₀ (by positivity)]; push_cast; linarith only [f2]
  have t4 := chebZOK_spec (e := 1 / 2 ^ 54) z1
    (by rw [z2]; exact List.all_eq_true.1 hch t (List.mem_range.2 ht)) p1 p2
  simp only [Rat.cast_one, div_one] at t1
  rw [pv_padd, pv_padd, pv_psmul, pv_psmul, pv_cons, pv_cons] at t2
  push_cast at t2 t4
  have e0 : (0 : ℝ) ≤ (lnTM1 1 (1 / 63) 10).e := by
    have : (0 : ℚ) ≤ (lnTM1 1 (1 / 63) 10).e := by unfold lnTM1; norm_num
    exact_mod_cast this
  have t3 : ((lnTM1 1 (1 / 63) 10).e : ℝ) * |val r| ≤ (lnTM1 1 (1 / 63) 10).e :=
    mul_le_of_le_one_right e0 (hr.trans (by norm_num))
  set P := pv (lnTM1 1 (1 / 63) 10).p (val r)
  set q := pv (Q.map dq) (val r)
  set Z := pv (A.map fun z : ℤ => (z : ℚ) / 2 ^ 160) (val r)
  have e : val r + val r ^ 2 * q - Real.log (1 + val r) =
      (0 + val r * (1 + val r * q) + -1 * P + -1 * Z) + Z + -(Real.log (1 + val r) - P) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have e54 : (1 : ℝ) / 2 ^ 53 = 1 / 2 ^ 54 + 1 / 2 ^ 54 := by norm_num
  rw [abs_neg, e54]; linarith only [t1, t2, t3, t4, hp']

end Mathri.Lgamma
