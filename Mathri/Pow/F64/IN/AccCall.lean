/-
The interval accurate path as the core calls it (`pcAcInW` around the word program `paAccInIR` and
the exact check `pxvIR`) encloses `x^y` strictly on its domain where it does not fail, with no
axiom (`pcAcIn_in`), and does not fail for `y` an integer from `-180` to `13113` (`pcAcIn_nf`, on
the axiom `Mathri.TMD.pow_in_tmd`).

* `pcAccF_eqIn`: the program's word is `paAccIn`'s (`PPre` as for `pow_cr`, `Mathri.Pow.pcAccF_eq`);
* `pcAcIn_word`: `paOutIn_spec` and `paOutIn_near` on `paAcc_nearW`'s bound;
* `pcAcIn_in`: a word with the top bit set passes the exact check only where `x^y` is its binary64
  (`pxv_sound`);
* `pcAcIn_nf`: there the binary64 is `x^y` (`pow_in_mid`), which passes the check (`pxv_complete`);
* `PaInRef`, `pcAcIn_in_ref`, `pcAcIn_nf_ref`: the same for a word program that runs `paAccInIR`
  unless it encloses `x^y` itself (the double-double mid path, `Mathri.Pow.paMidAccIR`).
-/
module

public import Mathri.Pow.F64.IN.Fn
public import Mathri.Pow.F64.CR.AccCall
public import Mathri.Pow.F64.IN.AccOut
import Mathri.Pow.F64.IN.TMD
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.IN.ExactSound
import Mathri.Pow.F64.IN.ExactMid
import Mathri.Pow.F64.CR.ExactSpec
import Mathri.Pow.F64.ZpowFar
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats
open Mathri.IR.Lin (ow ow_toNat)

set_option maxRecDepth 100000 in
/-- **The interval accurate path's word program** computes `paAccIn` on the domain of the accurate
path. -/
theorem pcAccF_eqIn (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100) :
    pcAccF pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) (word64 y) =
      ow (paAccIn D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y)) := by
  have hW : (pcWW ax).toNat = l64AccW (ofW64 ax) := pcWW_toNat ax
  have hb : (word64 y).toNat = ExecFloat.Binary.toNatBits y := ux_toNatD y
  have hYw : ((word64 y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat =
      paYw (ExecFloat.Binary.toNatBits y) := by
    rw [BitVec.toNat_or, BitVec.toNat_and, hb, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl, paYw]
    have hm : ExecFloat.Binary.toNatBits y % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
    generalize ExecFloat.Binary.toNatBits y % 2 ^ 52 = m at hm ⊢
    rw [Nat.or_comm, show 2 ^ 52 + m = 2 ^ 52 * 1 + m by ring, Nat.two_pow_add_eq_or_of_lt hm 1,
      Nat.mul_one]
  have hEw : (word64 y >>> 52).toNat = paEw (ExecFloat.Binary.toNatBits y) := by
    rw [BitVec.toNat_ushiftRight, hb, Nat.shiftRight_eq_div_pow]; rfl
  have hP : PPre D (pcWW ax).toNat ((word64 y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat
      (word64 y >>> 52).toNat := by
    obtain ⟨h1, h2, h3⟩ := paYE_of_word fy hbe1 hbe2
    rw [hW, hYw, hEw]
    refine ⟨by rw [hRn]; exact (l64AccLin_pre hI hDL hx hpos).1,
      by unfold paEw; have := toNatBits_lt64 y; omega, by unfold paEw; exact hbe1, h1, ?_⟩
    exact (paToff_err h1 h2 h3 hyL (paLog_err hI hDL hD hRn hx hpos)).2
  have h := paAccInIR_eval pool hLin (Γ := [.u64, .u64, .u64])
    (.cons (pcWW ax) (.cons ((word64 y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
      (.cons (word64 y >>> 52) .nil)))
    (Lin.word_cons_zero _ _) (by rw [Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero]) hP
  unfold pcAccF
  rw [h, hW, hYw, hEw]
  rfl

/-- What the interval core needs of the accurate path: on `953 ≤ be(y) ≤ 1086` and
`|y·log2 x| ≤ 1100`, its word encloses `x^y` where it does not fail. -/
def PcAcInOK (acW : BitVec 64 → Binary64 → BitVec 64)
    (acF : BitVec 64 → Binary64 → Bool) : Prop :=
  ∀ ax y, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
    953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 →
    ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086 →
    |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100 → acF ax y = false →
    InN64 (acW ax y).toNat (val (ofW64 ax) ^ val y)

/-- `z`'s word: `aw` without its top bit. -/
private theorem pxvL_toNat {aw : BitVec 64} (h : 2 ^ 63 ≤ aw.toNat) :
    (pxvL aw).toNat = aw.toNat - 2 ^ 63 := by
  unfold pxvL
  rw [and_lo64]
  have := aw.isLt
  omega

set_option maxRecDepth 100000 in
/-- **What the accurate path's word says**, with no axiom: below `2^63` an enclosure of `x^y`,
else the word of a finite binary64 `z` (`pxvL`) within `2^-248·x^y` of `x^y`. -/
theorem pcAcIn_word (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100) :
    let aw := pcAccF pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) (word64 y)
    (aw.toNat < 2 ^ 63 → InN64 aw.toNat (val (ofW64 ax) ^ val y)) ∧
      (2 ^ 63 ≤ aw.toNat → (pxvL aw).toNat < 0x7ff0000000000000 ∧
          aw.toNat = (pxvL aw).toNat + 2 ^ 63 ∧
        |val (ofW64 ax) ^ val y - val (ofW64 (pxvL aw))| < val (ofW64 ax) ^ val y / 2 ^ 248) := by
  intro aw
  have hA : aw = ow (paAccIn D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y)) :=
    pcAccF_eqIn pool hI hDL hD hRn hLin hx hpos fy hbe1 hbe2 hyL
  obtain ⟨hR, hs⟩ := paAcc_nearW hI hDL hD hRn hx hpos fy hbe1 hbe2 hyL
  have hlt : paAccIn D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y) < 2 ^ 64 := by
    unfold paAccIn paAccInYE
    simp only
    by_cases hc : 3072 ≤ paT D (l64AccW (ofW64 ax)) (paYw (ExecFloat.Binary.toNatBits y))
        (paEw (ExecFloat.Binary.toNatBits y)) / 2 ^ 256
    · unfold paOutIn; rw [ite_eq_left hc]; norm_num
    · exact paOutIn_lt64 (by omega) (by omega)
  have hw : aw.toNat = paAccIn D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y) := by
    rw [hA, ow_toNat hlt]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hw] at h ⊢
    exact (paOutIn_spec hR hs).1 h
  · have hL := pxvL_toNat h
    rw [hw] at h hL
    obtain ⟨n1, n2⟩ := paOutIn_near hR hs h
    refine ⟨by rw [hL]; exact n1, by rw [hw, hL]; omega, ?_⟩
    rw [show ofW64 (pxvL aw) = ExecFloat.Binary.ofNatBits (pxvL aw).toNat from rfl, hL]
    exact n2

/-- **The interval accurate path encloses `x^y`** where it does not fail, with no axiom: a word
with the top bit set passes the exact check only where `x^y` is that binary64 (`pxv_sound`). -/
theorem pcAcIn_in (pool : ℕ → Binary32) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) :
    PcAcInOK (pcAcInW pool (paAccInIR D [.u64, .u64, .u64]))
      (pcAcInFails pool (paAccInIR D [.u64, .u64, .u64])) := by
  intro ax y hx hpos fy hbe1 hbe2 hyL hf
  obtain ⟨w1, w2⟩ := pcAcIn_word pool hI hDL hD hRn hLin hx hpos fy hbe1 hbe2 hyL
  unfold pcAcInFails pcAcInMF at hf
  unfold pcAcInW pcAcInM
  generalize pcAccF pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) (word64 y) = aw at w1 w2 hf ⊢
  have e63 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  by_cases h : 2 ^ 63 ≤ aw.toNat
  · have ht : decide ((0x7fffffffffffffff#64).toNat < aw.toNat) = true := by
      rw [e63]; exact decide_eq_true (by omega)
    rw [ht, Bool.true_and, Bool.not_eq_false'] at hf
    rw [ht, ite_eq_left rfl, hf, ite_eq_left rfl]
    obtain ⟨l1, l2, -⟩ := w2 h
    rw [l2]
    exact inN_exact l1 (pxv_sound hx hpos fy (fin_of_word l1) hf).symm
  · have ht : decide ((0x7fffffffffffffff#64).toNat < aw.toNat) = false := by
      rw [e63]; exact decide_eq_false (by omega)
    rw [ht]
    exact w1 (by omega)

/-- A binary64 within `2^-248·x^y` of `x^y` is `x^y`, for `y` in `PowNFy`: by `zpow_far54` for
`-3 ≤ y ≤ 4`, by the axiom otherwise. -/
theorem pow_in_mid {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {y : ℝ} (hyN : PowNFy y)
    (hyL : |y * Real.logb 2 (val x)| ≤ 1100) {z : Binary64} (hz : Fin64 z)
    (hnear : |val x ^ y - val z| < val x ^ y / 2 ^ 248) : val x ^ y = val z := by
  obtain ⟨n, rfl, h1, h2⟩ := hyN
  rw [Real.rpow_intCast] at hnear ⊢
  by_cases hs : -3 ≤ n ∧ n ≤ 4
  · obtain ⟨hzv, -⟩ := px_word z hz
    have hM : pxMn (ExecFloat.Binary.toNatBits z) < 2 ^ 53 := by unfold pxMn; split_ifs <;> omega
    have hQ : |((pxMn (ExecFloat.Binary.toNatBits z) : ℕ) : ℤ)| < 2 ^ 54 := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show _ < 2 ^ 54 by omega)
    have hQ' : |(-((pxMn (ExecFloat.Binary.toNatBits z) : ℕ) : ℤ))| < 2 ^ 54 := by
      rwa [abs_neg]
    rcases (abs_eq (by positivity)).1 hzv with e | e
    · rw [e] at hnear ⊢
      have := zpow_far54 (onGrid_val hx) hpos hs.1 hs.2 hQ
        (f := (pxEn (ExecFloat.Binary.toNatBits z) : ℤ) - 1075) (by push_cast; exact hnear)
      rw [this]; push_cast; rfl
    · rw [e] at hnear ⊢
      have := zpow_far54 (onGrid_val hx) hpos hs.1 hs.2 hQ'
        (f := (pxEn (ExecFloat.Binary.toNatBits z) : ℤ) - 1075) (by push_cast; rwa [neg_mul])
      rw [this]; push_cast; ring
  · exact Mathri.TMD.pow_in_tmd x hx hpos n (by omega) hyL z hz hnear

/-- **The interval accurate path does not fail** on its domain for `y` in `PowNFy`: the binary64
it names is then `x^y` (`pow_in_mid`), which the exact check takes (`pxv_complete`). -/
theorem pcAcIn_nf (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hyN : PowNFy (val y))
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100) :
    pcAcInFails pool (paAccInIR D [.u64, .u64, .u64]) ax y = false := by
  obtain ⟨-, w2⟩ := pcAcIn_word pool hI hDL hD hRn hLin hx hpos fy hbe1 hbe2 hyL
  unfold pcAcInFails pcAcInMF
  generalize pcAccF pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) (word64 y) = aw at w2 ⊢
  have e63 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  by_cases h : 2 ^ 63 ≤ aw.toNat
  · obtain ⟨l1, -, l3⟩ := w2 h
    have hz := fin_of_word l1
    have heq := pow_in_mid hx hpos hyN hyL hz l3
    have hy0 : val y ≠ 0 := fun h0 => by
      have := word_zero fy h0
      have := toNatBits_lt64 y
      omega
    rw [pxv_complete hx hpos fy hy0 hz heq]
    simp
  · rw [e63]
    simp only [Bool.and_eq_false_iff]
    exact .inl (decide_eq_false (by omega))

/-- `acc` is the interval accurate path `paAccInIR D` unless it encloses `x^y` itself, below
`2^63`. -/
def PaInRef (pool : ℕ → Binary32) (D : PAccData) (acc : Exp [.u64, .u64, .u64] .u64) : Prop :=
  ∀ ax y, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
    pcAccF pool acc (pcWW ax) (word64 y) =
        pcAccF pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) (word64 y) ∨
      ((pcAccF pool acc (pcWW ax) (word64 y)).toNat < 2 ^ 63 ∧
        InN64 (pcAccF pool acc (pcWW ax) (word64 y)).toNat (val (ofW64 ax) ^ val y))

/-- A word below `2^63` passes `pcAcInM` as it is. -/
private theorem pcAcInM_low {aw ax : BitVec 64} {y : Binary64} (h : aw.toNat < 2 ^ 63) :
    pcAcInM aw ax y = aw ∧ pcAcInMF aw ax y = false := by
  have ht : decide ((0x7fffffffffffffff#64).toNat < aw.toNat) = false := by
    rw [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
    exact decide_eq_false (by omega)
  unfold pcAcInM pcAcInMF
  simp only [ht, Bool.false_eq_true, ite_false, Bool.false_and, and_self]

/-- `pcAcIn_in` for any accurate path of `PaInRef`. -/
theorem pcAcIn_in_ref (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {acc : Exp [.u64, .u64, .u64] .u64} (href : PaInRef pool D acc) :
    PcAcInOK (pcAcInW pool acc) (pcAcInFails pool acc) := by
  intro ax y hx hpos fy hbe1 hbe2 hyL hf
  rcases href ax y hx hpos fy with h | ⟨hlt, hin⟩
  · have e1 : pcAcInW pool acc ax y = pcAcInW pool (paAccInIR D [.u64, .u64, .u64]) ax y := by
      unfold pcAcInW; rw [h]
    have e2 : pcAcInFails pool acc ax y =
        pcAcInFails pool (paAccInIR D [.u64, .u64, .u64]) ax y := by
      unfold pcAcInFails; rw [h]
    rw [e1]; rw [e2] at hf
    exact pcAcIn_in pool hI hDL hD hRn hLin ax y hx hpos fy hbe1 hbe2 hyL hf
  · have e : pcAcInW pool acc ax y = pcAccF pool acc (pcWW ax) (word64 y) := by
      unfold pcAcInW; exact (pcAcInM_low hlt).1
    rw [e]; exact hin

/-- `pcAcIn_nf` for any accurate path of `PaInRef`. -/
theorem pcAcIn_nf_ref (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {acc : Exp [.u64, .u64, .u64] .u64} (href : PaInRef pool D acc)
    {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax))
    (fy : Fin64 y) (hyN : PowNFy (val y))
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100) :
    pcAcInFails pool acc ax y = false := by
  rcases href ax y hx hpos fy with h | ⟨hlt, -⟩
  · have e : pcAcInFails pool acc ax y =
        pcAcInFails pool (paAccInIR D [.u64, .u64, .u64]) ax y := by
      unfold pcAcInFails; rw [h]
    rw [e]
    exact pcAcIn_nf pool hI hDL hD hRn hLin hx hpos fy hyN hbe1 hbe2 hyL
  · exact (pcAcInM_low hlt).2

end Mathri.Pow
