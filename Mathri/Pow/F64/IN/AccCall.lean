/-
The interval accurate path as the core calls it (`pcAcInW` around the word program `paAccInIR`)
encloses `x^y` strictly on its domain (`pcAcIn_in`), with the axiom `Mathri.TMD.pow_in_tmd` where
`x^y` lies within `2^-248·x^y` of a binary64.

* `pcAccInF_eq`: the program's word is `paAccIn`'s (`PPre` as for `pow_cr`, `Mathri.Pow.pcAccF_eq`);
* `pcAcIn_in`: `paOutIn_in` on `paAcc_nearW`'s bound.
-/
module

public import Mathri.Pow.F64.IN.Fn
public import Mathri.Pow.F64.CR.AccCall
public import Mathri.Pow.F64.IN.AccOut
import Mathri.Pow.F64.IN.TMD
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats
open Mathri.IR.Lin (ow ow_toNat)

set_option maxRecDepth 100000 in
/-- **The interval accurate path's word program** computes `paAccIn` on the domain of the accurate
path. -/
theorem pcAccInF_eq (pool : ℕ → Binary32) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100) :
    pcAcInW pool (paAccInIR D [.u64, .u64, .u64]) ax y =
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
  unfold pcAcInW pcAccF
  rw [h, hW, hYw, hEw]
  rfl

/-- What the interval core needs of the accurate path: on `953 ≤ be(y) ≤ 1086` and
`|y·log2 x| ≤ 1100`, its word encloses `x^y`. -/
def PcAcInOK (acW : BitVec 64 → Binary64 → BitVec 64) : Prop :=
  ∀ ax y, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
    953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 →
    ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086 →
    |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100 →
    InN64 (acW ax y).toNat (val (ofW64 ax) ^ val y)

set_option maxRecDepth 100000 in
/-- **The interval accurate path encloses `x^y`**, with the axiom `pow_in_tmd`. -/
theorem pcAcIn_in (pool : ℕ → Binary32) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) : PcAcInOK (pcAcInW pool (paAccInIR D [.u64, .u64, .u64])) := by
  intro ax y hx hpos fy hbe1 hbe2 hyL
  rw [pcAccInF_eq pool hI hDL hD hRn hLin hx hpos fy hbe1 hbe2 hyL]
  obtain ⟨hR, hs⟩ := paAcc_nearW hI hDL hD hRn hx hpos fy hbe1 hbe2 hyL
  have hin := paOutIn_in hR hs (fun z fz hz => Mathri.TMD.pow_in_tmd _ _ hx hpos fy hbe1 hbe2 hyL z fz hz)
  have hlt : paAccIn D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y) < 2 ^ 64 := by
    unfold paAccIn paAccInYE
    simp only
    by_cases hc : 3072 ≤ paT D (l64AccW (ofW64 ax)) (paYw (ExecFloat.Binary.toNatBits y))
        (paEw (ExecFloat.Binary.toNatBits y)) / 2 ^ 256
    · unfold paOutIn; rw [ite_eq_left hc]; norm_num
    · exact paOutIn_lt64 (by omega) (by omega)
  rw [ow_toNat hlt]
  exact hin

end Mathri.Pow
