/-
The reduction of `Mathri.Log2.ddLog2`: on a normal `ah > 0` the words of `log2`'s fast path give
`ah = 2^(q - 1024)·z` (`Mathri.Log2.l64_red`), the table entry `R`, `Lh`, `Ll` of `z`'s interval
(checked at `2^-96` by `l2TabOKG`), `t = (q - a) + Lh` exactly, and the two powers of two
`2^(512 - ⌊q/2⌋)`, `2^(512 - ⌈q/2⌉)` whose product scales `ah` (and `al`) to `z` (`ddl_red`).
-/
module

public import Mathri.Log2.F64.Dd.Fn
import Mathri.Log2.F64.Red
import Mathri.Log2.Red
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2


open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word `E·2^52` is `2^(E - 1023)`. -/
private theorem pow_word (E : ℕ) (h0 : 0 < E) (h1 : E < 2047) :
    Fin64 (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) = (2 : ℝ) ^ ((E : ℤ) - 1023) := by
  have h := val_ofNatBits_normal false E 0 h0 h1 (by norm_num)
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, one_mul] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, show ((2 ^ 52 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

set_option maxRecDepth 8000 in
/-- **The reduction** of `ddLog2` on a normal `ah > 0` and `a = A ∈ {1024, 1076}`. -/
theorem ddl_red {L : L64Words} {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true) {ah a : Binary64}
    (fah : Fin64 ah) (hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val ah) (fa : Fin64 a) {A : ℤ}
    (hA : val a = A) (hA' : A = 1024 ∨ A = 1076) :
    let kk := (word64 ah + wAdd) >>> 52
    let iw := (word64 ah + wAdd) >>> 45
    let z := ofW64 (word64 ah - (kk <<< 52) + 0x4000000000000000#64)
    let r := l64Tab L.R iw
    let t := (cvt64F kk - a) + l64Tab L.Lh iw
    let tl := l64Tab L.Ll iw
    let c1 := ofW64 ((0x5ff#64 - (kk >>> 1)) <<< 52)
    let c2 := ofW64 ((0x5ff#64 + (kk >>> 1) - kk) <<< 52)
    ∃ K : ℤ, Fin64 z ∧ Fin64 r ∧ Fin64 t ∧ Fin64 tl ∧ Fin64 c1 ∧ Fin64 c2 ∧
      7 / 10 ≤ val z ∧ val z ≤ 3 / 2 ∧ 0 < val r ∧ val r ≤ 3 / 2 ∧
      |val z * val r - 1| ≤ 1 / 256 ∧
      val ah * (val c1 * val c2) = val z ∧ (2 : ℝ) ^ ((1024 : ℤ) - (K + A)) = val c1 * val c2 ∧
      0 < val c1 ∧ val ah * val c1 ≤ 2 ^ 513 ∧ 0 < val c2 ∧ val c2 ≤ 2 ^ 511 ∧
      |(K : ℝ)| ≤ 1074 ∧ |val t - K| ≤ 52 / 100 ∧ |val tl| ≤ 1 / 2 ^ 43 ∧
      |val t + val tl - K + Real.log (val r) / Real.log 2| ≤ 1 / 2 ^ 96 ∧
      ((K = 0 ∧ val r = 1 ∧ val t = 0 ∧ val tl = 0) ∨
        (K = 0 ∧ 1 / 512 ≤ |val z - 1| ∧ |val z * val r - 1| ≤ 3 / 2 * |val z - 1|) ∨
        K ≠ 0) := by
  intro kk iw z r t tl c1 c2
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l64_red fah hn
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2TabP_spec htab
  obtain ⟨r', lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr1, -, ⟨nl, hnl⟩, hlh, hll, hwb, hlam, hone, hother⟩ :=
    l2EntryG_spec hE
  push_cast at hll hlam
  have hTab : ∀ T : List (BitVec 64), T.length = 128 → l64Tab T iw =
      ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab; rw [hTl, hjj]
  have er : r = ExecFloat.Binary.ofNatBits (L.R.getD j 0).toNat := hTab _ hRl
  have etl : tl = ExecFloat.Binary.ofNatBits (L.Ll.getD j 0).toNat := hTab _ hLll
  have elh : l64Tab L.Lh iw = ExecFloat.Binary.ofNatBits (L.Lh.getD j 0).toNat := hTab _ hLhl
  have ez : z = ExecFloat.Binary.ofNatBits zw := by
    show ExecFloat.Binary.ofNatBits _ = _; rw [hzw]
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  rw [← ez] at fZ vZ
  have hzlo : (zLo j : ℝ) ≤ val z := by
    rw [vZ]; unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : val z ≤ (zHi j : ℝ) := by
    rw [vZ]; unfold zHi; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  -- `k - a`
  have hkq : kk.toNat = q := hkk
  have hkn : kk.toNat < 2 ^ 53 := by omega
  obtain ⟨fkd, vkd⟩ := cvt_small hkn
  rw [hkq] at vkd
  have hkb : |(((q : ℤ) - A : ℤ) : ℝ)| ≤ 1074 := by
    rw [← Int.cast_abs]
    have : |(q : ℤ) - A| ≤ 1074 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have hkf : Fin64 (cvt64F kk - a) := sub_fin fkd fa (by
    rw [vkd, hA, show ((q : ℝ) - (A : ℝ)) = (((q : ℤ) - A : ℤ) : ℝ) by push_cast; ring]
    exact hkb.trans (by norm_num))
  have hkv : val (cvt64F kk - a) = (((q : ℤ) - A : ℤ) : ℝ) := by
    rw [sub_exact hkf ?_, vkd, hA]
    · push_cast; ring
    rw [vkd, hA, show ((q : ℝ) - (A : ℝ)) = (((q : ℤ) - A : ℤ) : ℝ) by push_cast; ring]
    exact onGrid_int _ (by rw [abs_lt]; constructor <;> omega)
  have fLh' : Fin64 (l64Tab L.Lh iw) := by rw [elh]; exact fLh
  have vLh' : val (l64Tab L.Lh iw) = lh := by rw [elh]; exact vLh
  obtain ⟨ft, vt⟩ := l2_s0 hkf hkv (K := 1074) (G := 42) hkb (by norm_num) fLh' vLh' hlh hnl
  -- the scales
  have hq2' : (kk >>> 1).toNat = q / 2 := by
    rw [BitVec.toNat_ushiftRight, hkq, Nat.shiftRight_eq_div_pow]
  have hw1 : ((0x5ff#64 - (kk >>> 1)) <<< 52).toNat = (1535 - q / 2) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hq2', Nat.shiftLeft_eq]
    have : (0x5ff#64).toNat = 1535 := rfl
    rw [this]
    have e : (2 ^ 64 - q / 2 + 1535) % 2 ^ 64 = 1535 - q / 2 := by omega
    rw [e]; apply Nat.mod_eq_of_lt; omega
  have hw2 : ((0x5ff#64 + (kk >>> 1) - kk) <<< 52).toNat = (1535 + q / 2 - q) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_add, hq2', hkq, Nat.shiftLeft_eq]
    have : (0x5ff#64).toNat = 1535 := rfl
    rw [this]
    have e1 : (1535 + q / 2) % 2 ^ 64 = 1535 + q / 2 := Nat.mod_eq_of_lt (by omega)
    rw [e1]
    have e : (2 ^ 64 - q + (1535 + q / 2)) % 2 ^ 64 = 1535 + q / 2 - q := by omega
    rw [e]; apply Nat.mod_eq_of_lt; omega
  obtain ⟨fc1, vc1⟩ := pow_word (1535 - q / 2) (by omega) (by omega)
  obtain ⟨fc2, vc2⟩ := pow_word (1535 + q / 2 - q) (by omega) (by omega)
  have ec1 : c1 = ExecFloat.Binary.ofNatBits ((1535 - q / 2) * 2 ^ 52) := by
    show ExecFloat.Binary.ofNatBits _ = _; rw [hw1]
  have ec2 : c2 = ExecFloat.Binary.ofNatBits ((1535 + q / 2 - q) * 2 ^ 52) := by
    show ExecFloat.Binary.ofNatBits _ = _; rw [hw2]
  rw [← ec1] at fc1 vc1
  rw [← ec2] at fc2 vc2
  have hc12 : val c1 * val c2 = (2 : ℝ) ^ ((1024 : ℤ) - q) := by
    rw [vc1, vc2, ← zpow_add₀ (by norm_num)]
    have hex : ((1535 - q / 2 : ℕ) : ℤ) - 1023 + (((1535 + q / 2 - q : ℕ) : ℤ) - 1023) =
        1024 - q := by omega
    rw [hex]
  -- `ah·2^(1024 - q) = z`
  have hzx' : val z * 2 ^ ((q : ℤ) - 1024) = val ah := by rw [vZ]; exact hzx
  have hz0 : 0 < val z := by linarith only [zl7, hzlo]
  have hsc : val ah * (val c1 * val c2) = val z := by
    rw [hc12, ← hzx', mul_assoc, ← zpow_add₀ (by norm_num)]; simp
  refine ⟨(q : ℤ) - A, fZ, by rw [er]; exact fR, ft, by rw [etl]; exact fLl, fc1, fc2,
    zl7.trans hzlo, by linarith only [hzhi, zh141], by rw [er, vR]; exact_mod_cast hr0,
    by rw [er, vR]; exact_mod_cast hr1, by rw [er, vR]; exact hwb _ hzlo hzhi, hsc,
    by rw [hc12, show (1024 : ℤ) - ((q : ℤ) - A + A) = 1024 - q by ring],
    by rw [vc1]; positivity, ?_, by rw [vc2]; positivity, ?_,
    by push_cast at hkb ⊢; exact hkb, ?_, by rw [etl, vLl]; exact hll, ?_, ?_⟩
  · -- `ah·c1 ≤ 2^513`
    have hz15 : val z ≤ 3 / 2 := by linarith only [hzhi, zh141]
    have e : val ah * val c1 = val z * 2 ^ ((q : ℤ) - 1024 + (512 - ((q / 2 : ℕ) : ℤ))) := by
      rw [← hzx', vc1, mul_assoc, ← zpow_add₀ (by norm_num)]
      have hex : (q : ℤ) - 1024 + (((1535 - q / 2 : ℕ) : ℤ) - 1023) =
          (q : ℤ) - 1024 + (512 - ((q / 2 : ℕ) : ℤ)) := by omega
      rw [hex]
    rw [e]
    have hp : (2 : ℝ) ^ ((q : ℤ) - 1024 + (512 - ((q / 2 : ℕ) : ℤ))) ≤ 2 ^ (512 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul hz15 hp (by positivity) (by norm_num)
    refine this.trans ?_
    norm_num
  · rw [vc2]
    have h1 : 1535 + q / 2 - q ≤ 1534 := by omega
    have h2 : ((1535 + q / 2 - q : ℕ) : ℤ) ≤ 1534 := by exact_mod_cast h1
    have : (2 : ℝ) ^ (((1535 + q / 2 - q : ℕ) : ℤ) - 1023) ≤ 2 ^ (511 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by linarith only [h2])
    refine this.trans (by norm_num)
  · rw [vt]; push_cast; rw [add_sub_cancel_left]; exact hlh
  · rw [vt, etl, vLl, er, vR]
    have e : ((((q : ℤ) - A : ℤ) : ℝ) + lh) + ll - (((q : ℤ) - A : ℤ) : ℝ) +
        Real.log r' / Real.log 2 = lh + ll - (-Real.log r' / Real.log 2) := by ring
    push_cast at e ⊢
    rw [e]; exact hlam
  · -- the cases
    by_cases hK : (q : ℤ) - A = 0
    · by_cases hjo : j = iOne
      · obtain ⟨hr1', hlh0, hll0⟩ := hone hjo
        left
        refine ⟨hK, by rw [er, vR, hr1']; norm_num, ?_, by rw [etl, vLl, hll0]; norm_num⟩
        rw [vt, hK, hlh0]; norm_num
      · right; left
        obtain ⟨h1, h2⟩ := hother hjo (val z) hzlo hzhi
        refine ⟨hK, h2, ?_⟩
        rw [er, vR]; exact h1
    · right; right; exact hK

end Mathri.Log2
