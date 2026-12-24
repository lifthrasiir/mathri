/-
**The error of the FMA-free `ddLog2N`** (`ddLog2N_spec`): `Mathri.Log2.ddLog2_spec`'s statement.
The proof is `Mathri.Log2.F64.Dd.Spec`'s: the reduction (`ddl_red`) and the final sums (`ddl_sum`)
are the same lemmas; the three parts with FMAs are FMA-free twins with the same conclusions:

    ddStepN_spec, ddl_wN   `Mathri.F64.Dd.NoFma.Step`, `Mathri.Log2.F64.Dd.NoFma.W`
    ddl_polyN              `Mathri.Log2.F64.Dd.NoFma.Poly`
    ddl_prodN              `Mathri.Log2.F64.Dd.NoFma.Prod`
-/
module

public import Mathri.Log2.F64.Dd.NoFma
public import Mathri.Log2.F64.Dd.Spec
import Mathri.Log2.F64.Dd.Red
import Mathri.Log2.F64.Dd.Sum
import Mathri.F64.Dd.F2s
import Mathri.Log2.F64.Dd.NoFma.W
import Mathri.Log2.F64.Dd.NoFma.Poly
import Mathri.Log2.F64.Dd.NoFma.Prod
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log2


open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **`ddLog2N`'s error**: `ddLog2_spec`'s conclusion, for `ddLog2N`. -/
theorem ddLog2N_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (_hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {Q : DdWords} (hQ : ddQOK Q = true) {ah al a : Binary64} (fah : Fin64 ah) (fal : Fin64 al)
    (hn : (2 : ℝ)⁻¹ ^ 1022 ≤ val ah) (hal : |val al| ≤ val ah / 2 ^ 53)
    (ha : a = d64 w1024 ∨ a = d64 w1076) :
    let y := Real.logb 2 (val ah + val al) + 1024 - val a
    Fin64 (ddLog2N L Q ah al a).1 ∧ Fin64 (ddLog2N L Q ah al a).2 ∧
      |val (ddLog2N L Q ah al a).2| ≤ |val (ddLog2N L Q ah al a).1| / 2 ^ 52 ∧
      |val (ddLog2N L Q ah al a).1 + val (ddLog2N L Q ah al a).2 - y| ≤
        |y| / 2 ^ 100 + 1 / 2 ^ 94 := by
  intro y
  obtain ⟨fa, A, hA, hA'⟩ := ddl_a_spec ha
  have hn' : (2 : ℝ) ^ (-1022 : ℤ) ≤ val ah := by
    rw [show (2 : ℝ) ^ (-1022 : ℤ) = 2⁻¹ ^ 1022 by norm_num]; exact hn
  have hah : 0 < val ah := lt_of_lt_of_le (by positivity) hn'
  obtain ⟨K, fz, fr, ft, ftl, fc1, fc2, hz1, hz2, hr0, hr1, hzr, hsc, hK, c1p, hac1, c2p, hc2,
    hKb, htK, htl, htab', hcases⟩ := ddl_red htab fah hn' fa hA hA'
  -- the scaled `al`
  have ha1 : |val al * val (ofW64 ((0x5ff#64 - ((word64 ah + wAdd) >>> 52 >>> 1)) <<< 52))| ≤
      2 ^ 460 := by
    rw [abs_mul, abs_of_pos c1p]
    have := mul_le_mul_of_nonneg_right hal c1p.le
    have h3 : (2 : ℝ) ^ 513 / 2 ^ 53 = 2 ^ 460 := by norm_num
    linarith only [this, hac1, h3]
  set c1 := ofW64 ((0x5ff#64 - ((word64 ah + wAdd) >>> 52 >>> 1)) <<< 52) with hc1def
  set c2 := ofW64 ((0x5ff#64 + ((word64 ah + wAdd) >>> 52 >>> 1) - (word64 ah + wAdd) >>> 52)
    <<< 52) with hc2def
  set z := ofW64 (word64 ah - ((word64 ah + wAdd) >>> 52 <<< 52) + 0x4000000000000000#64)
    with hzdef
  have hC0 : 0 < val c1 * val c2 := mul_pos c1p c2p
  have ha2 : |val al * val c1 * val c2| ≤ 1 / 2 ^ 52 := by
    rw [mul_assoc, abs_mul, abs_of_pos hC0]
    have := mul_le_mul_of_nonneg_right hal hC0.le
    linarith only [this, hz2, hsc]
  obtain ⟨fzh, fzt, vzh, hWW, hWb, hzh⟩ :=
    ddl_wN fz fr fal fc1 fc2 hz1 hz2 hr0 hr1 hzr c2p hc2 ha1 ha2
  obtain ⟨fs1, fs2, hs1, hs1', hs2, hser, fq1, hq1⟩ := ddl_polyN hQ fzh hzh
  obtain ⟨fph, fpl3, aph, apl3, apl3t, hprod⟩ :=
    ddl_prodN fzh fzt fs1 fs2 fq1 hzh vzh hs1 hs1' hs2 hq1
  have hm := ddl_chain hah hal (by linarith only [hz1]) hr0 hsc hK hWW hWb hzh vzh hser hprod htab'
  rw [← hA] at hm
  obtain ⟨fH, fL, hLH, hsum⟩ := ddl_sum ft ftl fph fpl3 (ddl_t_bound htK hKb) htl aph apl3 (by
    rcases hcases with ⟨-, -, t0, tl0⟩ | ⟨hK0, hz1', -⟩ | hK0
    · exact Or.inl ⟨t0, tl0, apl3t⟩
    · right
      rw [hK0] at hK
      have hy := ddl_y_big hah hal (by linarith only [hz1]) hsc hK hz1'
      rw [← hA] at hy
      exact ddl_big_sum hm htl apl3 hy
    · exact Or.inr (ddl_big_K hK0 htK aph))
  refine ⟨fH, fL, hLH, ?_⟩
  exact ddl_combine hm htl apl3 hsum

end Mathri.Log2
