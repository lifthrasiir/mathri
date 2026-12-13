/-
**The binary64 `atan` core** (`Mathri.Atan.a64Ker`): for `qh ∈ [2^-56, 1]` and
`|ql| ≤ 2^-50·qh`, `K(qh, ql) = (H, L)` has `0 ≤ H ≤ 4/5`, `|L| ≤ 2^-6·qh`, and `H + L`
within `2^-56·arctan(qh + ql)` of `arctan(qh + ql)` (`a64Ker_spec`).

The Taylor branch is `Mathri.Atan.a64KerT_spec`; the table branch `Mathri.Atan.a64KerB_spec`, with
the table point from `Mathri.Atan.a64TW_spec` and the entries from
`Mathri.Atan.A64Inst.tab_spec`.
-/
module

public import Mathri.Atan.F64.CoreW
public import Mathri.Atan.F64.P0.CoreBF

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats

/-- **The core.** -/
theorem a64Ker_spec {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) {qh ql : Binary64} (fqh : Fin64 qh) (fql : Fin64 ql)
    (h0 : 1 / 2 ^ 56 ≤ val qh) (h1 : val qh ≤ 1) (hl : |val ql| ≤ val qh / 2 ^ 50) :
    Fin64 (a64Ker W qh ql).1 ∧ Fin64 (a64Ker W qh ql).2 ∧
    0 ≤ val (a64Ker W qh ql).1 ∧ val (a64Ker W qh ql).1 ≤ 4 / 5 ∧
    |val (a64Ker W qh ql).2| ≤ val qh / 2 ^ 6 ∧
    |val (a64Ker W qh ql).1 + val (a64Ker W qh ql).2 - Real.arctan (val qh + val ql)| ≤
      Real.arctan (val qh + val ql) / 2 ^ 56 := by
  unfold a64Ker
  split_ifs with hb
  · exact a64KerT_spec hI fqh fql h0 (a64_tay_lt fqh h0 hb).le hl
  · obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, hq0⟩ := a64TW_spec fqh h0 h1 hb
    obtain ⟨fTh, fTl, hTh0, hTl, hTab⟩ := hI.tab_spec hk
    have eH := hidx W.Th hI.lenH
    have eL := hidx W.Tl hI.lenL
    rw [← eH] at fTh hTh0
    rw [← eL] at fTl
    rw [← eH, ← eL] at hTl hTab
    rw [← htv] at hQt hg ht0 ht1 hTab
    exact a64KerB_spec hI fqh fql hq0 h1 hl ft hQt hg ht0 ht1 fTh fTl (by exact_mod_cast hTh0) hTl hTab

end Mathri.Atan
