/-
The error of the binary32 `asinh` family's kernel `L(u) ≈ log(1 + u)` (`Mathri.Asinh.lpF`), in
reals: from the error of the `log2` kernel on `vh` and of the four roundings around it, within
`8·2^-53` of `F = log(1 + u)`, relatively (`lp_real`).

`G = log vh = Y·log 2` is the part from the `log2` kernel and `d = F - G` the part from
`D = vl/vh`; the caller shows `G ≤ 2.001·F` and `|D| ≤ 1.001·F` (the worst ratio, near
`u = 2^-53`, where `vh = 1 + 2^-52`).
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- `L2 = RN(log 2)`, the word `0x3fe62e42fefa39ef`. -/
local notation "L2c" => (6243314768165359 / 9007199254740992 : ℝ)

/-- **`L(u)` in reals.** -/
theorem lp_real {Y G H Lw P1 P2 P3 Q D y d F E : ℝ}
    (hYG : Y * (6931 / 10000) ≤ G) (hYL : |Y * L2c - G| ≤ Y / 2 ^ 55)
    (hk : |H + Lw - Y| ≤ (11 / 10 / 2 ^ 55 + 1 / 2 ^ 80) * Y)
    (hl : |Lw| ≤ (3 / 2 / 256 + 1 / 2 ^ 30) * Y)
    (e1 : |P1 - H * L2c| ≤ 1 / 9007199254740992 * |H * L2c| + E)
    (e2 : |P2 - Lw * L2c| ≤ 1 / 9007199254740992 * |Lw * L2c| + E)
    (eq : |Q - D| ≤ 1 / 9007199254740992 * |D| + E)
    (e3 : |P3 - (P2 + Q)| ≤ 1 / 9007199254740992 * |P2 + Q| + E)
    (e4 : |y - (P1 + P3)| ≤ 1 / 9007199254740992 * |P1 + P3| + E)
    (hd : F = G + d) (hdD : |d - D| ≤ |D| / 2 ^ 54 + F / 2 ^ 56)
    (hGF : G ≤ (2 + 1 / 1000) * F) (hDF : |D| ≤ (1 + 1 / 1000) * F) (hE : E ≤ F / 2 ^ 800) :
    |y - F| ≤ 8 / 2 ^ 53 * F := by
  have hD0 := abs_nonneg D
  have hY : 0 ≤ Y := by have := abs_nonneg (Y * L2c - G); linarith only [this, hYL]
  have hYF : Y ≤ (2 + 1 / 1000) * F * (10000 / 6931) := by linarith only [hYG, hGF]
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  obtain ⟨g1, g2⟩ := abs_le.1 hYL
  obtain ⟨t1, t2⟩ := abs_le.1 hdD
  -- the sizes of the rounded values
  have aH : |H * L2c| ≤ L2c * (1 + 1 / 2 ^ 7) * Y := by
    rw [abs_le]; constructor <;> linarith only [k1, k2, l1, l2, hY]
  have aL : |Lw * L2c| ≤ L2c * (3 / 2 / 256 + 1 / 2 ^ 30) * Y := by
    rw [abs_le]; constructor <;> linarith only [l1, l2, hY]
  have a23 : |P2 + Q| ≤ L2c * (1 / 2 ^ 7) * Y + (1 + 1 / 2 ^ 50) * |D| + 2 * E := by
    obtain ⟨p2, p2'⟩ := abs_le.1 e2
    obtain ⟨q1, q1'⟩ := abs_le.1 eq
    obtain ⟨m1, m2⟩ := abs_le.1 aL
    rw [abs_le]; constructor <;>
      linarith only [p2, p2', q1, q1', m1, m2, neg_abs_le D, le_abs_self D, aL, hD0, hY]
  -- each error against `F`
  obtain ⟨u1, u1'⟩ := abs_le.1 (show |P1 - H * L2c| ≤
      1 / 2 ^ 53 * (L2c * (1 + 1 / 2 ^ 7) * Y) + E by linarith only [e1, aH])
  obtain ⟨u2, u2'⟩ := abs_le.1 (show |P2 - Lw * L2c| ≤
      1 / 2 ^ 53 * (L2c * (3 / 2 / 256 + 1 / 2 ^ 30) * Y) + E by linarith only [e2, aL])
  obtain ⟨u3, u3'⟩ := abs_le.1 (show |Q - D| ≤ 1 / 2 ^ 53 * |D| + E by linarith only [eq])
  obtain ⟨u4, u4'⟩ := abs_le.1 (show |P3 - (P2 + Q)| ≤
      1 / 2 ^ 53 * (L2c * (1 / 2 ^ 7) * Y + (1 + 1 / 2 ^ 50) * |D| + 2 * E) + E by
    linarith only [e3, a23])
  have a13 : |P1 + P3| ≤ (1 + 1 / 2 ^ 6) * F := by
    rw [abs_le]; constructor <;>
      linarith only [u1, u1', u2, u2', u3, u3', u4, u4', k1, k2, g1, g2, t1, t2, hd, hY, hYF, hDF,
        hD0, hE]
  obtain ⟨s1, s2⟩ := abs_le.1 e4
  rw [abs_le]; constructor <;>
    linarith only [s1, s2, a13, u1, u1', u2, u2', u3, u3', u4, u4', k1, k2, g1, g2, t1, t2, hd,
      hY, hYF, hDF, hD0, hE, abs_nonneg (P1 + P3)]

end Mathri.Asinh
