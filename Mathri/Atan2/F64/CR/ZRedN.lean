/-
The reduction of the two-stage binary64 `atan2` and `atan2pi` without FMA: the numerator
(`z2_num_n`), the denominator (`z2_den_n`) and the remainder of the quotient (`z2_rem_n`) of
`Mathri.Atan2.F64.CR.ZOps` on split operands, for a table point `t` on the grid of `2^-24`. The
products by `t` are exact, and so is that of the two high parts of the remainder.
-/
module

public import Mathri.Atan2.F64.CR.ZOps
import Mathri.Atan.F64.CR.ZTest
import Mathri.F64.FastSum
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 Mathri.Atan FloatLib.Floats
open Mathri.NoFma (hi IsMul)

set_option exponentiation.threshold 2000

private theorem p900 : (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 := by
  rw [zpow_neg]; norm_cast; rw [one_div]

private theorem p600 : (2 : ℝ) ^ (-600 : ℤ) = 1 / 2 ^ 600 := by
  rw [zpow_neg]; norm_cast; rw [one_div]

/-- A value over `b`, from its scaled value. -/
private theorem of_sc {v b i M : ℝ} (S : Sc b i) (h : M ≤ |v * i|) : M * b ≤ |v| := by
  have e : |v| = |v * i| * b := by
    have h2 : v = v * i * b := by rw [mul_assoc, S.ib, mul_one]
    calc |v| = |v * i * b| := by rw [← h2]
      _ = _ := by rw [abs_mul, abs_of_pos S.b0]
  rw [e]; exact mul_le_mul_of_nonneg_right h S.b0.le

private theorem of_sc' {v b i M : ℝ} (S : Sc b i) (h : |v * i| ≤ M) : |v| ≤ M * b := by
  have e : |v| = |v * i| * b := by
    have h2 : v = v * i * b := by rw [mul_assoc, S.ib, mul_one]
    calc |v| = |v * i * b| := by rw [← h2]
      _ = _ := by rw [abs_mul, abs_of_pos S.b0]
  rw [e]; exact mul_le_mul_of_nonneg_right h S.b0.le

/-- Operands of ordinary size, for the split. -/
private theorem sc_split {a : Binary64} {b i : ℝ} (S : Sc b i) (hb0 : 1 / 2 ^ 600 ≤ b)
    (fa : Fin64 a) (h1 : 1 / 2 ^ 200 ≤ |val a * i|) (h2 : |val a * i| ≤ 2 ^ 60) :
    ∃ E, Split27 a E := by
  refine split27 fa ?_ (unsc S.b0 S.ib S.b1 (pow_le_pow_right₀ (by norm_num) (by norm_num)) h2)
  rw [p900]
  refine le_trans ?_ (of_sc S h1)
  calc (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 600) := by
        rw [one_div_mul_one_div, ← pow_add]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    _ ≤ _ := mul_le_mul_of_nonneg_left hb0 (by positivity)

/-- The scaled parts of a split. -/
private theorem sc_parts {a : Binary64} {b i : ℝ} {E : ℤ} (S : Sc b i) (h : Split27 a E) :
    val (a - hi a 27) * i = val a * i - val (hi a 27) * i ∧
      |val a * i - val (hi a 27) * i| ≤ 1 / 2 ^ 25 * |val a * i| := by
  refine ⟨by rw [h.vl, sub_mul], ?_⟩
  rw [← sub_mul, abs_mul, abs_mul, abs_of_pos S.i0]
  have := mul_le_mul_of_nonneg_right h.bl S.i0.le
  linarith only [this]

/-- A numerator is `0` or not small. -/
private theorem num_ge {x y : ℝ} {K L : ℤ} {b i : ℝ} (S : Sc b i) (hx : IsMul K x) (hy : IsMul L y)
    (hK : b ≤ 2 ^ (K + 115)) (hL : b ≤ 2 ^ (L + 115)) : x - y = 0 ∨ 1 / 2 ^ 115 ≤ |(x - y) * i| := by
  have k : ∀ N : ℤ, b ≤ 2 ^ (N + 115) → IsMul N (x - y) → x - y = 0 ∨ 1 / 2 ^ 115 ≤ |(x - y) * i| := by
    intro N hN h
    rcases h.ge with h | h
    · exact Or.inl h
    · right
      rw [abs_mul, abs_of_pos S.i0]
      have h1 := mul_le_mul_of_nonneg_right h S.i0.le
      have h2 := mul_le_mul_of_nonneg_right hN S.i0.le
      rw [mul_comm b, S.ib, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (115 : ℤ) = 2 ^ 115 by norm_cast] at h2
      rw [div_le_iff₀ (by positivity)]
      linarith only [h1, h2]
  rcases le_total K L with h | h
  · exact k K hK (hx.sub (hy.mono h))
  · exact k L hL ((hx.mono h).sub hy)

set_option maxHeartbeats 1000000 in
/-- **The numerator** `n = σ·(Q - t)`, over `b`. -/
theorem z2_num_n {t As Bs : Binary64} {a b i σ : ℝ} (S : Sc b i) (hb0 : 1 / 2 ^ 600 ≤ b)
    (ft : Fin64 t) (fA : Fin64 As) (fB : Fin64 Bs) (vA : val As = σ * a) (vB : val Bs = σ * b)
    (hσ : |σ| = 1) (hab : a ≤ b) (hq : 1 / 2 ^ 60 ≤ a * i) (hk : IsMul (-24) (val t))
    (ht : (val t = 0) ∨ (1 / 2 ^ 10 ≤ val t ∧ val t ≤ 1 ∧ |a * i - val t| ≤ val t / 65)) :
    Fin64 (z2Nh t As Bs false) ∧ Fin64 (z2Nl t As Bs false) ∧
      |val (z2Nh t As Bs false) * i - σ * (a * i - val t)| ≤
        1 / 9007199254740992 * |σ * (a * i - val t)| + 1 / 2 ^ 400 ∧
      |val (z2Nl t As Bs false) * i - (σ * (a * i - val t) - val (z2Nh t As Bs false) * i)| ≤
        a * i / 2 ^ 77 + 1 / 2 ^ 397 ∧
      (σ * (a * i - val t) = 0 ∨ 1 / 2 ^ 115 ≤ |σ * (a * i - val t)|) ∧
      val (z2Nh t As Bs false) =
        Formats.BinaryInterchange.Model.roundAt fmt (val As - val t * val Bs) := by
  have hi0 := S.i0
  have hib := S.ib
  have hQ0 : 0 < a * i := lt_of_lt_of_le (by positivity) hq
  have hQ1 : a * i ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hab hi0.le; linarith only [this, hib]
  have hT : 0 ≤ val t ∧ val t ≤ 1 ∧ val t ≤ 65 / 64 * (a * i) ∧ |a * i - val t| ≤ a * i := by
    rcases ht with h | ⟨h0, h1, h2⟩
    · rw [h, sub_zero, abs_of_pos hQ0]; exact ⟨le_rfl, by norm_num, by positivity, le_rfl⟩
    · obtain ⟨k1, k2⟩ := abs_le.1 h2
      have h0' : 0 < val t := lt_of_lt_of_le (by positivity) h0
      exact ⟨h0'.le, h1, by linarith only [k1], h2.trans (by linarith only [k1, h0'])⟩
  obtain ⟨t0, t1, tQ, hX⟩ := hT
  have hta : |val t| = val t := abs_of_nonneg t0
  have eA : val As * i = σ * (a * i) := by rw [vA]; ring
  have eB : val Bs * i = σ := by rw [vB, mul_assoc, mul_comm b, hib, mul_one]
  have aσ : ∀ v, |σ * v| = |v| := fun v => by rw [abs_mul, hσ, one_mul]
  obtain ⟨E, sB⟩ := sc_split S hb0 fB (by rw [eB, hσ]; norm_num) (by rw [eB, hσ]; norm_num)
  obtain ⟨F, sA⟩ := sc_split S hb0 fA (by rw [eA, aσ, abs_of_pos hQ0]; exact le_trans (by norm_num) hq)
    (by rw [eA, aσ, abs_of_pos hQ0]; exact hQ1.trans (by norm_num))
  obtain ⟨e2, b2⟩ := sc_parts S sB
  -- the size of `n`
  have en0 : (val As - val t * val Bs) * i = σ * (a * i - val t) := by
    rw [sub_mul, eA, mul_assoc, eB]; ring
  have hge : σ * (a * i - val t) = 0 ∨ 1 / 2 ^ 115 ≤ |σ * (a * i - val t)| := by
    have aB : |val Bs| = b := by rw [vB, aσ, abs_of_pos S.b0]
    have mA : IsMul (F - 52) (val As) := exists_int_of_le (onGrid_val fA) F sA.lo
    have mB : IsMul (E - 52) (val Bs) := exists_int_of_le (onGrid_val fB) E sB.lo
    have k := num_ge S mA (hk.mul mB) (by
      have h1 := sA.hi
      rw [vA, aσ] at h1
      have h2 := of_sc S (hq.trans (le_abs_self _))
      rw [show F - 52 + 115 = (F + 1) + 62 by ring, zpow_add₀ (by norm_num),
        show (2 : ℝ) ^ (62 : ℤ) = 2 ^ 62 by norm_cast]
      linarith only [h1, h2, S.b0]) (by
      have h1 := sB.hi
      rw [aB] at h1
      exact h1.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
    rw [en0] at k
    rcases k with k | k
    · left; rw [← en0, k, zero_mul]
    · exact Or.inr k
  rw [e2.symm] at b2
  rw [eB] at e2 b2
  rw [hσ] at b2
  -- `p1 = t·Bh`, `p2 = t·Bl`, exact
  have hL : ∃ lam, val (Bs - hi Bs 27) * i = lam := ⟨_, rfl⟩
  obtain ⟨lam, elam⟩ := hL
  rw [elam] at b2 e2
  have eh : val (hi Bs 27) * i = σ - lam := by linarith only [e2]
  have btl : |val t * lam| ≤ val t / 2 ^ 25 := by
    rw [abs_mul, hta]
    have := mul_le_mul_of_nonneg_left b2 t0; linarith only [this]
  obtain ⟨f1, v1⟩ := S.mul_ex ft sB.fh eh (by
    rw [mul_sub]
    have := abs_sub (val t * σ) (val t * lam)
    rw [mul_comm (val t) σ, aσ, hta] at this
    rw [mul_comm (val t) σ]; linarith only [this, btl, t1]) (sB.mul_hi hk (by rw [hta]; exact t1))
  obtain ⟨f2, v2⟩ := S.mul_ex ft sB.fl elam (by linarith only [btl, t1])
    (sB.mul_lo hk (by rw [hta]; exact t1))
  -- `As - p1`, exact
  have e3 : σ * (a * i) - val t * (σ - lam) = σ * (a * i - val t) + val t * lam := by ring
  have b3 : |σ * (a * i - val t) + val t * lam| ≤ a * i * (102 / 100) := by
    have := abs_add_le (σ * (a * i - val t)) (val t * lam)
    rw [aσ] at this; linarith only [this, btl, tQ, hX, hQ0]
  have hg : OnGrid (val As - val (t * hi Bs 27)) := by
    rcases ht with h | ⟨h0, -, h2⟩
    · have h0 : val (t * hi Bs 27) = 0 := by
        rw [h, zero_mul] at v1
        exact (mul_eq_zero.1 v1).resolve_right hi0.ne'
      rw [h0, sub_zero]; exact onGrid_val fA
    have k' : |val (t * hi Bs 27) - val As| ≤ |val As| / 2 := by
      refine le_of_mul_le_mul_right ?_ hi0
      have k1 : |val (t * hi Bs 27) - val As| * i = |σ * (a * i - val t) + val t * lam| := by
        rw [← e3, abs_sub_comm, ← v1, ← eA, ← sub_mul, abs_mul, abs_of_pos hi0]
      have k2 : |val As| / 2 * i = a * i / 2 := by
        rw [div_mul_eq_mul_div, vA, abs_mul, hσ, one_mul, abs_of_pos (pos_of_mul_pos_left hQ0 hi0.le)]
      have := abs_add_le (σ * (a * i - val t)) (val t * lam)
      rw [aσ] at this
      rw [k1, k2]; linarith only [this, btl, tQ, h2, hQ0]
    rw [← neg_sub]; exact onGrid_neg (zt_sterb (onGrid_val fA) (onGrid_val f1) k')
  obtain ⟨f3, v3⟩ := S.sub_ex fA f1 eA v1 (by rw [e3]; linarith only [b3, hQ1]) hg
  rw [e3] at v3
  -- `nh`
  have e4 : σ * (a * i - val t) + val t * lam - val t * lam = σ * (a * i - val t) := by ring
  obtain ⟨f4, v4⟩ := S.sub f3 f2 v3 v2 (by rw [e4, aσ]; linarith only [hX, hQ1])
  rw [e4] at v4
  have v4' := v4
  rw [aσ] at v4'
  refine ⟨f4, ?_⟩
  obtain ⟨nu, enu⟩ : ∃ nu, val (As - t * hi Bs 27 - t * (Bs - hi Bs 27)) * i = nu := ⟨_, rfl⟩
  have bnu : |σ * (a * i - val t) - nu| ≤ a * i / 2 ^ 53 + 1 / 2 ^ 400 := by
    rw [abs_sub_comm, ← enu]; linarith only [v4', hX]
  -- `s`
  have e5 : σ * (a * i - val t) + val t * lam - nu = val t * lam + (σ * (a * i - val t) - nu) := by ring
  have b5 := abs_add_le (val t * lam) (σ * (a * i - val t) - nu)
  obtain ⟨f5, v5⟩ := S.sub f3 f4 v3 enu (by rw [e5]; linarith only [b5, btl, bnu, t1, hQ1])
  rw [e5] at v5
  -- `nl`
  obtain ⟨s, es⟩ : ∃ s, val (As - t * hi Bs 27 - (As - t * hi Bs 27 - t * (Bs - hi Bs 27))) * i = s :=
    ⟨_, rfl⟩
  rw [es] at v5
  have b6 : |s - val t * lam - (σ * (a * i - val t) - nu)| ≤
      1 / 9007199254740992 * (val t / 2 ^ 25 + a * i / 2 ^ 53) + 2 / 2 ^ 400 := by
    rw [show s - val t * lam - (σ * (a * i - val t) - nu) =
      s - (val t * lam + (σ * (a * i - val t) - nu)) by ring]
    linarith only [v5, b5, btl, bnu]
  have b7 := abs_le_of_sub b6
  obtain ⟨f7, v7⟩ := S.sub f5 f2 es v2 (by linarith only [b7, bnu, t1, hQ1])
  have hrn : val (As - t * hi Bs 27 - t * (Bs - hi Bs 27)) =
      Formats.BinaryInterchange.Model.roundAt fmt (val As - val t * val Bs) := by
    rw [sub_val f4, sub_exact f3 hg, mul_exact f1 (sB.mul_hi hk (by rw [hta]; exact t1)),
      mul_exact f2 (sB.mul_lo hk (by rw [hta]; exact t1)), sB.vl]
    congr 1; ring
  refine ⟨f7, v4, ?_, hge, hrn⟩
  show |val (As - t * hi Bs 27 - (As - t * hi Bs 27 - t * (Bs - hi Bs 27)) - t * (Bs - hi Bs 27)) * i -
    (σ * (a * i - val t) - val (As - t * hi Bs 27 - t * (Bs - hi Bs 27)) * i)| ≤ _
  rw [enu]
  have := abs_sub_le (val (As - t * hi Bs 27 - (As - t * hi Bs 27 - t * (Bs - hi Bs 27)) -
    t * (Bs - hi Bs 27)) * i) (s - val t * lam) (σ * (a * i - val t) - nu)
  linarith only [this, v7, b7, b6, bnu, tQ, hQ0]

set_option maxHeartbeats 1000000 in
/-- **The denominator** `D = 1 + t·Q`, over `b`. -/
theorem z2_den_n {t A B : Binary64} {i : ℝ} (S : Sc (val B) i) (hb0 : 1 / 2 ^ 600 ≤ val B)
    (ft : Fin64 t) (fA : Fin64 A) (fB : Fin64 B) (hab : val A ≤ val B) (hq : 1 / 2 ^ 60 ≤ val A * i)
    (t0 : 0 ≤ val t) (t1 : val t ≤ 1) (hk : IsMul (-24) (val t)) :
    Fin64 (z2Dh t A B false) ∧ Fin64 (z2Dl t A B false) ∧ val B ≤ val (z2Dh t A B false) ∧
      |val (z2Dh t A B false) * i - (1 + val t * (val A * i))| ≤
        151 / 100 / 9007199254740992 * |1 + val t * (val A * i)| + 2 / 2 ^ 400 ∧
      |val (z2Dl t A B false) * i - (1 + val t * (val A * i) - val (z2Dh t A B false) * i)| ≤
        1 / 2 ^ 76 := by
  have hi0 := S.i0
  have hib := S.ib
  have hQ0 : 0 < val A * i := lt_of_lt_of_le (by positivity) hq
  have ha : 0 < val A := pos_of_mul_pos_left hQ0 hi0.le
  have hQ1 : val A * i ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hab hi0.le; linarith only [this, hib]
  have hta : |val t| = val t := abs_of_nonneg t0
  have eB : val B * i = 1 := by rw [mul_comm, hib]
  obtain ⟨E, sA⟩ := sc_split S hb0 fA (by rw [abs_of_pos hQ0]; exact le_trans (by norm_num) hq)
    (by rw [abs_of_pos hQ0]; exact hQ1.trans (by norm_num))
  obtain ⟨e2, b2⟩ := sc_parts S sA
  rw [e2.symm, abs_of_pos hQ0] at b2
  have htQ0 : 0 ≤ val t * (val A * i) := mul_nonneg t0 hQ0.le
  have htQ1 : val t * (val A * i) ≤ 1 := by
    have := mul_le_mul t1 hQ1 hQ0.le (by norm_num); linarith only [this]
  have aD : |1 + val t * (val A * i)| = 1 + val t * (val A * i) := abs_of_pos (by linarith only [htQ0])
  -- `t·A`
  obtain ⟨f1, v1⟩ := S.mul ft fA rfl (by rw [abs_of_nonneg htQ0]; linarith only [htQ1])
  rw [abs_of_nonneg htQ0] at v1
  have m0 : 0 ≤ val (t * A) := by
    rw [mul_val f1]; exact rn_ge onGrid_zero (mul_nonneg t0 ha.le)
  have m1 : val (t * A) ≤ val B := by
    rw [mul_val f1]
    refine rn_le (onGrid_val fB) ?_
    have := mul_le_mul_of_nonneg_right t1 ha.le; linarith only [this, hab]
  obtain ⟨m, em⟩ : ∃ m, val (t * A) * i = m := ⟨_, rfl⟩
  rw [em] at v1
  have hm1 := abs_le.1 v1
  -- `dh`
  obtain ⟨f2, v2⟩ := S.add fB f1 eB em (by rw [abs_le]; constructor <;> linarith only [hm1.1, hm1.2, htQ0, htQ1])
  have hd1 : val B ≤ val (B + t * A) := by
    rw [add_val f2]; exact rn_ge (onGrid_val fB) (by linarith only [m0])
  have hd2 : val (B + t * A) ≤ 2 * val B := by
    rw [add_val f2]; exact rn_le (onGrid_two_mul (onGrid_val fB)) (by linarith only [m1])
  have ed : |val (B + t * A) * i - (1 + val t * (val A * i))| ≤
      151 / 100 / 9007199254740992 * |1 + val t * (val A * i)| + 2 / 2 ^ 400 := by
    have k := abs_sub_le (val (B + t * A) * i) (1 + m) (1 + val t * (val A * i))
    rw [show 1 + m - (1 + val t * (val A * i)) = m - val t * (val A * i) by ring] at k
    rw [abs_of_nonneg (by linarith only [hm1.1, htQ1, htQ0] : 0 ≤ 1 + m)] at v2
    rw [aD]
    linarith only [k, v2, v1, hm1.2, htQ1, htQ0]
  refine ⟨f2, ?_⟩
  unfold z2Dl z2Dh
  simp only [Bool.false_eq_true, ite_false]
  generalize B + t * A = dh at *
  -- `B - dh`, exact
  have hg : OnGrid (val B - val dh) := by
    have := sterbenz (onGrid_val f2) (onGrid_val fB) hd2 (by linarith only [hd1, S.b0])
    rw [← neg_sub, ← this]; exact onGrid_neg (onGrid_roundAt _)
  obtain ⟨d, edh⟩ : ∃ d, val dh * i = d := ⟨_, rfl⟩
  rw [edh] at ed ⊢
  have ed' := ed
  rw [aD] at ed'
  have hd3 := abs_le.1 ed'
  obtain ⟨f3, v3⟩ := S.sub_ex fB f2 eB edh (by
    rw [abs_le]; constructor <;> linarith only [hd3.1, hd3.2, htQ0, htQ1]) hg
  -- `t·Ah`, `t·Al`
  obtain ⟨mu, emu⟩ : ∃ mu, val (A - hi A 27) * i = mu := ⟨_, rfl⟩
  rw [emu] at b2 e2
  have eh : val (hi A 27) * i = val A * i - mu := by linarith only [e2]
  have btl : |val t * mu| ≤ 1 / 2 ^ 25 := by
    rw [abs_mul, hta]
    have := mul_le_mul t1 b2 (abs_nonneg _) (by norm_num); linarith only [this, hQ1]
  have btl' := abs_le.1 btl
  obtain ⟨f4, v4⟩ := S.mul_ex ft sA.fh eh (by
    rw [mul_sub, abs_le]; constructor <;> linarith only [btl'.1, btl'.2, htQ0, htQ1])
    (sA.mul_hi hk (by rw [hta]; exact t1))
  obtain ⟨f5, v5⟩ := S.mul_ex ft sA.fl emu (btl.trans (by norm_num)) (sA.mul_lo hk (by rw [hta]; exact t1))
  have e6 : 1 - d + val t * (val A * i - mu) = (1 + val t * (val A * i) - d) + -(val t * mu) := by ring
  have b6 := abs_add_le (1 + val t * (val A * i) - d) (-(val t * mu))
  rw [abs_neg, abs_sub_comm _ d] at b6
  obtain ⟨f6, v6⟩ := S.add f3 f4 v3 v4 (by rw [e6]; linarith only [b6, btl, ed', htQ1])
  rw [e6] at v6
  obtain ⟨q, eq⟩ : ∃ q, val (B - dh + t * hi A 27) * i = q := ⟨_, rfl⟩
  rw [eq] at v6
  have b7 : |q + val t * mu - (1 + val t * (val A * i) - d)| ≤ 1 / 2 ^ 77 := by
    rw [show q + val t * mu - (1 + val t * (val A * i) - d) =
      q - ((1 + val t * (val A * i) - d) + -(val t * mu)) by ring]
    linarith only [v6, b6, btl, ed', htQ1]
  have b8 := abs_le_of_sub b7
  rw [abs_sub_comm _ d] at b8
  obtain ⟨f8, v8⟩ := S.add f6 f5 eq v5 (by linarith only [b8, ed', htQ1])
  refine ⟨f8, hd1, ed, ?_⟩
  have := abs_sub_le (val (B - dh + t * hi A 27 + t * (A - hi A 27)) * i) (q + val t * mu)
    (1 + val t * (val A * i) - d)
  linarith only [this, v8, b7, b8, ed', htQ1]

/-- `z2Dh` at `t = 0`. -/
theorem z2_dh_zero (fm : Bool) {t A B : Binary64} (ft : Fin64 t) (fA : Fin64 A) (fB : Fin64 B)
    (h : val t = 0) (hB : |val B| ≤ 2 ^ 1000) : val (z2Dh t A B fm) = val B := by
  have e0 : val t * val A = 0 := by rw [h, zero_mul]
  cases fm
  · obtain ⟨f1, -⟩ := w_mul ft fA (by rw [e0, abs_zero]; positivity)
    have v1 := mul_exact f1 (by rw [e0]; exact onGrid_zero)
    have e1 : val B + val (t * A) = val B := by rw [v1, e0, add_zero]
    obtain ⟨f2, -⟩ := w_add fB f1 (by rw [e1]; exact hB)
    show val (B + t * A) = _
    rw [add_val f2, e1]; exact roundAt_of_onGrid (onGrid_val fB)
  · have e1 : val t * val A + val B = val B := by rw [e0, zero_add]
    obtain ⟨f2, -⟩ := w_fma ft fA fB (by rw [e1]; exact hB)
    show val (ExecFloat.Binary.fma t A B) = _
    rw [fma_val f2, e1]; exact roundAt_of_onGrid (onGrid_val fB)

/-- **The head of a numerator** `a - t·b` alone, with FMA and without: `RN(a - t·b)`, and zero or not
small, for any table point within `0.28·a/b` of the quotient. -/
theorem z2_nh_row (fm : Bool) {t A B : Binary64} {i : ℝ} (S : Sc (val B) i) (hb0 : 1 / 2 ^ 600 ≤ val B)
    (ft : Fin64 t) (fA : Fin64 A) (fB : Fin64 B) (hab : val A ≤ val B) (hq : 1 / 2 ^ 60 ≤ val A * i)
    (hk : IsMul (-24) (val t)) (t0 : 0 ≤ val t) (t1 : val t ≤ 1)
    (ht : val t = 0 ∨ |val A - val t * val B| ≤ 0.28 * val A) :
    Fin64 (z2Nh t A B fm) ∧ val (z2Nh t A B fm) =
        Formats.BinaryInterchange.Model.roundAt fmt (val A - val t * val B) ∧
      (val A - val t * val B = 0 ∨ 1 / 2 ^ 115 ≤ |(val A - val t * val B) * i|) := by
  have hi0 := S.i0
  have hib := S.ib
  have hQ0 : 0 < val A * i := lt_of_lt_of_le (by positivity) hq
  have ha : 0 < val A := pos_of_mul_pos_left hQ0 hi0.le
  have hQ1 : val A * i ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hab hi0.le; linarith only [this, hib]
  have hta : |val t| = val t := abs_of_nonneg t0
  have eB : val B * i = 1 := by rw [mul_comm, hib]
  have hb1000 : (2 : ℝ) ^ 600 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hn : |val A - val t * val B| ≤ val B := by
    rcases ht with h | h
    · rw [h, zero_mul, sub_zero, abs_of_pos ha]; exact hab
    · linarith only [h, hab, ha]
  obtain ⟨E, sB⟩ := sc_split S hb0 fB (by rw [eB]; norm_num) (by rw [eB]; norm_num)
  obtain ⟨F, sA⟩ := sc_split S hb0 fA (by rw [abs_of_pos hQ0]; exact le_trans (by norm_num) hq)
    (by rw [abs_of_pos hQ0]; exact hQ1.trans (by norm_num))
  have hge : val A - val t * val B = 0 ∨ 1 / 2 ^ 115 ≤ |(val A - val t * val B) * i| := by
    have mA : IsMul (F - 52) (val A) := exists_int_of_le (onGrid_val fA) F sA.lo
    have mB : IsMul (E - 52) (val B) := exists_int_of_le (onGrid_val fB) E sB.lo
    refine num_ge S mA (hk.mul mB) ?_ ?_
    · have h1 := sA.hi
      have h2 := of_sc S (hq.trans (le_abs_self _))
      rw [show F - 52 + 115 = (F + 1) + 62 by ring, zpow_add₀ (by norm_num),
        show (2 : ℝ) ^ (62 : ℤ) = 2 ^ 62 by norm_cast]
      linarith only [h1, h2, S.b0]
    · have h1 := sB.hi
      rw [abs_of_pos S.b0] at h1
      exact h1.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  suffices H : Fin64 (z2Nh t A B fm) ∧ val (z2Nh t A B fm) =
      Formats.BinaryInterchange.Model.roundAt fmt (val A - val t * val B) from ⟨H.1, H.2, hge⟩
  cases fm
  swap
  · have e : val (-t) * val B + val A = val A - val t * val B := by rw [val_neg ft]; ring
    obtain ⟨f, -⟩ := w_fma (neg_fin ft) fB fA (by rw [e]; exact hn.trans (S.b1.trans hb1000))
    exact ⟨f, by rw [← e]; exact fma_val f⟩
  have tb : val t * val B ≤ val B := by
    have := mul_le_mul_of_nonneg_right t1 S.b0.le; linarith only [this]
  have bl := sB.bl
  have bh := sB.bh
  rw [abs_of_pos S.b0] at bl bh
  -- `t·Bh`, `t·Bl`, exact
  obtain ⟨f1, v1⟩ := w_mul_exact ft sB.fh (by
    rw [abs_mul, hta]
    have := mul_le_mul t1 bh (abs_nonneg _) (by norm_num)
    exact this.trans (by rw [one_mul]; exact S.b1.trans hb1000)) (sB.mul_hi hk (by rw [hta]; exact t1))
  obtain ⟨f2, v2⟩ := w_mul_exact ft sB.fl (by
    rw [abs_mul, hta, sB.vl]
    have := mul_le_mul t1 bl (abs_nonneg _) (by norm_num)
    refine this.trans (le_trans ?_ (S.b1.trans hb1000)); linarith only [S.b0])
    (sB.mul_lo hk (by rw [hta]; exact t1))
  have ds : |val t * (val B - val (hi B 27))| ≤ val t * val B / 2 ^ 25 := by
    rw [abs_mul, hta]
    have := mul_le_mul_of_nonneg_left bl t0; linarith only [this]
  -- `A - t·Bh`, exact
  have k' : val t = 0 ∨ |val (t * hi B 27) - val A| ≤ |val A| / 2 := by
    refine ht.imp id fun h => ?_
    have h1 := abs_le.1 h
    rw [v1, abs_of_pos ha, show val t * val (hi B 27) - val A =
      -(val A - val t * val B) + -(val t * (val B - val (hi B 27))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg]
    linarith only [h, h1.1, ds, ha]
  have hg : OnGrid (val A - val (t * hi B 27)) := by
    rcases k' with h | h
    · rw [v1, h, zero_mul, sub_zero]; exact onGrid_val fA
    · rw [← neg_sub]; exact onGrid_neg (zt_sterb (onGrid_val fA) (onGrid_val f1) h)
  have e3 : val A - val (t * hi B 27) - val (t * (B - hi B 27)) = val A - val t * val B := by
    rw [v1, v2, sB.vl]; ring
  obtain ⟨f3, v3⟩ := w_sub_exact fA f1 (by
    have h1 := abs_add_le (val A - val t * val B) (val t * (val B - val (hi B 27)))
    rw [v1, show val A - val t * val (hi B 27) =
      (val A - val t * val B) + val t * (val B - val (hi B 27)) by ring]
    have h2 : (2 : ℝ) * 2 ^ 600 ≤ 2 ^ 1000 := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, hn, ds, tb, S.b0, S.b1]) hg
  obtain ⟨f4, -⟩ := w_sub f3 f2 (by rw [v3, e3]; exact hn.trans (S.b1.trans hb1000))
  refine ⟨f4, ?_⟩
  show val (A - t * hi B 27 - t * (B - hi B 27)) = _
  rw [sub_val f4, v3, e3]

/-- Zero is split into zeros. -/
private theorem hi_zero {z : Binary64} (fz : Fin64 z) (h : val z = 0) :
    Fin64 (hi z 27) ∧ val (hi z 27) = 0 ∧ Fin64 (z - hi z 27) ∧ val (z - hi z 27) = 0 := by
  obtain ⟨f, -, -, -, h1⟩ := Mathri.NoFma.hi_spec fz (.inl h) 27 ⟨by norm_num, by norm_num⟩
  have h2 : val (hi z 27) = 0 := abs_nonpos_iff.1 (by rwa [h, abs_zero] at h1)
  have h3 : val z - val (hi z 27) = 0 := by rw [h, h2, sub_zero]
  have f' : Fin64 (z - hi z 27) := sub_fin fz f (by rw [h3, abs_zero]; positivity)
  exact ⟨f, h2, f', by rw [sub_exact f' (by rw [h3]; exact onGrid_zero), h3]⟩

set_option maxHeartbeats 1000000 in
/-- **The remainder** `n - z·d` of a quotient `z` near `n/d`, over `b`. -/
theorem z2_rem_n {z n d : Binary64} {b i N D : ℝ} (S : Sc b i) (hb0 : 1 / 2 ^ 600 ≤ b)
    (fz : Fin64 z) (fn : Fin64 n) (fd : Fin64 d) (en : val n * i = N) (ed : val d * i = D)
    (hD1 : 1 ≤ |D|) (hD2 : |D| ≤ 3) (hN : |N| ≤ 2) (hz : N = 0 → val z = 0)
    (hN0 : N = 0 ∨ 1 / 2 ^ 120 ≤ |N|)
    (ez : |val z - N / D| ≤ 3 / 9007199254740992 * |N / D| + 1 / 2 ^ 398) :
    Fin64 (z2Rem z n d) ∧ |val (z2Rem z n d) * i - (N - val z * D)| ≤ |N| / 2 ^ 74 + 1 / 2 ^ 396 := by
  have hD0 : 0 < |D| := by linarith only [hD1]
  have hDn : D ≠ 0 := abs_pos.1 hD0
  obtain ⟨E, sd⟩ := sc_split S hb0 fd (by rw [ed]; exact le_trans (by norm_num) hD1)
    (by rw [ed]; exact hD2.trans (by norm_num))
  obtain ⟨e2, b2⟩ := sc_parts S sd
  obtain ⟨ep, eep⟩ : ∃ ep, val (d - hi d 27) * i = ep := ⟨_, rfl⟩
  rw [eep, ed] at e2
  rw [ed, ← e2] at b2
  have eh : val (hi d 27) * i = D - ep := by linarith only [e2]
  unfold z2Rem
  rcases hN0 with h0 | hN0
  · -- everything is zero
    have hz0 := hz h0
    obtain ⟨g1, v1, g2, v2⟩ := hi_zero fz hz0
    have k : ∀ {x y : Binary64} {Y : ℝ}, Fin64 x → Fin64 y → val y * i = Y → val x = 0 →
        Fin64 (x * y) ∧ val (x * y) * i = 0 := fun {x y Y} fx fy ey h => by
      obtain ⟨f, v⟩ := S.mul_ex fx fy ey (by rw [h, zero_mul, abs_zero]; positivity)
        (by rw [h, zero_mul]; exact onGrid_zero)
      exact ⟨f, by rw [v, h, zero_mul]⟩
    have k' : ∀ {x y : Binary64}, Fin64 x → Fin64 y → val x * i = 0 → val y * i = 0 →
        Fin64 (x - y) ∧ val (x - y) * i = 0 := fun {x y} fx fy ex ey => by
      have h1 := (mul_eq_zero.1 ex).resolve_right S.i0.ne'
      have h2 := (mul_eq_zero.1 ey).resolve_right S.i0.ne'
      obtain ⟨f, v⟩ := S.sub_ex fx fy ex ey (by rw [sub_zero, abs_zero]; positivity)
        (by rw [h1, h2, sub_zero]; exact onGrid_zero)
      exact ⟨f, by rw [v, sub_zero]⟩
    obtain ⟨p1, w1⟩ := k g1 sd.fh rfl v1
    obtain ⟨p2, w2⟩ := k g1 sd.fl rfl v1
    obtain ⟨p3, w3⟩ := k g2 fd rfl v2
    obtain ⟨q1, u1⟩ := k' fn p1 (by rw [en, h0]) w1
    obtain ⟨q2, u2⟩ := k' q1 p2 u1 w2
    obtain ⟨q3, u3⟩ := k' q2 p3 u2 w3
    refine ⟨q3, ?_⟩
    rw [u3, h0, hz0, zero_mul, sub_zero, sub_zero, abs_zero, zero_div, zero_add]; positivity
  have hNp : 0 < |N| := lt_of_lt_of_le (by positivity) hN0
  -- `z·D` near `N`
  have hzD : |N - val z * D| ≤ |N| * (302 / 100 / 2 ^ 53) := by
    have e : N - val z * D = -((val z - N / D) * D) := by field_simp; ring
    have hq : |N / D| * |D| = |N| := by rw [abs_div]; field_simp
    rw [e, abs_neg, abs_mul]
    have k := mul_le_mul_of_nonneg_right ez hD0.le
    linarith only [k, hq, hD2, hN0]
  have hZ : |val z| * |D| ≤ |N| * (101 / 100) := by
    have := abs_sub N (N - val z * D)
    rw [sub_sub_cancel, abs_mul] at this
    linarith only [this, hzD, hNp]
  have hZ' : |N| * (99 / 100) ≤ |val z| * |D| := by
    have := abs_add_le (val z * D) (N - val z * D)
    rw [add_sub_cancel, abs_mul] at this
    linarith only [this, hzD, hNp]
  have za := abs_nonneg (val z)
  have hz3 : |val z| ≤ 3 := by
    have := mul_le_mul_of_nonneg_left hD1 za; linarith only [this, hZ, hN]
  have hzl : 1 / 2 ^ 122 ≤ |val z| := by
    have := mul_le_mul_of_nonneg_left hD2 za; linarith only [this, hZ', hN0]
  obtain ⟨F, sz⟩ := split27 fz (by
      rw [p900]
      exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hzl)
    (hz3.trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2 ≤ 1000))))
  obtain ⟨ze, eze⟩ : ∃ ze, val (z - hi z 27) = ze := ⟨_, rfl⟩
  have ezh : val (hi z 27) = val z - ze := by rw [← eze, sz.vl]; ring
  have bze : |ze| ≤ 1 / 2 ^ 25 * |val z| := by rw [← eze, sz.vl]; exact sz.bl
  have hEF : -1000 ≤ F + E := by
    have k1 : (2 : ℝ) ^ (-123 : ℤ) < 2 ^ (F + 1) := lt_of_lt_of_le (by norm_num) (hzl.trans sz.hi.le)
    have k2 : (2 : ℝ) ^ (-601 : ℤ) < 2 ^ (E + 1) := by
      refine lt_of_lt_of_le ?_ ((of_sc S (show (1 : ℝ) ≤ |val d * i| by rw [ed]; exact hD1)).trans sd.hi.le)
      rw [one_mul]
      refine lt_of_lt_of_le ?_ hb0
      rw [← p600]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 k1
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 k2
    omega
  -- the partial products
  have b12 : |(val z - ze) * ep| ≤ |N| * (102 / 100 / 2 ^ 25) := by
    have k0 := sz.bh
    rw [ezh] at k0
    rw [abs_mul]
    have := mul_le_mul k0 b2 (abs_nonneg _) za
    linarith only [this, hZ, hNp]
  have b13 : |ze * D| ≤ |N| * (102 / 100 / 2 ^ 25) := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right bze hD0.le
    linarith only [this, hZ, hNp]
  have e4 : N - (val z - ze) * (D - ep) = (N - val z * D) + (val z - ze) * ep + ze * D := by ring
  have b4 := abs_add_three (N - val z * D) ((val z - ze) * ep) (ze * D)
  obtain ⟨p1, w1⟩ := S.mul_ex sz.fh sd.fh eh (by
    rw [ezh]
    have := abs_sub N (N - (val z - ze) * (D - ep))
    rw [sub_sub_cancel, e4] at this
    linarith only [this, b4, b12, b13, hzD, hN]) (sz.mul_hh sd hEF)
  rw [ezh] at w1
  obtain ⟨p2, w2⟩ := S.mul sz.fh sd.fl eep (by rw [ezh]; linarith only [b12, hN])
  rw [ezh] at w2
  obtain ⟨p3, w3⟩ := S.mul sz.fl fd ed (by rw [eze]; linarith only [b13, hN])
  rw [eze] at w3
  have hg : OnGrid (val n - val (hi z 27 * hi d 27)) := by
    have k' : |val (hi z 27 * hi d 27) - val n| ≤ |val n| / 2 := by
      refine le_of_mul_le_mul_right ?_ S.i0
      have k1 : |val (hi z 27 * hi d 27) - val n| * i = |N - (val z - ze) * (D - ep)| := by
        rw [abs_sub_comm, ← w1, ← en, ← sub_mul, abs_mul, abs_of_pos S.i0]
      have k2 : |val n| / 2 * i = |N| / 2 := by rw [← en, abs_mul, abs_of_pos S.i0]; ring
      rw [k1, k2, e4]; linarith only [b4, b12, b13, hzD, hNp]
    rw [← neg_sub]; exact onGrid_neg (zt_sterb (onGrid_val fn) (onGrid_val p1) k')
  obtain ⟨q1, u1⟩ := S.sub_ex fn p1 en w1 (by rw [e4]; linarith only [b4, b12, b13, hzD, hN]) hg
  rw [e4] at u1
  generalize hi z 27 * hi d 27 = P1 at *
  generalize hi z 27 * (d - hi d 27) = P2 at *
  generalize (z - hi z 27) * d = P3 at *
  obtain ⟨x2, ex2⟩ : ∃ x, val P2 * i = x := ⟨_, rfl⟩
  obtain ⟨x3, ex3⟩ : ∃ x, val P3 * i = x := ⟨_, rfl⟩
  rw [ex2] at w2; rw [ex3] at w3
  set ρ := N - val z * D
  have e5 : ρ + (val z - ze) * ep + ze * D - x2 = ρ + ze * D + -(x2 - (val z - ze) * ep) := by ring
  have b5 := abs_add_three ρ (ze * D) (-(x2 - (val z - ze) * ep))
  rw [abs_neg] at b5
  obtain ⟨q2, u2⟩ := S.sub q1 p2 u1 ex2 (by rw [e5]; linarith only [b5, b12, b13, hzD, w2, hN])
  rw [e5] at u2
  obtain ⟨y, ey⟩ : ∃ y, val (n - P1 - P2) * i = y := ⟨_, rfl⟩
  rw [ey] at u2
  have b6 : |y - x3 - ρ| ≤ |N| * (32 / 10 / 2 ^ 78) + 4 / 2 ^ 400 := by
    rw [show y - x3 - ρ = (y - (ρ + ze * D + -(x2 - (val z - ze) * ep))) -
      (x2 - (val z - ze) * ep) + -(x3 - ze * D) by ring]
    have k1 := abs_add_le ((y - (ρ + ze * D + -(x2 - (val z - ze) * ep))) - (x2 - (val z - ze) * ep))
      (-(x3 - ze * D))
    have k2 := abs_sub (y - (ρ + ze * D + -(x2 - (val z - ze) * ep))) (x2 - (val z - ze) * ep)
    rw [abs_neg] at k1
    linarith only [k1, k2, u2, w2, w3, b5, b12, b13, hzD, hNp]
  have b7 := abs_le_of_sub b6
  obtain ⟨q3, u3⟩ := S.sub q2 p3 ey ex3 (by linarith only [b7, hzD, hN])
  refine ⟨q3, ?_⟩
  have := abs_sub_le (val (n - P1 - P2 - P3) * i) (y - x3) ρ
  linarith only [this, u3, b6, b7, hzD, hNp]

end Mathri.Atan2
