/-
The kernel of the two-stage binary64 `atan2` (`Mathri.Atan2.atan2ZK`) as a binary64 program: the
polynomial (`z2_poly`), the constant angles (`Mathri.Atan2.z2_front`), the reduction
(`Mathri.Atan2.z2_red`), the exact Fast2Sum (`Mathri.Atan2.z2_f2s`) and the sum
(`Mathri.Atan2.kq_sum`): `s + L` is within `1.9·2^-64·|f|` of the result `f` (`atan2ZK_spec`).
-/
module

public import Mathri.Atan2.F64.CR.ZKFn
public import Mathri.Atan2.F64.CR.ZPre
public import Mathri.Atan2.F64.CR.ZFront
import Mathri.Atan2.F64.CR.ZKerR
import Mathri.Atan.F64.CR.ZKerR
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 Mathri.Atan FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A coefficient word: `κ·c` rounded. -/
def Z2Cf (κ : ℝ) (w : ℕ) (c : ℝ) : Prop := Fin64 (d64 w) ∧ |val (d64 w) - κ * c| ≤ 1 / 2 ^ 55

/-- The coefficients of the first stage, over `1/κ`. -/
structure Z2Coef (W : A64CRWords) (κ : ℝ) : Prop where
  c3 : Z2Cf κ W.wC3 (-1 / 3)
  c5 : Z2Cf κ W.wC5 (1 / 5)
  c7 : Z2Cf κ W.wC7 (-1 / 7)
  c9 : Z2Cf κ W.wC9 (1 / 9)

/-- The polynomial on `S = RN(z·z)`, times `T = RN(z·S)`. -/
theorem z2_poly {W : A64CRWords} {κ : ℝ} (hI : Z2Coef W κ) (hκ0 : 3 / 10 ≤ κ) (hκ1 : κ ≤ 1)
    {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1 / 127) :
    Fin64 (a64ZP W (z * z)) ∧ Fin64 (z * (z * z)) ∧ |val (a64ZP W (z * z))| ≤ 64 ∧
      |val (z * (z * z))| ≤ 4 ∧
      |val (z * (z * z)) * val (a64ZP W (z * z)) - κ * (Real.arctan (val z) - val z)| ≤
        |val z| * (val z * val z) / 2 ^ 52 + 1 / 2 ^ 190 ∧
      |val (z * (z * z)) * val (a64ZP W (z * z))| ≤
        |val z| * (val z * val z) * (3335 / 10000) + 1 / 2 ^ 190 := by
  obtain ⟨⟨f3, h3⟩, ⟨f5, h5⟩, ⟨f7, h7⟩, ⟨f9, h9⟩⟩ := hI
  have hκ : 0 ≤ κ := by linarith only [hκ0]
  have c1 : ∀ {v d : ℝ}, |v - κ * d| ≤ 1 / 2 ^ 55 → |d| ≤ 1 / 3 → |v| ≤ 1 := fun h h' => by
    have k1 := abs_le_of_sub h
    have k2 := pm (abs_of_nonneg hκ).le h'
    linarith only [k1, k2, hκ1]
  have b3 := c1 h3 (by norm_num); have b5 := c1 h5 (by norm_num)
  have b7 := c1 h7 (by norm_num); have b9 := c1 h9 (by norm_num)
  obtain ⟨fS, eS, bS⟩ := rn_mul fz fz hz hz (by norm_num)
  obtain ⟨fT, eT, bT⟩ := rn_mul fz fS hz bS (by norm_num)
  obtain ⟨fS2, eS2, bS2⟩ := rn_mul fS fS bS bS (by norm_num)
  obtain ⟨f97, e97, b97⟩ := rn_fma fS f9 f7 bS b9 b7 (by norm_num)
  obtain ⟨f53, e53, b53⟩ := rn_fma fS f5 f3 bS b5 b3 (by norm_num)
  obtain ⟨fP, eP, bP⟩ := rn_fma fS2 f97 f53 bS2 b97 b53 (by norm_num)
  obtain ⟨hc, hcb⟩ := kz_polyS hκ hκ1 hz h3 h5 h7 h9 eS eT eS2 e97 e53 eP
  exact ⟨fP, fT, bP.trans (by norm_num), bT.trans (by norm_num), hc, hcb⟩

/-- What a kernel is given: the row, the constant and the operands of `f = Cs + σ·κ·arctan Q`. -/
structure Z2Arg (κ σ Cs f : ℝ) (t h l c cl as bs a b : Binary64) : Prop where
  hσ : σ = 1 ∨ σ = -1
  ft : Fin64 t
  fh : Fin64 h
  fl : Fin64 l
  fas : Fin64 as
  fbs : Fin64 bs
  fa : Fin64 a
  fb : Fin64 b
  va : val as = σ * val a
  vb : val bs = σ * val b
  a0 : 0 < val a
  ab : val a ≤ val b
  b0 : 1 / 2 ^ 600 ≤ val b
  b1 : val b ≤ 2 ^ 600
  q0 : 1 / 2 ^ 60 ≤ val a / val b
  at_ : Z2At κ σ (val a / val b) (val t) (val h) (val l)
  hC : Z2C κ c cl Cs
  hf : f = Cs + σ * (κ * Real.arctan (val a / val b))
  hAF : κ * Real.arctan (val a / val b) ≤ |f|
  hCF : Cs = 0 ∨ 3 / 4 * κ ≤ |f|
  hF1 : |f| ≤ 4

/-- The reduction in a kernel: `zh` and `R·res`, against `H`. -/
theorem z2Arg_red {κ σ Cs f : ℝ} {t h l c cl as bs a b : Binary64}
    (hA : Z2Arg κ σ Cs f t h l c cl as bs a b) {zh R r : Binary64}
    (hz : zh = z2Nh t as bs / z2Dh t a b) (hR : R = d64 wOne64 / z2Dh t a b)
    (hr : r = z2Res zh (z2Nh t as bs) (z2Nl t as bs) (z2Dh t a b) (z2Dl t a b)) :
    Fin64 zh ∧ Fin64 R ∧ Fin64 r ∧ |val R| ≤ 2 ^ 602 ∧ |val r| ≤ 2 ^ 610 ∧
      |val zh - σ * (val a / val b - val t) / (1 + val t * (val a / val b))| ≤
        |σ * (val a / val b - val t) / (1 + val t * (val a / val b))| / 2 ^ 51 + 1 / 2 ^ 390 ∧
      |val zh + val R * val r - σ * (val a / val b - val t) / (1 + val t * (val a / val b))| ≤
        |σ * (val a / val b - val t) / (1 + val t * (val a / val b))| / 2 ^ 97 +
          val a / val b / 2 ^ 102 + 1 / 2 ^ 379 :=
  z2_red hA.ft hA.fas hA.fbs hA.fa hA.fb hA.va hA.vb
    (by rcases hA.hσ with h | h <;> rw [h] <;> norm_num) hA.a0 hA.ab hA.b0 hA.b1
    (by
      rcases hA.at_ with ⟨h, -⟩ | ⟨h0, h1, h2, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨h0, h1, h2⟩) hz hR hr

/-- An `fma` whose product is small, on wide factors. -/
theorem z2_fma_wide {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ 60) : Fin64 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
        1 / 9007199254740992 * |val a * val b + val c| + 1 / 2 ^ 200 := by
  have f := fma_fin fa fb fc (h.trans (le_trans (by norm_num) two64_le))
  exact ⟨f, weaken_η (by rw [fma_val f]; exact roundAt_err _)⟩

set_option maxHeartbeats 1000000 in
/-- **The first stage of `atan2`.** -/
theorem atan2ZK_spec {W : A64CRWords} (hI : Z2Coef W 1) {σ Cs f : ℝ}
    {t h l c cl as bs a b : Binary64} (hA : Z2Arg 1 σ Cs f t h l c cl as bs a b) :
    ZNear (19 / 10 / 2 ^ 64) (atan2ZK W t h l c cl as bs a b).1 (atan2ZK W t h l c cl as bs a b).2 f := by
  have hq1 : val a / val b ≤ 1 := by
    rw [div_le_one (lt_of_lt_of_le hA.a0 hA.ab)]; exact hA.ab
  obtain ⟨gzh, gR, gr, aR, ar, hz, hzz⟩ := z2Arg_red hA rfl rfl rfl
  obtain ⟨hf, hH, hHF, hθ0, hθ1, hθF, hT, hl, hF0, hQF, hh⟩ :=
    z2_pre (by norm_num) hA.hσ hA.q0 hq1 hA.at_ hA.hf hA.hAF
  have hF0' : 1 / 2 ^ 100 ≤ |f| := le_trans (by norm_num) hF0
  have hG : |σ * (1 * Real.arctan (val t))| = 1 * Real.arctan (val t) := by
    rw [abs_mul, show |σ| = 1 by rcases hA.hσ with h | h <;> rw [h] <;> norm_num, one_mul, one_mul,
      abs_of_nonneg hθ0]
  obtain ⟨ffh, ffl, efl, bfl, bfh, hfh⟩ := z2_front (by norm_num) le_rfl hA.hC hA.fh hA.fl hθ0 hθ1 hG
    hT hl hF0' hθF hA.hCF
  unfold atan2ZK
  dsimp only
  generalize z2Res (z2Nh t as bs / z2Dh t a b) (z2Nh t as bs) (z2Nl t as bs) (z2Dh t a b)
    (z2Dl t a b) = r at *
  generalize z2Nh t as bs / z2Dh t a b = zh at *
  generalize d64 wOne64 / z2Dh t a b = R at *
  generalize (cl + l) + ((c - (c + h)) + h) = fl at *
  generalize σ * (val a / val b - val t) / (1 + val t * (val a / val b)) = H at *
  have hF1 := hA.hF1
  have hQ0 := hA.q0
  generalize val a / val b = Q at *
  rw [one_mul] at hHF
  have hHa := abs_nonneg H
  have hzb := abs_le_of_sub hz
  have hz1 : |val zh| ≤ 1 / 127 := by linarith only [hzb, hH]
  have hzF : |val zh| ≤ 102 / 100 * |f| := by linarith only [hzb, hHF, hF0]
  -- Fast2Sum of `fh` and `zh`
  have hord : val (c + h) = 0 ∨ (1 / 2 ^ 100 ≤ |val (c + h)| ∧ |val zh| ≤ |val (c + h)|) := by
    rcases hfh with ⟨-, h1⟩ | h1
    · rw [h1]
      rcases hh with ⟨-, h2⟩ | ⟨h2, h3⟩
      · exact Or.inl h2
      · exact Or.inr ⟨le_trans (by norm_num) h2, by linarith only [hzb, h2, h3]⟩
    · exact Or.inr ⟨le_trans (by norm_num) h1, by linarith only [hz1, h1]⟩
  obtain ⟨fs, fe, hse, he, hz0⟩ := z2_f2s ffh gzh (by linarith only [bfh]) (by linarith only [hz1]) hord
  -- the bound of `e`
  have bfF : |val (c + h)| ≤ 10 * |f| := by
    have k1 : |Real.arctan H| ≤ |H| := Mathri.Real.abs_arctan_le H
    have e : val (c + h) = f + -(1 * Real.arctan H) + -val fl +
        (val fl - (Cs + σ * (1 * Real.arctan (val t)) - val (c + h))) := by
      linear_combination -hf
    have k2 := abs_add4 f (-(1 * Real.arctan H)) (-val fl)
      (val fl - (Cs + σ * (1 * Real.arctan (val t)) - val (c + h)))
    rw [← e, abs_neg, abs_neg, one_mul] at k2
    linarith only [k2, k1, hHF, bfl, efl, hF0]
  have he' : |val ((c + h) - ((c + h) + zh) + zh)| ≤ |f| / 2 ^ 40 := by
    have := abs_add_le (val (c + h)) (val zh); linarith only [this, he, bfF, hzF, hF0]
  -- the small terms
  have hRr : |val R * val r| ≤ |f| / 2 ^ 48 := by
    rw [show val R * val r = (val zh + val R * val r - H) - (val zh - H) by ring]
    have := abs_sub (val zh + val R * val r - H) (val zh - H)
    linarith only [this, hzz, hz, hHF, hQF, hF0]
  have hx1 := abs_add_le (val R * val r) (val fl)
  obtain ⟨fx, ex⟩ := z2_fma_wide gR gr ffl (by linarith only [hx1, hRr, bfl, hF1])
  have hxb := abs_le_of_sub ex
  have hxs : |val (ExecFloat.Binary.fma R r fl)| ≤ |f| / 2 ^ 40 := by
    linarith only [hxb, hx1, hRr, bfl, hF0]
  have hx : |val (ExecFloat.Binary.fma R r fl) -
      (Cs + σ * (1 * Real.arctan (val t)) - val (c + h) + 1 * H - val zh)| ≤ |f| / 2 ^ 80 := by
    rw [show val (ExecFloat.Binary.fma R r fl) -
        (Cs + σ * (1 * Real.arctan (val t)) - val (c + h) + 1 * H - val zh) =
      (val (ExecFloat.Binary.fma R r fl) - (val R * val r + val fl)) +
        (val fl - (Cs + σ * (1 * Real.arctan (val t)) - val (c + h))) +
        (val zh + val R * val r - H) by ring]
    have k := abs_add_three (val (ExecFloat.Binary.fma R r fl) - (val R * val r + val fl))
      (val fl - (Cs + σ * (1 * Real.arctan (val t)) - val (c + h))) (val zh + val R * val r - H)
    linarith only [k, ex, hx1, hRr, bfl, efl, hzz, hHF, hQF, hF0]
  generalize ExecFloat.Binary.fma R r fl = x1 at *
  -- the polynomial and the sum
  obtain ⟨fP, fT, bP, bT, hc, hcb⟩ := z2_poly hI (by norm_num) le_rfl gzh hz1
  generalize a64ZP W (zh * zh) = P at fP bP hc hcb ⊢
  generalize zh * (zh * zh) = T at fT bT hc hcb ⊢
  obtain ⟨fr2, e2, br2⟩ := rn_fma fT fP fx bT bP (show |val x1| ≤ 1 by linarith only [hxs, hF1])
    (by norm_num)
  obtain ⟨fL, e3, -⟩ := rn_add fr2 fe br2 (show _ ≤ (1 : ℝ) by linarith only [he', hF1]) (by norm_num)
  obtain ⟨hE, hL⟩ := kq_sum (κ := 1) (by norm_num) le_rfl hF0' (by rw [one_mul]; exact hHF) hH hz hc hcb
    hse he' hx hxs e2 e3
  rw [← hf] at hE
  exact ⟨fs, fL, hE, hL, le_trans (by norm_num) hF0, hF1.trans (by norm_num)⟩

end Mathri.Atan2
