/-
The FMA-free kernel of the binary64 `asinpi_p0` and `acospi_p0` (`Mathri.Atanpi.akN`) and its square root
(`rkMlN`) as binary64 programs: `rkM a + rkMlN a` is within `2^-73` of `√(2·(1 - a))`, relative (`sqOK_nofma`),
and the kernel keeps the promise `ArcKerOKv` (`akN_ok`), for a polynomial that `ArcNOK` describes, which the
generated `Mathri.Atanpi.F64.P0.NoFma.AsinPoly.pe` satisfies (`p0n_gok`).
-/
module

public import Mathri.Atanpi.F64.ArcSpec
public import Mathri.Atanpi.F64.P0.NoFma.ArcFn
public import Mathri.Atanpi.F64.P0.NoFma.AsinPoly
import Mathri.Atan.F64.CR.RowKerF
import Mathri.Atan.F64.CR.RowRed
import Mathri.Atan.F64.P0.SqApprox
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atanpi.F64.ArcPoly
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.MulReal
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Split

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The leading bits -/

private theorem mask27 (x : BitVec 64) : x &&& 0xfffffffff8000000#64 = (x >>> 27) <<< 27 := by
  rw [show (0xfffffffff8000000#64 : BitVec 64) = BitVec.allOnes 64 <<< 27 by decide]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight, BitVec.getElem_allOnes]
  by_cases h : i < 27
  · simp only [h, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
  · simp only [h, decide_false, Bool.not_false, Bool.true_and, Bool.and_true, show 27 + (i - 27) = i by omega]
    exact (BitVec.getLsbD_eq_getElem hi).symm

private theorem hi26_eq (m : Binary64) : hi26 m = NoFma.hi m 27 := by
  unfold hi26 NoFma.hi NoFma.hiWord
  rw [mask27]

/-- `hi26 m` for an `m` that is not tiny. -/
theorem hi26_spec {m : Binary64} (fm : Fin64 m) (h0 : 1 / 2 ^ 60 ≤ |val m|) :
    Fin64 (hi26 m) ∧ (∃ M e : ℤ, val (hi26 m) = M * 2 ^ e ∧ |M| < 2 ^ 26) ∧
      OnGrid (val m - val (hi26 m)) ∧ |val m - val (hi26 m)| ≤ 1 / 2 ^ 25 * |val m| ∧
      |val (hi26 m)| ≤ |val m| ∧ 1 / 2 ^ 61 ≤ |val (hi26 m)| := by
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val m| := by
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)).trans ?_
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact h0
  obtain ⟨f, ⟨M, e, h1, h2, -⟩, g, hl, hb⟩ := NoFma.hi_spec fm (Or.inr hn) 27 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hl
  rw [hi26_eq]
  refine ⟨f, ⟨M, e, h1, by simpa using h2⟩, g, hl, hb, ?_⟩
  have := abs_add_le (val (NoFma.hi m 27)) (val m - val (NoFma.hi m 27))
  rw [add_sub_cancel] at this
  linarith only [this, hl, h0]

/-! ## The square root -/

/-- **The correction**, on real numbers: `m = RN(√Q)`, `d ≈ m - h`. -/
private theorem root_real {Q M m h A B C2 E D N ml : ℝ} (hM : M * M = Q) (hM0 : 1 / 2 ^ 27 ≤ M)
    (em : |m - M| ≤ M * (1 / 2 ^ 53 + 1 / 2 ^ 170)) (hh : |m - h| ≤ 1 / 2 ^ 25 * |m|) (hA : A = h * h)
    (eB : |B - (Q - A)| ≤ u * |Q - A| + η) (e2 : |C2 - (m + h)| ≤ u * |m + h| + η)
    (eE : |E - (m - h) * C2| ≤ u * |(m - h) * C2| + η) (eD : |D - (B - E)| ≤ u * |B - E| + η)
    (eN : |N - (m + m)| ≤ u * |m + m| + η) (el : |ml - D / N| ≤ u * |D / N| + η) :
    |m + ml - M| ≤ M * (1 / 2 ^ 73) + 1 / 2 ^ 190 ∧
      |ml| ≤ M * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190 := by
  replace eB := weaken_η eB; replace e2 := weaken_η e2; replace eE := weaken_η eE
  replace eD := weaken_η eD; replace eN := weaken_η eN; replace el := weaken_η el
  have hMp : 0 < M := lt_of_lt_of_le (by positivity) hM0
  obtain ⟨m1, m2⟩ := abs_le.1 em
  have hm0 : 0 < m := by linarith only [m1, hMp]
  rw [abs_of_pos hm0] at hh
  have hmM : |m| ≤ M * (1001 / 1000) := by rw [abs_of_pos hm0]; linarith only [m2, hMp]
  have hd : |m - h| ≤ M * (1 / 2 ^ 24) := by linarith only [hh, m2, hMp]
  have hhM : |h| ≤ M * (1002 / 1000) := by
    have := abs_sub m (m - h); rw [sub_sub_cancel] at this; linarith only [this, hmM, hd, hMp]
  have hs : |m + h| ≤ M * (2003 / 1000) := by have := abs_add_le m h; linarith only [this, hmM, hhM]
  have hQ1 : 1 / 2 ^ 27 * M ≤ M * M := mul_le_mul_of_nonneg_right hM0 hMp.le
  -- the pieces, relative to `M²`
  have x : |Q - m * m| ≤ M * M * (1 / 2 ^ 51) := by
    rw [show Q - m * m = -((m - M) * (m + M)) by rw [← hM]; ring, abs_neg]
    have k : |m + M| ≤ M * (2002 / 1000) := by
      have := abs_add_le m M; rw [abs_of_pos hMp] at this; linarith only [this, hmM, hMp]
    have := pm em k; linarith only [this, mul_pos hMp hMp]
  have y : |(m - h) * (m + h)| ≤ M * M * (1 / 2 ^ 22) := by
    have := pm hd hs; linarith only [this, mul_pos hMp hMp]
  have qa : |Q - A| ≤ M * M * (1 / 2 ^ 21) := by
    rw [hA, show Q - h * h = (Q - m * m) + (m - h) * (m + h) by ring]
    have := abs_add_le (Q - m * m) ((m - h) * (m + h)); linarith only [this, x, y, mul_pos hMp hMp]
  have tiny : 1 / 2 ^ 200 ≤ M * M * (1 / 2 ^ 146) := by
    have : 1 / 2 ^ 27 * (1 / 2 ^ 27) ≤ M * M := mul_le_mul hM0 hM0 (by positivity) hMp.le
    linarith only [this]
  have tiny' : 1 / 2 ^ 200 ≤ M * (1 / 2 ^ 173) := by linarith only [hM0]
  have eB' : |B - (Q - A)| ≤ M * M * (1 / 2 ^ 74 + 1 / 2 ^ 146) := by linarith only [eB, qa, tiny]
  have e2' : |C2 - (m + h)| ≤ M * (1 / 2 ^ 51) := by linarith only [e2, hs, tiny', hMp]
  have eE1 : |(m - h) * C2 - (m - h) * (m + h)| ≤ M * M * (1 / 2 ^ 75) := by
    rw [← mul_sub]; have := pm hd e2'; linarith only [this]
  have eE2 : |(m - h) * C2| ≤ M * M * (1 / 2 ^ 21) := by
    have := abs_le_of_sub eE1; linarith only [this, y, mul_pos hMp hMp]
  have eE' : |E - (m - h) * (m + h)| ≤ M * M * (1 / 2 ^ 75 + 1 / 2 ^ 74 + 1 / 2 ^ 146) := by
    have := abs_sub_le E ((m - h) * C2) ((m - h) * (m + h)); linarith only [this, eE, eE1, eE2, tiny]
  have eBE : |B - E - (Q - m * m)| ≤ M * M * (1 / 2 ^ 75 + 1 / 2 ^ 73 + 1 / 2 ^ 145) := by
    rw [show B - E - (Q - m * m) = (B - (Q - A)) - (E - (m - h) * (m + h)) by rw [hA]; ring]
    have := abs_sub (B - (Q - A)) (E - (m - h) * (m + h)); linarith only [this, eB', eE']
  have bBE : |B - E| ≤ M * M * (1 / 2 ^ 50) := by
    have := abs_le_of_sub eBE; linarith only [this, x, mul_pos hMp hMp]
  have eD' : |D - (Q - m * m)| ≤ M * M * (11 / 8 / 2 ^ 73) := by
    have := abs_sub_le D (B - E) (Q - m * m); linarith only [this, eD, eBE, bBE, tiny, mul_pos hMp hMp]
  -- the quotient
  have eN' : |N - 2 * m| ≤ M * (1 / 2 ^ 51) := by
    rw [two_mul]
    have : |m + m| ≤ M * (2002 / 1000) := by have := abs_add_le m m; linarith only [this, hmM]
    linarith only [eN, this, tiny', hMp]
  have hN : M * (1999 / 1000) ≤ N := by
    have := (abs_le.1 eN').1; linarith only [this, m1, hMp]
  have hNp : 0 < N := by linarith only [hN, hMp]
  have hsum : |m + M - N| ≤ M * (1 / 2 ^ 50) := by
    rw [show m + M - N = -(N - 2 * m) - (m - M) by ring]
    have := abs_sub (-(N - 2 * m)) (m - M); rw [abs_neg] at this
    linarith only [this, eN', em, hMp]
  have q : |D / N - (M - m)| ≤ M * (11 / 15 / 2 ^ 73) := by
    rw [show D / N - (M - m) = (D - (M - m) * N) / N by field_simp, abs_div, abs_of_pos hNp,
      div_le_iff₀ hNp]
    have e : D - (M - m) * N = (D - (Q - m * m)) + (M - m) * (m + M - N) := by rw [← hM]; ring
    rw [e]
    have k1 := abs_add_le (D - (Q - m * m)) ((M - m) * (m + M - N))
    have k2 := pm (abs_sub_comm m M ▸ em) hsum
    have k3 := mul_le_mul_of_nonneg_left hN (show 0 ≤ M * (11 / 15 / 2 ^ 73) by positivity)
    linarith only [k1, k2, k3, eD', mul_pos hMp hMp]
  have hMm : |M - m| ≤ M * (1 / 2 ^ 53 + 1 / 2 ^ 170) := abs_sub_comm m M ▸ em
  have bq := abs_le_of_sub q
  have t1 := abs_sub_le ml (D / N) (M - m)
  constructor
  · rw [show m + ml - M = ml - (M - m) by ring]
    linarith only [t1, el, q, bq, hMm, hMp]
  · have := abs_le_of_sub (show |ml - (M - m)| ≤ _ from t1.trans (add_le_add el q))
    linarith only [this, bq, hMm, hMp]

/-- `1 - a`, exact. -/
private theorem one_sub {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    Fin64 (d64 wOne64 - a) ∧ val (d64 wOne64 - a) = 1 - val a ∧ 1 / 2 ^ 53 ≤ 1 - val a := by
  obtain ⟨fo, vo⟩ := F64.wOne64_spec
  have hm := (NoFma.IsMul.one (K := -53) (by norm_num)).sub
    (NoFma.isMul_half (onGrid_val fa) (h0.trans (le_abs_self _)))
  have hb : |1 - val a| ≤ 1 / 2 := by rw [abs_of_pos (by linarith only [h1])]; linarith only [h0]
  obtain ⟨f, v⟩ := sub_ex fo fa (by rw [vo]; exact NoFma.onGrid_isMul (by norm_num) hm hb (by norm_num))
    (by rw [vo]; linarith only [hb])
  rw [vo] at v
  refine ⟨f, v, ?_⟩
  rcases hm.ge with h | h
  · linarith only [h, h1]
  · rw [abs_of_pos (by linarith only [h1])] at h
    exact le_trans (by norm_num) h

/-- **The FMA-free square root**. -/
theorem sqOK_nofma : SqOK rkMlN (1 / 2 ^ 73) := by
  intro a fa h0 h1
  obtain ⟨fs, es, hs0⟩ := one_sub fa h0 h1
  obtain ⟨fq, eq⟩ := add_ex fs fs (by
    rw [es, ← two_mul, ← es]; exact onGrid_two_mul (onGrid_val fs))
    (by rw [es, abs_of_pos (by linarith only [h1])]; linarith only [h0])
  rw [es, ← two_mul] at eq
  change Fin64 (rkQ a) at fq
  change val (rkQ a) = _ at eq
  have hml : rkMlN a = ((rkQ a - hi26 (rkM a) * hi26 (rkM a)) -
    (rkM a - hi26 (rkM a)) * (rkM a + hi26 (rkM a))) / (rkM a + rkM a) := rfl
  set Q := 2 * (1 - val a) with hQ
  have hQ0 : 1 / 2 ^ 52 ≤ Q := by linarith only [hs0]
  have hQ1 : Q ≤ 1 := by linarith only [h0]
  have hQp : 0 < Q := by linarith only [hQ0]
  have fm : Fin64 (rkM a) := sqrt_fin fq (by rw [eq]; exact hQp.le)
  have vm : val (rkM a) = _ := sqrt_val fq (by rw [eq]; exact hQp.le)
  rw [hml]
  rw [eq] at vm
  set M := √Q with hM
  have hM0 : 0 < M := Real.sqrt_pos.2 hQp
  have hMM : M * M = Q := Real.mul_self_sqrt hQp.le
  have hM1 : M ≤ 1 := by rw [hM]; exact Real.sqrt_le_one.2 hQ1
  have hMl : 1 / 2 ^ 26 ≤ M := by
    rw [hM]; refine Real.le_sqrt_of_sq_le (le_trans (by norm_num) hQ0)
  have em := rn_err M
  rw [← vm, abs_of_pos hM0] at em
  have em' : |val (rkM a) - M| ≤ M * (1 / 2 ^ 53 + 1 / 2 ^ 170) := by linarith only [em, hMl]
  obtain ⟨m1, m2⟩ := abs_le.1 em'
  have hm0 : 1 / 2 ^ 27 ≤ val (rkM a) := by linarith only [m1, hMl]
  have hmp : 0 < val (rkM a) := lt_of_lt_of_le (by positivity) hm0
  have hm1 : val (rkM a) ≤ 1 := by rw [vm]; exact rn_le onGrid_one hM1
  have am : |val (rkM a)| ≤ 1 := by rw [abs_of_pos hmp]; exact hm1
  have aq : |val (rkQ a)| ≤ 1 := by rw [eq, abs_of_pos hQp]; exact hQ1
  generalize rkM a = m at *
  generalize rkQ a = q at *
  obtain ⟨fh, ⟨H, e, hH, hHb⟩, gd, hd, hb, hl⟩ := hi26_spec fm (by
    rw [abs_of_pos hmp]; linarith only [hm0])
  generalize hi26 m = h at *
  have ah : |val h| ≤ 1 := hb.trans am
  obtain ⟨fA, -, -⟩ := rn_mul fh fh ah ah (by norm_num)
  have vA : val (h * h) = val h * val h := by
    refine mul_exact fA (NoFma.onGrid_mul_split hH hH (lt_trans hHb (by norm_num)) hHb ?_ ?_) <;>
    · refine le_trans ?_ hl
      refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -61)).trans ?_
      norm_num
  have aA : |val (h * h)| ≤ 1 := by rw [vA]; exact (pm ah ah).trans (by norm_num)
  obtain ⟨fB, eB, bB⟩ := rn_sub fq fA aq aA (by norm_num)
  obtain ⟨fd, vd⟩ := sub_ex fm fh gd (hd.trans (by linarith only [am]))
  have ad : |val (m - h)| ≤ 1 := by rw [vd]; exact hd.trans (by linarith only [am])
  obtain ⟨fC, eC, bC⟩ := rn_add fm fh am ah (by norm_num)
  obtain ⟨fE, eE, bE⟩ := rn_mul fd fC ad bC (by norm_num)
  obtain ⟨fD, eD, bD⟩ := rn_sub fB fE bB bE (by norm_num)
  obtain ⟨fN, eN, bN⟩ := rn_add fm fm am am (by norm_num)
  have hN0 : 1 / 2 ^ 27 ≤ val (m + m) := by
    have k := (abs_le.1 (weaken_η eN)).1
    rw [abs_of_pos (by linarith only [hmp])] at k
    linarith only [k, hm0]
  have hNp : 0 < val (m + m) := lt_of_lt_of_le (by positivity) hN0
  have hDN : |val ((q - h * h) - (m - h) * (m + h)) / val (m + m)| ≤ 2 ^ 64 := by
    rw [abs_div, abs_of_pos hNp, div_le_iff₀ hNp]
    norm_num at bD
    linarith only [bD, hN0]
  obtain ⟨fl, vl⟩ := div_ok fD fN hNp.ne' hDN
  have el := roundAt_err (val ((q - h * h) - (m - h) * (m + h)) / val (m + m))
  rw [← vl] at el
  rw [eq] at eB
  rw [vd] at eE
  obtain ⟨r1, r2⟩ := root_real hMM (by linarith only [hMl]) em' hd vA eB eC eE eD eN el
  exact ⟨fm, fl, r1, r2⟩

/-! ## The kernel -/

/-- `Kn`, the 27 leading bits of `1/π`. -/
theorem kn : Fin64 (d64 wIPn) ∧ val (d64 wIPn) = ((85445659 : ℤ) : ℝ) * 2 ^ (-28 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := wIPn) (q := 85445659 / 2 ^ 28) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wIPn) = _ from v]; norm_num⟩

/-- `mh·Kn` is exact for an `mh` of 26 bits. -/
theorem head_exact {x K : ℝ} {M e : ℤ} (hK : K = ((85445659 : ℤ) : ℝ) * 2 ^ (-28 : ℤ)) (hx : x = M * 2 ^ e)
    (hM : |M| < 2 ^ 26) (h0 : 1 / 2 ^ 61 ≤ |x|) : OnGrid (x * K) := by
  rw [mul_comm]
  refine NoFma.onGrid_mul_split hK hx (by norm_num) hM ?_ ?_
  · refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -2)).trans ?_
    rw [hK]; norm_num [abs_of_pos]
  · refine le_trans ?_ h0
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -61)).trans ?_
    norm_num

/-- `Kn` and the rest of `1/π`, the first coefficient of `Mathri.Atanpi.F64.P0.NoFma.AsinPoly`. -/
theorem kn_split : Fin64 (d64 wIPn) ∧ val (d64 wIPn) = ((85445659 : ℤ) : ℝ) * 2 ^ (-28 : ℤ) ∧
    |val (d64 wIPn) + val (d64 F64.P0.NoFma.AsinPoly.wD0) - 1 / Real.pi| ≤ 1 / 2 ^ 80 ∧
      |val (d64 F64.P0.NoFma.AsinPoly.wD0)| ≤ 1 / 2 ^ 28 := by
  refine ⟨kn.1, kn.2, ?_, by rw [F64.P0.NoFma.AsinPoly.d0_spec.2, abs_le]; constructor <;> norm_num⟩
  have k := piQ_near
  have k2 : |val (d64 wIPn) + val (d64 F64.P0.NoFma.AsinPoly.wD0) - (piQ : ℝ)| ≤ 1 / 2 ^ 81 := by
    rw [kn.2, F64.P0.NoFma.AsinPoly.d0_spec.2]
    unfold piQ
    rw [abs_le]; constructor <;> norm_num
  have := abs_sub_le (val (d64 wIPn) + val (d64 F64.P0.NoFma.AsinPoly.wD0)) (piQ : ℝ) (1 / Real.pi)
  linarith only [this, k, k2]

/-- `Kn + ge w` is within `d₀ + ω·d₁` of `S(z)`. -/
def ArcNOK (ge : Binary64 → Binary64) (d0 d1 : ℝ) : Prop :=
  ∀ (w : Binary64) (z ω : ℝ), ArcNear w z ω →
    Fin64 (ge w) ∧ |val (ge w)| ≤ 154 / 10000 ∧ |val (d64 wIPn) + val (ge w) - arcS z| ≤ d0 + ω * d1

/-- **The kernel**, on real numbers. -/
private theorem kern_real {K C m ml M S g δ s e t2 t3 t4 t5 r d mh p : ℝ}
    (hK0 : 0 ≤ K) (hK : K ≤ 3184 / 10000) (hC0 : 0 ≤ C)
    (hm : |m + ml - M| ≤ |M| * (1 / 2 ^ 73) + 1 / 2 ^ 190)
    (hml : |ml| ≤ |M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190) (hma : |m| ≤ |M| * (10001 / 10000) + 1 / 2 ^ 188)
    (hg : |g| ≤ 154 / 10000) (hd : |K + g - S| ≤ d) (hd1 : d ≤ 1 / 2 ^ 20) (hd0 : 0 ≤ d)
    (hδ : δ = m - mh) (hδb : |δ| ≤ 1 / 2 ^ 25 * |m|) (hp : p = mh * K) (hs : s + e = C + p)
    (he : |e| ≤ C * (1 / 2 ^ 49)) (e2 : |t2 - (δ + ml)| ≤ u * |δ + ml| + η)
    (e3 : |t3 - t2 * K| ≤ u * |t2 * K| + η) (e4 : |t4 - (e + t3)| ≤ u * |e + t3| + η)
    (e5 : |t5 - m * g| ≤ u * |m * g| + η) (er : |r - (t4 + t5)| ≤ u * |t4 + t5| + η) :
    |s + r - (C + M * S)| ≤ |M| * (1001 / 1000 * d + 1861 / 1000 / 5 / 2 ^ 56) + C / 2 ^ 97 + 1 / 2 ^ 180 := by
  replace e2 := weaken_η e2; replace e3 := weaken_η e3; replace e4 := weaken_η e4
  replace e5 := weaken_η e5; replace er := weaken_η er
  have hM0 := abs_nonneg M
  have hKa : |K| ≤ 3184 / 10000 := by rw [abs_of_nonneg hK0]; exact hK
  have a1 : |δ + ml| ≤ |M| * (1 / 2 ^ 24) + 1 / 2 ^ 187 := by
    have := abs_add_le δ ml; linarith only [this, hδb, hml, hma, hM0]
  have a2 : |t2| ≤ |M| * (1 / 2 ^ 23) + 1 / 2 ^ 186 := by
    have := abs_le_of_sub e2; linarith only [this, a1, hM0]
  have a3 := pm a2 hKa
  have a3' : |t3| ≤ |M| * (1 / 2 ^ 24) + 1 / 2 ^ 186 := by
    have := abs_le_of_sub e3; linarith only [this, a3, hM0]
  have a4 : |e + t3| ≤ C * (1 / 2 ^ 49) + |M| * (1 / 2 ^ 24) + 1 / 2 ^ 186 := by
    have := abs_add_le e t3; linarith only [this, he, a3']
  have a4' : |t4| ≤ C * (1 / 2 ^ 48) + |M| * (1 / 2 ^ 23) + 1 / 2 ^ 185 := by
    have := abs_le_of_sub e4; linarith only [this, a4, hM0, hC0]
  have a5 := pm hma hg
  have a5' : |t5| ≤ |M| * (15402 / 1000000) + 1 / 2 ^ 188 := by
    have := abs_le_of_sub e5; linarith only [this, a5, hM0]
  have a6 := abs_add_le t4 t5
  have x2 := pm e2 hKa
  have x3 := pm hma hd
  have x4 : |S| ≤ 1 / 2 := by
    have := abs_le_of_sub (abs_sub_comm (K + g) S ▸ hd)
    have := abs_add_le K g
    linarith only [‹|S| ≤ |K + g| + d›, this, hKa, hg, hd1]
  have x5 := pm hm x4
  have x6 := pm hml hg
  have x7 := pm hml hd
  have e' : s + r - (C + M * S) = ((r - (t4 + t5)) + (t5 - m * g) + (t4 - (e + t3)) + (t3 - t2 * K)) +
      ((t2 - (δ + ml)) * K + m * (K + g - S) + (m + ml - M) * S + ml * (K + g - S)) - ml * g := by
    rw [hδ] at *
    linear_combination hs + hp
  rw [e']
  have t1 := abs_add4 (r - (t4 + t5)) (t5 - m * g) (t4 - (e + t3)) (t3 - t2 * K)
  have t2' := abs_add4 ((t2 - (δ + ml)) * K) (m * (K + g - S)) ((m + ml - M) * S) (ml * (K + g - S))
  have t3' := abs_sub (((r - (t4 + t5)) + (t5 - m * g) + (t4 - (e + t3)) + (t3 - t2 * K)) +
      ((t2 - (δ + ml)) * K + m * (K + g - S) + (m + ml - M) * S + ml * (K + g - S))) (ml * g)
  have t4' := abs_add_le ((r - (t4 + t5)) + (t5 - m * g) + (t4 - (e + t3)) + (t3 - t2 * K))
      ((t2 - (δ + ml)) * K + m * (K + g - S) + (m + ml - M) * S + ml * (K + g - S))
  have hX : 0 ≤ |M| * d := mul_nonneg hM0 hd0
  have k1 : (|M| * (10001 / 10000) + 1 / 2 ^ 188) * d = 10001 / 10000 * (|M| * d) + 1 / 2 ^ 188 * d := by ring
  have k2 : (|M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190) * d =
    1001 / 1000 / 2 ^ 53 * (|M| * d) + 1 / 2 ^ 190 * d := by ring
  linarith only [t1, t2', t3', t4', x2, x3, x5, x6, x7, k1, k2, hX, e3, e4, e5, er, a1, a3, a4, a4', a5, a5',
    a6, hM0, hC0, hd1]

/-- **The FMA-free kernel**. -/
theorem akN_ok {ge : Binary64 → Binary64} {d0 d1 : ℝ} (hG : ArcNOK ge d0 d1) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1)
    (hd : d0 + d1 ≤ 1 / 2 ^ 20) :
    ArcKerOKv (1 / 2 ^ 73) (akN ge) (1001 / 1000 * d0 + 1861 / 1000 / 5 / 2 ^ 56) (1001 / 1000 * d1) 0 := by
  intro w m ml C z ω M hw fm fml fC hM1 hm hml hm0 hC
  obtain ⟨fg, bg, hE⟩ := hG w z ω hw
  obtain ⟨fK, vK⟩ := kn
  have bK : 0 ≤ val (d64 wIPn) ∧ val (d64 wIPn) ≤ 3184 / 10000 := by rw [vK]; constructor <;> norm_num
  have bK' : |val (d64 wIPn)| ≤ 3184 / 10000 := by rw [abs_of_nonneg bK.1]; exact bK.2
  have hma := arc_m (hm.trans (by linarith only [abs_nonneg M] :
    _ ≤ |M| / 2 ^ 73 + 1 / 2 ^ 190)) hml
  obtain ⟨hC0, hC1⟩ := arc_C_le hC
  have hω := mul_le_mul_of_nonneg_right hw.ω1 hd1
  have hω0 := mul_nonneg hw.ω0 hd1
  have b1 : |val m| ≤ 10002 / 10000 := by linarith only [hma, hM1]
  obtain ⟨fh, ⟨H, e, hH, hHb⟩, gd, hdl, hb, hl⟩ := hi26_spec fm hm0
  unfold akN
  dsimp only
  generalize hi26 m = mh at *
  have bh : |val mh| ≤ 10002 / 10000 := hb.trans b1
  -- `p`, exact
  obtain ⟨fp, -, -⟩ := rn_mul fh fK bh bK' (by norm_num)
  have vp : val (mh * d64 wIPn) = val mh * val (d64 wIPn) := mul_exact fp (head_exact vK hH hHb hl)
  have hp2 : |val (mh * d64 wIPn)| ≤ 1 / 2 := by
    rw [vp]; exact (pm bh bK').trans (by norm_num)
  -- Fast2Sum
  obtain ⟨fs, fe, vse, be, be0⟩ := rk_f2s fC fp (by linarith only [hC1])
    (by linarith only [hp2]) (hC.imp id fun h => ⟨by linarith only [h.1], by linarith only [h.1, hp2]⟩)
  have be' : |val ((C - (C + mh * d64 wIPn)) + mh * d64 wIPn)| ≤ val C * (1 / 2 ^ 49) := by
    rcases hC with h | h
    · rw [be0 h, h]; norm_num
    · linarith only [be, h.1]
  have bs : |val (C + mh * d64 wIPn)| ≤ 4 := by
    have h1 := abs_add_le (val C) (val (mh * d64 wIPn))
    have h2 := abs_sub (val C + val (mh * d64 wIPn)) (val ((C - (C + mh * d64 wIPn)) + mh * d64 wIPn))
    rw [← vse, add_sub_cancel_right, vse] at h2
    rw [abs_of_nonneg hC0] at h1
    linarith only [h1, h2, hC1, hp2, be]
  generalize (C - (C + mh * d64 wIPn)) + mh * d64 wIPn = e1 at *
  generalize C + mh * d64 wIPn = s at *
  -- the low sums
  obtain ⟨fd, vd⟩ := sub_ex fm fh gd (hdl.trans (by linarith only [b1]))
  have bd : |val (m - mh)| ≤ 1 := by rw [vd]; exact hdl.trans (by linarith only [b1])
  have bml : |val ml| ≤ 1 := by linarith only [hml, hM1]
  obtain ⟨f2, e2, b2⟩ := rn_add fd fml bd bml (by norm_num)
  obtain ⟨f3, e3, b3⟩ := rn_mul f2 fK b2 bK' (by norm_num)
  obtain ⟨f4, e4, b4⟩ := rn_add fe f3 be b3 (by norm_num)
  obtain ⟨f5, e5, b5⟩ := rn_mul fm fg b1 bg (by norm_num)
  obtain ⟨f6, e6, b6⟩ := rn_add f4 f5 b4 b5 (by norm_num)
  refine ⟨(rn_add fs f6 bs b6 (by norm_num)).1, _, add_val (rn_add fs f6 bs b6 (by norm_num)).1, ?_⟩
  refine (kern_real bK.1 bK.2 hC0 hm hml hma bg hE (by linarith only [hω, hd])
    (by linarith only [hd0, hω0]) vd (by rw [vd]; exact hdl) vp vse be' e2 e3 e4 e5 e6).trans ?_
  have := abs_nonneg M
  rw [zero_mul, add_zero]
  linarith only []

open Mathri.Atan.F64.P0.SqData F64.P0.NoFma in
/-- **The polynomial**: within `0.617·2^-56` of `S(z) - Kn`. -/
theorem p0n_gok : ArcNOK AsinPoly.pe (617 / 1000 / 2 ^ 56) (1 / 2 ^ 58) := by
  intro w z ω hw
  have hzz : z * z ≤ 1 / 2 * (1 / 2) := mul_le_mul hw.z1 hw.z1 hw.z0.le (by norm_num)
  have hzz0 : 0 ≤ z * z := mul_self_nonneg z
  obtain ⟨fg, eg⟩ := AsinPoly.pe_err hw.fw hw.w0 hw.w1
  have hn := AsinPoly.near hw.w0 hw.w1
  have hPv := sqP_le hw.w0 hw.w1
  have hPZ := sqP_le hzz0 (by linarith only [hzz])
  have hap := sq_approx (z := z) (by rw [abs_of_pos hw.z0]; exact hw.z1)
  rw [abs_of_pos hw.z0, sq] at hap
  have eL : hb AsinPoly.csL (val w) = val (d64 AsinPoly.wD0) + val w * hb AsinPoly.csT (val w) := by
    rw [AsinPoly.d0_spec.2]; rfl
  rw [eL] at eg
  obtain ⟨-, -, hK, k6⟩ := kn_split
  refine ⟨fg, ?_, ?_⟩
  · have hT : |hb AsinPoly.csT (val w)| ≤ 614 / 10000 := by
      have h := hb_abs_le AsinPoly.csT (b := 1 / 4) hw.w0 (by norm_num; exact hw.w1)
      have : hbAbs AsinPoly.csT (1 / 4) ≤ 614 / 10000 := by decide +kernel
      exact h.trans (((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num))
    have k3 := pm (show |val w| ≤ 1 / 4 by rw [abs_of_nonneg hw.w0]; exact hw.w1) hT
    have k4 := abs_add_le (val (d64 AsinPoly.wD0)) (val w * hb AsinPoly.csT (val w))
    have k5 := abs_le_of_sub eg
    linarith only [k3, k4, k5, k6]
  · refine (arc_poly (EH := 1 / 2 ^ 80) hw.z0 hw.z1 hw.w0 hw.w1 hw.ω0 hw.hw eg hn
      (sq_lip4 hw.w0 hw.w1 hzz0 (by linarith only [hzz])) (hPZ.trans (by norm_num)) hK hap).trans ?_
    norm_num

end Mathri.Atanpi
