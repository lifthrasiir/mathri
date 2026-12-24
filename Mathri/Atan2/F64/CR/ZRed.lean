/-
The reduction `h = (Q - t)/(1 + t·Q)`, `Q = A/B`, of the two-stage binary64 `atan2` and `atan2pi`, on
the operands themselves (one level of divisions) and with the sign `σ` of the angle folded in: with
`As = σ·A`, `Bs = σ·B`,

    p = t·Bs,  nh = fma(-t, Bs, As),  nl = ((As - p) - nh) - fma(t, Bs, -p)
    dh = fma(t, A, B),  dl = fma(t, A, B - dh)
    zh = nh/dh,  R = 1/dh,  res = fma(-zh, dh, nh) + fma(-zh, dl, nl)

every operation is finite, `zh` is close to `σ·h` and `zh + R·res` closer (`z2_red`), for a table point
`t = 0` or within `t/65` of `Q`, and `2^-600 ≤ B ≤ 2^600`.
-/
module

public import Mathri.F64.Ops
import Mathri.Atan2.F64.CR.ZQuot
import Mathri.Atan.F64.CR.ZTest
import Mathri.F64.Exact
import Mathri.F64.Split

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 Mathri.Atan FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `RN(As - t·Bs)`. -/
def z2Nh (t As Bs : Binary64) : Binary64 := ExecFloat.Binary.fma (-t) Bs As

/-- What `z2Nh` misses. -/
def z2Nl (t As Bs : Binary64) : Binary64 :=
  As - t * Bs - z2Nh t As Bs - ExecFloat.Binary.fma t Bs (-(t * Bs))

def z2Dh (t A B : Binary64) : Binary64 := ExecFloat.Binary.fma t A B

def z2Dl (t A B : Binary64) : Binary64 := ExecFloat.Binary.fma t A (B - z2Dh t A B)

/-- The remainder of `zh`. -/
def z2Res (zh nh nl dh dl : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-zh) dh nh + ExecFloat.Binary.fma (-zh) dl nl

/-! ## Rounded operations on wide operands -/

section
variable {a b c : Binary64} {i : ℝ}

/-- `v` is `RN(z)`, up to scale. -/
private def Rn (v z : ℝ) : Prop := |v - z| ≤ u * |z| + η

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 1000) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem w_fma (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ 1000) : Fin64 (ExecFloat.Binary.fma a b c) ∧
      Rn (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c) := by
  have f := fma_fin ha hb hc (big h)
  exact ⟨f, by unfold Rn; rw [fma_val f]; exact roundAt_err _⟩

private theorem w_mul (ha : Fin64 a) (hb : Fin64 b) (h : |val a * val b| ≤ 2 ^ 1000) :
    Fin64 (a * b) ∧ Rn (val (a * b)) (val a * val b) := by
  have f := mul_fin ha hb (big h)
  exact ⟨f, by unfold Rn; rw [mul_val f]; exact roundAt_err _⟩

private theorem w_add (ha : Fin64 a) (hb : Fin64 b) (h : |val a + val b| ≤ 2 ^ 1000) :
    Fin64 (a + b) ∧ Rn (val (a + b)) (val a + val b) := by
  have f := add_fin ha hb (big h)
  exact ⟨f, by unfold Rn; rw [add_val f]; exact roundAt_err _⟩

private theorem w_sub (ha : Fin64 a) (hb : Fin64 b) (h : |val a - val b| ≤ 2 ^ 1000) :
    Fin64 (a - b) ∧ Rn (val (a - b)) (val a - val b) := by
  have f := sub_fin ha hb (big h)
  exact ⟨f, by unfold Rn; rw [sub_val f]; exact roundAt_err _⟩

private theorem w_div (ha : Fin64 a) (hb : Fin64 b) (h0 : val b ≠ 0) (h : |val a / val b| ≤ 2 ^ 1000) :
    Fin64 (a / b) ∧ Rn (val (a / b)) (val a / val b) := by
  have f := div_fin ha hb h0 (big h)
  exact ⟨f, by unfold Rn; rw [div_val hb f]; exact roundAt_err _⟩

private theorem η_wide : η * 2 ^ 600 ≤ 1 / 2 ^ 400 := by
  rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by rw [zpow_neg]; norm_cast; rw [one_div],
    show (2 : ℝ) ^ 600 = 2 ^ (600 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem sc_aux {v z i e : ℝ} (h : |v - z| ≤ 1 / 9007199254740992 * |z| + e) (h0 : 0 ≤ i)
    (he : e * i ≤ 1 / 2 ^ 400) :
    |v * i - z * i| ≤ 1 / 9007199254740992 * |z * i| + 1 / 2 ^ 400 := by
  have k := mul_le_mul_of_nonneg_right h h0
  rw [← sub_mul, abs_mul, abs_mul, abs_of_nonneg h0]
  linarith only [k, he]

/-- Scaled by `i ≤ 2^600`. -/
private theorem Rn.sc {v z : ℝ} (h : Rn v z) (h0 : 0 ≤ i) (h1 : i ≤ 2 ^ 600) :
    |v * i - z * i| ≤ 1 / 9007199254740992 * |z * i| + 1 / 2 ^ 400 := by
  unfold Rn at h
  rw [u_eq] at h
  exact sc_aux h h0 ((mul_le_mul_of_nonneg_left h1 (two_zpow_pos _).le).trans η_wide)

end

/-- A bound on a scaled value, on the value. -/
private theorem unsc {v b i M : ℝ} (hb : 0 < b) (hib : i * b = 1) (hb1 : b ≤ 2 ^ 600)
    (hM : M ≤ 2 ^ 400) (h : |v * i| ≤ M) : |v| ≤ 2 ^ 1000 := by
  have e : |v| = |v * i| * b := by
    have h2 : v = v * i * b := by rw [mul_assoc, hib, mul_one]
    calc |v| = |v * i * b| := by rw [← h2]
      _ = _ := by rw [abs_mul, abs_of_pos hb]
  rw [e]
  calc |v * i| * b ≤ 2 ^ 400 * 2 ^ 600 := mul_le_mul (h.trans hM) hb1 hb.le (by positivity)
    _ = 2 ^ 1000 := by rw [← pow_add]

/-! ## The numerator and the denominator -/

/-- **The numerator** `n = σ·(Q - t)`, over `b`. -/
private theorem z2_num {t As Bs : Binary64} {a b i σ : ℝ} (ft : Fin64 t) (fA : Fin64 As)
    (fB : Fin64 Bs) (vA : val As = σ * a) (vB : val Bs = σ * b) (hσ : |σ| = 1) (hb : 0 < b)
    (hib : i * b = 1) (hi1 : i ≤ 2 ^ 600) (hb1 : b ≤ 2 ^ 600) (ha : 0 < a) (hab : a ≤ b)
    (ht : (val t = 0) ∨ (1 / 2 ^ 10 ≤ val t ∧ val t ≤ 1 ∧ |a * i - val t| ≤ val t / 65)) :
    Fin64 (z2Nh t As Bs) ∧ Fin64 (z2Nl t As Bs) ∧
      |val (z2Nh t As Bs) * i - σ * (a * i - val t)| ≤
        1 / 9007199254740992 * |σ * (a * i - val t)| + 1 / 2 ^ 400 ∧
      |val (z2Nl t As Bs) * i - (σ * (a * i - val t) - val (z2Nh t As Bs) * i)| ≤
        a * i / 2 ^ 103 + 1 / 2 ^ 397 := by
  have hi0 : 0 < i := by
    by_contra h; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hb.le; linarith only [this, hib]
  have hQ0 : 0 < a * i := mul_pos ha hi0
  have hQ1 : a * i ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hab hi0.le; linarith only [this, hib]
  have hT : 0 ≤ val t ∧ val t ≤ 1 ∧ val t ≤ 65 / 64 * (a * i) ∧ |a * i - val t| ≤ a * i := by
    rcases ht with h | ⟨h0, h1, h2⟩
    · rw [h, sub_zero, abs_of_pos hQ0]; exact ⟨le_rfl, by norm_num, by positivity, le_rfl⟩
    · obtain ⟨k1, k2⟩ := abs_le.1 h2
      have h0' : 0 < val t := lt_of_lt_of_le (by positivity) h0
      exact ⟨h0'.le, h1, by linarith only [k1], h2.trans (by linarith only [k1, h0'])⟩
  obtain ⟨t0, t1, tQ, hX⟩ := hT
  set Q := a * i
  have hta : |val t| = val t := abs_of_nonneg t0
  have eA : val As * i = σ * Q := by rw [vA]; ring
  have eB : val Bs * i = σ := by rw [vB, mul_assoc, mul_comm b, hib, mul_one]
  have aσ : ∀ v, |σ * v| = |v| := fun v => by rw [abs_mul, hσ, one_mul]
  have aσ' : ∀ v, |v * σ| = |v| := fun v => by rw [mul_comm, aσ]
  have U := fun {v M : ℝ} => unsc (v := v) (M := M) hb hib hb1
  -- `p`
  have ep0 : val t * val Bs * i = val t * σ := by rw [mul_assoc, eB]
  obtain ⟨fp, ep⟩ := w_mul ft fB (U (M := 1) (by norm_num) (by rw [ep0, aσ', hta]; exact t1))
  have ep' := ep.sc hi0.le hi1
  rw [ep0, aσ', hta] at ep'
  -- `nh`
  have en0 : (val (-t) * val Bs + val As) * i = σ * (Q - val t) := by
    rw [val_neg ft, add_mul, eA, neg_mul, neg_mul, ep0]; ring
  obtain ⟨fnh, en⟩ := w_fma (neg_fin ft) fB fA
    (U (M := 1) (by norm_num) (by rw [en0, aσ]; exact hX.trans hQ1))
  have en' := en.sc hi0.le hi1
  rw [en0] at en'
  change Fin64 (z2Nh t As Bs) at fnh
  change |val (z2Nh t As Bs) * i - _| ≤ _ at en'
  refine ⟨fnh, ?_⟩
  unfold z2Nl
  generalize z2Nh t As Bs = nh at *
  have en2 : |val nh * i - σ * (Q - val t)| ≤ Q / 2 ^ 53 + 1 / 2 ^ 400 := by
    rw [aσ] at en'; linarith only [en', hX]
  -- `As - p`, exact
  have hg : OnGrid (val As - val (t * Bs)) := by
    rcases ht with h | ⟨h0, -, h2⟩
    · have : val (t * Bs) = 0 := by
        rw [mul_val fp, h, zero_mul]
        have := onGrid_int 0 (by norm_num)
        rw [Int.cast_zero] at this
        exact roundAt_of_onGrid this
      rw [this, sub_zero]; exact onGrid_val fA
    · have k : |(val As - val (t * Bs)) * i| ≤ |val As * i| / 2 := by
        have e : (val As - val (t * Bs)) * i = σ * (Q - val t) - (val (t * Bs) * i - val t * σ) := by
          rw [sub_mul, eA]; ring
        have k1 := abs_sub (σ * (Q - val t)) (val (t * Bs) * i - val t * σ)
        rw [aσ] at k1
        have k2 := (abs_le.1 h2).1
        rw [e, eA, aσ, abs_of_pos hQ0]
        linarith only [k1, k2, ep', h2, h0]
      have k' : |val (t * Bs) - val As| ≤ |val As| / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hi0] at k
        rw [abs_sub_comm]
        refine le_of_mul_le_mul_right ?_ hi0; linarith only [k]
      have := zt_sterb (onGrid_val fA) (onGrid_val fp) k'
      rw [← neg_sub]; exact onGrid_neg this
  have eq0 : (val As - val (t * Bs)) * i = σ * Q - val (t * Bs) * i := by rw [sub_mul, eA]
  have hq0 : |σ * Q - val (t * Bs) * i| ≤ 3 := by
    have k1 := abs_sub (σ * Q) (val (t * Bs) * i)
    have k2 := abs_le_of_sub ep'
    rw [aσ', hta] at k2
    rw [aσ, abs_of_pos hQ0] at k1
    linarith only [k1, k2, hQ1, t1]
  obtain ⟨fq, -⟩ := w_sub fA fp (U (M := 3) (by norm_num) (by rw [eq0]; exact hq0))
  have vq := sub_exact fq hg
  -- `s1`
  have ew : (val (As - t * Bs) - val nh) * i = (val t * σ - val (t * Bs) * i) +
      (σ * (Q - val t) - val nh * i) := by rw [vq, sub_mul, eq0]; ring
  have hδ : |val t * σ - val (t * Bs) * i| ≤ Q * (1016 / 1000) / 2 ^ 53 + 1 / 2 ^ 400 := by
    rw [abs_sub_comm]; linarith only [ep', tQ, hQ0]
  have hw : |(val (As - t * Bs) - val nh) * i| ≤ Q * (2016 / 1000) / 2 ^ 53 + 2 / 2 ^ 400 := by
    rw [ew]
    have := abs_add_le (val t * σ - val (t * Bs) * i) (σ * (Q - val t) - val nh * i)
    rw [abs_sub_comm (σ * (Q - val t))] at this
    linarith only [this, hδ, en2]
  obtain ⟨fs, es⟩ := w_sub fq fnh (U (M := 1) (by norm_num) (by linarith only [hw, hQ1]))
  have es' := es.sc hi0.le hi1
  -- `pl0`
  have el0 : (val t * val Bs + val (-(t * Bs))) * i = val t * σ - val (t * Bs) * i := by
    rw [val_neg fp, add_mul, ep0]; ring
  obtain ⟨fl, el⟩ := w_fma ft fB (neg_fin fp)
    (U (M := 1) (by norm_num) (by rw [el0]; linarith only [hδ, hQ1]))
  have el' := el.sc hi0.le hi1
  rw [el0] at el'
  generalize ExecFloat.Binary.fma t Bs (-(t * Bs)) = pl at *
  generalize As - t * Bs - nh = s1 at *
  -- `nl`
  rw [ew] at es'
  rw [ew] at hw
  set δ := val t * σ - val (t * Bs) * i
  set ν := σ * (Q - val t) - val nh * i with hν
  have hνb : |ν| ≤ Q / 2 ^ 53 + 1 / 2 ^ 400 := by rw [hν, abs_sub_comm]; exact en2
  have hd : |val s1 * i - val pl * i - ν| ≤ Q * (31 / 10) / 2 ^ 106 + 5 / 2 / 2 ^ 400 := by
    rw [show val s1 * i - val pl * i - ν = (val s1 * i - (δ + ν)) - (val pl * i - δ) by ring]
    have := abs_sub (val s1 * i - (δ + ν)) (val pl * i - δ)
    linarith only [this, es', el', hw, hδ, hQ0]
  have hdb := abs_le_of_sub hd
  obtain ⟨fnl, enl⟩ := w_sub fs fl (U (M := 1) (by norm_num) (by
    rw [sub_mul]; linarith only [hdb, hνb, hQ1]))
  have enl' := enl.sc hi0.le hi1
  rw [sub_mul] at enl'
  refine ⟨fnl, en', ?_⟩
  have := abs_sub_le (val (s1 - pl) * i) (val s1 * i - val pl * i) ν
  linarith only [this, enl', hd, hdb, hνb, hQ0]

/-- **The denominator** `D = 1 + t·Q`, over `b`. -/
private theorem z2_den {t A B : Binary64} {i : ℝ} (ft : Fin64 t) (fA : Fin64 A) (fB : Fin64 B)
    (hb : 0 < val B) (hib : i * val B = 1) (hi1 : i ≤ 2 ^ 600) (hb1 : val B ≤ 2 ^ 600) (ha : 0 < val A)
    (hab : val A ≤ val B) (t0 : 0 ≤ val t) (t1 : val t ≤ 1) :
    Fin64 (z2Dh t A B) ∧ Fin64 (z2Dl t A B) ∧ val B ≤ val (z2Dh t A B) ∧
      |val (z2Dh t A B) * i - (1 + val t * (val A * i))| ≤
        1 / 9007199254740992 * |1 + val t * (val A * i)| + 1 / 2 ^ 400 ∧
      |val (z2Dl t A B) * i - (1 + val t * (val A * i) - val (z2Dh t A B) * i)| ≤
        1 / 9007199254740992 * |1 + val t * (val A * i) - val (z2Dh t A B) * i| + 1 / 2 ^ 400 := by
  have hi0 : 0 < i := by
    by_contra h; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hb.le; linarith only [this, hib]
  have hQ0 : 0 < val A * i := mul_pos ha hi0
  have hQ1 : val A * i ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hab hi0.le; linarith only [this, hib]
  have htQ0 : 0 ≤ val t * (val A * i) := mul_nonneg t0 hQ0.le
  have htQ1 : val t * (val A * i) ≤ 1 := by
    have := mul_le_mul t1 hQ1 hQ0.le (by norm_num); linarith only [this]
  have hta0 : 0 ≤ val t * val A := mul_nonneg t0 ha.le
  have hta1 : val t * val A ≤ val B := by
    have := mul_le_mul_of_nonneg_right t1 ha.le; linarith only [this, hab]
  have e0 : (val t * val A + val B) * i = 1 + val t * (val A * i) := by linear_combination hib
  obtain ⟨fd, ed⟩ := w_fma ft fA fB (unsc hb hib hb1 (M := 2) (by norm_num) (by
    rw [e0, abs_of_pos (by linarith only [htQ0])]; linarith only [htQ1]))
  have ed' := ed.sc hi0.le hi1
  rw [e0] at ed'
  have hd1 : val B ≤ val (ExecFloat.Binary.fma t A B) := by
    rw [fma_val fd]; exact rn_ge (onGrid_val fB) (by linarith only [hta0])
  have hd2 : val (ExecFloat.Binary.fma t A B) ≤ 2 * val B := by
    rw [fma_val fd]; exact rn_le (onGrid_two_mul (onGrid_val fB)) (by linarith only [hta1])
  unfold z2Dl z2Dh
  generalize ExecFloat.Binary.fma t A B = dh at *
  -- `B - dh`, exact
  have hg : OnGrid (val B - val dh) := by
    have := sterbenz (onGrid_val fd) (onGrid_val fB) hd2 (by linarith only [hd1, hb])
    rw [← neg_sub, ← this]; exact onGrid_neg (onGrid_roundAt _)
  have edi : (val B - val dh) * i = 1 - val dh * i := by rw [sub_mul, mul_comm _ i, hib]
  have hdi1 : 1 ≤ val dh * i := by
    have := mul_le_mul_of_nonneg_right hd1 hi0.le; linarith only [this, hib]
  have hdi2 : val dh * i ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hd2 hi0.le; linarith only [this, hib]
  obtain ⟨fm, -⟩ := w_sub fB fd (unsc hb hib hb1 (M := 1) (by norm_num) (by
    rw [edi, abs_le]; constructor <;> linarith only [hdi1, hdi2]))
  have vm := sub_exact fm hg
  have e1 : (val t * val A + val (B - dh)) * i = 1 + val t * (val A * i) - val dh * i := by
    rw [vm, add_mul, edi]; ring
  obtain ⟨fl, el⟩ := w_fma ft fA fm (unsc hb hib hb1 (M := 1) (by norm_num) (by
    rw [e1, abs_le]; constructor <;> linarith only [hdi1, hdi2, htQ0, htQ1]))
  have el' := el.sc hi0.le hi1
  rw [e1] at el'
  exact ⟨fd, fl, hd1, ed', el'⟩

set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
theorem z2_red {t As Bs A B : Binary64} {σ : ℝ} (ft : Fin64 t) (fAs : Fin64 As) (fBs : Fin64 Bs)
    (fA : Fin64 A) (fB : Fin64 B) (vA : val As = σ * val A) (vB : val Bs = σ * val B) (hσ : |σ| = 1)
    (ha : 0 < val A) (hab : val A ≤ val B) (hb0 : 1 / 2 ^ 600 ≤ val B) (hb1 : val B ≤ 2 ^ 600)
    (ht : (val t = 0) ∨ (1 / 2 ^ 10 ≤ val t ∧ val t ≤ 1 ∧
      |val A / val B - val t| ≤ val t / 65)) {zh R r : Binary64}
    (hz : zh = z2Nh t As Bs / z2Dh t A B) (hR : R = d64 wOne64 / z2Dh t A B)
    (hr : r = z2Res zh (z2Nh t As Bs) (z2Nl t As Bs) (z2Dh t A B) (z2Dl t A B)) :
    Fin64 zh ∧ Fin64 R ∧ Fin64 r ∧ |val R| ≤ 2 ^ 602 ∧ |val r| ≤ 2 ^ 610 ∧
      |val zh - σ * (val A / val B - val t) / (1 + val t * (val A / val B))| ≤
        |σ * (val A / val B - val t) / (1 + val t * (val A / val B))| / 2 ^ 51 + 1 / 2 ^ 390 ∧
      |val zh + val R * val r - σ * (val A / val B - val t) / (1 + val t * (val A / val B))| ≤
        |σ * (val A / val B - val t) / (1 + val t * (val A / val B))| / 2 ^ 97 +
          val A / val B / 2 ^ 102 + 1 / 2 ^ 379 := by
  have hb : 0 < val B := lt_of_lt_of_le (by positivity) hb0
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / val B := ⟨_, rfl⟩
  have hib : i * val B = 1 := by rw [hi]; field_simp
  have hi1 : i ≤ 2 ^ 600 := by
    rw [hi, div_le_iff₀ hb]
    have := mul_le_mul_of_nonneg_left hb0 (show (0 : ℝ) ≤ 2 ^ 600 by positivity)
    rwa [mul_one_div, div_self (by positivity)] at this
  have hi0 : 0 < i := by rw [hi]; positivity
  have eQ : val A / val B = val A * i := by rw [hi]; ring
  rw [eQ] at ht ⊢
  have tt : 0 ≤ val t ∧ val t ≤ 1 := by
    rcases ht with h | ⟨h0, h1, -⟩
    · rw [h]; norm_num
    · exact ⟨le_trans (by positivity) h0, h1⟩
  have hQ0 : 0 < val A * i := mul_pos ha hi0
  have hQ1 : val A * i ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hab hi0.le; linarith only [this, hib]
  obtain ⟨fnh, fnl, en, el⟩ := z2_num ft fAs fBs vA vB hσ hb hib hi1 hb1 ha hab ht
  obtain ⟨fdh, fdl, hdB, ed, edl⟩ := z2_den ft fA fB hb hib hi1 hb1 ha hab tt.1 tt.2
  generalize z2Nh t As Bs = nh at *
  generalize z2Nl t As Bs = nl at *
  generalize z2Dh t A B = dh at *
  generalize z2Dl t A B = dl at *
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hX : |σ * (val A * i - val t)| ≤ 1 := by
    rw [abs_mul, hσ, one_mul, abs_le]; constructor <;> linarith only [tt.1, tt.2, hQ0, hQ1]
  have htQ0 : 0 ≤ val t * (val A * i) := mul_nonneg tt.1 hQ0.le
  have htQ1 : val t * (val A * i) ≤ 1 := by
    have := mul_le_mul tt.2 hQ1 hQ0.le (by norm_num); linarith only [this]
  set Q := val A * i
  set n := σ * (Q - val t)
  set D := 1 + val t * Q with hD
  have hD1 : 1 ≤ D := by linarith only [hD, htQ0]
  have hD2 : D ≤ 2 := by linarith only [hD, htQ1]
  have hdh0 : 0 < val dh := lt_of_lt_of_le hb hdB
  have hdi1 : 1 ≤ val dh * i := by
    have := mul_le_mul_of_nonneg_right hdB hi0.le; linarith only [this, hib]
  have hdi2 : |val dh * i| ≤ 3 := by
    have := abs_le_of_sub ed; rw [abs_of_pos (by linarith only [hD1] : 0 < D)] at this
    linarith only [this, hD2]
  have hdl : |val dl * i| ≤ 1 := by
    have h1 := abs_le_of_sub edl
    rw [abs_sub_comm D, abs_of_pos (by linarith only [hD1] : 0 < D)] at *
    linarith only [h1, ed, hD2]
  have hnh : |val nh * i| ≤ 2 := by have := abs_le_of_sub en; linarith only [this, hX]
  have hnl : |val nl * i| ≤ 1 := by
    have h1 := abs_le_of_sub el; rw [abs_sub_comm n] at h1; linarith only [h1, en, hX, hQ1]
  have U := fun {v M : ℝ} => unsc (v := v) (M := M) hb hib hb1
  -- `zh`, `R`
  have ezq : val nh / val dh = val nh * i / (val dh * i) := (mul_div_mul_right _ _ hi0.ne').symm
  have hz1 : |val nh / val dh| ≤ 2 := by
    rw [ezq, abs_div, abs_of_pos (by linarith only [hdi1] : 0 < val dh * i),
      div_le_iff₀ (by linarith only [hdi1])]
    linarith only [hnh, hdi1]
  obtain ⟨fz, ez⟩ := w_div fnh fdh hdh0.ne' (hz1.trans (by norm_num))
  have ez' := ez.sc (i := 1) (by norm_num) (by norm_num)
  rw [mul_one, mul_one, ezq] at ez'
  have hRi : val (d64 wOne64) / val dh * val B = 1 / (val dh * i) := by
    rw [v1, hi]; field_simp
  have hRb : |1 / (val dh * i)| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one (by linarith only [hdi1])]; exact hdi1
  have hRu : |val (d64 wOne64) / val dh| ≤ 2 ^ 600 := by
    have e : val (d64 wOne64) / val dh = 1 / (val dh * i) * i := by rw [v1]; field_simp
    rw [e, abs_mul, abs_of_pos hi0]
    have := mul_le_mul hRb hi1 hi0.le (by norm_num); linarith only [this]
  obtain ⟨fR, eR⟩ := w_div f1 fdh hdh0.ne' (hRu.trans (by norm_num))
  have hRa : |val (d64 wOne64 / dh)| ≤ 2 ^ 602 := by
    have h1 := abs_le_of_sub (weaken_η eR)
    have h2 : (2 : ℝ) ^ 602 = 4 * 2 ^ 600 := by rw [show 602 = 2 + 600 by norm_num, pow_add]; norm_num
    have h3 : (1 : ℝ) ≤ 2 ^ 600 := one_le_pow₀ (by norm_num)
    rw [h2]; linarith only [h1, h3, hRu]
  have eR' := eR.sc hb.le hb1
  rw [hRi] at eR'
  rw [← hz] at fz ez'
  rw [← hR] at fR hRa eR'
  have hzh : |val zh| ≤ 3 := by
    rw [ezq] at hz1; have := abs_le_of_sub ez'; linarith only [this, hz1]
  -- the remainder
  unfold z2Res at hr
  have k1 : (val (-zh) * val dh + val nh) * i = val nh * i - val zh * (val dh * i) := by
    rw [val_neg fz]; ring
  have k1b : |val nh * i - val zh * (val dh * i)| ≤ 11 := by
    have h1 := abs_sub (val nh * i) (val zh * (val dh * i))
    have h2 := pm hzh hdi2
    linarith only [h1, h2, hnh]
  obtain ⟨fr1, er1⟩ := w_fma (neg_fin fz) fdh fnh (U (M := 11) (by norm_num) (by rw [k1]; exact k1b))
  have k2 : (val (-zh) * val dl + val nl) * i = val nl * i - val zh * (val dl * i) := by
    rw [val_neg fz]; ring
  have k2b : |val nl * i - val zh * (val dl * i)| ≤ 4 := by
    have h1 := abs_sub (val nl * i) (val zh * (val dl * i))
    have h2 := pm hzh hdl
    linarith only [h1, h2, hnl]
  obtain ⟨fr2, er2⟩ := w_fma (neg_fin fz) fdl fnl (U (M := 4) (by norm_num) (by rw [k2]; exact k2b))
  have er1' := er1.sc hi0.le hi1
  have er2' := er2.sc hi0.le hi1
  rw [k1] at er1'
  rw [k2] at er2'
  generalize ExecFloat.Binary.fma (-zh) dh nh = r1 at *
  generalize ExecFloat.Binary.fma (-zh) dl nl = r2 at *
  have k3 : (val r1 + val r2) * i = val r1 * i + val r2 * i := by ring
  have k3b : |val r1 * i + val r2 * i| ≤ 17 := by
    have h1 := abs_add_le (val r1 * i) (val r2 * i)
    have h2 := abs_le_of_sub er1'
    have h3 := abs_le_of_sub er2'
    linarith only [h1, h2, h3, k1b, k2b]
  obtain ⟨fr, er⟩ := w_add fr1 fr2 (U (M := 17) (by norm_num) (by rw [k3]; exact k3b))
  have er' := er.sc hi0.le hi1
  rw [k3] at er'
  rw [← hr] at fr er'
  have hrb : |val r| ≤ 2 ^ 610 := by
    have h1 : |val r * i| ≤ 18 := by have := abs_le_of_sub er'; linarith only [this, k3b]
    have e : val r = val r * i * val B := by rw [mul_assoc, hib, mul_one]
    have h2 := pm h1 (show |val B| ≤ 2 ^ 600 by rw [abs_of_pos hb]; exact hb1)
    rw [← e] at h2
    have h3 : (2 : ℝ) ^ 610 = 1024 * 2 ^ 600 := by rw [show 610 = 10 + 600 by norm_num, pow_add]; norm_num
    rw [h3]; linarith only [h2, hb0, hb1]
  obtain ⟨-, o2⟩ := kq_quot (R := val R * val B) hD1 (by linarith only [hD2]) en el ed edl ez' eR'
    er1' er2' er'
  refine ⟨fz, fR, fr, hRa, hrb, kq_head hD1 en ed ez', ?_⟩
  have eRr : val R * val B * (val r * i) = val R * val r := by linear_combination (val R * val r) * hib
  rw [eRr] at o2
  linarith only [o2]

end Mathri.Atan2
