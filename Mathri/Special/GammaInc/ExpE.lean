/-
The exponent over `a`: `x/a - 1 - log(x/a)` (`expT`) as a pair (`ePair`), in both forms, within `2^-62` of its size: for `1 ≤ a ≤ 2^498`,
`0 < x ≤ 2^498`, `x = xs·2^k` and `xs/a` in the cell `i` of the logarithm's table.
-/
module

public import Mathri.Special.GammaInc.ExpReal
public import Mathri.Special.GammaInc.LogKer
public import Mathri.Special.GammaInc.ExpZero
public import Mathri.Special.GammaInc.SumKer
public import Mathri.Special.GammaInc.LogTab
public import Mathri.Special.GammaInc.Quot
import Mathri.Real.Exp2
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem zPair_near (b : Bool) {ρ : ℝ} {y l : Binary64} {l' : ℝ} (r1 : 1 / 2 ^ 60 ≤ ρ) (r2 : ρ ≤ 86 / 10000) (fy : Fin64 y) (fl : Fin64 l)
    (hy : |val y| ≤ ρ) (hy' : |val y| = ρ ∨ ∃ k : ℤ, val y * 2 ^ 70 = k) (hl : |l'| ≤ 12 / 2 ^ 48 * ρ) (hl' : |val l - l'| ≤ 1 / 2 ^ 93 * ρ) :
    Fin64 (zPair b y l).1 ∧ Fin64 (zPair b y l).2 ∧ |val (zPair b y l).1| ≤ 51 / 100 * ρ ^ 2 ∧ |val (zPair b y l).2| ≤ 1 / 2 ^ 44 * ρ ^ 2 ∧
      |val (zPair b y l).1 + val (zPair b y l).2 - lgr (val y + l')| ≤
        4 / 5 * (1 / 2 ^ 66) * ρ ^ 2 + 1 / 3 * |l'| * ρ ^ 3 + 3 * l' ^ 2 + 1 / 2 ^ 45 * |l'| * ρ := by
  cases b
  · exact gkN_near r1 r2 fy fl hy hy' hl hl'
  · exact gkF_near r1 r2 fy fl hy hy' hl hl'

/-- `log 2`, the first word with zeros at the end. -/
def l2H : ℕ := 4604418534313441280
def l2L : ℕ := 4408728642709317424

private theorem l2_vals : Fin64 (SL.word l2H) ∧ Fin64 (SL.word l2L) ∧ val (SL.word l2H) = (3048493539143 / 4398046511104) ∧ val (SL.word l2L) = (544487923021427 / 9903520314283042199192993792) := by
  have a := of_decodes (w := l2H) (q := (3048493539143 / 4398046511104)) (by decide +kernel)
  have c := of_decodes (w := l2L) (q := (544487923021427 / 9903520314283042199192993792)) (by decide +kernel)
  push_cast at a c
  exact ⟨a.1, c.1, a.2, c.2⟩

/-- `k·log 2`. -/
theorem kl_near {kd : Binary64} {k : ℤ} (fk : Fin64 kd) (vk : val kd = k) (hk : |k| ≤ 1200) :
    Fin64 (kd * SL.word l2H) ∧ Fin64 (kd * SL.word l2L) ∧ |val (kd * SL.word l2H)| ≤ 2 ^ 10 ∧ |k * Real.log 2 - val (kd * SL.word l2H)| ≤ 1 / 2 ^ 33 ∧
      |val (kd * SL.word l2L) - (k * Real.log 2 - val (kd * SL.word l2H))| ≤ 1 / 2 ^ 85 ∧
      (k = 0 → val (kd * SL.word l2H) = 0 ∧ val (kd * SL.word l2L) = 0) := by
  obtain ⟨fH, fL, vH, vL⟩ := l2_vals
  have hk' : |(k : ℝ)| ≤ 1200 := by rw [← Int.cast_abs]; exact_mod_cast hk
  have eH : OnGrid (val kd * val (SL.word l2H)) := by
    refine ⟨k * 3048493539143, -42, ?_, ?_, by norm_num⟩
    · rw [vk, vH]; push_cast; norm_num; ring
    · rw [abs_mul]; have := abs_nonneg k; rw [abs_of_pos (by norm_num : (0 : ℤ) < 3048493539143)]; omega
  have bH : |val kd * val (SL.word l2H)| ≤ 2 ^ 10 := by
    rw [vk, vH, abs_mul]; exact (mul_le_mul_of_nonneg_right hk' (abs_nonneg _)).trans (by norm_num)
  obtain ⟨f1, v1⟩ := mul_ok fk fH (bH.trans (by norm_num))
  rw [roundAt_of_onGrid eH] at v1
  have bL : |val kd * val (SL.word l2L)| ≤ 1200 * (544487923021427 / 9903520314283042199192993792) := by
    rw [vk, vL, abs_mul]; exact (mul_le_mul_of_nonneg_right hk' (abs_nonneg _)).trans (by norm_num)
  obtain ⟨f2, v2, e2⟩ := op_mul fk fL (bL.trans (by norm_num))
  have l2 : |Real.log 2 - ((3048493539143 / 4398046511104) + (544487923021427 / 9903520314283042199192993792))| ≤ 1 / 2 ^ 97 := by
    obtain ⟨p1, p2⟩ := Mathri.Real.ln2_mem
    unfold Mathri.Real.ln2Lo at p1; unfold Mathri.Real.ln2Hi at p2
    push_cast at p1 p2
    exact abs_le.2 ⟨by linarith only [p1], by linarith only [p2]⟩
  have d : |k * Real.log 2 - val (kd * SL.word l2H) - val kd * val (SL.word l2L)| ≤ 1200 * (1 / 2 ^ 97) := by
    rw [v1, vk, vH, vL, show (k : ℝ) * Real.log 2 - k * (3048493539143 / 4398046511104) - k * (544487923021427 / 9903520314283042199192993792) = k * (Real.log 2 - ((3048493539143 / 4398046511104) + (544487923021427 / 9903520314283042199192993792))) by ring, abs_mul]
    exact mul_le_mul hk' l2 (abs_nonneg _) (by norm_num)
  refine ⟨f1, f2, by rw [v1]; exact bH, ?_, ?_, fun h => ?_⟩
  · have := abs_add_le (k * Real.log 2 - val (kd * SL.word l2H) - val kd * val (SL.word l2L)) (val kd * val (SL.word l2L))
    rw [sub_add_cancel] at this
    have n : (1200 : ℝ) * (1 / 2 ^ 97) + 1200 * (544487923021427 / 9903520314283042199192993792) ≤ 1 / 2 ^ 33 := by norm_num
    linarith only [this, d, bL, n]
  · have := abs_sub (val (kd * SL.word l2L) - val kd * val (SL.word l2L)) (k * Real.log 2 - val (kd * SL.word l2H) - val kd * val (SL.word l2L))
    rw [sub_sub_sub_cancel_right] at this
    have n : (1 : ℝ) / 2 ^ 53 * (1200 * (544487923021427 / 9903520314283042199192993792)) + 1 / 2 ^ 1000 + 1200 * (1 / 2 ^ 97) ≤ 1 / 2 ^ 85 := by norm_num
    have m := mul_le_mul_of_nonneg_left bL (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, d, e2, m, n]
  · rw [h, Int.cast_zero] at vk
    refine ⟨by rw [v1, vk, zero_mul], ?_⟩
    rw [v2, vk, zero_mul]; exact roundAt_of_onGrid onGrid_zero

/-- The exponent over `a`: `xs = x·2^-k`, `kd = k`, `i` the row of the table. -/
def ePair (b : Bool) (a ia x xs kd : Binary64) (i : ℕ) : Binary64 × Binary64 :=
  let ci := SL.word 4607182418800017408 - tlV i
  let d := quot b (xs - a) a ia
  let r := rPair b (tlV i) ci d.1 d.2
  let z := zPair b r.1 r.2
  let e := t2s x (-xs)
  let f := quot2 b e.1 e.2 a ia
  sPair b f.1 f.2 (kd * SL.word l2H) (kd * SL.word l2L) (tlH i) (tlL i) ci d.1 d.2 z.1 z.2

/-- The conditions of the reduction. -/
structure ERed (a ia x xs kd : Binary64) (i : ℕ) (k : ℤ) : Prop where
  fa : Fin64 a
  fi : Fin64 ia
  fx : Fin64 x
  fs : Fin64 xs
  fk : Fin64 kd
  a1 : 1 ≤ val a
  a2 : val a ≤ 2 ^ 498
  hi : val ia = Model.roundAt fmt (1 / val a)
  x0 : 0 < val x
  x2 : val x ≤ 2 ^ 498
  hx : val x = val xs * 2 ^ k
  vk : val kd = k
  hk : |k| ≤ 1200
  i64 : i < 64
  c1 : (dq (tlC + i * 2 ^ 46) : ℝ) - 1 / 2 ^ 40 ≤ val xs / val a
  c2 : val xs / val a ≤ (dq (tlC + (i + 1) * 2 ^ 46) : ℝ) + 1 / 2 ^ 40

/-- `1 - iv` is exact. -/
theorem ci_near {i : ℕ} (hi : i < 64) : Fin64 (SL.word 4607182418800017408 - tlV i) ∧ val (SL.word 4607182418800017408 - tlV i) = 1 - val (tlV i) ∧
    (∃ k : ℤ, val (tlV i) * 2 ^ 9 = k) ∧ ∃ k : ℤ, (1 - val (tlV i)) * 2 ^ 9 = k := by
  obtain ⟨f, -, -, ⟨n, n0, hn⟩, -, h2, -⟩ := tl_row hi
  obtain ⟨f1, v1⟩ := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel)
  change Fin64 (SL.word 4607182418800017408) at f1
  change val (SL.word 4607182418800017408) = _ at v1
  rw [Rat.cast_one] at v1
  have hn' : (n : ℝ) ≤ 768 := by rw [hn] at h2; linarith only [h2]
  have hn2 : n ≤ 768 := by exact_mod_cast hn'
  have g : OnGrid (val (SL.word 4607182418800017408) - val (tlV i)) := by
    refine ⟨512 - n, -9, ?_, ?_, by norm_num⟩
    · rw [v1, hn]; push_cast; norm_num; ring
    · rw [abs_lt]; constructor <;> omega
  obtain ⟨f2, v2⟩ := sub_ex f1 f g (by rw [v1, hn, abs_le]; constructor <;> linarith only [hn', Nat.cast_nonneg (α := ℝ) n])
  exact ⟨f2, by rw [v2, v1], ⟨n, by rw [hn]; push_cast; norm_num⟩, ⟨512 - n, by rw [hn]; push_cast; norm_num; ring⟩⟩

/-- What all cases share: `d`, the table, and the split of `T`. -/
private theorem parts (_b : Bool) {a ia x xs kd : Binary64} {i : ℕ} {k : ℤ} (H : ERed a ia x xs kd i k) :
    Fin64 (xs - a) ∧ val (xs - a) = val xs - val a ∧ -(31 / 100) ≤ val (xs - a) / val a ∧ val (xs - a) / val a ≤ 43 / 100 ∧
      val xs / val a = 1 + val (xs - a) / val a ∧
      |val (tlV i) * (1 + val (xs - a) / val a) - 1| ≤ 85 / 10000 ∧
      (val (tlV i) = 1 ∧ val (tlH i) = 0 ∧ val (tlL i) = 0 ∨ 38 / 10000 ≤ |val (xs - a) / val a|) ∧
      val x / val a = (1 + val (xs - a) / val a) * 2 ^ k ∧
      expT (val x / val a) = (val x - val xs) / val a - k * Real.log 2 + (1 - val (tlV i) + Real.log (val (tlV i))) +
        (1 - val (tlV i)) * (val (xs - a) / val a) + lgr (-(1 - val (tlV i)) + val (tlV i) * (val (xs - a) / val a)) := by
  have a0 : 0 < val a := lt_of_lt_of_le one_pos H.a1
  obtain ⟨-, -, -, -, v1, -, -, -, -, -, cell⟩ := tl_row H.i64
  obtain ⟨c1, c2, c3, c4⟩ := cell _ H.c1 H.c2
  have x1 : 69 / 100 * val a ≤ val xs := by rwa [le_div_iff₀ a0] at c2
  have x2 : val xs ≤ 143 / 100 * val a := by rwa [div_le_iff₀ a0] at c3
  have st := sterbenz (onGrid_val H.fs) (onGrid_val H.fa) (by linarith only [x1, x2, a0]) (by linarith only [x1, x2, a0])
  have fd := sub_fin H.fs H.fa (le_trans (abs_le.2 ⟨by linarith only [x1, a0], by linarith only [x2, H.a2, a0]⟩ :
    |val xs - val a| ≤ val a) (H.a2.trans (le_trans (pow_le_pow_right₀ one_le_two (by norm_num)) big900)))
  have vd := (sub_val fd).trans st
  have e : val xs / val a = 1 + val (xs - a) / val a := by rw [vd]; field_simp; ring
  rw [e] at c1 c2 c3 c4
  have ex : val x / val a = (1 + val (xs - a) / val a) * 2 ^ k := by rw [← e, H.hx]; ring
  refine ⟨fd, vd, by linarith only [c2], by linarith only [c3], e, c1, ?_, ex, ?_⟩
  · rwa [show 1 + val (xs - a) / val a - 1 = val (xs - a) / val a by ring] at c4
  · rw [expT_split (d := val (xs - a) / val a) (iv := val (tlV i)) (by linarith only [c2]) (by linarith only [v1]) ex, sub_div, ← e]

/-- The last pair in the central cell. -/
private theorem z_centre (b : Bool) {iv ci dh dl : Binary64} {D : ℝ} (f1 : Fin64 iv) (f2 : Fin64 ci) (f3 : Fin64 dh) (f4 : Fin64 dl)
    (h1 : val iv = 1) (h2 : val ci = 0) (D1 : 1 / 2 ^ 54 ≤ |D|) (D2 : |D| ≤ 85 / 10000) (h3 : |D - val dh| ≤ 202 / 100 * (1 / 2 ^ 53) * |D|)
    (h4 : |val dl - (D - val dh)| ≤ 5 / 8 * (1 / 2 ^ 102) * |D|) :
    let r := rPair b iv ci dh dl
    let z := zPair b r.1 r.2
    Fin64 r.1 ∧ Fin64 r.2 ∧ Fin64 z.1 ∧ Fin64 z.2 ∧ |val z.1| ≤ 51 / 100 * |val r.1| ^ 2 ∧ |val z.2| ≤ 1 / 2 ^ 44 * |val r.1| ^ 2 ∧
      |val r.1| ≤ (1 + 1 / 2 ^ 48) * |D| ∧ (1 - 1 / 2 ^ 48) * |D| ≤ |val r.1| ∧ (1 - 1 / 2 ^ 49) * |val r.1| ≤ |val dh| ∧ |val dh| ≤ (1 + 1 / 2 ^ 49) * |val r.1| ∧
      |val z.1 + val z.2 - lgr D| ≤ 15 / 16 * (1 / 2 ^ 62) * (D ^ 2 * (1 / 2 - D / 3)) := by
  intro r z
  have d0 := abs_nonneg D
  have h0 := abs_nonneg (val dh)
  have e1 : |val dh| ≤ (1 + 9 / 2 ^ 55) * |D| := by
    have := abs_sub_abs_le_abs_sub (val dh) D; rw [abs_sub_comm (val dh)] at this; linarith only [this, h3, d0]
  have e2 : (1 - 9 / 2 ^ 55) * |D| ≤ |val dh| := by
    have := abs_sub_abs_le_abs_sub D (val dh); linarith only [this, h3, d0]
  have e3 : |D| ≤ (1 + 1 / 2 ^ 51) * |val dh| := by
    have k := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 51)
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ (1 + 1 / 2 ^ 51) * (1 - 9 / 2 ^ 55)) d0
    linarith only [k, k2]
  obtain ⟨g1, g2, m1, m2, m3, m4⟩ := rPair_centre b f1 f2 f3 f4 h1 h2 rfl
    (by have k := mul_le_mul_of_nonneg_left D1 (by norm_num : (0 : ℝ) ≤ 1 - 9 / 2 ^ 55); exact le_trans (by norm_num) (k.trans e2))
    (e1.trans ((mul_le_mul_of_nonneg_left D2 (by positivity)).trans (by norm_num)))
    (h3.trans (by have k := mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ 202 / 100 * (1 / 2 ^ 53)); have k2 := mul_le_mul_of_nonneg_right (by norm_num : (202 : ℝ) / 100 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 51) ≤ 9 / 2 ^ 55) h0; linarith only [k, k2]))
    (h4.trans (by have k := mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ 5 / 8 * (1 / 2 ^ 102)); have k2 := mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) / 8 * (1 / 2 ^ 102) * (1 + 1 / 2 ^ 51) ≤ 1 / 2 ^ 102) h0; linarith only [k, k2]))
  rw [show val dh + (D - val dh) = D by ring] at m3 m4
  change |val r.1| ≤ _ at m1
  change _ ≤ |val r.1| at m2
  change |D - val r.1| ≤ _ at m3
  change |val r.2 - (D - val r.1)| ≤ _ at m4
  have p0 := abs_nonneg (val r.1)
  have m5 : |val dh| ≤ (1 + 1 / 2 ^ 49) * |val r.1| := by
    have k := mul_le_mul_of_nonneg_left m2 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 49)
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ (1 + 1 / 2 ^ 49) * (1 - 1 / 2 ^ 50)) h0
    linarith only [k, k2]
  have m6 : (1 - 1 / 2 ^ 49) * |val r.1| ≤ |val dh| := by
    have k := mul_le_mul_of_nonneg_left m1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 49)
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (1 - (1 : ℝ) / 2 ^ 49) * (1 + 1 / 2 ^ 50) ≤ 1) h0
    linarith only [k, k2]
  have m7 : |val r.1| ≤ (1 + 1 / 2 ^ 48) * |D| := by
    have k := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 50)
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (1 + (1 : ℝ) / 2 ^ 50) * (1 + 9 / 2 ^ 55) ≤ 1 + 1 / 2 ^ 48) d0
    linarith only [m1, k, k2]
  have m8 : (1 - 1 / 2 ^ 48) * |D| ≤ |val r.1| := by
    have k := mul_le_mul_of_nonneg_left e2 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 50)
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) - 1 / 2 ^ 48 ≤ (1 - 1 / 2 ^ 50) * (1 - 9 / 2 ^ 55)) d0
    linarith only [m2, k, k2]
  have l1 : |D - val r.1| ≤ 1 / 2 ^ 49 * |val r.1| := by
    have k := mul_le_mul_of_nonneg_left m5 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50)
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 50 * (1 + 1 / 2 ^ 49) ≤ 1 / 2 ^ 49) p0
    linarith only [m3, k, k2]
  have ρ2 : |val r.1| ≤ 86 / 10000 := m7.trans ((mul_le_mul_of_nonneg_left D2 (by positivity)).trans (by norm_num))
  obtain ⟨g3, g4, n1, n2, n3⟩ := zPair_near b (y := r.1) (l := r.2) (l' := D - val r.1)
    (by have k := mul_le_mul_of_nonneg_left D1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 48); exact le_trans (by norm_num) (k.trans m8))
    ρ2 g1 g2 le_rfl (.inl rfl) (l1.trans (mul_le_mul_of_nonneg_right (by norm_num) p0))
    (by have k := mul_le_mul_of_nonneg_left m5 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
        have k2 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 100 * (1 + 1 / 2 ^ 49) ≤ 1 / 2 ^ 93) p0
        linarith only [m4, k, k2])
  rw [show val r.1 + (D - val r.1) = D by ring] at n3
  refine ⟨g1, g2, g3, g4, n1, n2, m7, m8, m6, m5, n3.trans ?_⟩
  generalize |val r.1| = ρ at *
  have q1 : 1 / 3 * |D - val r.1| * ρ ^ 3 ≤ 1 / 3 * (1 / 2 ^ 49) * (7396 / 10 ^ 8) * ρ ^ 2 := by
    have k := mul_le_mul_of_nonneg_right l1 (by positivity : 0 ≤ ρ ^ 3)
    have k2 : ρ ^ 2 ≤ 7396 / 10 ^ 8 := (pow_le_pow_left₀ p0 ρ2 2).trans (by norm_num)
    have k3 := mul_le_mul_of_nonneg_left k2 (sq_nonneg ρ)
    linarith only [k, k3]
  have q2 : (D - val r.1) ^ 2 ≤ 1 / 2 ^ 98 * ρ ^ 2 := by
    rw [← sq_abs]; refine (pow_le_pow_left₀ (abs_nonneg _) l1 2).trans (le_of_eq ?_); ring
  have q3 : 1 / 2 ^ 45 * |D - val r.1| * ρ ≤ 1 / 2 ^ 94 * ρ ^ 2 := by
    have k := mul_le_mul_of_nonneg_right l1 p0
    linarith only [k]
  have q4 : ρ ^ 2 ≤ (1 + 1 / 2 ^ 46) * D ^ 2 := by
    have k := pow_le_pow_left₀ p0 m7 2
    rw [mul_pow, sq_abs] at k
    exact k.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  have q5 : D ^ 2 * (497 / 1000) ≤ D ^ 2 * (1 / 2 - D / 3) := mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 D2).2]) (sq_nonneg _)
  have q6 := mul_le_mul_of_nonneg_left q4 (by positivity : (0 : ℝ) ≤ 4 / 5 * (1 / 2 ^ 66) + 1 / 3 * (1 / 2 ^ 49) * (7396 / 10 ^ 8) + 3 * (1 / 2 ^ 98) + 1 / 2 ^ 94)
  have q7 := mul_le_mul_of_nonneg_right (by norm_num : ((4 : ℝ) / 5 * (1 / 2 ^ 66) + 1 / 3 * (1 / 2 ^ 49) * (7396 / 10 ^ 8) + 3 * (1 / 2 ^ 98) + 1 / 2 ^ 94) * (1 + 1 / 2 ^ 46) ≤
    15 / 16 * (1 / 2 ^ 62) * (497 / 1000)) (sq_nonneg D)
  linarith only [q1, q2, q3, q5, q6, q7]

/-- `(|D|·(1/2 - D/3))` outside the central cell. -/
private theorem far_low {D : ℝ} (h1 : 38 / 10000 ≤ |D|) (_h2 : -(31 / 100) ≤ D) (h3 : D ≤ 43 / 100) :
    189 / 100000 * |D| ≤ D ^ 2 * (1 / 2 - D / 3) ∧ 718 / 10 ^ 8 ≤ D ^ 2 * (1 / 2 - D / 3) := by
  have k : 189 / 100000 ≤ |D| * (1 / 2 - D / 3) := by
    rcases le_total 0 D with h | h
    · rw [abs_of_nonneg h] at *
      have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)
      linarith only [this, h1, h3]
    · rw [abs_of_nonpos h] at *
      have := mul_nonneg (neg_nonneg.2 h) (neg_nonneg.2 h)
      linarith only [this, h1]
  have e : D ^ 2 * (1 / 2 - D / 3) = |D| * (|D| * (1 / 2 - D / 3)) := by rw [← sq_abs D]; ring
  have m := mul_le_mul_of_nonneg_left k (abs_nonneg D)
  rw [e]
  have k2 : 189 / 100000 * (38 / 10000) ≤ 189 / 100000 * |D| := by linarith only [h1]
  refine ⟨by linarith only [m], ?_⟩
  -- the least value is at `|D| = 0.0038`
  rcases le_total 0 D with h | h
  · rw [abs_of_nonneg h] at *
    have a := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)
    have c : 0 ≤ (D - 38 / 10000) * (D * (1 / 2 - D / 3)) := mul_nonneg (sub_nonneg.2 h1) (by linarith only [k])
    have k3 : 4987 / 10000 * (38 / 10000) ≤ D * (1 / 2 - D / 3) := by linarith only [a, h1, h3]
    linarith only [c, k3]
  · rw [abs_of_nonpos h] at *
    have a := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)
    have c : 0 ≤ -D * (-D * -D) := mul_nonneg (neg_nonneg.2 h) (mul_nonneg (neg_nonneg.2 h) (neg_nonneg.2 h))
    linarith only [a, c, h1]

/-- Rounding keeps the multiples of `2^-70`. -/
private theorem rn_grid70 {z : ℝ} (h : ∃ k : ℤ, z * 2 ^ 70 = k) : ∃ k : ℤ, Model.roundAt fmt z * 2 ^ 70 = k := by
  rcases le_or_gt (1 / 2 ^ 18) |Model.roundAt fmt z| with h1 | h1
  · exact grid_of_ge (onGrid_roundAt z) (j := 18) h1
  · obtain ⟨k, hk⟩ := h
    have e := rerr z
    have a := abs_sub_abs_le_abs_sub z (Model.roundAt fmt z)
    rw [abs_sub_comm] at a
    have b : |z| < 1 / 2 ^ 17 := by
      have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 20 := by norm_num
      have n2 : (1 : ℝ) / 2 ^ 53 ≤ 1 / 4 := by norm_num
      have n3 := mul_le_mul_of_nonneg_right n2 (abs_nonneg z)
      have n4 : ((1 : ℝ) / 2 ^ 18 + 1 / 2 ^ 20) * (4 / 3) ≤ 1 / 2 ^ 17 := by norm_num
      linarith only [e, a, h1, n, n3, n4]
    have kb : |(k : ℝ)| < 2 ^ 53 := by
      rw [← hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 70)]
      have := mul_lt_mul_of_pos_right b (by positivity : (0 : ℝ) < 2 ^ 70)
      exact this.trans_le (by norm_num)
    have g : OnGrid z := ⟨k, -70, by rw [← hk, mul_assoc, show ((2 : ℝ) ^ 70 * 2 ^ (-70 : ℤ)) = 1 by norm_num, mul_one],
      by rw [← Int.cast_abs] at kb; exact_mod_cast kb, by norm_num⟩
    exact ⟨k, by rw [roundAt_of_onGrid g, hk]⟩

/-- The last pair in another cell. -/
private theorem z_other (b : Bool) {iv ci dh dl : Binary64} {D : ℝ} (f1 : Fin64 iv) (f2 : Fin64 ci) (f3 : Fin64 dh) (f4 : Fin64 dl)
    (h1 : 7 / 10 ≤ val iv) (h1' : val iv ≤ 3 / 2) (h2 : val ci = 1 - val iv) (g1 : ∃ k : ℤ, val iv * 2 ^ 9 = k) (g2 : ∃ k : ℤ, val ci * 2 ^ 9 = k)
    (hc : |val ci| ≤ 42 / 100) (hr : |val iv * (1 + D) - 1| ≤ 85 / 10000)
    (D1 : 38 / 10000 ≤ |D|) (D2 : -(31 / 100) ≤ D) (D3 : D ≤ 43 / 100) (h3 : |D - val dh| ≤ 202 / 100 * (1 / 2 ^ 53) * |D|)
    (h4 : |val dl - (D - val dh)| ≤ 5 / 8 * (1 / 2 ^ 102) * |D|) :
    let r := rPair b iv ci dh dl
    let z := zPair b r.1 r.2
    Fin64 r.1 ∧ Fin64 r.2 ∧ Fin64 z.1 ∧ Fin64 z.2 ∧ |val z.1| ≤ 51 / 100 * (86 / 10000) ^ 2 ∧ |val z.2| ≤ 1 / 2 ^ 44 * (86 / 10000) ^ 2 ∧
      |val z.1 + val z.2 - lgr (-(1 - val iv) + val iv * D)| ≤ 15 / 16 * (1 / 2 ^ 62) * (D ^ 2 * (1 / 2 - D / 3)) ∧
      |val z.1 + val z.2 - lgr (-(1 - val iv) + val iv * D)| ≤ 1 / 2 ^ 70 := by
  intro r z
  have d0 := abs_nonneg D
  have D4 : |D| ≤ 43 / 100 := abs_le.2 ⟨by linarith only [D2], D3⟩
  have e1 : |val dh| ≤ (1 + 1 / 2 ^ 50) * |D| := by
    have := abs_sub_abs_le_abs_sub (val dh) D; rw [abs_sub_comm (val dh)] at this
    have k := mul_le_mul_of_nonneg_right (by norm_num : (202 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1 / 2 ^ 50) d0
    linarith only [this, h3, k]
  have e2 : (1 - 1 / 2 ^ 50) * |D| ≤ |val dh| := by
    have := abs_sub_abs_le_abs_sub D (val dh)
    have k := mul_le_mul_of_nonneg_right (by norm_num : (202 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1 / 2 ^ 50) d0
    linarith only [this, h3, k]
  have iv0 : 0 ≤ val iv := by linarith only [h1]
  have aiv : |val iv| = val iv := abs_of_nonneg iv0
  have dh2 : |val dh| ≤ 1 / 2 := e1.trans ((mul_le_mul_of_nonneg_left D4 (by positivity)).trans (by norm_num))
  have dg : ∃ k : ℤ, val dh * 2 ^ 61 = k := grid_of_ge (onGrid_val f3) (j := 9)
    (by have k := mul_le_mul_of_nonneg_left D1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 50); exact le_trans (by norm_num) (k.trans e2))
  obtain ⟨g3, g4, m⟩ := rPair_other b f1 f2 f3 f4 (by rw [aiv]; linarith only [h1']) (hc.trans (by norm_num)) dh2 g1 g2 dg
    (h3.trans ((mul_le_mul_of_nonneg_left D4 (by positivity)).trans (by norm_num)))
    (h4.trans ((mul_le_mul_of_nonneg_left D4 (by positivity)).trans (by norm_num)))
  -- `r` and its leading part
  set R := -(1 - val iv) + val iv * D with hR
  have eR : val iv * (1 + D) - 1 = R := by rw [hR]; ring
  rw [eR] at hr
  have eT : -val ci + val iv * (val dh + (D - val dh)) = R := by rw [h2, hR]; ring
  rw [eT] at m
  change Fin64 r.1 at g3
  change Fin64 r.2 at g4
  change |val r.2 - (R - val r.1)| ≤ _ at m
  have v : r.1 = -ci + iv * dh := rPair_hi b iv ci dh dl
  have pb : |val iv * val dh| ≤ 3 / 2 * ((1 + 1 / 2 ^ 50) * |D|) := by
    rw [abs_mul, aiv]; exact mul_le_mul h1' e1 (abs_nonneg _) (by norm_num)
  obtain ⟨fp, vp, ep⟩ := op_mul f1 f3 (pb.trans (by
    have := mul_le_mul_of_nonneg_left D4 (by positivity : (0 : ℝ) ≤ 3 / 2 * (1 + 1 / 2 ^ 50)); exact le_trans (by linarith only [this]) (by norm_num : (3 : ℝ) / 2 * (1 + 1 / 2 ^ 50) * (43 / 100) ≤ 2 ^ 1000)))
  have vc : val (-ci) = -val ci := val_neg f2
  have w1 : |val iv * (D - val dh)| ≤ 3 / 2 * (202 / 100 * (1 / 2 ^ 53) * |D|) := by
    rw [abs_mul, aiv]; exact mul_le_mul h1' h3 (abs_nonneg _) (by norm_num)
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * |D| := by
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left D1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900))
  have s1 : |val (-ci) + val (iv * dh) - R| ≤ 1 / 2 ^ 50 * |D| := by
    rw [vc, show -val ci + val (iv * dh) - R = (val (iv * dh) - val iv * val dh) + -(val iv * (D - val dh)) by rw [← eT]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have k := mul_le_mul_of_nonneg_left pb (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 * (3 / 2 * (1 + 1 / 2 ^ 50)) + 1 / 2 ^ 900 + 3 / 2 * (202 / 100 * (1 / 2 ^ 53)) ≤ 1 / 2 ^ 50) d0
    linarith only [ep, w1, k, k2, tiny]
  have s2 : |val (-ci) + val (iv * dh)| ≤ 851 / 100000 := by
    have := abs_le_of_sub s1
    have k := mul_le_mul_of_nonneg_left D4 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50)
    have k2 : (1 : ℝ) / 2 ^ 50 * (43 / 100) ≤ 1 / 100000 := by norm_num
    linarith only [this, k, k2, hr]
  obtain ⟨-, vr, er⟩ := op_add (neg_fin f2) fp (s2.trans (by norm_num))
  rw [← v] at er vr
  have l1 : |R - val r.1| ≤ 7 / 2 ^ 53 * |D| := by
    have := abs_add_le (val r.1 - (val (-ci) + val (iv * dh))) (val (-ci) + val (iv * dh) - R)
    rw [sub_add_sub_cancel, abs_sub_comm] at this
    have s3 : |val (-ci) + val (iv * dh) - R| ≤ 3 / 2 * (1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) + 202 / 100 * (1 / 2 ^ 53)) * |D| + 1 / 2 ^ 900 * |D| := by
      rw [vc, show -val ci + val (iv * dh) - R = (val (iv * dh) - val iv * val dh) + -(val iv * (D - val dh)) by rw [← eT]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      have k := mul_le_mul_of_nonneg_left pb (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [ep, w1, k, tiny]
    have k := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have k2 := mul_le_mul_of_nonneg_left D1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53 * (224 / 100))
    have k3 := mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) / 2 * (1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) + 202 / 100 * (1 / 2 ^ 53)) + 2 * (1 / 2 ^ 900) + 1 / 2 ^ 53 * (224 / 100) ≤ 7 / 2 ^ 53) d0
    linarith only [this, er, s3, k, k2, k3, tiny]
  have l2 : |R - val r.1| ≤ 12 / 2 ^ 48 * (86 / 10000) := l1.trans ((mul_le_mul_of_nonneg_left D4 (by positivity)).trans (by norm_num))
  have ρ1 : |val r.1| ≤ 86 / 10000 := by
    have := abs_le_of_sub er
    have k := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have k2 : (1 : ℝ) / 2 ^ 53 * (851 / 100000) + 1 / 2 ^ 1000 ≤ 1 / 100000 := by norm_num
    linarith only [this, k, k2, s2]
  have rg : ∃ k : ℤ, val r.1 * 2 ^ 70 = k := by
    obtain ⟨n1, k1⟩ := g1
    obtain ⟨n2, k2⟩ := g2
    obtain ⟨n3, k3⟩ := dg
    obtain ⟨n4, k4⟩ := rn_grid70 (z := val iv * val dh) ⟨n1 * n3, by push_cast; rw [← k1, ← k3]; ring⟩
    rw [vr, vp]
    refine rn_grid70 ⟨-n2 * 2 ^ 61 + n4, ?_⟩
    push_cast; rw [← k2, ← k4, vc]; ring
  obtain ⟨g5, g6, n1, n2, n3⟩ := zPair_near b (y := r.1) (l := r.2) (l' := R - val r.1) (ρ := 86 / 10000) (by norm_num) le_rfl g3 g4 ρ1 (.inr rg) l2
    (m.trans (by norm_num))
  rw [show val r.1 + (R - val r.1) = R by ring] at n3
  obtain ⟨F1, F2⟩ := far_low D1 D2 D3
  have q2 : (R - val r.1) ^ 2 ≤ 1 / 2 ^ 90 * |D| := by
    rw [← sq_abs]
    have k := pow_le_pow_left₀ (abs_nonneg _) l1 2
    have k2 := mul_le_mul_of_nonneg_right D4 d0
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ (7 / 2 ^ 53) ^ 2)
    have k4 := mul_le_mul_of_nonneg_right (by norm_num : ((7 : ℝ) / 2 ^ 53) ^ 2 * (43 / 100) ≤ 1 / 2 ^ 90) d0
    linarith only [k, k3, k4]
  exact ⟨g3, g4, g5, g6, n1, n2, n3.trans (by linarith only [l1, q2, F1, F2, d0]), n3.trans (by linarith only [l1, q2, D4, d0])⟩

/-- The table's part of the sum. -/
private theorem sumIn_of {i : ℕ} (hi : i < 64) {dh dl zh zl : Binary64} {D : ℝ} (f4 : Fin64 dh) (f5 : Fin64 dl) (f6 : Fin64 zh) (f7 : Fin64 zl)
    (D4 : |D| ≤ 43 / 100) (hd : D = 0 ∧ val dh = 0 ∨ 1 / 2 ^ 54 ≤ |D|) (h3 : |D - val dh| ≤ 202 / 100 * (1 / 2 ^ 53) * |D|)
    (h4 : |val dl - (D - val dh)| ≤ 5 / 8 * (1 / 2 ^ 102) * |D|) (h6 : |val zh| ≤ 1 / 2 ^ 14) (h7 : |val zl| ≤ 1 / 2 ^ 57) :
    SumIn (tlH i) (tlL i) (SL.word 4607182418800017408 - tlV i) dh dl zh zl (1 - val (tlV i) + Real.log (val (tlV i)) - val (tlH i)) (D - val dh) := by
  obtain ⟨-, t1, t2, -, -, -, tc, b1, b2, tl, -⟩ := tl_row hi
  obtain ⟨fc, vc, -, gc⟩ := ci_near hi
  have d0 := abs_nonneg D
  have e1 : |val dh| ≤ (1 + 1 / 2 ^ 50) * |D| := by
    have := abs_sub_abs_le_abs_sub (val dh) D; rw [abs_sub_comm (val dh)] at this
    have k := mul_le_mul_of_nonneg_right (by norm_num : (202 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1 / 2 ^ 50) d0
    linarith only [this, h3, k]
  have k0 := abs_add_le (1 - val (tlV i) + Real.log (val (tlV i)) - (val (tlH i) + val (tlL i))) (val (tlL i))
  rw [show 1 - val (tlV i) + Real.log (val (tlV i)) - (val (tlH i) + val (tlL i)) + val (tlL i) = 1 - val (tlV i) + Real.log (val (tlV i)) - val (tlH i) by ring] at k0
  refine ⟨t1, t2, fc, f4, f5, f6, f7, b1, k0.trans ((add_le_add tl b2).trans (by norm_num)), ?_, by rw [vc]; exact tc.trans (by norm_num), by rw [vc]; exact gc,
    e1.trans ((mul_le_mul_of_nonneg_left D4 (by positivity)).trans (by norm_num)), ?_, h3.trans ((mul_le_mul_of_nonneg_left D4 (by positivity)).trans (by norm_num)),
    h4.trans ((mul_le_mul_of_nonneg_left D4 (by positivity)).trans (by norm_num)), h6, h7⟩
  · rw [abs_sub_comm, show 1 - val (tlV i) + Real.log (val (tlV i)) - val (tlH i) - val (tlL i) =
      1 - val (tlV i) + Real.log (val (tlV i)) - (val (tlH i) + val (tlL i)) by ring]
    exact tl.trans (by norm_num)
  · rcases hd with ⟨-, h⟩ | h
    · exact ⟨0, by rw [h]; simp⟩
    · have e2 : 1 / 2 ^ 62 ≤ |val dh| := by
        have := abs_sub_abs_le_abs_sub D (val dh)
        have k := mul_le_mul_of_nonneg_right (by norm_num : (202 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1 / 2) d0
        have n : (1 : ℝ) / 2 ^ 62 ≤ 1 / 2 * (1 / 2 ^ 54) := by norm_num
        linarith only [this, h3, k, h, n]
      exact grid_of_ge (onGrid_val f4) (j := 62) e2

/-- What `ci·d` and the last pair give outside `x = a·2^k`. -/
private theorem inner (b : Bool) {a ia x xs kd : Binary64} {i : ℕ} {k : ℤ} (H : ERed a ia x xs kd i k) (hne : val xs ≠ val a) :
    let ci := SL.word 4607182418800017408 - tlV i
    let d := quot b (xs - a) a ia
    let r := rPair b (tlV i) ci d.1 d.2
    let z := zPair b r.1 r.2
    let D := val (xs - a) / val a
    SumIn (tlH i) (tlL i) ci d.1 d.2 z.1 z.2 (1 - val (tlV i) + Real.log (val (tlV i)) - val (tlH i)) (D - val d.1) ∧
      |val z.1 + val z.2 - lgr (-(1 - val (tlV i)) + val (tlV i) * D)| ≤ 15 / 16 * (1 / 2 ^ 62) * (D ^ 2 * (1 / 2 - D / 3)) ∧
      |val z.1 + val z.2 - lgr (-(1 - val (tlV i)) + val (tlV i) * D)| ≤ 1 / 2 ^ 70 ∧
      (val (tlV i) = 1 ∧ val (tlH i) = 0 ∧ val (tlL i) = 0 → ∃ ρ : ℝ, 1 / 2 ^ 60 ≤ ρ ∧ ρ ≤ 86 / 10000 ∧ ρ ^ 2 ≤ (1 + 1 / 2 ^ 46) * D ^ 2 ∧
        |val d.1| ≤ (1 + 1 / 2 ^ 49) * ρ ∧ (1 - 1 / 2 ^ 49) * ρ ≤ |val d.1| ∧ |val d.2| ≤ ρ ∧ |val z.1| ≤ ρ ^ 2 ∧ |val z.2| ≤ 1 / 2 ^ 44 * ρ ^ 2) := by
  intro ci d r z D
  have a0 : 0 < val a := lt_of_lt_of_le one_pos H.a1
  obtain ⟨fd, vd, D1, D2, eq, hr, hc, -, -⟩ := parts b H
  have sp := sep (onGrid_val H.fa) (onGrid_val H.fs) H.a1 (by
    have := (le_div_iff₀ a0).1 (show 69 / 100 ≤ val xs / val a by rw [eq]; linarith only [D1]); linarith only [this, a0]) hne
  rw [← vd] at sp
  have D4 : |D| ≤ 43 / 100 := abs_le.2 ⟨by linarith only [D1], D2⟩
  have D5 : 1 / 2 ^ 54 ≤ |D| := by simp only [D]; rw [abs_div, abs_of_pos a0, le_div_iff₀ a0]; exact sp
  have n2 : |val (xs - a)| ≤ 2 ^ 499 := by
    have : |val (xs - a)| = |D| * val a := by simp only [D]; rw [abs_div, abs_of_pos a0, div_mul_cancel₀ _ a0.ne']
    rw [this]; exact (mul_le_mul D4 H.a2 a0.le (by norm_num)).trans (by norm_num)
  obtain ⟨f1, f2, q1, q2, q3⟩ := quot_near b fd H.fa H.fi H.a1 (H.a2.trans (by norm_num)) H.hi
    (le_trans (mul_le_mul_of_nonneg_right (by norm_num) a0.le) sp) n2
  change Fin64 d.1 at f1
  change Fin64 d.2 at f2
  change |D - val d.1| ≤ 202 / 100 * (1 / 2 ^ 53) * |D| at q1
  change |val d.2 - (D - val d.1)| ≤ 5 / 8 * (1 / 2 ^ 102) * |D| at q2
  change |val d.2| ≤ 9 / 2 ^ 55 * |D| at q3
  obtain ⟨t0, -, -, -, v1, v2, tc, -, -, -, -⟩ := tl_row H.i64
  obtain ⟨fc, vc, gv, gc⟩ := ci_near H.i64
  by_cases hc0 : val (tlV i) = 1 ∧ val (tlH i) = 0 ∧ val (tlL i) = 0
  · obtain ⟨i1, i2, i3⟩ := hc0
    have D6 : |D| ≤ 85 / 10000 := by rwa [i1, one_mul, add_sub_cancel_left] at hr
    obtain ⟨-, -, g3, g4, n1, n2, m1, m2, m3, m4, W⟩ := z_centre b t0 fc f1 f2 i1 (by rw [vc, i1, sub_self]) D5 D6 q1 q2
    have d0 := abs_nonneg D
    have p0 := abs_nonneg (val r.1)
    have ρ2 : |val r.1| ≤ 86 / 10000 := m1.trans ((mul_le_mul_of_nonneg_left D6 (by positivity)).trans (by norm_num))
    have ρ3 : |val r.1| ^ 2 ≤ 7396 / 10 ^ 8 := (pow_le_pow_left₀ p0 ρ2 2).trans (by norm_num)
    refine ⟨sumIn_of H.i64 f1 f2 g3 g4 D4 (.inr D5) q1 q2 (n1.trans (by linarith only [ρ3])) (n2.trans ((mul_le_mul_of_nonneg_left ρ3 (by positivity)).trans (by norm_num))), ?_, ?_, fun _ => ?_⟩
    · rw [i1, sub_self, neg_zero, zero_add, one_mul]; exact W
    · rw [i1, sub_self, neg_zero, zero_add, one_mul]
      have k : D ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; exact (pow_le_pow_left₀ d0 D6 2).trans (by norm_num)
      have k2 : D ^ 2 * (1 / 2 - D / 3) ≤ 1 / 10000 * 1 := mul_le_mul k (by linarith only [D1]) (by linarith only [D2]) (by norm_num)
      exact W.trans (by linarith only [k2])
    · refine ⟨|val r.1|, ?_, ρ2, ?_, m4, m3, ?_, n1.trans (by linarith only [sq_nonneg |val r.1|]), n2⟩
      · have k := mul_le_mul_of_nonneg_left D5 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 48); exact le_trans (by norm_num) (k.trans m2)
      · have k := pow_le_pow_left₀ p0 m1 2
        rw [mul_pow, sq_abs D] at k
        exact k.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
      · have k := mul_le_mul_of_nonneg_right (by norm_num : (9 : ℝ) / 2 ^ 55 ≤ 1 - 1 / 2 ^ 48) d0
        exact q3.trans (k.trans m2)
  · obtain ⟨-, -, g3, g4, n1, n2, W, W2⟩ := z_other b t0 fc f1 f2 v1 v2 vc gv (by rw [vc]; exact gc) (by rw [vc]; exact tc) hr (hc.resolve_left hc0) D1 D2 q1 q2
    refine ⟨sumIn_of H.i64 f1 f2 g3 g4 D4 (.inr D5) q1 q2 (n1.trans (by norm_num)) (n2.trans (by norm_num)), W, W2, fun h => absurd h hc0⟩

/-- The absolute form of `inner`, for `x = a·2^k` too. -/
private theorem inner_abs (b : Bool) {a ia x xs kd : Binary64} {i : ℕ} {k : ℤ} (H : ERed a ia x xs kd i k) :
    let ci := SL.word 4607182418800017408 - tlV i
    let d := quot b (xs - a) a ia
    let r := rPair b (tlV i) ci d.1 d.2
    let z := zPair b r.1 r.2
    let D := val (xs - a) / val a
    SumIn (tlH i) (tlL i) ci d.1 d.2 z.1 z.2 (1 - val (tlV i) + Real.log (val (tlV i)) - val (tlH i)) (D - val d.1) ∧
      |val z.1 + val z.2 - lgr (-(1 - val (tlV i)) + val (tlV i) * D)| ≤ 1 / 2 ^ 70 := by
  by_cases hne : val xs = val a
  · intro ci d r z D
    obtain ⟨fd, vd, -, -, -, -, hc, -, -⟩ := parts b H
    rw [hne, sub_self] at vd
    have D0 : D = 0 := by simp only [D]; rw [vd, zero_div]
    obtain ⟨i1, -, -⟩ := hc.resolve_right (by rw [vd, zero_div, abs_zero]; norm_num)
    obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, -⟩ := quot_zero b fd (m := xs - a) fd H.fa H.fi H.a1 H.a2 vd vd
    change Fin64 d.1 at f1; change val d.1 = 0 at v1; change Fin64 d.2 at f2; change val d.2 = 0 at v2
    obtain ⟨t0, -⟩ := tl_row H.i64
    obtain ⟨fc, vc, -, -⟩ := ci_near H.i64
    obtain ⟨⟨g1, w1⟩, g2, w2⟩ := z_zero b t0 fc f1 f2 i1 (by rw [vc, i1, sub_self]) v1 v2
    change Fin64 z.1 at g1; change val z.1 = 0 at w1; change Fin64 z.2 at g2; change val z.2 = 0 at w2
    refine ⟨sumIn_of H.i64 f1 f2 g1 g2 (by rw [D0, abs_zero]; norm_num) (.inl ⟨D0, v1⟩) (by rw [D0, v1]; simp) (by rw [D0, v1, v2]; simp)
      (by rw [w1, abs_zero]; positivity) (by rw [w2, abs_zero]; positivity), ?_⟩
    rw [w1, w2, D0, i1]; unfold lgr; simp
  · obtain ⟨A, -, B, -⟩ := inner b H hne; exact ⟨A, B⟩

/-- The scale of the sum for `k ≠ 0`. -/
private theorem scale_ex {l D : ℝ} {k : ℤ} (h1 : -(31 / 100) ≤ D) (h2 : D ≤ 43 / 100) (hl : l = (1 + D) * 2 ^ k) (hk : k ≠ 0) (hu : l ≤ 2 ^ 498) :
    ∃ j : ℕ, j < 64 ∧ |l - (1 + D)| ≤ 1 / 2 * 2 ^ (8 * j) ∧ (2 : ℝ) ^ (8 * j) ≤ 6400 * expT l ∧ 4 / 100 ≤ expT l := by
  have p : 0 < 1 + D := by linarith only [h1]
  have l0 : 0 < l := by rw [hl]; positivity
  have far : 4 / 100 ≤ expT l := expT_far l0 (by
    rcases lt_or_gt_of_ne hk with h | h
    · left
      have e : (2 : ℝ) ^ k ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      have := mul_le_mul_of_nonneg_left e p.le
      rw [← hl, zpow_neg_one] at this; linarith only [this, h2]
    · right
      have e : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two (by omega)
      have := mul_le_mul_of_nonneg_left e p.le
      rw [← hl, zpow_one] at this; linarith only [this, h1])
  rcases lt_or_ge l 128 with h | h
  · exact ⟨1, by norm_num, by rw [abs_le]; constructor <;> norm_num <;> linarith only [h, h1, h2, l0], by norm_num; linarith only [far], far⟩
  · obtain ⟨n, n1, n2⟩ := exists_nat_pow_near (show 1 ≤ 2 * l by linarith only [h]) (show (1 : ℝ) < 256 by norm_num)
    have e : (2 : ℝ) ^ (8 * (n + 1)) = 256 ^ (n + 1) := by rw [pow_mul]; norm_num
    have T := expT_large (l := l) (by linarith only [h])
    have M : (2 : ℝ) ^ (8 * (n + 1)) ≤ 512 * l := by rw [e, pow_succ]; linarith only [n1]
    refine ⟨n + 1, ?_, ?_, by linarith only [M, T, h], far⟩
    · by_contra c
      have c1 : (2 : ℝ) ^ 512 ≤ 2 ^ (8 * (n + 1)) := pow_le_pow_right₀ one_le_two (by omega)
      have c2 : (512 : ℝ) * 2 ^ 498 < 2 ^ 512 := by norm_num
      linarith only [M, hu, c1, c2]
    · rw [e, abs_le]; constructor <;> linarith only [n2, h, h1, h2]

private theorem t2s_zero {x xs : Binary64} (fx : Fin64 x) (fs : Fin64 xs) (h : val x = val xs) (hb : |val x| ≤ 2 ^ 900) :
    (Fin64 (t2s x (-xs)).1 ∧ val (t2s x (-xs)).1 = 0) ∧ Fin64 (t2s x (-xs)).2 ∧ val (t2s x (-xs)).2 = 0 := by
  have vn : val (-xs) = -val xs := val_neg fs
  obtain ⟨f1, f2, v, s⟩ := t2s_spec fx (neg_fin fs) hb (by rw [vn, abs_neg, ← h]; exact hb)
  rw [vn, h, add_neg_cancel] at v s
  rw [roundAt_of_onGrid onGrid_zero] at v
  exact ⟨⟨f1, v⟩, f2, by linarith only [v, s]⟩

/-- `(x - xs)/a` for `k ≠ 0`. -/
private theorem f_near (b : Bool) {a ia x xs kd : Binary64} {i : ℕ} {k : ℤ} (H : ERed a ia x xs kd i k) (hk : k ≠ 0) :
    let e := t2s x (-xs)
    let f := quot2 b e.1 e.2 a ia
    let Q := (val x - val xs) / val a
    Fin64 f.1 ∧ Fin64 f.2 ∧ |val f.1| ≤ 2 * |Q| ∧ |Q - val f.1| ≤ 1 / 2 ^ 50 * |Q| ∧ |val f.2 - (Q - val f.1)| ≤ 1 / 2 ^ 101 * |Q| := by
  intro e f Q
  have a0 : 0 < val a := lt_of_lt_of_le one_pos H.a1
  obtain ⟨-, -, D1, D2, eq, -⟩ := parts b H
  have s1 : 69 / 100 * val a ≤ val xs := by rw [← le_div_iff₀ a0, eq]; linarith only [D1]
  have s2 : val xs ≤ 143 / 100 * val a := by rw [← div_le_iff₀ a0, eq]; linarith only [D2]
  have xs0 : 0 < val xs := by linarith only [s1, a0]
  have lo : 1 / 2 * val xs ≤ |val x - val xs| := by
    rw [H.hx]
    rcases lt_or_gt_of_ne hk with h | h
    · have e : (2 : ℝ) ^ k ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      have := mul_le_mul_of_nonneg_left e xs0.le
      rw [zpow_neg_one] at this
      rw [abs_of_nonpos (by linarith only [this, xs0])]; linarith only [this]
    · have e : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two (by omega)
      have := mul_le_mul_of_nonneg_left e xs0.le
      rw [zpow_one] at this
      rw [abs_of_nonneg (by linarith only [this, xs0])]; linarith only [this, xs0]
  have up : |val x - val xs| ≤ 143 / 100 * 2 ^ 498 := by
    have := H.x0; have := H.x2; have := H.a2
    rw [abs_le]; constructor <;> linarith only [s2, xs0, H.x0, H.x2, H.a2]
  have vn : val (-xs) = -val xs := val_neg H.fs
  have B : (2 : ℝ) ^ 498 * 2 ≤ 2 ^ 900 := by norm_num
  obtain ⟨f1, f2, v, s⟩ := t2s_spec H.fx (neg_fin H.fs) (by rw [abs_of_pos H.x0]; linarith only [H.x2, B, H.x0])
    (by rw [vn, abs_neg, abs_of_pos xs0]; linarith only [s2, H.a2, B])
  rw [vn, ← sub_eq_add_neg] at v s
  change Fin64 e.1 at f1; change Fin64 e.2 at f2; change val e.1 = _ at v; change val e.1 + val e.2 = _ at s
  have er := rerr (val x - val xs)
  rw [← v] at er
  set z := val x - val xs with hz
  have z1 : 1 / 4 ≤ |z| := by linarith only [lo, s1, H.a1]
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * |z| := le_trans (by norm_num) (mul_le_mul_of_nonneg_left z1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900))
  have m1 : |val e.1 - z| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 900) * |z| := by linarith only [er, t]
  have n1 : |z| ≤ (1 + 1 / 2 ^ 50) * |val e.1| := by
    have := abs_sub_abs_le_abs_sub z (val e.1); rw [abs_sub_comm z] at this
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ (1 + 1 / 2 ^ 50) * (1 - (1 / 2 ^ 53 + 1 / 2 ^ 900))) (abs_nonneg z)
    have k2 := mul_le_mul_of_nonneg_left (show (1 - (1 / 2 ^ 53 + 1 / 2 ^ 900)) * |z| ≤ |val e.1| by linarith only [this, m1]) (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 50)
    linarith only [k, k2]
  have n2 : |val e.1| ≤ (1 + 1 / 2 ^ 50) * |z| := by
    have := abs_le_of_sub m1
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 900 ≤ 1 / 2 ^ 50) (abs_nonneg z)
    linarith only [this, k]
  have hm : |val e.2| ≤ 101 / 100 * (1 / 2 ^ 53) * |val e.1| := by
    rw [show val e.2 = -(val e.1 - z) by linarith only [s], abs_neg]
    have k := mul_le_mul_of_nonneg_left n1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53 + 1 / 2 ^ 900)
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : ((1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 900) * (1 + 1 / 2 ^ 50) ≤ 101 / 100 * (1 / 2 ^ 53)) (abs_nonneg (val e.1))
    linarith only [m1, k, k2]
  have big : (1 + 1 / 2 ^ 50) * (143 / 100 * 2 ^ 498) ≤ (2 : ℝ) ^ 499 := by norm_num
  obtain ⟨g1, g2, q1, q2, -⟩ := quot2_near b f1 f2 H.fa H.fi H.a1 (H.a2.trans (by norm_num)) H.hi
    (by
      have k := mul_le_mul_of_nonneg_left n1 (by positivity : (0 : ℝ) ≤ 1 / 2)
      have k2 : (1 / 2 : ℝ) * (1 + 1 / 2 ^ 50) ≤ 1 := by norm_num
      have k3 := mul_le_mul_of_nonneg_right k2 (abs_nonneg (val e.1))
      have k4 : (1 : ℝ) / 2 ^ 480 * val a ≤ 1 / 100 * val a := mul_le_mul_of_nonneg_right (by norm_num) a0.le
      linarith only [k, k3, k4, lo, s1, a0])
    (n2.trans ((mul_le_mul_of_nonneg_left up (by positivity)).trans big)) hm
  rw [s] at q1 q2
  change Fin64 f.1 at g1; change Fin64 f.2 at g2; change |Q - val f.1| ≤ _ at q1; change |val f.2 - (Q - val f.1)| ≤ _ at q2
  have eQ : |val e.1 / val a| ≤ (1 + 1 / 2 ^ 50) * |Q| := by
    simp only [Q]; rw [abs_div, abs_div, abs_of_pos a0, ← mul_div_assoc]; exact div_le_div_of_nonneg_right n2 a0.le
  have Q0 := abs_nonneg Q
  have q3 : |Q - val f.1| ≤ 1 / 2 ^ 50 * |Q| := by
    have k := mul_le_mul_of_nonneg_left eQ (by positivity : (0 : ℝ) ≤ 302 / 100 * (1 / 2 ^ 53))
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (302 : ℝ) / 100 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 50) ≤ 1 / 2 ^ 50) Q0
    linarith only [q1, k, k2]
  refine ⟨g1, g2, ?_, q3, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val f.1) Q; rw [abs_sub_comm (val f.1)] at this
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 50 ≤ 1) Q0
    linarith only [this, q3, k]
  · have k := mul_le_mul_of_nonneg_left eQ (by positivity : (0 : ℝ) ≤ 7 / 8 * (1 / 2 ^ 102))
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) / 8 * (1 / 2 ^ 102) * (1 + 1 / 2 ^ 50) ≤ 1 / 2 ^ 101) Q0
    linarith only [q2, k, k2]

private theorem ePair_large (b : Bool) {a ia x xs kd : Binary64} {i : ℕ} {k : ℤ} (H : ERed a ia x xs kd i k) (hk : k ≠ 0) :
    Fin64 (ePair b a ia x xs kd i).1 ∧ Fin64 (ePair b a ia x xs kd i).2 ∧
      |val (ePair b a ia x xs kd i).1 + val (ePair b a ia x xs kd i).2 - expT (val x / val a)| ≤ 1 / 2 ^ 62 * expT (val x / val a) ∧
      |expT (val x / val a) - val (ePair b a ia x xs kd i).1| ≤ 1 / 2 ^ 18 * expT (val x / val a) := by
  have a0 : 0 < val a := lt_of_lt_of_le one_pos H.a1
  obtain ⟨-, -, D1, D2, eq, -, -, ex, eT⟩ := parts b H
  obtain ⟨j, j1, j2, j3, j4⟩ := scale_ex D1 D2 ex hk ((div_le_self H.x0.le H.a1).trans H.x2)
  obtain ⟨SI, W⟩ := inner_abs b H
  obtain ⟨f1, f2, m1, m2, m3⟩ := f_near b H hk
  rw [← eq, ← sub_div] at j2
  obtain ⟨g1, g2, k1, k2, k3, -⟩ := kl_near H.fk H.vk H.hk
  have M0 : (0 : ℝ) < 2 ^ (8 * j) := by positivity
  obtain ⟨r1, r2, r3, r4⟩ := sPair_large b j1 f1 f2 g1 g2 (m1.trans (by linarith only [j2]))
    (m2.trans (by have k := mul_le_mul_of_nonneg_left j2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50); linarith only [k]))
    (m3.trans (by have k := mul_le_mul_of_nonneg_left j2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 101); linarith only [k])) k1 k2 k3 SI
  change Fin64 (ePair b a ia x xs kd i).1 at r1
  change Fin64 (ePair b a ia x xs kd i).2 at r2
  change |_ - val (ePair b a ia x xs kd i).1| ≤ _ at r3
  change |val (ePair b a ia x xs kd i).1 + val (ePair b a ia x xs kd i).2 - _| ≤ _ at r4
  rw [(ci_near H.i64).2.1] at r3 r4
  refine ⟨r1, r2, ?_, ?_⟩
  · have := (abs_add_le _ _).trans (add_le_add r4 W)
    refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans ?_)
    · rw [eT]; ring
    · have n : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 64 * (4 / 100) := by norm_num
      linarith only [j3, j4, n]
  · have := (abs_sub _ _).trans (add_le_add r3 W)
    refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans ?_)
    · rw [eT]; ring
    · have n : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 64 * (4 / 100) := by norm_num
      linarith only [j3, j4, n]

private theorem ePair_zero (b : Bool) {a ia x xs kd : Binary64} {i : ℕ} (H : ERed a ia x xs kd i 0) :
    Fin64 (ePair b a ia x xs kd i).1 ∧ Fin64 (ePair b a ia x xs kd i).2 ∧
      |val (ePair b a ia x xs kd i).1 + val (ePair b a ia x xs kd i).2 - expT (val x / val a)| ≤ 1 / 2 ^ 62 * expT (val x / val a) ∧
      |expT (val x / val a) - val (ePair b a ia x xs kd i).1| ≤ 1 / 2 ^ 18 * expT (val x / val a) := by
  have a0 : 0 < val a := lt_of_lt_of_le one_pos H.a1
  obtain ⟨fd, vd, D1, D2, eq, hr, hc, ex, eT⟩ := parts b H
  have hx : val x = val xs := by rw [H.hx, zpow_zero, mul_one]
  obtain ⟨⟨e1, w1⟩, e2, w2⟩ := t2s_zero H.fx H.fs hx (by rw [abs_of_pos H.x0]; exact H.x2.trans (by norm_num))
  obtain ⟨-, -, F1, F2⟩ := quot_zero b e1 e2 H.fa H.fi H.a1 H.a2 w1 w2
  obtain ⟨g1, g2, -, -, -, k0⟩ := kl_near H.fk H.vk H.hk
  obtain ⟨k1, k2⟩ := k0 rfl
  obtain ⟨fc, vc, -, -⟩ := ci_near H.i64
  rw [zpow_zero, mul_one] at ex
  by_cases hne : val xs = val a
  · -- all zero
    rw [hne, sub_self] at vd
    obtain ⟨i1, i2, i3⟩ := hc.resolve_right (by rw [vd, zero_div, abs_zero]; norm_num)
    obtain ⟨q1, q2, -⟩ := quot_zero b fd (m := xs - a) fd H.fa H.fi H.a1 H.a2 vd vd
    obtain ⟨t0, t1, t2, -⟩ := tl_row H.i64
    obtain ⟨z1, z2⟩ := z_zero b t0 fc q1.1 q2.1 i1 (by rw [vc, i1, sub_self]) q1.2 q2.2
    obtain ⟨R1, R2⟩ := s_zero b F1 F2 ⟨g1, k1⟩ ⟨g2, k2⟩ ⟨t1, i2⟩ ⟨t2, i3⟩ ⟨fc, by rw [vc, i1, sub_self]⟩ q1 q2 z1 z2
    change Fin64 (ePair b a ia x xs kd i).1 ∧ val (ePair b a ia x xs kd i).1 = 0 at R1
    change Fin64 (ePair b a ia x xs kd i).2 ∧ val (ePair b a ia x xs kd i).2 = 0 at R2
    have T0 : expT (val x / val a) = 0 := by rw [ex, vd, zero_div]; unfold expT; simp
    rw [T0, R1.2, R2.2]
    exact ⟨R1.1, R2.1, by simp, by simp⟩
  · obtain ⟨SI, W, -, C⟩ := inner b H hne
    have G := expT_ge (d := val (xs - a) / val a) (by linarith only [D1]) (by linarith only [D2])
    rw [← ex] at G
    rw [show (val x - val xs) / val a = 0 by rw [hx, sub_self, zero_div], Int.cast_zero, zero_mul, sub_zero, zero_add] at eT
    have T0 : 0 ≤ expT (val x / val a) := expT_nonneg (div_pos H.x0 a0)
    by_cases hc0 : val (tlV i) = 1 ∧ val (tlH i) = 0 ∧ val (tlL i) = 0
    · obtain ⟨ρ, ρ1, ρ2, ρ3, c1, c2, c3, c4, c5⟩ := C hc0
      obtain ⟨i1, i2, i3⟩ := hc0
      obtain ⟨r1, r2, r3, r4⟩ := sPair_centre b F1.1 F2.1 g1 g2 SI.f1 SI.f2 SI.f3 SI.f4 SI.f5 SI.f6 SI.f7 F1.2 F2.2 k1 k2 i2 i3 (by rw [vc, i1, sub_self])
        ρ1 (ρ2.trans (by norm_num)) c1 c2 c3 c4 c5
      change Fin64 (ePair b a ia x xs kd i).1 at r1
      change Fin64 (ePair b a ia x xs kd i).2 at r2
      change |_ - val (ePair b a ia x xs kd i).1| ≤ _ at r3
      change |val (ePair b a ia x xs kd i).1 + val (ePair b a ia x xs kd i).2 - _| ≤ _ at r4
      rw [i1, Real.log_one, sub_self, zero_mul, add_zero, zero_add] at eT
      rw [i1, sub_self] at W
      have D3 : 1 / 3 * (val (xs - a) / val a) ^ 2 ≤ (val (xs - a) / val a) ^ 2 * (1 / 2 - val (xs - a) / val a / 3) := by
        have := mul_le_mul_of_nonneg_left (show 1 / 3 ≤ 1 / 2 - val (xs - a) / val a / 3 by linarith only [D2]) (sq_nonneg (val (xs - a) / val a)); linarith only [this]
      have ρ4 : ρ ^ 2 ≤ 4 * expT (val x / val a) := by
        have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) + 1 / 2 ^ 46 ≤ 4 / 3) (sq_nonneg (val (xs - a) / val a))
        linarith only [ρ3, D3, G, k]
      refine ⟨r1, r2, ?_, ?_⟩
      · have := (abs_add_le _ _).trans (add_le_add r4 W)
        refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans ?_)
        · rw [eT]; ring
        · linarith only [ρ4, G, T0]
      · have := (abs_sub _ _).trans (add_le_add r3 W)
        refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans ?_)
        · rw [eT]; ring
        · linarith only [ρ4, G, T0]
    · obtain ⟨r1, r2, r3, r4⟩ := sPair_zero b F1.1 F2.1 g1 g2 F1.2 F2.2 k1 k2 SI
      change Fin64 (ePair b a ia x xs kd i).1 at r1
      change Fin64 (ePair b a ia x xs kd i).2 at r2
      change |_ - val (ePair b a ia x xs kd i).1| ≤ _ at r3
      change |val (ePair b a ia x xs kd i).1 + val (ePair b a ia x xs kd i).2 - _| ≤ _ at r4
      rw [vc] at r3 r4
      obtain ⟨-, L⟩ := far_low (hc.resolve_left hc0) D1 D2
      refine ⟨r1, r2, ?_, ?_⟩
      · have := (abs_add_le _ _).trans (add_le_add r4 W)
        refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans ?_)
        · rw [eT]; ring
        · have n : (1 : ℝ) / 2 ^ 94 ≤ 1 / 16 * (1 / 2 ^ 62) * (718 / 10 ^ 8) := by norm_num
          linarith only [L, G, n]
      · have := (abs_sub _ _).trans (add_le_add r3 W)
        refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans ?_)
        · rw [eT]; ring
        · have n : (1 : ℝ) / 2 ^ 51 ≤ 1 / 2 ^ 20 * (718 / 10 ^ 8) := by norm_num
          linarith only [L, G, n]

/-- **The exponent over `a`.** -/
theorem ePair_near (b : Bool) {a ia x xs kd : Binary64} {i : ℕ} {k : ℤ} (H : ERed a ia x xs kd i k) :
    Fin64 (ePair b a ia x xs kd i).1 ∧ Fin64 (ePair b a ia x xs kd i).2 ∧
      |val (ePair b a ia x xs kd i).1 + val (ePair b a ia x xs kd i).2 - expT (val x / val a)| ≤ 1 / 2 ^ 62 * expT (val x / val a) ∧
      |expT (val x / val a) - val (ePair b a ia x xs kd i).1| ≤ 1 / 2 ^ 18 * expT (val x / val a) := by
  by_cases hk : k = 0
  · subst hk; exact ePair_zero b H
  · exact ePair_large b H hk

end Mathri.Special.GammaInc
