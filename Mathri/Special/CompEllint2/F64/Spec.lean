/-
**The binary64 `comp_ellint_2` is within `2^16` ulp** (`eF_spec`), with no axiom: `E = K·(1 - W)`
(`Mathri.Real.ellE_eq`), where the sum `W` is within `1800·2^-53`, absolute (`itW_ok`, `defV_ok`), and
`K ≤ 26`. The bound charges the rounding of every pair at its full weight `2^j`; the terms that
multiply it are squares of vanishing differences, so the errors seen are near `12` ulp.
-/
module

public import Mathri.Special.CompEllint2.F64.Fn
public import Mathri.Special.CompEllint2.Spec
import Mathri.Special.CompEllint1.F64.Spec
import Mathri.Special.F64.NearU
import Mathri.F64.Err
import Mathri.F64.Class
import Mathri.Special.F32.Via64

@[expose] public section

namespace Mathri.Special.CompEllint2

open Mathri.F64 Mathri.Special.Agm Mathri.Special.CompEllint1 Mathri.Real FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The bounds of the ratio after each step, from `2^28`. -/
private noncomputable def chE : List ℝ :=
  [8193, 46, 7 / 2, 39 / 32, 2059 / 2048, 262145 / 262144]

private theorem chE_ok : Chain (1 / 2 ^ 38) chE (2 ^ 28) := by
  unfold chE
  simp only [Chain]
  norm_num

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wh : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem w8 : Fin64 (d64 0x3fc0000000000000) ∧ val (d64 0x3fc0000000000000) = 1 / 8 := by
  have := of_decodes (w := 0x3fc0000000000000) (q := 1 / 8) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- An operation error against a bound of the exact result. -/
private theorem opB {r z B : ℝ} (h : |r - z| ≤ u * |z| + η) (hz : |z| ≤ B) :
    |r - z| ≤ B / 2 ^ 53 + 1 / 2 ^ 200 := by
  have := η_le
  rw [u_val] at h; linarith only [h, hz, this]

/-- `(a - b)²/8` for `a, b` in about `(0, 1]`. -/
private theorem dq_ok {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (pa : 0 < val a)
    (pb : 0 < val b) (ha : val a ≤ 1 + 1 / 2 ^ 20) (hb : val b ≤ 1 + 1 / 2 ^ 20) :
    Fin64 (dqV a b) ∧ |val (dqV a b) - ((val a - val b) / 2) ^ 2 / 2| ≤ 7 / 10 / 2 ^ 53 := by
  have hz : |val a - val b| ≤ 1 + 1 / 2 ^ 20 := by
    rw [abs_le]; constructor <;> linarith only [pa, pb, ha, hb]
  obtain ⟨f1, e1, -⟩ := rn_sub fa fb (A := 2) (B := 2)
    (by rw [abs_of_pos pa]; linarith only [ha]) (by rw [abs_of_pos pb]; linarith only [hb])
    (by norm_num)
  replace e1 := opB e1 hz
  have b1 : |val (a - b)| ≤ 1 + 1 / 2 ^ 19 := (abs_le_of_sub e1).trans (by linarith only [hz])
  obtain ⟨f2, e2, -⟩ := rn_mul f1 f1 b1 b1 (by norm_num)
  replace e2 := opB e2 (pm b1 b1)
  have m := err_mul e1 e1 hz b1
  have q : |(val a - val b) * (val a - val b)| ≤ 1 + 1 / 2 ^ 18 :=
    (pm hz hz).trans (by norm_num)
  have t := abs_sub_le (val ((a - b) * (a - b))) (val (a - b) * val (a - b))
    ((val a - val b) * (val a - val b))
  have b2 : |val ((a - b) * (a - b))| ≤ 1 + 1 / 2 ^ 17 := by
    have := abs_sub_abs_le_abs_sub (val ((a - b) * (a - b))) ((val a - val b) * (val a - val b))
    linarith only [this, t, m, e2, q]
  obtain ⟨f3, e3, -⟩ := rn_mul f2 w8.1 b2 (B := 1 / 8) (by rw [w8.2]; norm_num) (by norm_num)
  replace e3 := opB e3 (pm b2 (B := 1 / 8) (by rw [w8.2]; norm_num))
  rw [w8.2] at e3
  refine ⟨f3, ?_⟩
  have g : |val ((a - b) * (a - b)) - (val a - val b) * (val a - val b)| ≤ 33 / 10 / 2 ^ 53 := by
    linarith only [t, m, e2]
  rw [show ((val a - val b) / 2) ^ 2 / 2 = (val a - val b) * (val a - val b) * (1 / 8) by ring]
  unfold dqV
  obtain ⟨g1, g2⟩ := abs_le.1 g
  obtain ⟨h1, h2⟩ := abs_le.1 e3
  rw [abs_le]; constructor <;> linarith only [g1, g2, h1, h2]

/-- Doubling a small value, with its error. -/
private theorem dbl {w : Binary64} {v e : ℝ} (fw : Fin64 w) (h : |val w - v| ≤ e)
    (hv : |v| ≤ 27 / 100) (he : e ≤ 1 / 2 ^ 30) :
    Fin64 (w + w) ∧ |val (w + w) - 2 * v| ≤ 2 * e + 6 / 10 / 2 ^ 53 := by
  have b : |val w| ≤ 28 / 100 := (abs_le_of_sub h).trans (by linarith only [hv, he])
  obtain ⟨f, e1, -⟩ := rn_add fw fw b b (by norm_num)
  replace e1 := opB e1 ((abs_add_le _ _).trans (add_le_add b b))
  refine ⟨f, ?_⟩
  obtain ⟨g1, g2⟩ := abs_le.1 h
  obtain ⟨h1, h2⟩ := abs_le.1 e1
  rw [abs_le]; constructor <;> linarith only [g1, g2, h1, h2]

/-- A sum of two small values, with its error. -/
private theorem addE {p q : Binary64} {P Q e f : ℝ} (fp : Fin64 p) (fq : Fin64 q)
    (hp : |val p - P| ≤ e) (hq : |val q - Q| ≤ f) (hP : |P| ≤ 6 / 10) (hQ : |Q| ≤ 6 / 10)
    (he : e ≤ 1 / 2 ^ 30) (hf : f ≤ 1 / 2 ^ 30) :
    Fin64 (p + q) ∧ |val (p + q) - (P + Q)| ≤ e + f + 13 / 10 / 2 ^ 53 := by
  have b : |val p| ≤ 61 / 100 := (abs_le_of_sub hp).trans (by linarith only [hP, he])
  have c : |val q| ≤ 61 / 100 := (abs_le_of_sub hq).trans (by linarith only [hQ, hf])
  obtain ⟨k, e1, -⟩ := rn_add fp fq b c (by norm_num)
  replace e1 := opB e1 ((abs_add_le _ _).trans (add_le_add b c))
  refine ⟨k, ?_⟩
  obtain ⟨g1, g2⟩ := abs_le.1 hp
  obtain ⟨i1, i2⟩ := abs_le.1 hq
  obtain ⟨h1, h2⟩ := abs_le.1 e1
  rw [abs_le]; constructor <;> linarith only [g1, g2, i1, i2, h1, h2]

/-- The defect of a pair in about `(0, 1]` is small. -/
private theorem def_small {a b : ℝ} (pa : 0 < a) (pb : 0 < b) (ha : a ≤ 1 + 1 / 2 ^ 20)
    (hb : b ≤ 1 + 1 / 2 ^ 20) : |defR a b| ≤ 27 / 100 := by
  obtain ⟨h1, h2⟩ := defR_bounds pa pb
  rw [abs_of_nonneg h1]
  refine h2.trans ?_
  have : (a - b) ^ 2 ≤ (1 + 1 / 2 ^ 20) ^ 2 := sq_le_sq' (by linarith only [pa, hb])
    (by linarith only [pb, ha])
  have e : (1 + 1 / 2 ^ 20 : ℝ) ^ 2 ≤ 108 / 100 := by norm_num
  linarith only [this, e]

/-- **The sum of the squares** against the defect: `2^j` times each error. -/
private theorem itW_ok : ∀ (l : List ℝ) (R M : ℝ) (e e' : ℤ) (a b : Binary64), l.length ≤ 10 →
    Chain (1 / 2 ^ 38) l R → Lim false (e + l.length) (e' + l.length) → 0 ≤ e → 0 ≤ e' →
    Rng e e' a → Rng e e' b → val a ≤ M → val b ≤ M → M + l.length / 2 ^ 45 ≤ 1 + 1 / 2 ^ 20 →
    val a ≤ R * val b → val b ≤ R * val a →
    Fin64 (itW l.length a b) ∧ |val (itW l.length a b) - defR (val a) (val b)| ≤
      (16 * 2 ^ l.length - 15) / 2 ^ 53 := by
  intro l
  induction l with
  | nil =>
    intro R M e e' a b _ hc _ _ _ ha hb hM hM' hM1 h1 h2
    have pa : 0 < val a := lt_of_lt_of_le (by positivity) ha.2.1
    have pb : 0 < val b := lt_of_lt_of_le (by positivity) hb.2.1
    rw [List.length_nil, Nat.cast_zero, zero_div, add_zero] at hM1
    obtain ⟨f, d⟩ := dq_ok ha.1 hb.1 pa pb (hM.trans hM1) (hM'.trans hM1)
    refine ⟨f, ?_⟩
    have hm : 0 < (val a + val b) / 2 := by linarith only [pa, pb]
    have hg : 0 < Real.sqrt (val a * val b) := Real.sqrt_pos.2 (mul_pos pa pb)
    obtain ⟨r1, -⟩ := ratio_step (δ := 0) (R' := 1 + 1 / 2 ^ 38) (a' := (val a + val b) / 2)
      (b' := Real.sqrt (val a * val b)) pa pb hc.1 h1 h2 le_rfl (by norm_num) (by simp) (by simp)
      (by norm_num) (by linarith only [hc.2]) (by norm_num)
    have gm : Real.sqrt (val a * val b) ≤ (val a + val b) / 2 := by
      refine Real.sqrt_le_iff.2 ⟨hm.le, ?_⟩
      have := sq_nonneg (val a - val b); linarith only [this]
    obtain ⟨d1, d2⟩ := defR_bounds hm hg
    have g2 : Real.sqrt (val a * val b) ≤ 2 := by linarith only [gm, hM, hM', hM1]
    have k : ((val a + val b) / 2 - Real.sqrt (val a * val b)) ^ 2 ≤ (1 / 2 ^ 37) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [gm]) (by linarith only [r1, g2]) 2
    rw [defR_step pa pb, List.length_nil]
    show |val (dqV a b) - _| ≤ _
    obtain ⟨g1, g2⟩ := abs_le.1 d
    rw [abs_le]; constructor <;> linarith only [g1, g2, d1, d2, k]
  | cons R' l ih =>
    intro R M e e' a b hn hc hl he he' ha hb hM hM' hM1 h1 h2
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have hl' : Lim false e e' ∧ e ≤ 890 ∧ e' ≤ 1020 := by
      unfold Lim at hl ⊢; simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl
      split_ifs at hl ⊢ <;> omega
    obtain ⟨fa, na⟩ := am_ok ha hb hl'.2.1 (by omega)
    obtain ⟨fg, ng⟩ := gm_ok hl'.1 ha hb
    have pa : 0 < val a := lt_of_lt_of_le (by positivity) ha.2.1
    have pb : 0 < val b := lt_of_lt_of_le (by positivity) hb.2.1
    rw [List.length_cons] at hn hM1 ⊢
    push_cast at hM1
    have hl0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have hM2 : M ≤ 1 + 1 / 2 ^ 20 := by linarith only [hM1, hl0]
    have hm : 0 < (val a + val b) / 2 := by linarith only [pa, pb]
    have hg : 0 < Real.sqrt (val a * val b) := Real.sqrt_pos.2 (mul_pos pa pb)
    have gm : Real.sqrt (val a * val b) ≤ (val a + val b) / 2 := by
      refine Real.sqrt_le_iff.2 ⟨hm.le, ?_⟩
      have := sq_nonneg (val a - val b); linarith only [this]
    have hs : stepErr false = 2 + 1 / 2 ^ 10 := by simp [stepErr]
    rw [hs] at ng
    replace na := na.mono (show (1 : ℝ) + 1 / 2 ^ 40 ≤ 2 + 1 / 2 ^ 10 by norm_num)
    obtain ⟨gl, gu⟩ := gm_bounds ha.2 hb.2
    have ra := step_rng (by norm_num) fa na (e := e) (e' := e') (by linarith only [ha.2.1, hb.2.1])
      (by linarith only [ha.2.2, hb.2.2])
    have rg := step_rng (by norm_num) fg ng gl gu
    unfold NearU at na ng
    rw [abs_of_pos hm] at na
    rw [abs_of_pos hg] at ng
    have na4 := na.trans (mul_le_mul_of_nonneg_right
      (show (2 + 1 / 2 ^ 10 : ℝ) / 2 ^ 53 ≤ 4 / 2 ^ 53 by norm_num) hm.le)
    have ng4 := ng.trans (mul_le_mul_of_nonneg_right
      (show (2 + 1 / 2 ^ 10 : ℝ) / 2 ^ 53 ≤ 4 / 2 ^ 53 by norm_num) hg.le)
    obtain ⟨r1, r2⟩ := ratio_step pa pb c1 h1 h2 (by positivity) (by norm_num) na4 ng4
      (le_trans (by norm_num) c3) c2 c3
    have um : (val a + val b) / 2 ≤ M := by linarith only [hM, hM']
    have ug := gm.trans um
    obtain ⟨f, h⟩ := ih R' (M + 1 / 2 ^ 45) (e + 1) (e' + 1) (amV a b) (gmV false a b) (by omega) c4
      (by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl
        rw [show e + 1 + (l.length : ℤ) = e + (l.length + 1) by ring,
          show e' + 1 + (l.length : ℤ) = e' + (l.length + 1) by ring]; exact hl)
      (by omega) (by omega) ra rg
      (by linarith only [(abs_le.1 na4).2, um, hM2]) (by linarith only [(abs_le.1 ng4).2, ug, hM2])
      (by linarith only [hM1]) r1 r2
    have p := defR_perturb hm hg (um.trans hM2) (ug.trans hM2) (by positivity) (by norm_num) na ng
    have ds := def_small hm hg (um.trans hM2) (ug.trans hM2)
    obtain ⟨fd, d⟩ := dq_ok ha.1 hb.1 pa pb (hM.trans hM2) (hM'.trans hM2)
    have hp0 : (1 : ℝ) ≤ 2 ^ l.length := one_le_pow₀ (by norm_num)
    have hp1 : (2 : ℝ) ^ l.length ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ]
    generalize (2 : ℝ) ^ l.length = T at h hp0 hp1 ⊢
    have h' : |val (itW l.length (amV a b) (gmV false a b)) -
        defR ((val a + val b) / 2) (Real.sqrt (val a * val b))| ≤ (16 * T - 15) / 2 ^ 53 +
          26 / 10 * ((2 + 1 / 2 ^ 10) / 2 ^ 53) := by
      have := abs_sub_le (val (itW l.length (amV a b) (gmV false a b)))
        (defR (val (amV a b)) (val (gmV false a b)))
        (defR ((val a + val b) / 2) (Real.sqrt (val a * val b)))
      linarith only [this, h, p]
    obtain ⟨f2, d2⟩ := dbl f h' ds (by linarith only [hp1])
    have sq0 : |((val a - val b) / 2) ^ 2 / 2| ≤ 6 / 10 := by
      have := def_small pa pb (hM.trans hM2) (hM'.trans hM2)
      rw [abs_of_nonneg (defR_bounds pa pb).1, defR_step pa pb] at this
      have k := (defR_bounds hm hg).1
      rw [abs_of_nonneg (by positivity)]; linarith only [this, k]
    obtain ⟨f3, d3⟩ := addE fd f2 d d2 sq0 (by
      rw [abs_mul, abs_two]; linarith only [ds]) (by norm_num) (by linarith only [hp1])
    rw [defR_step pa pb]
    refine ⟨f3, d3.trans ?_⟩
    linarith only [hp0]

/-- **The subtrahend** `x²/2 + 2v`. -/
private theorem defV_ok {x : Binary64} (hx : Fin64 x) (h : |val x| < 1) :
    Fin64 (defV x) ∧ |val (defV x) - (val x ^ 2 / 2 + 2 * defR 1 (√(1 - val x ^ 2)))| ≤
      2060 / 2 ^ 53 := by
  obtain ⟨fb, n, c0, c1⟩ := comp_near hx h
  have pc : 0 < √(1 - val x ^ 2) := lt_of_lt_of_le (by positivity) c0
  unfold NearU at n
  rw [abs_of_pos pc] at n
  have k := mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ (4 + 1 / 2 ^ 9) / 2 ^ 53 by positivity)
  have k' := mul_le_mul_of_nonneg_right (show (4 + 1 / 2 ^ 9) / 2 ^ 53 ≤ (1 / 2 : ℝ) by norm_num) pc.le
  obtain ⟨a1, a2⟩ := abs_le.1 n
  have b0 : 1 / 2 ^ 28 ≤ val (compV x) := by linarith only [a1, k', c0]
  have b1 : val (compV x) ≤ 1 + 1 / 2 ^ 50 := by linarith only [a2, k, c1]
  have e1 : (2 : ℝ) ^ (-(28 : ℤ)) = 1 / 2 ^ 28 := by norm_num
  have hv := w1.2
  obtain ⟨f, i⟩ := itW_ok chE (2 ^ 28) (1 + 1 / 2 ^ 50) 28 1 (d64 0x3ff0000000000000) (compV x)
    (by simp [chE]) chE_ok (by simp [chE, Lim]) (by norm_num) (by norm_num)
    ⟨w1.1, by rw [hv, e1]; norm_num, by rw [hv]; norm_num⟩
    ⟨fb, by rw [e1]; exact b0, b1.trans (by norm_num)⟩ (by rw [hv]; norm_num) b1
    (by simp only [chE, List.length_cons, List.length_nil]; norm_num)
    (by rw [hv]; linarith only [b0]) (by rw [hv]; linarith only [b1])
  rw [show chE.length = 6 from rfl, hv] at i
  rw [show chE.length = 6 from rfl] at f
  have p := defR_perturb (x := 1) one_pos pc (by norm_num) (c1.trans (by norm_num))
    (δ := (4 + 1 / 2 ^ 9) / 2 ^ 53) (by positivity) (by norm_num) (by norm_num) n
  have ds := def_small one_pos pc (by norm_num) (c1.trans (by norm_num))
  have i' : |val (itW 6 (d64 0x3ff0000000000000) (compV x)) - defR 1 (√(1 - val x ^ 2))| ≤
      1020 / 2 ^ 53 := by
    have := abs_sub_le (val (itW 6 (d64 0x3ff0000000000000) (compV x))) (defR 1 (val (compV x)))
      (defR 1 (√(1 - val x ^ 2)))
    linarith only [this, i, p]
  obtain ⟨f2, d2⟩ := dbl f i' ds (by norm_num)
  -- `x²/2`
  obtain ⟨g1, s1, -⟩ := rn_mul hx hx h.le h.le (by norm_num)
  replace s1 := opB s1 (pm h.le h.le)
  have q1 : |val x * val x| ≤ 1 := (pm h.le h.le).trans (by norm_num)
  have b2 : |val (x * x)| ≤ 1 + 1 / 2 ^ 20 := (abs_le_of_sub s1).trans (by linarith only [q1])
  obtain ⟨g2, s2, -⟩ := rn_mul g1 wh.1 b2 (B := 1 / 2) (by rw [wh.2]; norm_num) (by norm_num)
  replace s2 := opB s2 (pm b2 (B := 1 / 2) (by rw [wh.2]; norm_num))
  rw [wh.2] at s2
  have s3 : |val (x * x * d64 0x3fe0000000000000) - val x ^ 2 / 2| ≤ 12 / 10 / 2 ^ 53 := by
    obtain ⟨u1, u2⟩ := abs_le.1 s1
    obtain ⟨u3, u4⟩ := abs_le.1 s2
    rw [abs_le]; constructor <;> linarith only [u1, u2, u3, u4]
  obtain ⟨f3, d3⟩ := addE g2 f2 s3 d2 (by
    rw [abs_of_nonneg (by positivity)]
    have := (abs_le.1 q1).2; linarith only [this]) (by
    rw [abs_mul, abs_two]; linarith only [ds]) (by norm_num) (by norm_num)
  exact ⟨f3, d3.trans (by norm_num)⟩

/-- **The kernel**, relative; and the size of `E`. -/
theorem eV_rel {x : Binary64} (hx : Fin64 x) (h : |val x| < 1) :
    Fin64 (eV x) ∧ |val (eV x) - ellE (val x)| ≤ 55000 / 2 ^ 53 * ellE (val x) ∧
      1 ≤ ellE (val x) ∧ ellE (val x) ≤ 32 := by
  obtain ⟨fk, k, k1, -⟩ := kV_rel hx h
  obtain ⟨fd, d⟩ := defV_ok hx h
  have k26 := ellK_le h (comp_near hx h).2.2.1
  obtain ⟨eE, E1⟩ := ellE_eq h
  have pc : 0 < √(1 - val x ^ 2) := lt_of_lt_of_le (by positivity) (comp_near hx h).2.2.1
  have W0 : 0 ≤ val x ^ 2 / 2 + 2 * defR 1 (√(1 - val x ^ 2)) := by
    have := (defR_bounds one_pos pc).1; positivity
  rw [eE] at E1 ⊢
  generalize ellK (val x) = K at *
  generalize val x ^ 2 / 2 + 2 * defR 1 (√(1 - val x ^ 2)) = W at *
  have hK : 0 < K := by linarith only [k1]
  have Z0 : 0 < 1 - W := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hK.le (not_lt.1 hc)
    linarith only [this, E1]
  have bW : |val (defV x)| ≤ 1 + 1 / 2 ^ 40 := by
    refine (abs_le_of_sub d).trans ?_
    rw [abs_of_nonneg W0]; linarith only [Z0]
  obtain ⟨fs, s, -⟩ := rn_sub w1.1 fd (A := 1) (by rw [w1.2]; norm_num) bW (by norm_num)
  rw [w1.2] at s
  replace s := opB s (B := 1 + 1 / 2 ^ 20) (by
    obtain ⟨d1, d2⟩ := abs_le.1 d
    rw [abs_le]; constructor <;> linarith only [d1, d2, W0, Z0])
  have s' : |val (d64 0x3ff0000000000000 - defV x) - (1 - W)| ≤ 2062 / 2 ^ 53 := by
    obtain ⟨d1, d2⟩ := abs_le.1 d
    obtain ⟨u1, u2⟩ := abs_le.1 s
    rw [abs_le]; constructor <;> linarith only [d1, d2, u1, u2]
  have bZ : |val (d64 0x3ff0000000000000 - defV x)| ≤ 1 + 1 / 2 ^ 30 := by
    refine (abs_le_of_sub s').trans ?_
    rw [abs_of_pos Z0]; linarith only [W0]
  have bK : |val (kV x)| ≤ 27 := by
    refine (abs_le_of_sub k).trans ?_
    rw [abs_of_pos hK]; linarith only [k26]
  have m : |val (kV x) * val (d64 0x3ff0000000000000 - defV x) - K * (1 - W)| ≤
      24 / 2 ^ 53 * 26 * (1 + 1 / 2 ^ 30) + 26 * (2062 / 2 ^ 53) :=
    err_mul (k.trans (by linarith only [k26])) s' (by rw [abs_of_pos hK]; exact k26) bZ
  obtain ⟨f, r, -⟩ := rn_mul fk fs bK bZ (by norm_num)
  replace r := opB r (pm bK bZ)
  have E2 : K * (1 - W) ≤ 26 := by
    have := mul_le_mul k26 (show 1 - W ≤ 1 by linarith only [W0]) Z0.le (by norm_num)
    rwa [mul_one] at this
  refine ⟨f, ?_, E1, by linarith only [E2]⟩
  have t := abs_sub_le (val (kV x * (d64 0x3ff0000000000000 - defV x)))
    (val (kV x) * val (d64 0x3ff0000000000000 - defV x)) (K * (1 - W))
  unfold eV
  linarith only [t, m, r, E1]

/-- Below `1` the program is its kernel. -/
theorem eF_lt {x : Binary64} (hx : Fin64 x) (h : |val x| < 1) : eF x = eV x := by
  obtain ⟨fa, va⟩ := absW_fin hx
  unfold eF
  rw [ite_eq_left ((lt_iff fa w1.1).2 (by rw [w1.2, va]; exact h))]

/-- **`comp_ellint_2`** is within `2^16` ulp. -/
theorem eF_spec : ESpec64 eF 16 := by
  have w2 : Fin64 (d64 0x3ff0000000000001) ∧ val (d64 0x3ff0000000000001) = 1 + 1 / 2 ^ 52 := by
    have := of_decodes (w := 0x3ff0000000000001) (q := 1 + 1 / 2 ^ 52) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_⟩
  · rw [eF_lt hx h]
    obtain ⟨f, k, k1, -⟩ := eV_rel hx h
    refine ⟨f, k.trans ?_⟩
    have u := ulp_ge (ellE (val x))
    rw [abs_of_pos (by linarith only [k1]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
    rw [show (2 : ℝ) ^ (16 : ℤ) = 65536 by norm_num]
    linarith only [u, k1]
  · obtain ⟨fa, va⟩ := absW_fin hx
    unfold eF
    rw [ite_eq_right (by rw [lt_iff fa w1.1, w1.2, va, h]; exact lt_irrefl _),
      ite_eq_left ((lt_iff fa w2.1).2 (by rw [w2.2, va, h]; norm_num))]
  · obtain ⟨fa, va⟩ := absW_fin hx
    unfold eF
    rw [ite_eq_right (by rw [lt_iff fa w1.1, w1.2, va]; exact not_lt.2 h.le), ite_eq_right ?_]
    · exact sp64_isNaN_nan
    · rw [lt_iff fa w2.1, w2.2, not_lt]
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fa) 0 (by
        rw [va, zpow_zero, abs_abs]; exact h.le)
      rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hn
      rw [← va, hn] at h
      have a1 : (2 : ℝ) ^ 52 < n := by linarith only [h]
      have b1 : (2 : ℤ) ^ 52 < n := by exact_mod_cast a1
      have b2 : (2 : ℤ) ^ 52 + 1 ≤ n := b1
      have a2 : (2 : ℝ) ^ 52 + 1 ≤ n := by exact_mod_cast b2
      rw [hn]; linarith only [a2]
  · rcases cases64 x with h | rfl | rfl | h
    · exact absurd h hx
    · unfold eF; rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
      exact sp64_isNaN_nan
    · unfold eF; rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
      exact sp64_isNaN_nan
    · have hn := absW_nan h
      unfold eF
      rw [ite_eq_right (ExecFloat.Binary.not_lt_of_isNaN (Or.inl hn)),
        ite_eq_right (ExecFloat.Binary.not_lt_of_isNaN (Or.inl hn))]
      exact sp64_isNaN_nan

end Mathri.Special.CompEllint2
