/-
The rounded arithmetic-geometric iteration in binary64 (`itV`, `itIR`):

    a, b ← (a/2 + b/2), g(a, b)          n times, then a/2 + b/2

with `g(a, b) = √(ab)`, or `√a·√b` where the product could leave the format. A step is within
`stepErr·2^-53` (at most `4·2^-53`), relative, of the exact one and the mean is monotone and homogeneous, so a step moves it by
no more (`Mathri.Real.agmR_perturb`); the ratio of the two falls along a list `Chain` of bounds, and
the arithmetic mean at the end is within the last of them (`it_ok`).
-/
module

public import Mathri.Special.IR.Call1
public import Mathri.Special.F64.NearU
public import Mathri.Special.Real.Agm
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.Agm

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `a/2 + b/2`. -/
def amV (a b : Binary64) : Binary64 :=
  a * d64 0x3fe0000000000000 + b * d64 0x3fe0000000000000

/-- The geometric mean: `√a·√b` for `s`, else `√(ab)`. -/
def gmV (s : Bool) (a b : Binary64) : Binary64 :=
  if s then ExecFloat.Binary.sqrt a * ExecFloat.Binary.sqrt b else ExecFloat.Binary.sqrt (a * b)

/-- `n` steps from `(a, b)`, then the arithmetic mean. -/
def itV (s : Bool) : ℕ → Binary64 → Binary64 → Binary64
  | 0, a, b => amV a b
  | n + 1, a, b => itV s n (amV a b) (gmV s a b)

/-- `amV` of the variables `a`, `b`. -/
def amIR {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64 :=
  .add64 (.mul64 a (.f64 0x3fe0000000000000)) (.mul64 b (.f64 0x3fe0000000000000))

/-- `gmV` of the variables `a`, `b`. -/
def gmIR (s : Bool) {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64 :=
  if s then .mul64 (.sqrt64 a) (.sqrt64 b) else .sqrt64 (.mul64 a b)

/-- `itV` on `[b, a, …]`. -/
def itIR (s : Bool) : ℕ → {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64
  | 0, _ => amIR (v# 1) (v# 0)
  | n + 1, _ => .let_ "" (amIR (v# 1) (v# 0)) (.let_ "" (gmIR s (v# 2) (v# 1)) (itIR s n))

theorem itIR_eval (s : Bool) (pool : Nat → Binary32) (n : ℕ) :
    ∀ {Γ : List Ty} (a b : Binary64) (ρ : Env Γ),
      (itIR s n).evalP pool (.cons b (.cons a ρ)) = itV s n a b := by
  induction n with
  | zero => intro Γ a b ρ; rfl
  | succ n ih =>
    intro Γ a b ρ
    show (itIR s n).evalP pool (.cons _ (.cons _ _)) = _
    rw [ih]
    cases s <;> rfl

/-- The bounds of the ratio along the steps, down to `1 + τ` for the last arithmetic mean. -/
def Chain (τ : ℝ) : List ℝ → ℝ → Prop
  | [], R => 1 ≤ R ∧ (1 + R) ^ 2 ≤ 4 * R * (1 + τ) ^ 2
  | R' :: l, R => 1 ≤ R ∧ (1 + R) ^ 2 * (1 + 4 * (4 / 2 ^ 53)) ^ 2 ≤ 4 * R * R' ^ 2 ∧
      1 + 4 * (4 / 2 ^ 53) ≤ R' ∧ Chain τ l R'

/-- Within `2^-e` and `2^e'`. -/
def Rng (e e' : ℤ) (a : Binary64) : Prop := Fin64 a ∧ (2 : ℝ) ^ (-e) ≤ val a ∧ val a ≤ 2 ^ e'

private theorem Rng.pos {e e' : ℤ} {a : Binary64} (h : Rng e e' a) : 0 < val a :=
  lt_of_lt_of_le (by positivity) h.2.1

private theorem half_ok {e e' : ℤ} {a : Binary64} (h : Rng e e' a) (he : e ≤ 1000) (he' : e' ≤ 1023) :
    Fin64 (a * d64 0x3fe0000000000000) ∧ val (a * d64 0x3fe0000000000000) = val a / 2 := by
  obtain ⟨fh, vh⟩ : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
    have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hp := h.pos
  have h1 : val a ≤ 2 ^ (1023 : ℤ) := h.2.2.trans (zpow_le_zpow_right₀ (by norm_num) he')
  have fm : Fin64 (a * d64 0x3fe0000000000000) := mul_fin h.1 fh (by
    rw [vh, abs_of_pos (by linarith only [hp])]
    exact le_trans (by linarith only [hp]) h1)
  refine ⟨fm, ?_⟩
  obtain ⟨m, k, hv, hm, hk⟩ := onGrid_val h.1
  have hg : OnGrid (val a / 2) := by
    refine ⟨m, k - 1, by rw [hv, zpow_sub_one₀ (by norm_num)]; ring, hm, ?_⟩
    by_contra hc
    have hk' : k = -1074 := by omega
    have l := h.2.1
    have hm' : (m : ℝ) < 2 ^ (53 : ℤ) := by exact_mod_cast (le_abs_self m).trans_lt hm
    rw [hv, hk'] at l
    have h3 := l.trans_lt (mul_lt_mul_of_pos_right hm' (by positivity : (0 : ℝ) < 2 ^ (-1074 : ℤ)))
    rw [← zpow_add₀ (by norm_num), zpow_lt_zpow_iff_right₀ (by norm_num)] at h3
    omega
  rw [mul_val fm, vh, show val a * (1 / 2) = val a / 2 by ring, roundAt_of_onGrid hg]

/-- The arithmetic mean: within `1 + 2^-40` units. -/
theorem am_ok {e e' : ℤ} {a b : Binary64} (ha : Rng e e' a) (hb : Rng e e' b) (he : e ≤ 890)
    (he' : e' ≤ 1022) :
    Fin64 (amV a b) ∧ NearU (1 + 1 / 2 ^ 40) (val (amV a b)) ((val a + val b) / 2) := by
  obtain ⟨f1, v1⟩ := half_ok ha (by omega) (by omega)
  obtain ⟨f2, v2⟩ := half_ok hb (by omega) (by omega)
  have pa := ha.pos
  have pb := hb.pos
  have ub : (2 : ℝ) ^ e' ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have lb : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-e) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have f := add_fin f1 f2 (by
    rw [v1, v2, abs_of_pos (by linarith only [pa, pb])]
    linarith only [ha.2.2, hb.2.2, ub])
  refine ⟨f, ?_⟩
  unfold amV
  rw [add_val f, v1, v2, show val a / 2 + val b / 2 = (val a + val b) / 2 by ring]
  exact near_rn (by
    rw [abs_of_pos (by linarith only [pa, pb])]; linarith only [ha.2.1, hb.2.1, lb])

private theorem sqrt_rng {e e' : ℤ} {a : Binary64} (ha : Rng e e' a) (he : e ≤ 890) (he0 : 0 ≤ e) :
    Fin64 (ExecFloat.Binary.sqrt a) ∧
      NearU (1 + 1 / 2 ^ 40) (val (ExecFloat.Binary.sqrt a)) (Real.sqrt (val a)) := by
  have pa := ha.pos
  refine ⟨sqrt_fin ha.1 pa.le, ?_⟩
  rw [sqrt_val ha.1 pa.le]
  refine near_rn ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← zpow_natCast, ← zpow_mul]
  exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)) ha.2.1

private theorem near_pos_bounds {k y z : ℝ} (hk : k ≤ 4) (hz : 0 < z) (h : NearU k y z) :
    z / 2 ≤ y ∧ y ≤ 2 * z := by
  unfold NearU at h
  rw [abs_of_pos hz] at h
  have : k / 2 ^ 53 * z ≤ 1 / 2 * z :=
    mul_le_mul_of_nonneg_right (by linarith only [hk]) hz.le
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith only [h1, h2, this, hz]

/-- The square root of the product lies in the range. -/
theorem gm_bounds {e e' : ℤ} {a b : ℝ} (ha : (2 : ℝ) ^ (-e) ≤ a ∧ a ≤ 2 ^ e')
    (hb : (2 : ℝ) ^ (-e) ≤ b ∧ b ≤ 2 ^ e') :
    (2 : ℝ) ^ (-e) ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ 2 ^ e' := by
  have p : (0 : ℝ) < 2 ^ (-e) := by positivity
  have q : (0 : ℝ) < 2 ^ e' := by positivity
  have pa := p.trans_le ha.1
  have pb := p.trans_le hb.1
  constructor
  · exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul ha.1 hb.1 p.le pa.le)
  · exact Real.sqrt_le_iff.2 ⟨q.le, by rw [sq]; exact mul_le_mul ha.2 hb.2 pb.le q.le⟩

/-- The exponents the geometric mean `s` allows. -/
def Lim (s : Bool) (e e' : ℤ) : Prop :=
  0 ≤ e ∧ 0 ≤ e' ∧ if s then e ≤ 890 ∧ e' ≤ 1020 else e ≤ 440 ∧ e' ≤ 510

/-- The error of a step in units of `2^-53`: that of its geometric mean. -/
noncomputable def stepErr (s : Bool) : ℝ := if s then 4 else 2 + 1 / 2 ^ 10

theorem stepErr_bounds (s : Bool) : 2 ≤ stepErr s ∧ stepErr s ≤ 4 := by
  cases s <;> norm_num [stepErr]

theorem gm_ok {s : Bool} {e e' : ℤ} {a b : Binary64} (hl : Lim s e e') (ha : Rng e e' a)
    (hb : Rng e e' b) :
    Fin64 (gmV s a b) ∧ NearU (stepErr s) (val (gmV s a b)) (Real.sqrt (val a * val b)) := by
  obtain ⟨he0, he0', hl⟩ := hl
  have pa := ha.pos
  have pb := hb.pos
  obtain ⟨gl, gu⟩ := gm_bounds ha.2 hb.2
  have p : (0 : ℝ) < 2 ^ (-e) := by positivity
  cases s
  · simp only [Bool.false_eq_true, ite_false] at hl
    have hm : (2 : ℝ) ^ (-880 : ℤ) ≤ val a * val b := by
      refine le_trans ?_ (mul_le_mul ha.2.1 hb.2.1 p.le pa.le)
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hM : val a * val b ≤ 2 ^ (1022 : ℤ) := by
      refine le_trans (mul_le_mul ha.2.2 hb.2.2 pb.le (by positivity)) ?_
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hp := mul_pos pa pb
    have f := mul_fin ha.1 hb.1 (by
      rw [abs_of_pos hp]; exact hM.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have n1 : NearU (1 + 1 / 2 ^ 40) (val (a * b)) (val a * val b) := by
      rw [mul_val f]
      exact near_rn (by
        rw [abs_of_pos hp]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hm)
    have hv := (near_pos_bounds (by norm_num) hp n1).1
    have pv : 0 < val (a * b) := by linarith only [hv, hp]
    show Fin64 (ExecFloat.Binary.sqrt (a * b)) ∧ NearU (stepErr false) (val (ExecFloat.Binary.sqrt (a * b))) _
    refine ⟨sqrt_fin f pv.le, ?_⟩
    have n2 := n1.sqrt (by norm_num) (by norm_num) hp.le
    have n3 : NearU (1 + 1 / 2 ^ 40) (val (ExecFloat.Binary.sqrt (a * b))) (Real.sqrt (val (a * b))) := by
      rw [sqrt_val f pv.le]
      refine near_rn ?_
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← zpow_natCast, ← zpow_mul]
      refine le_trans ?_ hv
      rw [show (((-900 : ℤ)) * ((2 : ℕ) : ℤ)) = -1799 - 1 by norm_num, zpow_sub_one₀ (by norm_num)]
      have : (2 : ℝ) ^ (-1799 : ℤ) ≤ 2 ^ (-880 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [this, hm]
    exact (n2.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3).mono (by norm_num [stepErr])
  · simp only [ite_true] at hl
    obtain ⟨f1, n1⟩ := sqrt_rng ha hl.1 he0
    obtain ⟨f2, n2⟩ := sqrt_rng hb hl.1 he0
    have n := n1.mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2
    rw [← Real.sqrt_mul pa.le] at n
    have g0 := p.trans_le gl
    obtain ⟨b1, b2⟩ := near_pos_bounds (by norm_num) g0 n
    have hv : 0 < val (ExecFloat.Binary.sqrt a) * val (ExecFloat.Binary.sqrt b) := by
      linarith only [b1, g0]
    have f := mul_fin f1 f2 (by
      rw [abs_of_pos hv]
      refine b2.trans ?_
      have : (2 : ℝ) ^ e' ≤ 2 ^ (1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
      linarith only [this, gu])
    show Fin64 (ExecFloat.Binary.sqrt a * ExecFloat.Binary.sqrt b) ∧
      NearU (stepErr true) (val (ExecFloat.Binary.sqrt a * ExecFloat.Binary.sqrt b)) _
    refine ⟨f, ?_⟩
    have n3 : NearU (1 + 1 / 2 ^ 40) (val (ExecFloat.Binary.sqrt a * ExecFloat.Binary.sqrt b))
        (val (ExecFloat.Binary.sqrt a) * val (ExecFloat.Binary.sqrt b)) := by
      rw [mul_val f]
      refine near_rn ?_
      rw [abs_of_pos hv]
      refine le_trans ?_ b1
      rw [show (-900 : ℤ) = -899 - 1 by norm_num, zpow_sub_one₀ (by norm_num)]
      have : (2 : ℝ) ^ (-899 : ℤ) ≤ 2 ^ (-e) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith only [this, gl]
    exact (n.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3).mono (by norm_num [stepErr])

/-- A step stays in the range, one exponent wider. -/
theorem step_rng {e e' : ℤ} {r : Binary64} {z k : ℝ} (hk : k ≤ 4) (f : Fin64 r)
    (h : NearU k (val r) z) (h1 : (2 : ℝ) ^ (-e) ≤ z) (h2 : z ≤ 2 ^ e') : Rng (e + 1) (e' + 1) r := by
  obtain ⟨b1, b2⟩ := near_pos_bounds hk (lt_of_lt_of_le (by positivity) h1) h
  refine ⟨f, ?_, ?_⟩
  · rw [show -(e + 1) = -e - 1 by ring, zpow_sub_one₀ (by norm_num)]; linarith only [b1, h1]
  · rw [zpow_add_one₀ (by norm_num)]; linarith only [b2, h2]

/-- **The iteration**: along `l`, within `(stepErr + 2^-10)n + 2` units and `τ` of the mean. -/
theorem it_ok {s : Bool} {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2 ^ 13) :
    ∀ (l : List ℝ) (R : ℝ) (e e' : ℤ) (a b : Binary64), l.length ≤ 100 → Chain τ l R →
      Lim s (e + l.length) (e' + l.length) → 0 ≤ e → 0 ≤ e' → Rng e e' a → Rng e e' b →
      val a ≤ R * val b → val b ≤ R * val a →
      Fin64 (itV s l.length a b) ∧ |val (itV s l.length a b) - agmR (val a) (val b)| ≤
        (((stepErr s + 1 / 2 ^ 10) * l.length + 2) / 2 ^ 53 + τ) * agmR (val a) (val b) := by
  intro l
  induction l with
  | nil =>
    intro R e e' a b _ hc hl he he' ha hb h1 h2
    have hl' : e ≤ 890 ∧ e' ≤ 1020 := by
      unfold Lim at hl; simp only [List.length_nil, Nat.cast_zero, add_zero] at hl
      split_ifs at hl <;> omega
    obtain ⟨f, n⟩ := am_ok ha hb hl'.1 (by omega)
    refine ⟨f, ?_⟩
    have pa := ha.pos
    have pb := hb.pos
    have hm : 0 < (val a + val b) / 2 := by linarith only [pa, pb]
    have hg : 0 < Real.sqrt (val a * val b) := Real.sqrt_pos.2 (mul_pos pa pb)
    obtain ⟨r1, -⟩ := ratio_step (δ := 0) (R' := 1 + τ) (a' := (val a + val b) / 2)
      (b' := Real.sqrt (val a * val b)) pa pb hc.1 h1 h2 le_rfl (by norm_num) (by simp) (by simp)
      (by linarith only [hτ]) (by linarith only [hc.2]) (by linarith only [hτ])
    have gm : Real.sqrt (val a * val b) ≤ (val a + val b) / 2 := by
      refine Real.sqrt_le_iff.2 ⟨hm.le, ?_⟩
      have := sq_nonneg (val a - val b); linarith only [this]
    have u1 := agmR_le_max hm.le hg.le
    have u2 := min_le_agmR hm.le hg.le
    rw [agmR_step pa.le pb.le, max_eq_left gm] at u1
    rw [agmR_step pa.le pb.le, min_eq_right gm] at u2
    show |val (amV a b) - _| ≤ _
    generalize agmR (val a) (val b) = F at u1 u2 ⊢
    have hF : 0 < F := hg.trans_le u2
    have k1 : (val a + val b) / 2 ≤ (1 + τ) * F :=
      r1.trans (mul_le_mul_of_nonneg_left u2 (by linarith only [hτ]))
    unfold NearU at n
    rw [abs_of_pos hm] at n
    have k2 : (val a + val b) / 2 ≤ 2 * F :=
      k1.trans (mul_le_mul_of_nonneg_right (by linarith only [hτ1]) hF.le)
    rw [List.length_nil, Nat.cast_zero, mul_zero, zero_add]
    have k3 := abs_le.1 n
    have k4 : (1 + 1 / 2 ^ 40) / 2 ^ 53 * ((val a + val b) / 2) ≤ 2 / 2 ^ 53 * F := by
      have : (1 + τ) * F ≤ (1 + 1 / 2 ^ 13) * F :=
        mul_le_mul_of_nonneg_right (by linarith only [hτ1]) hF.le
      linarith only [this, k1, hF]
    rw [abs_le]; constructor
    · have := mul_nonneg hτ hF.le; linarith only [k3.1, k4, u1, this]
    · linarith only [k3.2, k4, k1]
  | cons R' l ih =>
    intro R e e' a b hn hc hl he he' ha hb h1 h2
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have hl' : Lim s e e' ∧ e ≤ 890 ∧ e' ≤ 1020 := by
      unfold Lim at hl ⊢; simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl
      split_ifs at hl ⊢ <;> omega
    obtain ⟨fa, na⟩ := am_ok ha hb hl'.2.1 (by omega)
    obtain ⟨fg, ng⟩ := gm_ok hl'.1 ha hb
    have pa := ha.pos
    have pb := hb.pos
    have hm : 0 < (val a + val b) / 2 := by linarith only [pa, pb]
    have hg : 0 < Real.sqrt (val a * val b) := Real.sqrt_pos.2 (mul_pos pa pb)
    obtain ⟨gl, gu⟩ := gm_bounds ha.2 hb.2
    have ra := step_rng (by norm_num) fa na (e := e) (e' := e') (by linarith only [ha.2.1, hb.2.1])
      (by linarith only [ha.2.2, hb.2.2])
    obtain ⟨k0, k4⟩ := stepErr_bounds s
    have rg := step_rng k4 fg ng gl gu
    replace na := na.mono (show (1 : ℝ) + 1 / 2 ^ 40 ≤ stepErr s from le_trans (by norm_num) k0)
    have na4 := na.mono k4
    have ng4 := ng.mono k4
    unfold NearU at na4 ng4
    rw [abs_of_pos hm] at na4
    rw [abs_of_pos hg] at ng4
    unfold NearU at na ng
    rw [abs_of_pos hm] at na
    rw [abs_of_pos hg] at ng
    obtain ⟨r1, r2⟩ := ratio_step pa pb c1 h1 h2 (by positivity) (by norm_num) na4 ng4
      (le_trans (by norm_num) c3) c2 c3
    have hn' : l.length ≤ 99 := by rw [List.length_cons] at hn; omega
    obtain ⟨f, h⟩ := ih R' (e + 1) (e' + 1) (amV a b) (gmV s a b) (by omega) c4 (by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl
      rw [show e + 1 + (l.length : ℤ) = e + (l.length + 1) by ring,
        show e' + 1 + (l.length : ℤ) = e' + (l.length + 1) by ring]; exact hl)
      (by omega) (by omega) ra rg r1 r2
    refine ⟨f, ?_⟩
    have p := agmR_perturb (δ := stepErr s / 2 ^ 53) (by positivity) (by linarith only [k4]) na ng
    rw [agmR_step pa.le pb.le] at p
    show |val (itV s l.length (amV a b) (gmV s a b)) - _| ≤ _
    have hF : 0 ≤ agmR (val a) (val b) := NNReal.coe_nonneg _
    have hn0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have hL : (l.length : ℝ) ≤ 99 := by exact_mod_cast hn'
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    generalize agmR (val (amV a b)) (val (gmV s a b)) = G at h p
    generalize agmR (val a) (val b) = F at p hF ⊢
    generalize (l.length : ℝ) = n at h hL hn0 ⊢
    generalize stepErr s = κ at h p k0 k4 ⊢
    have hκ : (κ + 1 / 2 ^ 10) * n ≤ 5 * 99 :=
      mul_le_mul (by linarith only [k4]) hL hn0 (by norm_num)
    have hC : ((κ + 1 / 2 ^ 10) * n + 2) / 2 ^ 53 + τ ≤ 1 / 2 ^ 12 := by linarith only [hκ, hτ1]
    have hC0 : 0 ≤ ((κ + 1 / 2 ^ 10) * n + 2) / 2 ^ 53 + τ := by positivity
    have hG : G ≤ 2 * F := by
      have := mul_le_mul_of_nonneg_right (show κ / 2 ^ 53 ≤ 1 by linarith only [k4]) hF
      linarith only [(abs_le.1 p).2, this]
    have q1 := mul_le_mul_of_nonneg_left (show G - F ≤ 4 / 2 ^ 53 * F by
      have := mul_le_mul_of_nonneg_right (show κ / 2 ^ 53 ≤ 4 / 2 ^ 53 by linarith only [k4]) hF
      linarith only [(abs_le.1 p).2, this]) hC0
    have q2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 4 / 2 ^ 53 * F by positivity)
    have q3 := abs_sub_le (val (itV s l.length (amV a b) (gmV s a b))) G F
    linarith only [h, p, q1, q2, q3]

end Mathri.Special.Agm
