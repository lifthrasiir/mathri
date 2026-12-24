/-
The zero cells of the accurate path of `lgamma` and `tgamma` (`zcells`): around a negative zero of
`log |Γ|`, at `x` with `u = x·2^s - C/2^192`, `|u| ≤ ρ/2^192`, the polynomial
`zP(u) = kw + u·B(u)` is within `2^-130·|log |Γ(x)||` of `log |Γ(x)|`, and `|log |Γ(x)|| ≥ 2^-60`,
for every `x` of the lattice `2^-g·ℤ` (`ZCellA.ok_spec`): every binary64 `x` of the cell is one.

The check (`ZCellA.ok`), on rationals, with `c = C/2^(192+s)`, `R = ρ/2^(192+s)`, `h = x - c`:
the relative Taylor model `Mathri.Real.zTMK` of `log |Γ(c + h)| - log |Γ(c)|` against the
polynomial (`E1`), the slope `M` of the model, FloatLib's enclosure of `log |Γ(c)|` (`Kb`, `Ek`),
and the distance `dm` of `c` from the lattice. A zero of `log |Γ|` lies within `dm` of `c`, but no
point of the lattice does, hence the relative bound at every lattice point.
-/
module

public import Mathri.Real.LogGammaTM1K
public import Mathri.Real.ListPoly
public import Mathri.Lgamma.Spec
public import Mathri.Tgamma.F64.Cell
public import FloatLib.Numerics.Enclosure.Special.Gamma

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real FloatLib.Numerics
open Mathri.Tgamma (pscale pv_pscale)

/-- A zero cell: the data `[s, C, ρ, kw, b₁, …]` of `zcells` and the parameters of the check:
`m`, `N`, `n`, `K`, `N'` of the Taylor model, the precision `p` of `log |Γ(c)|`, the lattice
`2^-g·ℤ` and the distance `dm` of `c` from it. -/
structure ZCellA where
  s : ℕ
  C : ℤ
  ρ : ℤ
  kw : ℤ
  bs : List ℤ
  m : ℕ
  N : ℕ
  n : ℕ
  K : ℕ
  N' : ℕ
  p : ℕ
  g : ℕ
  dm : ℚ

namespace ZCellA

/-- The cell of an entry of `zcells` with the parameters of its check. -/
def ofData (z : List ℤ) (m N n K N' p g : ℕ) (dm : ℚ) : ZCellA :=
  ⟨(z.getD 0 0).toNat, z.getD 1 0, z.getD 2 0, z.getD 3 0, z.drop 4, m, N, n, K, N', p, g, dm⟩

def c (z : ZCellA) : ℚ := z.C / 2 ^ (192 + z.s)
def R (z : ZCellA) : ℚ := z.ρ / 2 ^ (192 + z.s)
/-- The polynomial in `u`, constant term included. -/
def zP (z : ZCellA) : List ℚ := (z.kw :: z.bs).map fun a : ℤ => (a : ℚ) / 2 ^ 192
/-- `u·B(u)`. -/
def Q (z : ZCellA) : List ℚ := 0 :: z.bs.map fun a : ℤ => (a : ℚ) / 2 ^ 192
/-- The Taylor model of `log |Γ(c + h)| - log |Γ(c)|` on `|h| ≤ R`. -/
def T (z : ZCellA) : TMod :=
  if h : 0 < z.c + z.m then zTMK z.K z.c z.R z.m h z.N z.n z.K z.N' else ⟨[], 0⟩
/-- `T - u·B(u)` in `h`, `u = 2^s·h`. -/
def D (z : ZCellA) : List ℚ := padd z.T.p (psmul (-1) (pscale z.Q (2 ^ z.s)))
def E1 (z : ZCellA) : ℚ := z.T.e + pabs z.D.tail z.R
/-- The slope of the model: `|log |Γ(c + h)| - log |Γ(c)|| ≥ M·|h|`. -/
def M (z : ZCellA) : ℚ := |z.T.p.getD 1 0| - z.R * pabs z.T.p.tail.tail z.R - z.T.e
def I (z : ZCellA) : RationalInterval := Enclosure.lgamma z.c z.p
def Kb (z : ZCellA) : ℚ := max |z.I.lo| |z.I.hi|
def Ek (z : ZCellA) : ℚ := max |(z.kw : ℚ) / 2 ^ 192 - z.I.lo| |(z.kw : ℚ) / 2 ^ 192 - z.I.hi|
/-- The lower bound of `|log |Γ(x)||` on the lattice. -/
def lb (z : ZCellA) : ℚ := z.M * z.dm - z.Kb
/-- The distance of `c·2^g` from the integers. -/
def frac (z : ZCellA) : ℚ :=
  min (z.c * 2 ^ z.g - ⌊z.c * 2 ^ z.g⌋) (⌈z.c * 2 ^ z.g⌉ - z.c * 2 ^ z.g)

/-- The check of a zero cell. -/
def ok (z : ZCellA) : Bool :=
  decide (0 ≤ z.R) && decide (0 < z.c + z.m) && decide (z.R < z.c + z.m) &&
    (List.range z.m).all (fun j => decide (z.R < |z.c + j|)) &&
    decide (z.c.den ≠ 1) && decide (2 ≤ z.T.p.length) && decide (z.T.p.headI = 0) &&
    decide (z.dm * 2 ^ z.g ≤ z.frac) && decide ((2 : ℚ) ^ 52 ≤ (|z.c| - z.R) * 2 ^ z.g) &&
    decide (0 < z.M) && decide (0 ≤ z.E1) && decide (z.E1 ≤ z.M / 2 ^ 140) &&
    decide (1 / 2 ^ 60 ≤ z.lb) &&
    decide (z.E1 / z.M * z.Kb + z.Ek ≤ z.lb / 2 ^ 131)

/-- The point `x = c + h` in terms of `u = x·2^s - C/2^192`. -/
theorem c_add (z : ZCellA) (x : ℝ) :
    (z.c : ℝ) + (x * 2 ^ z.s - (z.C : ℝ) / 2 ^ 192) / 2 ^ z.s = x := by
  unfold c
  push_cast
  rw [pow_add]
  field_simp
  ring

private theorem frac_le (z : ZCellA) (k : ℤ) :
    (z.frac : ℝ) ≤ |(k : ℝ) - z.c * 2 ^ z.g| := by
  have h1 : z.frac ≤ z.c * 2 ^ z.g - ⌊z.c * 2 ^ z.g⌋ := min_le_left _ _
  have h2 : z.frac ≤ ⌈z.c * 2 ^ z.g⌉ - z.c * 2 ^ z.g := min_le_right _ _
  have key : z.frac ≤ |(k : ℚ) - z.c * 2 ^ z.g| := by
    rcases le_or_gt (k : ℚ) (z.c * 2 ^ z.g) with h | h
    · have hk : k ≤ ⌊z.c * 2 ^ z.g⌋ := Int.le_floor.2 h
      have hk' : (k : ℚ) ≤ ⌊z.c * 2 ^ z.g⌋ := by exact_mod_cast hk
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [h])]
      linarith only [h1, hk']
    · have hk : ⌈z.c * 2 ^ z.g⌉ ≤ k := Int.ceil_le.2 h.le
      have hk' : (⌈z.c * 2 ^ z.g⌉ : ℚ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith only [h])]
      linarith only [h2, hk']
  have := (Rat.cast_le (K := ℝ)).2 key
  push_cast at this
  exact this

/-- The cell's points are at least `2^(52 - g)` in magnitude (`x`'s lattice is `2^-g·ℤ`). -/
theorem ok_mag {z : ZCellA} (hok : z.ok = true) {x : ℝ}
    (hu : |x * 2 ^ z.s - (z.C : ℝ) / 2 ^ 192| ≤ (z.ρ : ℝ) / 2 ^ 192) :
    (2 : ℝ) ^ 52 ≤ |x| * 2 ^ z.g := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨-, hmag⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  have hs : (0 : ℝ) < 2 ^ z.s := by positivity
  have hh : |x - z.c| ≤ z.R := by
    have e : x - z.c = (x * 2 ^ z.s - (z.C : ℝ) / 2 ^ 192) / 2 ^ z.s := by
      linarith only [z.c_add x]
    have eR : (z.R : ℝ) = ((z.ρ : ℝ) / 2 ^ 192) / 2 ^ z.s := by
      unfold R; push_cast; rw [pow_add, div_mul_eq_div_div]
    rw [e, eR, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right hu hs.le
  have hm := (Rat.cast_le (K := ℝ)).2 hmag
  push_cast at hm
  have h1 := abs_sub_abs_le_abs_sub (z.c : ℝ) x
  rw [abs_sub_comm] at h1
  have h2 : |(z.c : ℝ)| - z.R ≤ |x| := by linarith only [h1, hh]
  exact hm.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

/-- **A zero cell**: at a lattice point `x = k·2^-g` of the cell, `zP(u)` is within
`2^-130·|log |Γ(x)||` of `log |Γ(x)|`, which is at least `2^-60`. -/
theorem ok_spec {z : ZCellA} (hok : z.ok = true) {x : ℝ} {k : ℤ} (hk : x = k / 2 ^ z.g)
    (hu : |x * 2 ^ z.s - (z.C : ℝ) / 2 ^ 192| ≤ (z.ρ : ℝ) / 2 ^ 192) :
    |lgam x - pv z.zP (x * 2 ^ z.s - (z.C : ℝ) / 2 ^ 192)| ≤ 1 / 2 ^ 130 * |lgam x| ∧
      1 / 2 ^ 60 ≤ |lgam x| := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR0, hcm⟩, hRm⟩, hj⟩, hden⟩, hlen⟩, hT0⟩, hfr⟩, -⟩, hM0⟩, hE00⟩, hE⟩,
    hlb⟩, hfin⟩ := hok
  set u : ℝ := x * 2 ^ z.s - (z.C : ℝ) / 2 ^ 192 with hudef
  set h : ℝ := u / 2 ^ z.s with hhdef
  have hs : (0 : ℝ) < 2 ^ z.s := by positivity
  have hx : (z.c : ℝ) + h = x := by rw [hhdef, hudef]; exact z.c_add x
  have hhu : (2 : ℝ) ^ z.s * h = u := by rw [hhdef]; field_simp
  have hhR : |h| ≤ z.R := by
    have eR : (z.R : ℝ) = ((z.ρ : ℝ) / 2 ^ 192) / 2 ^ z.s := by
      unfold R; push_cast; rw [pow_add, div_mul_eq_div_div]
    rw [hhdef, eR, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right hu hs.le
  have hT : z.T = zTMK z.K z.c z.R z.m hcm z.N z.n z.K z.N' := by simp [ZCellA.T, hcm]
  have htm := tm1_zTMK z.K hcm hR0 hRm (fun j hj' => of_decide_eq_true (hj j hj')) z.N z.n z.K
    z.N' h hhR
  rw [← hT] at htm
  simp only [hx] at htm
  change |lgam x - lgam z.c - pv z.T.p h| ≤ z.T.e * |h| at htm
  have hRr : (0 : ℝ) ≤ z.R := by exact_mod_cast hR0
  have hha := abs_nonneg h
  -- the polynomial against the model
  have hD : pv z.D h = pv z.T.p h - pv z.Q u := by
    rw [ZCellA.D, pv_padd, pv_psmul, pv_pscale]
    push_cast
    rw [hhu]; ring
  have hD0 : z.D.headI = 0 := by
    have hQ : pscale z.Q (2 ^ z.s) = 0 :: (pscale z.Q (2 ^ z.s)).tail := by
      simp [ZCellA.Q, pscale]
    unfold ZCellA.D
    rw [hQ]
    cases ht : z.T.p with
    | nil => rw [ht] at hlen; simp at hlen
    | cons a t =>
      rw [ht] at hT0; simp only [List.headI] at hT0
      simp [psmul, padd, hT0]
  have hDb : |pv z.D h| ≤ (pabs z.D.tail z.R : ℝ) * |h| := by
    have e : pv z.D h = h * pv z.D.tail h := by
      cases hd : z.D with
      | nil => simp
      | cons a t => rw [hd] at hD0; simp only [List.headI] at hD0; simp [hD0]
    rw [e, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_pv_le hhR _) hha
  -- the constant
  have hpole : ∀ m : ℕ, z.c ≠ -(m : ℚ) := fun m e => hden (by rw [e]; simp)
  obtain ⟨i1, i2⟩ := (Enclosure.lgamma_spec hpole z.p).1
  rw [lgamma_eq_log_abs] at i1 i2
  change (z.I.lo : ℝ) ≤ lgam z.c at i1
  change lgam z.c ≤ (z.I.hi : ℝ) at i2
  have hKb : |lgam z.c| ≤ (z.Kb : ℝ) := by
    unfold ZCellA.Kb
    push_cast
    have a := le_max_left |(z.I.lo : ℝ)| |(z.I.hi : ℝ)|
    have b := le_max_right |(z.I.lo : ℝ)| |(z.I.hi : ℝ)|
    have a' := neg_abs_le (z.I.lo : ℝ)
    have b' := le_abs_self (z.I.hi : ℝ)
    rw [abs_le]; constructor <;> linarith only [a, b, a', b', i1, i2]
  have hEk : |lgam z.c - (z.kw : ℝ) / 2 ^ 192| ≤ (z.Ek : ℝ) := by
    unfold ZCellA.Ek
    push_cast
    have a := le_max_left |(z.kw : ℝ) / 2 ^ 192 - (z.I.lo : ℝ)|
      |(z.kw : ℝ) / 2 ^ 192 - (z.I.hi : ℝ)|
    have b := le_max_right |(z.kw : ℝ) / 2 ^ 192 - (z.I.lo : ℝ)|
      |(z.kw : ℝ) / 2 ^ 192 - (z.I.hi : ℝ)|
    have a' := le_abs_self ((z.kw : ℝ) / 2 ^ 192 - (z.I.lo : ℝ))
    have b' := neg_abs_le ((z.kw : ℝ) / 2 ^ 192 - (z.I.hi : ℝ))
    rw [abs_le]; constructor <;> linarith only [a, b, a', b', i1, i2]
  -- the error
  have herr : |lgam x - pv z.zP u| ≤ (z.E1 : ℝ) * |h| + (z.Ek : ℝ) := by
    have ez : pv z.zP u = (z.kw : ℝ) / 2 ^ 192 + pv z.Q u := by
      rw [ZCellA.zP, ZCellA.Q, List.map_cons, pv_cons, pv_cons, Rat.cast_zero, zero_add,
        Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
    have e : lgam x - pv z.zP u = (lgam x - lgam z.c - pv z.T.p h) + pv z.D h +
        (lgam z.c - (z.kw : ℝ) / 2 ^ 192) := by rw [ez, hD]; ring
    rw [e]
    have a := abs_add_le (lgam x - lgam z.c - pv z.T.p h + pv z.D h)
      (lgam z.c - (z.kw : ℝ) / 2 ^ 192)
    have b := abs_add_le (lgam x - lgam z.c - pv z.T.p h) (pv z.D h)
    have e1 : (z.E1 : ℝ) * |h| = z.T.e * |h| + (pabs z.D.tail z.R : ℝ) * |h| := by
      unfold ZCellA.E1; push_cast; ring
    linarith only [a, b, e1, htm, hDb, hEk]
  -- the lower bound of `|log |Γ(x)||`
  have hslope : (z.M : ℝ) * |h| - z.Kb ≤ |lgam x| := by
    obtain ⟨a0, a1, t, hPt⟩ : ∃ a0 a1 t, z.T.p = a0 :: a1 :: t := by
      match hp : z.T.p with
      | [] => rw [hp] at hlen; simp at hlen
      | [_] => rw [hp] at hlen; simp at hlen
      | a0 :: a1 :: t => exact ⟨a0, a1, t, rfl⟩
    have h0 : a0 = 0 := by rw [hPt] at hT0; simpa using hT0
    have hpv : pv z.T.p h = h * ((a1 : ℝ) + h * pv t h) := by
      rw [hPt]; simp only [pv_cons, h0, Rat.cast_zero, zero_add]
    have hq := abs_pv_le hhR t
    have hzq : |h * pv t h| ≤ z.R * pabs t z.R := by
      rw [abs_mul]; exact mul_le_mul hhR hq (abs_nonneg _) hRr
    have h3 := abs_sub_abs_le_abs_sub (a1 : ℝ) (-(h * pv t h))
    rw [sub_neg_eq_add, abs_neg] at h3
    have hslo : |(a1 : ℝ)| - z.R * pabs t z.R ≤ |(a1 : ℝ) + h * pv t h| := by
      linarith only [h3, hzq]
    have hP : (|(a1 : ℝ)| - z.R * pabs t z.R) * |h| ≤ |pv z.T.p h| := by
      rw [hpv, abs_mul, mul_comm |h|]
      exact mul_le_mul_of_nonneg_right hslo hha
    have eM : (z.M : ℝ) * |h| = (|(a1 : ℝ)| - z.R * pabs t z.R) * |h| - z.T.e * |h| := by
      unfold ZCellA.M
      rw [hPt]
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.tail_cons]
      push_cast; ring
    have h4 := abs_sub_abs_le_abs_sub (pv z.T.p h) (lgam x - lgam z.c)
    rw [abs_sub_comm (pv z.T.p h)] at h4
    have h5 := abs_sub (lgam x) (lgam z.c)
    linarith only [hP, eM, h4, h5, htm, hKb]
  have hdm : (z.dm : ℝ) ≤ |h| := by
    have hg : (0 : ℝ) < 2 ^ z.g := by positivity
    have hf := (Rat.cast_le (K := ℝ)).2 hfr
    push_cast at hf
    have hfl := z.frac_le k
    have e : |h| * 2 ^ z.g = |(k : ℝ) - z.c * 2 ^ z.g| := by
      have : (k : ℝ) - z.c * 2 ^ z.g = h * 2 ^ z.g := by
        have hxk : x * 2 ^ z.g = k := by rw [hk]; field_simp
        rw [← hxk, ← hx]; ring
      rw [this, abs_mul, abs_of_pos hg]
    exact le_of_mul_le_mul_right (by linarith only [hf, hfl, e]) hg
  have hMr : (0 : ℝ) < z.M := by exact_mod_cast hM0
  have hlbL : (z.lb : ℝ) ≤ |lgam x| := by
    have h1 := mul_le_mul_of_nonneg_left hdm hMr.le
    have e : (z.lb : ℝ) = z.M * z.dm - z.Kb := by unfold ZCellA.lb; push_cast; ring
    linarith only [h1, e, hslope]
  have hlbR : (1 : ℝ) / 2 ^ 60 ≤ z.lb := by
    have := (Rat.cast_le (K := ℝ)).2 hlb
    simpa using this
  refine And.intro ?_ (hlbR.trans hlbL)
  have hER : (z.E1 : ℝ) ≤ z.M / 2 ^ 140 := by
    have := (Rat.cast_le (K := ℝ)).2 hE
    simpa using this
  have hfinR : (z.E1 : ℝ) / z.M * z.Kb + z.Ek ≤ z.lb / 2 ^ 131 := by
    have := (Rat.cast_le (K := ℝ)).2 hfin
    simpa using this
  have hE0 : (0 : ℝ) ≤ z.E1 := by exact_mod_cast hE00
  have hratio : (z.E1 : ℝ) / z.M ≤ 1 / 2 ^ 140 := by
    rw [div_le_iff₀ hMr]
    linarith only [hER]
  have hmh : |h| ≤ (|lgam x| + z.Kb) / z.M := by
    rw [le_div_iff₀ hMr]
    linarith only [hslope]
  have h1 := mul_le_mul_of_nonneg_left hmh hE0
  have e2 : (z.E1 : ℝ) * ((|lgam x| + z.Kb) / z.M) =
      z.E1 / z.M * |lgam x| + z.E1 / z.M * z.Kb := by ring
  have h2 := mul_le_mul_of_nonneg_right hratio (abs_nonneg (lgam x))
  have h3 := hlbL
  have e3 : (1 : ℝ) / 2 ^ 130 * |lgam x| =
      1 / 2 ^ 140 * |lgam x| + (1 / 2 ^ 130 - 1 / 2 ^ 140) * |lgam x| := by ring
  have h4 : (z.lb : ℝ) / 2 ^ 131 ≤ (1 / 2 ^ 130 - 1 / 2 ^ 140) * |lgam x| := by
    have e4 : (z.lb : ℝ) / 2 ^ 131 = 1 / 2 ^ 131 * z.lb := by ring
    rw [e4]
    exact mul_le_mul (by norm_num) h3
      (by linarith only [hlbR, show (0:ℝ) ≤ 1 / 2 ^ 60 by positivity])
      (by norm_num)
  linarith only [herr, h1, e2, h2, e3, h4, hfinR]

end ZCellA

end Mathri.Lgamma
