/-
The soundness of the blocks of `Mathri.LaneGeo.checkTn` (`Mathri/F32/LaneTan.lean`): the lanes of
a block from an enclosure of `f(c)` enclose `2^S·f(c + j·d)`, and the enclosure at the next block
holds `f(c + U)`, `U = 2^L·d`, `f = tan` or the identity.

* `hornerN_tanQ`: `hornerN` evaluates `Q_n` at `t/B`, times `B^(n+1)`.
* `tn_series`: `f(c + x·U)`, `0 ≤ x ≤ 1`, as the series of the block, with the bound on its
  remainder (`Mathri.Real.tan_taylor`, `Mathri.Real.tan_add_le`).
* `tnview_coef`, `tnview_eps`: the scalars enclose the coefficients and bound the remainder.
* `lane_tn`, `step_tn`, `blocksTn_spec`: the lanes of a block, the next enclosure, and passing
  blocks.

The regions are in `Mathri.F32.TanRegion`.
-/
module

public import Mathri.F32.AtanReal
public import Mathri.F32.LaneTan
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Mathri.LaneGeo

open Mathri.F32 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  FloatLib.Numerics.Packed

/-! ## Polynomials on naturals -/

private theorem hornerN_real {B : ℕ} (hB : 0 < B) : ∀ (l : List ℕ) (t : ℕ),
    (hornerN l t B : ℝ) = (B : ℝ) ^ (l.length - 1) * qEval l (t / B)
  | [], _ => by simp [hornerN, qEval]
  | [a], t => by simp [hornerN, qEval]
  | a :: b :: l, t => by
    have ih := hornerN_real hB (b :: l) t
    have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
    rw [show hornerN (a :: b :: l) t B = a * B ^ (b :: l).length + t * hornerN (b :: l) t B from rfl]
    push_cast
    rw [ih]
    simp only [List.length_cons, Nat.add_sub_cancel, qEval]
    rw [pow_succ]
    field_simp

private theorem length_qAdd : ∀ l m : List ℕ, (qAdd l m).length = max l.length m.length
  | [], m => by simp [qAdd]
  | a :: l, [] => by simp [qAdd]
  | a :: l, b :: m => by simp [qAdd, length_qAdd l m, Nat.succ_max_succ]

private theorem length_qDer : ∀ l : List ℕ, (qDer l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [qDer, length_qAdd, List.length_cons, length_qDer (b :: l)]
    omega

private theorem length_tanQ : ∀ n : ℕ, (tanQ n).length = n + 2
  | 0 => rfl
  | n + 1 => by
    simp only [tanQ, qMul, length_qAdd, List.length_cons, length_qDer, length_tanQ n]
    omega

/-- `hornerN (tanQ n) t B = B^(n+1)·Q_n(t/B)`. -/
private theorem hornerN_tanQ {B : ℕ} (hB : 0 < B) (n t : ℕ) :
    (hornerN (tanQ n) t B : ℝ) = (B : ℝ) ^ (n + 1) * qEval (tanQ n) (t / B) := by
  rw [hornerN_real hB, length_tanQ]; rfl

/-! ## The function and its series -/

/-- The function of a region: the identity (`lin`) or `tan`. -/
noncomputable def fTn (lin : Bool) (x : ℝ) : ℝ := if lin then x else Real.tan x

/-- The coefficient of `x^n`, `x = j/2^L`, in a block from `c`: `U` for the identity (`n = 1`),
`Q_n(tan c)/n!·U^n` for `tan`. -/
noncomputable def alphaTn (lin : Bool) (c U : ℝ) (n : ℕ) : ℝ :=
  if lin then (if n = 1 then U else 0) else qEval (tanQ n) (Real.tan c) / n.factorial * U ^ n

/-- The lanes' scale over `2^P`: `2^S = 2^P·σ`. -/
noncomputable def sigTn (C : TCfg) (G : TnCfg) : ℝ := 2 ^ (150 - C.E) / 2 ^ G.e0

private theorem sigTn_pos (C : TCfg) (G : TnCfg) : 0 < sigTn C G := by unfold sigTn; positivity

theorem two_pow_tnS {C : TCfg} {G : TnCfg} (h : G.e0 ≤ C.P + (150 - C.E)) :
    (2 : ℝ) ^ tnS C G = 2 ^ C.P * sigTn C G := by
  unfold tnS sigTn
  rw [show (2 : ℝ) ^ C.P * (2 ^ (150 - C.E) / 2 ^ G.e0) = 2 ^ (C.P + (150 - C.E)) / 2 ^ G.e0 by
    rw [pow_add]; ring, eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel h]

/-- `U` lies in `[ul, uh]/2^G`. -/
structure UEnc (G : TnCfg) (U : ℝ) : Prop where
  lo : (G.ul : ℝ) / 2 ^ G.G ≤ U
  hi : U ≤ (G.uh : ℝ) / 2 ^ G.G

theorem UEnc.nonneg {G : TnCfg} {U : ℝ} (h : UEnc G U) : 0 ≤ U := le_trans (by positivity) h.lo

/-- The remainder's bound: `0` for the identity, `Q_(D+1)(Tb)/(D+1)!·Uh^(D+1)` for `tan`. -/
noncomputable def errTn (S G Dn uh tHi : ℕ) (lin : Bool) : ℝ :=
  if lin then 0 else
    qEval (tanQ (Dn + 1)) (((tHi * 2 ^ G + 2 * uh * 2 ^ S : ℕ) : ℝ) / (2 ^ (S + G) - 2 * tHi * uh : ℕ)) /
      (Dn + 1).factorial * ((uh : ℝ) / 2 ^ G) ^ (Dn + 1)

/-- **The series of a block**: `f(c + x·U)`, `0 ≤ x ≤ 1`, from `f(c) ≤ tHi/2^S`, with the bound on
the remainder; for `tan`, `c + U < π/2`. -/
theorem tn_series {S Dn : ℕ} (hD : 1 ≤ Dn) {G : TnCfg} {c U : ℝ} (hc0 : 0 ≤ c) (hc : G.lin = false → c < Real.pi / 2)
    (hU : UEnc G U) {tHi : ℕ} (hT : 2 ^ S * fTn G.lin c ≤ tHi)
    (hok : G.lin = true ∨ (G.uh ≤ 2 ^ G.G ∧ 2 * tHi * G.uh < 2 ^ (S + G.G)))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (G.lin = false → c + U < Real.pi / 2) ∧
    ∃ r : ℝ, |r| ≤ errTn S G.G Dn G.uh tHi G.lin ∧
      fTn G.lin (c + x * U) = fTn G.lin c +
        ∑ i ∈ Finset.range Dn, alphaTn G.lin c U (i + 1) * x ^ (i + 1) + r := by
  have hU0 := hU.nonneg
  cases hlin : G.lin with
  | true =>
    refine ⟨fun h => absurd h (by simp), 0, by simp [errTn], ?_⟩
    simp only [fTn, alphaTn, ↓reduceIte, add_zero]
    obtain ⟨D', rfl⟩ : ∃ D', Dn = D' + 1 := ⟨Dn - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hz : ∑ i ∈ Finset.range D', (if i + 1 + 1 = 1 then U else 0) * x ^ (i + 1 + 1) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp
    rw [hz]; simp; ring
  | false =>
    have hc' := hc hlin
    rcases hok with h | ⟨hu1, hTU⟩
    · rw [hlin] at h; exact absurd h (by simp)
    have hS : (0 : ℝ) < 2 ^ S := by positivity
    have hGp : (0 : ℝ) < 2 ^ G.G := by positivity
    set Th : ℝ := tHi / 2 ^ S
    set Uh : ℝ := G.uh / 2 ^ G.G
    have hTc : Real.tan c ≤ Th := by
      rw [le_div_iff₀ hS]; simp only [fTn, hlin, Bool.false_eq_true, ↓reduceIte] at hT; linarith only [hT]
    have hUh1 : Uh ≤ 1 := by
      rw [div_le_one hGp]; exact_mod_cast hu1
    have hTUh : 2 * Th * Uh < 1 := by
      have : ((2 * tHi * G.uh : ℕ) : ℝ) < 2 ^ (S + G.G) := by exact_mod_cast hTU
      simp only [Th, Uh]; rw [pow_add] at this; push_cast at this
      rw [show 2 * (tHi / 2 ^ S : ℝ) * (G.uh / 2 ^ G.G) = 2 * tHi * G.uh / (2 ^ S * 2 ^ G.G) by
        field_simp, div_lt_one (by positivity)]
      exact this
    have hTh0 : 0 ≤ Th := by positivity
    have hTU' : 2 * Th * U < 1 := lt_of_le_of_lt (by
      have := hU.hi; nlinarith only [this, hTh0]) hTUh
    obtain ⟨hcu, htb⟩ := tan_add_le hc0 hc' hU0 (le_trans hU.hi hUh1) hTc hTU'
    refine ⟨fun _ => hcu, ?_⟩
    have hu0 : 0 ≤ x * U := mul_nonneg hx0 hU0
    have huU : x * U ≤ U := by nlinarith only [hx1, hU0]
    obtain ⟨ξ, hξ1, hξ2, hser⟩ := tan_taylor hc0 hu0 (by linarith only [hcu, huU]) Dn
    set r := qEval (tanQ (Dn + 1)) (Real.tan ξ) / (Dn + 1).factorial * (x * U) ^ (Dn + 1)
    refine ⟨r, ?_, ?_⟩
    · -- `0 ≤ r ≤ Q(Tb)/(D+1)!·Uh^(D+1)`
      have hξ0 : 0 ≤ ξ := le_trans hc0 hξ1
      have hξπ : ξ ≤ Real.pi / 2 := by linarith only [hξ2, huU, hcu]
      have htξ0 : 0 ≤ Real.tan ξ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (x := ξ) hξ0 hξπ
      have htξ : Real.tan ξ ≤ Real.tan (c + U) := by
        have hξU : ξ ≤ c + U := by linarith only [hξ2, huU]
        rcases eq_or_lt_of_le hξU with h | h
        · rw [h]
        · exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith only [hξ0, Real.pi_pos]) hcu h).le
      have hden : (0 : ℝ) < 1 - 2 * Th * Uh := by linarith only [hTUh]
      have hb1 : (Th + 2 * U) / (1 - 2 * Th * U) ≤ (Th + 2 * Uh) / (1 - 2 * Th * Uh) := by
        rw [div_le_div_iff₀ (by linarith only [hTU']) hden]
        have hd : 0 ≤ (Th ^ 2 + 1) * (Uh - U) := mul_nonneg (by positivity) (by linarith only [hU.hi])
        nlinarith only [hd]
      have hTb : (Th + 2 * Uh) / (1 - 2 * Th * Uh) =
          (((tHi * 2 ^ G.G + 2 * G.uh * 2 ^ S : ℕ) : ℝ) / (2 ^ (S + G.G) - 2 * tHi * G.uh : ℕ)) := by
        rw [Nat.cast_sub (le_of_lt hTU)]
        simp only [Th, Uh]; push_cast; rw [pow_add]; field_simp
      have hq := qEval_mono (tanQ (Dn + 1)) htξ0 (le_trans htξ (le_trans htb (le_trans hb1 hTb.le)))
      have hq0 := qEval_nonneg (tanQ (Dn + 1)) htξ0
      have hpow : (x * U) ^ (Dn + 1) ≤ Uh ^ (Dn + 1) := pow_le_pow_left₀ hu0 (le_trans huU hU.hi) _
      have hr0 : 0 ≤ r := by positivity
      rw [abs_of_nonneg hr0]
      simp only [errTn, Bool.false_eq_true, ↓reduceIte]
      calc r = qEval (tanQ (Dn + 1)) (Real.tan ξ) / (Dn + 1).factorial * (x * U) ^ (Dn + 1) := rfl
        _ ≤ _ := by
          gcongr
          exact div_nonneg (qEval_nonneg _ (by positivity)) (by positivity)
    · simp only [fTn, Bool.false_eq_true, ↓reduceIte] at hser ⊢
      have h0 : qEval (tanQ 0) (Real.tan c) / (Nat.factorial 0 : ℝ) * (x * U) ^ 0 = Real.tan c := by
        simp [tanQ, qEval]
      rw [hser, Finset.sum_range_succ', h0]
      have hs : ∑ k ∈ Finset.range Dn, qEval (tanQ (k + 1)) (Real.tan c) / ((k + 1).factorial : ℝ) *
          (x * U) ^ (k + 1) = ∑ i ∈ Finset.range Dn, alphaTn false c U (i + 1) * x ^ (i + 1) :=
        Finset.sum_congr rfl fun i _ => by
          simp only [alphaTn, Bool.false_eq_true, ↓reduceIte, mul_pow]; ring
      rw [hs]; ring


/-! ## The scalars of a block -/

/-- `2^P·σ·f(c)` lies in `t`, at the start `c ≥ 0` of a block, below `π/2` for `tan`. -/
def TnEnc (C : TCfg) (G : TnCfg) (c : ℝ) (t : ℕ × ℕ) : Prop :=
  0 ≤ c ∧ (G.lin = false → c < Real.pi / 2) ∧
    (t.1 : ℝ) ≤ 2 ^ C.P * (sigTn C G * fTn G.lin c) ∧ 2 ^ C.P * (sigTn C G * fTn G.lin c) ≤ t.2

/-- The real scalar of a row of a block: `σ·α_n` at `2n - 2`, `0` at `2n - 1`. -/
noncomputable def cfTn (C : TCfg) (G : TnCfg) (c U : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then sigTn C G * alphaTn G.lin c U (k / 2 + 1) else 0

private theorem fTn_nonneg {lin : Bool} {c : ℝ} (hc0 : 0 ≤ c) (hc : lin = false → c < Real.pi / 2) :
    0 ≤ fTn lin c := by
  unfold fTn
  cases lin
  · exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two hc0 (hc rfl).le
  · exact hc0

theorem cfTn_nonneg {C : TCfg} {G : TnCfg} {c U : ℝ} (hc0 : 0 ≤ c)
    (hc : G.lin = false → c < Real.pi / 2) (hU : 0 ≤ U) (k : ℕ) : 0 ≤ cfTn C G c U k := by
  have hs := sigTn_pos C G
  unfold cfTn alphaTn
  split
  · cases hl : G.lin
    · have := qEval_nonneg (tanQ (k / 2 + 1)) (fTn_nonneg (lin := false) hc0 (fun _ => hc hl))
      simp only [fTn, Bool.false_eq_true, ↓reduceIte] at this
      simp only [Bool.false_eq_true, ↓reduceIte]
      positivity
    · simp only [↓reduceIte]; split <;> positivity
  · exact le_rfl

private theorem getD_map_range' {f : ℕ → ℕ} {D i : ℕ} (h : i < D) : ((List.range D).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some,
    Option.getD_some]

private theorem getD_replicate_zero (D i : ℕ) : (List.replicate D 0).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

/-- `hornerN (tanQ n) t (2^S)·u^n / (n!·2^(n(S+G))) = 2^S·Q_n(t/2^S)·(u/2^G)^n/n!`. -/
private theorem coef_real (S G n t u : ℕ) :
    ((hornerN (tanQ n) t (2 ^ S) * u ^ n : ℕ) : ℝ) / ((n.factorial * 2 ^ (n * (S + G)) : ℕ) : ℝ) =
      2 ^ S * (qEval (tanQ n) ((t : ℝ) / 2 ^ S) / n.factorial * ((u : ℝ) / 2 ^ G) ^ n) := by
  have h := hornerN_tanQ (B := 2 ^ S) (Nat.two_pow_pos S) n t
  push_cast at h ⊢
  rw [h, div_pow, mul_add, pow_add, pow_add, pow_succ, ← pow_mul, ← pow_mul, ← pow_mul]
  have : (0 : ℝ) < n.factorial := by positivity
  field_simp
  ring

/-- **The coefficients of a block** enclose `2^P·σ·α_n`. -/
theorem tnview_coef {C : TCfg} {G : TnCfg} (he : G.e0 ≤ C.P + (150 - C.E)) {c U : ℝ}
    {t : ℕ × ℕ} (ht : TnEnc C G c t) (hU : UEnc G U) {k : ℕ} (hk : k < 2 * G.Dn) :
    ((tnAt C G t).aLo.getD k 0 : ℝ) ≤ 2 ^ C.P * cfTn C G c U k ∧
      2 ^ C.P * cfTn C G c U k ≤ (tnAt C G t).aHi.getD k 0 := by
  obtain ⟨hc0, hc, h1, h2⟩ := ht
  have hS := two_pow_tnS he
  set S := tnS C G
  have hk2 : k / 2 < G.Dn := by omega
  have hlen : ∀ f : ℕ → ℕ, ((List.range G.Dn).map f).length = (List.replicate G.Dn 0).length := by
    simp
  unfold tnAt tnview cfTn alphaTn
  cases hl : G.lin
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [getD_inter _ _ (hlen _), getD_inter _ _ (hlen _)]
    split
    · rw [getD_map_range' hk2, getD_map_range' hk2]
      simp only [fTn, hl, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have hS0 : (0 : ℝ) < 2 ^ S := by positivity
      have hT0 : 0 ≤ Real.tan c := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hc0 (hc hl).le
      have e : 2 ^ C.P * (sigTn C G * (qEval (tanQ (k / 2 + 1)) (Real.tan c) /
          ((k / 2 + 1).factorial : ℝ) * U ^ (k / 2 + 1))) =
          2 ^ S * (qEval (tanQ (k / 2 + 1)) (Real.tan c) / ((k / 2 + 1).factorial : ℝ) *
            U ^ (k / 2 + 1)) := by rw [hS]; ring
      rw [e]
      have hf : (0 : ℝ) < (k / 2 + 1).factorial := by positivity
      have h1' : (t.1 : ℝ) ≤ 2 ^ S * Real.tan c := by rw [hS, mul_assoc]; exact h1
      have h2' : 2 ^ S * Real.tan c ≤ (t.2 : ℝ) := by rw [hS, mul_assoc]; exact h2
      constructor
      · refine le_trans (Nat.cast_div_le) ?_
        rw [coef_real]
        have ht1 : (t.1 : ℝ) / 2 ^ S ≤ Real.tan c := by
          rw [div_le_iff₀ hS0]; linarith only [h1']
        have hq := qEval_mono (tanQ (k / 2 + 1)) (by positivity) ht1
        have hu := pow_le_pow_left₀ (by positivity) hU.lo (k / 2 + 1)
        apply mul_le_mul_of_nonneg_left _ hS0.le
        exact mul_le_mul (div_le_div_of_nonneg_right hq hf.le) hu (by positivity)
          (div_nonneg (qEval_nonneg _ hT0) hf.le)
      · refine le_trans ?_ (le_cdiv_real _ _ (by positivity))
        rw [coef_real]
        have ht2 : Real.tan c ≤ (t.2 : ℝ) / 2 ^ S := by
          rw [le_div_iff₀ hS0]; linarith only [h2']
        have hq := qEval_mono (tanQ (k / 2 + 1)) hT0 ht2
        have hu := pow_le_pow_left₀ hU.nonneg hU.hi (k / 2 + 1)
        apply mul_le_mul_of_nonneg_left _ hS0.le
        exact mul_le_mul (div_le_div_of_nonneg_right hq hf.le) hu (pow_nonneg hU.nonneg _)
          (div_nonneg (qEval_nonneg _ (le_trans hT0 ht2)) hf.le)
    · simp
  · simp only [↓reduceIte]
    rw [getD_inter _ _ (hlen _), getD_inter _ _ (hlen _)]
    split
    · rw [getD_map_range' hk2, getD_map_range' hk2]
      split
      · rename_i h0
        simp only [h0, zero_add, ↓reduceIte]
        have e : 2 ^ C.P * (sigTn C G * U) = 2 ^ S * U := by rw [hS]; ring
        rw [e]
        constructor
        · refine le_trans Nat.cast_div_le ?_
          push_cast
          rw [mul_comm, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hU.lo (by positivity)
        · refine le_trans ?_ (le_cdiv_real _ _ (by positivity))
          push_cast
          rw [mul_comm (G.uh : ℝ), mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hU.hi (by positivity)
      · rename_i h0
        have : ¬ (k / 2 + 1 = 1) := by omega
        simp [show ¬ k ≤ 1 by omega]
    · simp

/-- **The bound on the remainder**: `2^P·σ·err ≤ eps`. -/
theorem tnview_eps {C : TCfg} {G : TnCfg} (he : G.e0 ≤ C.P + (150 - C.E)) {t : ℕ × ℕ}
    (hok : tnOK C G t = true) :
    2 ^ C.P * (sigTn C G * errTn (tnS C G) G.G G.Dn G.uh t.2 G.lin) ≤ ((tnAt C G t).eps : ℝ) := by
  have hS := two_pow_tnS he
  unfold tnAt tnview errTn
  cases hl : G.lin
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [tnOK, hl, Bool.false_or, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
    obtain ⟨-, hTU⟩ := hok
    set td := 2 ^ (tnS C G + G.G) - 2 * t.2 * G.uh
    set tn := t.2 * 2 ^ G.G + 2 * G.uh * 2 ^ tnS C G
    have htd : 0 < td := Nat.sub_pos_of_lt hTU
    refine le_trans (le_of_eq ?_) (le_cdiv_real _ _ (by positivity))
    have h := hornerN_tanQ (B := td) htd (G.Dn + 1) tn
    push_cast
    rw [h, ← mul_assoc, ← hS]
    have : (0 : ℝ) < td := by exact_mod_cast htd
    rw [div_pow, ← pow_mul, show G.G * (G.Dn + 1) = (G.Dn + 1) * G.G by ring]
    field_simp
  · simp


/-! ## Blocks -/

theorem tnAt_tLo (C : TCfg) (G : TnCfg) (t : ℕ × ℕ) : (tnAt C G t).tLo = t.1 := by
  unfold tnAt tnview; split <;> rfl

theorem tnAt_tHi (C : TCfg) (G : TnCfg) (t : ℕ × ℕ) : (tnAt C G t).tHi = t.2 := by
  unfold tnAt tnview; split <;> rfl

/-- The facts of `tncfgOK`. -/
theorem tncfgOK_facts {C : TCfg} {G : TnCfg} (h : tncfgOK C G = true) :
    cfgOK C = true ∧ C.D = 2 * G.Dn ∧ G.L * G.Dn ≤ C.P ∧ 1 ≤ G.Dn ∧ G.Dn ≤ 16 ∧ G.L ≤ 20 ∧
      G.e0 ≤ C.P + (150 - C.E) := by
  simp only [tncfgOK, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem tnOK_facts {C : TCfg} {G : TnCfg} {t : ℕ × ℕ} (h : tnOK C G t = true) :
    G.lin = true ∨ (G.uh ≤ 2 ^ G.G ∧ 2 * t.2 * G.uh < 2 ^ (tnS C G + G.G)) := by
  simp only [tnOK, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  exact h

/-- The rows of a region's blocks, as `lane_enc_gen` takes them. -/
theorem aRows_facts' {C : TCfg} {G : TnCfg} (h : tncfgOK C G = true) :
    RowsLt C.W (C.P + 1) C.D (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn) ∧
      ∀ i < C.D, ∀ j < 2 ^ G.L, (lane C.W j ((aRows C.W C.P G.L G.Dn).getD i 0) : ℝ) =
        2 ^ C.P * ((j : ℝ) / 2 ^ G.L) ^ (i / 2 + 1) := by
  obtain ⟨hc, hD, hLD, hD1, hD16, hL, -⟩ := tncfgOK_facts h
  exact aRows_facts (G := ⟨G.L, G.Dn, 1, 0, 0⟩)
    (by simp only [acfgOK, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, hc, hD, true_and]; omega)

/-- The block's sum, with the coefficients on the even rows. -/
private theorem sum_cfTn (C : TCfg) (G : TnCfg) (c U x : ℝ) :
    ∑ i ∈ Finset.range (2 * G.Dn), (if i % 2 = 0 then cfTn C G c U i * x ^ (i / 2 + 1) else 0) -
      ∑ i ∈ Finset.range (2 * G.Dn), (if i % 2 = 1 then cfTn C G c U i * x ^ (i / 2 + 1) else 0) =
      sigTn C G * ∑ i ∈ Finset.range G.Dn, alphaTn G.lin c U (i + 1) * x ^ (i + 1) := by
  rw [sum_pairs, sum_pairs, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m0 : (2 * i) % 2 = 0 := by omega
  have m1 : (2 * i + 1) % 2 = 1 := by omega
  have d0 : (2 * i) / 2 = i := by omega
  simp only [cfTn, m0, m1, d0, ↓reduceIte, one_ne_zero, zero_ne_one, add_zero]
  ring

/-- **The lanes of a block** from `t` enclose `2^P·σ·f(c + (j/2^L)·U)`. -/
theorem lane_tn {C : TCfg} {G : TnCfg} (h : tncfgOK C G = true) {c U : ℝ} {t : ℕ × ℕ}
    (ht : TnEnc C G c t) (hU : UEnc G U) (hok : tnOK C G t = true)
    (hv : viewOK C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn) (tnAt C G t) = true)
    {j : ℕ} (hj : j < 2 ^ G.L) :
    (lane C.W j (lanesTn C G t).1 : ℝ) ≤ 2 ^ C.P * (sigTn C G * fTn G.lin (c + (j / 2 ^ G.L) * U)) ∧
      2 ^ C.P * (sigTn C G * fTn G.lin (c + (j / 2 ^ G.L) * U)) ≤ lane C.W j (lanesTn C G t).2 := by
  obtain ⟨hc, hD, -, hD1, -, -, he⟩ := tncfgOK_facts h
  obtain ⟨hR, hX⟩ := aRows_facts' h
  have hS := two_pow_tnS he
  have hx0 : (0 : ℝ) ≤ j / 2 ^ G.L := by positivity
  have hx1 : (j : ℝ) / 2 ^ G.L ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hj.le
  have hT2 : 2 ^ tnS C G * fTn G.lin c ≤ t.2 := by rw [hS, mul_assoc]; exact ht.2.2.2
  obtain ⟨-, r, hr, hser⟩ := tn_series (S := tnS C G) hD1 ht.1 ht.2.1 hU hT2 (tnOK_facts hok) hx0 hx1
  have hsig := sigTn_pos C G
  have e := lane_enc_gen hc hR hv hj (X := fun k => ((j : ℝ) / 2 ^ G.L) ^ (k / 2 + 1))
    (Cf := cfTn C G c U) (fun i => by positivity) (cfTn_nonneg ht.1 ht.2.1 hU.nonneg)
    (fun i hi => hX i hi j hj) (fun i hi => tnview_coef he ht hU (by omega))
    (T := sigTn C G * fTn G.lin c) (by rw [tnAt_tLo]; exact ht.2.2.1) (by rw [tnAt_tHi]; exact ht.2.2.2)
    (tnview_eps he hok) (rr := sigTn C G * r)
    (by rw [abs_mul, abs_of_pos hsig]; exact mul_le_mul_of_nonneg_left hr hsig.le)
  rw [hD, add_sub_assoc, sum_cfTn] at e
  have hv : sigTn C G * fTn G.lin (c + (j / 2 ^ G.L) * U) = sigTn C G * fTn G.lin c +
      sigTn C G * ∑ i ∈ Finset.range G.Dn, alphaTn G.lin c U (i + 1) * ((j : ℝ) / 2 ^ G.L) ^ (i + 1) +
      sigTn C G * r := by rw [hser]; ring
  rw [hv]
  exact e

/-- **The enclosure at the next block**, and `c + U` in the domain of `tan`. -/
theorem step_tn {C : TCfg} {G : TnCfg} (h : tncfgOK C G = true) {c U : ℝ} {t : ℕ × ℕ}
    (ht : TnEnc C G c t) (hU : UEnc G U) (hok : tnOK C G t = true) :
    TnEnc C G (c + U) (stepA C.D (tnAt C G t)) := by
  obtain ⟨hc, hD, -, hD1, -, -, he⟩ := tncfgOK_facts h
  have hS := two_pow_tnS he
  have hT2 : 2 ^ tnS C G * fTn G.lin c ≤ t.2 := by rw [hS, mul_assoc]; exact ht.2.2.2
  obtain ⟨hcu, r, hr, hser⟩ := tn_series (S := tnS C G) hD1 ht.1 ht.2.1 hU hT2 (tnOK_facts hok)
    zero_le_one le_rfl
  have hsig := sigTn_pos C G
  have hc1 : 0 ≤ c + U := add_nonneg ht.1 hU.nonneg
  have hcu' : G.lin = false → c + U < Real.pi / 2 := hcu
  simp only [one_mul, one_pow, mul_one] at hser
  have hmain := stepA_enc (P := C.P) (K := C.D) (Cf := cfTn C G c U)
    (fun i hi => tnview_coef he ht hU (by omega))
    (T := sigTn C G * fTn G.lin c) (by rw [tnAt_tLo]; exact ht.2.2.1) (by rw [tnAt_tHi]; exact ht.2.2.2)
    (tnview_eps he hok) (rr := sigTn C G * r)
    (by rw [abs_mul, abs_of_pos hsig]; exact mul_le_mul_of_nonneg_left hr hsig.le)
  have hsum := sum_cfTn C G c U 1
  simp only [one_pow, mul_one] at hsum
  rw [hD, add_sub_assoc, hsum] at hmain
  have hv : sigTn C G * fTn G.lin (c + U) = sigTn C G * fTn G.lin c +
      sigTn C G * ∑ i ∈ Finset.range G.Dn, alphaTn G.lin c U (i + 1) + sigTn C G * r := by
    rw [hser]; ring
  have hV : 0 ≤ sigTn C G * fTn G.lin (c + U) := mul_nonneg hsig.le (fTn_nonneg hc1 hcu')
  rw [hv] at hV
  obtain ⟨m1, m2⟩ := hmain hV
  refine ⟨hc1, hcu', ?_, ?_⟩ <;> rw [hv, hD]
  · exact m1
  · exact m2

private theorem chainTn_succ (C : TCfg) (G : TnCfg) (b : ℕ) (t : ℕ × ℕ) :
    chainTn C G (b + 1) t = chainTn C G b (stepA C.D (tnAt C G t)) := rfl

/-- **Passing blocks**: at each, the enclosure holds, the block's checks pass and so does every
lane it checks; their end lies in `tEnd`. -/
theorem blocksTn_spec {C : TCfg} {G : TnCfg} (h : tncfgOK C G = true) {U : ℝ} (hU : UEnc G U)
    {exc : List (ℕ × ℕ)} {tEnd : ℕ × ℕ} :
    ∀ (k b : ℕ) (t : ℕ × ℕ) (c : ℝ), blocksTn C G (aRows C.W C.P G.L G.Dn) exc tEnd k b t = true →
      TnEnc C G c t →
      (∀ i < k, TnEnc C G (c + i * U) (chainTn C G i t) ∧ tnOK C G (chainTn C G i t) = true ∧
        blockT C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn) (excAt exc (b + i))
          (tnAt C G (chainTn C G i t)) = true) ∧
      TnEnc C G (c + k * U) tEnd
  | 0, b, t, c, hb, ht => by
    simp only [blocksTn, Bool.and_eq_true, Nat.ble_eq] at hb
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    have h1 : (tEnd.1 : ℝ) ≤ t.1 := by exact_mod_cast hb.1
    have h2 : (t.2 : ℝ) ≤ tEnd.2 := by exact_mod_cast hb.2
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact ⟨ht.1, ht.2.1, h1.trans ht.2.2.1, ht.2.2.2.trans h2⟩
  | k + 1, b, t, c, hb, ht => by
    simp only [blocksTn, Bool.and_eq_true] at hb
    obtain ⟨⟨hok, hblk⟩, hrest⟩ := hb
    obtain ⟨hl, hend⟩ := blocksTn_spec h hU k (b + 1) _ (c + U) hrest (step_tn h ht hU hok)
    refine ⟨fun i hi => ?_, ?_⟩
    · cases i with
      | zero => simpa using ⟨ht, hok, hblk⟩
      | succ i =>
        obtain ⟨a1, a2, a3⟩ := hl i (by omega)
        rw [chainTn_succ]
        refine ⟨?_, a2, ?_⟩
        · rw [show c + ((i + 1 : ℕ) : ℝ) * U = c + U + i * U by push_cast; ring]; exact a1
        · rwa [show b + (i + 1) = b + 1 + i by ring]
    · rw [show c + ((k + 1 : ℕ) : ℝ) * U = c + U + k * U by push_cast; ring]; exact hend

end Mathri.LaneGeo
