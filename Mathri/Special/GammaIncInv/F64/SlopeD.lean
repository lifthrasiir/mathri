/-
The slope's polynomials `Data.D`: near `1/Γ*(a)` for `a ≥ 1` (`dpT_big`) and near `1/Γ(a + 1)` for `a ≤ 1` (`dpT_small`).
-/
module

public import Mathri.Special.GammaIncInv.F64.IrB
public import Mathri.Special.GammaInc.F64.Main
public import Mathri.Special.GammaInc.Moeb
import Mathri.Special.GammaIncInv.F64.Cert.Slope
import Mathri.Special.GammaInc.SmallPQ
import Mathri.Special.GammaInc.SmallB
import Mathri.Special.GammaInc.SmallAll
import Mathri.Special.GammaInc.Large
import all Mathri.Special.GammaInc.F64.Cert.Cell0
import all Mathri.Special.GammaInc.F64.Cert.Cell1
import all Mathri.Special.GammaInc.F64.Cert.Cell2
import all Mathri.Special.GammaInc.F64.Cert.Cell3
import all Mathri.Special.GammaInc.F64.Cert.Cell4
import all Mathri.Special.GammaInc.F64.Cert.Small
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F64 Cheb

set_option exponentiation.threshold 2000

/-- The polynomial of the slope from the entry `o` of the table on. -/
def dpT (f : Bool) (o : BitVec 32) (v : Binary64) : Binary64 :=
  let v2 := v * v
  let v4 := v2 * v2
  let v8 := v4 * v4
  let k := fun j : ℕ => rd Data.D (o + BitVec.ofNat 32 j)
  ma f v8 (ma f v4 (ma f v (k 13) (k 12)) (ma f v2 (ma f v (k 11) (k 10)) (ma f v (k 9) (k 8))))
    (ma f v4 (ma f v2 (ma f v (k 7) (k 6)) (ma f v (k 5) (k 4))) (ma f v2 (ma f v (k 3) (k 2)) (ma f v (k 1) (k 0))))

private theorem dpT_run (f : Bool) (o : BitVec 32) (v : Binary64) :
    dpT f o v = (SL.run (if f then Cert.Slope.sopF else Cert.Slope.sopN) (v :: ((List.range 14).map (fun j => rd Data.D (o + BitVec.ofNat 32 j)) ++ [SL.word 0]))).getD
      (if f then Cert.Slope.ixF else Cert.Slope.ixN) (SL.word 0) := by
  cases f <;> rfl

private theorem sys_s {s y : ℝ} (π : ℕ → ℝ) : Sys s y π [syS] [s] := .cons (by simp [syS, Sy.val, ev, rv, dot]) .nil

theorem ev_colm (t z : ℝ) : ∀ h : Row, ev (h.map fun c => [c]) t z = rv h t
  | [] => rfl
  | c :: h => by simp only [List.map_cons, ev, rv, ev_colm t z h]; ring

/-- The polynomial from its certificates. -/
private theorem dp_near (f : Bool) {o : BitVec 32} {co : List ℕ} {K : Sb} {q : Row} {k m e mF mN eF eN E : ℕ} (hc : (List.range 14).map (fun j => (Data.D.getD ((o + BitVec.ofNat 32 j).toNat % Data.D.length) 0).toNat) ++ [0] = co)
    (RF : rndOK ⟨2 ^ 256, 0⟩ Cert.Slope.sopF [Cert.Slope.avV m e] co Cert.Slope.izF Cert.Slope.ixF 0 0 mF eF = true)
    (RN : rndOK ⟨2 ^ 256, 0⟩ Cert.Slope.sopN [Cert.Slope.avV m e] co Cert.Slope.izN Cert.Slope.ixN 0 0 mN eN = true)
    (PF : polyOK Cert.Slope.sopF [syS] co Cert.Slope.izF Cert.Slope.ixF K k (q.map fun c => [c]) E = true)
    (PN : polyOK Cert.Slope.sopN [syS] co Cert.Slope.izN Cert.Slope.ixN K k (q.map fun c => [c]) E = true)
    (hF : (eF + E * 2 ^ 166) * 2 ^ 48 ≤ 2 ^ 256) (hN : (eN + E * 2 ^ 166) * 2 ^ 48 ≤ 2 ^ 256)
    {v : Binary64} {t : ℝ} (ht : |t| ≤ 2) (fv : Fin64 v) (v1 : |(K.A + K.B * t) / K.E| * 2 ^ 256 ≤ m) (ev1 : |val v - (K.A + K.B * t) / K.E| * 2 ^ 256 ≤ e) :
    Fin64 (dpT f o v) ∧ |val (dpT f o v) - rv q t / 2 ^ k| ≤ 1 / 2 ^ 48 := by
  have ok : SL.Cfg.Ok ⟨2 ^ 256, 0⟩ 0 := ⟨le_refl _, zero_le_one, by rw [zero_mul]; exact Nat.cast_nonneg _, Or.inl rfl⟩
  have hco : (List.range 14).map (fun j => rd Data.D (o + BitVec.ofNat 32 j)) ++ [SL.word 0] = co.map SL.word := by
    rw [← hc, List.map_append, List.map_map]; rfl
  have S : (SL.S : ℝ) = 2 ^ 256 := SL.S_eq
  have g : SL.Goods 0 [Cert.Slope.avV m e] [v] [(K.A + K.B * t) / K.E] := by
    refine ⟨⟨fv, ⟨?_, ?_, ?_, fun h => absurd h (by simp [Cert.Slope.avV])⟩⟩, trivial⟩
    · simp only [Cert.Slope.avV, pow_zero, mul_one, S]; exact v1
    · simp only [Cert.Slope.avV, S]; simp
    · simp only [Cert.Slope.avV, pow_zero, mul_one, S]; exact ev1
  have B : ∀ {e' : ℕ}, (e' + E * 2 ^ 166) * 2 ^ 48 ≤ 2 ^ 256 → (e' : ℝ) / 2 ^ 256 + (E : ℝ) / 2 ^ 90 ≤ 1 / 2 ^ 48 := fun {e'} h => by
    have h' : ((e' : ℝ) + E * 2 ^ 166) * 2 ^ 48 ≤ 2 ^ 256 := by exact_mod_cast h
    rw [show (e' : ℝ) / 2 ^ 256 + (E : ℝ) / 2 ^ 90 = (e' + E * 2 ^ 166) / 2 ^ 256 by ring, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact h'
  rw [dpT_run, hco]
  have hy : ∀ π, Sys ((K.A + K.B * t) / K.E) (((K.a : ℝ) + K.b * (0 : ℝ)) / K.D) π [syS] [(K.A + K.B * t) / K.E] := fun π => sys_s π
  cases f
  · obtain ⟨f1, f2, b1, -, -, b4⟩ := kern_near ok RN PN ht (z := 0) (by norm_num) g hy
    rw [ev_colm] at b4
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨f2, ?_⟩
    have z : val ((SL.run Cert.Slope.sopN ([v] ++ co.map SL.word)).getD Cert.Slope.izN (SL.word 0)) = 0 := by
      have := b1; simp only [Nat.cast_zero, zero_div] at this; exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    rw [z, zero_add] at b4
    exact b4.trans (B hN)
  · obtain ⟨f1, f2, b1, -, -, b4⟩ := kern_near ok RF PF ht (z := 0) (by norm_num) g hy
    rw [ev_colm] at b4
    simp only [ite_true]
    refine ⟨f2, ?_⟩
    have z : val ((SL.run Cert.Slope.sopF ([v] ++ co.map SL.word)).getD Cert.Slope.izF (SL.word 0)) = 0 := by
      have := b1; simp only [Nat.cast_zero, zero_div] at this; exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    rw [z, zero_add] at b4
    exact b4.trans (B hF)

private theorem big_key {C : AC} (HC : C.On) {a t D : ℝ} (a1 : 1 ≤ a) (ht : |t| ≤ 2) (hu : 1 / a = (C.A + C.B * t) / 2 ^ C.i) (h : |D - rv C.h t / 2 ^ 86| ≤ 1 / 2 ^ 48) :
    |D - Real.exp (-lnG a)| ≤ 1 / 2 ^ 47 * Real.exp (-lnG a) := by
  obtain ⟨hI, hJ⟩ := HC.near a1 ht hu
  have hk := AC.norm HC.ok.P HC.ok.F HC.ok.C HC.ok.S HC.ok.E HC.ok.R hI hJ
  obtain ⟨h0, h9, -⟩ := h_low HC.ok.P hI
  unfold AC.k at hk
  have e : Real.exp (-lnG a) / rv C.h t * 2 ^ 86 = Real.exp (-lnG a) / (rv C.h t / 2 ^ 86) := by field_simp
  rw [e] at hk
  generalize rv C.h t / 2 ^ 86 = H at *
  generalize Real.exp (-lnG a) = G at *
  have H0 : 0 < H := by linarith only [h9]
  have k : |G - H| ≤ 1 / 2 ^ 62 * H := by
    have := mul_le_mul_of_nonneg_right hk H0.le
    rw [← abs_of_pos H0, ← abs_mul, abs_of_pos H0, sub_mul, div_mul_cancel₀ _ H0.ne', one_mul] at this; exact this
  have k1 := abs_le.1 k
  have k2 := abs_le.1 h
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith only [k1.1, k1.2, k2.1, k2.2, h9]

/-- **The polynomial for `a ≥ 1`.** -/
theorem dpT_big (f : Bool) {n : ℕ} (hn : n < 5) {a ia : Binary64} (fi : Fin64 ia) (hc : cellR n (val a)) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) :
    Fin64 (dpT f ((BitVec.ofNat 32 n + 1#32) * 14#32) ia) ∧ |val (dpT f ((BitVec.ofNat 32 n + 1#32) * 14#32) ia) - Real.exp (-lnG (val a))| ≤ 1 / 2 ^ 47 * Real.exp (-lnG (val a)) := by
  have I : ∀ {l : ℝ}, 1 ≤ l → l ≤ val a → |val ia - 1 / val a| * 2 ^ 256 ≤ 2 ^ 203 / l + 1 ∧ |1 / val a| * 2 ^ 256 ≤ 2 ^ 256 / l := fun {l} l1 h => by
    have l0 : 0 < l := by linarith only [l1]
    have a0 : 0 < val a := l0.trans_le h
    have q := one_div_le_one_div_of_le l0 h
    have q1 : 1 / l ≤ 1 := by rw [div_le_one l0]; exact l1
    have q0 : 0 < 1 / val a := by positivity
    constructor
    · rw [show val ia - 1 / val a = (val ia * val a - 1) * (1 / val a) by field_simp, abs_mul, abs_of_pos q0]
      have k := mul_le_mul hi q q0.le (by positivity)
      have k2 := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      refine k2.trans ?_
      rw [show (2 : ℝ) ^ 203 / l = 2 ^ 203 * (1 / l) by ring]
      have n : (1 : ℝ) / 2 ^ 400 * 2 ^ 256 ≤ 1 := by norm_num
      have k3 := mul_le_mul n q1 (by positivity) zero_le_one
      have n2 : (1 : ℝ) / 2 ^ 53 * 2 ^ 256 = 2 ^ 203 := by norm_num
      rw [show (1 / 2 ^ 53 + 1 / 2 ^ 400 : ℝ) * (1 / l) * 2 ^ 256 = (1 / 2 ^ 53 * 2 ^ 256) * (1 / l) + (1 / 2 ^ 400 * 2 ^ 256) * (1 / l) by ring, n2]
      linarith only [k3]
    · rw [abs_of_pos q0]
      have := mul_le_mul_of_nonneg_right q (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      refine this.trans (le_of_eq (by ring))
  interval_cases n
  · obtain ⟨h1, h2⟩ : 1 ≤ val a ∧ val a ≤ 2 := by simpa [cellR] using hc
    have a1 : 1 ≤ val a := by linarith only [h1]
    obtain ⟨t, ht, hu⟩ := Cell0.par h1 h2
    obtain ⟨i1, i2⟩ := I (by norm_num) h1
    rw [hu] at i1 i2
    obtain ⟨g1, g2⟩ := dp_near f (o := (BitVec.ofNat 32 0 + 1#32) * 14#32) (by decide +kernel) Cert.Slope.rnd1F Cert.Slope.rnd1N Cert.Slope.pol1F Cert.Slope.pol1N (by decide) (by decide) (v := ia) ht fi
      (by push_cast; exact i2.trans (by norm_num)) (by push_cast; exact i1.trans (by norm_num))
    exact ⟨g1, big_key Cell0.isOn a1 ht hu g2⟩
  · obtain ⟨h1, h2⟩ : 2 ≤ val a ∧ val a ≤ 4 := by simpa [cellR] using hc
    have a1 : 1 ≤ val a := by linarith only [h1]
    obtain ⟨t, ht, hu⟩ := Cell1.par h1 h2
    obtain ⟨i1, i2⟩ := I (by norm_num) h1
    rw [hu] at i1 i2
    obtain ⟨g1, g2⟩ := dp_near f (o := (BitVec.ofNat 32 1 + 1#32) * 14#32) (by decide +kernel) Cert.Slope.rnd2F Cert.Slope.rnd2N Cert.Slope.pol2F Cert.Slope.pol2N (by decide) (by decide) (v := ia) ht fi
      (by push_cast; exact i2.trans (by norm_num)) (by push_cast; exact i1.trans (by norm_num))
    exact ⟨g1, big_key Cell1.isOn a1 ht hu g2⟩
  · obtain ⟨h1, h2⟩ : 4 ≤ val a ∧ val a ≤ 8 := by simpa [cellR] using hc
    have a1 : 1 ≤ val a := by linarith only [h1]
    obtain ⟨t, ht, hu⟩ := Cell2.par h1 h2
    obtain ⟨i1, i2⟩ := I (by norm_num) h1
    rw [hu] at i1 i2
    obtain ⟨g1, g2⟩ := dp_near f (o := (BitVec.ofNat 32 2 + 1#32) * 14#32) (by decide +kernel) Cert.Slope.rnd3F Cert.Slope.rnd3N Cert.Slope.pol3F Cert.Slope.pol3N (by decide) (by decide) (v := ia) ht fi
      (by push_cast; exact i2.trans (by norm_num)) (by push_cast; exact i1.trans (by norm_num))
    exact ⟨g1, big_key Cell2.isOn a1 ht hu g2⟩
  · obtain ⟨h1, h2⟩ : 8 ≤ val a ∧ val a ≤ 16 := by simpa [cellR] using hc
    have a1 : 1 ≤ val a := by linarith only [h1]
    obtain ⟨t, ht, hu⟩ := Cell3.par h1 h2
    obtain ⟨i1, i2⟩ := I (by norm_num) h1
    rw [hu] at i1 i2
    obtain ⟨g1, g2⟩ := dp_near f (o := (BitVec.ofNat 32 3 + 1#32) * 14#32) (by decide +kernel) Cert.Slope.rnd4F Cert.Slope.rnd4N Cert.Slope.pol4F Cert.Slope.pol4N (by decide) (by decide) (v := ia) ht fi
      (by push_cast; exact i2.trans (by norm_num)) (by push_cast; exact i1.trans (by norm_num))
    exact ⟨g1, big_key Cell3.isOn a1 ht hu g2⟩
  · obtain ⟨h1, h2⟩ : 16 ≤ val a ∧ val a ≤ 2 ^ 498 := by simpa [cellR] using hc
    have a1 : 1 ≤ val a := by linarith only [h1]
    obtain ⟨t, ht, hu⟩ := Cell4.par h1 h2
    obtain ⟨i1, i2⟩ := I (by norm_num) h1
    rw [hu] at i1 i2
    obtain ⟨g1, g2⟩ := dp_near f (o := (BitVec.ofNat 32 4 + 1#32) * 14#32) (by decide +kernel) Cert.Slope.rnd5F Cert.Slope.rnd5N Cert.Slope.pol5F Cert.Slope.pol5N (by decide) (by decide) (v := ia) ht fi
      (by push_cast; exact i2.trans (by norm_num)) (by push_cast; exact i1.trans (by norm_num))
    exact ⟨g1, big_key Cell4.isOn a1 ht hu g2⟩

/-- **The polynomial for `a ≤ 1`.** -/
theorem dpT_small (f : Bool) {a : Binary64} (fa : Fin64 a) (a0 : 0 < val a) (a1 : val a ≤ 1) :
    Fin64 (dpT f 0#32 a) ∧ |val (dpT f 0#32 a) - 1 / Real.Gamma (val a + 1)| ≤ 1 / 2 ^ 47 * (1 / Real.Gamma (val a + 1)) := by
  have t0 : -2 < 4 * val a - 2 := by linarith only [a0]
  have t2 : 4 * val a - 2 ≤ 2 := by linarith only [a1]
  have ea : (2 + (4 * val a - 2)) / 4 = val a := by ring
  have ht : |4 * val a - 2| ≤ 2 := abs_le.2 ⟨t0.le, t2⟩
  have E : (((2 : Int) : ℝ) + ((1 : Int) : ℝ) * (4 * val a - 2)) / ((4 : Int) : ℝ) = val a := by push_cast; ring
  obtain ⟨g1, g2⟩ := dp_near f (o := 0#32) (by decide +kernel) Cert.Slope.rnd0F Cert.Slope.rnd0N Cert.Slope.pol0F Cert.Slope.pol0N (by decide) (by decide) (v := a) ht fa
    (by dsimp only; rw [E, abs_of_pos a0]; have := mul_le_mul_of_nonneg_right a1 (by positivity : (0 : ℝ) ≤ 2 ^ 256); norm_num at this ⊢; linarith only [this]) (by dsimp only; rw [E, sub_self, abs_zero, zero_mul]; norm_num)
  refine ⟨g1, ?_⟩
  have N := SC.norm Small.sc_ok t0 t2
  have R := SC.c_range Small.sc_ok t0 t2
  rw [ea] at N
  rw [SC.c_eq, mul_div_cancel_left₀ _ (by positivity)] at g2
  have G0 := Real.Gamma_pos_of_pos (show 0 < val a + 1 by linarith only [a0])
  have G1 := Gamma_le_one' a0.le a1
  generalize Real.Gamma (val a + 1) = G at *
  generalize Small.sc.c (4 * val a - 2) = c at *
  have i1 : 1 ≤ 1 / G := by rw [le_div_iff₀ G0]; linarith only [G1]
  have k : |c - 1 / G| ≤ 1 / 2 ^ 58 * (1 / G) := by
    rw [show c - 1 / G = (c * G - 1) * (1 / G) by field_simp, abs_mul, abs_of_pos (by linarith only [i1] : 0 < 1 / G)]
    refine mul_le_mul_of_nonneg_right (N.trans ?_) (by linarith only [i1])
    norm_num; linarith only [a1]
  have := abs_add_le (val (dpT f 0#32 a) - c) (c - 1 / G)
  rw [sub_add_sub_cancel] at this
  norm_num at *; linarith only [this, g2, k, i1]

end Mathri.Special.GammaIncInv.F64
