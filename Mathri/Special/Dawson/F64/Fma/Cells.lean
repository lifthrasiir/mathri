/-
The cells of `Mathri.Special.Dawson.F64.Fma.kerF`: within `2^-49·F(a)` in every rounding mode, by the certificates of the
program without FMA (`Mathri.Special.Dawson.F64.Kernel`).
-/
module

public import Mathri.Special.Dawson.F64.Fma.Fn
public import Mathri.Special.Dawson.F32.Data
public import Mathri.Special.Dawson.Spec
public import Mathri.Special.Dawson.F64.Fma.Poly
import Mathri.Special.Dawson.F64.Kernel
import all Mathri.Special.Dawson.F64.Kernel
import Mathri.Special.Dawson.F32.Kernel
import Mathri.Special.Dawson.F32.Poly
import Mathri.Special.Dawson.F32.Cert
import Mathri.Special.Erfcx.F64.Rel
import Mathri.Special.Erfcx.F32.Asym
import Mathri.Erf.F32.Kernel
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Special.Dawson.F64.Fma

open Mathri.F64 Mathri.Real Mathri.Special.Dawson FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerM hornerR hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv erfIdx erfTab erfIdx_toNat div_bracket)
open Mathri.Special.Erfcx (pvL)
open Mathri.Special.Dawson.F32.Data (V W Q words)

set_option exponentiation.threshold 1074

private theorem hu1 : u = 1 / 2 ^ 53 := by norm_num [u]

/-! ## The cells -/

/-- The check of a cell's words: the roundings of Estrin's scheme and of Horner's within `4·2^-53·F`. -/
def celOK : List ℕ → Bool
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8] =>
    ([c0, c1, c2, c3, c4, c5, c6, c7, c8].all fun c => isFinW c && decide (|dq c| ≤ 8)) &&
    decide (148 / 10 / 2 ^ 53 * (1 / 32 * s8 (1 / 32) (mq (dq c1)) (mq (dq c2)) (mq (dq c3)) (mq (dq c4))
      (mq (dq c5)) (mq (dq c6)) (mq (dq c7)) (mq (dq c8))) + 1 / 2 ^ 200 +
      hornerE (1 / 32) ([c0, c1, c2, c3, c4, c5, c6, c7, c8].map dq) ≤
      4 / 2 ^ 53 * (dq c0 - 1 / 32 * pabs ([c1, c2, c3, c4, c5, c6, c7, c8].map dq) (1 / 32)))
  | _ => false

private theorem cells_cel : ((List.range 154).all fun i => celOK (W.getD i [])) = true := by decide +kernel

/-- From Horner's value near `F` to Estrin's. -/
private theorem cel_near (m : Mode) {ws : List ℕ} (hok : celOK ws = true) {h : Binary64} (fh : Fin64 h)
    (hh : |val h| ≤ 1 / 32) {F : ℝ} (hF : 0 < F) (hH : |val (hornerM m h ws) - F| ≤ 1 / 2 ^ 50 * F) :
    Fin64 (fma64M m h (p8 m h (f64w (ws.getD 1 0)) (f64w (ws.getD 2 0)) (f64w (ws.getD 3 0)) (f64w (ws.getD 4 0))
      (f64w (ws.getD 5 0)) (f64w (ws.getD 6 0)) (f64w (ws.getD 7 0)) (f64w (ws.getD 8 0))) (f64w (ws.getD 0 0))) ∧
    |val (fma64M m h (p8 m h (f64w (ws.getD 1 0)) (f64w (ws.getD 2 0)) (f64w (ws.getD 3 0)) (f64w (ws.getD 4 0))
      (f64w (ws.getD 5 0)) (f64w (ws.getD 6 0)) (f64w (ws.getD 7 0)) (f64w (ws.getD 8 0))) (f64w (ws.getD 0 0))) - F| ≤
      1 / 2 ^ 49 * F := by
  match ws, hok with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8], hok =>
    simp only [celOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    obtain ⟨hc, hb⟩ := hok
    have hC : ∀ c ∈ [c0, c1, c2, c3, c4, c5, c6, c7, c8], IsC c := fun c hm => isC_of (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc c hm)
    have hR : |val h| ≤ ((1 / 32 : ℚ) : ℝ) := by push_cast; exact hh
    obtain ⟨-, he⟩ := Erf.hornerM_HornerErr m (R := 1 / 32) (by norm_num) (by norm_num) fh hR
      (forall₂_dq (ws := [c0, c1, c2, c3, c4, c5, c6, c7, c8]) (by
        rw [List.all_eq_true]; exact fun c hm => (hc c hm).1))
      (by
        intro q hq
        obtain ⟨c, hm, rfl⟩ := List.mem_map.1 hq
        exact (hc c hm).2) (by simp)
    rw [hornerR_eq_pv] at he
    have hE0 := (abs_nonneg _).trans he
    have hp := abs_sub_le (pv ([c0, c1, c2, c3, c4, c5, c6, c7, c8].map dq) (val h))
      (val (hornerM m h [c0, c1, c2, c3, c4, c5, c6, c7, c8])) F
    rw [abs_sub_comm (pv ([c0, c1, c2, c3, c4, c5, c6, c7, c8].map dq) (val h))
      (val (hornerM m h [c0, c1, c2, c3, c4, c5, c6, c7, c8]))] at hp
    have hp' := hp.trans (add_le_add he hH)
    obtain ⟨f, e⟩ := poly9_near m (R := 1 / 32) fh hR (by norm_num) (by norm_num) hC hp'
    refine ⟨f, e.trans ?_⟩
    have hb' := (Rat.cast_le (K := ℝ)).2 hb
    have ht := abs_pv_le hR ([c1, c2, c3, c4, c5, c6, c7, c8].map dq)
    have hpr : |val h * pv ([c1, c2, c3, c4, c5, c6, c7, c8].map dq) (val h)| ≤
        1 / 32 * pabs ([c1, c2, c3, c4, c5, c6, c7, c8].map dq) (1 / 32) := by
      rw [abs_mul]; exact mul_le_mul hh ht (abs_nonneg _) (by norm_num)
    have hpv : pv ([c0, c1, c2, c3, c4, c5, c6, c7, c8].map dq) (val h) =
        dq c0 + val h * pv ([c1, c2, c3, c4, c5, c6, c7, c8].map dq) (val h) := rfl
    rw [hpv] at hp'
    have l1 := (abs_le.1 hpr).1
    have l2 := (abs_le.1 hp').2
    have hS0 : (0 : ℝ) ≤ (s8 (1 / 32) (mq (dq c1)) (mq (dq c2)) (mq (dq c3)) (mq (dq c4))
        (mq (dq c5)) (mq (dq c6)) (mq (dq c7)) (mq (dq c8)) : ℚ) := by
      have : (0 : ℚ) ≤ s8 (1 / 32) (mq (dq c1)) (mq (dq c2)) (mq (dq c3)) (mq (dq c4))
          (mq (dq c5)) (mq (dq c6)) (mq (dq c7)) (mq (dq c8)) := by unfold s8 s4 mq; positivity
      exact_mod_cast this
    rw [hu1, abs_of_pos hF]
    push_cast at hb' ⊢
    generalize ((hornerE (1 / 32) ([c0, c1, c2, c3, c4, c5, c6, c7, c8].map dq) : ℚ) : ℝ) = H at *
    generalize ((s8 (1 / 32) (mq (dq c1)) (mq (dq c2)) (mq (dq c3)) (mq (dq c4))
      (mq (dq c5)) (mq (dq c6)) (mq (dq c7)) (mq (dq c8)) : ℚ) : ℝ) = S at *
    generalize ((pabs ([c1, c2, c3, c4, c5, c6, c7, c8].map dq) (1 / 32) : ℚ) : ℝ) = P at *
    generalize val h * pv ([c1, c2, c3, c4, c5, c6, c7, c8].map dq) (val h) = X at *
    generalize ((dq c0 : ℚ) : ℝ) = C at *
    obtain ⟨L, hL⟩ : ∃ L, L = C - 1 / 32 * P := ⟨_, rfl⟩
    rw [← hL] at hb'
    have hS : 148 / 10 / 2 ^ 53 * (1 / 32 * S) + 1 / 2 ^ 200 + H ≤ 4 / 2 ^ 53 * L := hb'
    have l3 : L ≤ (1 + 1 / 2 ^ 50) * F + H := by linarith only [hL, l1, l2]
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = 148 / 10 / 2 ^ 53 * (1 / 32 * S) + 1 / 2 ^ 200 := ⟨_, rfl⟩
    have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
    rw [← hZ] at hS ⊢
    have l4 : L ≤ 101 / 100 * F := by norm_num at hS l3 ⊢; linarith only [hS, l3, hZ0, hF]
    have tot : Z + H ≤ 404 / 100 / 2 ^ 53 * F := by norm_num at hS ⊢; linarith only [hS, l4]
    norm_num at tot ⊢
    linarith only [tot, hF]

/-- **The cells**: within `2^-49·F(a)`. -/
theorem cellF_spec (m : Mode) {a : Binary64} (fa : Fin64 a) {A : ℕ} (hA : val a = wordAbs A) (h1 : w716 ≤ A)
    (h2 : A < wCells) :
    Fin64 (cellF m words a (erfIdx (idxW (BitVec.ofNat 64 A)))) ∧
      |val (cellF m words a (erfIdx (idxW (BitVec.ofNat 64 A)))) - dawsonR (val a)| ≤
        1 / 2 ^ 49 * dawsonR (val a) := by
  obtain ⟨s, q, hE1, hE2, hs, hq, hq7, hq160, hidx⟩ := idx_nat h1 h2
  rw [hidx]
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ 52 + A % 2 ^ 52 := ⟨_, rfl⟩
  rw [← hM] at hq
  have h16 : 16 * val a = (M : ℝ) / 2 ^ s := by
    rw [hA]; unfold wordAbs
    rw [← hM, show (((A / 2 ^ 52 : ℕ) : ℤ) - 1075) = -(s : ℤ) + -4 by omega,
      zpow_add₀ (by norm_num), zpow_neg, zpow_natCast]
    norm_num; field_simp
  obtain ⟨b1, b2⟩ := div_bracket M s
  rw [← hq, ← h16] at b1 b2
  obtain ⟨n, hn⟩ : ∃ n : ℤ, val a = n * 2 ^ (-54 : ℤ) := by
    refine ⟨M * 2 ^ (A / 2 ^ 52 - 1021), ?_⟩
    rw [hA]; unfold wordAbs
    rw [← hM, show (((A / 2 ^ 52 : ℕ) : ℤ) - 1075) = ((A / 2 ^ 52 - 1021 : ℕ) : ℤ) + -54 by omega,
      zpow_add₀ (by norm_num), zpow_natCast]
    push_cast; ring
  set x := val a
  obtain ⟨hws, cf0, hcq⟩ := cell_at (i := q - 7) (by omega)
  obtain ⟨cf, cv⟩ := of_decodes (Erf.decodes_dq cf0)
  set cw := erfTab words.C (BitVec.ofNat 32 (q - 7))
  have hcv : val (f64w cw) = (2 * q + 1) / 32 := by
    show val (ExecFloat.Binary.ofNatBits cw : Binary64) = _
    rw [cv, hcq]; unfold ctr; push_cast [Nat.cast_sub hq7]; ring
  have hh : |x - (2 * q + 1) / 32| ≤ 1 / 32 := by
    rw [abs_le]; constructor <;> linarith only [b1, b2]
  have hk : x - (2 * q + 1) / 32 = ((n - (2 * q + 1) * 2 ^ 49 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by
    rw [hn]; push_cast; ring
  have hkb : |n - (2 * (q : ℤ) + 1) * 2 ^ 49| < 2 ^ 53 := by
    have g1 : |((n - (2 * q + 1) * 2 ^ 49 : ℤ) : ℝ)| * 2 ^ (-54 : ℤ) ≤ 1 / 32 := by
      rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-54 : ℤ)), ← abs_mul, ← hk]; exact hh
    have g2 : |((n - (2 * q + 1) * 2 ^ 49 : ℤ) : ℝ)| ≤ 2 ^ 49 := by
      rw [show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num] at g1
      have := mul_le_mul_of_nonneg_right g1 (by norm_num : (0 : ℝ) ≤ 2 ^ 54)
      field_simp at this ⊢; linarith only [this]
    have g3 : ((|n - (2 * q + 1) * 2 ^ 49| : ℤ) : ℝ) ≤ 2 ^ 49 := by exact_mod_cast g2
    have g4 : |n - (2 * (q : ℤ) + 1) * 2 ^ 49| ≤ 2 ^ 49 := by exact_mod_cast g3
    exact lt_of_le_of_lt g4 (by norm_num)
  obtain ⟨hf, hv⟩ := subM_exact (m := m) fa cf
    (by rw [hcv]; exact hh.trans (by norm_num))
    (by rw [hcv, hk]; exact onGrid_of_int _ _ hkb (by norm_num))
  rw [hcv] at hv
  obtain ⟨rf, re, -⟩ := poly_spec (by omega : q - 7 < 154)
    (fun j hj => (F32.Cert.cells_ok (by omega)).1) (F32.Cert.cells_ok (by omega)).2 m hf
    (by rw [hv]; exact hh)
  have hca : (ctr (q - 7) : ℝ) + val (ExecFloat.Binary.sub a (f64w cw) m) = x := by
    rw [hv]; unfold ctr; push_cast [Nat.cast_sub hq7]; ring
  rw [hca] at re
  have hq7' : (7 : ℝ) ≤ q := by exact_mod_cast hq7
  have hx0 : 0 < x := by linarith only [b1, hq7']
  have hok : celOK (W.getD (q - 7) []) = true := List.all_eq_true.1 cells_cel _ (List.mem_range.2 (by omega))
  have hg : ∀ k, (W.getD (q - 7) []).getD k 0 = erfTab (words.T.getD k []) (BitVec.ofNat 32 (q - 7)) := fun k => by
    rw [← hws, show (0 : ℕ) = (fun T => erfTab T (BitVec.ofNat 32 (q - 7))) [] from by
      simp [erfTab], List.getD_map]
  have h := cel_near m hok hf (by rw [hv]; exact hh) (dawsonR_pos hx0) re
  simp only [hg] at h
  exact h

end Mathri.Special.Dawson.F64.Fma
