/-
The bounds of `Mathri.Special.F64.ecP` and `expEF` in every rounding mode: `erfcx` within `33/10·2^-53` on the word of a
`7/16 ≤ a < 27.25` (`ecP_spec`), `e^x` within `5·2^-54` for `|x| < 690` (`expEF_spec`).
-/
module

public import Mathri.Special.F64.ErfcxFma.Fn
public import Mathri.Erfc.F64.Data
public import Mathri.Real.Erfcx
public import Mathri.Exp2.F64.AnyMode.Table
import Mathri.Erfc.F64.Cert
import Mathri.Erfc.F64.Cell
import all Mathri.Erfc.F64.Cell
import Mathri.Exp.F64.AnyMode.Kernel
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Near
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.F64

open Mathri.F64 Mathri.Real Mathri.Erfc FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Erf (dq isFinW erfTab decodes_dq)
open Mathri.Erfc.F64.Data (cells words)
open Mathri.Special.Erfinv (Rel)
open Mathri.Special.Erfinv.F64.Row (mg)
open Mathri.Special.Ndtri.F64.AnyMode.Row (q9M q9M_rel lastM_near)

set_option exponentiation.threshold 2000

/-! ## `erfcx` -/

/-- `|q|`, away from zero. -/
def mgq (q : ℚ) : ℚ := |q| + 1 / 2 ^ 300

/-- `c₁`. -/
def c1Q (e : XCell64) : ℚ := dq (e.w 2) + dq (e.w 3)

/-- The sum of the terms' magnitudes but the first, as `q9M_rel` groups it. -/
def ecM (e : XCell64) : ℚ :=
  let r := e.R
  let q := fun k => mgq (dq (e.w k))
  r * r * (r * r) * (r * r * (r * r) * q 11 + (r * r * (r * q 10 + q 9) + (r * q 8 + q 7))) +
    (r * r * (r * q 6 + q 5) + (r * q 4 + mgq (|c1Q e| * (1 + 1 / 2 ^ 50))))

/-- The check of a cell: what is left out and the roundings but the last, within `13/10·2^-53·erfcx`. -/
def ecOK (e : XCell64) : Bool :=
  ((List.range 12).all fun k => decide (|dq (e.w k)| ≤ 8)) && decide (1 / 2 ^ 40 ≤ e.R) && decide (1 / 2 ^ 9 ≤ e.lo) &&
  decide (ecM e ≤ 2 ^ 300) &&
  decide (|dq (e.w 1)| + e.R * (1 / 2 ^ 52 * |c1Q e| + 1 / 2 ^ 1000) + e.E + 19 / 2 ^ 53 * (e.R * ecM e) + 1 / 2 ^ 200 ≤
    129 / 100 / 2 ^ 53 * e.lo)

private theorem cells_ec : ((List.range 96).all fun i => ecOK (cells.getD i ⟨0, 0, [], 0, 0, 0, 0, 0⟩)) = true := by
  decide +kernel

private theorem huE : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_eq]; norm_num

private theorem qs_pv {e : XCell64} (h : e.ws.length = 12) (x : ℝ) : pv e.qs x =
    dq (e.w 4) + x * (dq (e.w 5) + x * (dq (e.w 6) + x * (dq (e.w 7) + x * (dq (e.w 8) + x * (dq (e.w 9) +
      x * (dq (e.w 10) + x * dq (e.w 11))))))) := by
  obtain ⟨c, R, ws, N, n, k, m, E⟩ := e
  simp only at h
  match ws, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _], _ =>
    simp [XCell64.qs, XCell64.w, pv_cons, pv_nil]

/-- A cell. -/
private theorem ec_cell (m : Mode) {e : XCell64} (hok : e.ok = true) (hp : e.tay = true) (hec : ecOK e = true)
    {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ e.R) :
    let c := fun k => f64w (e.w k)
    let P := fma64M m z (q9M m z (add64M m (c 2) (c 3)) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11)) (c 0)
    Fin64 P ∧ |val P - erfcx (dq e.c + val z)| ≤ 33 / 10 / 2 ^ 53 * erfcx (dq e.c + val z) ∧
      1 / 2 ^ 9 ≤ erfcx (dq e.c + val z) := by
  intro c P
  simp only [XCell64.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, -⟩, hfin⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hR0⟩, hR2⟩, hN⟩, hm⟩,
    hRc⟩, -⟩, -⟩, -⟩ := hok
  simp only [ecOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hec
  obtain ⟨⟨⟨⟨h8, hR40⟩, hlo0⟩, hM3⟩, hb⟩ := hec
  have hfw : ∀ k, k < 12 → isFinW (e.w k) = true := fun k hk => by
    refine List.all_eq_true.1 hfin _ ?_
    have : e.ws.getD k 0 = e.ws[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < e.ws.length)]
    unfold XCell64.w; rw [this]; exact List.getElem_mem _
  have hc : ∀ k, k < 12 → Fin64 (c k) ∧ val (c k) = dq (e.w k) := fun k hk => of_decodes (decodes_dq (hfw k hk))
  have h8' : ∀ k, k < 12 → |((dq (e.w k) : ℚ) : ℝ)| ≤ 8 := fun k hk => by exact_mod_cast h8 k hk
  have hR0' : (0 : ℝ) ≤ e.R := by exact_mod_cast hR0
  have hR2' : (e.R : ℝ) ≤ 1 / 2 := by have := (Rat.cast_le (K := ℝ)).2 hR2; push_cast at this; exact this
  have hR40' : 1 / 2 ^ 40 ≤ (e.R : ℝ) := by have := (Rat.cast_le (K := ℝ)).2 hR40; push_cast at this; exact this
  -- `c₁`
  have a2 := h8' 2 (by norm_num)
  have a3 := h8' 3 (by norm_num)
  have h16 : |((c1Q e : ℚ) : ℝ)| ≤ 16 := by
    unfold c1Q; push_cast
    exact (abs_add_le _ _).trans (by linarith only [a2, a3])
  obtain ⟨f1, e1⟩ := addM_err m (hc 2 (by norm_num)).1 (hc 3 (by norm_num)).1 (by
    rw [(hc 2 (by norm_num)).2, (hc 3 (by norm_num)).2]
    refine le_trans ?_ (le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    unfold c1Q at h16; push_cast at h16; exact h16)
  rw [(hc 2 (by norm_num)).2, (hc 3 (by norm_num)).2, show ((dq (e.w 2) : ℚ) : ℝ) + (dq (e.w 3) : ℚ) = (c1Q e : ℚ) by
    unfold c1Q; push_cast; ring, huE] at e1
  change Fin64 (add64M m (c 2) (c 3)) at f1
  change |val (add64M m (c 2) (c 3)) - _| ≤ _ at e1
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = add64M m (c 2) (c 3) := ⟨_, rfl⟩
  have hPd : P = fma64M m z (q9M m z C1 (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11)) (c 0) := by rw [hC1]
  rw [hPd]
  rw [← hC1] at f1 e1
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have e1' : |val C1 - (c1Q e : ℚ)| ≤ 1 / 2 ^ 52 * |((c1Q e : ℚ) : ℝ)| + 1 / 2 ^ 1000 := by linarith only [e1, hη]
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 310 := by norm_num
  -- the polynomial
  let g : ℕ → ℕ := fun k => k + 2
  have hq := q9M_rel m fz hz hR40' (by linarith only [hR2']) (c := fun k => if k = 1 then C1 else c (g k))
    (q := fun k => if k = 1 then val C1 else ((dq (e.w (g k)) : ℚ) : ℝ)) (fun k hk => by
      by_cases k1 : k = 1
      · simp only [k1, ite_true]; exact ⟨f1, trivial⟩
      · simp only [k1, ite_false]; exact hc _ (by simp only [g]; omega)) (fun k hk => by
      by_cases k1 : k = 1
      · simp only [k1, ite_true]
        have := abs_le_of_sub e1'
        have h2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
        have h3 : (16 : ℝ) + 1 / 2 ^ 52 * 16 + 1 ≤ 2 ^ 300 := by norm_num
        linarith only [this, h16, h2, h3]
      · simp only [k1, ite_false]; exact (h8' _ (by simp only [g]; omega)).trans (by norm_num))
  simp only [ite_true, show (2 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 1 by norm_num, show (4 : ℕ) ≠ 1 by norm_num,
    show (5 : ℕ) ≠ 1 by norm_num, show (6 : ℕ) ≠ 1 by norm_num, show (7 : ℕ) ≠ 1 by norm_num,
    show (8 : ℕ) ≠ 1 by norm_num, show (9 : ℕ) ≠ 1 by norm_num, ite_false, g, Nat.reduceAdd] at hq
  -- its magnitudes
  have hmg : ∀ k, mg ((dq (e.w k) : ℚ) : ℝ) = (mgq (dq (e.w k)) : ℚ) := fun k => by unfold mg mgq; push_cast; ring
  have hm1 : mg (val C1) ≤ (mgq (|c1Q e| * (1 + 1 / 2 ^ 50)) : ℚ) + 1 / 2 ^ 310 := by
    unfold mg mgq; push_cast
    have := abs_le_of_sub e1'
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |((c1Q e : ℚ) : ℝ)| * (1 + 1 / 2 ^ 50))]
    linarith only [this, h1000, abs_nonneg ((c1Q e : ℚ) : ℝ)]
  simp only [hmg] at hq
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = e.R * e.R * (e.R * e.R) * (e.R * e.R * (e.R * e.R) * (mgq (dq (e.w 11)) : ℚ) +
      (e.R * e.R * (e.R * (mgq (dq (e.w 10)) : ℚ) + (mgq (dq (e.w 9)) : ℚ)) +
        (e.R * (mgq (dq (e.w 8)) : ℚ) + (mgq (dq (e.w 7)) : ℚ)))) +
      (e.R * e.R * (e.R * (mgq (dq (e.w 6)) : ℚ) + (mgq (dq (e.w 5)) : ℚ)) +
        (e.R * (mgq (dq (e.w 4)) : ℚ) + mg (val C1))) := ⟨_, rfl⟩
  rw [← hMd] at hq
  have hM : M ≤ (ecM e : ℚ) + 1 / 2 ^ 310 := by
    rw [hMd]; unfold ecM; push_cast; linarith only [hm1]
  have hM3' : ((ecM e : ℚ) : ℝ) ≤ 2 ^ 300 := by exact_mod_cast hM3
  -- the polynomial against `erfcx`
  have hch := (abs_sub_erfcx_le_chk (c := dq e.c) (r := e.R) (P := e.P) (n := e.n) (k := e.k)
    (sub_pos.2 hRc) hN hm hz).trans (by exact_mod_cast of_decide_eq_true hp : _ ≤ (e.E : ℝ))
  set X := erfcx (dq e.c + val z) with hXd
  have hlo : (e.lo : ℝ) ≤ X := by
    have hpb : |pv (e.P.drop 1) (val z)| ≤ pabs (e.P.drop 1) e.R := abs_pv_le hz _
    have hpv : pv e.P (val z) = (dq (e.w 0) + dq (e.w 1) : ℚ) + val z * pv (e.P.drop 1) (val z) := by
      unfold XCell64.P; simp only [List.drop_succ_cons, List.drop_zero, pv_cons]
    have hzp : |val z * pv (e.P.drop 1) (val z)| ≤ e.R * pabs (e.P.drop 1) e.R := by
      rw [abs_mul]; exact mul_le_mul hz hpb (abs_nonneg _) hR0'
    unfold XCell64.lo; push_cast
    rw [hpv] at hch
    have a1 := neg_abs_le (val z * pv (e.P.drop 1) (val z))
    have a2 := le_abs_self (((dq (e.w 0) + dq (e.w 1) : ℚ) : ℝ) + val z * pv (e.P.drop 1) (val z) - X)
    push_cast at a2 hch
    linarith only [hch, hzp, a1, a2]
  have hpP : pv e.P (val z) = (dq (e.w 0) : ℚ) + (dq (e.w 1) : ℚ) + val z * ((c1Q e : ℚ) + val z * pv e.qs (val z)) := by
    unfold XCell64.P c1Q; simp only [pv_cons]; push_cast; ring
  rw [qs_pv hlen] at hpP
  have hzc : |val z * (val C1 - (c1Q e : ℚ))| ≤ e.R * (1 / 2 ^ 52 * |((c1Q e : ℚ) : ℝ)| + 1 / 2 ^ 1000) := by
    rw [abs_mul]; exact mul_le_mul hz e1' (abs_nonneg _) hR0'
  obtain ⟨f, er⟩ := lastM_near m fz hz (by linarith only [hR2']) hR0' hq
    (by linarith only [hM, hM3', (by norm_num : (2 : ℝ) ^ 300 + 1 / 2 ^ 310 ≤ 2 ^ 400)])
    (hc 0 (by norm_num)).1 (hc 0 (by norm_num)).2 ((h8' 0 (by norm_num)).trans (by norm_num)) (y := X)
    (B := |((dq (e.w 1) : ℚ) : ℝ)| + e.R * (1 / 2 ^ 52 * |((c1Q e : ℚ) : ℝ)| + 1 / 2 ^ 1000) + e.E) (by
      have t1 := abs_add_le (pv e.P (val z) - X) (-((dq (e.w 1) : ℚ) : ℝ))
      have t2 := abs_add_le (pv e.P (val z) - X + -((dq (e.w 1) : ℚ) : ℝ)) (val z * (val C1 - (c1Q e : ℚ)))
      rw [abs_neg] at t1
      refine le_trans (le_of_eq ?_) (t2.trans (by linarith only [t1, hzc, hch]))
      rw [hpP]; congr 1; ring)
  refine ⟨f, ?_⟩
  have hb' := (Rat.cast_le (K := ℝ)).2 hb
  have hlo9 := (Rat.cast_le (K := ℝ)).2 hlo0
  push_cast at hb' hlo9
  have hX9 : 1 / 2 ^ 9 ≤ X := by linarith only [hlo9, hlo]
  have hRM : e.R * M ≤ e.R * (ecM e : ℚ) + 1 / 2 ^ 310 := by
    have := mul_le_mul_of_nonneg_left hM hR0'
    have h2 : (e.R : ℝ) * (1 / 2 ^ 310) ≤ 1 * (1 / 2 ^ 310) :=
      mul_le_mul_of_nonneg_right (by linarith only [hR2']) (by positivity)
    linarith only [this, h2]
  refine ⟨er.trans ?_, hX9⟩
  rw [huE, abs_of_pos (by linarith only [hX9, (by positivity : (0 : ℝ) < 1 / 2 ^ 9)] : 0 < X)]
  obtain ⟨W, hW⟩ : ∃ W, W = |((dq (e.w 1) : ℚ) : ℝ)| + e.R * (1 / 2 ^ 52 * |((c1Q e : ℚ) : ℝ)| + 1 / 2 ^ 1000) + e.E +
    19 * (1 / 2 ^ 53) * (e.R * M) + 1 / 2 ^ 200 := ⟨_, rfl⟩
  rw [← hW]
  have hW1 : W ≤ 129 / 100 / 2 ^ 53 * X + 1 / 2 ^ 350 := by
    rw [hW]
    have h3 : 19 * (1 / 2 ^ 53) * ((e.R : ℝ) * M) ≤ 19 * (1 / 2 ^ 53) * (e.R * (ecM e : ℚ) + 1 / 2 ^ 310) :=
      mul_le_mul_of_nonneg_left hRM (by positivity)
    have h4 : (19 : ℝ) * (1 / 2 ^ 53) * (1 / 2 ^ 310) ≤ 1 / 2 ^ 350 := by norm_num
    have h5 : 129 / 100 / 2 ^ 53 * (e.lo : ℝ) ≤ 129 / 100 / 2 ^ 53 * X := mul_le_mul_of_nonneg_left hlo (by positivity)
    linarith only [hb', h3, h4, h5]
  have hW2 := mul_le_mul_of_nonneg_right hW1 (by positivity : (0 : ℝ) ≤ 1 + 2 * (1 / 2 ^ 53))
  refine (add_le_add_right hW2 _).trans ?_
  have h6 : (1 : ℝ) / 2 ^ 350 ≤ 1 / 2 ^ 300 * (1 / 2 ^ 9) := by norm_num
  norm_num at h6 hX9 ⊢
  linarith only [h6, hX9]

private def dflt : XCell64 := ⟨0, 0, [], 0, 0, 0, 0, 0⟩

/-- **`erfcx a`** on the word `A` of `a`, `7/16 ≤ a < 27.25`. -/
theorem ecP_spec (m : Mode) {x : Binary64} (hx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (h1 : 0x3fdc000000000000 ≤ A) (h2 : A < 0x403b400000000000) :
    Fin64 (ecP m words (BitVec.ofNat 64 A)) ∧
      |val (ecP m words (BitVec.ofNat 64 A)) - erfcx (|val x|)| ≤ 33 / 10 / 2 ^ 53 * erfcx (|val x|) ∧
      1 / 2 ^ 9 ≤ erfcx (|val x|) := by
  obtain ⟨hk, hg, hzR, -⟩ := xcell_split h1 h2
  generalize hkd : A / 2 ^ 48 - 0x3fdc = k at hk hg hzR
  have hidx : c64Idx (BitVec.ofNat 64 A) = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    rw [c64Idx_toNat h1 (by omega), BitVec.toNat_ofNat, hkd]; omega
  generalize hed : cells.getD k dflt = e
  have hmem : k ∈ List.range 96 := List.mem_range.2 hk
  have hok : e.ok = true := hed ▸ List.all_eq_true.1 F64.Cert.cells_ok _ hmem
  have hp : e.tay = true := hed ▸ F64.Cert.tays k hk
  have hec : ecOK e = true := hed ▸ List.all_eq_true.1 cells_ec _ hmem
  have hlay := List.all_eq_true.1 F64.Cert.layout _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlay
  rw [show cells.getD k ⟨0, 0, [], 0, 0, 0, 0, 0⟩ = e from hed] at hlay
  obtain ⟨⟨hcq, hRq⟩, -⟩ := hlay
  have htab := List.all_eq_true.1 F64.Cert.tables _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htab
  rw [show cells.getD k ⟨0, 0, [], 0, 0, 0, 0, 0⟩ = e from hed] at htab
  obtain ⟨⟨htw, -⟩, hC⟩ := htab
  have htw' : ∀ j, j < 12 → erfTab (words.T.getD j []) (BitVec.ofNat 32 k) = e.w j :=
    fun j hj => of_decide_eq_true (List.all_eq_true.1 htw j (List.mem_range.2 hj))
  obtain ⟨fa, -, va, hxa⟩ := sp64_abs hx (by omega)
  have habsW : (absW x).toNat = A := by rw [sp64_absW, hA]
  rw [habsW] at fa va
  rw [hA] at va hxa
  obtain ⟨fc, vc⟩ := of_decodes (decodes_dq (ok_finC hok))
  have hzv : |val (d64 A) - val (f64w e.c)| ≤ 2 ^ (1023 : ℤ) := by
    rw [va, vc, hcq]; refine hzR.trans ?_
    have hR1 : (xRadius k : ℝ) ≤ 1 := by
      unfold xRadius
      have hp : (2 : ℚ) ^ ((0x3fdc + k) / 16) ≤ 2 ^ 1028 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hq : (2 : ℚ) ^ ((0x3fdc + k) / 16) / 2 ^ 1028 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hp
      exact_mod_cast hq
    exact hR1.trans (one_le_zpow₀ (by norm_num) (by norm_num))
  obtain ⟨fz, vz⟩ := subM_exact (m := m) fa fc hzv (by rw [va, vc, hcq]; exact hg)
  have hzr : val (sub64M m (d64 A) (f64w e.c)) = wordAbs A - xCenter k := by
    rw [vz, va, vc, hcq]
  have h := ec_cell m hok hp hec fz (by rw [hzr, hRq]; exact hzR)
  have harg : (dq e.c : ℝ) + val (sub64M m (d64 A) (f64w e.c)) = |val x| := by
    rw [hzr, hcq, hxa]; ring
  rw [harg] at h
  have hA64 : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  unfold ecP c64Co
  rw [hidx, hA64]
  dsimp only
  rw [hC, htw' 0 (by norm_num), htw' 2 (by norm_num), htw' 3 (by norm_num), htw' 4 (by norm_num), htw' 5 (by norm_num),
    htw' 6 (by norm_num), htw' 7 (by norm_num), htw' 8 (by norm_num), htw' 9 (by norm_num), htw' 10 (by norm_num),
    htw' 11 (by norm_num)]
  exact h

/-! ## `e^x` -/

/-- The rounding, on reals. -/
private theorem sum_realF {t q E V : ℝ} (hV : (2 : ℝ) ^ (-1002 : ℤ) ≤ V) (hS : |t * q + t - V| ≤ 53 / 2 ^ 60 * V)
    (hE : |E - (t * q + t)| ≤ 2 * u * |t * q + t| + 2 * η) : |E - V| ≤ 5 / 2 ^ 54 * V := by
  have hη : 2 * η ≤ 1 / 2 ^ 72 * V := by
    have : 2 * η = 1 / 2 ^ 72 * 2 ^ (-1002 : ℤ) := by norm_num [η]
    rw [this]; exact mul_le_mul_of_nonneg_left hV (by norm_num)
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  have h2 := abs_sub_abs_le_abs_sub (t * q + t) V
  rw [abs_of_nonneg hV0] at h2
  have h3 := abs_sub_le E (t * q + t) V
  rw [huE] at hE
  generalize η = H at *
  norm_num at hS hE hη h3 ⊢
  linarith only [h3, hE, h2, hS, hη, hV0]

/-- **`e^x`**, on finite `|x| < 690`. -/
theorem expEF_spec {T : List (BitVec 64)} (htab : Mathri.Exp2.anyTabOK T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (hxa : |val x| < 690) :
    Fin64 (expEF T m x) ∧ |val (expEF T m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
      (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x) := by
  obtain ⟨ft, fq, ht1, ht2, hq, htX, hV⟩ := Mathri.Exp.expTQ_spec htab false m hx hxa
  unfold expEF
  set t := (Mathri.Exp.expTQ false T m x).1
  set q := (Mathri.Exp.expTQ false T m x).2
  have ht0 : (0 : ℝ) ≤ val t := le_trans (by positivity) ht1
  obtain ⟨fE, vE⟩ := fmaM_val m ft fq ft (by
    have h1 : |val t * val q| ≤ 2 ^ (1001 : ℤ) * 1 := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_mul ht2 (hq.trans (by norm_num)) (abs_nonneg _) (by positivity)
    have h2 := abs_add_le (val t * val q) (val t)
    rw [abs_of_nonneg ht0] at h2
    have h3 : (2 : ℝ) * 2 ^ (1001 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (22 : ℤ) * 2 ^ (1001 : ℤ) by rw [← zpow_add₀ (by norm_num)]; norm_num]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [h1, h2, h3, ht2])
  have eE := roundAtM_err m (val t * val q + val t)
  rw [← vE] at eE
  have hX : (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x) := by
    have e : (2 : ℝ) ^ (-1000 : ℤ) = 4 * 2 ^ (-1002 : ℤ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    have h0 : (0 : ℝ) ≤ 2 ^ (-1002 : ℤ) := by positivity
    rw [e] at ht1
    linarith only [ht1, htX, h0]
  exact ⟨fE, sum_realF hX hV eE, hX⟩

end Mathri.Special.F64
