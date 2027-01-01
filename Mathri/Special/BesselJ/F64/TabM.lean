/-
The tables of the binary64 `J` in the directed rounding modes: `RowOKM`, the row `i` ended by `Mathri.F64.fixDD`, and its checks
`chkJM`, `chkSM`, `chk0M`, those of `Rows.lean` with the rounding errors of `KerM.lean`. A row may need more than one check, each for
a part of its arguments (`RowOKM.join`).
-/
module

public import Mathri.Special.BesselJ.F64.RowM
public import Mathri.Special.BesselJ.F64.Rows
import Mathri.F64.Exact
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.IR Mathri.Poly Mathri.Special.Ball Mathri.Special.BesselK Mathri.Special.BesselJ FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The modes of C but round-to-nearest. -/
def Dir (m : Mode) : Prop := m = .down ∨ m = .up ∨ m = .towardZero

/-- The value of the row `i`. -/
noncomputable def rowVM (m : Mode) (T : List (BitVec 64)) (i : ℕ) (a : Binary64) : Binary64 :=
  let p := kerVM m (wf (rowT16 T i).tail) (sub64M m a (SL.word ((rowT16 T i).headD 0)))
  fixDD m p.1 p.2

/-- The row `i` gives `F` between `b.1` and `b.2`. -/
def RowOKM (F : ℝ → ℝ) (T : List (BitVec 64)) (i : ℕ) (b : ℚ × ℚ) : Prop :=
  ∀ m : Mode, Dir m → ∀ {a : Binary64}, Fin64 a → (b.1 : ℝ) ≤ val a → val a ≤ b.2 →
    Fin64 (rowVM m T i a) ∧ |val (rowVM m T i a) - F (val a)| ≤ ulp (F (val a))

theorem RowOKM.join {F : ℝ → ℝ} {T : List (BitVec 64)} {i : ℕ} {l c u : ℚ} (h1 : RowOKM F T i (l, c)) (h2 : RowOKM F T i (c, u)) :
    RowOKM F T i (l, u) := fun m hm a fa a1 a2 => (le_total (val a) c).elim (fun h => h1 m hm fa a1 h) fun h => h2 m hm fa h a2

/-- The checks of the row with the words `ws` after its center, from the polynomial `q` and its errors. -/
def rowMC (nc : Bool) (K : ℕ) (ws : List ℕ) (C : Cell) (q : List ℤ) (B r : ℕ) : Bool :=
  decide (C.g ≤ 60 ∨ (C.z = false ∧ ws.getD 2 0 = 0)) && sizeOK K C q B r && decide (C.C.b.natAbs + C.C.w.natAbs ≤ 2 ^ C.C.s) &&
    (if C.z then zerOKM nc XM K ws q B r C.C C.us C.g C.Ez else regXM XM K ws q B r C.C)

/-- The value of a row, from `z`. -/
theorem rowMC_ok {nc : Bool} {F : ℝ → ℝ} {c : ℝ} {K : ℕ} {ws : List ℕ} {q : List ℤ} {B r : ℕ} {C : Cell}
    (hF : Loc F c K q B r C.C.s C.C.b C.C.w) (h : rowMC nc K ws C q B r = true) {m : Mode} (hm : Dir m) {z : Binary64} (fz : Fin64 z)
    (h1 : ((C.C.b : ℝ) - C.C.w) / 2 ^ C.C.s ≤ val z) (h2 : val z ≤ ((C.C.b : ℝ) + C.C.w) / 2 ^ C.C.s)
    (hn : (val z = 0 ∧ nc = false) ∨ 1 / 2 ^ C.g ≤ |val z|) :
    Fin64 (fixDD m (kerVM m (wf ws) z).1 (kerVM m (wf ws) z).2) ∧
      |val (fixDD m (kerVM m (wf ws) z).1 (kerVM m (wf ws) z).2) - F (c + val z)| ≤ ulp (F (c + val z)) := by
  rw [rowMC, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hg, hb⟩, hw⟩, h⟩ := h
  have hz : |val z| ≤ 1 := (win_le h1 h2).trans (div_le_one_of_le₀ (by exact_mod_cast hw) (by positivity))
  have hV := hF.le hb h1 h2 hz
  have X0 : 0 < XM := by unfold XM; norm_num
  by_cases z0 : C.z = true
  · rw [ite_eq_left z0] at h
    exact (zerOKM_spec m X0 hF h fz h1 h2 hn (hg.resolve_right fun h => by rw [z0] at h; exact Bool.false_ne_true h.1.symm)).fix hm hV
  · rw [ite_eq_right z0] at h
    refine (regXM_spec m X0 hF h fz h1 h2 ?_).fix hm hV
    rcases hg with hg | ⟨-, hg⟩
    · exact .inr (hn.imp And.left fun h => (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hg)).trans h)
    · refine .inl ?_
      rw [hg]
      have := (of_decodes (w := 0) (q := 0) (by decide +kernel)).2
      rwa [Rat.cast_zero] at this

/-- The argument of a row is exact in every mode. -/
theorem subM_geo (m : Mode) {wc : ℕ} {lo hi : ℚ} {C : Cell} (h : geoOK wc lo hi C = true) {x : Binary64} (fx : Fin64 x) (h0 : (lo : ℝ) ≤ val x)
    (h1 : val x ≤ hi) : let z := sub64M m x (SL.word wc)
    Fin64 z ∧ val z = val x - C.a / 2 ^ C.j ∧ ((C.C.b : ℝ) - C.C.w) / 2 ^ C.C.s ≤ val z ∧ val z ≤ ((C.C.b : ℝ) + C.C.w) / 2 ^ C.C.s ∧
      (val z = 0 ∨ 1 / 2 ^ C.g ≤ |val z|) := by
  obtain ⟨fz, vz, z1, z2, hn⟩ := geoOK_spec h fx h0 h1
  simp only [geoOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨fc, vc⟩ := of_decodes h.1.1.1.1.1.1
  have vc' : val (SL.word wc) = C.a / 2 ^ C.j := by
    show val (ExecFloat.Binary.ofNatBits wc : Binary64) = _
    rw [vc]; push_cast; rfl
  have hw : |val (x - SL.word wc)| ≤ 1 := (win_le z1 z2).trans (div_le_one_of_le₀ (by exact_mod_cast h.1.1.2) (by positivity))
  have e : val x - val (SL.word wc) = val (x - SL.word wc) := by rw [vz, vc']
  obtain ⟨f, v⟩ := subM_exact m fx (show Fin64 (SL.word wc) from fc) (by rw [e]; exact hw.trans (by norm_num)) (by rw [e]; exact onGrid_val fz)
  change val (sub64M m x (SL.word wc)) = _ at v
  rw [e] at v
  intro z
  rw [show val z = val (x - SL.word wc) from v]
  exact ⟨f, vz, z1, z2, hn⟩

/-- `chkR` for the directed modes. -/
def chkRM (K : ℕ) (o : Bool) (F : B × B) (T : List (BitVec 64)) (i : ℕ) (b : ℚ × ℚ) (C : Cell) : Bool :=
  force ((rowT16 T i).map Int.ofNat) fun W => match W.map Int.toNat with
    | [] => false
    | wc :: ws => geoOK wc b.1 b.2 C && resOK F C && withQ o F C (rowMC false K ws C)

theorem chkRM_ok {K : ℕ} {o : Bool} {F : B × B} {T : List (BitVec 64)} {i : ℕ} {b : ℚ × ℚ} {C : Cell} (h : chkRM K o F T i b C = true)
    {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) (i0 : In K F.1 (f₀ (C.a / 2 ^ C.j))) (i1 : In K F.2 (f₁ (C.a / 2 ^ C.j))) : RowOKM (fnR o f₀ f₁) T i b := by
  rw [chkRM, force_eq, List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id] at h
  intro m hm a fa h0 h1
  unfold rowVM
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i wc ws e
  rw [e, List.tail_cons, List.headD_cons]
  rw [Bool.and_eq_true, Bool.and_eq_true, withQ_eq] at h
  obtain ⟨fz, vz, z1, z2, hn⟩ := subM_geo m h.1.1 fa h0 h1
  have g := rowMC_ok (solLoc hs o h.1.2 i0 i1) h.2 hm fz z1 z2 (hn.imp (fun h => ⟨h, rfl⟩) id)
  rwa [vz, add_sub_cancel] at g

/-- `chkS` for the directed modes. -/
def chkSM (K n : ℕ) (T : List (BitVec 64)) (i : ℕ) (b : ℚ × ℚ) (C : Cell) : Bool :=
  force ((rowT16 T i).map Int.ofNat) fun W => match W.map Int.toNat with
    | [] => false
    | wc :: ws => geoOK wc b.1 b.2 C && serOK K n C.n C.a C.j C.C.s C.C.b C.C.w &&
      force (pull C.j C.a (2 ^ C.j : ℕ) (serP K n C.n)) fun q => rowMC false K ws C q 0 (C.n + 3)

theorem chkSM_ok {K n : ℕ} {T : List (BitVec 64)} {i : ℕ} {b : ℚ × ℚ} {C : Cell} (h : chkSM K n T i b C = true) : RowOKM (jR n) T i b := by
  rw [chkSM, force_eq, List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id] at h
  intro m hm a fa h0 h1
  unfold rowVM
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i wc ws e
  rw [e, List.tail_cons, List.headD_cons]
  rw [Bool.and_eq_true, Bool.and_eq_true, force_eq] at h
  obtain ⟨fz, vz, z1, z2, hn⟩ := subM_geo m h.1.1 fa h0 h1
  have g := rowMC_ok (serLoc h.1.2) h.2 hm fz z1 z2 (hn.imp (fun h => ⟨h, rfl⟩) id)
  rwa [vz, add_sub_cancel] at g

/-- `chk0` for the directed modes. -/
def chk0M (K n : ℕ) (T : List (BitVec 64)) (C : Cell) : Bool :=
  force ((rowT16 T 0).map Int.ofNat) fun W => match W.map Int.toNat with
    | [] => false
    | wc :: ws => decodes wc 0 && decide (C.a = 0 ∧ C.j = 0) && serOK K n C.n C.a C.j C.C.s C.C.b C.C.w && decide (C.C.b ≤ C.C.w) &&
      decide ((bJ 0).2 ≤ ((C.C.b + C.C.w : ℤ) : ℚ) / 2 ^ C.C.s) &&
      force (pull C.j C.a (2 ^ C.j : ℕ) (serP K n C.n)) fun q => rowMC C.z K ws C q 0 (C.n + 3)

theorem chk0M_ok {K n : ℕ} {T : List (BitVec 64)} {C : Cell} (h : chk0M K n T C = true) {m : Mode} (hm : Dir m) {a : Binary64} (fa : Fin64 a)
    (h0 : 0 ≤ val a) (h1 : val a ≤ (bJ 0).2) (hg : (C.z = false ∧ val a = 0) ∨ 1 / 2 ^ C.g ≤ val a) :
    Fin64 (rowVM m T 0 a) ∧ |val (rowVM m T 0 a) - jR n (val a)| ≤ ulp (jR n (val a)) := by
  rw [chk0M, force_eq, List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id] at h
  unfold rowVM
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i wc ws e
  rw [e, List.tail_cons, List.headD_cons]
  simp only [Bool.and_eq_true, decide_eq_true_eq, force_eq] at h
  obtain ⟨⟨⟨⟨⟨hc, ha, hj⟩, hs⟩, hb⟩, hu⟩, hq⟩ := h
  obtain ⟨fc, vc⟩ := of_decodes hc
  rw [Rat.cast_zero] at vc
  have vc' : val (SL.word wc) = 0 := vc
  have hu' := (Rat.cast_le (K := ℝ)).2 hu
  push_cast at hu'
  obtain ⟨fz, vz⟩ := subM_exact m (a := a) (b := SL.word wc) fa fc (by
    rw [vc', sub_zero, abs_of_nonneg h0]; exact h1.trans ((Rat.cast_le (K := ℝ)).2 (show (bJ 0).2 ≤ 2 ^ 64 by decide +kernel) |>.trans (by push_cast; norm_num)))
    (by rw [vc', sub_zero]; exact onGrid_val fa)
  rw [vc', sub_zero] at vz
  change val (sub64M m a (SL.word wc)) = _ at vz
  have hb' : (C.C.b : ℝ) ≤ C.C.w := by exact_mod_cast hb
  have g := rowMC_ok (serLoc hs) hq hm fz (by rw [vz]; exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith only [hb']) (by positivity)) h0)
    (by rw [vz]; exact h1.trans hu') (hg.imp (fun h => ⟨by rw [vz]; exact h.2, h.1⟩) fun h => by rw [vz, abs_of_nonneg h0]; exact h)
  rwa [ha, vz, Nat.cast_zero, zero_div, zero_add] at g

/-- `chkJ` for the directed modes, between `b.1` and `b.2`. -/
def chkJM (K N : ℕ) (o : Bool) (T : List (BitVec 64)) (i : ℕ) (b : ℚ × ℚ) (C : Cell) : Bool :=
  cenOK N C.a C.j && chkRM K o (cenJ K N C.j C.a) T i b C

theorem chkJM_ok {K N : ℕ} {o : Bool} {T : List (BitVec 64)} {i : ℕ} {b : ℚ × ℚ} {C : Cell} (h : chkJM K N o T i b C = true) :
    RowOKM (jR o.toNat) T i b := by
  rw [chkJM, Bool.and_eq_true] at h
  obtain ⟨i0, i1⟩ := cenJ_ok (P := K) h.1
  have := chkRM_ok h.2 sol_j i0 i1
  cases o <;> exact this

end Mathri.Special.BesselJ.F64
