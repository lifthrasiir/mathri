/-
The interval versions built on a CellPoly kernel (docs/cellpoly.md), in every rounding mode: when
the kernel's binary64 `v` lies in the cell of `f(x)` on the 25-bit grid, no binary32 lies between
`v` and `f(x)`, so the ends of `v` (`Mathri.F32.tailFM`) are those of `f(x)` whatever the mode
(`tailM_enclX_cell`).

* `cpTailIR`: the exceptions of a CellPoly program (`Mathri.CellPoly.cpExcIR`) in front of the
  ends: a listed input takes the ends of its listed binary64 `z`, every other one those of the
  kernel. The model is `cpTailFM` (`cpTailIR_evalM`).
* `no_float_in_cell`, `gap_of_cell`: the open cells hold no binary32.
-/
module

public import Mathri.F32.EndsM
public import Mathri.F32.CellPoly
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.F32

open Mathri.IR Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

private theorem cpLook_mem {E : List (Nat × Nat)} {a : BitVec 32} {z : Nat}
    (h : cpLook E a = some z) : ∃ p ∈ E, p.2 = z := by
  induction E with
  | nil => simp [cpLook] at h
  | cons q r ih =>
    by_cases hw : a = BitVec.ofNat 32 q.1
    · simp only [cpLook, hw, ↓reduceIte, Option.some_inj] at h
      exact ⟨q, List.mem_cons_self .., h⟩
    · simp only [cpLook, hw, ↓reduceIte] at h
      obtain ⟨q', hq', e⟩ := ih h
      exact ⟨q', List.mem_cons_of_mem _ hq', e⟩

/-- The ends in the mode `m`: of the binary64 listed in `E` for the word `ux`, or of `v`. -/
def cpTailFM (m : Mode) (E : List (Nat × Nat)) (ux : BitVec 32) (v : Binary64) : Ends32 :=
  match cpLook E ux with
  | some z => tailFM m (F64.f64w z)
  | none => tailFM m v

/-- The ends of the kernel `k` (in the context `[ux, …]`), or of the binary64 listed for `ux` by
the hash `H`. -/
def cpTailIR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat)) (k : Exp (.u32 :: Γ) .f64) :
    Exp (.u32 :: Γ) (.tup [.f32, .f32]) :=
  match E with
  | [] => .let_ "v" k tailIR
  | _ :: _ =>
    .note (.rem "Hard input: ends from its listed double; else from the kernel.") <|
    .ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0))
      (.let_ "z" (.ofBits64 (.table "" (cpVals H E) (cpSlotIR H))) tailIR) (.let_ "v" k tailIR)

theorem cpTailIR_evalM (m : Mode) {Γ : List Ty} {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp (.u32 :: Γ) .f64) (ux : BitVec 32) (ρ : Env Γ) :
    (cpTailIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      cpTailFM m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  have hfit : ∀ p ∈ E, p.2 < 2 ^ 64 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p hp => (hok.1.1.2 p hp).2
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ux
  unfold cpTailFM
  cases E with
  | nil => exact tailIR_evalM m _ _ _
  | cons p l =>
    have hlt := H.slot_lt hb ux
    have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
    simp only [cpTailIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq, tailIR_evalM]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ux).toNat 0 = ux
    · rw [ite_eq_left hk] at hL
      rw [ite_eq_left hk]
      cases hz : cpLook (p :: l) ux with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        obtain ⟨q, hq, e⟩ := cpLook_mem hz
        have hzq : z < 2 ^ 64 := e ▸ hfit q hq
        rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
    · rw [ite_eq_right hk] at hL
      rw [ite_eq_right hk]
      cases hz : cpLook (p :: l) ux with
      | none => rfl
      | some z => rw [hz] at hL; simp at hL

/-! ## The cells hold no binary32 -/

theorem rndM_roundAt (m : Mode) {a : Binary64} (ha : F64.Fin64 a)
    (hr : |F64.val a| ≤ (Model.posMaxFinite fmt).toReal) :
    Fin32 (F64.rndM m a) ∧ val (F64.rndM m a) = Model.roundAt fmt (F64.val a) m := by
  obtain ⟨h1, h2⟩ := Model.cast_finite_roundAt fmt_ieee m ha hr
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold F64.rndM val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

private theorem grid_maxR : OnGrid maxR := by
  rw [maxR, posMax_eq]; exact_mod_cast onGrid_of_int 16777215 104 (by norm_num) (by norm_num)

/-- No binary32 lies strictly inside a cell: rounding it down and up would give two points of
the cell's scale two steps apart. -/
theorem no_float_in_cell {y : Binary32} (hy : Fin32 y) {n : ℕ} (h1 : g25 n < val y)
    (h2 : val y < g25 (n + 1)) : False := by
  have hgr := (onGrid_iff _).2 (onGrid_val hy)
  have hd := roundAt_cell .down n h1 h2
  have hu := roundAt_cell .up n h1 h2
  rw [Model.roundAt_of_genericFormat fmt hgr .down] at hd
  rw [Model.roundAt_of_genericFormat fmt hgr .up] at hu
  obtain ⟨N, K, -, hN, -, hpar, hgs⟩ := g25_scale (n - n % 2)
  have hNe : N % 2 = 0 := by omega
  have e0 := hgs 0 (by norm_num) (by omega)
  have e2 := hgs 2 le_rfl (by omega)
  simp only [Nat.add_zero] at e0
  have hK : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  rw [show cellSel .down n = n - n % 2 from rfl] at hd
  rw [show cellSel .up n = n - n % 2 + 2 from rfl] at hu
  rw [e0] at hd; rw [e2] at hu
  have : ((N : ℕ) : ℝ) * 2 ^ K = ((N + 2 : ℕ) : ℝ) * 2 ^ K := hd.symm.trans hu
  push_cast at this
  nlinarith

/-- Two reals inside one cell have every binary32 on the same side. -/
theorem gap_of_cell {n : ℕ} {a b : ℝ} (ha1 : g25 n < a) (ha2 : a < g25 (n + 1)) (hb1 : g25 n < b)
    (hb2 : b < g25 (n + 1)) (y : Binary32) (hy : Fin32 y) :
    (val y < a ∧ val y < b) ∨ (a < val y ∧ b < val y) := by
  rcases le_or_gt (val y) (g25 n) with h | h
  · exact .inl ⟨by linarith only [h, ha1], by linarith only [h, hb1]⟩
  rcases le_or_gt (g25 (n + 1)) (val y) with h' | h'
  · exact .inr ⟨by linarith only [h', ha2], by linarith only [h', hb2]⟩
  exact (no_float_in_cell hy h h').elim

/-- **The ends of a binary64 in the cell of `f`** enclose `f` strictly in any mode, for
`f ≥ 2^-149` (so that `rnd(v)` is no zero). -/
theorem tailM_enclX_cell (m : Mode) {v : Binary64} {f : ℝ} {n : ℕ} (hv : F64.Fin64 v)
    (hmax : F64.val v ≤ maxR) (hf : 2 ^ (-149 : ℤ) ≤ f)
    (hv1 : g25 n < F64.val v) (hv2 : F64.val v < g25 (n + 1)) (hf1 : g25 n < f)
    (hf2 : f < g25 (n + 1)) :
    EnclX (tailFM m v).1 (tailFM m v).2.1 f := by
  have hG := gap_of_cell hf1 hf2 hv1 hv2
  obtain ⟨Pf, Pv⟩ := of_decodes (w := 1) (q := 1 / 2 ^ 149) (by decide +kernel)
  have hP : val (ExecFloat.Binary.ofNatBits 1 : Binary32) = 2 ^ (-149 : ℤ) := by
    rw [Pv]; push_cast; norm_num
  have hPv : 2 ^ (-149 : ℤ) < F64.val v := by
    rcases hG _ Pf with h | h
    · rw [hP] at h; exact h.2
    · rw [hP] at h; linarith only [h.1, hf]
  have p0 : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  have hpos : 0 < F64.val v := lt_trans p0 hPv
  obtain ⟨hc, hcv⟩ := rndM_roundAt m hv (by rw [abs_of_pos hpos]; exact hmax)
  have hr0 := Model.roundAt_mono fmt hPv.le m
  rw [← hP, Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 (onGrid_val Pf)) m, ← hcv, hP]
    at hr0
  have hcmax : val (F64.rndM m v) ≤ maxR := by
    have := Model.roundAt_mono fmt hmax m
    rw [← hcv, Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 grid_maxR) m] at this
    exact this
  refine tailM_enclX_gap m hv hc hcv (by linarith only [hr0, p0]) ?_ hG
  have hm : maxR ≤ 2 ^ (1023 : ℤ) := by
    rw [maxR, posMax_eq]
    calc (16777215 : ℝ) * 2 ^ (104 : ℤ) ≤ 2 ^ 128 := by norm_num
      _ = 2 ^ (128 : ℤ) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [hcmax, hmax, hr0, p0, hpos, hm]

end Mathri.F32
