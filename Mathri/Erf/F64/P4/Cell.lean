/-
The cells of the binary64 `erf_p4`: a cell of center `c`, with the words `c0, …, c8` of its
polynomial, is checked (`ECellQ.ok`, by a generated certificate) to be within `2^-49·erf` of
`erf (c + z)` for `|z| ≤ 1/32`, when evaluated by `Mathri.Erf.e64QEval`, in any rounding mode
(`ECellQ.ok_spec`): the sum of `Mathri.Erf.e64QErr` and `Mathri.Real.erfCellErr`.
-/
module

public import Mathri.Erf.F64.P4.Poly

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerR)

set_option exponentiation.threshold 2000

/-- The relative bound of the cells, `2^-49`: 16 ulp. -/
def e64QB : ℚ := 1 / 2 ^ 49

/-- A cell: the word of its center, the words `c0, …, c8` of its polynomial, and the parameters
of its check (`erfCellErr`). -/
structure ECellQ where
  c : ℕ
  ws : List ℕ
  M : ℕ
  n : ℕ
  m : ℕ

namespace ECellQ

def P (e : ECellQ) : List ℚ := e.ws.map dq
/-- The bound on the evaluation's error. -/
def err (e : ECellQ) : ℚ :=
  e64QErr (dq (e.ws.getD 0 0)) ((e.ws.drop 1).take 4 |>.map dq) ((e.ws.drop 5).map dq)
/-- The bound on `|y - erf(c + z)|`. -/
def ET (e : ECellQ) : ℚ := e.err + erfCellErr (dq e.c) (1 / 32) e.P e.M e.n e.m
/-- A lower bound of `erf` on the cell. -/
def lo (e : ECellQ) : ℚ := (Enclosure.erf (dq e.c - 1 / 32) e.n).lo

/-- The checks of a cell of radius `1/32`. -/
def ok (e : ECellQ) : Bool :=
  isFinW e.c && e.ws.all isFinW && decide (e.ws.length = 9) &&
    e.P.all (fun q => decide (|q| ≤ 8)) && decide (0 < e.M) && decide (0 < e.m) &&
    decide (pabs (erfU (dq e.c)) (1 / 32) ≤ 1) && decide (e.ET ≤ e64QB * e.lo)

end ECellQ

private theorem list9 (ws : List ℕ) (h : ws.length = 9) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℕ, ws = [w0, w1, w2, w3, w4, w5, w6, w7, w8] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8,
    _ | ⟨w9, ws⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, rfl⟩

/-- **A cell**, for a Horner scheme `HM` and a multiply-add `MA` with their promises. -/
theorem ECellQ.ok_spec {HM : Mode → Binary64 → List Nat → Binary64}
    {MA : Mode → Binary64 → Binary64 → Binary64 → Binary64} (hHM : HornerErr HM) (hMA : MAErr MA)
    {e : ECellQ} (hok : e.ok = true) (m : Mode) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ 1 / 32) :
    Fin64 (e64QEval HM MA m z e.ws) ∧
      |val (e64QEval HM MA m z e.ws) - erf (dq e.c + val z)| ≤ e64QB * erf (dq e.c + val z) := by
  simp only [ECellQ.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hfin⟩, hlen⟩, h8⟩, hM⟩, hm⟩, hU⟩, hb⟩ := hok
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, hw⟩ := list9 e.ws hlen
  have hfin' := hfin
  rw [hw] at hfin'
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hfin'
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hfin'
  have hP : e.P = [dq w0, dq w1, dq w2, dq w3, dq w4, dq w5, dq w6, dq w7, dq w8] := by
    unfold ECellQ.P; rw [hw]; rfl
  have h8' := h8
  rw [hP] at h8'
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h8'
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h8'
  rw [hw]
  obtain ⟨fe, ee⟩ := e64QEval_spec hHM hMA m fz hz (decodes_dq f0) (decodes_dq f1) (decodes_dq f2)
    (decodes_dq f3) (decodes_dq f4) (decodes_dq f5) (decodes_dq f6) (decodes_dq f7) (decodes_dq f8)
    b0 b1 b2 b3 b4 b5 b6 b7 b8
  refine ⟨fe, ?_⟩
  have hr' : |val z| ≤ ((1 / 32 : ℚ) : ℝ) := by push_cast; exact hz
  have hc := abs_sub_erf_le_cellErr (c := dq e.c) (r := 1 / 32) (P := e.P) (n := e.n) hM hm hU
    (h := val z) hr'
  rw [← hornerR_eq_pv, hP] at hc
  have hlo := ((Enclosure.converges_erf (dq e.c - 1 / 32)).contains e.n).1
  have hmono : erf ((dq e.c - 1 / 32 : ℚ) : ℝ) ≤ erf (dq e.c + val z) := by
    refine strictMono_erf.monotone ?_
    push_cast; linarith only [neg_abs_le (val z), hz]
  have hb' : ((e.err : ℚ) : ℝ) + ((erfCellErr (dq e.c) (1 / 32) e.P e.M e.n e.m : ℚ) : ℝ) ≤
      (e64QB : ℝ) * ((e.lo : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hb
    unfold ECellQ.ET at this; push_cast at this ⊢; exact this
  have hB : (0 : ℝ) ≤ e64QB := by unfold e64QB; norm_num
  have hE : e.err = e64QErr (dq w0) [dq w1, dq w2, dq w3, dq w4] [dq w5, dq w6, dq w7, dq w8] := by
    unfold ECellQ.err; rw [hw]; rfl
  rw [hE] at hb'
  rw [hP] at hb'
  have hlo' : ((e.lo : ℚ) : ℝ) ≤ erf (dq e.c + val z) := hlo.trans hmono
  have := mul_le_mul_of_nonneg_left hlo' hB
  have h1 := abs_sub_le (val (e64QEval HM MA m z [w0, w1, w2, w3, w4, w5, w6, w7, w8]))
    (hornerR (val z) [dq w0, dq w1, dq w2, dq w3, dq w4, dq w5, dq w6, dq w7, dq w8])
    (erf (dq e.c + val z))
  linarith only [ee, hc, hb', this, h1]

end Mathri.Erf
