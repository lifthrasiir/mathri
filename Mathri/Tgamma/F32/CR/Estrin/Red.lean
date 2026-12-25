/-
The reduction that `mathri_tgammaf_cr` and `mathri_lgammaf_cr` share on `-2.4375 < x < 3.0625`, to
nearest, with no branch on the sign or the side of a cell:

    s = x + 1.5·2^20,  i = word(s) - (word(1.5·2^20) - 19)      the cell, centred on (i - 19)/8, i < 44
    n = (s + 1.5·2^23) - 13.5·2^20                              the integer `cellQ i` nearest to the center
    t = x - n                                                   exact next to a pole (i < 24)
    |t| ≥ 2^-18, else the slow path: no integer, no tiny `x`
    s < 1.5·2^20 + 5/8                                          whether i < 24

`poleFn` is the program around a body `fast` on `t`, `i`, `s`, `x`; `poleFn_run` its value.
-/
module

public import Mathri.Erf.F32.MagicRed
public import Mathri.F32.Dual
import Mathri.F32.EFT
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.Asinh.F32.P2.Ops

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F32 Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The integer nearest to `(i - 19)/8`, ties to even. -/
def cellQ (i : ℕ) : ℤ :=
  if i ≤ 7 then -2 else if i ≤ 14 then -1 else if i ≤ 23 then 0 else if i ≤ 30 then 1
  else if i ≤ 39 then 2 else 3

/-- The words of `1.5·2^23`, `13.5·2^20` and `2^-18`. -/
def wN1 : ℕ := 0x4b400000
def wN2 : ℕ := 0x4b580000
def wTm : ℕ := 0x36800000

/-- `x - n`. -/
def poleT (x : Binary32) : Binary32 :=
  x - (magS 3 x + ExecFloat.Binary.ofNatBits wN1 - ExecFloat.Binary.ofNatBits wN2)

/-- Whether the fast path runs. -/
def poleIn (x : Binary32) : Prop :=
  (magI 3 19 x).toNat < 44 ∧
    (ExecFloat.Binary.ofNatBits wTm : Binary32) < ExecFloat.Binary.abs (poleT x)

instance (x : Binary32) : Decidable (poleIn x) := by unfold poleIn; infer_instance

/-- The word of `s`. -/
private theorem magS_eq {x : Binary32} (h : (magI 3 19 x).toNat < 44) :
    magS 3 x = ExecFloat.Binary.ofNatBits (magW 3 - 19 + (magI 3 19 x).toNat) := by
  have hw := bits32_lt (magS 3 x)
  have hs : ExecFloat.Binary.toNatBits (magS 3 x) = magW 3 - 19 + (magI 3 19 x).toNat := by
    have e : (magI 3 19 x).toNat =
        (ExecFloat.Binary.toNatBits (magS 3 x) + (2 ^ 32 - (magW 3 - 19))) % 2 ^ 32 := by
      rw [magI, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold magW; omega
    have : magW 3 = 1237319680 := by unfold magW; norm_num
    omega
  rw [← hs, ExecFloat.Binary.ofNatBits_toNatBits]

/-- `n` in the cell `i`. -/
def cellN (i : ℕ) : Binary32 :=
  ExecFloat.Binary.ofNatBits (magW 3 - 19 + i) + ExecFloat.Binary.ofNatBits wN1 -
    ExecFloat.Binary.ofNatBits wN2

private theorem cellN_ok : (List.range 44).all (fun i =>
    decide (ExecFloat.Binary.toRat? (cellN i) = some (cellQ i : ℚ)) &&
      (decide (ExecFloat.Binary.ofNatBits (magW 3 - 19 + i) <
        (ExecFloat.Binary.ofNatBits (magW 3 + 5) : Binary32)) == decide (i < 24))) = true := by
  decide +kernel

private theorem cellN_spec {i : ℕ} (hi : i < 44) : Fin32 (cellN i) ∧ val (cellN i) = cellQ i := by
  have h := List.all_eq_true.1 cellN_ok i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (cellN i)) h.1,
    by rw [val, ExecFloat.Binary.toReal_of_toRat?_eq_some h.1]; push_cast; rfl⟩

/-- The test of the side. -/
theorem side_iff {x : Binary32} (h : (magI 3 19 x).toNat < 44) :
    magS 3 x < (ExecFloat.Binary.ofNatBits (magW 3 + 5) : Binary32) ↔ (magI 3 19 x).toNat < 24 := by
  have h' := List.all_eq_true.1 cellN_ok _ (List.mem_range.2 h)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at h'
  rw [magS_eq h]; exact h'.2

theorem cellQ_near {i : ℕ} (hi : i < 44) : |(((i : ℤ) - 19 : ℤ) : ℝ) / 8 - cellQ i| ≤ 1 / 2 := by
  have h : ∀ i : ℕ, i < 44 → |((i : ℤ) - 19) - 8 * cellQ i| ≤ 4 := by decide
  have h1 := h i hi
  have h2 : |((((i : ℤ) - 19) - 8 * cellQ i : ℤ) : ℝ)| ≤ 4 := by
    rw [← Int.cast_abs]; exact_mod_cast h1
  have e : (((i : ℤ) - 19 : ℤ) : ℝ) / 8 - cellQ i = ((((i : ℤ) - 19) - 8 * cellQ i : ℤ) : ℝ) / 8 := by
    push_cast; ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_iff₀ (by norm_num)]
  linarith only [h2]

/-- **The reduction.** -/
theorem pole_red {x : Binary32} (h : poleIn x) :
    Fin32 x ∧ |val x - (((magI 3 19 x).toNat : ℤ) - 19 : ℤ) / 8| ≤ 1 / 16 ∧
      Fin32 (x - magT 3 x) ∧
      val (x - magT 3 x) = val x - (((magI 3 19 x).toNat : ℤ) - 19 : ℤ) / 8 ∧
      |val x - cellQ (magI 3 19 x).toNat| ≤ 9 / 16 ∧ val x ≠ cellQ (magI 3 19 x).toNat ∧
      ((magI 3 19 x).toNat < 24 → Fin32 (poleT x) ∧
        val (poleT x) = val x - cellQ (magI 3 19 x).toNat ∧
        1 / 2 ^ 18 < |val x - cellQ (magI 3 19 x).toNat|) := by
  obtain ⟨hi, ht⟩ := h
  obtain ⟨hx, -, -, hd, hrf, hrv⟩ := magic_red (Or.inl rfl) (by norm_num) (by norm_num) hi
  obtain ⟨nf, nv⟩ := cellN_spec hi
  have hT : poleT x = x - cellN (magI 3 19 x).toNat := by unfold poleT cellN; rw [← magS_eq hi]
  have hq := cellQ_near hi
  set i := (magI 3 19 x).toNat with hid
  have hd' : |val x - (((i : ℤ) - 19 : ℤ) : ℝ) / 8| ≤ 1 / 16 := by
    have : (2 : ℝ) ^ 3 = 8 := by norm_num
    rw [this] at hd; norm_num at hd ⊢; exact hd
  have hq9 : |val x - cellQ i| ≤ 9 / 16 := by
    have := abs_sub_le (val x) ((((i : ℤ) - 19 : ℤ) : ℝ) / 8) (cellQ i)
    linarith only [this, hd', hq]
  obtain ⟨wf, wv⟩ := F32.of_decodes (w := wTm) (q := 1 / 2 ^ 18) (by decide +kernel)
  have hTf : Fin32 (poleT x) := by
    rw [hT]; exact sub_fin hx nf (by rw [nv]; exact hq9.trans (by norm_num))
  have hlt : 1 / 2 ^ 18 < |val (poleT x)| := by
    have := (lt_iff wf (abs_fin hTf)).1 ht
    rw [wv, val_abs hTf] at this; push_cast at this; exact this
  have hne : val x ≠ cellQ i := by
    intro he
    have h0 : val (poleT x) = 0 := by
      rw [hT] at hTf ⊢
      rw [sub_exact hTf (by rw [nv, he, sub_self]; exact onGrid_zero), nv, he, sub_self]
    rw [h0, abs_zero] at hlt; norm_num at hlt
  refine ⟨hx, hd', hrf, ?_, hq9, hne, fun h24 => ?_⟩
  · rw [hrv]; norm_num
  have hv : val (poleT x) = val x - cellQ i := by
    rw [hT] at hTf ⊢
    rw [sub_exact hTf ?_, nv]
    rw [nv]
    obtain ⟨d1, d2⟩ := abs_le.1 hd'
    -- `q = 0`, or `x` and `q` within a factor `2`, both negative
    have hcases : (cellQ i = 0) ∨ (cellQ i = -1 ∧ (8 : ℤ) ≤ i ∧ (i : ℤ) ≤ 14) ∨
        (cellQ i = -2 ∧ (i : ℤ) ≤ 7) := by
      have : ∀ i : ℕ, i < 24 → (cellQ i = 0) ∨ (cellQ i = -1 ∧ (8 : ℤ) ≤ i ∧ (i : ℤ) ≤ 14) ∨
        (cellQ i = -2 ∧ (i : ℤ) ≤ 7) := by decide
      exact this i h24
    have hs : ∀ q : ℝ, OnGrid q → -q ≤ 2 * -val x → -val x ≤ 2 * -q → OnGrid (val x - q) := by
      intro q hg a b
      have e : val x - q = -(-val x - -q) := by ring
      rw [e, ← Mathri.Asinh.sterbenz32 (onGrid_neg (onGrid_val hx)) (onGrid_neg hg) b a]
      exact onGrid_neg (onGrid_roundAt _)
    have hg : OnGrid ((cellQ i : ℤ) : ℝ) := nv ▸ onGrid_val nf
    rcases hcases with e | ⟨e, i1, i2⟩ | ⟨e, i1⟩
    · rw [e]; push_cast; rw [sub_zero]; exact onGrid_val hx
    · refine hs _ hg ?_ ?_ <;> rw [e]
      · have : ((i : ℤ) : ℝ) ≤ 14 := by exact_mod_cast i2
        push_cast at d2 this ⊢; linarith only [d2, this]
      · have : (8 : ℝ) ≤ ((i : ℤ) : ℝ) := by exact_mod_cast i1
        push_cast at d1 this ⊢; linarith only [d1, this]
    · refine hs _ hg ?_ ?_ <;> rw [e]
      · have : ((i : ℤ) : ℝ) ≤ 7 := by exact_mod_cast i1
        push_cast at d2 this ⊢; linarith only [d2, this]
      · have : (0 : ℝ) ≤ ((i : ℤ) : ℝ) := by positivity
        push_cast at d1 this ⊢; linarith only [d1, this]
  exact ⟨hTf, hv, hv ▸ hlt⟩

/-! ## The program -/

/-- The context of the fast path: `t`, `i`, `s`, `x`. -/
abbrev PoleCtx : List Ty := [.f32, .u32, .f32, .f32]

/-- The body to nearest. -/
def poleBody (M I C : ℕ) (fast : Exp PoleCtx .f32) (cold : String) (g : Exp [.f32] .f32) :
    Exp [.f32] .f32 :=
  .note (.rem "Cell reduction: 44 cells of width 1/8 on -2.4375 < x < 3.0625. Adding the") <|
  .note (.rem "constant M rounds x to") <|
  .note (.rem "a multiple of 1/8 (s), and the low bits of s give the cell index i.") <|
  .let_ "s" (.add (v# 0) (.f32 M)) <|
  .let_ "i" (.isub (.bits (v# 0)) (.word (BitVec.ofNat 32 I))) <|
  .ite (.expect (.ult (v# 0) (.word (BitVec.ofNat 32 44))) true)
    (.note (.rem "t = x - n, the distance to the integer n of the cell (the pole for x <= 0).") <|
     .note (.rem "Outside the cells, or with |t| too small, the slow function computes the") <|
     .note (.rem "result.") <|
     .let_ "t" (.sub (v# 2) (.sub (.add (v# 1) (.f32 wN1)) (.f32 wN2))) <|
      .ite (.expect (.lt (.f32 C) (.abs (v# 0))) true) fast
        (.call (ps := [.f32]) (params := ["x"]) cold .cold g (.tcons (v# 3) .tnil)))
    (.call (ps := [.f32]) (params := ["x"]) cold .cold g (.tcons (v# 2) .tnil))

private theorem poleBody_evalP (M I C : ℕ) (fast : Exp PoleCtx .f32) (cold : String)
    (g : Exp [.f32] .f32) (pool : Nat → Binary32) (x : Binary32) :
    (poleBody M I C fast cold g).evalP pool (.cons x .nil) =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (x + pool M)) - BitVec.ofNat 32 I).toNat < 44 then
        if pool C < ExecFloat.Binary.abs (x - (x + pool M + pool wN1 - pool wN2)) then
          fast.evalP pool (.cons (x - (x + pool M + pool wN1 - pool wN2))
            (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (x + pool M)) - BitVec.ofNat 32 I)
              (.cons (x + pool M) (.cons x .nil))))
        else g.evalP pool (.cons x .nil)
      else g.evalP pool (.cons x .nil) := by
  simp only [poleBody, Exp.evalP, Env.get, decide_eq_true_eq, Env.pushT]
  rfl

/-- The program to nearest. -/
def poleRnFn (fast : Exp PoleCtx .f32) (cold : String) (g : Fn1) (name : String) : Fn1 :=
  ⟨name, poleBody (magW 3) (magW 3 - 19) wTm fast cold g.body⟩

private theorem run_mk (name : String) (b : Exp [.f32] .f32) (x : Binary32) :
    Fn1.run ⟨name, b⟩ x = b.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := rfl

/-- **The program to nearest**, from the value `v` of its fast path. -/
theorem poleRnFn_run {fast : Exp PoleCtx .f32} {v : Binary32 → Binary32}
    (hv : ∀ x, fast.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (poleT x) (.cons (magI 3 19 x) (.cons (magS 3 x) (.cons x .nil)))) = v x)
    (cold : String) (g : Fn1) (name : String) (x : Binary32) :
    (poleRnFn fast cold g name).run x = if poleIn x then v x else g.run x := by
  have hg : g.run x = g.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) :=
    run_mk g.name g.body x
  rw [poleRnFn, run_mk, poleBody_evalP, hg, ← hv x]
  by_cases h1 : (magI 3 19 x).toNat < 44
  · by_cases h2 : (ExecFloat.Binary.ofNatBits wTm : Binary32) < ExecFloat.Binary.abs (poleT x)
    · exact (ite_eq_left h1).trans ((ite_eq_left h2).trans (ite_eq_left (c := poleIn x) ⟨h1, h2⟩).symm)
    · exact (ite_eq_left h1).trans
        ((ite_eq_right h2).trans (ite_eq_right (c := poleIn x) fun h => h2 h.2).symm)
  · exact (ite_eq_right h1).trans (ite_eq_right (c := poleIn x) fun h => h1 h.1).symm

/-- The program: to nearest the cells, in the other modes `g`. -/
def poleFn (fast : Exp PoleCtx .f32) (cold : String) (g : Fn1) (name : String) : Fn1 :=
  F32.dualFn name (poleRnFn fast cold g name)
    ⟨name, .call (ps := [.f32]) (params := ["x"]) cold .cold g.body (.tcons (v# 0) .tnil)⟩

theorem poleFn_runM (fast : Exp PoleCtx .f32) (cold : String) (g : Fn1) (name : String) (m : IR.Mode) :
    (poleFn fast cold g name).runM m =
      if m = .nearest then (poleRnFn fast cold g name).run else g.runM m := by
  unfold poleFn
  rw [F32.dualFn_runM]
  rfl

end Mathri.Tgamma
