/-
The fast paths of `mathri_{sin,cos,tan}pif_cr` in every rounding mode: the kernel's error lies inside the cells of
`Mathri.TMD.sinpif_cell`, `cospif_cell` and `tanpif_cell` (`16·2^-53` relative, `64·2^-53` for `tanpi`), and at the
inputs those axioms list the value is computed, in each mode, and rounds like the inside of the cell listed
(`nearChk`). Where it does not, the input is an exception that the cold program takes (`exc`): one of `cospi`, three
of `tanpi`, and only outside round-to-nearest.
-/
module

public import Mathri.Pi.F32.AnyRow.Shell
public import Mathri.Pi.F32.CR.CellPoly.TMD
public import Mathri.Pi.F32.CR.CellPoly.Check
public import Mathri.F32.CellSign
import Mathri.Pi.F32.CR.CellPoly.Round
import Mathri.Pi.F32.CR.CellPoly.TanRound
import Mathri.Pi.F32.CR.CellPoly.SinSpec
import Mathri.Pi.F32.CR.CellPoly.CosSpec
import Mathri.Pi.F32.CR.CellPoly.Common
import Mathri.Pi.F32.Wide
import Mathri.F32.Hard
import Mathri.F64.Sign
import Mathri.Pi.F32.CR.Row

@[expose] public section

namespace Mathri.Pi.AnyRow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.CellPoly (cpInCellS cpInCellS_spec)

/-- The kernel's value, before the rounding. -/
def arY (d : Rd) (k : Ker) (m : Mode) (x : Binary32) : Binary64 := k.val m (d.i m x) (extM m (d.r m x))

/-- A binary64 inside the cell `n` of a normal binary32, with the sign of `y`. -/
def cellPt (n : ℕ) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (n * 2 ^ 28 + 896 * 2 ^ 52 + 2 ^ 27 + ExecFloat.Binary.toNatBits y / 2 ^ 63 * 2 ^ 63)

/-- `k n`, with `n` evaluated once: the kernel reduces the argument of a `match` to a numeral. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

private theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

/-- The value `y` rounds in the mode `m` like the inside of the cell `n`, with its sign. -/
def cellRnd (m : Mode) (n : ℕ) (y : Binary64) : Bool :=
  cpInCellS (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits y)) n (cellPt n y) &&
    ExecFloat.Binary.toNatBits (rndM m y) == ExecFloat.Binary.toNatBits (rndM m (cellPt n y))

/-- A table of 64-bit words as one natural number: the kernel reads an entry by a shift, not along the list. -/
def pack : List (BitVec 64) → ℕ
  | [] => 0
  | w :: l => w.toNat + 2 ^ 64 * pack l

/-- The entry `i` of a packed table. -/
def unpack (P i : ℕ) : ℕ := P / 2 ^ (64 * i) % 2 ^ 64

private theorem unpack_pack : ∀ (l : List (BitVec 64)) (i : ℕ), unpack (pack l) i = (l.getD i 0).toNat
  | [], i => by simp [unpack, pack]
  | w :: l, 0 => by
    simp only [unpack, pack, Nat.mul_zero, pow_zero, Nat.div_one, List.getD_cons_zero]
    have := w.isLt; omega
  | w :: l, i + 1 => by
    have h := unpack_pack l i
    have e : (w.toNat + 2 ^ 64 * pack l) / 2 ^ 64 = pack l := by have := w.isLt; omega
    rw [unpack, pack, show 64 * (i + 1) = 64 + 64 * i by ring, pow_add, ← Nat.div_div_eq_div_mul, e,
      List.getD_cons_succ]
    exact h

/-- A kernel on its packed table `P`, with the table. -/
structure PKer (k : Ker) where
  tab : List (BitVec 64)
  val : ℕ → Mode → BitVec 32 → Binary64 → Binary64
  ok : ∀ m i r, val (pack tab) m i r = k.val m i r

private theorem ts_len : Mathri.Sin.Row.TS.length = 1024 := by decide +kernel
private theorem tt_len : Mathri.Tan.Row.TT.length = 1024 := by decide +kernel

/-- `Mathri.Sin.Row.cf` and `Mathri.Tan.Row.ct`, on the packed table. -/
def pcf (P : ℕ) (a i : BitVec 32) : Binary64 := ExecFloat.Binary.ofNatBits (unpack P ((a + i).toNat % 1024))

private theorem pcf_sin (a i : BitVec 32) : pcf (pack Mathri.Sin.Row.TS) a i = Mathri.Sin.Row.cf a i := by
  rw [pcf, unpack_pack, Mathri.Sin.Row.cf, ts_len]
private theorem pcf_tan (a i : BitVec 32) : pcf (pack Mathri.Tan.Row.TT) a i = Mathri.Tan.Row.ct a i := by
  rw [pcf, unpack_pack, Mathri.Tan.Row.ct, tt_len]

def pSin : PKer kSin where
  tab := Mathri.Sin.Row.TS
  val := fun P m i r => force (ExecFloat.Binary.toNatBits (mul64M m r r)) fun r2 =>
    let r2 := ExecFloat.Binary.ofNatBits r2
    fma64M m (fma64M m (fma64M m (pcf P i 7#32) r (pcf P i 6#32)) r2 (fma64M m (pcf P i 5#32) r (pcf P i 4#32)))
      (mul64M m r2 r2)
      (fma64M m (fma64M m (pcf P i 3#32) r (pcf P i 2#32)) r2 (fma64M m (pcf P i 1#32) r (pcf P i 0#32)))
  ok := fun m i r => by simp only [force_eq, ExecFloat.Binary.ofNatBits_toNatBits, pcf_sin]; rfl

def pTan : PKer kTan where
  tab := Mathri.Tan.Row.TT
  val := fun P m i r => force (ExecFloat.Binary.toNatBits (mul64M m r r)) fun r2 =>
    let r2 := ExecFloat.Binary.ofNatBits r2
    div64M m (cubM m (pcf P i 0#32) (pcf P i 1#32) (pcf P i 2#32) (pcf P i 3#32) r r2)
      (cubM m (pcf P i 256#32) (pcf P i 257#32) (pcf P i 258#32) (pcf P i 259#32) r r2)
  ok := fun m i r => by simp only [force_eq, ExecFloat.Binary.ofNatBits_toNatBits, pcf_tan]; rfl

/-- `cellRnd` at the value of `x`, each step evaluated once. -/
def cellAt (d : Rd) (v : Mode → BitVec 32 → Binary64 → Binary64) (m : Mode) (n : ℕ) (x : Binary32) : Bool :=
  force (ExecFloat.Binary.toNatBits (d.r m x)) fun r => force (d.i m x).toNat fun i =>
    force (ExecFloat.Binary.toNatBits (v m (BitVec.ofNat 32 i) (extM m (ExecFloat.Binary.ofNatBits r)))) fun y =>
      cellRnd m n (ExecFloat.Binary.ofNatBits y)

/-- At the listed inputs of the fast range and their negatives, but those of `exc`, the value rounds like the
inside of the cell listed. -/
def nearChk (fn : PiFn) (d : Rd) {k : Ker} (pk : PKer k) (exc : Option Exc) (m : Mode)
    (near : List (ℕ × ℕ)) : Bool :=
  force (pack pk.tab) fun P => near.all fun p => [0, 2 ^ 31].all fun s =>
    !(decide ((arLo fn).toNat ≤ p.1) && decide (p.1 < (hiOf fn).toNat)) || inExc exc (BitVec.ofNat 32 p.1) ||
      cellAt d (pk.val P) m p.2 (ExecFloat.Binary.ofNatBits (p.1 + s))

private theorem cellAt_eq (d : Rd) {k : Ker} (pk : PKer k) (m : Mode) (n : ℕ) (x : Binary32) :
    cellAt d (pk.val (pack pk.tab)) m n x = cellRnd m n (arY d k m x) := by
  simp only [cellAt, force_eq, ExecFloat.Binary.ofNatBits_toNatBits, BitVec.ofNat_toNat, BitVec.setWidth_eq, arY,
    pk.ok]

private theorem nearChk_spec {fn : PiFn} {d : Rd} {k : Ker} {pk : PKer k} {exc : Option Exc} {m : Mode}
    {near : List (ℕ × ℕ)} (h : nearChk fn d pk exc m near = true) {x : Binary32} {n : ℕ}
    (hl : near.lookup (aw x) = some n) (h1 : (arLo fn).toNat ≤ aw x) (h2 : aw x < (hiOf fn).toNat)
    (he : ¬ inExc exc (axW x) = true) :
    cpInCellS (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits (arY d k m x))) n (cellPt n (arY d k m x)) = true ∧
      rndM m (arY d k m x) = rndM m (cellPt n (arY d k m x)) := by
  rw [nearChk, force_eq] at h
  have hm := List.all_eq_true.1 h _ (F32.lookup_mem hl)
  have hw := F32.bits32_lt x
  obtain ⟨s, hs, e⟩ : ∃ s ∈ [0, 2 ^ 31], ExecFloat.Binary.toNatBits x = aw x + s := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with c | c
    · exact ⟨0, by simp, (Nat.mod_eq_of_lt c).symm⟩
    · exact ⟨2 ^ 31, by simp, by unfold aw; omega⟩
  have hx : BitVec.ofNat 32 (aw x) = axW x := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.ax_toNat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold aw; omega)
  have := List.all_eq_true.1 hm s hs
  simp only [h1, h2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, hx, he,
    cellAt_eq] at this
  rw [← e, ExecFloat.Binary.ofNatBits_toNatBits] at this
  simp only [cellRnd, Bool.and_eq_true, beq_iff_eq] at this
  refine ⟨this.1, ?_⟩
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndM m (arY d k m x)), this.2, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **A value in the cell of `v`**, or one that rounds like a number in it, rounds like `v`. -/
private theorem round_cell (m : Mode) {y : Binary64} {v ε : ℝ} (fy : Fin64 y) (hv : v ≠ 0) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2) (he : |val y - v| ≤ ε * |v|) (hmax : |v| ≤ 2 ^ 26)
    (h : ∃ n : ℕ, (F32.g25 n < |v| - ε * |v| ∧ |v| + ε * |v| < F32.g25 (n + 1)) ∨
      ((F32.g25 n < |v| ∧ |v| < F32.g25 (n + 1)) ∧
        cpInCellS (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits y)) n (cellPt n y) = true ∧
          rndM m y = rndM m (cellPt n y))) :
    F32.IsRound m v (rndM m y) := by
  have h0 := abs_pos.2 hv
  have hB := mul_nonneg hε0 h0.le
  have hB2 := mul_le_mul_of_nonneg_right hε h0.le
  have a1 := abs_sub_abs_le_abs_sub (val y) v
  have a2 := abs_sub_abs_le_abs_sub v (val y)
  rw [abs_sub_comm v (val y)] at a2
  have hy0 : val y ≠ 0 := abs_pos.1 (by linarith only [a2, he, hB2, h0])
  obtain ⟨b1, b2⟩ := abs_le.1 he
  have hs : val y < 0 ↔ v < 0 := by
    rcases lt_or_gt_of_ne hv with c | c
    · rw [abs_of_neg c] at b2 hB2
      exact ⟨fun _ => c, fun _ => by linarith only [b2, hB2, c]⟩
    · rw [abs_of_pos c] at b1 hB2
      exact ⟨fun h => by linarith only [b1, hB2, c, h], fun h => absurd h (not_lt.2 c.le)⟩
  have hM : |val y| ≤ F32.maxR := by
    have : (2 : ℝ) ^ 27 ≤ F32.maxR := by
      rw [F32.maxR, F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num
    linarith only [this, a1, he, hB2, hmax]
  obtain ⟨n, ⟨c1, c2⟩ | ⟨⟨c1, c2⟩, c3, c4⟩⟩ := h
  · exact F32.isRound_of_cell_signed m n fy hy0 hs hM (by linarith only [c1, a2, he])
      (by linarith only [c2, a1, he]) (by linarith only [c1, hB]) (by linarith only [c2, hB])
  · obtain ⟨fz, sz, z1, z2, zm⟩ := cpInCellS_spec c3
    have hn0 : 0 ≤ F32.g25 n := Mathri.CellPoly.g25_nonneg n
    have w := F64.val_word_sign y fy
    rw [c4]
    refine F32.isRound_of_cell_signed m n fz (abs_pos.1 (lt_of_le_of_lt hn0 z1)) ?_ zm z1 z2 c1 c2
    rw [sz, decide_eq_true_eq, ← hs]
    exact ⟨fun h => lt_of_le_of_ne (w.2.1 h) hy0, fun h => by
      by_contra hc; exact absurd (w.1 (not_le.1 hc)) (not_le.2 h)⟩

private theorem η_small : 200 * η ≤ 1 / 2 ^ 200 := by
  have : η ≤ 1 / 2 ^ 230 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -230)).trans (by norm_num)
  linarith only [this]

/-- The fast path of `sinpi` and `cospi`, for the value `V`. -/
private theorem sMain_cr {fn : PiFn} (hfn : fn ≠ .tan) {d : Rd} {exc : Option Exc} {m : Mode} (hr : SRed fn (d.r m) (d.i m))
    {V : ℝ → ℝ} (hV : ∀ X, V X = Real.sin (Real.pi * (X + if fn = .cos then 1 / 2 else 0)))
    (hVa : ∀ X : ℝ, |V (|X|)| = |V X|) {lo : ℝ} {near : List (ℕ × ℕ)} (hax : Mathri.TMD.PifCell V lo (2 ^ 22) 2 near)
    (hlo : ∀ x : Binary32, F32.Fin32 x → (arLo fn).toNat ≤ aw x → lo ≤ |F32.val x|)
    (hc : nearChk fn d pSin exc m near = true) : MainOK (fun y v => F32.IsRound m v y) V fn d kSin exc m := by
  intro x h1 h2 h3 hex h4
  obtain ⟨hx, hb, j, hi, hj, ef, eb, e, hmin⟩ := sMain hfn hr h1 h2 h3
  obtain ⟨fy, he⟩ := ksinM_err m hi hj ef (eb.trans (by norm_num))
  rw [e, ← hV] at he
  rw [← hV] at hmin
  change Fin64 (arY d kSin m x) at fy
  change |val (arY d kSin m x) - _| ≤ _ at he
  change F32.IsRound m (V (F32.val x)) (rndM m (arY d kSin m x))
  have hv1 : |V (F32.val x)| ≤ 1 := by rw [hV]; exact Real.abs_sin_le_one _
  have hv0 : V (F32.val x) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hmin)
  have hη := η_small
  refine round_cell m fy hv0 (ε := 1 / 2 ^ 49) (by norm_num) (by norm_num)
    (he.trans (by linarith only [hη, hmin])) (hv1.trans (by norm_num)) ?_
  have hx0 : F32.val x ≠ 0 := fun h => h4 0 (by rw [h]; simp)
  have a := pc_axiom hax hx (abs_pos.2 hx0) (hlo x hx h1) (hb.trans (by norm_num)) (pc_abs_nonhalf h4)
  rw [hVa] at a
  cases hl : near.lookup (aw x) with
  | none =>
    rw [hl] at a
    obtain ⟨n, a1, a2⟩ := a
    unfold Mathri.TMD.pifCellB at a1 a2
    rw [hVa] at a1 a2
    exact ⟨n, .inl ⟨a1, a2⟩⟩
  | some n =>
    rw [hl] at a
    exact ⟨n, .inr ⟨a, nearChk_spec hc hl h1 h2 hex⟩⟩

private theorem cos_eq (X : ℝ) : Real.cos (Real.pi * X) = Real.sin (Real.pi * (X + 1 / 2)) := by
  rw [show Real.pi * (X + 1 / 2) = Real.pi * X + Real.pi / 2 by ring, Real.sin_add_pi_div_two]

theorem sin_main_cr {d : Rd} {exc : Option Exc} {m : Mode} (hr : SRed .sin (d.r m) (d.i m))
    (hc : nearChk .sin d pSin exc m Mathri.TMD.sinpifCellNear = true) :
    MainOK (fun y v => F32.IsRound m v y) (fun X => Real.sin (Real.pi * X)) .sin d kSin exc m :=
  sMain_cr (V := fun X => Real.sin (Real.pi * X)) (by decide) hr (fun X => by simp) pc_sin_abs Mathri.TMD.sinpif_cell (fun _ _ _ => abs_nonneg _) hc

theorem cos_main_cr {d : Rd} {exc : Option Exc} {m : Mode} (hr : SRed .cos (d.r m) (d.i m))
    (hc : nearChk .cos d pSin exc m Mathri.TMD.cospifCellNear = true) :
    MainOK (fun y v => F32.IsRound m v y) (fun X => Real.cos (Real.pi * X)) .cos d kSin exc m :=
  sMain_cr (V := fun X => Real.cos (Real.pi * X)) (by decide) hr (fun X => by simp only [ite_true]; exact cos_eq X) (fun X => by simp only [pc_cos_abs])
    Mathri.TMD.cospif_cell (fun x hx h => by rw [← wordAbs_14]; exact pc_ge_word hx (by norm_num) h) hc

theorem tan_main_cr {d : Rd} {exc : Option Exc} {m : Mode} (hr : TRed (d.r m) (d.i m))
    (hc : nearChk .tan d pTan exc m Mathri.TMD.tanpifCellNear = true) :
    MainOK (fun y v => F32.IsRound m v y) (fun X => Real.tan (Real.pi * X)) .tan d kTan exc m := by
  intro x h1 h2 h3 hex h4
  obtain ⟨hx, hb, j, hi, hj, ef, eb, eT, eS, eC, hmin⟩ := tMain hr h1 h2 h3
  obtain ⟨-, w2, w3⟩ := wide_bounds (F32.onGrid_val hx)
  have hc0 := w2 fun n h => h4 (2 * n + 1) (by rw [h]; push_cast; ring)
  obtain ⟨-, hT1⟩ := w3 h4
  have hcp : 0 < |Real.cos (Real.pi * F32.val x)| := lt_of_lt_of_le (by norm_num) hc0
  have hTs : |Real.sin (Real.pi * F32.val x)| ≤ |Real.tan (Real.pi * F32.val x)| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ hcp]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  -- `1/|cos| ≤ 2^54·…`: from `|tan| = |sin|/|cos|`
  have hmT := hmin.trans hTs
  obtain ⟨fy, he⟩ := ktanM_err m hi hj ef (eb.trans (by norm_num)) rfl rfl
    (by rw [eC]; exact le_trans (by norm_num) hc0) (by rw [eT]; exact hT1.trans (by norm_num))
  rw [eT, eC] at he
  have hW : (1 + |Real.tan (Real.pi * F32.val x)|) / |Real.cos (Real.pi * F32.val x)| ≤
      2 ^ 80 * |Real.tan (Real.pi * F32.val x)| := by
    have e1 : 1 / |Real.cos (Real.pi * F32.val x)| ≤ 2 ^ 53 * |Real.tan (Real.pi * F32.val x)| := by
      rw [Real.tan_eq_sin_div_cos, abs_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hmin]) hcp.le
    have e2 : (1 + |Real.tan (Real.pi * F32.val x)|) / |Real.cos (Real.pi * F32.val x)| =
        (1 + |Real.tan (Real.pi * F32.val x)|) * (1 / |Real.cos (Real.pi * F32.val x)|) := by ring
    rw [e2]
    refine (mul_le_mul (show 1 + |Real.tan (Real.pi * F32.val x)| ≤ 2 ^ 26 by linarith only [hT1]) e1
      (by positivity) (by norm_num)).trans ?_
    linarith only [abs_nonneg (Real.tan (Real.pi * F32.val x))]
  change Fin64 (arY d kTan m x) at fy
  change |val (arY d kTan m x) - _| ≤ _ at he
  change F32.IsRound m (Real.tan (Real.pi * F32.val x)) (rndM m (arY d kTan m x))
  refine round_cell m fy (abs_pos.1 (lt_of_lt_of_le (by norm_num) hmT)) (ε := 1 / 2 ^ 47) (by norm_num) (by norm_num)
    (he.trans (by linarith only [hW, hmT])) (hT1.trans (by norm_num)) ?_
  have hx0 : F32.val x ≠ 0 := fun h => h4 0 (by rw [h]; simp)
  have hTa : |Real.tan (Real.pi * |F32.val x|)| = |Real.tan (Real.pi * F32.val x)| := by
    rcases abs_choice (F32.val x) with e | e <;> rw [e]
    rw [mul_neg, Real.tan_neg, abs_neg]
  by_cases hq : ∀ k : ℤ, ((4 : ℕ) : ℝ) * |F32.val x| ≠ k
  · have a := pt_axiom Mathri.TMD.tanpif_cell hx (abs_pos.2 hx0) (hb.trans (by norm_num)) hq
    rw [hTa] at a
    cases hl : Mathri.TMD.tanpifCellNear.lookup (aw x) with
    | none =>
      rw [hl] at a
      obtain ⟨n, a1, a2⟩ := a
      unfold Mathri.TMD.pifCellBT at a1 a2
      rw [hTa] at a1 a2
      exact ⟨n, .inl ⟨a1, a2⟩⟩
    | some n =>
      rw [hl] at a
      exact ⟨n, .inr ⟨a, nearChk_spec hc hl h1 h2 hex⟩⟩
  · -- a multiple of `1/4`: its remainder is zero
    exfalso
    push Not at hq
    obtain ⟨n, hn⟩ := hq
    obtain ⟨n', hn'⟩ : ∃ n' : ℤ, 4 * F32.val x = n' := by
      rcases abs_choice (F32.val x) with e | e <;> rw [e] at hn
      · exact ⟨n, by exact_mod_cast hn⟩
      · exact ⟨-n, by push_cast at hn ⊢; linarith only [hn]⟩
    exact tRed_ne4 hr hx hb h3 n' hn'

/-! ## The tiny inputs -/

theorem sin_tiny_cr (m : Mode) (hn : pcNoTiny Mathri.TMD.sinpifCellNear = true) :
    TinyOK (fun y v => F32.IsRound m v y) (fun X => Real.sin (Real.pi * X)) .sin false m :=
  fun _ hx h0 h1 _ => pcSin_tiny Mathri.TMD.sinpif_cell hn m hx h0 (Nat.le_of_lt_succ h1)

theorem cos_tiny_cr (m : Mode) :
    TinyOK (fun y v => F32.IsRound m v y) (fun X => Real.cos (Real.pi * X)) .cos false m :=
  fun _ hx h0 h1 _ => pcCos_tiny m hx h0 (Nat.le_of_lt_succ h1)

theorem tan_tiny_cr (m : Mode) (hn : ptTinyOK Mathri.TMD.tanpifCellNear = true) :
    TinyOK (fun y v => F32.IsRound m v y) (fun X => Real.tan (Real.pi * X)) .tan false m :=
  fun _ hx h0 h1 _ => ptTan_tiny Mathri.TMD.tanpif_cell hn m hx h0 (Nat.le_of_lt_succ h1)

theorem one_cr (m : Mode) : F32.IsRound m 1 (ExecFloat.Binary.ofNatBits 0x3f800000) := by
  rw [pc_one_word]; exact pcOne_isRound m _ (by simp [pcSgn])

end Mathri.Pi.AnyRow
