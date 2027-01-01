/-
`mathri_erff_cr` in every mode with the cells of `Mathri.Erf.dirFn` outside round-to-nearest, from the axiom
`Mathri.TMD.erff_cell` and the checks of an instance (`DirErfOK`): for `0 < |x| < 31/8`, an input that the
axiom lists gives the result of the program of every mode (checked one by one in each mode), any other a value
within `2^-50·|erf x|` of `erf x`, so in the cell of `erf x`. Elsewhere that program runs.
-/
module

public import Mathri.Erf.F32.CR.Estrin.DirCheck
public import Mathri.Erf.F32.CR.Estrin.DirSame
public import Mathri.Erf.F32.CR.Estrin.DirRow0
public import Mathri.Erf.F32.CR.Estrin.Spec
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.IR (Mode Fn1)

/-- The checks of an instance. -/
structure DirErfOK (T : List (BitVec 64)) (near : List (ℕ × ℕ)) (g : Fn1) : Prop where
  cells : ∀ i < 249, i ≠ 124 → ∃ C, dirCellOK T i C = true
  zero : ∃ w1 w3 w5 w7 N n k, rowOf T 124#32 = row0W w1 w3 w5 w7 ∧ row0MOK w1 w3 w5 w7 N n k = true
  same : ∀ m, m ≠ .nearest → (near.all fun p => dirSameOK (erffD T) g p.1 m &&
    dirSameOK (erffD T) g (p.1 + 2 ^ 31) m) = true

private theorem erfLow_le {c a b : ℚ} {h : ℝ} (h1 : a ≤ h) (h2 : h ≤ b) :
    (erfLow c a b : ℝ) ≤ |erf (c + h)| := by
  unfold erfLow
  split_ifs with h0
  · have := ((Enclosure.converges_erf (c + a)).contains 80).1
    refine this.trans ((strictMono_erf.monotone ?_).trans (le_abs_self _))
    push_cast; linarith only [h1]
  · have := ((Enclosure.converges_erf (-(c + b))).contains 80).1
    rw [← abs_neg, ← erf_neg]
    refine this.trans ((strictMono_erf.monotone ?_).trans (le_abs_self _))
    push_cast; linarith only [h2]

/-- The words below a bound. -/
theorem abs_lt_of_word {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) {v : ℝ}
    (hv : F32.wordAbs32 c = v) (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < c) : |F32.val x| < v := by
  have := (F32.word_cmp32 hx (c := c) hc).1 h
  rwa [hv] at this

/-- **The kernel** in a cell, in any mode: relative accuracy `2^-50`. -/
theorem dirKer_spec (m : Mode) {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : DirErfOK T near g) {x : Binary32} (hi : dirIn (erffD T) x) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig ∧
      Fin64 (dirKer (erffD T) m x) ∧
      |val (dirKer (erffD T) m x) - erf (F32.val x)| ≤ erfB * |erf (F32.val x)| := by
  obtain ⟨hw0, hw1⟩ := dirIn_spec (by norm_num) hi
  dsimp only at hw1
  have hb := F32.bits32_lt x
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  have h0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 hw0
  have hX : |F32.val x| < 31 / 8 :=
    abs_lt_of_word hx (by norm_num) (by unfold F32.wordAbs32; norm_num) hw1
  refine ⟨hx, h0, by unfold wBig; omega, ?_⟩
  obtain ⟨j, hd, hI, hf, hv⟩ := dir_red m (D := erffD T) (Or.inl rfl) (by norm_num) hx (by linarith only [hX])
  dsimp only at hd hI hv
  have hjr : |(j : ℝ)| < 125 := by
    have h1 := abs_sub_abs_le_abs_sub (j * (2 : ℝ) ^ 5 / 1024) (F32.val x)
    rw [abs_sub_comm, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 5),
      abs_of_pos (by norm_num : (0 : ℝ) < 1024)] at h1
    norm_num at h1 hd; linarith only [h1, hd, hX]
  have hj : |j| < 125 := by rw [← Int.cast_abs] at hjr; exact_mod_cast hjr
  obtain ⟨j1, j2⟩ := abs_lt.1 hj
  obtain ⟨i, hi'⟩ : ∃ i : ℕ, (i : ℤ) = 124 + j := ⟨(124 + j).toNat, by omega⟩
  have hi0 : i < 249 := by omega
  have hIw : dirI (erffD T) m x = BitVec.ofNat 32 i := by
    have := hI (by push_cast; omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]; push_cast at this; omega
  have hc : (j : ℝ) * 2 ^ 5 / 1024 = (dirC i : ℝ) := by
    have : (i : ℝ) = 124 + j := by exact_mod_cast hi'
    unfold dirC; push_cast; rw [this]; ring
  rw [hc] at hd hv
  have hd' : |val (dirH (erffD T) m x)| ≤ ((17 / 1024 : ℚ) : ℝ) := by
    rw [hv]; refine hd.trans (by norm_num)
  have hk : dirKer (erffD T) m x = Tr.est8.fltFM m (dirH (erffD T) m x) (rowOf T (BitVec.ofNat 32 i)) := by
    unfold dirKer; rw [hIw]; rfl
  rw [hk]
  by_cases h62 : i = 124
  · obtain ⟨w1, w3, w5, w7, N, n, k, hr, hok⟩ := h.zero
    have hz : (dirC i : ℝ) = 0 := by rw [h62]; unfold dirC; norm_num
    rw [hz, sub_zero] at hv
    rw [h62, show BitVec.ofNat 32 124 = 124#32 from rfl, hr, ← hv]
    refine row0M_spec m hok hf ?_ (by push_cast at hd'; exact hd')
    rw [hv]
    have := F32.min_le_abs_val hx h0
    refine le_trans (le_of_eq ?_) this
    rw [zpow_neg]; norm_cast; rw [one_div]
  · obtain ⟨C, hS⟩ := h.cells i hi0 h62
    obtain ⟨hS1, hS2⟩ := Bool.and_eq_true_iff.1 hS
    obtain ⟨yf, a, b, ha, hb, hy⟩ := cellOKM_spec m (fun h {cs} hl => Tr.est8_real h hl) hS1 hS2 hf hd'
    have e : (dirC i : ℝ) + val (dirH (erffD T) m x) = F32.val x := by rw [hv]; ring
    have hl := erfLow_le (c := dirC i) ha hb
    rw [e] at hy hl
    refine ⟨yf, ?_⟩
    push_cast at hy
    rw [zero_add, one_mul] at hy
    exact hy.trans (mul_le_mul_of_nonneg_left hl erfB_pos.le)

/-- A value near `F` rounds like it, when the cell of `F` in the 25-bit grid holds the margin. -/
theorem isRound_rel (m : Mode) {n : ℕ} {F : ℝ} {y : Binary64} (hF0 : 0 < |F|) (hF1 : |F| < 1)
    (h1 : F32.g25 n < |F| - 1 / 2 ^ 50 * |F|) (h2 : |F| + 1 / 2 ^ 50 * |F| < F32.g25 (n + 1))
    (hyf : Fin64 y) (hy : |val y - F| ≤ erfB * |F|) : F32.IsRound m F (rndM m y) := by
  have hb : (erfB : ℝ) = 1 / 2 ^ 50 := by unfold erfB; push_cast; ring
  rw [hb] at hy
  have hsm : 0 ≤ 1 / 2 ^ 50 * |F| := by positivity
  have hsm' : 1 / 2 ^ 50 * |F| < |F| := mul_lt_of_lt_one_left hF0 (by norm_num)
  have hya : |F| - 1 / 2 ^ 50 * |F| ≤ |val y| ∧ |val y| ≤ |F| + 1 / 2 ^ 50 * |F| := by
    constructor
    · have := abs_sub_abs_le_abs_sub F (val y)
      rw [abs_sub_comm] at this; linarith only [hy, this]
    · have := abs_sub_abs_le_abs_sub (val y) F; linarith only [hy, this]
  have hy0 : val y ≠ 0 := by
    intro h; rw [h, abs_zero] at hya; linarith only [hya.1, hsm']
  have hs : val y < 0 ↔ F < 0 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hy
    rcases abs_cases F with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e] at a1 a2 hsm'
    · constructor <;> intro h
      · linarith only [h, a1, hsm']
      · linarith only [h, h0]
    · constructor <;> intro h
      · exact h0
      · linarith only [a2, hsm']
  have hmax : |F| + |F| ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; have : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith only [this, hF1]
  exact F32.isRound_of_cell_signed m n hyf hy0 hs
    (by linarith only [hya.2, hsm', hmax]) (by linarith only [hya.1, h1])
    (by linarith only [hya.2, h2]) (by linarith only [h1, hsm]) (by linarith only [h2, hsm])

/-- The cells outside round-to-nearest. -/
theorem dirErf_isRound {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : DirErfOK T near g) (hax : Mathri.TMD.ErffCell near) (hg : ∀ m, ErfSpec32RM m (g.runM m))
    {m : Mode} (hm : m ≠ .nearest) {x : Binary32} (hi : dirIn (erffD T) x) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧
      F32.IsRound m (erf (F32.val x)) (rndM m (dirKer (erffD T) m x)) := by
  obtain ⟨hx, h0, hbig, yf, ye⟩ := dirKer_spec m h hi
  refine ⟨hx, h0, ?_⟩
  have hw := F32.bits32_lt x
  obtain ⟨hF0, hF1, -, hc⟩ := erf_cell_facts hax hx h0 hbig
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
  | none =>
    rw [hl] at hc
    obtain ⟨n, c1, c2⟩ := hc
    exact isRound_rel m hF0 hF1 c1 c2 yf ye
  | some n =>
    have hs := List.all_eq_true.1 (h.same m hm) _ (mem_of_lookup hl)
    simp only [Bool.and_eq_true] at hs
    have : dirSameOK (erffD T) g (ExecFloat.Binary.toNatBits x) m = true := by
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h' | h'
      · have := hs.1; rwa [Nat.mod_eq_of_lt h'] at this
      · have := hs.2
        rwa [show ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 =
          ExecFloat.Binary.toNatBits x by omega] at this
    rw [dirSameOK_run this hi]
    exact (hg m).1 x hx h0

/-- **`mathri_erff_cr` in every mode**, with these cells outside round-to-nearest. -/
theorem estDirErf_spec {f : Bool} {T T' : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : EstErfOK f T near g) (h' : DirErfOK T' near g) (hax : Mathri.TMD.ErffCell near)
    (hg : ∀ m, ErfSpec32RM m (g.runM m)) (cold name : String) (m : Mode) :
    ErfSpec32RM m ((estDirFn ⟨4, 62, 125, T, f⟩ (erffD T') cold g name).runM m) := by
  rw [estDirFn_runM]
  split_ifs with hm
  · subst hm
    have := estErf_spec h hax hg cold name .nearest
    rwa [estFn_runM, ite_eq_left rfl] at this
  have hrun : (dirFn (erffD T') cold g name).runM m = fun x =>
      if dirIn (erffD T') x then rndM m (dirKer (erffD T') m x) else g.runM m x :=
    funext fun x => dirFn_runM _ _ _ _ _ _
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg m
  have off : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ F32.val x ≠ 0) →
      (dirFn (erffD T') cold g name).runM m x = g.runM m x := fun x hx => by
    rw [hrun]; dsimp only
    rw [ite_eq_right]
    intro hi
    obtain ⟨a, b, -⟩ := dirErf_isRound h' hax hg hm hi
    exact hx ⟨a, b⟩
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rw [hrun]; dsimp only
    split_ifs with hi
    · exact (dirErf_isRound h' hax hg hm hi).2.2
    · exact g1 x hx h0
  · rw [off x fun h => F32.nan_not_fin hx h.1]; exact g2 x hx
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g3
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g4
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

end Mathri.Erf
