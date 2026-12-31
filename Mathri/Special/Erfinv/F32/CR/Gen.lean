/-
`mathri_erfinvf_cr` and `mathri_erfinvf_in` (docs/erfinv.md): the binary32 `erf⁻¹`, correctly rounded, and
its interval version, under `Mathri.TMD.erfinvf_cell`: the binary32 kernel of `Mathri.Special.Erfinv.F32.Row`, with
FMA or without, and for the ties and the arguments that it leaves out the exceptions and the binary64
`mathri_erfinv_p2` (`Mathri.Special.Erfinv.F32.Cell`).
-/
module

public import Mathri.Special.Erfinv.F32.Cell
public import Mathri.Special.Erfinv.F32.CR.TMD
public import Mathri.Special.Erfinv.F32.CR.Data
public import Mathri.Special.Erfinv.F32.P0.Gen
public import Mathri.Special.Erfinv.F32.Row.Fn
public import Mathri.Special.Erfinv.F32.Row.Data
import Mathri.Special.Erfinv.F32.Row.Spec
import Mathri.Special.Erfinv.F32.Row.Cert
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Cmp
import Mathri.F32.Grid
import Mathri.F32.Decode
import Mathri.F32.EndsX
import Mathri.F32.Bits
import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Special.Erfinv.F32.CR.Gen

open Mathri.IR Mathri.Special.Erfinv Mathri.Special.Erfinv.F32 Mathri.Special.Erfinv.F32.Row
open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Numerics
open Mathri.Special.Erfinv.F32.CR.Data (X H)

set_option exponentiation.threshold 2000

/-- The words of `0 < |x| < 1`. -/
def dom (w : ℕ) : Bool := decide (0 < w % 2 ^ 31) && decide (w % 2 ^ 31 < 0x3f800000)

private theorem wa_one : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num

theorem dom_zero {x : Binary32} (fx : F32.Fin32 x) (h : F32.val x = 0) :
    dom (ExecFloat.Binary.toNatBits x) = false := by
  have : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hne; exact (F32.val_word_sign x fx).2.2.1 hne h
  unfold dom; rw [this]; rfl

theorem dom_big {x : Binary32} (fx : F32.Fin32 x) (h : 1 ≤ |F32.val x|) :
    dom (ExecFloat.Binary.toNatBits x) = false := by
  rw [← Bool.not_eq_true]
  intro hd
  simp only [dom, Bool.and_eq_true, decide_eq_true_eq] at hd
  have := (F32.word_cmp32 fx (c := 0x3f800000) (by norm_num)).1 hd.2
  rw [wa_one] at this; linarith only [this, h]

theorem dom_true {x : Binary32} (fx : F32.Fin32 x) (h0 : F32.val x ≠ 0) (h1 : |F32.val x| < 1) :
    dom (ExecFloat.Binary.toNatBits x) = true := by
  have a : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h => h0 ((F32.val_word_sign x fx).2.2.2 h)
  have b : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by
    by_contra hge
    obtain ⟨-, c1, c2⟩ := F32.word_cmp32 fx (c := 0x3f800000) (by norm_num)
    rw [wa_one] at c1 c2
    rcases lt_or_eq_of_le (not_lt.1 hge) with k | k
    · linarith only [c2 k, h1]
    · linarith only [c1 k.symm, h1]
  simp only [dom, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, b⟩

/-- The list for both signs. -/
def near2 : List (ℕ × ℕ) :=
  TMD.erfinvfCellNear ++ TMD.erfinvfCellNear.map fun p => (p.1 + 2 ^ 31, p.2)

private theorem lookup_append (a : ℕ) (l l' : List (ℕ × ℕ)) :
    (l ++ l').lookup a = (l.lookup a).or (l'.lookup a) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨c, d⟩ := p
    simp only [List.cons_append, List.lookup_cons]
    cases a == c <;> simp [ih]

private theorem lookup_shift (a k : ℕ) (l : List (ℕ × ℕ)) :
    (l.map fun p => (p.1 + k, p.2)).lookup (a + k) = l.lookup a := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c, d⟩ := p
    simp only [List.map_cons, List.lookup_cons]
    have : (a + k == c + k) = (a == c) := by
      by_cases h : a = c
      · subst h; simp
      · have h' : a + k ≠ c + k := by omega
        rw [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 h']
    rw [this, ih]

private theorem lookup_none {l : List (ℕ × ℕ)} {a : ℕ} (h : ∀ p ∈ l, p.1 ≠ a) : l.lookup a = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c, d⟩ := p
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm (h (c, d) (by simp)))]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

set_option maxRecDepth 100000 in
private theorem near_lt : (TMD.erfinvfCellNear.all fun p => decide (p.1 < 2 ^ 31)) = true := by decide +kernel

/-- The axiom for both signs: `erf⁻¹` is odd. -/
theorem ax2 : InvCell erfInv (fun v => v ≠ 0 ∧ |v| < 1) near2 := by
  intro x fx hd
  have hw := F32.bits32_lt x
  have hlt : ∀ p ∈ TMD.erfinvfCellNear, p.1 < 2 ^ 31 := fun p hp =>
    of_decide_eq_true (List.all_eq_true.1 near_lt p hp)
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x fx
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hp : 0 < F32.val x := lt_of_le_of_ne (s1 hs) (Ne.symm hd.1)
    have h := TMD.erfinvf_cell x fx ⟨hp, by have := hd.2; rwa [abs_of_pos hp] at this⟩
    have e : near2.lookup (ExecFloat.Binary.toNatBits x) =
        TMD.erfinvfCellNear.lookup (ExecFloat.Binary.toNatBits x) := by
      unfold near2
      rw [lookup_append, lookup_none (l := List.map _ _) (by
        intro p hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        simp only; omega), Option.or_none]
    rw [e]; exact h
  · have hn : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) hd.1
    have hav := F32.val_abs fx
    have hab : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
      F32.toNatBits_abs32 x
    have h := TMD.erfinvf_cell _ (F32.abs_fin fx) ⟨by rw [hav]; exact abs_pos.2 hd.1, by rw [hav]; exact hd.2⟩
    have hF : |erfInv (F32.val (ExecFloat.Binary.abs x))| = |erfInv (F32.val x)| := by
      rw [hav, abs_of_neg hn, erfInv_neg hd.2, abs_neg]
    rw [hF, hab] at h
    have e : near2.lookup (ExecFloat.Binary.toNatBits x) =
        TMD.erfinvfCellNear.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
      unfold near2
      rw [lookup_append, lookup_none (l := TMD.erfinvfCellNear) (by
        intro p hp; have := hlt p hp; omega), Option.none_or,
        ← lookup_shift _ (2 ^ 31) TMD.erfinvfCellNear]
      congr 1; omega
    rw [e]; exact h

/-- The sign of the result. -/
def sg (w : ℕ) : Bool := decide (2 ^ 31 ≤ w)

set_option maxRecDepth 100000 in
theorem exc : excOK sg X near2 = true := by decide +kernel

theorem cell {x : Binary32} (fx : F32.Fin32 x) (h1 : |F32.val x| < 1) (h0 : F32.val x ≠ 0) :
    InCell (pickZ X (ExecFloat.Binary.toNatBits x) (Erfinv.F64.P2.Gen.F (extF x))) (erfInv (F32.val x)) := by
  obtain ⟨f1, v1⟩ := ext_spec fx
  obtain ⟨fg, eg⟩ := Erfinv.F64.P2.Gen.F_close f1 (by rw [v1]; exact h1)
  have hb := erfInv_abs_le f1 (by rw [v1]; exact h1)
  rw [v1] at eg hb
  have hge := erfInv_ge h1
  have hmin := F32.min_le_abs_val fx h0
  have h150 : (2 : ℝ) ^ (-150 : ℤ) ≤ |erfInv (F32.val x)| := by
    have e : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
      rw [← zpow_one_add₀ (by norm_num)]; norm_num
    have p : (0 : ℝ) < 2 ^ (-150 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-150 : ℤ) = t at *
    linarith only [hge, hmin, e, p]
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x fx
  refine inCell_main (D := fun v => v ≠ 0 ∧ |v| < 1) ax2 exc fx ⟨h0, h1⟩
    (abs_pos.1 (lt_of_lt_of_le (by positivity) h150)) (hb.trans (by norm_num)) ?_ fg (rel_of_ulp h150 eg)
  rw [erfInv_neg_iff h1]
  simp only [sg, decide_eq_true_eq]
  constructor
  · intro h; by_contra k; linarith only [s1 (by omega), h]
  · intro h; exact lt_of_le_of_ne (s2 h) h0

/-- At `±2^-149`, the one input whose result is below the least binary32, by evaluation. -/
theorem least {x : Binary32} (fx : F32.Fin32 x) (h1 : |F32.val x| < 1) (h0 : F32.val x ≠ 0)
    (h : |erfInv (F32.val x)| < 2 ^ (-149 : ℤ)) :
    F32.EnclX (F32.tail2FM .nearest (pickZ X (ExecFloat.Binary.toNatBits x) (Erfinv.F64.P2.Gen.F (extF x)))).1
      (F32.tail2FM .nearest (pickZ X (ExecFloat.Binary.toNatBits x) (Erfinv.F64.P2.Gen.F (extF x)))).2.1
      (erfInv (F32.val x)) := by
  have hge := (erfInv_ge h1).trans_lt h
  have p : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
  have hw := F32.bits32_lt x
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x fx
  have hw0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun k => h0 (s4 k)
  have hsub : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23 := by
    by_contra k
    have a : F32.wordAbs32 (2 ^ 23) ≤ |F32.val x| := by
      obtain ⟨-, c1, c2⟩ := F32.word_cmp32 fx (c := 2 ^ 23) le_rfl
      rcases lt_or_eq_of_le (not_lt.1 k) with k | k
      · exact (c2 k).le
      · exact (c1 k.symm).ge
    have b : F32.wordAbs32 (2 ^ 23) = 2 ^ 23 * 2 ^ (-149 : ℤ) := by unfold F32.wordAbs32; norm_num
    rw [b] at a
    generalize (2 : ℝ) ^ (-149 : ℤ) = t at *
    linarith only [a, hge, p]
  have hv := F32.val_of_word_sub x (by omega)
  have hva : |F32.val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (-149 : ℤ) := by
    rw [hv, abs_mul, abs_mul, abs_of_pos p, Nat.abs_cast]
    split_ifs <;> simp
  have hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 23 = 1 := by
    by_contra k
    have k2 : (2 : ℝ) ≤ ((ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have := mul_le_mul_of_nonneg_right k2 p.le
    rw [hva] at hge
    generalize ((ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (-149 : ℤ) = q at this hge
    generalize (2 : ℝ) ^ (-149 : ℤ) = t at this hge p
    linarith only [this, hge, p]
  obtain ⟨n1, n2⟩ := abs_lt.1 h
  rcases (by omega : ExecFloat.Binary.toNatBits x = 1 ∨ ExecFloat.Binary.toNatBits x = 0x80000001) with k | k
  · have hp : 0 < erfInv (F32.val x) := (erfInv_pos_iff h1).2 (lt_of_le_of_ne (s1 (by omega)) (Ne.symm h0))
    have ex : x = ExecFloat.Binary.ofNatBits 1 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits x, k]
    have e1 : (F32.tail2FM .nearest (pickZ X 1 (Erfinv.F64.P2.Gen.F (extF (ExecFloat.Binary.ofNatBits 1))))).1 =
        ExecFloat.Binary.ofNatBits 0 := by
      apply Formats.BinaryInterchange.Configured.Family.toModel_injective; decide +kernel
    have e2 : (F32.tail2FM .nearest (pickZ X 1 (Erfinv.F64.P2.Gen.F (extF (ExecFloat.Binary.ofNatBits 1))))).2.1 =
        ExecFloat.Binary.ofNatBits 1 := by
      apply Formats.BinaryInterchange.Configured.Family.toModel_injective; decide +kernel
    rw [k, show extF x = extF (ExecFloat.Binary.ofNatBits 1) by rw [← ex], e1, e2]
    exact enclX_min hp n2
  · have hn : erfInv (F32.val x) < 0 := (erfInv_neg_iff h1).2 (lt_of_le_of_ne (s2 (by omega)) h0)
    have ex : x = ExecFloat.Binary.ofNatBits 0x80000001 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits x, k]
    have e1 : (F32.tail2FM .nearest (pickZ X 0x80000001 (Erfinv.F64.P2.Gen.F
        (extF (ExecFloat.Binary.ofNatBits 0x80000001))))).1 = ExecFloat.Binary.ofNatBits 0x80000001 := by
      apply Formats.BinaryInterchange.Configured.Family.toModel_injective; decide +kernel
    have e2 : (F32.tail2FM .nearest (pickZ X 0x80000001 (Erfinv.F64.P2.Gen.F
        (extF (ExecFloat.Binary.ofNatBits 0x80000001))))).2.1 = ExecFloat.Binary.ofNatBits 0x80000000 := by
      apply Formats.BinaryInterchange.Configured.Family.toModel_injective; decide +kernel
    rw [k, show extF x = extF (ExecFloat.Binary.ofNatBits 0x80000001) by rw [← ex], e1, e2]
    exact enclX_min_neg hn n1

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H X = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem excIn : (X.all fun p => decide (p.1 < 2 ^ 32) && dom p.1) = true := by decide +kernel

/-- The binary64 that the programs round. -/
def Z (x : Binary32) : Binary64 :=
  pickZ X (ExecFloat.Binary.toNatBits x) (Erfinv.F64.P2.Gen.F (extF x))

/-- Off `dom` it is that of `mathri_erfinvf_p0`. -/
theorem Z_off {x : Binary32} (h : dom (ExecFloat.Binary.toNatBits x) = false) :
    rndF (Z x) = P0.Gen.F x := by
  unfold Z; rw [pickZ_none excIn (F32.bits32_lt x) h]; rfl

theorem dom_nonfin {x : Binary32} (h : ¬ F32.Fin32 x) : dom (ExecFloat.Binary.toNatBits x) = false := by
  have h1 : ¬ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 255 := fun k => h ((F32.fin_iff_word x).2 k)
  have h2 := F32.bits32_lt x
  rw [← Bool.not_eq_true]
  intro hd
  simp only [dom, Bool.and_eq_true, decide_eq_true_eq] at hd
  omega

theorem dom_nan {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) :
    dom (ExecFloat.Binary.toNatBits x) = false :=
  dom_nonfin fun hf => by
    have := Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) h
    exact Bool.false_ne_true (this.symm.trans hf)

/-- The ends of `mathri_erfinvf_p0` are those of any function that agrees with it off `dom`. -/
theorem ends_congr {f : Binary32 → Binary32}
    (h : ∀ x : Binary32, dom (ExecFloat.Binary.toNatBits x) = false → f x = P0.Gen.F x) :
    ErfinvEnds32 f := by
  obtain ⟨a, b, c, d, e, g, n⟩ := P0.Gen.F_ends
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [h x (dom_zero fx hx)]; exact a x fx hx
  · rw [h x (dom_big fx (by rw [hx, abs_one]))]; exact b x fx hx
  · rw [h x (dom_big fx (by rw [hx, abs_neg, abs_one]))]; exact c x fx hx
  · rw [h x (dom_big fx hx.le)]; exact d x fx hx
  · rw [h _ (dom_nonfin (by decide))]; exact e
  · rw [h _ (dom_nonfin (by decide))]; exact g
  · rw [h x (dom_nan hx)]; exact n x hx

/-! ## The kernel in front -/

/-- The words that the kernel takes: `2^-124 ≤ |x| < 1`. -/
def domK (w : ℕ) : Bool := decide (0x01800000 ≤ w % 2 ^ 31) && decide (w % 2 ^ 31 < 0x3f800000)

/-- The binary64 that the programs round: the kernel's off the ties, else `Z`. -/
def Zn (nf : Bool) : Binary32 → Binary64 := fnZ domK (erfF nf Erfinv.F32.Row.Data.T) Z

theorem Zn_cell (nf : Bool) {x : Binary32} (fx : F32.Fin32 x) (h1 : |F32.val x| < 1) (h0 : F32.val x ≠ 0) :
    InCell (Zn nf x) (erfInv (F32.val x)) := by
  obtain ⟨f1, v1⟩ := ext_spec fx
  have hb := erfInv_abs_le f1 (by rw [v1]; exact h1)
  rw [v1] at hb
  have hw : F32.wordAbs32 0x01800000 = 2 ^ (-124 : ℤ) := by unfold F32.wordAbs32; norm_num
  have hk : domK (ExecFloat.Binary.toNatBits x) = true → (2 : ℝ) ^ (-124 : ℤ) ≤ |F32.val x| := by
    intro hd
    simp only [domK, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨-, c1, c2⟩ := F32.word_cmp32 fx (c := 0x01800000) (by norm_num)
    rw [hw] at c1 c2
    rcases lt_or_eq_of_le hd.1 with k | k
    · exact (c2 k).le
    · exact (c1 k.symm).ge
  refine fnZ_cell (fun hd => ?_) ?_ (hb.trans (by norm_num)) (cell fx h1 h0)
  · obtain ⟨a, b⟩ := erfF_spec Erfinv.F32.Row.Cert.rows nf fx (le_trans (by norm_num) (hk hd)) h1
    exact ⟨a, b.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩
  · cases hd : domK (ExecFloat.Binary.toNatBits x) with
    | false => exact Or.inr rfl
    | true =>
      refine Or.inl ?_
      have h2 := hk hd
      have hge := erfInv_ge h1
      have e : (2 : ℝ) ^ (-124 : ℤ) = 2 * 2 ^ (-125 : ℤ) := by rw [← zpow_one_add₀ (by norm_num)]; norm_num
      have p : (0 : ℝ) < 2 ^ (-125 : ℤ) := by positivity
      generalize (2 : ℝ) ^ (-125 : ℤ) = t at *
      linarith only [h2, hge, e, p]

/-- Off `domK` it is the binary64 program's. -/
theorem Zn_Z (nf : Bool) {x : Binary32} (h : domK (ExecFloat.Binary.toNatBits x) = false) : Zn nf x = Z x := by
  unfold Zn fnZ; rw [ite_eq_right (by rw [h]; simp)]

theorem Zn_off (nf : Bool) {x : Binary32} (h : dom (ExecFloat.Binary.toNatBits x) = false) :
    rndF (Zn nf x) = P0.Gen.F x := by
  rw [Zn_Z nf (by
    rw [← Bool.not_eq_true] at h ⊢
    refine fun k => h ?_
    simp only [domK, dom, Bool.and_eq_true, decide_eq_true_eq] at k ⊢
    omega)]
  exact Z_off h

theorem domK_least {x : Binary32} (fx : F32.Fin32 x) (h1 : |F32.val x| < 1)
    (h : |erfInv (F32.val x)| < 2 ^ (-149 : ℤ)) : domK (ExecFloat.Binary.toNatBits x) = false := by
  rw [← Bool.not_eq_true]
  intro hd
  simp only [domK, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨-, c1, c2⟩ := F32.word_cmp32 fx (c := 2 ^ 23) le_rfl
  have a := c2 (by omega)
  have b : F32.wordAbs32 (2 ^ 23) = 2 ^ 23 * 2 ^ (-149 : ℤ) := by unfold F32.wordAbs32; norm_num
  rw [b] at a
  have hge := erfInv_ge h1
  have p : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
  generalize (2 : ℝ) ^ (-149 : ℤ) = t at *
  linarith only [a, hge, h, p]

/-- The test of `domK`. -/
def domKIR : Exp [.u32, .f32] .bool :=
  .ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x01800000#32)) (.word 0x3e000000#32)

theorem domKIR_eval (x : Binary32) : domKIR.evalP pool
    (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      domK (ExecFloat.Binary.toNatBits x) := by
  have hw := F32.bits32_lt x
  simp only [domKIR, domK, Exp.evalP, Env.get]
  rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw, show (0x01800000#32 : BitVec 32).toNat = 0x01800000 from rfl,
    show (0x3e000000#32 : BitVec 32).toNat = 0x3e000000 from rfl, ← Bool.decide_and]
  exact decide_eq_decide.2 (by omega)

/-- The term of `Zn`. -/
def ZnIR (nf : Bool) : Exp [.u32, .f32] .f64 :=
  fnZIR "erfinvf_slow" (slowBody "erfinvf_core" Erfinv.F64.P2.Gen.body H X) domKIR (erfIR nf Erfinv.F32.Row.Data.T)

theorem ZnIR_eval (nf : Bool) (x : Binary32) : (ZnIR nf).evalP pool
    (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = Zn nf x :=
  fnZIR_eval (slowBody_eval (fun u => Erfinv.F64.P2.Gen.run_eq u) hashOK) domKIR_eval
    (fun x => erfIR_eval nf Erfinv.F32.Row.Data.T x) x

/-! ## `_cr` -/

/-- The program. -/
def fn (nf : Bool) : Fn1 := ⟨"mathri_erfinvf_cr", crZIR (ZnIR nf)⟩

theorem fn_run (nf : Bool) (x : Binary32) : (fn nf).run x = rndF (Zn nf x) :=
  crZIR_run (ZnIR_eval nf) _ x

/-- **`mathri_erfinvf_cr` is correctly rounded**, under `Mathri.TMD.erfinvf_cell`. -/
theorem spec (nf : Bool) : ErfinvSpec32CR (fn nf).run := by
  refine ⟨fun x fx h1 => ?_, ends_congr fun x h => (fn_run nf x).trans (Zn_off nf h)⟩
  rw [fn_run]
  by_cases hz : F32.val x = 0
  · have hd := dom_zero fx hz
    have h := P0.Gen.F_ends.1 x fx hz
    rw [Zn_off nf hd, h, hz, erfInv_zero]
    have hg : F32.OnGrid (0 : ℝ) := ⟨0, 0, by simp, by norm_num, by norm_num⟩
    exact ⟨fx, (F32.roundAt_of_onGrid hg).symm⟩
  · exact (Zn_cell nf fx h1 hz).rn

/-- `mathri_erfinvf_cr`, with FMA or without (`nf`). -/
def cr (nf : Bool) : CertifiedErfinvfCR where
  fn := fn nf
  theorem_ := "Mathri.Special.Erfinv.F32.CR.Gen.cr"
  sound := spec nf

/-! ## `_in` -/

/-- The test of `dom`. -/
def domIR : Exp [.f64, .u32, .f32] .bool :=
  .ult (.isub (.and (v# 1) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x3f7fffff#32)

theorem domIR_eval (v : Binary64) (x : Binary32) : domIR.evalP pool
    (.cons v (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      dom (ExecFloat.Binary.toNatBits x) := by
  have hw := F32.bits32_lt x
  simp only [domIR, dom, Exp.evalP, Env.get]
  rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw, show (1#32 : BitVec 32).toNat = 1 from rfl,
    show (0x3f7fffff#32 : BitVec 32).toNat = 0x3f7fffff from rfl, ← Bool.decide_and]
  exact decide_eq_decide.2 (by omega)

/-- The program, without FMA for every target. -/
def fnIn : Fn1I := ⟨"mathri_erfinvf_in", inZIR domIR (ZnIR true)⟩

theorem fnIn_run (x : Binary32) : fnIn.run x =
    if dom (ExecFloat.Binary.toNatBits x) = true then
      ((F32.tail2FM .nearest (Zn true x)).1, (F32.tail2FM .nearest (Zn true x)).2.1)
    else (P0.Gen.F x, P0.Gen.F x) := by
  unfold fnIn
  rw [inZIR_run (ZnIR_eval true) domIR_eval]
  cases h : dom (ExecFloat.Binary.toNatBits x) with
  | true => rfl
  | false => rw [ite_eq_right (by simp), ite_eq_right (by simp), Zn_off true h]

/-- **`mathri_erfinvf_in` encloses the result strictly**, under `Mathri.TMD.erfinvf_cell`. -/
theorem specIn : ErfinvSpec32In fnIn.run := by
  refine ⟨fun x fx h1 => ?_, ends_congr fun x h => ?_, ends_congr fun x h => ?_⟩
  · rw [fnIn_run]
    by_cases hz : F32.val x = 0
    · have hd := dom_zero fx hz
      have h := P0.Gen.F_ends.1 x fx hz
      rw [hd, ite_eq_right (by simp), h, hz, erfInv_zero]
      have := F32.enclX_self fx
      rwa [hz] at this
    · rw [dom_true fx hz h1, ite_eq_left rfl]
      by_cases hF : (2 : ℝ) ^ (-149 : ℤ) ≤ |erfInv (F32.val x)|
      · exact (Zn_cell true fx h1 hz).ends hF
      · rw [Zn_Z true (domK_least fx h1 (not_le.1 hF))]
        exact least fx h1 hz (not_le.1 hF)
  · rw [fnIn_run, h, ite_eq_right (by simp)]
  · rw [fnIn_run, h, ite_eq_right (by simp)]

/-- `mathri_erfinvf_in`. -/
def certifiedIn : CertifiedErfinvfIn where
  fn := fnIn
  theorem_ := "Mathri.Special.Erfinv.F32.CR.Gen.certifiedIn"
  sound := specIn

end Mathri.Special.Erfinv.F32.CR.Gen
