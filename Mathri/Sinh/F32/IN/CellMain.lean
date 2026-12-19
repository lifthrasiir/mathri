/-
The kernel path of `sinhf_in`, `coshf_in` and `tanhf_in` on the CellPoly kernels, in every mode
(`hcp_main_in`): the interval form of `Mathri.Sinh.hcp_main`. For `2^-12 ≤ |x|` below the limit,
the binary64 the program takes the ends of (the kernel's, or the one listed for `ux` in `Ein`) has
the sign of `F(x)` and its magnitude lies in the cell of `|F(x)|`, so its ends are those of `F(x)`
(`Mathri.F32.tail2M_enclX_cell_signed`):

* away from the 25-bit grid, from the axiom and the kernel's error, as for `_cr`;
* the listed inputs are exceptions of `Ein` with a binary64 in the cell (`hcpExcOK`), or inputs of
  `_cr` whose kernel result, evaluated in each mode, is the binary64 that `hcpEvalOK` checks to lie
  in the cell (`hcpEvSame`: the `_cr` check only needs the two to round alike).
-/
module

public import Mathri.Sinh.F32.IN.CellFn
public import Mathri.Sinh.F32.CR.CellPoly.Main
public import Mathri.F32.EndsSel
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (cpLook_some' cpLook_none')

set_option exponentiation.threshold 2000

/-- Every evaluated input of `_cr` that `Ein` does not list has, in every mode, the kernel result
itself checked in the cell. -/
def hcpEvSame (Ein : List (ℕ × ℕ)) (ev : List (ℕ × List (ℕ × ℕ))) : Bool :=
  ev.all fun p => (Ein.map Prod.fst).contains p.1 || p.2.all fun q => decide (q.1 = q.2)

private theorem getD_same {l : List (ℕ × ℕ)} (h : l.all (fun q => decide (q.1 = q.2)) = true)
    (i : ℕ) : (l.getD i (0, 0)).1 = (l.getD i (0, 0)).2 := by
  induction l generalizing i with
  | nil => rfl
  | cons q r ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i

/-- An evaluated input not in `Ein`: the kernel's binary64 lies in the cell. -/
theorem hcpEvalIn_spec {kind : HKind} {near Ein : List (ℕ × ℕ)} {ev : List (ℕ × List (ℕ × ℕ))}
    (hok : hcpEvalOK kind near ev = true) {m : Mode} {W : HCPWords}
    (hrun : hcpEvalRun m W kind ev = true) (hs : hcpEvSame Ein ev = true)
    {p : ℕ × List (ℕ × ℕ)} (hp : p ∈ ev) (hn : (Ein.map Prod.fst).contains p.1 = false) :
    ∃ n, near.lookup (p.1 % 2 ^ 31) = some n ∧
      hcpInCellS (hcpNegW kind p.1) n (hcpKerM m W kind (BitVec.ofNat 32 p.1)) = true := by
  have hr := List.all_eq_true.1 hrun p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  have ho := List.all_eq_true.1 hok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
  have hsp := List.all_eq_true.1 hs p hp
  rw [hn, Bool.false_or] at hsp
  obtain ⟨-, ho⟩ := ho
  cases hl : near.lookup (p.1 % 2 ^ 31) with
  | none => rw [hl] at ho; exact absurd ho (by simp)
  | some n =>
    rw [hl] at ho
    refine ⟨n, rfl, ?_⟩
    rw [hr.1, getD_same hsp]
    exact List.all_eq_true.1 ho m (mem_allModes m)

/-- `F(t) ≥ 2^-149` from `t ≥ 2^-12`. -/
theorem hcpFunR_ge149 (kind : HKind) {t : ℝ} (h : 1 / 2 ^ 12 ≤ t) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ hcpFunR kind t := by
  have c : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 8192 := by norm_num
  cases kind
  · have := Real.self_le_sinh_iff.2 (le_trans (by norm_num) h)
    show _ ≤ Real.sinh t
    exact c.trans ((by linarith only [h] : (1 / 8192 : ℝ) ≤ t).trans this)
  · have := Real.one_le_cosh t
    show _ ≤ Real.cosh t
    exact c.trans ((by norm_num : (1 / 8192 : ℝ) ≤ 1).trans this)
  · show _ ≤ Real.tanh t
    have ha := Real.add_one_le_exp t
    have hb := Real.exp_pos (-t)
    have hab : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have ha2 : (1 + 1 / 2048 : ℝ) ≤ Real.exp t * Real.exp t := by
      have h0 : 0 ≤ t + 1 := by linarith only [h]
      have := mul_le_mul ha ha h0 (le_trans h0 ha)
      nlinarith only [this, h]
    have key : 1 / 8192 * Real.cosh t ≤ Real.sinh t := by
      rw [Real.cosh_eq, Real.sinh_eq]
      -- `8193·e^-t ≤ 8191·e^t`, from `e^t·e^t ≥ 1 + 2^-11` and `e^t·e^-t = 1`
      have hpos := Real.exp_pos t
      have : 8193 * Real.exp (-t) ≤ 8191 * Real.exp t := by
        by_contra hc
        push Not at hc
        have := mul_lt_mul_of_pos_left hc hpos
        nlinarith only [this, hab, ha2]
      linarith only [this]
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos t)]
    exact (mul_le_mul_of_nonneg_right c (Real.cosh_pos t).le).trans key

/-- The model's kernel at the word of `x` is the kernel on `|x|`, with the sign of `x`. -/
private theorem hcpKerM_eq' (m : Mode) (W : HCPWords) (kind : HKind) (x : Binary32) :
    hcpKerM m W kind (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) =
      hcpCoreM m W kind (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x))
        (hcpRedM m kind (extM m (ExecFloat.Binary.abs x))).1
        (hcpRedM m kind (extM m (ExecFloat.Binary.abs x))).2 := by
  have e1 : (ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat) : Binary32) =
      ExecFloat.Binary.abs x := by
    rw [← F32.toNatBits_abs, ExecFloat.Binary.ofNatBits_toNatBits]
  have e2 : decide ((0x7fffffff#32).toNat < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat) =
      decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) := by
    have e3 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
      F32.wordOf_toNat x
    have e4 : (0x7fffffff#32).toNat = 2 ^ 31 - 1 := rfl
    rw [e3, e4]
    simp only [decide_eq_decide]
    omega
  unfold hcpKerM
  simp only [e1, e2]

/-- A binary64 `z` of the sign of `F(x)` in the cell of `|F(x)|`: its ends are those of `F(x)`. -/
private theorem hcp_ends_z (m : Mode) (kind : HKind) {x : Binary32} (hx : F32.Fin32 x)
    (hx0 : F32.val x ≠ 0) (h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ hcpFunR kind |F32.val x|) {n : ℕ}
    (hv1 : F32.g25 n < hcpFunR kind |F32.val x|) (hv2 : hcpFunR kind |F32.val x| < F32.g25 (n + 1))
    {z : Binary64} (hz : hcpInCellS (hcpNegW kind (ExecFloat.Binary.toNatBits x)) n z = true) :
    F32.EnclX (F32.tail2FM m z).1 (F32.tail2FM m z).2.1 (hcpFunR kind (F32.val x)) := by
  obtain ⟨zf, -, zs, z1, z2, zmax⟩ := hcpInCellS_spec hz
  obtain ⟨habs, hsg⟩ := hcpFunR_abs kind hx0
  have hxs : F32.val x < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
    obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
    constructor
    · intro h; by_contra hc; have := s1 (by omega); linarith only [this, h]
    · intro h; exact lt_of_le_of_ne (s2 h) hx0
  refine F32.tail2M_enclX_cell_signed m (n := n) zf zmax (by rw [habs]; exact h149) ?_ z1 z2
    (by rw [habs]; exact hv1) (by rw [habs]; exact hv2)
  rw [zs, hsg, hxs, hcpNegW, Bool.and_eq_true, decide_eq_true_eq]

/-- **The kernel path, interval form**: for `2^-12 ≤ |x|` below the limit, the ends of the kernel's
binary64 (or of the one listed in `Ein`) are those of `F(x)` in `m`. -/
theorem hcp_main_in {W : HCPWords} {kind : HKind} {c1 c2 c3 c4 c5 c6 : ℚ} {E near Ein : List (ℕ × ℕ)}
    {ev : List (ℕ × List (ℕ × ℕ))} (h : HCPOK W kind c1 c2 c3 c4 c5 c6 E near ev)
    (hexc : hcpExcOK kind Ein near = true) (hcov : hcpCover near (ev.map Prod.fst ++ Ein.map Prod.fst) = true)
    (hs : hcpEvSame Ein ev = true)
    (hax : Mathri.TMD.HypCell (hcpFunR kind) 0x39800000 (hcpLim kind) near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < hcpLim kind) :
    F32.EnclX
      (F32.cpTail2FM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (hcpKerM m W kind (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1
      (F32.cpTail2FM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (hcpKerM m W kind (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).2.1
      (hcpFunR kind (F32.val x)) := by
  have hw := F32.bits32_lt x
  set a := ExecFloat.Binary.abs x with hadef
  have haf : F32.Fin32 a := F32.abs_fin hx
  have hav : F32.val a = |F32.val x| := F32.val_abs hx
  have hab : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.toNatBits_abs32 x
  have hA0 := hcp_word_lo hx hlo
  have hA1 := hcp_word_hi kind hx hhi
  have hx0 : F32.val x ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hA0; linarith only [hA0]
  have h149 := hcpFunR_ge149 kind hA0
  have hax' := hax a (by rw [hab]; exact hlo) (by rw [hab]; exact hhi)
  rw [hav, hab] at hax'
  have hFp := hcpFunR_pos kind (abs_pos.2 hx0)
  unfold F32.cpTail2FM
  cases hL : cpLook Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    simp only
    obtain ⟨p, hpE, hpu, hpz⟩ := cpLook_some' hL
    obtain ⟨hp32, n, hl, hz⟩ := hcpExcOK_spec hexc hpE
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32,
        eq_comm] at this
    rw [← hpx] at hl hz
    rw [hl] at hax'
    rw [← hpz]
    exact hcp_ends_z m kind hx hx0 h149 hax'.1 hax'.2 hz
  | none =>
    simp only
    have hnone := cpLook_none' hL
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
    | none =>
      rw [hl] at hax'
      obtain ⟨n, c1', c2'⟩ := hax'
      rw [hcpKerM_eq']
      obtain ⟨yf, ye⟩ := hcpKer_err m h.coeffs h.poly h.tab kind haf (by rw [hav]; exact hA0)
        (by rw [hav]; exact hA1) (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x))
      rw [hav] at ye
      set y := hcpCoreM m W kind (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x))
        (hcpRedM m kind (extM m a)).1 (hcpRedM m kind (extM m a)).2
      set Fa := hcpFunR kind |F32.val x|
      set s := hcpSgnK kind (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x))
      have hs' : s = 1 ∨ s = -1 := by
        simp only [s, hcpSgnK]; split
        · exact hcpSgn_cases _
        · exact Or.inl rfl
      have hya : |(|val y| - Fa)| ≤ 13 / 2 ^ 52 * Fa := by
        rcases hs' with hs' | hs'
        · rw [hs', one_mul] at ye
          have := abs_abs_sub_abs_le_abs_sub (val y) Fa
          rw [abs_of_pos hFp] at this
          exact this.trans ye
        · rw [hs', neg_one_mul] at ye
          have := abs_abs_sub_abs_le_abs_sub (val y) (-Fa)
          rw [abs_neg, abs_of_pos hFp] at this
          exact this.trans ye
      have hya' := abs_le.1 hya
      have hb : 13 / 2 ^ 52 * Fa < 1 / 2 ^ 48 * Fa := mul_lt_mul_of_pos_right (by norm_num) hFp
      have hsy : val y < 0 ↔ hcpFunR kind (F32.val x) < 0 := by
        obtain ⟨-, hsg⟩ := hcpFunR_abs kind hx0
        have hxs : F32.val x < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
          obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
          constructor
          · intro h; by_contra hc; have := s1 (by omega); linarith only [this, h]
          · intro h; exact lt_of_le_of_ne (s2 h) hx0
        have hye := abs_le.1 ye
        have hsF : s = -1 ↔ hcpFunR kind (F32.val x) < 0 := by
          rw [hsg, hxs]
          simp only [s, hcpSgnK]
          by_cases hw' : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x <;> cases kind.odd <;>
            simp [hcpSgn] <;> norm_num
        rw [← hsF]
        rcases hs' with hs' | hs'
        · rw [hs'] at hye ⊢
          constructor
          · intro h1; linarith only [hye.1, h1, hb, hFp]
          · intro h1; norm_num at h1
        · rw [hs'] at hye ⊢
          constructor
          · intro _; rfl
          · intro _; linarith only [hye.2, hb, hFp]
      have hmax : |val y| ≤ F32.maxR := by
        have hle := hcpFunR_le kind (abs_nonneg _) hA1
        rw [F32.maxR, F32.posMax_eq]
        have : 13 / 2 ^ 52 * Fa ≤ 13 / 2 ^ 52 * (2 ^ 128 - 2 ^ 107) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
        linarith only [hya'.2, hle, this]
      obtain ⟨habs, -⟩ := hcpFunR_abs kind hx0
      exact F32.tail2M_enclX_cell_signed m (n := n) yf hmax (by rw [habs]; exact h149) hsy
        (by linarith only [hya'.1, c1', hb]) (by linarith only [hya'.2, c2', hb])
        (by rw [habs]; linarith only [c1', hFp, hb])
        (by rw [habs]; linarith only [c2', show (0 : ℝ) < 1 / 2 ^ 48 * Fa by positivity])
    | some n =>
      rw [hl] at hax'
      obtain ⟨hv1, hv2⟩ := hax'
      obtain ⟨-, hk1, hk2⟩ := hcpCover_spec hcov hl
      have hmem : ExecFloat.Binary.toNatBits x ∈ ev.map Prod.fst ++ Ein.map Prod.fst := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h' | h'
        · rwa [Nat.mod_eq_of_lt h'] at hk1
        · have : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 := by
            omega
          rwa [← this] at hk2
      have hnin : (Ein.map Prod.fst).contains (ExecFloat.Binary.toNatBits x) = false := by
        rw [Bool.eq_false_iff]
        intro hc
        obtain ⟨p, hp, e⟩ : ∃ p ∈ Ein, p.1 = ExecFloat.Binary.toNatBits x := by simpa using hc
        exact hnone p hp (by rw [e])
      rcases List.mem_append.1 hmem with hm | hm
      · obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
        obtain ⟨n', hl', hz⟩ := hcpEvalIn_spec h.evalOK (h.run m) hs hp (by rw [hp1]; exact hnin)
        rw [hp1, hl] at hl'
        cases hl'
        rw [hp1] at hz
        exact hcp_ends_z m kind hx hx0 h149 hv1 hv2 hz
      · exact absurd (List.contains_iff_mem.2 hm) (by rw [hnin]; simp)

end Mathri.Sinh
