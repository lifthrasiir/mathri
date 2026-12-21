/-
`mathri_tgammaf_cr` (`Mathri.Tgamma.tgCRFn`) in every rounding mode, from the axiom
`Mathri.TMD.tgammaf_cell` and the checks of an instance (`TgCROK`):

* on the kernel's path (`onKer`): an exception's binary64, or the rounded kernel within
  `kerB(x)·|Γ(x)|` of `Γ(x)` (`Mathri.Tgamma.ker_spec`), so in the cell of `Γ(x)`
  (`Mathri.F32.isRound_of_cell_signed`). The exceptions are the inputs the axiom lists (each in its
  listed cell, of the sign of `Γ(x)`: `gnegW`) and the integers `1 … 14` (exactly `(n - 1)!`);
* on the other paths, `Mathri.Tgamma.off_spec`;
* `±0` give `±∞`, the negative integers and `-∞` NaN, `+∞` `+∞`, NaN NaN (`endsF`).
-/
module

public import Mathri.Tgamma.F32.Core
public import Mathri.Tgamma.F32.Cell
public import Mathri.Tgamma.F32.Ends
public import Mathri.Tgamma.F32.CR.TMD
public import Mathri.Tgamma.F32.Sign
public import Mathri.Tgamma.Spec
public import Mathri.F32.CellPoly
public import Mathri.F32.CellSign
import Mathri.Tgamma.F32.Path
import Mathri.Pow.F32.Word
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)
open Mathri.Real (TMod)
open Mathri.F32 (inf32 ninf32 zero32)
open Mathri.Pow (yIntW)

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- The words of the integers `1 … 14`, with their values. -/
def intWs : List (ℕ × ℕ) :=
  [(0x3f800000, 1), (0x40000000, 2), (0x40400000, 3), (0x40800000, 4), (0x40a00000, 5),
    (0x40c00000, 6), (0x40e00000, 7), (0x41000000, 8), (0x41100000, 9), (0x41200000, 10),
    (0x41300000, 11), (0x41400000, 12), (0x41500000, 13), (0x41600000, 14)]

/-- An exception's key is a word of the kernel's path without a pole. -/
def keyOK (w : ℕ) : Bool :=
  onKer (BitVec.ofNat 32 w) &&
    !(decide (2 ^ 31 ≤ w) && yIntW (BitVec.ofNat 32 w &&& 0x7fffffff#32))

/-- Every exception `(w, z)`: at an integer `n ≤ 14`, `z = (n - 1)!`; else `w` is listed in `near`
with a cell `n` that holds `|z|`, `z` of the sign of `Γ` at `w` (`gnegW`). -/
def tgExcOK (X near : List (ℕ × ℕ)) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) && keyOK p.1 &&
    match intWs.lookup p.1 with
    | some i => decodes p.2 (Nat.factorial (i - 1))
    | none =>
      match near.lookup p.1 with
      | some n => cpInCellS (gnegW p.1) n (f64w p.2)
      | none => false

/-- The listed inputs and the integers `1 … 14` are exceptions. -/
def tgCover (near X : List (ℕ × ℕ)) : Bool :=
  (near.map Prod.fst ++ intWs.map Prod.fst).all fun w => (X.map Prod.fst).contains w

/-- The checks of one instance of `mathri_tgammaf_cr`, beside the axiom. -/
structure TgCROK (W : TgWords) (cs : List ℚ) (E : ℚ) (G : TMod) (X near : List (ℕ × ℕ)) :
    Prop where
  poly : PolyOK W cs E
  tiny : TinyOK G
  ends : EndsOK cs E
  cover : tgCover near X = true
  excOK : tgExcOK X near = true

/-! ## The integers -/

private theorem intWs_ok : intWs.all (fun p => F32.decodes p.1 p.2 && decide (2 ^ 23 ≤ p.1) &&
    decide (p.1 < 2 ^ 31) && decide (1 ≤ p.2 ∧ p.2 ≤ 14)) = true := by decide +kernel

private theorem intWs_all : ∀ i : ℕ, 1 ≤ i → i ≤ 14 → ∃ p ∈ intWs, p.2 = i := by decide

/-- `(w, i)` listed: the binary32 of `w` is `i`. -/
private theorem intWs_val {p : ℕ × ℕ} (hp : p ∈ intWs) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits p.1 : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits p.1 : Binary32) = p.2 ∧ 2 ^ 23 ≤ p.1 ∧ p.1 < 2 ^ 31 ∧
      1 ≤ p.2 ∧ p.2 ≤ 14 := by
  have h := List.all_eq_true.1 intWs_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, h1⟩, h2⟩, h3, h4⟩ := h
  obtain ⟨f, v⟩ := F32.of_decodes hd
  exact ⟨f, by rw [v]; push_cast; rfl, h1, h2, h3, h4⟩

/-- A binary32 `x = i` (`1 ≤ i ≤ 14`) has the listed word. -/
private theorem int_word {x : Binary32} (hx : F32.Fin32 x) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 14)
    (hv : F32.val x = i) : ∃ p ∈ intWs, p.1 = ExecFloat.Binary.toNatBits x ∧ p.2 = i := by
  obtain ⟨p, hp, hpi⟩ := intWs_all i hi1 hi2
  obtain ⟨pf, pv, p1, p2, -, -⟩ := intWs_val hp
  refine ⟨p, hp, ?_, hpi⟩
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits p.1 : Binary32) = p.1 := by
    exact F32.toNatBits_ofNatBits32 _ (by omega)
  have hwa := F32.abs_val_word pf (by rw [hb]; omega)
  rw [pv, hb, Nat.mod_eq_of_lt p2, hpi, abs_of_pos (by exact_mod_cast hi1)] at hwa
  have hc := F32.word_cmp32 hx (c := p.1) p1
  rw [← hwa, hv, abs_of_pos (by exact_mod_cast hi1)] at hc
  have hxp : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    obtain ⟨-, hs2, -, -⟩ := F32.val_word_sign x hx
    by_contra h; push Not at h; have := hs2 h; rw [hv] at this
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    linarith
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) p.1 with h | h | h
  · exact absurd (hc.1 h) (lt_irrefl _)
  · rw [← h, Nat.mod_eq_of_lt hxp]
  · exact absurd (hc.2.2 h) (lt_irrefl _)

private theorem lookup_some {l : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ l) :
    ∃ v, l.lookup p.1 = some v := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    by_cases h : p.1 = q.1
    · exact ⟨q.2, by simp [List.lookup, h]⟩
    · rcases List.mem_cons.1 hp with rfl | hp'
      · exact absurd rfl h
      · obtain ⟨v, hv⟩ := ih hp'
        exact ⟨v, by simp only [List.lookup, show (p.1 == q.1) = false from beq_false_of_ne h]; exact hv⟩

/-! ## The kernel's path -/

/-- **The kernel's path, an input no exception lists**: the binary64 to round and `Γ(x)` lie
strictly inside one cell, with one sign. -/
theorem tgCR_ker_cell {W : TgWords} {cs : List ℚ} {E : ℚ} {G : TMod} {X near : List (ℕ × ℕ)}
    (h : TgCROK W cs E G X near) (hax : Mathri.TMD.TgammafCell near) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (hk : onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = true)
    (hnotX : ∀ p ∈ X, p.1 ≠ ExecFloat.Binary.toNatBits x) :
    ∃ n, CellOK n (coreM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
      (Real.Gamma (F32.val x)) := by
  set F := Real.Gamma (F32.val x) with hFd
  obtain ⟨⟨d1, d2, d3, d4⟩, yf, ye, ydom⟩ := ker_spec m W h.poly h.tiny h.ends hx hreg hk
  have hF0 : F ≠ 0 := _root_.Real.Gamma_ne_zero hreg
  have hFa : 0 < |F| := abs_pos.2 hF0
  have hsg := gamma_neg_word hx hreg
  -- not an integer `1 … 14` unless listed in `intWs`
  have hint : intWs.lookup (ExecFloat.Binary.toNatBits x) = none →
      ∀ n : ℕ, 1 ≤ n → n ≤ 14 → F32.val x ≠ n := by
    intro hl n h1 h2 hv
    obtain ⟨p, hp, hp1, -⟩ := int_word hx h1 h2 hv
    obtain ⟨v, hv'⟩ := lookup_some hp
    rw [hp1, hl] at hv'; simp at hv'
  have hcov : ∀ w ∈ near.map Prod.fst ++ intWs.map Prod.fst,
      ∃ p ∈ X, p.1 = w := by
    intro w hw'
    have := List.all_eq_true.1 h.cover w hw'
    simp only [List.contains_iff_mem, List.mem_map] at this
    exact this
  have hl : ∀ l : List (ℕ × ℕ), (∀ q ∈ l, q.1 ∈ near.map Prod.fst ++ intWs.map Prod.fst) →
      l.lookup (ExecFloat.Binary.toNatBits x) = none := by
    intro l hlq
    cases hl : l.lookup (ExecFloat.Binary.toNatBits x) with
    | none => rfl
    | some v =>
      obtain ⟨p, hp, hpx⟩ := hcov _ (hlq _ (mem_of_lookup hl))
      exact absurd hpx (hnotX p hp)
  have hn : near.lookup (ExecFloat.Binary.toNatBits x) = none :=
    hl near fun q hq => List.mem_append_left _ (List.mem_map_of_mem hq)
  have hi : intWs.lookup (ExecFloat.Binary.toNatBits x) = none :=
    hl intWs fun q hq => List.mem_append_right _ (List.mem_map_of_mem hq)
  have hc := hax x hx d1 d2 d3 hreg (hint hi) d4
  rw [hn] at hc
  obtain ⟨n, h1, h2⟩ := hc
  set y := coreM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  have hB : Mathri.TMD.tgB (F32.val x) = kerB (F32.val x) := rfl
  rw [hB] at h1 h2
  have hb0 : 0 ≤ kerB (F32.val x) := by unfold kerB; split_ifs <;> norm_num
  have hb1 : kerB (F32.val x) ≤ 1 / 2 ^ 46 := by unfold kerB; split_ifs <;> norm_num
  have hbF : kerB (F32.val x) * |F| ≤ 1 / 2 ^ 46 * |F| := mul_le_mul_of_nonneg_right hb1 hFa.le
  have hya : |F| - kerB (F32.val x) * |F| ≤ |val y| ∧
      |val y| ≤ |F| + kerB (F32.val x) * |F| := by
    constructor
    · have := abs_sub_abs_le_abs_sub F (val y)
      have h2 : |F - val y| = |val y - F| := abs_sub_comm _ _
      linarith only [ye, this, h2]
    · have := abs_sub_abs_le_abs_sub (val y) F; linarith only [ye, this]
  have hsm : 0 ≤ kerB (F32.val x) * |F| := mul_nonneg hb0 hFa.le
  have hlt : kerB (F32.val x) * |F| < |F| := by
    have : 1 / 2 ^ 46 * |F| < |F| := by
      have : (1 : ℝ) / 2 ^ 46 < 1 := by norm_num
      nlinarith
    linarith only [hbF, this]
  have hy0 : val y ≠ 0 := by
    intro hy; rw [hy, abs_zero] at hya; linarith only [hya.1, hlt]
  have hys : val y < 0 ↔ F < 0 := by
    have hd := abs_le.1 (show |val y - F| ≤ |F| from ye.trans hlt.le)
    constructor
    · intro hy; by_contra hF; push Not at hF
      rw [abs_of_nonneg hF] at hlt ye
      have := abs_le.1 ye; linarith only [this.1, hy, hlt]
    · intro hF
      rw [abs_of_neg hF] at hlt ye
      have := abs_le.1 ye; linarith only [this.2, hF, hlt]
  have hmax : |val y| ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    have : |F| + kerB (F32.val x) * |F| ≤
        (2 ^ 128 - 2 ^ 105) + 1 / 2 ^ 46 * (2 ^ 128 - 2 ^ 105) := by
      have := mul_le_mul_of_nonneg_left ydom (show (0 : ℝ) ≤ 1 / 2 ^ 46 by norm_num)
      linarith only [ydom, hbF, this]
    linarith only [hya.2, this]
  exact ⟨n, yf, hy0, hys, hmax, by linarith only [hya.1, h1], by linarith only [hya.2, h2],
    by linarith only [h1, hsm], by linarith only [h2, hsm]⟩

/-- **The kernel's path, an input an exception lists**: the exception's binary64 lies in the cell
of `Γ(x)` with its sign, or `x` is an integer `i ≤ 14` and it is `(i - 1)! = Γ(x)`. -/
theorem tgCR_exc_cell {W : TgWords} {cs : List ℚ} {E : ℚ} {G : TMod} {X near : List (ℕ × ℕ)}
    (h : TgCROK W cs E G X near) (hax : Mathri.TMD.TgammafCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (hk : onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = true) {p : ℕ × ℕ} (hpE : p ∈ X)
    (hpx : ExecFloat.Binary.toNatBits x = p.1) :
    (∃ n, CellOK n (f64w p.2) (Real.Gamma (F32.val x))) ∨
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ 14 ∧ F32.val x = i ∧ Fin64 (f64w p.2) ∧
        val (f64w p.2) = Real.Gamma (F32.val x) ∧
        Real.Gamma (F32.val x) = (Nat.factorial (i - 1) : ℝ) := by
  set F := Real.Gamma (F32.val x) with hFd
  obtain ⟨⟨d1, d2, d3, d4⟩, -, -, -⟩ := ker_spec .nearest W h.poly h.tiny h.ends hx hreg hk
  have hsg := gamma_neg_word hx hreg
  have hint : intWs.lookup (ExecFloat.Binary.toNatBits x) = none →
      ∀ n : ℕ, 1 ≤ n → n ≤ 14 → F32.val x ≠ n := by
    intro hl n h1 h2 hv
    obtain ⟨p, hp, hp1, -⟩ := int_word hx h1 h2 hv
    obtain ⟨v, hv'⟩ := lookup_some hp
    rw [hp1, hl] at hv'; simp at hv'
  have hp := List.all_eq_true.1 h.excOK p hpE
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨-, hpc⟩ := hp
  rw [← hpx] at hpc
  cases hi : intWs.lookup (ExecFloat.Binary.toNatBits x) with
  | some i =>
    rw [hi] at hpc
    -- an integer: exactly `(i - 1)!`
    have hmem := mem_of_lookup hi
    obtain ⟨-, iv, -, -, i1, i14⟩ := intWs_val hmem
    have hxv : F32.val x = i := by
      have : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
        (ExecFloat.Binary.ofNatBits_toNatBits x).symm
      rw [this]; exact iv
    obtain ⟨zf, zv⟩ := of_decodes hpc
    have hG : F = (Nat.factorial (i - 1) : ℝ) := by
      rw [hFd, hxv, show ((i : ℕ) : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub i1]; push_cast; ring, _root_.Real.Gamma_nat_eq_factorial]
    have hz : val (f64w p.2) = F := by rw [hG]; unfold f64w; rw [zv]; push_cast; rfl
    exact Or.inr ⟨i, i1, i14, hxv, zf, hz, hG⟩
  | none =>
    rw [hi] at hpc
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc
      have hc := hax x hx d1 d2 d3 hreg (hint hi) d4
      rw [hl] at hc
      obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
      obtain ⟨hv1, hv2⟩ := hc
      have hz0 : val (f64w p.2) ≠ 0 := by
        intro hz; rw [hz, abs_zero] at z1
        exact absurd z1 (not_lt.2 (g25_nonneg n))
      exact Or.inl ⟨n, zf, hz0, zs.trans hsg.symm, zmax, z1, z2, hv1, hv2⟩

/-- **The kernel's path**: the exceptions around the rounded kernel give the rounding of `Γ(x)`. -/
theorem tgCR_ker {W : TgWords} {cs : List ℚ} {E : ℚ} {G : TMod} {X near : List (ℕ × ℕ)}
    (h : TgCROK W cs E G X near) (hax : Mathri.TMD.TgammafCell near) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (hk : onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = true) :
    F32.IsRound m (Real.Gamma (F32.val x))
      (cpExc m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (rndM m (coreM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  rcases cpExc_cases m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (rndM m (coreM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))
    with ⟨hk', hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk']
    obtain ⟨n, hn⟩ := tgCR_ker_cell h hax m hx hreg hk fun p hp hpx =>
      hnone p hp (by rw [hpx])
    exact isRound_of_cellOK m hn
  · -- an exception
    rw [hres]
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have hp := List.all_eq_true.1 h.excOK p hpE
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hp32 := hp.1.1
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        Nat.mod_eq_of_lt hp32] at this
    rcases tgCR_exc_cell h hax hx hreg hk hpE hpx with ⟨n, hn⟩ | ⟨i, i1, i14, -, zf, hz, hG⟩
    · exact isRound_of_cellOK m hn
    · have hfac : (Nat.factorial (i - 1) : ℝ) ≤ 6227020800 := by
        have : Nat.factorial (i - 1) ≤ Nat.factorial 13 := Nat.factorial_le (by omega)
        have h13 : Nat.factorial 13 = 6227020800 := by decide
        exact_mod_cast h13 ▸ this
      have hfp : (0 : ℝ) < Nat.factorial (i - 1) := by exact_mod_cast Nat.factorial_pos _
      exact rndM_isRound m zf (by rw [hz, hG]; exact hfp)
        (by rw [hz, hG, F32.maxR, F32.posMax_eq]; linarith only [hfac])
        (by rw [hG]; exact hfp) (by rw [hz])

/-! ## The other paths and the ends -/

/-- A key is no word off the kernel's path. -/
private theorem cpExc_off {X near : List (ℕ × ℕ)} (hX : tgExcOK X near = true) (m : Mode)
    (ux : BitVec 32) (hk : onKer ux = false) (r : Binary32) : cpExc m X ux r = r := by
  rcases cpExc_cases m X ux r with ⟨h, -⟩ | ⟨p, hp, hpu, -⟩
  · exact h
  · exfalso
    have := List.all_eq_true.1 hX p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨-, hko⟩, -⟩ := this
    unfold keyOK at hko
    rw [Bool.and_eq_true, ← hpu, hk] at hko
    exact Bool.false_ne_true hko.1

/-- A key is no pole. -/
private theorem cpExc_pole {X near : List (ℕ × ℕ)} (hX : tgExcOK X near = true) (m : Mode)
    (ux : BitVec 32) (hs : 0x80000000 ≤ ux.toNat) (hi : yIntW (ux &&& 0x7fffffff#32) = true)
    (r : Binary32) : cpExc m X ux r = r := by
  rcases cpExc_cases m X ux r with ⟨h, -⟩ | ⟨p, hp, hpu, -⟩
  · exact h
  · exfalso
    have := List.all_eq_true.1 hX p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨hp32, hko⟩, -⟩ := this
    unfold keyOK at hko
    rw [← hpu] at hko
    have hux : ux.toNat = p.1 := by rw [hpu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      at hko
    rcases hko.2 with h | h
    · omega
    · rw [hi] at h; exact Bool.noConfusion h

/-- **Every finite non-pole input**: the program's result in the mode `m` is the rounding of
`Γ(x)` in `m`. -/
theorem tgCRF_isRound {W : TgWords} {cs : List ℚ} {E : ℚ} {G : TMod} {X near : List (ℕ × ℕ)}
    (h : TgCROK W cs E G X near) (hax : Mathri.TMD.TgammafCell near) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    F32.IsRound m (Real.Gamma (F32.val x)) (tgCRF m W X x) := by
  unfold tgCRF
  dsimp only
  rw [endsF_reg hx hreg]
  cases hk : onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · rw [cpExc_off h.excOK m _ hk]
    exact off_spec m W h.poly h.ends hx hreg hk
  · exact tgCR_ker h hax m hx hreg hk

/-- **The ends**: NaN, `±0`, `±∞` and the negative integers. -/
theorem tgCRF_ends {W : TgWords} {X near : List (ℕ × ℕ)} (hX : tgExcOK X near = true) (m : Mode) :
    TgammaEnds32 (tgCRF m W X) := by
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩
  · unfold tgCRF; dsimp only
    rw [cpExc_off hX m _ (onKer_nan hx)]; exact endsF_nan hx _
  · unfold tgCRF; dsimp only
    rw [cpExc_off hX m _ (by decide)]; exact endsF_zero.1 _
  · unfold tgCRF; dsimp only
    rw [cpExc_off hX m _ (by decide)]; exact endsF_zero.2.1 _
  · unfold tgCRF; dsimp only
    rw [cpExc_off hX m _ (by decide)]; exact endsF_zero.2.2.1 _
  · unfold tgCRF; dsimp only
    rw [cpExc_off hX m _ (by decide)]; exact endsF_zero.2.2.2 _
  · obtain ⟨hs, hi⟩ := pole_word hx hn hv
    unfold tgCRF; dsimp only
    rw [cpExc_pole hX m _ hs hi]; exact endsF_pole hx hn hv _

/-- **`mathri_tgammaf_cr` in every mode**, from the checks and the axiom's statement. -/
theorem tgCRFn_spec {W : TgWords} {cs : List ℚ} {E : ℚ} {G : TMod} {X near : List (ℕ × ℕ)}
    (h : TgCROK W cs E G X near) (hax : Mathri.TMD.TgammafCell near) {H : ExHash}
    (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    TgammaSpec32RM m ((tgCRFn W X H name).runM m) := by
  rw [show (tgCRFn W X H name).runM m = tgCRF m W X from funext (tgCRFn_runM m W hH name)]
  exact ⟨fun x hx hreg => tgCRF_isRound h hax m hx hreg, tgCRF_ends h.excOK m⟩

end Mathri.Tgamma
