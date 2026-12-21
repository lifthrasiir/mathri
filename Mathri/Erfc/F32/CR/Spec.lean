/-
`mathri_erfcf_cr` (`Mathri.Erfc.erfcCRFn`) in every rounding mode, from the axiom
`Mathri.TMD.erfcf_cell` and the checks of an instance (`ErfcCROK`):

* for `2^-26 ≤ |x|` and `-0x1.f64p1 < x < 10.0625`, an exception's binary64 (`erfcExcOK`: in the
  cell that the axiom lists for `x`), and otherwise the rounded kernel, within `2^-49·erfc x` of
  `erfc x` (`Mathri.Erfc.small_spec`, `pos_spec`, `neg_spec`), so in the cell of `erfc x`
  (`Mathri.CellPoly.isRound_of_cell`);
* for `0 < |x| < 2^-26`, `rnd(1 ∓ 2^-40)`: `erfc x` lies in the cell below or above `1`
  (`Mathri.Erfc.erfc_near0`);
* from `10.0625` on, `rnd(2^-200)`, in the first cell `(0, 2^-150)` with `erfc x`
  (`Mathri.Erfc.erfc_tiny32`); up to `-0x1.f64p1`, `rnd(2 - 2^-39)`, in the cell `(2 - 2^-24, 2)`
  with `erfc x = 1 + erf |x|` (`Mathri.Erf.erf_big32`);
* `±0` give `1` (checked by evaluation in each mode), NaN NaN, `+∞` `+0`, `-∞` `2`.
-/
module

public import Mathri.Erfc.F32.Kernel
public import Mathri.Erfc.F32.Range
public import Mathri.Erfc.F32.CR.TMD
public import Mathri.Erfc.Spec
public import Mathri.F32.CellPoly
import Mathri.Erf.F32.Range
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.IR (Mode ExHash)
open Mathri.F32 (inf32 ninf32)
open Mathri.Erfc.F32.Data (words)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- Every exception `(w, z)` is a binary32 word listed in `near` with a cell `n` that holds `z`. -/
def erfcExcOK (X near : List (ℕ × ℕ)) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => cpInCell n (f64w p.2)
    | none => false

/-- Every listed input is an exception. -/
def erfcCover (near X : List (ℕ × ℕ)) : Bool :=
  near.all fun p => (X.map Prod.fst).contains p.1

/-- Every listed word is in the axiom's range: `2^-26 ≤ |x|`, `x < 10.0625` for `x > 0` and
`|x| < 0x1.f64p1` for `x < 0`. -/
def erfcNearOK (near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (0x32800000 ≤ p.1 % 2 ^ 31) &&
    (decide (p.1 < 0x41210000) || (decide (2 ^ 31 ≤ p.1) && decide (p.1 < 2 ^ 31 + 0x407b2000)))

/-- The checks of one instance of `mathri_erfcf_cr`, beside the axiom and the kernel's, for the
Horner scheme `HM` and `e^X` by `EF`. -/
structure ErfcCROKG (HM : Mode → Binary64 → List Nat → Binary64)
    (EF : List (BitVec 64) → Mode → Binary64 →
    Binary64) (X near : List (ℕ × ℕ)) : Prop where
  nearOK : erfcNearOK near = true
  cover : erfcCover near X = true
  excOK : erfcExcOK X near = true
  zeros : ∀ m : Mode,
    erfcCRG HM EF m Erf.F32.Data.words T512 words X (ExecFloat.Binary.ofNatBits 0) = one32 ∧
    erfcCRG HM EF m Erf.F32.Data.words T512 words X (ExecFloat.Binary.ofNatBits 0x80000000) =
      one32

/-- The checks of one instance of `mathri_erfcf_cr`, beside the axiom and the kernel's. -/
abbrev ErfcCROK (X near : List (ℕ × ℕ)) : Prop :=
  ErfcCROKG Mathri.Exp10m1.hornerM Exp.expE X near

/-! ## The kernel path -/

/-- The sign of a finite binary32 from its word. -/
private theorem neg_iff_word {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.val x < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
  obtain ⟨h1, h2, -, -⟩ := F32.val_word_sign x hx
  constructor
  · intro h; by_contra h'; have := h1 (by omega); linarith only [h, this]
  · intro h; exact lt_of_le_of_ne (h2 h) h0

/-- The magnitude's word as a `BitVec`. -/
private theorem mask_eq (w : ℕ) (hw : w < 2 ^ 32) :
    BitVec.ofNat 32 w &&& 0x7fffffff#32 = BitVec.ofNat 32 (w % 2 ^ 31) := by
  apply BitVec.eq_of_toNat_eq
  rw [F32.word_abs_toNat _ hw, BitVec.toNat_ofNat]
  omega

/-- `|x|` against a word bound. -/
private theorem abs_lt_word {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) {v : ℝ}
    (hv : F32.wordAbs32 c = v) (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < c) : |F32.val x| < v :=
  hv ▸ (F32.word_cmp32 hx hc).1 h

private theorem le_abs_word {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) {v : ℝ}
    (hv : F32.wordAbs32 c = v) (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : v ≤ |F32.val x| := by
  have hcmp := F32.word_cmp32 hx hc
  rw [hv] at hcmp
  rcases Nat.lt_or_ge c (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact (hcmp.2.2 h').le
  · exact (hcmp.2.1 (by omega)).ge

private theorem wa_near0 : F32.wordAbs32 0x32800000 = 1 / 2 ^ 26 := by
  unfold F32.wordAbs32; norm_num
private theorem wa_small : F32.wordAbs32 0x3ee00000 = 7 / 16 := by unfold F32.wordAbs32; norm_num
private theorem wa_tiny : F32.wordAbs32 0x41210000 = 161 / 16 := by unfold F32.wordAbs32; norm_num
private theorem wa_big : F32.wordAbs32 0x407b2000 = 2009 / 512 := by unfold F32.wordAbs32; norm_num

/-- **The kernel's value**, for `2^-26 ≤ |x|` and `-0x1.f64p1 < x < 10.0625`. -/
theorem val_specG {HM : Mode → Binary64 → List Nat → Binary64}
    {EF : List (BitVec 64) → Mode → Binary64 → Binary64}
    (hHM : Erf.HornerErr HM)
    (hEF : ∀ (m : Mode) {x : Binary64}, Fin64 x → |val x| < 690 → Fin64 (EF T512 m x) ∧
      |val (EF T512 m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
        (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x))
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hlo : 0x32800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hin : (ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x < wTiny) ∨
      (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < Erf.wBig)) :
    Fin64 (erfcValG HM EF m Erf.F32.Data.words T512 words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (erfcValG HM EF m Erf.F32.Data.words T512 words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - erfc (F32.val x)| ≤
        1 / 2 ^ 49 * erfc (F32.val x) := by
  have hw := F32.bits32_lt x
  set w := ExecFloat.Binary.toNatBits x with hwd
  unfold erfcValG
  dsimp only
  rw [mask_eq w hw]
  have hsub : (BitVec.ofNat 32 (w % 2 ^ 31) - 1#32).toNat = w % 2 ^ 31 - 1 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have : w % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
    omega
  rw [hsub, ite_eq_right (by unfold wNear0; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega : w % 2 ^ 31 < 2 ^ 32)]
  rcases hin with ⟨hp, ht⟩ | ⟨hn, hb⟩
  · have hxp : 0 < F32.val x := by
      have := (F32.val_word_sign x hx).1 hp; exact lt_of_le_of_ne this (Ne.symm h0)
    rw [ite_eq_left (by omega : w < 0x80000000), Nat.mod_eq_of_lt hp]
    by_cases hs : w < Erf.wSmall
    · rw [ite_eq_left hs]
      exact small_specH hHM m hx hxp hs
    · rw [ite_eq_right hs, ite_eq_left ht]
      exact pos_specH hHM hEF m hx hxp (by unfold Erf.wSmall at hs; omega) ht
  · have hxn : F32.val x < 0 := (neg_iff_word hx h0).2 hn
    rw [ite_eq_right (by omega : ¬ w < 0x80000000), ite_eq_left hb]
    exact neg_specH hHM m hx hxn hb

/-- **The kernel path**: the exceptions around the rounded kernel give the rounding of `erfc x`. -/
theorem erfcCR_mainG {HM : Mode → Binary64 → List Nat → Binary64}
    {EF : List (BitVec 64) → Mode → Binary64 → Binary64}
    (hHM : Erf.HornerErr HM)
    (hEF : ∀ (m : Mode) {x : Binary64}, Fin64 x → |val x| < 690 → Fin64 (EF T512 m x) ∧
      |val (EF T512 m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
        (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x))
    {X near : List (ℕ × ℕ)} (h : ErfcCROKG HM EF X near) (hax : Mathri.TMD.ErfcfCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hlo : 0x32800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hin : (ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x < wTiny) ∨
      (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < Erf.wBig)) :
    F32.IsRound m (erfc (F32.val x))
      (cpExc m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (rndM m (erfcValG HM EF m Erf.F32.Data.words T512 words
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) := by
  set F := erfc (F32.val x) with hFd
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hF0 : 0 < F := erfc_pos _
  have hF2 : F < 2 := erfc_lt_two _
  have hmaxF : F + F ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; have : (4 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith
  -- the range of the axiom
  have hr1 : -(2009 / 512) < F32.val x := by
    rcases hin with ⟨hp, -⟩ | ⟨-, hb⟩
    · have := (F32.val_word_sign x hx).1 hp; linarith
    · have := abs_lt_word hx (by norm_num) wa_big hb
      exact (abs_lt.1 this).1
  have hr2 : F32.val x < 161 / 16 := by
    rcases hin with ⟨hp, ht⟩ | ⟨hn, -⟩
    · have := abs_lt_word hx (by norm_num) wa_tiny
        (by rw [Nat.mod_eq_of_lt hp]; unfold wTiny at ht; exact ht)
      exact (abs_lt.1 this).2
    · have := (F32.val_word_sign x hx).2.1 hn; linarith
  have hc := hax x hx (le_abs_word hx (by norm_num) wa_near0 hlo) hr1 hr2
  rcases cpExc_cases m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (rndM m (erfcValG HM EF m Erf.F32.Data.words T512 words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))
    with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    have hl : near.lookup (ExecFloat.Binary.toNatBits x) = none := by
      cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none => rfl
      | some v =>
        have hm := mem_of_lookup hl
        have := List.all_eq_true.1 h.cover _ hm
        simp only [List.contains_iff_mem, List.mem_map] at this
        obtain ⟨p, hp, hp1⟩ := this
        exact absurd (by rw [hp1]) (hnone p hp)
    rw [hl] at hc
    obtain ⟨n, h1, h2⟩ := hc
    obtain ⟨hyf, hyF⟩ := val_specG hHM hEF m hx h0 hlo hin
    set y := erfcValG HM EF m Erf.F32.Data.words T512 words
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    obtain ⟨hy1, hy2⟩ := abs_le.1 hyF
    have hsm : 0 ≤ 1 / 2 ^ 49 * F := by positivity
    have hsm' : 1 / 2 ^ 49 * F ≤ F := mul_le_of_le_one_left hF0.le (by norm_num)
    exact isRound_of_cell m hyf (by linarith only [hy2, hsm', hmaxF]) (by linarith only [hy1, h1])
      (by linarith only [hy2, h2]) (by linarith only [h1, hsm]) (by linarith only [h2, hsm])
  · -- an exception
    rw [hres]
    have hp := List.all_eq_true.1 h.excOK p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32] at this
    rw [← hpx] at hpc
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc
      rw [hl] at hc
      obtain ⟨zf, z1, z2, zmax⟩ := cpInCell_spec hpc
      exact isRound_of_cell m zf zmax z1 z2 hc.1 hc.2

/-! ## The shell -/

/-- `rnd(z)` for a binary64 word `wz` of value `q` in the cell `n` of `erfc x`. -/
private theorem shell_isRound (m : Mode) {wz : ℕ} {q : ℚ} (hd : decodes wz q = true) (n : ℕ)
    (hq1 : F32.g25 n < q) (hq2 : (q : ℝ) < F32.g25 (n + 1)) (hqm : (q : ℝ) ≤ 2) {v : ℝ}
    (hv1 : F32.g25 n < v) (hv2 : v < F32.g25 (n + 1)) : F32.IsRound m v (rndM m (f64w wz)) := by
  obtain ⟨zf, zv⟩ := of_decodes hd
  have zv' : val (f64w wz) = q := zv
  refine isRound_of_cell m zf ?_ (by rw [zv']; exact hq1) (by rw [zv']; exact hq2) hv1 hv2
  rw [zv', F32.maxR, F32.posMax_eq]
  have : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
  linarith

/-- **Near `0`**: for `0 < |x| < 2^-26`, `rnd(1 ∓ 2^-40)` rounds like `erfc x`. -/
theorem erfc_near0_isRound (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hs : |F32.val x| < 1 / 2 ^ 26) :
    F32.IsRound m (erfc (F32.val x))
      (rndM m (if ExecFloat.Binary.toNatBits x < 0x80000000 then f64w Erf.wOneM
        else f64w wOneP)) := by
  obtain ⟨hpos, hneg⟩ := erfc_near0 hs
  by_cases hw : ExecFloat.Binary.toNatBits x < 0x80000000
  · rw [ite_eq_left hw]
    have hxp : 0 < F32.val x := lt_of_le_of_ne ((F32.val_word_sign x hx).1 (by omega)) (Ne.symm h0)
    obtain ⟨b1, b2⟩ := hpos hxp
    have g1 : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
    have g2 : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by unfold F32.g25; norm_num
    exact shell_isRound m (q := 1 - 1 / 2 ^ 40) (by decide +kernel) _ (by rw [g1]; norm_num)
      (by rw [g2]; norm_num) (by norm_num) (by rw [g1]; exact b1) (by rw [g2]; exact b2)
  · rw [ite_eq_right hw]
    have hxn : F32.val x < 0 := (neg_iff_word hx h0).2 (by omega)
    obtain ⟨b1, b2⟩ := hneg hxn
    have g1 : F32.g25 (127 * 2 ^ 24) = 1 := by unfold F32.g25; norm_num
    have g2 : F32.g25 (127 * 2 ^ 24 + 1) = 1 + 1 / 2 ^ 24 := by unfold F32.g25; norm_num
    exact shell_isRound m (q := 1 + 1 / 2 ^ 40) (by unfold wOneP; decide +kernel) _
      (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num) (by rw [g1]; exact b1)
      (by rw [g2]; exact b2)

/-- **From `10.0625` on**: `rnd(2^-200)` rounds like `erfc x`. -/
theorem erfc_tiny_isRound (m : Mode) {x : Binary32} (hb : 161 / 16 ≤ F32.val x) :
    F32.IsRound m (erfc (F32.val x)) (rndM m (f64w wTiny64)) := by
  obtain ⟨b1, b2⟩ := erfc_tiny32 hb
  have g1 : F32.g25 0 = 0 := by unfold F32.g25; norm_num
  have g2 : F32.g25 (0 + 1) = 1 / 2 ^ 150 := by unfold F32.g25; norm_num
  exact shell_isRound m (q := 1 / 2 ^ 200) (by unfold wTiny64; decide +kernel) 0
    (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num) (by rw [g1]; exact b1)
    (by rw [g2]; exact b2)

/-- **Up to `-0x1.f64p1`**: `rnd(2 - 2^-39)` rounds like `erfc x`. -/
theorem erfc_big_isRound (m : Mode) {x : Binary32} (hb : F32.val x ≤ -(2009 / 512)) :
    F32.IsRound m (erfc (F32.val x)) (rndM m (f64w wTwoM)) := by
  obtain ⟨b1, b2⟩ := Erf.erf_big32 (x := -F32.val x) (by linarith)
  have e : erfc (F32.val x) = 1 + erf (-F32.val x) := by unfold erfc; rw [erf_neg]; ring
  have g1 : F32.g25 (2 ^ 31 - 1) = 2 - 1 / 2 ^ 24 := by unfold F32.g25; norm_num
  have g2 : F32.g25 (2 ^ 31 - 1 + 1) = 2 := by unfold F32.g25; norm_num
  rw [e]
  exact shell_isRound m (q := 2 - 1 / 2 ^ 39) (by unfold wTwoM; decide +kernel) _
    (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num)
    (by rw [g1]; linarith only [b1]) (by rw [g2]; linarith only [b2])

/-- An unlisted word is not an exception. -/
private theorem exc_none {X near : List (ℕ × ℕ)} (h : erfcExcOK X near =
    true) (m : Mode) {w : ℕ}
    (hw : w < 2 ^ 32) (hl : near.lookup w = none) (k : Binary32) :
    cpExc m X (BitVec.ofNat 32 w) k = k := by
  rcases cpExc_cases m X (BitVec.ofNat 32 w) k with ⟨hk, -⟩ | ⟨p, hpE, hpu, -⟩
  · exact hk
  · have hp := List.all_eq_true.1 h p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : w = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32] at this
    rw [← hpx, hl] at hpc
    exact absurd hpc (by simp)

/-- A word outside the axiom's range is not listed. -/
private theorem lookup_none {near : List (ℕ × ℕ)} (h : erfcNearOK near = true) {w : ℕ}
    (hout : ¬ (0x32800000 ≤ w % 2 ^ 31 ∧
      (w < 0x41210000 ∨ (2 ^ 31 ≤ w ∧ w < 2 ^ 31 + 0x407b2000)))) :
    near.lookup w = none := by
  cases hl : near.lookup w with
  | none => rfl
  | some n =>
    have := List.all_eq_true.1 h _ (mem_of_lookup hl)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact absurd this hout

/-- `ax - 1` on the word. -/
private theorem sub1 (w : ℕ) :
    (BitVec.ofNat 32 (w % 2 ^ 31) - 1#32).toNat = (w % 2 ^ 31 + (2 ^ 32 - 1)) % 2 ^ 32 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have : w % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  omega

/-- The value on the words of the program's constant branches. -/
private theorem val_constG {HM : Mode → Binary64 → List Nat → Binary64}
    {EF : List (BitVec 64) → Mode → Binary64 → Binary64}
    (m : Mode) {w : ℕ} (hw : w < 2 ^ 32) (h1 : w % 2 ^ 31 ≠ 0) :
    (w % 2 ^ 31 < 0x32800000 →
    erfcValG HM EF m Erf.F32.Data.words T512 words (BitVec.ofNat 32 w) =
      if w < 0x80000000 then f64w Erf.wOneM else f64w wOneP) ∧
    (w < 2 ^ 31 → 0x41210000 ≤ w →
      erfcValG HM EF m Erf.F32.Data.words T512 words (BitVec.ofNat 32 w) = f64w wTiny64) ∧
    (2 ^ 31 ≤ w → 0x407b2000 ≤ w % 2 ^ 31 →
      erfcValG HM EF m Erf.F32.Data.words T512 words (BitVec.ofNat 32 w) = f64w wTwoM) := by
  unfold erfcValG
  dsimp only
  rw [mask_eq w hw, sub1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt (by omega : w % 2 ^ 31 < 2 ^ 32)]
  unfold wNear0 Erf.wSmall wTiny Erf.wBig
  refine ⟨fun h => ?_, fun hp ht => ?_, fun hn hb => ?_⟩
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Every finite nonzero input**: the program's result in the mode `m` is the rounding of
`erfc x` in `m`. -/
theorem erfcCRG_isRound {HM : Mode → Binary64 → List Nat → Binary64}
    {EF : List (BitVec 64) → Mode → Binary64 → Binary64}
    (hHM : Erf.HornerErr HM)
    (hEF : ∀ (m : Mode) {x : Binary64}, Fin64 x → |val x| < 690 → Fin64 (EF T512 m x) ∧
      |val (EF T512 m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
        (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x))
    {X near : List (ℕ × ℕ)} (h : ErfcCROKG HM EF X near)
    (hax : Mathri.TMD.ErfcfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) :
    F32.IsRound m (erfc (F32.val x)) (erfcCRG HM EF m Erf.F32.Data.words T512 words X x) := by
  have hw := F32.bits32_lt x
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun hz =>
    h0 ((F32.val_word_sign x hx).2.2.2 hz)
  unfold erfcCRG
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this)]
  obtain ⟨vn, vt, vb⟩ := val_constG (HM := HM) (EF := EF) m hw hnz
  set w := ExecFloat.Binary.toNatBits x with hwd
  by_cases hn0 : w % 2 ^ 31 < 0x32800000
  · rw [exc_none h.excOK m hw (lookup_none h.nearOK (by omega)), vn hn0]
    exact erfc_near0_isRound m hx h0 (abs_lt_word hx (by norm_num) wa_near0 hn0)
  · push Not at hn0
    by_cases hp : w < 2 ^ 31
    · by_cases ht : w < wTiny
      · exact erfcCR_mainG hHM hEF h hax m hx h0 hn0 (Or.inl ⟨hp, ht⟩)
      · unfold wTiny at ht
        rw [exc_none h.excOK m hw (lookup_none h.nearOK (by omega)), vt hp (by omega)]
        refine erfc_tiny_isRound m ?_
        have := le_abs_word hx (by norm_num) wa_tiny (by rw [Nat.mod_eq_of_lt hp]; omega)
        rwa [abs_of_nonneg ((F32.val_word_sign x hx).1 hp)] at this
    · push Not at hp
      by_cases hb : w % 2 ^ 31 < Erf.wBig
      · exact erfcCR_mainG hHM hEF h hax m hx h0 hn0 (Or.inr ⟨hp, hb⟩)
      · unfold Erf.wBig at hb
        rw [exc_none h.excOK m hw (lookup_none h.nearOK (by omega)), vb hp (by omega)]
        refine erfc_big_isRound m ?_
        have := le_abs_word hx (by norm_num) wa_big (by omega)
        rw [abs_of_nonpos ((F32.val_word_sign x hx).2.1 hp)] at this
        linarith

/-- The non-finite inputs: NaN to NaN, `+∞` to `+0`, `-∞` to `2`. -/
theorem erfcCRG_special {HM : Mode → Binary64 → List Nat → Binary64}
    {EF : List (BitVec 64) → Mode → Binary64 → Binary64}
    (m : Mode) (WE : Erf.ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    (X : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (erfcCRG HM EF m WE TE W X x) = true) ∧
    erfcCRG HM EF m WE TE W X inf32 = pzero32 ∧ erfcCRG HM EF m WE TE W X ninf32 = two32 := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold erfcCRG
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold erfcCRG inf32 pzero32; simp +decide only [ite_true, ite_false]
  · unfold erfcCRG ninf32 two32; simp +decide only [ite_true, ite_false]

/-- The zeros of a finite binary32. -/
private theorem zero_cases {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
  have hw := F32.word_zero hx h0
  have hb := F32.bits32_lt x
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by omega
  rcases this with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]

/-- **The model of `mathri_erfcf_cr` in every mode**, from the checks and the axiom's statement,
for any Horner scheme `HM` and `e^X` by `EF` with the promises `HornerErr` and `expE_spec`'s. -/
theorem erfcCRG_spec {HM : Mode → Binary64 → List Nat → Binary64}
    {EF : List (BitVec 64) → Mode → Binary64 → Binary64} (hHM : Erf.HornerErr HM)
    (hEF : ∀ (m : Mode) {x : Binary64}, Fin64 x → |val x| < 690 → Fin64 (EF T512 m x) ∧
      |val (EF T512 m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
        (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x))
    {X near : List (ℕ × ℕ)} (h : ErfcCROKG HM EF X near) (hax : Mathri.TMD.ErfcfCell near)
    (m : Mode) : ErfcSpec32RM m (erfcCRG HM EF m Erf.F32.Data.words T512 words X) := by
  obtain ⟨s1, s2, s3⟩ := erfcCRG_special (HM := HM) (EF := EF) m Erf.F32.Data.words T512 words X
  refine ⟨fun x hx h0 => erfcCRG_isRound hHM hEF h hax m hx h0, s1, s2, s3, fun x hx h0 => ?_⟩
  rcases zero_cases hx h0 with rfl | rfl
  · exact (h.zeros m).1
  · exact (h.zeros m).2

/-- **`mathri_erfcf_cr` in every mode**, from the checks and the axiom's statement. -/
theorem erfcCRFn_spec {X near : List (ℕ × ℕ)} (h : ErfcCROK X near)
    (hax : Mathri.TMD.ErfcfCell near) {H : ExHash} (hH : cpHashOK H X = true) (name : String)
    (m : Mode) :
    ErfcSpec32RM m ((erfcCRFn Erf.F32.Data.words T512 words X H name).runM m) := by
  rw [show (erfcCRFn Erf.F32.Data.words T512 words X H name).runM m =
      erfcCRF m Erf.F32.Data.words T512 words X from
    funext (erfcCRFn_runM m Erf.F32.Data.words T512 words hH name)]
  exact erfcCRG_spec Erf.hornerM_HornerErr (fun m _ hx hxa => Exp.expE_spec tab512OK m hx hxa)
    h hax m

/-- `1` rounds to `1` in every mode. -/
theorem isRound_one (m : Mode) : F32.IsRound m 1 one32 := by
  have hr : Model.roundAt F32.fmt (1 : ℝ) m = 1 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨1, 0, by norm_num, by norm_num, by norm_num⟩) _
  have h := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  push_cast at h
  unfold F32.IsRound
  rw [hr, ite_eq_left (by rw [abs_one, F32.maxR, F32.posMax_eq]; norm_num)]
  exact ⟨h.1, h.2, fun h1 => absurd h1 one_ne_zero⟩

/-- **The directed modes**, as `Mathri.CRMode32` states them, from the promise in every mode:
every finite input, `±0` included. -/
theorem isRound_of_spec {f : Binary32 → Binary32} {m : Mode} (hs : ErfcSpec32RM m f)
    (x : Binary32) (hx : F32.Fin32 x) : F32.IsRound m (erfc (F32.val x)) (f x) := by
  by_cases h0 : F32.val x = 0
  · rw [hs.2.2.2.2 x hx h0, h0, show erfc 0 = 1 by unfold erfc; rw [erf_zero]; ring]
    exact isRound_one m
  · exact hs.1 x hx h0

/-- **The directed modes**, as `Mathri.CRMode32` states them: every finite input, `±0` included. -/
theorem erfcCRFn_isRound {X near : List (ℕ × ℕ)} (h : ErfcCROK X near)
    (hax : Mathri.TMD.ErfcfCell near) {H : ExHash} (hH : cpHashOK H X = true) (name : String)
    (m : Mode) (x : Binary32) (hx : F32.Fin32 x) :
    F32.IsRound m (erfc (F32.val x))
      ((erfcCRFn Erf.F32.Data.words T512 words X H name).runM m x) :=
  isRound_of_spec (erfcCRFn_spec h hax hH name m) x hx

/-- **Round to nearest**: `ErfcSpec32CR`. -/
theorem erfcSpec32CR_of_RM {f : Binary32 → Binary32} (h : ErfcSpec32RM .nearest f) :
    ErfcSpec32CR f := by
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have h1 : Model.roundAt F32.fmt (1 : ℝ) .nearest = 1 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨1, 0, by norm_num, by norm_num, by norm_num⟩) _
  have h2 : Model.roundAt F32.fmt (2 : ℝ) .nearest = 2 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨2, 0, by norm_num, by norm_num, by norm_num⟩) _
  obtain ⟨hr, he⟩ := h
  refine ⟨fun x hx => ?_, he⟩
  by_cases h0 : F32.val x = 0
  · rw [he.2.2.2 x hx h0]
    have h := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
    push_cast at h
    refine ⟨h.1, ?_⟩
    rw [h0, show erfc 0 = 1 by unfold erfc; rw [erf_zero]; ring, h1]
    exact h.2
  · have r1 : Model.roundAt F32.fmt (erfc (F32.val x)) .nearest ≤ 2 :=
      h2 ▸ Model.roundAt_mono F32.fmt (erfc_lt_two _).le _
    have r2 : 0 ≤ Model.roundAt F32.fmt (erfc (F32.val x)) .nearest :=
      hz ▸ Model.roundAt_mono F32.fmt (erfc_pos _).le _
    have hr' := hr x hx h0
    unfold F32.IsRound at hr'
    rw [ite_eq_left (by
      rw [abs_le]
      have : (2 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
      constructor <;> linarith only [r1, r2, this])] at hr'
    exact ⟨hr'.1, hr'.2.1⟩

end Mathri.Erfc
