/-
The shell of `Mathri.Special.Ndtr.F32.ShellFn` in every rounding mode, from what its kernel promises on
each finite word (`Good`): the binary64 `z` lies with the exact value strictly inside one cell of
the 25-bit grid (`Mathri.F32.g25`), or its rounding is exact, or both are past the binary32 range.
Then the `_cr` program returns the rounding of the exact value (`crF_isRound`) and the `_in`
program its strict enclosure (`inF_enclX`).

`good_of_near`: a kernel within `2^-M·F` of `F`, with the exceptions of a cell axiom
(`Mathri.Special.Ndtr.NearCell`), keeps that promise.
-/
module

public import Mathri.Special.Ndtr.F32.Near
public import Mathri.Special.Ndtr.F32.ShellFn
public import Mathri.Erfc.F32.IN.CellSpec
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Ops
import Mathri.F32.EndsX
import Mathri.F32.Special
import Mathri.F32.Decode
import Mathri.F64.Mode
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Special.Ndtr

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 cpLook_some' cpLook_none')
open Mathri.Erfc (erfcZ erfcEnds erfcEnds_cell)

set_option exponentiation.threshold 2000

/-! ## What a kernel promises -/

/-- `2^129` as a binary64 word: the kernel's value where the result overflows. -/
def w129 : Nat := 0x4800000000000000

/-- `z` and the exact value `F` strictly inside one cell of the 25-bit grid. -/
def InCell (z : Binary64) (F : ℝ) : Prop :=
  Fin64 z ∧ val z ≤ F32.maxR ∧ ∃ n : ℕ, F32.g25 n < val z ∧ val z < F32.g25 (n + 1) ∧
    F32.g25 n < F ∧ F < F32.g25 (n + 1)

/-- `z` decides the rounding of `F`: in one cell with it, or both past the binary32 range (for a
function that overflows). -/
def Good (ovf : Bool) (z : Binary64) (F : ℝ) : Prop :=
  InCell z F ∨ (ovf = true ∧ z = f64w w129 ∧ 2 ^ 128 ≤ F)

/-- Every exception `(w, z)` is a binary32 word listed in `near` with a cell `n` that holds `z`. -/
def excOK (X near : List (ℕ × ℕ)) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => cpInCell n (f64w p.2)
    | none => false

/-- Every listed input is an exception. -/
def cover (near X : List (ℕ × ℕ)) : Bool :=
  near.all fun p => (X.map Prod.fst).contains p.1

/-- No listed exception outside the words `[lo, hi)` by magnitude. -/
def excIn (X : List (ℕ × ℕ)) (P : ℕ → Bool) : Bool := X.all fun p => decide (p.1 < 2 ^ 32) && P p.1

/-- A word outside the words of the exceptions takes the kernel value. -/
theorem erfcZ_none {X : List (ℕ × ℕ)} {P : ℕ → Bool} (h : excIn X P = true) {w : ℕ}
    (hw : w < 2 ^ 32) (hP : P w = false) (y : Binary64) : erfcZ X (BitVec.ofNat 32 w) y = y := by
  unfold erfcZ
  cases hL : cpLook X (BitVec.ofNat 32 w) with
  | none => rfl
  | some z =>
    exfalso
    obtain ⟨p, hp, hp1, -⟩ := cpLook_some' hL
    have hh := List.all_eq_true.1 h p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    have hpx : p.1 = w := by
      have := congrArg BitVec.toNat hp1
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh.1,
        Nat.mod_eq_of_lt hw] at this
    rw [hpx, hP] at hh
    exact absurd hh.2 (by simp)

/-- **The kernel path**: a kernel value within `2^-M·F` of `F`, or the listed exception. -/
theorem good_of_near {f : ℝ → ℝ} {dom : ℝ → Prop} {M : ℕ} {near X : List (ℕ × ℕ)}
    (hax : NearCell f dom M near) (hE : excOK X near = true) (hC : cover near X = true)
    {x : Binary32} (hx : F32.Fin32 x) (hd : dom (F32.val x)) (h0 : 0 < f (F32.val x)) {y : Binary64}
    (hy : Fin64 y) (he : |val y - f (F32.val x)| ≤ 1 / 2 ^ M * f (F32.val x))
    (hmax : val y ≤ F32.maxR) :
    InCell (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) y) (f (F32.val x)) := by
  set F := f (F32.val x) with hFd
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hc := hax x hx hd
  unfold erfcZ
  cases hL : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    simp only
    obtain ⟨p, hpE, hp1, hp2⟩ := cpLook_some' hL
    have hp := List.all_eq_true.1 hE p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hp1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
        Nat.mod_eq_of_lt hw] at this
      exact this.symm
    rw [← hpx] at hpc
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc hc
      obtain ⟨zf, z1, z2, zmax⟩ := cpInCell_spec hpc
      rw [← hp2]
      exact ⟨zf, zmax, n, z1, z2, hc.1, hc.2⟩
  | none =>
    simp only
    have hnone := cpLook_none' hL
    have hl : near.lookup (ExecFloat.Binary.toNatBits x) = none := by
      cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none => rfl
      | some v =>
        exfalso
        have := List.all_eq_true.1 hC _ (mem_of_lookup hl)
        simp only [List.contains_iff_mem, List.mem_map] at this
        obtain ⟨p, hp, hp1⟩ := this
        exact hnone p hp (by rw [hp1])
    rw [hl] at hc
    obtain ⟨n, h1, h2⟩ := hc
    obtain ⟨hy1, hy2⟩ := abs_le.1 he
    have hsm : 0 ≤ 1 / 2 ^ M * F := by positivity
    exact ⟨hy, hmax, n, by linarith only [hy1, h1], by linarith only [hy2, h2],
      by linarith only [h1, hsm], by linarith only [h2, hsm]⟩

/-- A binary64 word `wz` of value `q` in the cell `n` of `F`. -/
theorem inCell_word {wz : ℕ} {q : ℚ} (hd : decodes wz q = true) (n : ℕ)
    (hq1 : F32.g25 n < q) (hq2 : (q : ℝ) < F32.g25 (n + 1)) (hqm : (q : ℝ) ≤ 2) {F : ℝ}
    (hv1 : F32.g25 n < F) (hv2 : F < F32.g25 (n + 1)) : InCell (f64w wz) F := by
  obtain ⟨zf, zv⟩ := of_decodes hd
  have zv' : val (f64w wz) = q := zv
  refine ⟨zf, ?_, n, by rw [zv']; exact hq1, by rw [zv']; exact hq2, hv1, hv2⟩
  rw [zv', F32.maxR, F32.posMax_eq]
  have : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
  linarith only [hqm, this]

/-! ## Overflow -/

private theorem maxR_lt : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num

private theorem rnd129 (m : Mode) : rndM m (f64w w129) =
    if m = .down ∨ m = .towardZero then ExecFloat.Binary.ofNatBits 0x7f7fffff else F32.pinf := by
  cases m <;> float_decide [rndM, f64w, w129, F32.pinf]

private theorem ovf_isRound (m : Mode) {F : ℝ} (hF : 2 ^ 128 ≤ F) :
    F32.IsRound m F (rndM m (f64w w129)) := by
  have hg : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) m = 2 ^ 128 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) _
  have hr : (2 : ℝ) ^ 128 ≤ Model.roundAt F32.fmt F m := hg ▸ Model.roundAt_mono F32.fmt hF _
  have h128 : (0 : ℝ) < 2 ^ 128 := by positivity
  have h0 : 0 < Model.roundAt F32.fmt F m := by linarith only [hr, h128]
  unfold F32.IsRound
  rw [ite_eq_right (by rw [abs_of_pos h0]; linarith only [hr, maxR_lt]), ite_eq_left h0, rnd129]
  by_cases hm : m = .down ∨ m = .towardZero
  · rw [ite_eq_left hm, ite_eq_left hm]
    obtain ⟨f, v⟩ := F32.of_decodes (w := 0x7f7fffff) (q := 16777215 * 2 ^ 104) (by decide +kernel)
    refine ⟨f, ?_⟩
    rw [v, F32.maxR, F32.posMax_eq]; push_cast; norm_num
  · rw [ite_eq_right hm, ite_eq_right hm]

private theorem ovf_enclX {F : ℝ} (hF : 2 ^ 128 ≤ F) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000) F := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := 0x7f7fffff) (q := 16777215 * 2 ^ 104) (by decide +kernel)
  have hv : F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) = F32.maxR := by
    rw [v, F32.maxR, F32.posMax_eq]; push_cast; norm_num
  have hM := maxR_lt
  refine ⟨⟨.inr ⟨f, by rw [hv]; linarith only [hF, hM]⟩, .inl rfl, fun z hz h1 _ => ?_⟩,
    fun _ z hz e => ?_, fun _ _ h0 => ?_, fun h => ?_⟩
  · rcases h1 with h1 | ⟨-, h1⟩
    · exact absurd h1 (by decide)
    · rw [hv] at h1
      have := (abs_le.1 (F32.abs_val_le_max hz)).2
      linarith only [h1, this]
  · have := (abs_le.1 (F32.abs_val_le_max hz)).2
    linarith only [this, e, hF, hM]
  · rw [hv] at h0
    have : 0 < F32.maxR := by rw [F32.maxR, F32.posMax_eq]; positivity
    linarith only [h0, this]
  · have : (0 : ℝ) < 2 ^ 128 := by positivity
    linarith only [h, hF, this]

private theorem w128_spec : Fin64 (f64w w128) ∧ val (f64w w128) = 2 ^ 128 := by
  obtain ⟨f, v⟩ := of_decodes (w := w128) (q := 2 ^ 128) (by unfold w128; decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; rfl⟩

/-! ## The programs on a word -/

theorem cpExc_eq (m : Mode) (X : List (ℕ × ℕ)) (ux : BitVec 32) (y : Binary64) :
    cpExc m X ux (rndM m y) = rndM m (erfcZ X ux y) := by
  rw [cpExc_look]; unfold erfcZ
  cases cpLook X ux <;> rfl

/-- **A good value rounds like `F`.** -/
theorem good_isRound (m : Mode) {o : Bool} {z : Binary64} {F : ℝ} (h : Good o z F) :
    F32.IsRound m F (rndM m z) := by
  rcases h with ⟨hf, hmax, n, h1, h2, h3, h4⟩ | ⟨-, rfl, hF⟩
  · exact isRound_of_cell m hf hmax h1 h2 h3 h4
  · exact ovf_isRound m hF

/-- **The ends of a good value are those of `F`.** -/
theorem good_enclX (m : Mode) {o : Bool} {z : Binary64} {F : ℝ} (h : Good o z F) :
    F32.EnclX (endsO o m z).1 (endsO o m z).2.1 F := by
  rcases h with ⟨hf, hmax, n, h1, h2, h3, h4⟩ | ⟨rfl, rfl, hF⟩
  · have hc := erfcEnds_cell m hf h1 h2 hmax h3 h4
    unfold endsO
    cases o
    · exact hc
    · have hlt : f64w w128 > z := (lt_iff hf w128_spec.1).2 (by
        rw [w128_spec.2]; linarith only [hmax, maxR_lt])
      rw [ite_eq_left rfl, ite_eq_left (decide_eq_true hlt)]
      exact hc
  · have hn : decide (f64w w129 < f64w w128) = false := by decide +kernel
    unfold endsO
    rw [ite_eq_left rfl, hn]
    exact ovf_enclX hF

/-- `|x|` for an even function, `x` otherwise. -/
def arg (even : Bool) (x : Binary32) : Binary32 := if even then ExecFloat.Binary.abs x else x

theorem key_eq (even : Bool) (x : Binary32) :
    key even (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (arg even x)) := by
  cases even
  · rfl
  · unfold key arg
    rw [ite_eq_left rfl, ite_eq_left rfl, F32.toNatBits_abs32]
    exact Erfc.mask_eq _ (F32.bits32_lt x)

theorem arg_fin {even : Bool} {x : Binary32} (hx : F32.Fin32 x) : F32.Fin32 (arg even x) := by
  cases even
  · exact hx
  · exact F32.abs_fin hx

private theorem fin_lt {x : Binary32} (hx : F32.Fin32 x) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat := F32.fin_ax hx

/-- What the kernel promises on the finite input `x`, whose exact value is `F`. -/
def KerOK (S : Shape) (k : Mode → BitVec 32 → Binary64) (X : List (ℕ × ℕ)) (F : ℝ → ℝ) : Prop :=
  ∀ (m : Mode) (x : Binary32), F32.Fin32 x → (S.even = true → 0 ≤ F32.val x) → F32.val x ≠ 0 →
    Good S.ovf (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (k m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) (F (F32.val x))

/-- What it promises at `±0`: the rounding of `F 0` in `_cr`, and for `_in` either a good value or
the binary32 `F 0`. -/
structure ZeroOK (S : Shape) (k : Mode → BitVec 32 → Binary64) (X : List (ℕ × ℕ)) (F : ℝ → ℝ) :
    Prop where
  cr : ∀ (m : Mode) (x : Binary32), F32.Fin32 x →
    (S.even = true → ExecFloat.Binary.toNatBits x < 2 ^ 31) → F32.val x = 0 →
    F32.IsRound m (F 0) (rndM m (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (k m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))))
  ends : match S.w0 with
    | some w0 => F32.Fin32 (ExecFloat.Binary.ofNatBits w0.toNat) ∧
        F32.val (ExecFloat.Binary.ofNatBits w0.toNat) = F 0
    | none => ∀ (m : Mode) (x : Binary32), F32.Fin32 x →
        (S.even = true → ExecFloat.Binary.toNatBits x < 2 ^ 31) → F32.val x = 0 →
        Good S.ovf (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
          (k m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) (F 0)

private theorem arg_word (even : Bool) (x : Binary32) :
    even = true → ExecFloat.Binary.toNatBits (arg even x) < 2 ^ 31 := by
  rintro rfl
  unfold arg
  rw [ite_eq_left rfl, F32.toNatBits_abs32]
  exact Nat.mod_lt _ (by norm_num)

private theorem arg_val {S : Shape} {F : ℝ → ℝ} (hev : S.even = true → ∀ v, F |v| = F v)
    {x : Binary32} (hx : F32.Fin32 x) :
    F (F32.val (arg S.even x)) = F (F32.val x) ∧
      (F32.val (arg S.even x) = 0 ↔ F32.val x = 0) ∧
      (S.even = true → 0 ≤ F32.val (arg S.even x)) := by
  unfold arg
  cases he : S.even
  · exact ⟨rfl, Iff.rfl, fun h => absurd h (by simp)⟩
  · rw [ite_eq_left rfl, F32.val_abs hx]
    exact ⟨hev he _, abs_eq_zero, fun _ => abs_nonneg _⟩

/-- **The `_cr` program**: every finite input is rounded in the mode `m`. -/
theorem crF_isRound {S : Shape} {k : Mode → BitVec 32 → Binary64} {X : List (ℕ × ℕ)} {F : ℝ → ℝ}
    (hev : S.even = true → ∀ v, F |v| = F v) (hK : KerOK S k X F) (h0 : ZeroOK S k X F)
    (m : Mode) (x : Binary32) (hx : F32.Fin32 x) :
    F32.IsRound m (F (F32.val x)) (crF S k X m x) := by
  obtain ⟨e1, e2, e3⟩ := arg_val hev hx
  unfold crF crW
  rw [key_eq, ite_eq_left (fin_lt (arg_fin hx)), cpExc_eq, ← e1]
  by_cases hz : F32.val (arg S.even x) = 0
  · rw [hz]; exact h0.cr m _ (arg_fin hx) (arg_word _ x) hz
  · exact good_isRound m (hK m _ (arg_fin hx) e3 hz)

/-- **The `_in` program**: every finite input gets a strict enclosure. -/
theorem inF_enclX {S : Shape} {k : Mode → BitVec 32 → Binary64} {X : List (ℕ × ℕ)} {F : ℝ → ℝ}
    (hev : S.even = true → ∀ v, F |v| = F v) (hK : KerOK S k X F) (h0 : ZeroOK S k X F)
    (m : Mode) (x : Binary32) (hx : F32.Fin32 x) :
    F32.EnclX (inF S k X m x).1 (inF S k X m x).2.1 (F (F32.val x)) := by
  obtain ⟨e1, e2, e3⟩ := arg_val hev hx
  have ha := arg_fin (even := S.even) hx
  have hw := F32.bits32_lt (arg S.even x)
  have h := h0.ends
  unfold inF inW
  rw [key_eq, ite_eq_left (fin_lt ha), ← e1]
  cases hw0 : S.w0 with
  | none =>
    rw [hw0] at h
    by_cases hz : F32.val (arg S.even x) = 0
    · rw [hz]; exact good_enclX m (h m _ ha (arg_word _ x) hz)
    · exact good_enclX m (hK m _ ha e3 hz)
  | some w0 =>
    rw [hw0] at h
    by_cases hz : F32.val (arg S.even x) = 0
    · have hb : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (arg S.even x)) &&& 0x7fffffff#32 =
          0#32 := BitVec.eq_of_toNat_eq (by
        rw [F32.word_abs_toNat _ hw, F32.word_zero ha hz]; rfl)
      simp only [hb, ite_true]
      rw [hz, ← h.2]
      exact F32.enclX_self h.1
    · have hb : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (arg S.even x)) &&& 0x7fffffff#32 =
          0#32 := by
        intro hb
        have := congrArg BitVec.toNat hb
        rw [F32.word_abs_toNat _ hw] at this
        exact hz ((F32.val_word_sign _ ha).2.2.2 this)
      simp only [hb, ite_false]
      exact good_enclX m (hK m _ ha e3 hz)

/-! ## NaN and the infinities -/

private theorem nan_key {even : Bool} {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ¬ (key even (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) &&& 0x7fffffff#32).toNat <
        (0x7f800000#32).toNat ∧
      key even (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) ≠ 0x7f800000#32 ∧
      key even (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) ≠ 0xff800000#32 := by
  have hn := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
  have hw := F32.bits32_lt x
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  have h1 : (key even (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    cases even
    · exact F32.word_abs_toNat _ hw
    · unfold key
      rw [ite_eq_left rfl, BitVec.and_assoc, BitVec.and_self]
      exact F32.word_abs_toNat _ hw
  refine ⟨by rw [h1, hinf]; omega, fun h => ?_, fun h => ?_⟩
  · rw [h] at h1; simp at h1; omega
  · rw [h] at h1; simp at h1; omega

/-- The non-finite inputs of the `_cr` program. -/
theorem crF_special (S : Shape) (k : Mode → BitVec 32 → Binary64) (X : List (ℕ × ℕ)) (m : Mode)
    (hw : S.even = true → S.wm = S.wp) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (crF S k X m x) = true) ∧
    crF S k X m inf32 = ExecFloat.Binary.ofNatBits S.wp.toNat ∧
    crF S k X m ninf32 = ExecFloat.Binary.ofNatBits S.wm.toNat := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := nan_key (even := S.even) hx
    unfold crF crW
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    decide
  · unfold crF crW inf32 key
    cases S.even <;> simp +decide only [ite_true, ite_false]
  · unfold crF crW ninf32 key
    cases he : S.even
    · simp +decide only [ite_true, ite_false]
    · simp +decide only [ite_true, ite_false, hw he]

/-- The non-finite inputs of the `_in` program. -/
theorem inF_special (S : Shape) (k : Mode → BitVec 32 → Binary64) (X : List (ℕ × ℕ)) (m : Mode)
    (hw : S.even = true → S.wm = S.wp) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (inF S k X m x).1 = true ∧
        ExecFloat.Binary.isNaN (inF S k X m x).2.1 = true) ∧
    inF S k X m inf32 = (ExecFloat.Binary.ofNatBits S.wp.toNat,
      ExecFloat.Binary.ofNatBits S.wp.toNat, ()) ∧
    inF S k X m ninf32 = (ExecFloat.Binary.ofNatBits S.wm.toNat,
      ExecFloat.Binary.ofNatBits S.wm.toNat, ()) := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := nan_key (even := S.even) hx
    unfold inF inW
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    decide
  · unfold inF inW inf32 key F32.endsW
    cases S.even <;> simp +decide only [ite_true, ite_false]
  · unfold inF inW ninf32 key F32.endsW
    cases he : S.even
    · simp +decide only [ite_true, ite_false]
    · simp +decide only [ite_true, ite_false, hw he]

/-! ## Round to nearest -/

/-- A rounding in `.nearest` below the largest binary32 is finite and `RN(F)`. -/
theorem rn_of_isRound {F : ℝ} (h0 : 0 ≤ F) (hF : F ≤ F32.maxR) {y : Binary32}
    (h : F32.IsRound .nearest F y) :
    F32.Fin32 y ∧ F32.val y = Model.roundAt F32.fmt F := by
  have hM : Model.roundAt F32.fmt F32.maxR .nearest = F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    exact Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) _
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have h1 : Model.roundAt F32.fmt F .nearest ≤ F32.maxR := hM ▸ Model.roundAt_mono F32.fmt hF _
  have h2 : 0 ≤ Model.roundAt F32.fmt F .nearest := hz ▸ Model.roundAt_mono F32.fmt h0 _
  unfold F32.IsRound at h
  rw [ite_eq_left (by rw [abs_of_nonneg h2]; exact h1)] at h
  exact ⟨h.1, h.2.1⟩

/-- A rounding in `.nearest` of a value from `2^128` up is `+∞`. -/
theorem rn_ovf {F : ℝ} (hF : 2 ^ 128 ≤ F) {y : Binary32} (h : F32.IsRound .nearest F y) :
    y = F32.pinf := by
  have hg : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) .nearest = 2 ^ 128 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) _
  have hr : (2 : ℝ) ^ 128 ≤ Model.roundAt F32.fmt F .nearest :=
    hg ▸ Model.roundAt_mono F32.fmt hF _
  have h128 : (0 : ℝ) < 2 ^ 128 := by positivity
  have h0 : 0 < Model.roundAt F32.fmt F .nearest := by linarith only [hr, h128]
  unfold F32.IsRound at h
  rw [ite_eq_right (by rw [abs_of_pos h0]; linarith only [hr, maxR_lt]), ite_eq_left h0,
    ite_eq_right (by decide)] at h
  exact h

end Mathri.Special.Ndtr
