/-
What the shell `absInShell` promises: the strict enclosure of `F` from the tail (`absTail_enclX`)
and from the whole shell (`absInShell_enclX`), given the hard cases of both signs (`signHard`)
checked by running the program (`inHardOK`), and its value at NaN and at zero. Also: the
negation of an enclosure, the side of `RN(f)` near zero, and the main path from a kernel value
within `b` of the exact result (`inMainV`, `inMain`).
-/
module

public import Mathri.F32.InShell
import Mathri.F32.Hard
import Mathri.IR.ExHashNodup
import Mathri.F32.Word
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 rndF rnd_spec)

set_option maxRecDepth 8000

/-- The hard cases of both signs: `(w, l, h)` from the list, and `(w + 2^31, l', h')` for `-x`, with
the ends negated and swapped when `f` is odd. -/
def signHard (odd : Bool) (hard : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  hard ++ hard.map fun p =>
    (p.1 + 2 ^ 31, if odd then ((BitVec.ofNat 32 p.2.2 ^^^ 0x80000000#32).toNat,
      (BitVec.ofNat 32 p.2.1 ^^^ 0x80000000#32).toNat) else p.2)

/-- Whether a pair of ends has the words `l` and `h` (one match, so that the kernel runs the program
once). -/
def endsIs (r : Ends32) (l h : ℕ) : Bool :=
  match r with
  | (a, b, _) => ExecFloat.Binary.toNatBits a == l && ExecFloat.Binary.toNatBits b == h

theorem endsIs_eq {r : Ends32} {l h : ℕ} (e : endsIs r l h = true) :
    r = (ExecFloat.Binary.ofNatBits l, ExecFloat.Binary.ofNatBits h, ()) := by
  obtain ⟨a, b, ⟨⟩⟩ := r
  simp only [endsIs, Bool.and_eq_true, beq_iff_eq] at e
  rw [← e.1, ← e.2, ExecFloat.Binary.ofNatBits_toNatBits, ExecFloat.Binary.ofNatBits_toNatBits]

/-- A program `S` on the hard cases of both signs: the listed ends, neither of them a zero. -/
def inHardOK (odd : Bool) (S : Binary32 → Ends32) (hard : List (ℕ × ℕ × ℕ)) : Bool :=
  (signHard odd hard).all fun p =>
    endsIs (S (ExecFloat.Binary.ofNatBits p.1)) p.2.1 p.2.2 &&
      p.2.1 % 2 ^ 31 != 0 && p.2.2 % 2 ^ 31 != 0

/-- `inHardOK` for `absInShell`. -/
def absInHardOK (odd : Bool) (tiny : BitVec 32 → Ends32) (ker : Binary32 → Binary64)
    (ex : List (BitVec 32 × BitVec 32)) (hard : List (ℕ × ℕ × ℕ)) : Bool :=
  inHardOK odd (absInShell odd tiny ker ex) hard

/-- The words of a list of hard cases: keys of positive binary32 numbers, ends binary32 words. -/
def hardWords (hard : List (ℕ × ℕ × ℕ)) : Bool :=
  hard.all fun p => decide (p.1 < 2 ^ 31) && decide (p.2.1 < 2 ^ 32) && decide (p.2.2 < 2 ^ 32)

private theorem neg_pinf : -F32.pinf = F32.ninf := by decide +kernel

private theorem neg_ninf : -F32.ninf = F32.pinf := by decide +kernel

private theorem pinf32_not_fin : ¬ F32.Fin32 F32.pinf := by decide +kernel

private theorem ninf32_not_fin : ¬ F32.Fin32 F32.ninf := by decide +kernel

/-- **The enclosure of `-v`**: the ends negated and swapped. -/
theorem encl_neg {lo hi : Binary32} {v : ℝ} (h : F32.Encl lo hi v) : F32.Encl (-hi) (-lo) (-v) := by
  obtain ⟨hl, hh, hz⟩ := h
  refine ⟨?_, ?_, fun z fz hlo hhi => hz (-z) (F32.neg_fin fz) ?_ ?_⟩
  · rcases hh with rfl | ⟨f, e⟩
    · exact .inl neg_pinf
    · exact .inr ⟨F32.neg_fin f, by rw [F32.val_neg f]; linarith⟩
  · rcases hl with rfl | ⟨f, e⟩
    · exact .inl neg_ninf
    · exact .inr ⟨F32.neg_fin f, by rw [F32.val_neg f]; linarith⟩
  · rcases hl with rfl | ⟨f, -⟩
    · exact .inl rfl
    · rcases hhi with e | ⟨-, e⟩
      · exact absurd (e ▸ F32.neg_fin f) pinf32_not_fin
      · rw [F32.val_neg f] at e; exact .inr ⟨f, by rw [F32.val_neg fz]; linarith⟩
  · rcases hh with rfl | ⟨f, -⟩
    · exact .inl rfl
    · rcases hlo with e | ⟨-, e⟩
      · exact absurd (e ▸ F32.neg_fin f) ninf32_not_fin
      · rw [F32.val_neg f] at e; exact .inr ⟨f, by rw [F32.val_neg fz]; linarith⟩

/-- The negation of a binary32 by its word. -/
private theorem ofNatBits_xor {w : ℕ} (hw : w < 2 ^ 32) :
    (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 w ^^^ 0x80000000#32).toNat : Binary32) =
      -(ExecFloat.Binary.ofNatBits w : Binary32) := by
  rw [← F32.ofNatBits_xor_sign, word32_lit _ hw]

/-- `x` and `|x|` by the sign bit of `x`. -/
private theorem abs_or_neg (x : Binary32) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ ExecFloat.Binary.abs x = x) ∨
      (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ∧
        ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) + 2 ^ 31 ∧
        x = -ExecFloat.Binary.abs x) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  set xa := ExecFloat.Binary.abs x with hxa
  have hwa : ExecFloat.Binary.toNatBits xa = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.toNatBits_abs32 x
  have hw31 : ExecFloat.Binary.toNatBits xa < 2 ^ 31 := by rw [hwa]; exact Nat.mod_lt _ (by norm_num)
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · refine .inl ⟨hs, ?_⟩
    rw [← ExecFloat.Binary.ofNatBits_toNatBits xa, ← ExecFloat.Binary.ofNatBits_toNatBits x, hwa,
      Nat.mod_eq_of_lt hs]
  · have hxw : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits xa + 2 ^ 31 := by
      rw [hwa]; omega
    refine .inr ⟨by omega, hxw, ?_⟩
    have e := ofNatBits_xor (w := ExecFloat.Binary.toNatBits xa) (by omega)
    rw [toNat_xor_sign hw31, ← hxw, ExecFloat.Binary.ofNatBits_toNatBits,
      ExecFloat.Binary.ofNatBits_toNatBits] at e
    exact e

theorem word_lt_fin {x : Binary32} (hx : F32.Fin32 x) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hfw := (F32.fin_iff_word x).1 hx
  rw [word_and_abs _ hw, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]
  omega

/-- The tiny test on words: `|x| < 2^-12`. -/
theorem tiny_test {x : Binary32} (hx : F32.Fin32 x) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat ↔
      |F32.val x| < 1 / 4096 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  have fa := F32.abs_fin hx
  have va := F32.val_abs hx
  have hwa : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.toNatBits_abs32 x
  have hw31 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 2 ^ 31 := by
    rw [hwa]; exact Nat.mod_lt _ (by norm_num)
  have e1 := F32.val_eq_wordVal fa hw31
  have e2 := F32.val_eq_wordVal htf (by rw [word32_lit _ (by norm_num)]; norm_num)
  rw [word32_lit _ (by norm_num), htv] at e2
  rw [word_and_abs _ hw, show (0x39800000#32).toNat = 0x39800000 from rfl, ← va, e1, hwa]
  push_cast at e2
  constructor
  · intro h; rw [e2]; exact F32.wordVal_lt h
  · intro h
    by_contra h'
    have := F32.wordVal_le (not_lt.1 h')
    rw [← e2] at this
    linarith

/-- The strict axiom at `x` from the axiom at `|x|`, for `F` odd or even and `B` even. -/
private theorem tmdIn_signed {F B : ℝ → ℝ} (odd : Bool) (hF : ∀ t, F (-t) = if odd then -F t else F t)
    (hB : ∀ t, B (-t) = B t) {x : Binary32}
    (h : ∀ y : Binary32, F32.Fin32 y → B (|F32.val x|) < |F32.val y - F (|F32.val x|)|) :
    ∀ y : Binary32, F32.Fin32 y → B (F32.val x) < |F32.val y - F (F32.val x)| := by
  intro y fy
  rcases le_or_gt 0 (F32.val x) with h0 | h0
  · rw [abs_of_nonneg h0] at h; exact h y fy
  rw [abs_of_neg h0] at h
  have ex : F32.val x = -(-F32.val x) := by ring
  rw [ex, hF, hB]
  cases odd
  · exact h y fy
  · simp only [↓reduceIte]
    have := h (-y) (F32.neg_fin fy)
    rwa [F32.val_neg fy, show -F32.val y - F (-F32.val x) = -(F32.val y - -F (-F32.val x)) by ring,
      abs_neg] at this

/-- A finite binary32 word that is no zero has a nonzero value. -/
theorem val_ne_zero_of_nat {n : ℕ} (hn : n < 2 ^ 32) (h0 : n % 2 ^ 31 ≠ 0)
    (hf : F32.Fin32 (ExecFloat.Binary.ofNatBits n : Binary32)) :
    F32.val (ExecFloat.Binary.ofNatBits n : Binary32) ≠ 0 :=
  (F32.val_word_sign _ hf).2.2.1 (by rw [F32.bits_lt32 n hn]; exact h0)

/-- **The strict enclosure from the tail** of a program `S` at `x`: `S x` takes the ends from the
kernel value `v` (`absTailF`), with the facts on `v` given the strict axiom at `|x|`. -/
theorem absTail_enclX {odd : Bool} {S : Binary32 → Ends32} {ex : List (BitVec 32 × BitVec 32)}
    {hard : List (ℕ × ℕ × ℕ)} {F B : ℝ → ℝ}
    (hF : ∀ t, F (-t) = if odd then -F t else F t) (hB : ∀ t, B (-t) = B t)
    {x : Binary32} (hx : F32.Fin32 x) {v : Binary64}
    (hSx : S x = absTailF odd ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) v)
    (hT : match hard.lookup (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) with
      | some (l, h) => F32.Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
          (F (F32.val (ExecFloat.Binary.abs x))) ∧
          (l ≠ h → ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ F (F32.val (ExecFloat.Binary.abs x)))
      | none => ∀ y : Binary32, F32.Fin32 y →
          B (F32.val (ExecFloat.Binary.abs x)) < |F32.val y - F (F32.val (ExecFloat.Binary.abs x))|)
    (hMain : (∀ y : Binary32, F32.Fin32 y → |F32.val y - F (F32.val x)| ≤ B (F32.val x) →
        F32.val y = F (F32.val x)) →
      Fin64 v ∧ F32.Fin32 (rndF v) ∧ F32.val (rndF v) = Model.roundAt F32.fmt (F64.val v) ∧
        |F64.val v - F (F32.val x)| ≤ B (F32.val x) ∧ (F64.val v = 0 ∨ F32.val (rndF v) ≠ 0))
    (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (hhard : inHardOK odd S hard = true) :
    F32.EnclX (S x).1 (S x).2.1 (F (F32.val x)) := by
  set xa := ExecFloat.Binary.abs x with hxa
  have fa : F32.Fin32 xa := F32.abs_fin hx
  have va : F32.val xa = |F32.val x| := F32.val_abs hx
  have hwx : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hax : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits xa := by
    rw [word_and_abs _ hwx, F32.toNatBits_abs32 x]
  -- a listed case runs to its ends, two nonzero words
  have hrun : ∀ p ∈ signHard odd hard, ExecFloat.Binary.ofNatBits p.1 = x →
      S x = (ExecFloat.Binary.ofNatBits p.2.1, ExecFloat.Binary.ofNatBits p.2.2, ()) ∧
        p.2.1 < 2 ^ 32 ∧ p.2.1 % 2 ^ 31 ≠ 0 ∧ p.2.2 < 2 ^ 32 ∧ p.2.2 % 2 ^ 31 ≠ 0 := by
    intro p hp hpx
    have hm := List.all_eq_true.1 hhard p hp
    rw [hpx] at hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hm
    obtain ⟨⟨he, h1⟩, h2⟩ := hm
    have e := endsIs_eq he
    rw [e] at he
    simp only [endsIs, Bool.and_eq_true, beq_iff_eq] at he
    have w1 : p.2.1 < 2 ^ 32 := he.1 ▸ (ExecFloat.Binary.toModel _).toNatBits_lt_two_pow
    have w2 : p.2.2 < 2 ^ 32 := he.2 ▸ (ExecFloat.Binary.toModel _).toNatBits_lt_two_pow
    exact ⟨e, w1, h1, w2, h2⟩
  -- the zero ends of listed words: none
  have hz : ∀ {l h : ℕ} {v : ℝ}, l < 2 ^ 32 → l % 2 ^ 31 ≠ 0 → h < 2 ^ 32 → h % 2 ^ 31 ≠ 0 →
      (0 < v → F32.Fin32 (ExecFloat.Binary.ofNatBits l : Binary32) →
        F32.val (ExecFloat.Binary.ofNatBits l : Binary32) = 0 →
        F32.signBit (ExecFloat.Binary.ofNatBits l : Binary32) = false) ∧
      (v < 0 → F32.Fin32 (ExecFloat.Binary.ofNatBits h : Binary32) →
        F32.val (ExecFloat.Binary.ofNatBits h : Binary32) = 0 →
        F32.signBit (ExecFloat.Binary.ofNatBits h : Binary32) = true) :=
    fun hl l0 hh h0 => ⟨fun _ f e => absurd e (val_ne_zero_of_nat hl l0 f),
      fun _ f e => absurd e (val_ne_zero_of_nat hh h0 f)⟩
  have inj : ∀ {a b : ℕ}, (ExecFloat.Binary.ofNatBits a : Binary32) ≠ ExecFloat.Binary.ofNatBits b →
      a ≠ b := fun h e => h (by rw [e])
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits xa) with
  | some y =>
    obtain ⟨l, h⟩ := y
    simp only [hl] at hT
    obtain ⟨hE, hN⟩ := hT
    have hmem := lookup_mem hl
    rcases abs_or_neg x with ⟨-, hxx⟩ | ⟨-, hxw, hxn⟩
    · obtain ⟨e, w1, n1, w2, n2⟩ := hrun _ (List.mem_append_left _ hmem)
        (by rw [ExecFloat.Binary.ofNatBits_toNatBits, hxa, hxx])
      rw [e, show F32.val x = F32.val xa by rw [hxa, hxx]]
      obtain ⟨z0, z1⟩ := hz (v := F (F32.val xa)) w1 n1 w2 n2
      exact ⟨hE, fun hne => hN (inj hne), z0, z1⟩
    · have hmem' := List.mem_append_right hard (List.mem_map_of_mem
        (f := fun p : ℕ × ℕ × ℕ => (p.1 + 2 ^ 31, if odd then ((BitVec.ofNat 32 p.2.2 ^^^ 0x80000000#32).toNat,
          (BitVec.ofNat 32 p.2.1 ^^^ 0x80000000#32).toNat) else p.2)) hmem)
      obtain ⟨e, w1, n1, w2, n2⟩ := hrun _ hmem' (by
        show ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits xa + 2 ^ 31) = x
        rw [← hxw, ExecFloat.Binary.ofNatBits_toNatBits])
      rw [e]
      have hvx : F32.val x = -F32.val xa := by
        conv_lhs => rw [hxn]
        exact F32.val_neg fa
      obtain ⟨z0, z1⟩ := hz (v := F (F32.val x)) w1 n1 w2 n2
      refine ⟨?_, ?_, z0, z1⟩ <;> rw [hvx, hF] <;> cases odd
      · exact hE
      · have hwl := List.all_eq_true.1 hw _ hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwl
        obtain ⟨⟨-, hl32⟩, hh32⟩ := hwl
        simp only [↓reduceIte, ofNatBits_xor hl32, ofNatBits_xor hh32]
        exact encl_neg hE
      · exact fun hne => hN (inj hne)
      · have hwl := List.all_eq_true.1 hw _ hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwl
        obtain ⟨⟨-, hl32⟩, hh32⟩ := hwl
        simp only [↓reduceIte, ofNatBits_xor hl32, ofNatBits_xor hh32]
        intro hne z fz hzv
        refine hN (fun e => hne (by rw [e])) (-z) (F32.neg_fin fz) ?_
        rw [F32.val_neg fz, hzv, neg_neg]
  | none =>
    rw [hl] at hT
    rw [va] at hT
    have hS := tmdIn_signed odd hF hB hT
    obtain ⟨kf, rf, rv, kb, kz⟩ := hMain fun y fy hy => absurd hy (not_le.2 (hS y fy))
    have hc := F32.tail_enclX kf rf rv kz kb hS
    rw [hSx]
    unfold absTailF
    split_ifs
    · exact hc
    have hskip : exWordF ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) =
        exNone := by
      rw [exWordF_look, exLook_none]
      · rfl
      · intro p hp he
        have := List.all_eq_true.1 hex p hp
        rw [he, hax, hl] at this
        simp at this
    unfold absExF
    simp only [hskip, ↓reduceIte]
    exact hc

/-- **The strict enclosure on finite inputs**, from the family's facts: the parity of `F`, the strict
axiom on positive inputs, the tiny path, and the kernel. -/
theorem absInShell_enclX {odd : Bool} {tiny : BitVec 32 → Ends32} {ker : Binary32 → Binary64}
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} {F B : ℝ → ℝ}
    (hF : ∀ t, F (-t) = if odd then -F t else F t) (hB : ∀ t, B (-t) = B t)
    (hTiny : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < 1 / 4096 →
      F32.EnclX (tiny (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (tiny (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (F (F32.val x)))
    (hMain : ∀ x : Binary32, F32.Fin32 x → 1 / 4096 ≤ |F32.val x| →
      (∀ y : Binary32, F32.Fin32 y → |F32.val y - F (F32.val x)| ≤ B (F32.val x) →
        F32.val y = F (F32.val x)) →
      Fin64 (ker x) ∧ F32.Fin32 (rndF (ker x)) ∧
        F32.val (rndF (ker x)) = Model.roundAt F32.fmt (F64.val (ker x)) ∧
        |F64.val (ker x) - F (F32.val x)| ≤ B (F32.val x) ∧ 2 ^ (-150 : ℤ) < |F64.val (ker x)|)
    (htmd : ∀ x : Binary32, F32.Fin32 x → 1 / 4096 ≤ F32.val x →
      match hard.lookup (ExecFloat.Binary.toNatBits x) with
      | some (l, h) => F32.Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
          (F (F32.val x)) ∧ (l ≠ h → ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ F (F32.val x))
      | none => ∀ y : Binary32, F32.Fin32 y → B (F32.val x) < |F32.val y - F (F32.val x)|)
    (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (hhard : absInHardOK odd tiny ker ex hard = true)
    (x : Binary32) (hx : F32.Fin32 x) :
    F32.EnclX (absInShell odd tiny ker ex x).1 (absInShell odd tiny ker ex x).2.1
      (F (F32.val x)) := by
  have hf := word_lt_fin hx
  by_cases ht : |F32.val x| < 1 / 4096
  · have ht' := (tiny_test hx).2 ht
    unfold absInShell
    simp only [hf, ht', ite_true]
    exact hTiny x hx ht
  have hlo : 1 / 4096 ≤ |F32.val x| := not_lt.1 ht
  have ht' : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x39800000#32).toNat := fun h => ht ((tiny_test hx).1 h)
  have va : F32.val (ExecFloat.Binary.abs x) = |F32.val x| := F32.val_abs hx
  refine absTail_enclX hF hB hx (v := ker x) (by unfold absInShell; simp only [hf, ht', ite_true, ite_false])
    (htmd _ (F32.abs_fin hx) (by rw [va]; exact hlo)) (fun hp => ?_) hw hex hhard
  obtain ⟨kf, rf, rv, kb, kz⟩ := hMain x hx hlo hp
  exact ⟨kf, rf, rv, kb, .inr (rv ▸ F32.rn_ne_zero kz)⟩

/-- NaN and the infinities give `[NaN, NaN]`. -/
theorem absInShell_nan (odd : Bool) (tiny : BitVec 32 → Ends32) (ker : Binary32 → Binary64)
    (ex : List (BitVec 32 × BitVec 32)) {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (absInShell odd tiny ker ex x).1 = true ∧
      ExecFloat.Binary.isNaN (absInShell odd tiny ker ex x).2.1 = true := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; exact hx ((F32.fin_iff_word x).2 h)
  have hlt : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat := by
    rw [word_and_abs _ hw, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]; omega
  unfold absInShell
  simp only [hlt, ite_false]
  decide

/-- The signed zeros give `[x, x]` when the tiny path does. -/
theorem absInShell_zero (odd : Bool) {tiny : BitVec 32 → Ends32} (ker : Binary32 → Binary64)
    (ex : List (BitVec 32 × BitVec 32))
    (hz : ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 →
      tiny (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = (x, x, ()))
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    ((absInShell odd tiny ker ex x).1, (absInShell odd tiny ker ex x).2.1) = (x, x) := by
  have ht' := (tiny_test hx).2 (by rw [h0, abs_zero]; norm_num)
  unfold absInShell
  simp only [word_lt_fin hx, ht', ite_true, hz x hx h0]

/-- A grid point below `c = RN(f)` lies at or below `f`. -/
theorem rn_side_dn {c : Binary32} {f : ℝ} (hr : Model.roundAt F32.fmt f = F32.val c)
    (z : Binary32) (hz : F32.Fin32 z) (hzc : F32.val z < F32.val c) : F32.val z ≤ f := by
  by_contra h
  have := Model.roundAt_mono F32.fmt (not_le.1 h).le
  rw [hr, F32.roundAt_of_onGrid (F32.onGrid_val hz)] at this
  linarith

/-- A grid point above `c = RN(f)` lies at or above `f`. -/
theorem rn_side_up {c : Binary32} {f : ℝ} (hr : Model.roundAt F32.fmt f = F32.val c)
    (z : Binary32) (hz : F32.Fin32 z) (hzc : F32.val c < F32.val z) : f ≤ F32.val z := by
  by_contra h
  have := Model.roundAt_mono F32.fmt (not_le.1 h).le
  rw [hr, F32.roundAt_of_onGrid (F32.onGrid_val hz)] at this
  linarith

/-- The facts on a kernel value `v` within `b` of `f ≠ 0`, `|v| ≤ 2^127`, that `absInShell_enclX`
needs, when no binary32 but `f` lies within `b + 2^-150` of `f`: then `+0` does not, so
`|v| > 2^-150`. -/
theorem inMainV {v : Binary64} {f b : ℝ} (kf : Fin64 v) (kb : |F64.val v - f| ≤ b)
    (hv2 : |F64.val v| ≤ 2 ^ (127 : ℤ)) (hf0 : f ≠ 0)
    (hp : ∀ y : Binary32, F32.Fin32 y → |F32.val y - f| ≤ b + 1 / 2 ^ 150 → F32.val y = f) :
    Fin64 v ∧ F32.Fin32 (rndF v) ∧ F32.val (rndF v) = Model.roundAt F32.fmt (F64.val v) ∧
      |F64.val v - f| ≤ b + 1 / 2 ^ 150 ∧ 2 ^ (-150 : ℤ) < |F64.val v| := by
  obtain ⟨rf, rv⟩ := rnd_spec kf hv2
  refine ⟨kf, rf, rv, kb.trans (by have : (0 : ℝ) < 1 / 2 ^ 150 := by positivity
                                   linarith), ?_⟩
  by_contra hz
  rw [not_lt] at hz
  obtain ⟨h0f, h0v⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  apply hf0
  have := hp _ h0f (by
    rw [h0v, Rat.cast_zero, zero_sub, abs_neg]
    have e : (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 150 := by norm_num
    have := abs_sub_abs_le_abs_sub f (F64.val v)
    rw [abs_sub_comm] at this
    rw [e] at hz
    linarith)
  rw [h0v, Rat.cast_zero] at this
  exact this.symm

/-- `inMainV` for `|f| ≤ 1` and `b ≤ 1`. -/
theorem inMain {v : Binary64} {f b : ℝ} (kf : Fin64 v) (kb : |F64.val v - f| ≤ b) (hb1 : b ≤ 1)
    (hf1 : |f| ≤ 1) (hf0 : f ≠ 0)
    (hp : ∀ y : Binary32, F32.Fin32 y → |F32.val y - f| ≤ b + 1 / 2 ^ 150 → F32.val y = f) :
    Fin64 v ∧ F32.Fin32 (rndF v) ∧ F32.val (rndF v) = Model.roundAt F32.fmt (F64.val v) ∧
      |F64.val v - f| ≤ b + 1 / 2 ^ 150 ∧ 2 ^ (-150 : ℤ) < |F64.val v| := by
  refine inMainV kf kb ?_ hf0 hp
  have : (2 : ℝ) ≤ 2 ^ (127 : ℤ) := by
    calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
      _ ≤ 2 ^ (127 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have := abs_sub_abs_le_abs_sub (F64.val v) f
  linarith

end Mathri.F32
