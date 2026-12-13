/-
The interval shell `trigInShell` against a strict enclosure (`Mathri.F32.EnclX`) of a function `F`,
given what the family proves about its kernel and its tiny path (`trigInShell_enclX`), and at the
special inputs (`trigInShell_nan`); and `sinf_in` (`sinInFn_spec`). The part past the tiny path,
`trigTail_enclX`, holds for any program `S` whose ends at `x` come from the kernel (`trigTailF`), with
its hard cases checked by `inHardOK`: the binary32 `sinpi`, `cospi` and `tanpi` use it too.

* Below `2^-12` the tiny path's ends enclose `F` strictly (the family's own lemma).
* Elsewhere the kernel's value `v` is within `B` of `F`, `RN(v)` is a finite nonzero binary32, and the
  strict table-maker's dilemma either lists the ends (the exceptions, checked by running the
  program, and nonzero) or leaves no binary32 within `B` of `F`: then `Mathri.F32.tail_enclX`.

For `sin`, the kernel's value is within `sinfB |x|` of `sin x` (`crSinV_spec`, the binary64 half of
`crMain_spec`); the axiom's `2^-150` beyond that keeps `+0` away from `sin x`, so `|v| > 2^-150`
(`sin x ≠ 0` on a nonzero binary32, as `π` is irrational).
-/
import Mathri.Sin.F32.IN.Fn
import Mathri.Sin.F32.IN.TMD
import Mathri.Sin.F32.CR.Spec
import Mathri.Exp2.F32.IN.Spec
import Mathri.IR.ExHashNodup

namespace Mathri.Sin

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (lookup_mem)
open Mathri.F32 (word32_toNat)

set_option maxRecDepth 8000

/-! ## The shell -/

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

/-- `inHardOK` for `trigInShell`. -/
def trigInHardOK (odd : Bool) (tiny : BitVec 32 → Ends32) (ker : Binary32 → Binary64)
    (ex : List (BitVec 32 × BitVec 32)) (hard : List (ℕ × ℕ × ℕ)) : Bool :=
  inHardOK odd (trigInShell odd tiny ker ex) hard

/-- The words of a list of hard cases: keys of positive binary32 numbers, ends binary32 words. -/
def hardWords (hard : List (ℕ × ℕ × ℕ)) : Bool :=
  hard.all fun p => decide (p.1 < 2 ^ 31) && decide (p.2.1 < 2 ^ 32) && decide (p.2.2 < 2 ^ 32)

/-! ## Negation -/

theorem neg_pinf : -F32.pinf = F32.ninf := by decide +kernel
theorem neg_ninf : -F32.ninf = F32.pinf := by decide +kernel
theorem pinf_not_fin : ¬ F32.Fin32 F32.pinf := by decide +kernel
theorem ninf_not_fin : ¬ F32.Fin32 F32.ninf := by decide +kernel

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
      · exact absurd (e ▸ F32.neg_fin f) pinf_not_fin
      · rw [F32.val_neg f] at e; exact .inr ⟨f, by rw [F32.val_neg fz]; linarith⟩
  · rcases hh with rfl | ⟨f, -⟩
    · exact .inl rfl
    · rcases hlo with e | ⟨-, e⟩
      · exact absurd (e ▸ F32.neg_fin f) ninf_not_fin
      · rw [F32.val_neg f] at e; exact .inr ⟨f, by rw [F32.val_neg fz]; linarith⟩

/-- The negation of a binary32 by its word. -/
theorem ofNatBits_xor {w : ℕ} (hw : w < 2 ^ 32) :
    (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 w ^^^ 0x80000000#32).toNat : Binary32) =
      -(ExecFloat.Binary.ofNatBits w : Binary32) := by
  rw [← F32.ofNatBits_xor_sign, word32_lit _ hw]

/-- `x` and `|x|` by the sign bit of `x`. -/
theorem abs_or_neg (x : Binary32) :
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
    rw [Sin.toNat_xor_sign hw31, ← hxw, ExecFloat.Binary.ofNatBits_toNatBits,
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
theorem tmdIn_signed {F B : ℝ → ℝ} (odd : Bool) (hF : ∀ t, F (-t) = if odd then -F t else F t)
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
theorem val_ne_zero_of_word {n : ℕ} (hn : n < 2 ^ 32) (h0 : n % 2 ^ 31 ≠ 0)
    (hf : F32.Fin32 (ExecFloat.Binary.ofNatBits n : Binary32)) :
    F32.val (ExecFloat.Binary.ofNatBits n : Binary32) ≠ 0 :=
  (F32.val_word_sign _ hf).2.2.1 (by rw [F32.bits_lt32 n hn]; exact h0)

/-- **The strict enclosure from the tail** of a program `S` at `x`: `S x` takes the ends from the
kernel value `v` (`trigTailF`), with the facts on `v` given the strict axiom at `|x|`. -/
theorem trigTail_enclX {odd : Bool} {S : Binary32 → Ends32} {ex : List (BitVec 32 × BitVec 32)}
    {hard : List (ℕ × ℕ × ℕ)} {F B : ℝ → ℝ}
    (hF : ∀ t, F (-t) = if odd then -F t else F t) (hB : ∀ t, B (-t) = B t)
    {x : Binary32} (hx : F32.Fin32 x) {v : Binary64}
    (hSx : S x = trigTailF odd ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) v)
    (hT : match hard.lookup (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) with
      | some (l, h) => F32.Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
          (F (F32.val (ExecFloat.Binary.abs x))) ∧
          (l ≠ h → ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ F (F32.val (ExecFloat.Binary.abs x)))
      | none => ∀ y : Binary32, F32.Fin32 y →
          B (F32.val (ExecFloat.Binary.abs x)) < |F32.val y - F (F32.val (ExecFloat.Binary.abs x))|)
    (hMain : (∀ y : Binary32, F32.Fin32 y → |F32.val y - F (F32.val x)| ≤ B (F32.val x) →
        F32.val y = F (F32.val x)) →
      Fin64 v ∧ F32.Fin32 (rndF v) ∧ F32.val (rndF v) = Model.roundAt F32.fmt (val v) ∧
        |val v - F (F32.val x)| ≤ B (F32.val x) ∧ (val v = 0 ∨ F32.val (rndF v) ≠ 0))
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
    fun hl l0 hh h0 => ⟨fun _ f e => absurd e (val_ne_zero_of_word hl l0 f),
      fun _ f e => absurd e (val_ne_zero_of_word hh h0 f)⟩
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
    unfold trigTailF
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
    unfold trigExF
    simp only [hskip, ↓reduceIte]
    exact hc


/-- **The strict enclosure on finite inputs**, from the family's facts: the parity of `F`, the strict
axiom on positive inputs, the tiny path, and the kernel. -/
theorem trigInShell_enclX {odd : Bool} {tiny : BitVec 32 → Ends32} {ker : Binary32 → Binary64}
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} {F B : ℝ → ℝ}
    (hF : ∀ t, F (-t) = if odd then -F t else F t) (hB : ∀ t, B (-t) = B t)
    (hTiny : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < 1 / 4096 →
      F32.EnclX (tiny (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (tiny (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (F (F32.val x)))
    (hMain : ∀ x : Binary32, F32.Fin32 x → 1 / 4096 ≤ |F32.val x| →
      (∀ y : Binary32, F32.Fin32 y → |F32.val y - F (F32.val x)| ≤ B (F32.val x) →
        F32.val y = F (F32.val x)) →
      Fin64 (ker x) ∧ F32.Fin32 (rndF (ker x)) ∧
        F32.val (rndF (ker x)) = Model.roundAt F32.fmt (val (ker x)) ∧
        |val (ker x) - F (F32.val x)| ≤ B (F32.val x) ∧ 2 ^ (-150 : ℤ) < |val (ker x)|)
    (htmd : ∀ x : Binary32, F32.Fin32 x → 1 / 4096 ≤ F32.val x →
      match hard.lookup (ExecFloat.Binary.toNatBits x) with
      | some (l, h) => F32.Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
          (F (F32.val x)) ∧ (l ≠ h → ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ F (F32.val x))
      | none => ∀ y : Binary32, F32.Fin32 y → B (F32.val x) < |F32.val y - F (F32.val x)|)
    (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (hhard : trigInHardOK odd tiny ker ex hard = true)
    (x : Binary32) (hx : F32.Fin32 x) :
    F32.EnclX (trigInShell odd tiny ker ex x).1 (trigInShell odd tiny ker ex x).2.1
      (F (F32.val x)) := by
  have hf := word_lt_fin hx
  by_cases ht : |F32.val x| < 1 / 4096
  · have ht' := (tiny_test hx).2 ht
    unfold trigInShell
    simp only [hf, ht', ite_true]
    exact hTiny x hx ht
  have hlo : 1 / 4096 ≤ |F32.val x| := not_lt.1 ht
  have ht' : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x39800000#32).toNat := fun h => ht ((tiny_test hx).1 h)
  have va : F32.val (ExecFloat.Binary.abs x) = |F32.val x| := F32.val_abs hx
  refine trigTail_enclX hF hB hx (v := ker x) (by unfold trigInShell; simp only [hf, ht', ite_true, ite_false])
    (htmd _ (F32.abs_fin hx) (by rw [va]; exact hlo)) (fun hp => ?_) hw hex hhard
  obtain ⟨kf, rf, rv, kb, kz⟩ := hMain x hx hlo hp
  exact ⟨kf, rf, rv, kb, .inr (rv ▸ F32.rn_ne_zero kz)⟩

/-- NaN and the infinities give `[NaN, NaN]`. -/
theorem trigInShell_nan (odd : Bool) (tiny : BitVec 32 → Ends32) (ker : Binary32 → Binary64)
    (ex : List (BitVec 32 × BitVec 32)) {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (trigInShell odd tiny ker ex x).1 = true ∧
      ExecFloat.Binary.isNaN (trigInShell odd tiny ker ex x).2.1 = true := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; exact hx ((F32.fin_iff_word x).2 h)
  have hlt : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat := by
    rw [word_and_abs _ hw, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]; omega
  unfold trigInShell
  simp only [hlt, ite_false]
  decide

/-- The signed zeros give `[x, x]` when the tiny path does. -/
theorem trigInShell_zero (odd : Bool) {tiny : BitVec 32 → Ends32} (ker : Binary32 → Binary64)
    (ex : List (BitVec 32 × BitVec 32))
    (hz : ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 →
      tiny (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = (x, x, ()))
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    ((trigInShell odd tiny ker ex x).1, (trigInShell odd tiny ker ex x).2.1) = (x, x) := by
  have ht' := (tiny_test hx).2 (by rw [h0, abs_zero]; norm_num)
  unfold trigInShell
  simp only [word_lt_fin hx, ht', ite_true, hz x hx h0]

/-! ## Near zero -/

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

/-- The ends of `sinTinyF` enclose `sin x` below `2^-12`. -/
theorem sinTiny_encl {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.Encl (sinTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (sinTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Real.sin (F32.val x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x hx
  unfold sinTinyF
  rw [word_and_abs _ hw, word32_toNat x]
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]
    rw [s4 hz, Real.sin_zero, ← s4 hz]
    exact F32.encl_self hx
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  have hx0 := s3 hz
  have hr := roundAt_sin_tiny (F32.onGrid_val hx) hx0 ht
  have hpos : 0 < ExecFloat.Binary.toNatBits x := by omega
  have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat =
      ExecFloat.Binary.toNatBits x - 1 := F32.word32_sub_one hpos hw
  simp only [hz', ite_false, endsW_eq, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits, e1]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hs' : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_true]
    have xp : 0 < F32.val x := lt_of_le_of_ne (s1 hs) (Ne.symm hx0)
    obtain ⟨fP, -, lP, aP⟩ := F32.prev_spec (.inl ⟨hx, xp⟩)
    exact F32.encl_dn hx (.inr ⟨fP, lP hx⟩) (fun z hz hzc => ⟨fP, aP z hz (.inr hzc)⟩)
      (Real.sin_le xp.le) (rn_side_dn hr)
  · have hs' : ¬ ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_false]
    have xn : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) hx0
    obtain ⟨fN, lN, aN⟩ := F32.next_neg hx xn
    have h1 : F32.val x ≤ Real.sin (F32.val x) := by
      have := Real.sin_le (x := -F32.val x) (by linarith)
      rw [Real.sin_neg] at this; linarith
    exact F32.encl_up hx (.inr ⟨fN, lN⟩) (fun z hz hcz => ⟨fN, aN z hz hcz⟩) h1 (rn_side_up hr)

/-- The ends of `sinTinyF` enclose `sin x` strictly below `2^-12`: `[x, x]` at the zeros, and
elsewhere `sin x` rounds to nearest to `x ≠ sin x`; the inner end has the sign of `x`. -/
theorem sinTiny_enclX {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.EnclX (sinTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (sinTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Real.sin (F32.val x)) := by
  have hE := sinTiny_encl hx ht
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x hx
  have hpi := Real.pi_gt_three
  unfold sinTinyF at hE ⊢
  rw [word_and_abs _ hw, word32_toNat x] at hE ⊢
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]
    rw [s4 hz, Real.sin_zero, ← s4 hz]
    exact F32.enclX_self hx
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  have hx0 := s3 hz
  have hr := roundAt_sin_tiny (F32.onGrid_val hx) hx0 ht
  have hpos : 0 < ExecFloat.Binary.toNatBits x := by omega
  have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat =
      ExecFloat.Binary.toNatBits x - 1 := F32.word32_sub_one hpos hw
  simp only [hz', ite_false, endsW_eq, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits, e1] at hE ⊢
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hs' : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_true] at hE ⊢
    have xp : 0 < F32.val x := lt_of_le_of_ne (s1 hs) (Ne.symm hx0)
    refine F32.enclX_rn hE hr (Real.sin_lt xp).ne (fun _ _ _ => ?_) (fun hn => absurd hn ?_)
    · rw [F32.signBit_word _ (by omega)]; simp only [decide_eq_false_iff_not]; omega
    · exact not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi xp.le (by
        have := le_abs_self (F32.val x); linarith))
  · have hs' : ¬ ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_false] at hE ⊢
    have xn : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) hx0
    have hsx : F32.val x < Real.sin (F32.val x) := by
      have := Real.sin_lt (x := -F32.val x) (by linarith)
      rw [Real.sin_neg] at this; linarith
    refine F32.enclX_rn hE hr hsx.ne' (fun hp => absurd hp ?_) (fun _ _ _ => ?_)
    · exact not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le xn.le (by
        have := neg_abs_le (F32.val x); linarith))
    · rw [F32.signBit_word _ (by omega)]; simp only [decide_eq_true_eq]; omega

/-! ## The kernel -/

/-- `sin x ≠ 0` on a nonzero grid point: `π` is irrational. -/
theorem sin_ne_zero_of_grid {x : ℝ} (hg : F32.OnGrid x) (h0 : x ≠ 0) : Real.sin x ≠ 0 := by
  intro hs
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
  obtain ⟨m, e, rfl, -, -⟩ := hg
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hn; exact h0 hn.symm
  exact irrational_pi ⟨(m : ℚ) * 2 ^ e / n, by push_cast; field_simp; linarith⟩

/-- `cos x ≠ 0` on a grid point: `π` is irrational. -/
theorem cos_ne_zero_of_grid {x : ℝ} (hg : F32.OnGrid x) : Real.cos x ≠ 0 := by
  intro hc
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
  obtain ⟨m, e, rfl, -, -⟩ := hg
  have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by
    intro h
    have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  exact irrational_pi ⟨2 * (m : ℚ) * 2 ^ e / (2 * k + 1), by push_cast; field_simp; linarith⟩

/-- The binary64 value of the kernel, on an input `|x| ≥ 2^-12`: within `sinfB |x|` of `sin x`. -/
theorem crSinV_spec {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} (hP : P.ok = true)
    (hW : W.ok P hard = true)
    (hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
      Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ))
    (hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * W.qD0 + (Real.pi / 128) ^ 2 / 2) +
        S ^ 2 * (P.c0 * W.qD1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
          1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2))
    (hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * W.qS0 + (Real.pi / 128) ^ 2 / 6) +
        S ^ 2 * (P.s0 * W.qS1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
          1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6))
    (x : Binary32) (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (crSinVF W x) ∧
      |val (crSinVF W x) - Real.sin (F32.val x)| ≤ Mathri.TMD.sinfB |F32.val x| := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨h20f, h20v⟩ := Mathri.F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_d2
  unfold crSinVF
  by_cases hf : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32)
  · -- the fast path
    simp only [hf, ite_true]
    have hxs : |F32.val x| < 2 ^ 20 := by
      have := (F32.lt_iff (F32.abs_fin hx) h20f).1 hf
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hidx, hfin, hT, htT⟩ := crRed_spec hx hlo hxs
    have hi : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32).toNat % 256 =
        (K % 256).toNat := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have h1 : ExecFloat.Binary.toNatBits (crRedF x).2 % 2 ^ 64 % 2 ^ 32 % 256 =
          ExecFloat.Binary.toNatBits (crRedF x).2 % 256 := by omega
      rw [h1]; omega
    have hδ : 1 / 2 ^ 77 * |F32.val x| ≤ 1 / 2 ^ 40 := by
      have : 1 / 2 ^ 77 * |F32.val x| ≤ 1 / 2 ^ 77 * 2 ^ 20 :=
        mul_le_mul_of_nonneg_left hxs.le (by positivity)
      linarith [show (1 : ℝ) / 2 ^ 77 * 2 ^ 20 ≤ 1 / 2 ^ 40 by norm_num]
    obtain ⟨hkf, hkb⟩ := crKer_spec hP hW hencl hoc hos (x := F32.val x) hi hfin (by positivity) hδ
      hT htT
    have hB : Mathri.TMD.sinfB |F32.val x| = 25 / 2 ^ 54 * |Real.sin (|F32.val x|)| +
        |F32.val x| / 2 ^ 80 := by
      unfold Mathri.TMD.sinfB; simp only [hxs, ↓reduceIte]
    have hsa : |Real.sin (|F32.val x|)| = |Real.sin (F32.val x)| := by
      rcases le_or_gt 0 (F32.val x) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, abs_neg]
    refine ⟨hkf, hkb.trans ?_⟩
    rw [hB, hsa]
    have : 3 * (Real.pi / 128 * (1 / 2 ^ 77 * |F32.val x|)) + 1 / 2 ^ 190 ≤ |F32.val x| / 2 ^ 80 := by
      have : (1 : ℝ) / 2 ^ 190 ≤ (1 / 4096) / 2 ^ 82 := by norm_num
      have : (1 / 4096) / 2 ^ 82 ≤ |F32.val x| / 2 ^ 82 := by gcongr
      nlinarith
    linarith
  · -- the Payne–Hanek path
    simp only [hf, ite_false]
    have hbig : 2 ^ 20 ≤ |F32.val x| := by
      have := not_lt.1 (fun h => hf ((F32.lt_iff (F32.abs_fin hx) h20f).2 h))
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hidx, hfin, hT, htT⟩ := crPH_spec Mathri.Real.piLo270_lt Mathri.Real.lt_piHi270 l0 l1 l2
      l3 hrows x hx hbig
    set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
    have hi : (crPHF W.T0 W.T1 W.T2 W.T3 ux).2.toNat % 256 = (K % 256).toNat := by
      have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
      omega
    obtain ⟨hkf, hkb⟩ := crKer_spec hP hW hencl hoc hos (x := |F32.val x|) hi hfin (by positivity)
      (by norm_num) (hT.trans (by norm_num)) htT
    have hB : Mathri.TMD.sinfB |F32.val x| = 25 / 2 ^ 54 * |Real.sin (|F32.val x|)| + 1 / 2 ^ 90 := by
      unfold Mathri.TMD.sinfB; simp only [not_lt.2 hbig, ↓reduceIte]
    have hb : |val (crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2) -
        Real.sin (|F32.val x|)| ≤ Mathri.TMD.sinfB |F32.val x| := hkb.trans (by
      rw [hB]
      have : 3 * (Real.pi / 128 * (1 / 2 ^ 95)) + 1 / 2 ^ 190 ≤ (1 : ℝ) / 2 ^ 90 := by nlinarith
      linarith)
    obtain ⟨h0f, h0v⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    by_cases hn : x < (ExecFloat.Binary.ofNatBits 0 : Binary32)
    · simp only [hn, ite_true]
      have hneg : F32.val x < 0 := by
        have := (F32.lt_iff hx h0f).1 hn; rw [h0v] at this; push_cast at this; exact this
      refine ⟨F64.neg_fin hkf, ?_⟩
      rw [F64.val_neg hkf]
      rw [abs_of_neg hneg] at hb ⊢
      rw [Real.sin_neg] at hb
      rw [show -val (crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2) -
        Real.sin (F32.val x) = -(val (crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1
          (crPHF W.T0 W.T1 W.T2 W.T3 ux).2) - -Real.sin (F32.val x)) by ring, abs_neg]
      exact hb
    · simp only [hn, ite_false]
      have hpos : 0 ≤ F32.val x := not_lt.1 (fun h => hn ((F32.lt_iff hx h0f).2 (by
        rw [h0v]; push_cast; exact h)))
      rw [abs_of_nonneg hpos] at hb ⊢
      exact ⟨hkf, hb⟩

/-- The facts on a kernel value `v` within `b` of `f ≠ 0`, `|v| ≤ 2^127`, that `trigInShell_enclX`
needs, when no binary32 but `f` lies within `b + 2^-150` of `f`: then `+0` does not, so
`|v| > 2^-150`. -/
theorem inMainV {v : Binary64} {f b : ℝ} (kf : Fin64 v) (kb : |val v - f| ≤ b)
    (hv2 : |val v| ≤ 2 ^ (127 : ℤ)) (hf0 : f ≠ 0)
    (hp : ∀ y : Binary32, F32.Fin32 y → |F32.val y - f| ≤ b + 1 / 2 ^ 150 → F32.val y = f) :
    Fin64 v ∧ F32.Fin32 (rndF v) ∧ F32.val (rndF v) = Model.roundAt F32.fmt (val v) ∧
      |val v - f| ≤ b + 1 / 2 ^ 150 ∧ 2 ^ (-150 : ℤ) < |val v| := by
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
    have := abs_sub_abs_le_abs_sub f (val v)
    rw [abs_sub_comm] at this
    rw [e] at hz
    linarith)
  rw [h0v, Rat.cast_zero] at this
  exact this.symm

/-- `inMainV` for `|f| ≤ 1` and `b ≤ 1`. -/
theorem inMain {v : Binary64} {f b : ℝ} (kf : Fin64 v) (kb : |val v - f| ≤ b) (hb1 : b ≤ 1)
    (hf1 : |f| ≤ 1) (hf0 : f ≠ 0)
    (hp : ∀ y : Binary32, F32.Fin32 y → |F32.val y - f| ≤ b + 1 / 2 ^ 150 → F32.val y = f) :
    Fin64 v ∧ F32.Fin32 (rndF v) ∧ F32.val (rndF v) = Model.roundAt F32.fmt (val v) ∧
      |val v - f| ≤ b + 1 / 2 ^ 150 ∧ 2 ^ (-150 : ℤ) < |val v| := by
  refine inMainV kf kb ?_ hf0 hp
  have : (2 : ℝ) ≤ 2 ^ (127 : ℤ) := by
    calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
      _ ≤ 2 ^ (127 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have := abs_sub_abs_le_abs_sub (val v) f
  linarith

theorem sinfB_le_one (x : ℝ) : Mathri.TMD.sinfB |x| ≤ 1 := by
  unfold Mathri.TMD.sinfB
  have := Real.abs_sin_le_one |x|
  split_ifs with h
  · have : |x| / 2 ^ 80 ≤ 2 ^ 20 / 2 ^ 80 := by gcongr
    have : (2 : ℝ) ^ 20 / 2 ^ 80 ≤ 1 / 2 := by norm_num
    nlinarith [abs_nonneg (Real.sin |x|)]
  · nlinarith [abs_nonneg (Real.sin |x|)]

/-! ## `sinf_in` -/

theorem sinInFn_run (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash)
    (x : Binary32) : (sinInFn W ex name H).run x =
      ((trigInShell true sinTinyF (crSinVF W) ex x).1,
        (trigInShell true sinTinyF (crSinVF W) ex x).2.1) := by
  rw [Fn1I.run, show (sinInFn W ex name H).body = trigInShellIR true sinTinyIR (crSinVIR W) ex H from rfl,
    trigInShellIR_eval true (fun x => sinTinyIR_eval _ x) (crSinVIR_eval W) ex H x]

/-- **The strict enclosure of `sin x`**, given the strict axiom, with its hard cases as exceptions. -/
theorem sinInFn_spec {P : CRTab} {W : CRWords} {hard0 : List (ℕ × ℕ)} (hP : P.ok = true)
    (hW : W.ok P hard0 = true)
    (hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
      Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ))
    (hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * W.qD0 + (Real.pi / 128) ^ 2 / 2) +
        S ^ 2 * (P.c0 * W.qD1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
          1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2))
    (hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * W.qS0 + (Real.pi / 128) ^ 2 / 6) +
        S ^ 2 * (P.s0 * W.qS1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
          1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6))
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.SinfInTMD hard)
    (hhard : trigInHardOK true sinTinyF (crSinVF W) ex hard = true) :
    SinSpec32In (sinInFn W ex name H).run := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [sinInFn_run]
    refine trigInShell_enclX (F := Real.sin) (B := Mathri.TMD.sinfInB)
      (fun t => by simp [Real.sin_neg]) (fun t => by simp [Mathri.TMD.sinfInB, abs_neg])
      (fun x hx ht => sinTiny_enclX hx ht) (fun x hx hlo hp => ?_) htmd hw hex hhard x hx
    obtain ⟨kf, kb⟩ := crSinV_spec hP hW hencl hoc hos x hx hlo
    have hx0 : F32.val x ≠ 0 := by
      intro h; rw [h, abs_zero] at hlo; norm_num at hlo
    exact inMain kf kb (sinfB_le_one _) (Real.abs_sin_le_one _)
      (sin_ne_zero_of_grid (F32.onGrid_val hx) hx0) hp
  · rw [sinInFn_run]; exact trigInShell_nan _ _ _ _ hx
  · rw [sinInFn_run]
    refine trigInShell_zero _ _ _ (fun x hx h0 => ?_) hx h0
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    obtain ⟨-, -, -, s4⟩ := F32.val_word_sign x hx
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
    unfold sinTinyF
    rw [word_and_abs _ hw, hz]
    simp only [show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]

end Mathri.Sin
