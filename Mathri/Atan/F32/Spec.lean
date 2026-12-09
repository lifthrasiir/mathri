/-
The binary32 `atan`, `asin` and `acos` of `Mathri.Atan.F32.Fn` against their promises, from the
kernels (`atanKer_spec`, `asinKer_spec`, `acosKer_spec`: within `atB` of the function).

Without exceptions they are faithful with no axiom (`atanfFn_faithful`, …): `12·2^-53` is below
half an ulp. With the hard cases of `Mathri.TMD.atanf_tmd` (and `asinf_tmd`, `acosf_tmd`) as
exceptions they are correctly rounded (`atanfFn_cr`, …). The odd functions round `F(|x|)` and flip
the sign, and `RN` is odd; their axioms are on the words of `|x|`.
-/
import Mathri.Atan.Spec
import Mathri.Atan.F32.AtanKer
import Mathri.Atan.F32.AsinKer
import Mathri.Atan.F32.CR.TMD
import Mathri.F32.Sign
import Mathri.Sin.F32.CR.Spec
import Mathri.Sin.F32.P0.Faithful
import Mathri.Sin.F32.P0.CW

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## Words -/

theorem bits32_lt (x : Binary32) : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
  (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow

theorem wordOf_toNat (x : Binary32) : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits32_lt x)]

theorem ax_toNat (x : Binary32) :
    (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  word_abs_toNat _ (bits32_lt x)

/-- The word of `|x|`. -/
theorem toNatBits_abs (x : Binary32) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = (wordOf x &&& 0x7fffffff#32).toNat := by
  rw [F32.toNatBits_abs32, ax_toNat]

theorem sign_mask32 (w : ℕ) (hw : w < 2 ^ 32) :
    (BitVec.ofNat 32 w &&& 0x80000000#32) = if w < 2 ^ 31 then 0#32 else 0x80000000#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow]
  split_ifs with h
  · have : w.testBit 31 = false := Nat.testBit_lt_two_pow h
    simp [this]
  · have : w.testBit 31 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    simp [this]

/-- The sign step: `r` for a clear sign bit, `-r` otherwise. -/
theorem sgnOr_eq (x r : Binary32) :
    sgnOr r (wordOf x) = if ExecFloat.Binary.toNatBits x < 2 ^ 31 then r else -r := by
  unfold sgnOr
  rw [sign_mask32 _ (bits32_lt x)]
  split_ifs
  · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits32_lt r),
      ExecFloat.Binary.ofNatBits_toNatBits]
  · exact F32.ofNatBits_xor_sign r

/-- A finite `x` passes the finiteness test. -/
theorem fin_ax {x : Binary32} (hx : F32.Fin32 x) :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := by
  have hfw := (F32.fin_iff_word x).1 hx
  have := bits32_lt x
  rw [ax_toNat, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]; omega

/-! ## The exceptions -/

/-- The exceptions of a list of hard cases. -/
def exOf (hard : List (ℕ × ℕ)) : List (BitVec 32 × BitVec 32) :=
  hard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2)

/-- What the shells need of the hard cases: words, and finite results. -/
def HardOK (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p => decide (p.1 < 2 ^ 32) && decide (p.2 < 2 ^ 32) &&
    ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits p.2 : Binary32)

theorem atExF_exOf (hard : List (ℕ × ℕ)) (hok : HardOK hard = true) (k : BitVec 32)
    (d : Binary32) :
    atExF (exOf hard) k d = match hard.lookup k.toNat with
      | some y => ExecFloat.Binary.ofNatBits y
      | none => d := by
  induction hard with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w, y⟩ := p
    simp only [HardOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hw, hy⟩, -⟩, hl⟩ := hok
    simp only [exOf, List.map_cons, atExF]
    have e : ((k ^^^ BitVec.ofNat 32 w).toNat < (1#32).toNat) ↔ k.toNat = w := by
      constructor
      · intro h
        have h0 : k ^^^ BitVec.ofNat 32 w = 0#32 := BitVec.eq_of_toNat_eq (by simp at h ⊢; omega)
        have : k = BitVec.ofNat 32 w := by
          have := congrArg (· ^^^ BitVec.ofNat 32 w) h0
          simpa [BitVec.xor_assoc] using this
        rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
      · intro h
        have : k = BitVec.ofNat 32 w := by
          apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
        rw [this, BitVec.xor_self]; decide
    by_cases hk : k.toNat = w
    · have hc : (k ^^^ BitVec.ofNat 32 w).toNat < (1#32).toNat := e.2 hk
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      simp only [List.lookup_cons, hk, beq_self_eq_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy]
    · have hc : ¬ (k ^^^ BitVec.ofNat 32 w).toNat < (1#32).toNat := fun h => hk (e.1 h)
      have hb : (k.toNat == w) = false := by simpa using hk
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      simp only [List.lookup_cons, hb]
      exact ih hl

theorem hard_fin {hard : List (ℕ × ℕ)} (hok : HardOK hard = true) {w y : ℕ}
    (h : hard.lookup w = some y) : F32.Fin32 (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have := List.all_eq_true.1 hok _ (lookup_mem h)
  simp only [Bool.and_eq_true] at this
  exact this.2

/-! ## Rounding a kernel -/

/-- The rounded kernel, against `F ∈ [0, 4]`. -/
theorem rnd_ker {K : Binary64} {F : ℝ} (hK : Fin64 K) (hF0 : 0 ≤ F) (hF2 : F ≤ 4)
    (hb : |val K - F| ≤ atB F) :
    F32.Fin32 (rndF K) ∧ F32.val (rndF K) = Model.roundAt F32.fmt (val K) := by
  apply rnd_spec hK
  have := abs_le_of_sub hb
  unfold atB at this
  rw [abs_of_nonneg hF0] at this
  have h127 : (8 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  linarith

theorem atB_le_half_ulp (F : ℝ) (hF0 : 0 ≤ F) : atB F ≤ F32.ulp F / 2 := by
  have h := half_ulp_rel F
  rw [abs_of_nonneg hF0] at h
  unfold atB
  have : (12 : ℝ) / 2 ^ 53 ≤ 2 ^ (-25 : ℤ) := by norm_num
  nlinarith

/-- **Faithful**: `F(|x|)`, rounded. -/
theorem rnd_faithful {K : Binary64} {F : ℝ} (hK : Fin64 K) (hF0 : 0 ≤ F) (hF2 : F ≤ 4)
    (hb : |val K - F| ≤ atB F) :
    F32.Fin32 (rndF K) ∧ |F32.val (rndF K) - F| ≤ F32.ulp F := by
  obtain ⟨f, v⟩ := rnd_ker hK hF0 hF2 hb
  exact ⟨f, v ▸ F32.faithful (hb.trans (atB_le_half_ulp F hF0))⟩

/-- **Correctly rounded**, by the axiom or the exceptions. -/
theorem rnd_cr {K : Binary64} {F : ℝ} (hK : Fin64 K) (hF0 : 0 ≤ F) (hF2 : F ≤ 4)
    (hb : |val K - F| ≤ atB F) {hard : List (ℕ × ℕ)} (hok : HardOK hard = true) {w : BitVec 32}
    (htmd : match hard.lookup w.toNat with
      | some y => Model.roundAt F32.fmt F = F32.val (ExecFloat.Binary.ofNatBits y : Binary32)
      | none => Model.roundAt F32.fmt (F - Mathri.TMD.atanfB F) =
          Model.roundAt F32.fmt (F + Mathri.TMD.atanfB F)) :
    F32.Fin32 (atExF (exOf hard) w (rndF K)) ∧
      F32.val (atExF (exOf hard) w (rndF K)) = Model.roundAt F32.fmt F := by
  rw [atExF_exOf hard hok]
  cases hl : hard.lookup w.toNat with
  | none =>
    rw [hl] at htmd
    obtain ⟨f, v⟩ := rnd_ker hK hF0 hF2 hb
    have hB : Mathri.TMD.atanfB F = atB F := by
      unfold Mathri.TMD.atanfB atB; rw [abs_of_nonneg hF0]
    rw [hB] at htmd
    exact ⟨f, v.trans (round_eq_of_tmd (by unfold atB; positivity) htmd hb)⟩
  | some y =>
    rw [hl] at htmd
    exact ⟨hard_fin hok hl, htmd.symm⟩

/-! ## The odd shells -/

/-- Putting the sign back on `RN(F(|x|))` or a value within an ulp of `F(|x|)`. -/
theorem odd_sign {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x r : Binary32} (hx : F32.Fin32 x)
    (hr : F32.Fin32 r) :
    F32.Fin32 (sgnOr r (wordOf x)) ∧
      F32.val (sgnOr r (wordOf x)) - g (F32.val x) = (if ExecFloat.Binary.toNatBits x < 2 ^ 31
        then 1 else -1) * (F32.val r - g (|F32.val x|)) := by
  obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
  rw [sgnOr_eq]
  split_ifs with h
  · refine ⟨hr, ?_⟩; rw [abs_of_nonneg (hs0 h)]; ring
  · refine ⟨F32.neg_fin hr, ?_⟩
    rw [F32.val_neg hr, abs_of_nonpos (hs1 (by omega)), hodd]; ring

theorem odd_faithful {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32} (hx : F32.Fin32 x)
    {K : Binary64} (hK : Fin64 K) (hF0 : 0 ≤ g (|F32.val x|)) (hF2 : g (|F32.val x|) ≤ 4)
    (hb : |val K - g (|F32.val x|)| ≤ atB (g (|F32.val x|))) :
    F32.Fin32 (sgnOr (rndF K) (wordOf x)) ∧
      |F32.val (sgnOr (rndF K) (wordOf x)) - g (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (g (F32.val x)) := by
  obtain ⟨f, e⟩ := rnd_faithful hK hF0 hF2 hb
  obtain ⟨f', e'⟩ := odd_sign hodd hx f
  refine ⟨f', ?_⟩
  rw [e', abs_mul, zpow_zero, one_mul]
  have hu : F32.ulp (g (F32.val x)) = F32.ulp (g (|F32.val x|)) := by
    obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [abs_of_nonneg (hs0 h)]
    · rw [abs_of_nonpos (hs1 (by omega)), hodd, ulp_neg]
  rw [hu]
  have : |(if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by
    split_ifs <;> simp
  rw [this, one_mul]; exact e

theorem odd_cr {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32} (hx : F32.Fin32 x)
    {K : Binary64} (hK : Fin64 K) (hF0 : 0 ≤ g (|F32.val x|)) (hF2 : g (|F32.val x|) ≤ 4)
    (hb : |val K - g (|F32.val x|)| ≤ atB (g (|F32.val x|))) {hard : List (ℕ × ℕ)}
    (hok : HardOK hard = true) {dom : ℕ → Prop} (htmd : Mathri.TMD.ArcTMD g dom hard)
    (hdom : dom (wordOf x &&& 0x7fffffff#32).toNat) :
    F32.Fin32 (sgnOr (atExF (exOf hard) (wordOf x &&& 0x7fffffff#32) (rndF K)) (wordOf x)) ∧
      F32.val (sgnOr (atExF (exOf hard) (wordOf x &&& 0x7fffffff#32) (rndF K)) (wordOf x)) =
        Model.roundAt F32.fmt (g (F32.val x)) := by
  have h := htmd (ExecFloat.Binary.abs x) (F32.abs_fin hx) (by rw [toNatBits_abs]; exact hdom)
  rw [toNatBits_abs, F32.val_abs hx] at h
  obtain ⟨f, e⟩ := rnd_cr hK hF0 hF2 hb hok h
  obtain ⟨f', e'⟩ := odd_sign hodd hx f
  refine ⟨f', ?_⟩
  have := congrArg (· + g (F32.val x)) e'
  simp only [sub_add_cancel] at this
  rw [this, e]
  obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
  split_ifs with hs
  · rw [abs_of_nonneg (hs0 hs)]; ring
  · rw [abs_of_nonpos (hs1 (by omega)), hodd, Model.roundAt_neg_nearest]; ring

/-! ## atanf -/

theorem atan_bnd (t : ℝ) (h : 0 ≤ t) : 0 ≤ Real.arctan t ∧ Real.arctan t ≤ 4 :=
  ⟨Real.arctan_nonneg.2 h, (Real.arctan_lt_pi_div_two t).le.trans
    (by linarith [Real.pi_lt_four])⟩

theorem atanfG_fin (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) :
    atanfG ker ex x = sgnOr (atExF ex (wordOf x &&& 0x7fffffff#32)
      (rndF (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x) := by
  unfold atanfG; rw [ite_eq_left_of_eq_true _ _ (eq_true (fin_ax hx))]

theorem nan_not_fin {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) : ¬ F32.Fin32 x := by
  intro hf
  have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
  exact Bool.false_ne_true (this.symm.trans hf)

/-- A NaN's word without the sign bit is above that of `∞`. -/
theorem nan_ax {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat := by
  have hnf := nan_not_fin hx
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; exact hnf ((F32.fin_iff_word x).2 h)
  rw [ax_toNat, show (0x7f800001#32).toNat = 255 * 2 ^ 23 + 1 from rfl]
  intro hlt
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 255 * 2 ^ 23 := by have := bits32_lt x; omega
  -- then `x` is an infinity
  have hinf : x = ExecFloat.Binary.ofNatBits 0x7f800000 ∨ x = ExecFloat.Binary.ofNatBits 0xff800000 := by
    have := bits32_lt x
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7f800000 ∨
        ExecFloat.Binary.toNatBits x = 0xff800000) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
  rcases hinf with h | h <;> rw [h] at hx <;> exact absurd hx (by decide)

theorem nan32_isNaN : ExecFloat.Binary.isNaN nan32 = true := by decide

/-- `atanf` on NaN and `±∞`. -/
theorem atanfG_ends (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (atanfG ker ex x) = true) ∧
    atanfG ker ex (ExecFloat.Binary.ofNatBits 0x7f800000) = ExecFloat.Binary.ofNatBits 0x3fc90fdb ∧
    atanfG ker ex (ExecFloat.Binary.ofNatBits 0xff800000) = ExecFloat.Binary.ofNatBits 0xbfc90fdb := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have h1 := nan_ax hx
    have h0 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    unfold atanfG; rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]; exact nan32_isNaN
  · unfold atanfG; simp +decide only [ite_true, ite_false]
  · unfold atanfG; simp +decide only [ite_true, ite_false]

/-- `±0` give `±0`, given that they do on the two words. -/
theorem zeros_of {f : Binary32 → Binary32}
    (h0 : f (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0)
    (h1 : f (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0x80000000) :
    ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x := by
  intro x hx hv
  obtain ⟨-, -, hnz, -⟩ := F32.val_word_sign x hx
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra h; exact hnz h hv
  have := bits32_lt x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000)
    with h | h
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; exact h0
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; exact h1

/-- The zeros, checked on an instance. -/
def ZeroOK (f : Binary32 → Binary32) : Bool :=
  ExecFloat.Binary.toNatBits (f (ExecFloat.Binary.ofNatBits 0)) == 0 &&
    ExecFloat.Binary.toNatBits (f (ExecFloat.Binary.ofNatBits 0x80000000)) == 0x80000000

theorem zeros_of_ok {f : Binary32 → Binary32} (h : ZeroOK f = true) :
    ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x := by
  simp only [ZeroOK, Bool.and_eq_true, beq_iff_eq] at h
  apply zeros_of
  · have e := congrArg (fun n => (ExecFloat.Binary.ofNatBits n : Binary32)) h.1
    rwa [ExecFloat.Binary.ofNatBits_toNatBits] at e
  · have e := congrArg (fun n => (ExecFloat.Binary.ofNatBits n : Binary32)) h.2
    rwa [ExecFloat.Binary.ofNatBits_toNatBits] at e

/-- **`atanf`, faithful** without exceptions, with no axiom. -/
theorem atanfFn_faithful {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) (hz : ZeroOK (atanfF W []) = true) :
    AtanSpec32 (atanfFn W [] name).run 0 := by
  have hrun : (atanfFn W [] name).run = atanfF W [] := funext (atanfFn_run W [] name)
  rw [hrun]
  obtain ⟨hn, hi, hni⟩ := atanfG_ends (atanKerF W) []
  refine ⟨fun x hx => ?_, hn, hi, hni, zeros_of_ok hz⟩
  rw [atanfF, atanfG_fin _ _ hx]
  obtain ⟨hK, hb⟩ := atanKer_spec hI hx
  obtain ⟨h0, h2⟩ := atan_bnd _ (abs_nonneg (F32.val x))
  exact odd_faithful Real.arctan_neg hx hK h0 h2 hb

/-- **`atanf`, correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem atanfFn_cr {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) (name : String)
    {hard : List (ℕ × ℕ)} (hok : HardOK hard = true)
    (htmd : Mathri.TMD.ArcTMD Real.arctan (· < 2 ^ 31) hard)
    (hz : ZeroOK (atanfF W (exOf hard)) = true) :
    AtanSpec32CR (atanfFn W (exOf hard) name).run := by
  have hrun : (atanfFn W (exOf hard) name).run = atanfF W (exOf hard) :=
    funext (atanfFn_run W (exOf hard) name)
  rw [hrun]
  obtain ⟨hn, hi, hni⟩ := atanfG_ends (atanKerF W) (exOf hard)
  refine ⟨fun x hx => ?_, hn, hi, hni, zeros_of_ok hz⟩
  rw [atanfF, atanfG_fin _ _ hx]
  obtain ⟨hK, hb⟩ := atanKer_spec hI hx
  obtain ⟨h0, h2⟩ := atan_bnd _ (abs_nonneg (F32.val x))
  exact odd_cr Real.arctan_neg hx hK h0 h2 hb hok htmd
    (by show _ < _; rw [ax_toNat]; exact Nat.mod_lt _ (by norm_num))

/-! ## asinf and acosf -/

/-- The domain test of `asinf` and `acosf`. -/
theorem dom_ax {x : Binary32} :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat ↔ F32.Fin32 x ∧ |F32.val x| ≤ 1 := by
  constructor
  · intro h
    have hx : F32.Fin32 x := by
      apply (F32.fin_iff_word x).2
      rw [ax_toNat, show (0x3f800001#32).toNat = 0x3f800001 from rfl] at h
      have := bits32_lt x; omega
    exact ⟨hx, (word_lt_one_iff hx).1 h⟩
  · rintro ⟨hx, h⟩; exact (word_lt_one_iff hx).2 h

/-- `asinf` and `acosf` off their domain. -/
theorem arcNaN {f : Binary32 → Binary32}
    (h : ∀ x, ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat → f x = nan32) :
    ArcNaN32 f := fun x hx => by rw [h x (fun h' => hx (dom_ax.1 h'))]; exact nan32_isNaN

theorem asin_bnd (t : ℝ) (h : 0 ≤ t) : 0 ≤ Real.arcsin t ∧ Real.arcsin t ≤ 4 :=
  ⟨Real.arcsin_nonneg.2 h, (Real.arcsin_le_pi_div_two t).trans (by linarith [Real.pi_lt_four])⟩

theorem acos_bnd (t : ℝ) : 0 ≤ Real.arccos t ∧ Real.arccos t ≤ 4 :=
  ⟨Real.arccos_nonneg t, (Real.arccos_le_pi t).trans Real.pi_lt_four.le⟩

theorem asinfG_dom (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) :
    asinfG ker ex x = sgnOr (atExF ex (wordOf x &&& 0x7fffffff#32)
      (rndF (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x) := by
  unfold asinfG; rw [ite_eq_left_of_eq_true _ _ (eq_true (dom_ax.2 ⟨hx, h1⟩))]

theorem asinfG_nan (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) :
    ArcNaN32 (asinfG ker ex) :=
  arcNaN fun x h => by unfold asinfG; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem acosfG_dom (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) :
    acosfG ker ex x = atExF ex (wordOf x) (rndF (ker (wordOf x))) := by
  unfold acosfG; rw [ite_eq_left_of_eq_true _ _ (eq_true (dom_ax.2 ⟨hx, h1⟩))]

theorem acosfG_nan (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) :
    ArcNaN32 (acosfG ker ex) :=
  arcNaN fun x h => by unfold acosfG; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- **`asinf`, faithful** without exceptions, with no axiom. -/
theorem asinfFn_faithful {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) (hz : ZeroOK (asinfF W []) = true) :
    AsinSpec32 (asinfFn W [] name).run 0 := by
  have hrun : (asinfFn W [] name).run = asinfF W [] := funext (asinfFn_run W [] name)
  rw [hrun]
  refine ⟨fun x hx h1 => ?_, asinfG_nan _ _, zeros_of_ok hz⟩
  rw [asinfF, asinfG_dom _ _ hx h1]
  obtain ⟨hK, hb⟩ := asinKer_spec hI hx h1
  obtain ⟨h0, h2⟩ := asin_bnd _ (abs_nonneg (F32.val x))
  exact odd_faithful Real.arcsin_neg hx hK h0 h2 hb

/-- **`asinf`, correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem asinfFn_cr {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) (name : String)
    {hard : List (ℕ × ℕ)} (hok : HardOK hard = true)
    (htmd : Mathri.TMD.ArcTMD Real.arcsin (· < 0x3f800001) hard)
    (hz : ZeroOK (asinfF W (exOf hard)) = true) :
    AsinSpec32CR (asinfFn W (exOf hard) name).run := by
  have hrun : (asinfFn W (exOf hard) name).run = asinfF W (exOf hard) :=
    funext (asinfFn_run W (exOf hard) name)
  rw [hrun]
  refine ⟨fun x hx h1 => ?_, asinfG_nan _ _, zeros_of_ok hz⟩
  rw [asinfF, asinfG_dom _ _ hx h1]
  obtain ⟨hK, hb⟩ := asinKer_spec hI hx h1
  obtain ⟨h0, h2⟩ := asin_bnd _ (abs_nonneg (F32.val x))
  exact odd_cr Real.arcsin_neg hx hK h0 h2 hb hok htmd (dom_ax.2 ⟨hx, h1⟩)

/-- **`acosf`, faithful** without exceptions, with no axiom. -/
theorem acosfFn_faithful {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) : AcosSpec32 (acosfFn W [] name).run 0 := by
  have hrun : (acosfFn W [] name).run = acosfF W [] := funext (acosfFn_run W [] name)
  rw [hrun]
  refine ⟨fun x hx h1 => ?_, acosfG_nan _ _⟩
  rw [acosfF, acosfG_dom _ _ hx h1, zpow_zero, one_mul]
  obtain ⟨hK, hb⟩ := acosKer_spec hI hx h1
  obtain ⟨h0, h2⟩ := acos_bnd (F32.val x)
  exact rnd_faithful hK h0 h2 hb

/-- **`acosf`, correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem acosfFn_cr {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) (name : String)
    {hard : List (ℕ × ℕ)} (hok : HardOK hard = true)
    (htmd : Mathri.TMD.ArcTMD Real.arccos (fun w => w % 2 ^ 31 < 0x3f800001) hard) :
    AcosSpec32CR (acosfFn W (exOf hard) name).run := by
  have hrun : (acosfFn W (exOf hard) name).run = acosfF W (exOf hard) :=
    funext (acosfFn_run W (exOf hard) name)
  rw [hrun]
  refine ⟨fun x hx h1 => ?_, acosfG_nan _ _⟩
  rw [acosfF, acosfG_dom _ _ hx h1]
  obtain ⟨hK, hb⟩ := acosKer_spec hI hx h1
  obtain ⟨h0, h2⟩ := acos_bnd (F32.val x)
  have h := htmd x hx (by show _ < _; rw [← ax_toNat]; exact dom_ax.2 ⟨hx, h1⟩)
  rw [← wordOf_toNat] at h
  exact rnd_cr hK h0 h2 hb hok h

end Mathri.Atan
