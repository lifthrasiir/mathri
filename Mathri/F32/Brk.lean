/-
The ends of a binary32 interval version from a bracket `a < Y < b` of two binary64 numbers, on their
words alone: where the words of `a` and `b` agree above the 29 bits that binary32 drops, no binary32 lies
between them, and the two around both are around `Y` (`brk_enclX`). Nothing is rounded, so the test is
the same in every rounding mode; about `2·(b - a)` over a binary32 unit of the inputs fail it, for a slow path.

The ends are those of `Mathri.F32.normalEnds`, with the sign of `a`.
-/
module

public import Mathri.F32.EndsNormal
public import Mathri.F64.Cvt
import Mathri.F32.EndsX
import Mathri.F64.EndsZ
import Mathri.F64.Sign
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats

/-- The high half of a binary64 word, whose top bit is the sign. -/
def hiW (a : Binary64) : BitVec 32 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) >>> 32).setWidth 32

/-- The test: `a` and `b` agree above the 29 low bits. -/
def BrkOK (a b : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) ^^^ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)) >>> 29 = 0#64

instance (a b : Binary64) : Decidable (BrkOK a b) := by unfold BrkOK; infer_instance

/-- The ends where the test holds, else `z`. -/
def brkSel (a b : Binary64) (z : Binary32 × Binary32) : Binary32 × Binary32 :=
  if BrkOK a b then ((normalEnds (hiW a) a).1, (normalEnds (hiW a) a).2.1) else z

/-- The order of the two does not matter. -/
theorem brkSel_comm (a b : Binary64) (z : Binary32 × Binary32) : brkSel a b z = brkSel b a z := by
  unfold brkSel
  by_cases h : BrkOK a b
  · have h' : BrkOK b a := by unfold BrkOK at h ⊢; rwa [BitVec.xor_comm]
    rw [ite_eq_left h, ite_eq_left h']
    have e : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) >>> 29 =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) >>> 29 := by
      unfold BrkOK at h
      rwa [BitVec.ushiftRight_xor_distrib, BitVec.xor_eq_zero_iff] at h
    have e2 : hiW a = hiW b := by
      unfold hiW
      rw [show (32 : ℕ) = 29 + 3 from rfl, BitVec.shiftRight_add, BitVec.shiftRight_add, e]
    unfold normalEnds
    rw [e, e2]
  · have h' : ¬ BrkOK b a := fun k => h (by unfold BrkOK at k ⊢; rwa [BitVec.xor_comm])
    rw [ite_eq_right h, ite_eq_right h']

/-! ## The program -/

/-- `brkSel` on `b` and `a` (variables 0 and 1), `slow` in the context `[wa, b, a, …]`. -/
def brkIR {Γ : List Ty} (slow : Exp (.u64 :: .f64 :: .f64 :: Γ) (.tup [.f32, .f32])) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f32, .f32]) :=
  .note (.rem "No float lies between two doubles that agree above the 29 bits a float drops: the") <|
  .note (.rem "ends are a's word cut there and the next one. Nothing is rounded, in any mode.") <|
  .let_ "wa" (.bits64 (v# 1))
  (.ite (.expect (.eq (.shr (.xor (v# 0) (.bits64 (v# 1))) 29) (.word 0#64)) true)
    (.let_ "sg" (.trunc (.shr (v# 0) 32)) (.let_ "q" (.trunc (.shr (v# 1) 29)) normalEndsIR)) slow)

theorem brkIR_evalM (m : Mode) {Γ : List Ty}
    {slow : Exp (.u64 :: .f64 :: .f64 :: Γ) (.tup [.f32, .f32])} (a b : Binary64) (ρ : Env Γ)
    {z : Binary32 × Binary32}
    (hz : ∀ w, slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons b (.cons a ρ))) =
      (z.1, z.2, ())) :
    (brkIR slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons b (.cons a ρ)) =
      ((brkSel a b z).1, (brkSel a b z).2, ()) := by
  simp only [brkIR, Exp.evalM, Env.get, decide_eq_true_eq, hz, normalEndsIR_evalM]
  unfold brkSel BrkOK
  split_ifs <;> rfl

/-! ## The ends -/

private theorem brk_words {a b : Binary64} (h : BrkOK a b) :
    ExecFloat.Binary.toNatBits a / 2 ^ 29 = ExecFloat.Binary.toNatBits b / 2 ^ 29 := by
  unfold BrkOK at h
  rw [BitVec.ushiftRight_xor_distrib, BitVec.xor_eq_zero_iff] at h
  have h := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (F64.toNatBits_lt64 a), Nat.mod_eq_of_lt (F64.toNatBits_lt64 b),
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h

private theorem hiW_sign (a : Binary64) : 2 ^ 31 ≤ (hiW a).toNat ↔ 2 ^ 63 ≤ ExecFloat.Binary.toNatBits a := by
  have := F64.toNatBits_lt64 a
  unfold hiW
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem cut_word {s t w : ℕ} (hw : t / 2 ^ 29 = w + 7516192768) (e : s / 2 ^ 29 = t / 2 ^ 29) :
    NormalEnds.widen w ≤ s ∧ t < NormalEnds.widen (w + 1) := by
  have k : ∀ a, NormalEnds.widen a = (a + 7516192768) * 536870912 := fun a => by
    unfold NormalEnds.widen; norm_num
  rw [k, k]
  norm_num at hw e
  omega

/-- The words of a magnitude cut to binary32, and no binary32 between it and the next one. -/
private theorem cut_gap {s t : ℕ} (e : s / 2 ^ 29 = t / 2 ^ 29) (hl : NormalEnds.widen (2 ^ 23) ≤ t)
    (hh : t < NormalEnds.widen 0x7f7fffff) {f : ℝ} (h1 : F64.wordVal s < f) (h2 : f < F64.wordVal t)
    (z : Binary32) (hz : Fin32 z) :
    (val z < F64.wordVal t ∧ val z < f) ∨ (F64.wordVal t < val z ∧ f < val z) := by
  have hst : F64.wordVal s < F64.wordVal t := h1.trans h2
  obtain ⟨w, hw⟩ : ∃ w, w = t / 2 ^ 29 - 896 * 2 ^ 23 := ⟨_, rfl⟩
  unfold NormalEnds.widen at hl hh
  have w1 : 2 ^ 23 ≤ w := by omega
  have w2 : w + 1 < 0x7f800000 := by omega
  obtain ⟨b1, b2⟩ := cut_word (w := w) (by omega) e
  have c1 := F64.wordVal_le b1
  have c2 := F64.wordVal_lt b2
  rw [NormalEnds.widen_value w1] at c1
  rw [NormalEnds.widen_value (by omega)] at c2
  have fw := fin_of_word (n := w) (by omega)
  have bw := bits_lt32 w (by omega)
  have vw : val (ExecFloat.Binary.ofNatBits w : Binary32) = wordVal w := by
    rw [val_eq_wordVal fw (by rw [bw]; omega), bw]
  have fn := fin_of_word (n := w + 1) w2
  have bn := bits_lt32 (w + 1) (by omega)
  have vn : val (ExecFloat.Binary.ofNatBits (w + 1) : Binary32) = wordVal (w + 1) := by
    rw [val_eq_wordVal fn (by rw [bn]; omega), bn]
  have p : 0 < wordVal w := by
    have := wordVal_lt (a := 0) (c := w) (by omega)
    rwa [show wordVal 0 = 0 by norm_num [wordVal]] at this
  rcases le_or_gt (val z) (wordVal w) with h | h
  · exact .inl ⟨by linarith only [h, c1, hst], by linarith only [h, c1, h1]⟩
  · have N := ((next_spec fw (by rw [vw]; exact p)).2 z hz (by rw [vw]; exact h)).2
    rw [bw, vn] at N
    exact .inr ⟨by linarith only [N, c2], by linarith only [N, c2, h2]⟩

/-- The range of a magnitude on its word. -/
private theorem word_range {a : Binary64} (fa : F64.Fin64 a) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ |F64.val a|)
    (h2 : |F64.val a| ≤ 2 ^ (100 : ℤ)) :
    NormalEnds.widen (2 ^ 23) ≤ ExecFloat.Binary.toNatBits a % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits a % 2 ^ 63 < NormalEnds.widen 0x7f7fffff := by
  rw [F64.abs_val_word fa] at h1 h2
  constructor
  · by_contra! e
    have t := F64.wordVal_lt e
    rw [NormalEnds.widen_value le_rfl, show wordVal (2 ^ 23) = 2 ^ (-126 : ℤ) by
      norm_num [wordVal, wordAbs32]] at t
    exact absurd h1 (not_le.2 t)
  · by_contra! e
    have t := F64.wordVal_le e
    rw [NormalEnds.widen_value (by norm_num)] at t
    have : (2 : ℝ) ^ (100 : ℤ) < wordVal 0x7f7fffff := by norm_num [wordVal, wordAbs32]
    exact absurd (t.trans h2) (not_le.2 this)

/-- **The ends of a bracket** that passes the test enclose strictly what the bracket does. -/
theorem brk_enclX {a b : Binary64} {Y : ℝ} (fa : F64.Fin64 a) (fb : F64.Fin64 b) (ht : BrkOK a b)
    (h1 : F64.val a < Y) (h2 : Y < F64.val b)
    (hn : (2 : ℝ) ^ (-126 : ℤ) ≤ |F64.val a| ∨ (2 : ℝ) ^ (-126 : ℤ) ≤ |F64.val b|)
    (ha : |F64.val a| ≤ 2 ^ (100 : ℤ)) (hb : |F64.val b| ≤ 2 ^ (100 : ℤ)) :
    EnclX (normalEnds (hiW a) a).1 (normalEnds (hiW a) a).2.1 Y := by
  have e := brk_words ht
  have la := F64.toNatBits_lt64 a
  have lb := F64.toNatBits_lt64 b
  obtain ⟨sa1, sa2, -, -⟩ := F64.val_word_sign a fa
  obtain ⟨sb1, sb2, -, -⟩ := F64.val_word_sign b fb
  have va := F64.abs_val_word fa
  have vb := F64.abs_val_word fb
  have em : ExecFloat.Binary.toNatBits a % 2 ^ 63 / 2 ^ 29 = ExecFloat.Binary.toNatBits b % 2 ^ 63 / 2 ^ 29 := by
    omega
  have W : ∀ {c : Binary64} {n : ℕ}, c = a ∨ c = b → n = ExecFloat.Binary.toNatBits c % 2 ^ 63 →
      NormalEnds.widen (2 ^ 23) ≤ n ∧ n < NormalEnds.widen 0x7f7fffff := by
    intro c n hc hcn
    have k : NormalEnds.widen (2 ^ 23) ≤ ExecFloat.Binary.toNatBits a % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits a % 2 ^ 63 < NormalEnds.widen 0x7f7fffff ∧
        NormalEnds.widen (2 ^ 23) ≤ ExecFloat.Binary.toNatBits b % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits b % 2 ^ 63 < NormalEnds.widen 0x7f7fffff := by
      rcases hn with hn | hn
      · have r := word_range fa hn ha
        unfold NormalEnds.widen at r ⊢; omega
      · have r := word_range fb hn hb
        unfold NormalEnds.widen at r ⊢; omega
    rcases hc with rfl | rfl
    · rw [hcn]; exact ⟨k.1, k.2.1⟩
    · rw [hcn]; exact ⟨k.2.2.1, k.2.2.2⟩
  have hmin : wordVal (2 ^ 23) = 2 ^ (-126 : ℤ) := by norm_num [wordVal, wordAbs32]
  have hmax : (2 : ℝ) ^ (100 : ℤ) ≤ maxR := by rw [maxR, posMax_eq]; norm_num
  -- the lower magnitude is at least `2^-126`, so `|Y|` is
  have low : ∀ {c : Binary64}, F64.Fin64 c → c = a ∨ c = b → (2 : ℝ) ^ (-126 : ℤ) ≤ |F64.val c| := by
    intro c fc hc
    have := F64.wordVal_le (W hc rfl).1
    rwa [NormalEnds.widen_value le_rfl, hmin, ← F64.abs_val_word fc] at this
  have la0 := low fa (.inl rfl)
  have lb0 := low fb (.inr rfl)
  have p0 : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits a) (2 ^ 63) with hs | hs
  · -- both are positive: the larger magnitude is `b`
    have a0 := sa1 hs
    have b0 := sb1 (by omega)
    have hY : 0 < Y := by linarith only [a0, h1]
    have E : normalEnds (hiW a) a = normalEnds (hiW a) b := by
      unfold normalEnds
      congr 2
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, e]
    rw [E]
    rw [abs_of_nonneg a0] at va la0
    refine NormalEnds.enclose_of_gap (v := b) ?_ fb (hb.trans hmax) ?_ fun z hz => ?_
    · rw [hiW_sign]; exact ⟨fun h => absurd h (by omega), fun h => absurd h (not_lt.2 hY.le)⟩
    · rw [abs_of_pos hY]; linarith only [la0, h1]
    · rw [vb, abs_of_pos hY]
      obtain ⟨w1, w2⟩ := W (.inr rfl) rfl
      exact cut_gap em w1 w2 (by rw [← va]; exact h1) (by rw [← vb, abs_of_nonneg b0]; exact h2) z hz
  · -- both are negative: the larger magnitude is `a`
    have a0 := sa2 hs
    have b0 := sb2 (by omega)
    have hY : Y < 0 := by linarith only [b0, h2]
    rw [abs_of_nonpos b0] at vb lb0
    refine NormalEnds.enclose_of_gap (v := a) ?_ fa (ha.trans hmax) ?_ fun z hz => ?_
    · rw [hiW_sign]; exact ⟨fun _ => hY, fun _ => hs⟩
    · rw [abs_of_neg hY]; linarith only [lb0, h2]
    · rw [va, abs_of_neg hY]
      obtain ⟨w1, w2⟩ := W (.inl rfl) rfl
      exact cut_gap em.symm w1 w2 (by rw [← vb]; linarith only [h2])
        (by rw [← va, abs_of_nonpos a0]; linarith only [h1]) z hz

/-- **The selection encloses strictly** where the slow ends do. -/
theorem brkSel_enclX {a b : Binary64} {Y : ℝ} (fa : F64.Fin64 a) (fb : F64.Fin64 b)
    (h1 : F64.val a < Y) (h2 : Y < F64.val b)
    (hn : (2 : ℝ) ^ (-126 : ℤ) ≤ |F64.val a| ∨ (2 : ℝ) ^ (-126 : ℤ) ≤ |F64.val b|)
    (ha : |F64.val a| ≤ 2 ^ (100 : ℤ)) (hb : |F64.val b| ≤ 2 ^ (100 : ℤ)) {z : Binary32 × Binary32}
    (hz : EnclX z.1 z.2 Y) : EnclX (brkSel a b z).1 (brkSel a b z).2 Y := by
  unfold brkSel
  split_ifs with ht
  · exact brk_enclX fa fb ht h1 h2 hn ha hb
  · exact hz

end Mathri.F32
