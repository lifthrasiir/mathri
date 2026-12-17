/-
The shell of the binary64 `exp10m1_in` (`Mathri.Exp10m1.inG`): on a finite `x`, the pair `(z, e)`
of the branch is a strict truncation of `10^x - 1` with its word, or `10^x - 1` itself with `e = 0`
(`ZOK`), and `endsSF z e` encloses `10^x - 1` (`zok_encl`); `inG_spec` checks the branches, given
the paths, with `X = x·log2 10`:

* `x = ±0`: `(x, 0)`, `[x, x]`;
* `0 < |x| < 2^-480`: the accurate path;
* `2^-480 ≤ |x| < 27/1024`: the small paths;
* `27/1024 ≤ |x|`, `-54 ≤ X ≤ 1024 - 2^-45`: the exp path;
* from `0x1.34413509f79ffp8` up: the largest finite binary64, as `10^x - 1 ≥ 2^1024`;
* `X < -54`: `-1 + 2^-53`, as `-1 < 10^x - 1 < -1 + 2^-54`.
-/
module

public import Mathri.Exp10m1.F64.IN.Fn
public import Mathri.Exp10m1.F64.IN.TMD
public import Mathri.Exp10m1.F64.CR.Shell
public import Mathri.Exp10m1.Spec
public import Mathri.F64.EndsZ
import Mathri.Exp10m1.F64.Spec
import Mathri.Exp10.F64.Spec
import Mathri.Exp10.Real
import Mathri.Exp.F64.Spec
import Mathri.Exp2.F64.Spec
import Mathri.Sinh.F64.IN.Big
import Mathri.Real.Exp2
import Mathri.F64.EndsS
import Mathri.F64.EndsX
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (inf64 ninf64)
open Mathri.Expm1 (wordOf)

set_option exponentiation.threshold 2000

/-- What a branch gives: a strict truncation of `v` with its word, or `v` itself with `0`. -/
def ZOK (z : Binary64 × BitVec 64) (v : ℝ) : Prop :=
  (z.2 = wordOf z.1 ∧ TruncOK z.1 v) ∨ (z.2 = 0#64 ∧ Fin64 z.1 ∧ val z.1 = v)

/-- **The ends of a branch.** -/
theorem zok_encl {z : Binary64 × BitVec 64} {v : ℝ} (h : ZOK z v) :
    EnclX (endsSF z.1 z.2).1 (endsSF z.1 z.2).2 v := by
  rcases h with ⟨he, t⟩ | ⟨he, f, hv⟩
  · rw [he]; exact enclX_trunc t
  · rw [he, endsSF_zero, ← hv]; exact enclX_self f

/-- A truncation with its word. -/
theorem zok_tag {z : Binary64} {v : ℝ} (h : TruncOK z v) : ZOK (tagZ z) v := Or.inl ⟨rfl, h⟩

/-- The integers `1 … 15` are the words of `e10m1Ex`. -/
theorem exact_words : Mathri.TMD.exp10m1Exact64 = e10m1Ex.map Prod.fst := by decide

/-- **The exact cases**: `r`, on no listed word, or `(10^n - 1, 0)` on the word of `n`. -/
theorem exM_cases : ∀ (l : List (ℕ × ℕ)) (u : BitVec 64) (r : Binary64 × BitVec 64),
    (exM l u r = r ∧ ∀ p ∈ l, u ≠ BitVec.ofNat 64 p.1) ∨
      ∃ p ∈ l, u = BitVec.ofNat 64 p.1 ∧ exM l u r = (d64 p.2, 0#64)
  | [], _, _ => Or.inl ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | (a, b) :: t, u, r => by
    simp only [exM]
    by_cases h : u = BitVec.ofNat 64 a
    · exact Or.inr ⟨(a, b), List.mem_cons_self, h, by simp only [h, ite_true]⟩
    · simp only [h, ite_false]
      rcases exM_cases t u r with ⟨e, hn⟩ | ⟨p, hp, hu, e⟩
      · exact Or.inl ⟨e, fun p hp => by
          rcases List.mem_cons.1 hp with rfl | hp
          · exact h
          · exact hn p hp⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hu, e⟩

/-- Each listed word is an integer `n`, and its result `10^n - 1`. -/
theorem e10m1Ex_ok : ∀ p ∈ e10m1Ex, (List.range' 1 15).any
    (fun n => decodes p.1 n && decodes p.2 (10 ^ n - 1)) = true := by
  decide +kernel

theorem e10m1Ex_lt : ∀ p ∈ e10m1Ex, p.1 < 2 ^ 64 := by decide

/-- The integers `1 … 15` lie at `|x| ≥ 1/32`. -/
theorem exp10m1Exact64_ge : ∀ n ∈ Mathri.TMD.exp10m1Exact64, 0x3fa0000000000000 ≤ n % 2 ^ 63 ∧
    n < 2 ^ 63 := by
  decide +kernel

/-- No integer `1 … 15` below `1/32`. -/
theorem not_exact_S {W : ℕ} (h : W % 2 ^ 63 < 0x3fa0000000000000) :
    Mathri.TMD.exp10m1Exact64.contains W = false := by
  rcases hc : Mathri.TMD.exp10m1Exact64.contains W with _ | _
  · rfl
  · have hm : W ∈ Mathri.TMD.exp10m1Exact64 := by simpa using hc
    have := (exp10m1Exact64_ge W hm).1
    omega

/-- **The exact cases are exact.** -/
theorem exM_exact {x : Binary64} {p : ℕ × ℕ} (hp : p ∈ e10m1Ex) (hu : wordOf x = BitVec.ofNat 64 p.1) :
    Fin64 (d64 p.2) ∧ val (d64 p.2) = e10m1 (val x) := by
  obtain ⟨n, -, hn⟩ := List.any_eq_true.1 (e10m1Ex_ok p hp)
  rw [Bool.and_eq_true] at hn
  obtain ⟨o1, o2⟩ := of_decodes hn.1
  obtain ⟨f2, v2⟩ := of_decodes hn.2
  have hp1 : p.1 < 2 ^ 64 := e10m1Ex_lt p hp
  have hx : x = d64 p.1 := by
    have := congrArg BitVec.toNat hu
    rw [word64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp1] at this
    rw [← this]; exact (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  refine ⟨f2, ?_⟩
  rw [v2, hx, o2]
  unfold e10m1
  push_cast
  rw [Real.rpow_natCast]

/-- No integer `1 … 15` when no listed word matches. -/
theorem not_exact_of {x : Binary64} (hn : ∀ p ∈ e10m1Ex, wordOf x ≠ BitVec.ofNat 64 p.1) :
    Mathri.TMD.exp10m1Exact64.contains (ExecFloat.Binary.toNatBits x) = false := by
  rcases hc : Mathri.TMD.exp10m1Exact64.contains (ExecFloat.Binary.toNatBits x) with _ | _
  · rfl
  · exfalso
    have hm : ExecFloat.Binary.toNatBits x ∈ Mathri.TMD.exp10m1Exact64 := by simpa using hc
    rw [exact_words] at hm
    obtain ⟨p, hp, he⟩ := List.mem_map.1 hm
    exact hn p hp (by rw [he])

private theorem c_T0 : wT0.toNat = 0x21f0000000000000 := rfl
private theorem c_XT : wXT.toNat = 0x3f9b000000000000 := rfl
private theorem c_LoN : wLoN.toNat = 2 ^ 63 + 0x403041704c068ef0 := rfl
private theorem c_s : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl

set_option maxRecDepth 10000 in
/-- `-1 + 2^-53` truncates `10^x - 1` for `x·log2 10 < -54`. -/
theorem lo_trunc {v : ℝ} (h : v * (Real.log 10 / Real.log 2) < -54) :
    TruncOK (d64 wM1Z) (e10m1 v) := by
  have hadj : adjW 0xbff0000000000000 0xbfefffffffffffff = true := by decide
  have o1 := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  have o2 := of_decodes (w := 0xbfefffffffffffff) (q := -(1 - 1 / 2 ^ 53)) (by decide +kernel)
  have hp : 0 < (2 : ℝ) ^ (v * (Real.log 10 / Real.log 2)) := Real.rpow_pos_of_pos (by norm_num) _
  have hs : (2 : ℝ) ^ (v * (Real.log 10 / Real.log 2)) < 1 / 2 ^ 54 := by
    calc (2 : ℝ) ^ (v * (Real.log 10 / Real.log 2)) < 2 ^ (-54 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
      _ = 1 / 2 ^ 54 := by rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [e10m1_eq]
  exact truncOK_of_adjW hadj (by rw [o1.2]; push_cast; linarith only [hp])
    (by rw [o2.2]; push_cast; linarith only [hs])

set_option maxRecDepth 100000 in
/-- **The branches on a finite `x`.** -/
theorem inZ_ok (small ex : Binary64 → Binary64 × BitVec 64) (acc : BitVec 64 → Binary64)
    (hacc : ∀ x : Binary64, Fin64 x → val x ≠ 0 → AccOK x →
      Mathri.TMD.exp10m1Exact64.contains (ExecFloat.Binary.toNatBits x) = false →
      TruncOK (acc (wordOf x)) (e10m1 (val x)))
    (hsmall : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 480 ≤ |val x| → |val x| < 27 / 1024 →
      ZOK (small x) (e10m1 (val x)))
    (hex : ∀ x : Binary64, Fin64 x → 27 / 1024 ≤ |val x| → AccOK x →
      -54 ≤ val x * (Real.log 10 / Real.log 2) → val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45 →
      ZOK (ex x) (e10m1 (val x)))
    {x : Binary64} (hx : Fin64 x) : ZOK (inZ small ex acc x) (e10m1 (val x)) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  unfold inZ
  simp only [word64_toNat, word64_abs_toNat, c_T0, c_XT, Exp10.c_hiT, c_LoN, c_s]
  set W := ExecFloat.Binary.toNatBits x with hWd
  by_cases h1 : W % 2 ^ 63 < 0x21f0000000000000
  · simp only [h1, ite_true]
    have hok : AccOK x := by
      by_cases hs : W < 2 ^ 63
      · left; omega
      · right; omega
    by_cases h0 : BitVec.ofNat 64 W &&& 0x7fffffffffffffff#64 = 0#64
    · have hz : W % 2 ^ 63 = 0 := by
        have := congrArg BitVec.toNat h0
        rwa [word64_abs_toNat] at this
      simp only [show wordOf x &&& 0x7fffffffffffffff#64 = 0#64 from h0, ite_true]
      refine Or.inr ⟨rfl, hx, ?_⟩
      rw [val_zero_of_word hz]; unfold e10m1; simp
    · have hz : W % 2 ^ 63 ≠ 0 := by
        intro hc; apply h0
        apply BitVec.eq_of_toNat_eq; rw [word64_abs_toNat, hc]; rfl
      simp only [show ¬ wordOf x &&& 0x7fffffffffffffff#64 = 0#64 from h0, ite_false]
      exact zok_tag (hacc x hx (val_ne_zero_of_word hx hz) hok (not_exact_S (by omega)))
  have ht := word_ge hx (c := 0x21f0000000000000) (by norm_num) h1
  rw [wordAbs_T0] at ht
  simp only [h1, ite_false]
  by_cases h2 : W % 2 ^ 63 < 0x3f9b000000000000
  · simp only [h2, ite_true]
    have := (word_cmp hx (c := 0x3f9b000000000000) (by norm_num)).1 h2
    rw [wordAbs_XT'] at this
    exact hsmall x hx ht this
  have hp := word_ge hx (c := 0x3f9b000000000000) (by norm_num) h2
  rw [wordAbs_XT'] at hp
  simp only [h2, ite_false]
  have h0 : 2 ^ 52 ≤ W % 2 ^ 63 := by omega
  by_cases h3 : W < 0x40734413509f79ff
  · simp only [h3, ite_true]
    have hpos := (sign_word hx h0).1 (by omega)
    have hb := Mathri.Exp.word_le hx (c := 0x40734413509f79fe) (by norm_num) (by omega)
    rw [Exp10.wordAbs_hiT', abs_of_pos hpos] at hb
    exact hex x hx hp (Or.inl h3) (by nlinarith only [hpos, L_pos]) ((ge_mul hb).trans Exp10.hiT_le)
  simp only [h3, ite_false]
  by_cases h4 : W < 2 ^ 63
  · simp only [h4, ite_true]
    have hpos := (sign_word hx h0).1 h4
    have hb := word_ge hx (c := 0x40734413509f79ff) (by norm_num) (by omega)
    rw [Exp10.wordAbs_hiT, abs_of_pos hpos] at hb
    have := big_ge ((hiT_ge'.trans (ge_mul hb)))
    rw [← e10m1_eq] at this
    exact zok_tag (Mathri.Sinh.maxF_truncOK (by norm_num at this ⊢; exact this))
  simp only [h4, ite_false]
  have hneg := (sign_word hx h0).2 (by omega)
  have hX0 : val x * (Real.log 10 / Real.log 2) < 0 := mul_neg_of_neg_of_pos hneg L_pos
  by_cases h5 : W < 2 ^ 63 + 0x403041704c068ef0
  · simp only [h5, ite_true]
    have hb := Mathri.Exp.word_le hx (c := 0x403041704c068eef) (by norm_num) (by omega)
    rw [aM54', abs_of_neg hneg] at hb
    have hX54 : -54 ≤ val x * (Real.log 10 / Real.log 2) := by
      have := ge_mul hb; rw [neg_mul] at this; linarith only [this, M54_le]
    exact hex x hx hp (Or.inr ⟨by omega, by omega⟩) hX54 (by linarith only [hX0])
  · simp only [h5, ite_false]
    have hb := word_ge hx (c := 0x403041704c068ef0) (by norm_num) (by omega)
    rw [aM54, abs_of_neg hneg] at hb
    have := ge_mul hb; rw [neg_mul] at this
    exact zok_tag (lo_trunc (by linarith only [this, M54_gt]))

set_option maxRecDepth 100000 in
/-- **The shell**: the enclosure on finite inputs from the branches, and the special inputs. -/
theorem inG_spec (small ex : Binary64 → Binary64 × BitVec 64) (acc : BitVec 64 → Binary64)
    (hacc : ∀ x : Binary64, Fin64 x → val x ≠ 0 → AccOK x →
      Mathri.TMD.exp10m1Exact64.contains (ExecFloat.Binary.toNatBits x) = false →
      TruncOK (acc (wordOf x)) (e10m1 (val x)))
    (hsmall : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 480 ≤ |val x| → |val x| < 27 / 1024 →
      ZOK (small x) (e10m1 (val x)))
    (hex : ∀ x : Binary64, Fin64 x → 27 / 1024 ≤ |val x| → AccOK x →
      -54 ≤ val x * (Real.log 10 / Real.log 2) → val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45 →
      ZOK (ex x) (e10m1 (val x))) :
    Exp10m1Spec64In (inG small ex acc) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · have hf := sp64_fin_lt hx
    unfold inG
    have c1 : ((wordOf x) &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat := by
      rw [word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]; exact hf
    simp only [c1, ite_true]
    exact zok_encl (inZ_ok small ex acc hacc hsmall hex hx)
  · have hn := sp64_nan_word hx
    unfold inG
    have c1 : ¬ ((wordOf x) &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat := by
      rw [word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega
    have c2 : ¬ wordOf x = 0xfff0000000000000#64 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [word64_toNat, show (0xfff0000000000000#64).toNat = 2 ^ 63 + 0x7ff0000000000000 from rfl] at this
      omega
    simp only [c1, c2, ite_false]
    exact ⟨hx, hx⟩
  · unfold inG inf64; simp +decide only [ite_false]
  · unfold inG ninf64 mone64; simp +decide only [ite_true, ite_false]

end Mathri.Exp10m1
