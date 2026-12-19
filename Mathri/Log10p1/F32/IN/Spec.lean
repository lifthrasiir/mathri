/-
`mathri_log10p1f_in` encloses `log10(1 + x)` strictly in every rounding mode (`l1InFn_spec`), under
the axiom of `mathri_log10p1f_cr` (`Mathri.TMD.log10p1f_cell`) and the checks of its instance
(`Mathri.Asinh.CPOK`), with no other axiom:

* `x = 10^k - 1`: `[k, k]`;
* `|x| ≥ 3·2^-149`: the ends of the signed kernel, or of the listed binary64
  (`Mathri.Asinh.cp_main_in`, the interval form of the `_cr` proof), where
  `|log10(1 + x)| ≥ 2^-149`;
* `|x| = 2^-149, 2^-148`: `0 < |log10(1 + x)| < 2^-149`, so `[+0, 2^-149]` or `[-2^-149, -0]`;
* `±0`, `+∞`, `-1`, the inputs off the domain: as `Log10p1Spec32In` has them.
-/
module

public import Mathri.Log10p1.F32.IN.Fn
public import Mathri.Log10p1.F32.CR.Spec
public import Mathri.Asinh.F32.IN.CellMain
import Mathri.Log10p1.Real
import Mathri.Log1p.Real
import Mathri.Asinh.F32.CR.CellPoly.AsinhSpec
import Mathri.F32.Bits
import Mathri.F32.InMin
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.EndsX
import Mathri.F32.Ends
import Mathri.F32.InShellSpec
import Mathri.F32.Sign
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 endsW endsW_eq)

set_option exponentiation.threshold 2000

/-! ## `|log10(1 + t)|` near zero -/

private theorem ln10_lo : (23 / 10 : ℝ) ≤ Real.log 10 := le_trans (by norm_num) log10_mem.1
private theorem ln10_hi : Real.log 10 ≤ 2303 / 1000 := le_trans log10_mem.2 (by norm_num)

/-- `|log(1 + t)|` within `2^-9·|t|` of `|t|` for `|t| ≤ 2^-10`. -/
private theorem log1p_near {t : ℝ} (ht : |t| ≤ 1 / 2 ^ 10) :
    |t| * (1 - 1 / 2 ^ 9) ≤ |Real.log (1 + t)| ∧ |Real.log (1 + t)| ≤ |t| * (1 + 1 / 2 ^ 9) := by
  have h := Mathri.Log1p.log1p_lin (x := t) (by linarith only [ht])
  have h2 : 2 * t ^ 2 ≤ |t| * (1 / 2 ^ 9) := by
    rw [← sq_abs]
    have := abs_nonneg t
    nlinarith only [this, ht]
  have a := abs_sub_abs_le_abs_sub (Real.log (1 + t)) t
  have b := abs_sub_abs_le_abs_sub t (Real.log (1 + t))
  rw [abs_sub_comm] at b
  constructor <;> nlinarith only [a, b, h, h2]

/-- `|log10(1 + t)| ≥ 2^-149` for `t > -1` with `|t| ≥ 3·2^-149`. -/
theorem l10p1_ge149 {t : ℝ} (h1 : -1 < t) (ht : 3 * 2 ^ (-149 : ℤ) ≤ |t|) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |l10p1 t| := by
  have hL := ln10_hi
  have hL0 : 0 < Real.log 10 := by linarith only [ln10_lo]
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  rw [l10p1_eq, abs_mul, abs_of_pos (div_pos one_pos hL0), ← div_eq_mul_one_div,
    le_div_iff₀ hL0]
  rcases le_or_gt |t| (1 / 2 ^ 10) with hs | hb
  · have := (log1p_near hs).1
    have h3 : 2 ^ (-149 : ℤ) * Real.log 10 ≤ 2 ^ (-149 : ℤ) * (2303 / 1000) :=
      mul_le_mul_of_nonneg_left hL hp.le
    nlinarith only [this, ht, h3, hp]
  · have := Mathri.Log1p.log1p_abs_ge h1 (a := 1 / 2 ^ 10) (by norm_num) hb.le (by norm_num)
    have h3 : 2 ^ (-149 : ℤ) * Real.log 10 ≤ 2 ^ (-149 : ℤ) * (2303 / 1000) :=
      mul_le_mul_of_nonneg_left hL hp.le
    have h4 : (2 : ℝ) ^ (-149 : ℤ) * (2303 / 1000) < 1 / 2 ^ 10 / 2 := by norm_num
    exact (h3.trans h4.le).trans this

/-- `0 < |log10(1 + t)| < 2^-149`, with the sign of `t`, for `0 < |t| ≤ 2·2^-149`. -/
theorem l10p1_tiny {t : ℝ} (h0 : t ≠ 0) (ht : |t| ≤ 2 * 2 ^ (-149 : ℤ)) :
    |l10p1 t| < 2 ^ (-149 : ℤ) ∧ (l10p1 t < 0 ↔ t < 0) ∧ l10p1 t ≠ 0 := by
  have hL := ln10_lo
  have hL0 : 0 < Real.log 10 := by linarith only [hL]
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  have hs : |t| ≤ 1 / 2 ^ 10 := ht.trans (by norm_num)
  have h1 : -1 < t := by have := abs_le.1 hs; linarith only [this.1]
  have hi : 0 < 1 / Real.log 10 := div_pos one_pos hL0
  have hsg : Real.log (1 + t) < 0 ↔ t < 0 := by
    constructor
    · intro h; by_contra hc; push Not at hc
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + t by linarith only [hc]); linarith only [this, h]
    · intro h; exact Real.log_neg (by linarith only [h1]) (by linarith only [h])
  have hne : Real.log (1 + t) ≠ 0 := by
    have := (log1p_near hs).1
    have ht0 : 0 < |t| := abs_pos.2 h0
    intro e; rw [e, abs_zero] at this; nlinarith only [this, ht0]
  refine ⟨?_, ?_, ?_⟩
  · rw [l10p1_eq, abs_mul, abs_of_pos hi, ← div_eq_mul_one_div, div_lt_iff₀ hL0]
    have := (log1p_near hs).2
    have h3 : 2 ^ (-149 : ℤ) * (23 / 10) ≤ 2 ^ (-149 : ℤ) * Real.log 10 :=
      mul_le_mul_of_nonneg_left hL hp.le
    nlinarith only [this, ht, h3, hp]
  · rw [l10p1_eq]
    constructor
    · intro h; exact hsg.1 (by by_contra hc; push Not at hc; nlinarith only [h, hc, hi])
    · intro h; exact mul_neg_of_neg_of_pos (hsg.2 h) hi
  · rw [l10p1_eq]; exact mul_ne_zero hne hi.ne'

/-! ## The words -/

private theorem ax_ge3 {x : Binary32} (hx : F32.Fin32 x) (h : 3 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    3 * 2 ^ (-149 : ℤ) ≤ |F32.val x| := by
  have := F32.abs_ge_word hx (k := 3) (by norm_num) h
  push_cast at this; exact this

private theorem ax_le2 {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 3) :
    |F32.val x| ≤ 2 * 2 ^ (-149 : ℤ) := by
  rw [F32.abs_val_sub (by omega)]
  have : ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) ≤ 2 := by
    have : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 2 := by omega
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right this (zpow_pos (by norm_num) _).le

/-! ## The exact cases -/

private theorem exW_cases : ∀ s < 16, exW.getD s 0 = 0xffffffff#32 ∨
    (exW.getD s 0, exK.getD s 0) ∈ [(0x41100000#32, 0x3f800000#32), (0x42c60000#32, 0x40000000#32),
      (0x4479c000#32, 0x40400000#32), (0x461c3c00#32, 0x40800000#32),
      (0x47c34f80#32, 0x40a00000#32), (0x497423f0#32, 0x40c00000#32),
      (0x4b18967f#32, 0x40e00000#32)] := by decide

/-- One exact case: the word `w` of `10^k - 1` gives `[k, k]`. -/
private theorem ex_case_in (w k kw : ℕ) (hw : F32.decodes w ((10 : ℚ) ^ k - 1) = true)
    (hkw : F32.decodes kw (k : ℚ) = true) {x : Binary32} (he : ExecFloat.Binary.toNatBits x = w) :
    F32.EnclX (ExecFloat.Binary.ofNatBits kw) (ExecFloat.Binary.ofNatBits kw) (l10p1 (F32.val x)) := by
  have hx : x = ExecFloat.Binary.ofNatBits w := by rw [← he, ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨-, hv⟩ := F32.of_decodes hw
  obtain ⟨kf, kv⟩ := F32.of_decodes hkw
  have e : l10p1 (F32.val x) = F32.val (ExecFloat.Binary.ofNatBits kw : Binary32) := by
    rw [hx, hv, kv]
    unfold l10p1; push_cast
    rw [add_sub_cancel, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [e]
  exact F32.enclX_self kf

/-- **The exact cases** `x = 10^k - 1`: `[k, k]`. -/
theorem l1In_exact {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x)
    (he : F32.wordOf x = exW.getD (exSlot (F32.wordOf x)) 0) :
    F32.EnclX (endsW (exK.getD (exSlot (F32.wordOf x)) 0) (exK.getD (exSlot (F32.wordOf x)) 0)).1
      (endsW (exK.getD (exSlot (F32.wordOf x)) 0) (exK.getD (exSlot (F32.wordOf x)) 0)).2.1
      (l10p1 (F32.val x)) := by
  rw [endsW_eq]
  have hs : exSlot (F32.wordOf x) < 16 := Nat.mod_lt _ (by norm_num)
  have hwl := word_lt_m1 hx h1
  have hw : ∀ c : BitVec 32, F32.wordOf x = c → ExecFloat.Binary.toNatBits x = c.toNat := by
    intro c hc; rw [← F32.wordOf_toNat, hc]
  rcases exW_cases _ hs with h | h
  · rw [h] at he; have := hw _ he; rw [this] at hwl; exact absurd hwl (by decide)
  · generalize exW.getD (exSlot (F32.wordOf x)) 0 = a at he h
    generalize exK.getD (exSlot (F32.wordOf x)) 0 = b at h ⊢
    have he' := hw _ he
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
    · exact ex_case_in _ 1 _ (by decide +kernel) (by decide +kernel) he'
    · exact ex_case_in _ 2 _ (by decide +kernel) (by decide +kernel) he'
    · exact ex_case_in _ 3 _ (by decide +kernel) (by decide +kernel) he'
    · exact ex_case_in _ 4 _ (by decide +kernel) (by decide +kernel) he'
    · exact ex_case_in _ 5 _ (by decide +kernel) (by decide +kernel) he'
    · exact ex_case_in _ 6 _ (by decide +kernel) (by decide +kernel) he'
    · exact ex_case_in _ 7 _ (by decide +kernel) (by decide +kernel) he'

/-! ## The enclosure -/

private theorem sub_lt_iff3 (a : BitVec 32) (ha : a.toNat < 2 ^ 31) :
    ((a - 3#32).toNat < (0x7f7ffffd#32).toNat ↔ 3 ≤ a.toNat ∧ a.toNat < 0x7f800000) ∧
    ((a - 1#32).toNat < (2#32).toNat ↔ 1 ≤ a.toNat ∧ a.toNat < 3) := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  constructor <;> constructor <;> intro h <;> omega

set_option maxHeartbeats 1000000 in
/-- **The strict enclosure of `log10(1 + x)`** on every finite `x > -1`, in every mode. -/
theorem l1InF_encl {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK l1Ker W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.Log10p1fCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : -1 < F32.val x) :
    F32.EnclX (l1InF m W E x).1 (l1InF m W E x).2.1 (l10p1 (F32.val x)) := by
  have hw := F32.bits32_lt x
  have hfa := F32.fin_ax hx
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hfa
  have hax31 : (F32.wordOf x &&& 0x7fffffff#32).toNat < 2 ^ 31 := by rw [F32.ax_toNat]; omega
  obtain ⟨t3, t1⟩ := sub_lt_iff3 _ hax31
  rw [F32.ax_toNat] at t3 t1
  unfold l1InF
  dsimp only
  have hb : (F32.wordOf x).toNat < (0xbf800000#32).toNat := by
    rw [F32.wordOf_toNat]; exact word_lt_m1 hx h1
  rw [ite_eq_left hb]
  obtain ⟨s0, s1, s2, s3⟩ := F32.val_word_sign x hx
  by_cases hk : 3 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31
  · -- the kernel path
    have hm := t3.2 ⟨hk, hfa⟩
    rw [ite_eq_left hm]
    have h0 : F32.val x ≠ 0 := fun e => by
      have := ax_ge3 hx hk; rw [e, abs_zero] at this
      have : (0 : ℝ) < 3 * 2 ^ (-149 : ℤ) := by positivity
      linarith
    by_cases he : F32.wordOf x = exW.getD (exSlot (F32.wordOf x)) 0
    · rw [ite_eq_left he]; exact l1In_exact hx h1 he
    · rw [ite_eq_right he]
      have hT := hax x hx h1 h0 (l1_notExact he)
      rw [← F32.wordOf_toNat] at hT
      have hF := l10p1_ge149 h1 (ax_ge3 hx hk)
      have key := cp_main_in m h.excOK h.evalOK (h.run m) h.cover (sgnW (F32.wordOf x))
        (F32.wordOf x) hF (l10p1_le hx h1) hT
        (fun _ => l1Ker_spec m (cpWordsOK_spec h.words) h.poly hx h1 h0)
      rw [l1_sign h1 _ (sgnW_lt hx h0)] at key
      exact key
  · have hm : ¬ ((F32.wordOf x &&& 0x7fffffff#32) - 3#32).toNat < (0x7f7ffffd#32).toNat :=
      fun h' => hk (t3.1 h').1
    rw [ite_eq_right hm]
    by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
    · -- `±0`
      have ht : ¬ ((F32.wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (2#32).toNat :=
        fun h' => by have := (t1.1 h').1; omega
      rw [ite_eq_right ht]
      have h0 := s3 hz
      rw [h0, show l10p1 0 = 0 by simp [l10p1], ← h0]
      exact F32.enclX_self hx
    · -- `|x| = 2^-149, 2^-148`
      have ht := t1.2 ⟨by omega, by omega⟩
      rw [ite_eq_left ht]
      have h0 := s2 hz
      obtain ⟨tl, tsg, -⟩ := l10p1_tiny h0 (ax_le2 (by omega))
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · have hs' : (F32.wordOf x).toNat < (0x80000000#32).toNat := by
          rw [F32.wordOf_toNat]; exact hs
        rw [ite_eq_left hs', endsW_eq]
        have xp : 0 < F32.val x := lt_of_le_of_ne (s0 hs) (Ne.symm h0)
        have Fp : 0 < l10p1 (F32.val x) := by
          rcases lt_or_ge (l10p1 (F32.val x)) 0 with hn | hn
          · exact absurd (tsg.1 hn) (not_lt.2 xp.le)
          · exact lt_of_le_of_ne hn (Ne.symm (l10p1_tiny h0 (ax_le2 (by omega))).2.2)
        rw [abs_of_pos Fp] at tl
        exact F32.enclX_min_pos Fp tl
      · have hs' : ¬ (F32.wordOf x).toNat < (0x80000000#32).toNat := by
          rw [F32.wordOf_toNat]; exact hs
        rw [ite_eq_right hs', endsW_eq]
        have xn : F32.val x < 0 := lt_of_le_of_ne (s1 (by omega)) h0
        have Fn := tsg.2 xn
        rw [abs_of_neg Fn] at tl
        exact F32.enclX_min_neg Fn (by linarith only [tl])

/-! ## The ends -/

private theorem w1 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num

private theorem l1InF_m1 (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) :
    l1InF m W E (ExecFloat.Binary.ofNatBits 0xbf800000) = (ninf32, ninf32, ()) := by
  unfold l1InF
  simp +decide only [ite_false, ite_true, endsW_eq]

private theorem l1InF_inf (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) :
    l1InF m W E inf32 = (inf32, inf32, ()) := by
  unfold l1InF
  simp +decide only [F32.inf32, ite_false, ite_true]

private theorem l1InF_zero (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : l1InF m W E x = (x, x, ()) := by
  have hw := F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hc; exact (F32.val_word_sign x hx).2.2.1 hc h0
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  rcases hx' with rfl | rfl <;>
  · unfold l1InF
    simp +decide only [ite_true, ite_false]

private theorem l1InF_nan (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hd : ¬ (F32.Fin32 x ∧ -1 ≤ F32.val x)) (hi : x ≠ inf32) :
    ExecFloat.Binary.isNaN (l1InF m W E x).1 = true ∧
      ExecFloat.Binary.isNaN (l1InF m W E x).2.1 = true := by
  have hw := F32.bits32_lt x
  have hxw : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  have hax31 : (F32.wordOf x &&& 0x7fffffff#32).toNat < 2 ^ 31 := by rw [F32.ax_toNat]; omega
  obtain ⟨t3, t1⟩ := sub_lt_iff3 _ hax31
  rw [F32.ax_toNat] at t3 t1
  unfold l1InF
  dsimp only
  have e1 : (0xbf800000#32).toNat = 0xbf800000 := rfl
  by_cases hb : ExecFloat.Binary.toNatBits x < 0xbf800000
  · have hb' : (F32.wordOf x).toNat < (0xbf800000#32).toNat := by rw [F32.wordOf_toNat, e1]; exact hb
    rw [ite_eq_left hb']
    -- `x` is a NaN of positive sign: a finite `x` would be in the domain, `+∞` is left out
    have hax : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra hc
      push Not at hc
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x7f800000 with h' | h'
      · have hf : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
        apply hd
        refine ⟨hf, ?_⟩
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hs | hs
        · have := (F32.val_word_sign x hf).1 hs; linarith only [this]
        · have hc1 := cp_cmpW hf (c := 0x3f800000) (by norm_num)
          rw [w1] at hc1
          have := hc1.1 (by omega)
          have hn := (F32.val_word_sign x hf).2.1 hs
          rw [abs_of_nonpos hn] at this; linarith only [this]
      · apply hi
        have : ExecFloat.Binary.toNatBits x = 0x7f800000 := by omega
        rw [hxw, this]; rfl
    have hnan := F32.nan_of_word hax
    rw [ite_eq_right (fun h => by have := (t3.1 h).2; omega),
      ite_eq_right (fun h => by have := (t1.1 h).2; omega)]
    exact ⟨hnan, hnan⟩
  · have hb' : ¬ (F32.wordOf x).toNat < (0xbf800000#32).toNat := by
      rw [F32.wordOf_toNat, e1]; exact hb
    rw [ite_eq_right hb']
    have hne : ¬ F32.wordOf x = 0xbf800000#32 := by
      intro he
      have : ExecFloat.Binary.toNatBits x = 0xbf800000 := by
        have := congrArg BitVec.toNat he
        rwa [F32.wordOf_toNat] at this
      apply hd
      rw [hxw, this]
      obtain ⟨f, v⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
      exact ⟨f, by rw [v]; norm_num⟩
    rw [ite_eq_right hne, endsW_eq]
    exact ⟨by decide, by decide⟩

/-- **`mathri_log10p1f_in` in every mode.** -/
theorem l1InFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK l1Ker W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.Log10p1fCell near) {H : ExHash} (hok : E ≠ [] → cpHashOK H E = true)
    (name : String) (m : Mode) : Log10p1Spec32In ((l1InFn W E H name).runM m) := by
  rw [show (l1InFn W E H name).runM m = fun x => ((l1InF m W E x).1, (l1InF m W E x).2.1) from
    funext (l1InFn_runM m W hok name)]
  refine ⟨fun x hx h1 => l1InF_encl h hax m hx h1, ?_, ?_, fun x hd hi => l1InF_nan m W E hd hi,
    fun x hx h0 => ?_⟩
  · show ((l1InF m W E inf32).1, (l1InF m W E inf32).2.1) = _
    rw [l1InF_inf]
  · show ((l1InF m W E (ExecFloat.Binary.ofNatBits 0xbf800000)).1,
      (l1InF m W E (ExecFloat.Binary.ofNatBits 0xbf800000)).2.1) = _
    rw [l1InF_m1]
  · show ((l1InF m W E x).1, (l1InF m W E x).2.1) = _
    rw [l1InF_zero m W E hx h0]

end Mathri.Log10p1
