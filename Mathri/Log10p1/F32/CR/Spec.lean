/-
The CellPoly `log10p1f` rounds `log10(1 + x)` in every mode (`l1CrFn_spec`), under the axiom
`Mathri.TMD.log10p1f_cell` and the checks of `Mathri.Asinh.CPOK` for the kernel `l1Ker`:

* the seven `x = 10^k - 1`: `k`, read off the tables (`l1Cr_exact`);
* every other finite `x > -1`, `x ≠ 0`: the kernel path (`Mathri.Asinh.cp_main`), keyed on the word
  of `x`, with `|F|` within `3·2^-50·|F|` (`l1Tiny_spec`, `l1Main_spec`);
* `-1`: `x / +0 = -∞`; below `-1`, `-∞` and NaNs: a NaN; `±0`, `+∞`: `x + x = x`.
-/
module

public import Mathri.Log10p1.F32.KerMain
public import Mathri.Log10p1.F32.CR.TMD
public import Mathri.Log10p1.Spec
import Mathri.Asinh.F32.CR.CellPoly.AsinhSpec
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F64.Mode
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32)

set_option exponentiation.threshold 2000

private theorem w1 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num

/-- A finite `x > -1` has a word below that of `-1`. -/
theorem word_lt_m1 {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x) :
    ExecFloat.Binary.toNatBits x < 0xbf800000 := by
  have hw := F32.bits32_lt x
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
  · omega
  · have hn := (F32.val_word_sign x hx).2.1 h
    have hc := cp_cmpW hx (c := 0x3f800000) (by norm_num)
    rw [w1] at hc
    have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by
      by_contra hh
      have := hc.2 (not_lt.1 hh)
      rw [abs_of_nonpos hn] at this; linarith only [this, h1]
    omega

/-- The word of `|x|` is neither `0` nor past the largest finite. -/
theorem ax_mid {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ((F32.wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat := by
  have hf := F32.fin_ax hx
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h =>
    h0 ((F32.val_word_sign x hx).2.2.2 h)
  rw [← F32.ax_toNat] at hnz
  have e1 : (0x7f800000#32).toNat = 0x7f800000 := rfl
  have e2 : (0x7f7fffff#32).toNat = 0x7f7fffff := rfl
  rw [e1] at hf
  rw [e2, BitVec.toNat_sub]
  have : (1#32).toNat = 1 := rfl
  rw [this]
  have hl := (F32.wordOf x &&& 0x7fffffff#32).isLt
  omega

/-- `log10(10^k) = k`. -/
private theorem logb_pow10 (k : ℕ) : Real.logb 10 (10 ^ k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- An integer `k ≤ 7` is a binary32: it rounds to itself. -/
private theorem isRound_int (m : Mode) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 7) {y : Binary32} (hy : F32.Fin32 y)
    (hv : F32.val y = k) : F32.IsRound m (k : ℝ) y := by
  have g : Model.roundAt F32.fmt (k : ℝ) m = k :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨k, 0, by push_cast; ring, by
        have : (k : ℤ) ≤ 7 := by exact_mod_cast hk
        rw [abs_of_nonneg (by positivity)]; omega, by norm_num⟩) m
  unfold F32.IsRound
  have hM : (7 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hk' : (k : ℝ) ≤ 7 := by exact_mod_cast hk
  rw [g, ite_eq_left (by rw [abs_of_nonneg (by positivity)]; linarith only [hk', hM])]
  refine ⟨hy, hv, fun h => ?_⟩
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  linarith only [this, h]

/-- One exact case: the word `w` of `10^k - 1` gives the word `kw` of `k`. -/
private theorem ex_case (m : Mode) (w k kw : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 7)
    (hw : F32.decodes w ((10 : ℚ) ^ k - 1) = true) (hkw : F32.decodes kw (k : ℚ) = true)
    {x : Binary32} (he : ExecFloat.Binary.toNatBits x = w) :
    F32.IsRound m (l10p1 (F32.val x)) (ExecFloat.Binary.ofNatBits kw) := by
  have hx : x = ExecFloat.Binary.ofNatBits w := by rw [← he, ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨-, hv⟩ := F32.of_decodes hw
  obtain ⟨kf, kv⟩ := F32.of_decodes hkw
  rw [hx, hv]
  have e : l10p1 (((10 : ℚ) ^ k - 1 : ℚ) : ℝ) = k := by
    unfold l10p1; push_cast; rw [add_sub_cancel, logb_pow10]
  rw [e]
  exact isRound_int m k hk1 hk kf (by rw [kv]; push_cast; rfl)

/-- The slots of the tables: a NaN word, or an exact case. -/
private theorem exW_cases : ∀ s < 16, exW.getD s 0 = 0xffffffff#32 ∨
    (exW.getD s 0, exK.getD s 0) ∈ [(0x41100000#32, 0x3f800000#32), (0x42c60000#32, 0x40000000#32),
      (0x4479c000#32, 0x40400000#32), (0x461c3c00#32, 0x40800000#32),
      (0x47c34f80#32, 0x40a00000#32), (0x497423f0#32, 0x40c00000#32),
      (0x4b18967f#32, 0x40e00000#32)] := by decide

/-- **The exact cases** `x = 10^k - 1`. -/
theorem l1Cr_exact (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x)
    (he : F32.wordOf x = exW.getD (exSlot (F32.wordOf x)) 0) :
    F32.IsRound m (l10p1 (F32.val x))
      (ExecFloat.Binary.ofNatBits (exK.getD (exSlot (F32.wordOf x)) 0).toNat) := by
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
    · exact ex_case m _ 1 _ le_rfl (by norm_num) (by decide +kernel) (by decide +kernel) he'
    · exact ex_case m _ 2 _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) he'
    · exact ex_case m _ 3 _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) he'
    · exact ex_case m _ 4 _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) he'
    · exact ex_case m _ 5 _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) he'
    · exact ex_case m _ 6 _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) he'
    · exact ex_case m _ 7 _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) he'

/-- Off the exact cases, the word of `x` is not one of the axiom's left-out words. -/
theorem l1_notExact {x : Binary32} (he : ¬ F32.wordOf x = exW.getD (exSlot (F32.wordOf x)) 0) :
    ExecFloat.Binary.toNatBits x ∉ Mathri.TMD.log10p1fExact := by
  intro hm
  apply he
  have e : F32.wordOf x = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) := rfl
  rw [e]
  generalize ExecFloat.Binary.toNatBits x = w at hm
  simp only [Mathri.TMD.log10p1fExact, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `|log10(1 + x)| ≤ 2^127` on binary32's `x > -1`. -/
theorem l10p1_le {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x) :
    |l10p1 (F32.val x)| ≤ 2 ^ 127 := by
  set t := F32.val x with ht
  have hle : -1 + 1 / 2 ^ 24 ≤ t := by
    rcases le_or_gt 0 t with hp | hn
    · linarith only [hp]
    · have hm := F32.word_cmp32 hx (c := 0x3f7fffff) (by norm_num)
      have w1m : F32.wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by unfold F32.wordAbs32; norm_num
      have hm1 := F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)
      rw [w1m] at hm
      rw [w1] at hm1
      have hA1 : |t| < 1 := by rw [abs_of_neg hn]; linarith only [h1]
      have : |t| ≤ 1 - 1 / 2 ^ 24 := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f7fffff with h' | h'
        · exact (hm.1 h').le
        · rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with h'' | h''
          · exact (hm.2.1 (by omega)).le
          · rcases Nat.lt_or_ge 0x3f800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with k | k
            · have := hm1.2.2 k; linarith only [this, hA1]
            · have := hm1.2.1 (by omega); linarith only [this, hA1]
      rw [abs_of_neg hn] at this; linarith only [this]
  have hmax : t ≤ 2 ^ 128 := by
    have h := F32.abs_val_le_max hx
    have hm : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
    linarith only [h, hm, le_abs_self t]
  have hpos : 0 < 1 + t := by linarith only [hle]
  have hl := Real.log_le_sub_one_of_pos hpos
  -- `-log(1 + t) ≤ 1/(1 + t) ≤ 2^24`
  have hlo : -2 ^ 24 ≤ Real.log (1 + t) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
    rw [Real.log_inv] at this
    have : (1 + t)⁻¹ ≤ 2 ^ 24 := by
      rw [inv_le_comm₀ hpos (by norm_num)]; linarith only [hle]
    linarith only [this, ‹-Real.log (1 + t) ≤ (1 + t)⁻¹ - 1›]
  have hL := log10_mem
  rw [l10p1_eq, abs_mul, abs_of_pos (a := 1 / Real.log 10) (by apply div_pos one_pos; linarith only [hL.1])]
  have hi : 1 / Real.log 10 ≤ 1 := by
    rw [div_le_one (by linarith only [hL.1])]; linarith only [hL.1]
  have ha : |Real.log (1 + t)| ≤ 2 ^ 127 := by
    rw [abs_le]; constructor
    · linarith only [hlo]
    · -- `log(1 + t) = 2 log √(1 + t) ≤ 2 √(1 + t) ≤ 2^66`
      have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hpos)
      rw [Real.log_sqrt hpos.le] at hs
      have : √(1 + t) ≤ 2 ^ 65 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [hmax]⟩
      linarith only [hs, this]
  calc |Real.log (1 + t)| * (1 / Real.log 10) ≤ 2 ^ 127 * 1 :=
        mul_le_mul ha hi (by apply div_nonneg zero_le_one; linarith only [hL.1]) (by norm_num)
    _ = 2 ^ 127 := mul_one _

/-- The kernel within the axiom's bound, off the listed inputs. -/
theorem l1Ker_spec (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7) {x : Binary32}
    (hx : F32.Fin32 x) (h1 : -1 < F32.val x) (h0 : F32.val x ≠ 0) :
    Fin64 (l1Ker m W (F32.wordOf x)) ∧
      abs (val (l1Ker m W (F32.wordOf x)) - |l10p1 (F32.val x)|) ≤
        Mathri.TMD.asinhfCellB |l10p1 (F32.val x)| := by
  rcases lt_or_ge |F32.val x| (1 / 2 ^ 13) with ht | ht
  · obtain ⟨f, e⟩ := l1Tiny_spec m W hx h0 ht
    refine ⟨f, e.trans ?_⟩
    unfold Mathri.TMD.asinhfCellB
    have := abs_nonneg (l10p1 (F32.val x))
    nlinarith only [this]
  · exact l1Main_spec m hF hP hx h1 ht

/-- The sign: `±|F|` with the sign of `x` is `F`. -/
theorem l1_sign {x : Binary32} (h1 : -1 < F32.val x) (P : Prop) [Decidable P]
    (hP : P ↔ F32.val x < 0) :
    (if P then -|l10p1 (F32.val x)| else |l10p1 (F32.val x)|) = l10p1 (F32.val x) := by
  have hL := log10_mem
  have hi : 0 < 1 / Real.log 10 := by apply div_pos one_pos; linarith only [hL.1]
  by_cases h : P
  · rw [ite_eq_left h]
    have hn : l10p1 (F32.val x) < 0 := by
      rw [l10p1_eq]
      exact mul_neg_of_neg_of_pos (Real.log_neg (by linarith only [h1])
        (by linarith only [hP.1 h])) hi
    rw [abs_of_neg hn, neg_neg]
  · rw [ite_eq_right h]
    have hp : 0 ≤ l10p1 (F32.val x) := by
      rw [l10p1_eq]
      exact mul_nonneg (Real.log_nonneg (by linarith only [not_lt.1 (fun h' => h (hP.2 h'))]))
        hi.le
    rw [abs_of_nonneg hp]

/-- **log10p1**, every finite `x > -1`, `x ≠ 0`. -/
theorem l1CrF_isRound {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK l1Ker W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.Log10p1fCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : -1 < F32.val x) (h0 : F32.val x ≠ 0) :
    F32.IsRound m (l10p1 (F32.val x)) (l1CrF m W E x) := by
  unfold l1CrF
  dsimp only
  have hb : (F32.wordOf x).toNat < (0xbf800000#32).toNat := by
    rw [F32.wordOf_toNat]; exact word_lt_m1 hx h1
  rw [ite_eq_left hb, ite_eq_left (ax_mid hx h0)]
  by_cases he : F32.wordOf x = exW.getD (exSlot (F32.wordOf x)) 0
  · rw [ite_eq_left he]; exact l1Cr_exact m hx h1 he
  · rw [ite_eq_right he]
    have hT := hax x hx h1 h0 (l1_notExact he)
    rw [← F32.wordOf_toNat] at hT
    have key := cp_main m h.excOK h.evalOK (h.run m) h.cover (sgnW (F32.wordOf x)) (F32.wordOf x)
      (l10p1_le hx h1) hT (fun _ => l1Ker_spec m (cpWordsOK_spec h.words) h.poly hx h1 h0)
    rw [l1_sign h1 _ (sgnW_lt hx h0)] at key
    exact key

private theorem l1CrF_m1 (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) :
    l1CrF m W E (ExecFloat.Binary.ofNatBits 0xbf800000) = ninf32 := by
  unfold l1CrF
  simp +decide only [F32.ninf32, ite_false, ite_true]
  cases m <;> decide

private theorem l1CrF_inf (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) :
    l1CrF m W E inf32 = inf32 := by
  unfold l1CrF
  simp +decide only [F32.inf32, ite_false, ite_true]
  cases m <;> decide

/-- `±0`. -/
private theorem l1CrF_zero (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : l1CrF m W E x = x := by
  have hw := F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hc; exact (F32.val_word_sign x hx).2.2.1 hc h0
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  rcases hx' with rfl | rfl <;>
  · unfold l1CrF
    simp +decide only [ite_true, ite_false]
    cases m <;> decide

/-- Off the domain, `+∞` aside: a NaN. -/
private theorem l1CrF_nan (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hd : ¬ (F32.Fin32 x ∧ -1 ≤ F32.val x)) (hi : x ≠ inf32) :
    ExecFloat.Binary.isNaN (l1CrF m W E x) = true := by
  have hw := F32.bits32_lt x
  have hxw : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  unfold l1CrF
  dsimp only
  have e1 : (0xbf800000#32).toNat = 0xbf800000 := rfl
  have e2 : (0x7f7fffff#32).toNat = 0x7f7fffff := rfl
  rw [F32.wordOf_toNat, e1]
  by_cases hb : ExecFloat.Binary.toNatBits x < 0xbf800000
  · rw [ite_eq_left hb]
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
    have hne : ¬ (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) &&& 0x7fffffff#32) - 1#32).toNat <
        (0x7f7fffff#32).toNat := by
      rw [e2, BitVec.toNat_sub]
      have : (1#32).toNat = 1 := rfl
      rw [this]
      have ha := F32.ax_toNat x
      simp only [F32.wordOf] at ha
      rw [ha]
      omega
    rw [ite_eq_right hne]
    exact cp_add_nan hnan m
  · rw [ite_eq_right hb]
    have hne : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0xbf800000#32 := by
      intro he
      have : ExecFloat.Binary.toNatBits x = 0xbf800000 := by
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this; exact this
      apply hd
      rw [hxw, this]
      obtain ⟨f, v⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
      exact ⟨f, by rw [v]; norm_num⟩
    rw [ite_eq_right hne]
    decide

/-- The ends of `log10p1f`. -/
theorem l1CrF_ends (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) : Log10p1Ends32 (l1CrF m W E) :=
  ⟨l1CrF_m1 m W E, fun _ hd hi => l1CrF_nan m W E hd hi, l1CrF_inf m W E,
    fun _ hx h0 => l1CrF_zero m W E hx h0⟩

/-- **`log10p1f` in every mode.** -/
theorem l1CrFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK l1Ker W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.Log10p1fCell near) {H : ExHash} (hok : E ≠ [] → cpHashOK H E = true)
    (name : String) (m : Mode) : Log10p1Spec32RM m ((l1CrFn W E H name).runM m) := by
  rw [show (l1CrFn W E H name).runM m = l1CrF m W E from funext (l1CrFn_runM m W hok name)]
  exact ⟨fun x hx h1 h0 => l1CrF_isRound h hax m hx h1 h0, l1CrF_ends m W E⟩

end Mathri.Log10p1
