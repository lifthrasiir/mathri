/-
`mathri_tgammaf_cr` in scalar code: the range of the cells first (docs/tgamma.md), in every mode,

    2^-18 ≤ |x| < 4:                       the program `p`, by one comparison of words
    |x| < 2^-18 normal, x ≥ 36, x ≤ -2^23: the rounding of 1/x + (A·x - G), of 2^200 or of a NaN, a select
    the rest, and the powers of two:       the program `g` of every mode

On inputs of every magnitude the second line takes nine in ten, and what it takes is easy to predict. Its
values are those of `g` (`Mathri.Tgamma.tgCRF`), the listed inputs by the same hash, so it needs no bound of
its own (`tgRim_cases`). The NaN at the negative integers is signalling: its rounding raises invalid.
-/
module

public import Mathri.Tgamma.F32.Fn
public import Mathri.Tgamma.Spec
import Mathri.Tgamma.F32.CR.Spec
import Mathri.Tgamma.F32.Ends
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Grid
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-- The word of `x`. -/
abbrev rimU (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)

/-- The word of `|x|`. -/
def rimA (ux : BitVec 32) : BitVec 32 := ux &&& 0x7fffffff#32

/-- Whether `2^-18 ≤ |x| < 4`. -/
def rimMid (ux : BitVec 32) : Prop := (rimA ux - 0x36800000#32).toNat < (0x0a000000#32 : BitVec 32).toNat

instance (ux : BitVec 32) : Decidable (rimMid ux) := by unfold rimMid; infer_instance

/-- The word of `|x|`, or `0` from `2^-18` to `36` or `-2^23` and at the powers of two. -/
def rimK (ux : BitVec 32) : BitVec 32 :=
  if (rimA ux - 0x36800000#32).toNat <
      (if ux.toNat < (0x80000000#32 : BitVec 32).toNat then 0x0b900000#32 else 0x14800000#32 : BitVec 32).toNat then 0#32
  else if rimA ux &&& 0x7fffff#32 = 0#32 then 0#32 else rimA ux

/-- Whether the ends take `x`. -/
def rimEnd (ux : BitVec 32) : Prop :=
  (rimK ux - 0x00800000#32).toNat < (0x7f000000#32 : BitVec 32).toNat

instance (ux : BitVec 32) : Decidable (rimEnd ux) := by unfold rimEnd; infer_instance

/-- A signalling NaN that the rounding to binary32 makes the standard one: its payload is below the last bit. -/
def wSN : BitVec 64 := 0x7ff0000000000001#64

/-- The binary64 at the ends. -/
noncomputable def rimV (m : IR.Mode) (ux : BitVec 32) (x : Binary32) : Binary64 :=
  if (rimA ux).toNat < (0x36800000#32 : BitVec 32).toNat then tinyM m (extM m x)
  else if ux.toNat < (0x80000000#32 : BitVec 32).toNat then f64w wHuge else ExecFloat.Binary.ofNatBits wSN.toNat

/-- The word of `|x|`, on `[ux, x]`. -/
def rimAIR : Exp [.u32, .f32] .u32 := .and (v# 0) (.word 0x7fffffff#32)

/-- The ends, on `[ux, x]`. -/
def rimVIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "Near 0: Gamma(x) = 1/x - G + A*x + O(x^2). Far from it an overflow, or at the negative") <|
  .note (.rem "integers a signalling NaN, whose rounding raises invalid.") <|
  .let_ "z" (.ext (v# 1)) <|
  .let_ "near" (.add64 (.div64 (.f64 wOne) (v# 0)) (.sub64 (.mul64 (.f64 wA) (v# 0)) (.f64 wG))) <|
  .let_ "big" (.f64 wHuge) <|
  .let_ "pole" (.ofBits64 (.word wSN)) <|
  .let_ "far" (.ite (.ult (v# 4) (.word 0x80000000#32)) (v# 1) (v# 0)) <|
  -- [far, pole, big, near, z, ux, x]
  .ite (.ult (.and (v# 5) (.word 0x7fffffff#32)) (.word 0x36800000#32)) (v# 3) (v# 0)

/-- The program. -/
def tgRimFn (X : List (Nat × Nat)) (H : ExHash) (p g : Fn1) (main slow name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) <|
    .note (.rem "2^-18 <= |x| < 4: the cells.") <|
    .ite (.expect (.ult (.isub rimAIR (.word 0x36800000#32)) (.word 0x0a000000#32)) true)
      (.call (ps := [.f32]) (params := ["x"]) main .hot p.body (.tcons (v# 1) .tnil)) <|
    .note (.rem "Nearer to 0, from 36 on and up to -2^23, but at no power of 2.") <|
    .ite (.expect (.ult (.isub
          (.ite (.ult (.isub rimAIR (.word 0x36800000#32))
              (.ite (.ult (v# 0) (.word 0x80000000#32)) (.word 0x0b900000#32) (.word 0x14800000#32))) (.word 0#32)
            (.ite (.eq (.and rimAIR (.word 0x7fffff#32)) (.word 0#32)) (.word 0#32) rimAIR))
        (.word 0x00800000#32)) (.word 0x7f000000#32)) true)
      (cpExcIR H X (.rnd rimVIR))
      (.call (ps := [.f32]) (params := ["x"]) slow .cold g.body (.tcons (v# 1) .tnil))⟩

private theorem rimVIR_evalM (m : IR.Mode) (ux : BitVec 32) (x : Binary32) :
    rimVIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = rimV m ux x := by
  unfold rimVIR rimV rimA
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- **The program is its model.** -/
theorem tgRimFn_runM {X : List (Nat × Nat)} {H : ExHash} (hH : cpHashOK H X = true) (p g : Fn1)
    (main slow name : String) (m : IR.Mode) (x : Binary32) :
    (tgRimFn X H p g main slow name).runM m x =
      if rimMid (rimU x) then p.runM m x
      else if rimEnd (rimU x) then cpExc m X (rimU x) (rndM m (rimV m (rimU x) x)) else g.runM m x := by
  unfold Fn1.runM tgRimFn
  simp only [Exp.evalM, Env.get, cpExcIR_evalM m hH, rimVIR_evalM, decide_eq_true_eq]
  rfl

private theorem sn_nan : ∀ m : IR.Mode,
    ExecFloat.Binary.isNaN (rndM m (ExecFloat.Binary.ofNatBits wSN.toNat : Binary64)) = true := by
  intro m; cases m <;> decide +kernel

/-- **The ends** are what the program `tgCRFn` gives, or a NaN at a negative integer, where it gives one. -/
private theorem tgRim_cases (m : IR.Mode) (W : TgWords) (X : List (Nat × Nat)) {x : Binary32}
    (h1 : ¬ rimMid (rimU x)) (h2 : rimEnd (rimU x)) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧
      (cpExc m X (rimU x) (rndM m (rimV m (rimU x) x)) = tgCRF m W X x ∨
        ExecFloat.Binary.isNaN (cpExc m X (rimU x) (rndM m (rimV m (rimU x) x))) = true ∧
          ∃ n : ℕ, 0 < n ∧ F32.val x = -(n : ℝ)) := by
  have hb := F32.bits32_lt x
  have e : (rimA (rimU x)).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.word_abs_toNat _ hb
  have eu : (rimU x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have c1 : (0x36800000#32 : BitVec 32).toNat = 0x36800000 := rfl
  have c2 : (0x0a000000#32 : BitVec 32).toNat = 0x0a000000 := rfl
  have c3 : (0x80000000#32 : BitVec 32).toNat = 0x80000000 := rfl
  have c4 : (0x0b900000#32 : BitVec 32).toNat = 0x0b900000 := rfl
  have c5 : (0x14800000#32 : BitVec 32).toNat = 0x14800000 := rfl
  have c6 : (0x00800000#32 : BitVec 32).toNat = 0x00800000 := rfl
  have c7 : (0x7f000000#32 : BitVec 32).toNat = 0x7f000000 := rfl
  have c8 : (0#32 : BitVec 32).toNat = 0 := rfl
  unfold rimMid at h1
  rw [BitVec.toNat_sub, c1, c2] at h1
  -- what the tests leave
  obtain ⟨k1, k2, k3⟩ : ¬ (rimA (rimU x) - 0x36800000#32).toNat <
        (if (rimU x).toNat < (0x80000000#32 : BitVec 32).toNat then 0x0b900000#32 else 0x14800000#32 :
          BitVec 32).toNat ∧ rimA (rimU x) &&& 0x7fffff#32 ≠ 0#32 ∧
      (rimA (rimU x) - 0x00800000#32).toNat < 0x7f000000 := by
    unfold rimEnd rimK at h2
    rw [c7] at h2
    refine ⟨fun a => ?_, fun b => ?_, ?_⟩
    · rw [ite_eq_left a] at h2; exact absurd h2 (by decide)
    · rw [ite_eq_left b, ite_self] at h2; exact absurd h2 (by decide)
    · by_cases a : (rimA (rimU x) - 0x36800000#32).toNat <
          (if (rimU x).toNat < (0x80000000#32 : BitVec 32).toNat then 0x0b900000#32 else 0x14800000#32 :
            BitVec 32).toNat
      · rw [ite_eq_left a] at h2; exact absurd h2 (by decide)
      · by_cases b : rimA (rimU x) &&& 0x7fffff#32 = 0#32
        · rw [ite_eq_left b, ite_self] at h2; exact absurd h2 (by decide)
        · rw [ite_eq_right a, ite_eq_right b] at h2; exact h2
  rw [BitVec.toNat_sub, c6] at k3
  rw [BitVec.toNat_sub, c1] at k1
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  have h0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
  refine ⟨hx, h0, ?_⟩
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  have hux : extM m (ofW (rimU x)) = extM m x := by
    have : ofW (rimU x) = x := by
      change ExecFloat.Binary.ofNatBits (rimU x).toNat = x
      rw [eu, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [this]
  by_cases hn : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x36800000
  · -- near zero
    left
    have hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ) := fun n hv => by
      have c := (F32.word_cmp32 hx (c := 0x36800000) (by norm_num)).1 hn
      rw [hv, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
        show F32.wordAbs32 0x36800000 = 1 / 2 ^ 18 by unfold F32.wordAbs32; norm_num] at c
      have hn1 : (n : ℝ) < 1 := c.trans (by norm_num)
      have : n = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hn1)
      rw [this] at hv; exact h0 (by rw [hv]; simp)
    unfold tgCRF; dsimp only
    rw [endsF_reg hx hreg]
    have hk : onKer (rimU x) = true := by
      unfold onKer; dsimp only
      have ea : (rimU x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := e
      have d1 : (BitVec.ofNat 32 wXHI).toNat = 0x420c2910 := rfl
      have d2 : (BitVec.ofNat 32 (wNeg + 1)).toNat = 0x422a0001 := rfl
      have d3 : ¬ (rimU x &&& 0x7fffffff#32).toNat < (0x00200001#32 : BitVec 32).toNat := by
        rw [ea, show (0x00200001#32 : BitVec 32).toNat = 0x00200001 from rfl]; omega
      have d4 : ¬ (rimU x &&& 0x7fffffff#32) = 0x00400000#32 := fun h => by
        have := congrArg BitVec.toNat h
        rw [ea, show (0x00400000#32 : BitVec 32).toNat = 0x00400000 from rfl] at this; omega
      have d5 : (if (rimU x).toNat < (0x80000000#32 : BitVec 32).toNat then
          decide ((rimU x &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wXHI).toNat)
          else decide ((rimU x &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 (wNeg + 1)).toNat)) = true := by
        rw [d1, d2, ea]; split_ifs <;> exact decide_eq_true (by omega)
      rw [ite_eq_left d5, ite_eq_right d3, ite_eq_right (c := (rimU x &&& 0x7fffffff#32 &&& 0x7fffff#32) = 0#32) k2,
        ite_eq_right d4]
      split_ifs <;> rfl
    have hc : coreM m W (rimU x) = tinyM m (extM m x) := by
      unfold coreM kerM
      rw [ite_eq_left hk, hux]
      refine ite_eq_left ?_
      change (rimA (rimU x)).toNat < 0x36800000
      rw [e]; exact hn
    rw [hc]
    have hv : rimV m (rimU x) x = tinyM m (extM m x) := ite_eq_left (by rw [e, c1]; exact hn)
    rw [hv]
  by_cases hp : ExecFloat.Binary.toNatBits x < 0x80000000
  · -- the overflow
    left
    rw [ite_eq_left (by rw [eu, c3]; exact hp), c4] at k1
    have hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ) := fun n hv => by
      have := s1 (by omega)
      have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h4 : F32.val x = 0 := le_antisymm (by rw [hv]; linarith only [h3]) this
      exact h0 h4
    unfold tgCRF; dsimp only
    rw [endsF_reg hx hreg]
    have ea : (rimU x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := e
    have d0 : (rimU x).toNat < (0x80000000#32 : BitVec 32).toNat := by rw [eu, c3]; exact hp
    have d1 : ¬ (rimU x &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wXHI).toNat := by
      rw [ea, show (BitVec.ofNat 32 wXHI).toNat = 0x420c2910 from rfl]; omega
    have hk : onKer (rimU x) = false := by
      unfold onKer; dsimp only
      refine ite_eq_right ?_
      rw [ite_eq_left d0]; simpa using d1
    have hc : coreM m W (rimU x) = f64w wHuge := by
      unfold coreM otherM; dsimp only
      rw [ite_eq_right (by rw [hk]; exact Bool.false_ne_true), ite_eq_left d0, ite_eq_right d1]
    have hv : rimV m (rimU x) x = f64w wHuge := by
      unfold rimV
      rw [ite_eq_right (by rw [e, c1]; exact hn), ite_eq_left d0]
    rw [hc, hv]
  -- the negative integers
  rw [ite_eq_right (by rw [eu, c3]; exact hp), c5] at k1
  have hv : rimV m (rimU x) x = ExecFloat.Binary.ofNatBits wSN.toNat := by
    unfold rimV
    rw [ite_eq_right (by rw [e, c1]; exact hn), ite_eq_right (by rw [eu, c3]; exact hp)]
  rw [hv]
  cases hl : cpLook X (rimU x) with
  | some z =>
    left
    unfold tgCRF; dsimp only
    rw [cpExc_look, cpExc_look, hl]
  | none =>
    right
    constructor
    · rw [cpExc_look, hl]; exact sn_nan m
    · have hlow : (2 : ℝ) ^ (23 : ℤ) ≤ |F32.val x| := by
        have c := F32.word_cmp32 hx (c := 0x4b000000) (by norm_num)
        rw [show F32.wordAbs32 0x4b000000 = 2 ^ (23 : ℤ) by unfold F32.wordAbs32; norm_num] at c
        rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x4b000000 ∨
          0x4b000000 < ExecFloat.Binary.toNatBits x % 2 ^ 31) with h | h
        · exact (c.2.1 h).ge
        · exact (c.2.2 h).le
      obtain ⟨n, hn'⟩ := F32.exists_int_of_le (F32.onGrid_val hx) _ hlow
      rw [show (23 : ℤ) - 23 = 0 by norm_num, zpow_zero, mul_one] at hn'
      have hneg : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) h0
      have hnn : n < 0 := by rw [hn'] at hneg; exact_mod_cast hneg
      refine ⟨n.natAbs, by omega, ?_⟩
      rw [hn']
      have : ((n.natAbs : ℤ) : ℝ) = -(n : ℝ) := by
        rw [Int.ofNat_natAbs_of_nonpos hnn.le]; push_cast; ring
      rw [show ((n.natAbs : ℕ) : ℝ) = ((n.natAbs : ℤ) : ℝ) from (Int.cast_natCast _).symm, this]; ring

/-- **The program** rounds correctly in every mode in which `p` and `tgCRFn` do. -/
theorem tgRimFn_spec {W : TgWords} {X : List (Nat × Nat)} {H : ExHash} (hH : cpHashOK H X = true) {p : Fn1}
    {nm : String} {m : IR.Mode} (hp : TgammaSpec32RM m (p.runM m))
    (hg : TgammaSpec32RM m ((tgCRFn W X H nm).runM m)) (main slow name : String) :
    TgammaSpec32RM m ((tgRimFn X H p (tgCRFn W X H nm) main slow name).runM m) := by
  set F := (tgRimFn X H p (tgCRFn W X H nm) main slow name).runM m with hF
  have cs : ∀ x : Binary32, F x = p.runM m x ∨ F x = (tgCRFn W X H nm).runM m x ∨
      (F32.Fin32 x ∧ F32.val x ≠ 0 ∧ ExecFloat.Binary.isNaN (F x) = true ∧
        ∃ n : ℕ, 0 < n ∧ F32.val x = -(n : ℝ)) := fun x => by
    rw [hF, tgRimFn_runM hH]
    split_ifs with h1 h2
    · exact .inl rfl
    · obtain ⟨hx, h0, h | h⟩ := tgRim_cases m W X h1 h2
      · exact .inr (.inl (by rw [h, tgCRFn_runM m W hH]))
      · exact .inr (.inr ⟨hx, h0, h⟩)
    · exact .inr (.inl rfl)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hg
  have pick : ∀ (P : Binary32 → Prop) (x : Binary32), ¬ (F32.Fin32 x ∧ F32.val x ≠ 0) →
      P (p.runM m x) → P ((tgCRFn W X H nm).runM m x) → P (F x) := fun P x hx a b => by
    rcases cs x with e | e | e
    · rw [e]; exact a
    · rw [e]; exact b
    · exact absurd ⟨e.1, e.2.1⟩ hx
  refine ⟨fun x hx hreg => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩
  · rcases cs x with e | e | ⟨-, -, -, n, -, e⟩
    · rw [e]; exact p1 x hx hreg
    · rw [e]; exact g1 x hx hreg
    · exact absurd e (hreg n)
  · exact pick (fun y => ExecFloat.Binary.isNaN y = true) x (fun h => F32.nan_not_fin hx h.1) (p2 x hx) (g2 x hx)
  · refine pick (fun y => y = F32.inf32) F32.zero32 (fun h => h.2 ?_) p3 g3
    exact (F32.of_decodes (w := 0) (q := 0) (by decide +kernel)).2.trans (by norm_num)
  · refine pick (fun y => y = F32.ninf32) nzero32 (fun h => h.2 ?_) p4 g4
    exact (F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)).2.trans (by norm_num)
  · exact pick (fun y => y = F32.inf32) _ (fun h => absurd h.1 (by decide)) p5 g5
  · exact pick (fun y => ExecFloat.Binary.isNaN y = true) _ (fun h => absurd h.1 (by decide)) p6 g6
  · rcases cs x with e | e | e
    · rw [e]; exact p7 x hx n hn hv
    · rw [e]; exact g7 x hx n hn hv
    · exact e.2.2.1

end Mathri.Tgamma
