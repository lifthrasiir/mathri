/-
The promise of the binary32 `sinpi`, `cospi`, `tanpi` of `Mathri.Pi.F32.Mod1.Fn` (`PiSpec32`), from
a kernel within `ε` (`KOK`) and the words at the special points (`spOK`): the branches of `mF`
around the positive path, as in `Mathri.Pi.F32.PolySpec`.
-/
module

public import Mathri.Pi.F32.Mod1.Tan
public import Mathri.Pi.F32.Mod1.Words
public import Mathri.Pi.F32.CR.TMD
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Pi.Mod1

open Mathri.IR Mathri.Pi Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word_abs_toNat)

/-- The accuracy `2^p` that a kernel within `ε` gives. -/
def PBound (ε : ℝ) : PiFn → ℤ → Prop
  | .sin, p => ε * 2 ^ 24 + 1 / 2 ≤ 2 ^ p
  | .cos, p => ε * 2 ^ 24 + 9 / 16 ≤ 2 ^ p
  | .tan, p => tanB ε ≤ 2 ^ p

/-- The word `0x4b800000` is `2^24`. -/
private theorem wordAbs32_h24 : F32.wordAbs32 0x4b800000 = 2 ^ 24 := by
  unfold F32.wordAbs32; norm_num

/-- For a finite `x`, the word test of `mF` is `|x| < 2^24`. -/
private theorem word_h24 {x : Binary32} (hx : F32.Fin32 x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 ↔ |F32.val x| < 2 ^ 24 := by
  obtain ⟨hlt, heq, hgt⟩ := F32.word_cmp32 hx (c := 0x4b800000) (by norm_num)
  rw [wordAbs32_h24] at hlt heq hgt
  refine ⟨hlt, fun h => ?_⟩
  by_contra hn
  rcases Nat.lt_or_ge 0x4b800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · linarith [hgt h']
  · linarith [heq (by omega)]

private theorem mF_nan (nf : Bool) (c : Binary32) (cs : List Binary32) (fn : PiFn) {x : Binary32}
    (hx : ¬ F32.Fin32 x) : ExecFloat.Binary.isNaN (mF nf c cs fn x) = true := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have h24 : (0x4b800000#32).toNat = 0x4b800000 := rfl
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; exact hx ((F32.fin_iff_word x).2 h)
  have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  have hlt' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 := by omega
  unfold mF
  rw [word_abs_toNat _ hw, hinf, h24]; simp only [hlt, hlt', ite_false]
  decide

private theorem mF_main (nf : Bool) (c : Binary32) (cs : List Binary32) (fn : PiFn) {x : Binary32}
    (hx : F32.Fin32 x) (hs : |F32.val x| < 2 ^ 24) :
    mF nf c cs fn x = pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (mPos nf c cs fn (ExecFloat.Binary.abs x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have h24 : (0x4b800000#32).toNat = 0x4b800000 := rfl
  have hlt := (word_h24 hx).2 hs
  unfold mF
  rw [word_abs_toNat _ hw, h24]
  simp only [hlt, ite_true]

private theorem mF_big (nf : Bool) (c : Binary32) (cs : List Binary32) (fn : PiFn) {x : Binary32}
    (hx : F32.Fin32 x) (hs : ¬ |F32.val x| < 2 ^ 24) :
    mF nf c cs fn x = pfBig fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have h24 : (0x4b800000#32).toNat = 0x4b800000 := rfl
  have hfw := (F32.fin_iff_word x).1 hx
  have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 := fun h => hs ((word_h24 hx).1 h)
  unfold mF
  rw [word_abs_toNat _ hw, hinf, h24]
  simp only [hfinlt, hlt, ite_true, ite_false]

section

variable {nf : Bool} {c : Binary32} {cs : List Binary32} {ε : ℝ}

private theorem pos_acc (hK : KOK nf c cs ε) {fn : PiFn} {p : ℤ} (hb : PBound ε fn p) {a : Binary32}
    (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a) (h24 : F32.val a < 2 ^ 24)
    (hns : ¬ pifSpecial fn (F32.val a)) :
    Acc32 (some p) (mPos nf c cs fn a) (pifR fn (F32.val a)) := by
  cases fn with
  | sin => exact pos_sin hK hb ha h0 h24 (fun n hn => hns ⟨n, hn⟩)
  | cos => exact pos_cos hK hb ha h0 h24 (fun n hn => hns ⟨n, hn⟩)
  | tan => exact pos_tan hK hb ha h0 h24 (fun n hn => hns ⟨n, hn⟩)

/-- **The accuracy off the special points.** -/
private theorem mF_acc (hK : KOK nf c cs ε) {fn : PiFn} {p : ℤ} (hb : PBound ε fn p)
    {x : Binary32} (hx : F32.Fin32 x) (hns : ¬ pifSpecial fn (F32.val x)) :
    Acc32 (some p) (mF nf c cs fn x) (pifR fn (F32.val x)) := by
  by_cases hs : |F32.val x| < 2 ^ 24
  · rw [mF_main nf c cs fn hx hs]
    obtain ⟨haf, -, hav, ha0, ha24⟩ := abs_facts hx hs
    set a := ExecFloat.Binary.abs x
    have hns' : ¬ pifSpecial fn (F32.val a) := hav ▸ pifSpecial_abs hns
    have hacc := pos_acc hK hb haf ha0 ha24 hns'
    by_cases hc : fn = .cos
    · subst hc
      have : pifR .cos (F32.val x) = pifR .cos (F32.val a) := by
        change Real.cos _ = Real.cos _
        rw [hav]; rcases abs_choice (F32.val x) with e | e <;> rw [e]
        rw [mul_neg, Real.cos_neg]
      rw [this]; exact hacc
    · rw [pfSign_eq hc]
      rcases sign_facts hx with ⟨hb', hax, -, -⟩ | ⟨hb', hax, -, -⟩
      · simp only [hb', ↓reduceIte]; rw [← hax]; exact hacc
      · have hb'' : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by omega
        simp only [hb'', ↓reduceIte]
        have : F32.val x = -F32.val a := by
          conv_lhs => rw [hax]
          exact F32.val_neg haf
        rw [this, pifR_neg hc]
        exact acc_neg hacc
  · rw [mF_big nf c cs fn hx hs]
    obtain ⟨m, hm⟩ := big_even hx hs
    cases fn with
    | sin => exact absurd ⟨2 * m, by rw [hm]; push_cast; ring⟩ hns
    | tan => exact absurd ⟨4 * m, by rw [hm]; push_cast; ring⟩ hns
    | cos => exact acc_one _ (by change Real.cos _ = 1; rw [hm]; exact cos_pi_even m)

/-- `a = |x|` at an integer `x = n`, as a natural number. -/
private theorem abs_nat {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n) :
    F32.val (ExecFloat.Binary.abs x) = (n.natAbs : ℝ) := by
  rw [abs_int hx hn]; push_cast; rw [Nat.cast_natAbs, Int.cast_abs]

/-- `a = |x|` at `x = n + 1/2`, as a natural number plus `1/2`. -/
private theorem abs_nat_half {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n + 1 / 2) :
    F32.val (ExecFloat.Binary.abs x) = ((if 0 ≤ n then n else -n - 1).toNat : ℝ) + 1 / 2 := by
  rw [abs_half hx hn]
  have : (0 : ℤ) ≤ if 0 ≤ n then n else -n - 1 := by split_ifs <;> omega
  rw [show ((if 0 ≤ n then n else -n - 1).toNat : ℝ) = ((if 0 ≤ n then n else -n - 1 : ℤ) : ℝ) by
    exact_mod_cast Int.toNat_of_nonneg this]

private theorem mF_sin_int (hsp : spOK nf c cs = true) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = n) :
    ExecFloat.Binary.toNatBits (mF nf c cs .sin x) = zeroOf32 x := by
  by_cases hs : |F32.val x| < 2 ^ 24
  · rw [mF_main nf c cs .sin hx hs]
    obtain ⟨haf, -, -, -, ha24⟩ := abs_facts hx hs
    rw [pfSign_word (by decide), pos_sin_int hsp haf (abs_nat hx hn) ha24, zeroOf32,
      Nat.zero_xor]
  · rw [mF_big nf c cs .sin hx hs]; exact pfBig_word (by decide) x

private theorem mF_cos_half (hsp : spOK nf c cs = true) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = n + 1 / 2) :
    ExecFloat.Binary.toNatBits (mF nf c cs .cos x) = 0 := by
  have hs := half_small hx hn
  rw [mF_main nf c cs .cos hx hs]
  obtain ⟨haf, -, -, -, -⟩ := abs_facts hx hs
  exact pos_cos_half hsp haf (abs_nat_half hx hn)

private theorem mF_tan_int (hsp : spOK nf c cs = true) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = n) :
    ExecFloat.Binary.toNatBits (mF nf c cs .tan x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31 := by
  have hs01 : ExecFloat.Binary.toNatBits x / 2 ^ 31 < 2 := by have := F32.bits32_lt x; omega
  by_cases hs : |F32.val x| < 2 ^ 24
  · rw [mF_main nf c cs .tan hx hs]
    obtain ⟨haf, -, -, -, ha24⟩ := abs_facts hx hs
    rw [pfSign_word (by decide), pos_tan_int hsp haf (abs_nat hx hn) ha24,
      xor_sign _ _ (Nat.mod_lt _ (by norm_num)) hs01]
    omega
  · rw [mF_big nf c cs .tan hx hs, pfBig_word (by decide) x, zeroOf32]
    obtain ⟨m, hm⟩ := big_even hx hs
    have hnm : n = 2 * m := by
      have : ((n : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    have : n.natAbs % 2 = 0 := by omega
    omega

private theorem mF_tan_half (hsp : spOK nf c cs = true) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = n + 1 / 2) :
    ExecFloat.Binary.toNatBits (mF nf c cs .tan x) = 0x7f800000 + n.natAbs % 2 * 2 ^ 31 := by
  have hs := half_small hx hn
  rw [mF_main nf c cs .tan hx hs]
  obtain ⟨haf, -, -, -, -⟩ := abs_facts hx hs
  rw [pfSign_word (by decide), pos_tan_half hsp haf (abs_nat_half hx hn)]
  set k : ℤ := if 0 ≤ n then n else -n - 1 with hk
  have hk2 : k.toNat % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rcases sign_facts hx with ⟨-, -, s, hv⟩ | ⟨-, -, s, hv⟩ <;> rw [s]
  · have : (-1 : ℝ) < n := by rw [hn] at hv; linarith
    have : (-1 : ℤ) < n := by exact_mod_cast this
    have hkn : k = n := by rw [hk]; simp only [show 0 ≤ n by omega, ↓reduceIte]
    rw [zero_mul, Nat.xor_zero]
    omega
  · have : (n : ℝ) < 0 := by rw [hn] at hv; linarith
    have : n < 0 := by exact_mod_cast this
    have hkn : k = -n - 1 := by rw [hk]; simp only [show ¬ 0 ≤ n by omega, ↓reduceIte]
    rw [xor_inf _ 1 hk2 (by norm_num)]
    omega

/-- **The promise** (`PiSpec32`) of `mFn`, from the kernel's accuracy and the special words. -/
theorem mFn_spec {nf : Bool} {c : Nat} {cs : List Nat} {ε : ℝ}
    (hK : KOK nf (ExecFloat.Binary.ofNatBits c) (cs.map ExecFloat.Binary.ofNatBits) ε)
    (hsp : spOK nf (ExecFloat.Binary.ofNatBits c) (cs.map ExecFloat.Binary.ofNatBits) = true)
    {fn : PiFn} {p : ℤ} (hb : PBound ε fn p) (name : String) :
    PiSpec32 fn (mFn nf c cs fn name).run (some p) := by
  have hrun := mFn_run nf c cs fn name
  have hnan : ∀ x : Binary32, ¬ F32.Fin32 x →
      ExecFloat.Binary.isNaN ((mFn nf c cs fn name).run x) = true := fun x hx => by
    rw [hrun]; exact mF_nan _ _ _ fn hx
  cases fn with
  | sin =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact mF_acc hK hb hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact mF_sin_int hsp hx hn
  | cos =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact mF_acc hK hb hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact mF_cos_half hsp hx hn
  | tan =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact mF_acc hK hb hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact mF_tan_int hsp hx hn
    · rw [hrun]; exact mF_tan_half hsp hx hn

end

end Mathri.Pi.Mod1
