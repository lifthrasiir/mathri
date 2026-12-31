/-
The certified binary32 `pow`, `powr` and `pown` within `2^p` ulp with the clamped kernel of
`Mathri.Pow.F32.ClampRed` in front of a whole certified program, called cold: `powfPNc`, `powrfPNc`, `pownfPNc`,
with FMA or without (`nf`), with the promises of `powfPN`, `powrfPN` and `pownfPN` (`Mathri.Pow.F32.FastFns`).

The gates let in `y = 0`, `x = 1` and negative `x`, so the special values do not carry over by `PowEnds.patch`
alone: where the fast path runs on such an argument, it gives the value Annex F asks for.
-/
module

public import Mathri.Pow.F32.ClampRed
public import Mathri.Pow.F32.FastFns
public import Mathri.Pow.F32.Fn
public import Mathri.Pow.F64.SelSign
import Mathri.F32.Neg
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Negation
import Mathri.Pow.F32.FastEndsSpec
import Mathri.Pow.F32.Shell
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.EFT
import Mathri.F32.EndsX
import Mathri.F64.Cvt
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Pow.F64.CR.SpecN
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow

variable {B : Type} {nan fin : B → Bool} {v : B → ℝ} {bits : B → ℕ} {ofW : ℕ → B} {K : PWords}

/-- The special values of `pow` carry over to a program that differs only on finite `x ≠ 0` and `y`, with an
integer `y` for `x < 0`, and gives `1` there for `y = 0` and `x = 1`. -/
theorem PowEnds.patchExact {f f' : B → B → B} (h : PowEnds nan fin v bits ofW K f)
    (hn : ∀ x, nan x = true → fin x = false) (h1 : bits (ofW K.one) = K.one)
    (H : ∀ x y, f' x y = f x y ∨ (fin x = true ∧ v x ≠ 0 ∧ fin y = true ∧ (v x < 0 → IsInt (v y)) ∧
      (v y = 0 ∨ bits x = K.one → f' x y = ofW K.one))) :
    PowEnds nan fin v bits ofW K f' := by
  dsimp only [PowEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  have nf : ∀ {x}, nan x = true → fin x = true → False := fun a b => by rw [hn _ a] at b; cases b
  have ff : ∀ {x}, fin x = false → fin x = true → False := fun a b => by rw [a] at b; cases b
  refine ⟨fun x y hy => ?_, fun y => ?_, fun x y hxy hy hx => ?_, fun x y hx hny hy => ?_,
    fun x y hy hfx hx0 => ?_, fun x y hx hny hy => ?_, fun x y hfx hx hfy hy => ?_⟩
  · rcases H x y with e | r
    · rw [e]; exact g1 x y hy
    · exact r.2.2.2.2 (.inl hy.2)
  · rcases H (ofW K.one) y with e | r
    · rw [e]; exact g2 y
    · exact r.2.2.2.2 (.inr h1)
  · rcases H x y with e | r
    · rw [e]; exact g3 x y hxy hy hx
    · exact (hxy.elim (nf · r.1) (nf · r.2.2.1)).elim
  · rcases H x y with e | r
    · rw [e]; exact g4 x y hx hny hy
    · exact absurd hx.2 r.2.1
  · rcases H x y with e | r
    · rw [e]; exact g5 x y hy hfx hx0
    · exact (ff hy.1 r.2.2.1).elim
  · rcases H x y with e | r
    · rw [e]; exact g6 x y hx hny hy
    · exact (ff hx.1 r.1).elim
  · rcases H x y with e | r
    · rw [e]; exact g7 x y hfx hx hfy hy
    · exact absurd (r.2.2.2.1 hx) hy

/-- As `PowEnds.patchExact`, for `powr`: on finite `x > 0` and `y`. -/
theorem PowrEnds.patchExact {f f' : B → B → B} (h : PowrEnds nan fin v bits ofW K f)
    (hn : ∀ x, nan x = true → fin x = false) (h1 : bits (ofW K.one) = K.one)
    (H : ∀ x y, f' x y = f x y ∨ (fin x = true ∧ 0 < v x ∧ fin y = true ∧
      (v y = 0 ∨ bits x = K.one → f' x y = ofW K.one))) :
    PowrEnds nan fin v bits ofW K f' := by
  dsimp only [PowrEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h
  have nf : ∀ {x}, nan x = true → fin x = true → False := fun a b => by rw [hn _ a] at b; cases b
  have ff : ∀ {x}, fin x = false → fin x = true → False := fun a b => by rw [a] at b; cases b
  refine ⟨fun x y hxy => ?_, fun x y hny hx => ?_, fun x y hx hy => ?_, fun x y hfx hx hy => ?_,
    fun x y hx hny hy => ?_, fun x y hx hs hny hy => ?_, fun y hy => ?_, fun y hfy => ?_,
    fun x y hy hfx hx hx1 => ?_⟩
  · rcases H x y with e | r
    · rw [e]; exact g1 x y hxy
    · exact (hxy.elim (nf · r.1) (nf · r.2.2.1)).elim
  · rcases H x y with e | r
    · rw [e]; exact g2 x y hny hx
    · exact (hx.elim (fun h => lt_asymm r.2.1 h.2) (fun h => ff h.1.1 r.1)).elim
  · rcases H x y with e | r
    · rw [e]; exact g3 x y hx hy
    · exact (hx.elim (fun h => r.2.1.ne' h.2) (fun h => ff h.1.1 r.1)).elim
  · rcases H x y with e | r
    · rw [e]; exact g4 x y hfx hx hy
    · exact r.2.2.2 (.inl hy.2)
  · rcases H x y with e | r
    · rw [e]; exact g5 x y hx hny hy
    · exact absurd hx.2 r.2.1.ne'
  · rcases H x y with e | r
    · rw [e]; exact g6 x y hx hs hny hy
    · exact (ff hx.1 r.1).elim
  · rcases H (ofW K.one) y with e | r
    · rw [e]; exact g7 y hy
    · exact (ff hy.1 r.2.2.1).elim
  · rcases H (ofW K.one) y with e | r
    · rw [e]; exact g8 y hfy
    · exact r.2.2.2 (.inr h1)
  · rcases H x y with e | r
    · rw [e]; exact g9 x y hy hfx hx hx1
    · exact (ff hy.1 r.2.2.1).elim

/-- As `PowEnds.patchExact`, for `pown`: on finite `x ≠ 0`, with `1` for `n = 0`. -/
theorem PownEnds.patchExact {f f' : B → BitVec 64 → B} (h : PownEnds nan fin v bits ofW K f)
    (hn : ∀ x, nan x = true → fin x = false)
    (H : ∀ x n, f' x n = f x n ∨ (fin x = true ∧ v x ≠ 0 ∧ (n = 0 → f' x n = ofW K.one))) :
    PownEnds nan fin v bits ofW K f' := by
  dsimp only [PownEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4⟩ := h
  refine ⟨fun x => ?_, fun x n ha hn0 => ?_, fun x n hx hn0 => ?_, fun x n hx hn0 => ?_⟩
  · rcases H x 0 with e | r
    · rw [e]; exact g1 x
    · exact r.2.2 rfl
  · rcases H x n with e | r
    · rw [e]; exact g2 x n ha hn0
    · rw [hn x ha] at r; exact absurd r.1 (by decide)
  · rcases H x n with e | r
    · rw [e]; exact g3 x n hx hn0
    · exact absurd hx.2 r.2.1
  · rcases H x n with e | r
    · rw [e]; exact g4 x n hx hn0
    · rw [hx.1] at r; exact absurd r.1 (by decide)

end Mathri.Pow

namespace Mathri.Pow.F32.Clamp

open Mathri.IR Mathri.Pow Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F32.Fast
open Mathri.F32 (wordOf)
open Mathri.Log2 (l64TabOK)
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64 (argNames ma maIR maIR_eval)
open Mathri.Pow.F64.Lite (Poly)
open Mathri.Pow.F64.Sel (xorV IsSign xorV_zero xorV_neg ma_xor)

/-! ## The programs -/

/-- `k` where `g` holds, else `slow`, cold. -/
def frontc {α β : Ty} (g : Exp [α, β] .bool) (k : Exp [α, β] β) (name : String) (slow : Exp [α, β] β) :
    Exp [α, β] β :=
  .note (.rem "Fast path on the common arguments: every one of them takes the same operations, overflow") <|
  .note (.rem "and underflow included. The others go to the full function.") <|
  .ite g k (.call (ps := [β, α]) (params := argNames α) name .cold slow (.tcons (v# 1) (.tcons (v# 0) .tnil)))

theorem frontc_eval {α β : Ty} {pool : Nat → Binary32} (g k slow : _) (name : String) (ρ : Env [α, β]) :
    (frontc (β := β) g k name slow).evalP pool ρ = if g.evalP pool ρ = true then k.evalP pool ρ
      else slow.evalP pool ρ := by
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  rfl

/-- The reduction and the clamped kernel. -/
def kern {α : Ty} (R : FRed α) (E : List (BitVec 64)) (S : Poly) (nf : Bool) : Exp [α, .f32] .f32 :=
  .unpack (names := ["y", "w", "kt"]) R.red (cKIR nf S E)

theorem kern_eval {α : Ty} (R : FRed α) (E : List (BitVec 64)) (S : Poly) (nf : Bool) (x : Binary32)
    (a : α.denote) {y w kt : Binary64} (h : R.red.evalP P0 (.cons a (.cons x .nil)) = (y, w, kt, ())) :
    (kern R E S nf).evalP P0 (.cons a (.cons x .nil)) = cVal nf S E y w kt := by
  unfold kern
  simp only [Exp.evalP, h, Env.pushT, List.reverseAux]
  exact cKIR_eval nf S E y w kt _

/-- `powrf`: the reduction of `powfRed` behind the gate of `powrf`. -/
def powrfRedC (T : List (BitVec 64)) (nf : Bool) : FRed .f32 := ⟨powrfGc, (powfRed T nf).red⟩

/-! ## The sign -/

theorem ulp32_neg (v : ℝ) : F32.ulp (-v) = F32.ulp v := by
  unfold F32.ulp Model.ulpAt
  rw [← FloatLib.Floats.Formats.Flocq.ulp_abs, abs_neg, FloatLib.Floats.Formats.Flocq.ulp_abs]

private theorem close_neg {z : Binary32} {r : ℝ} {p : ℤ} (hr : 0 < r) (h : Close32 z r p) :
    Close32 (-z) (-r) p := by
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · refine .inl ⟨F32.neg_fin hf, ?_⟩
    rw [F32.val_neg hf, ulp32_neg, show -F32.val z - -r = -(F32.val z - r) by ring, abs_neg]
    exact hb
  · refine .inr ⟨?_, by rw [abs_neg, ulp32_neg]; exact hb⟩
    rw [hi]
    unfold infOf32
    rw [ite_eq_right (not_lt.2 hr.le), ite_eq_left (by linarith only [hr])]
    rw [← F32.ofNatBits_xor_sign]
    congr 1

/-- The sign bit of `x^n` in the binary32 word. -/
theorem sign_word {x : Binary32} (fx : F32.Fin32 x) (x0 : F32.val x ≠ 0) (n : BitVec 64) :
    wordOf x &&& (n.setWidth 32 <<< 31) =
      if F32.val x < 0 ∧ n.toInt % 2 = 1 then 0x80000000#32 else 0#32 := by
  have hw := F32.bits32_lt x
  have neg : F32.val x < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
    constructor
    · exact neg_word fx
    · intro h
      exact lt_of_le_of_ne ((F32.val_word_sign x fx).2.1 h) x0
  have odd : n.toInt % 2 = 1 ↔ n.toNat % 2 = 1 := by
    rw [BitVec.toInt_eq_toNat_cond]
    have := n.isLt
    split_ifs <;> omega
  have e1 : n.setWidth 32 <<< 31 = if n.toNat % 2 = 1 then 0x80000000#32 else 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    split_ifs with h
    · rw [show (0x80000000#32).toNat = 2147483648 from rfl]; omega
    · rw [show (0#32).toNat = 0 from rfl]; omega
  have e2 : wordOf x &&& 0x80000000#32 = if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then 0x80000000#32
      else 0#32 := by
    apply BitVec.eq_of_toNat_eq
    have ex : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
      unfold wordOf; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    rw [BitVec.toNat_and, ex, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow,
      Nat.testBit_eq_decide_div_mod_eq]
    split_ifs with h
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 31 % 2 = 1 by omega, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
      rfl
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 31 % 2 = 0 by omega]
      rfl
  rw [e1]
  by_cases h : n.toNat % 2 = 1
  · rw [ite_eq_left h, e2]
    by_cases g : F32.val x < 0
    · rw [ite_eq_left (neg.1 g), ite_eq_left ⟨g, odd.2 h⟩]
    · rw [ite_eq_right (mt neg.2 g), ite_eq_right (fun c => g c.1)]
  · rw [ite_eq_right h, BitVec.and_zero, ite_eq_right (fun c => h (odd.1 c.2))]

theorem flip_word (z : Binary32) (c : Prop) [Decidable c] :
    ofW32 ((if c then 0x80000000#32 else 0#32) ^^^ wordOf z) = if c then -z else z := by
  split_ifs
  · rw [BitVec.xor_comm]; exact F32.ofNatBits_xor_sign z
  · rw [BitVec.zero_xor]
    change ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)).toNat = z
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt z)]
    exact ExecFloat.Binary.ofNatBits_toNatBits z

/-! ## `pownf`: the sign in `T` -/

/-- The sign of `x^n` as the sign word of a binary64. -/
def sgP (x : Binary32) (n : BitVec 64) : BitVec 64 := (wordOf x &&& (n.setWidth 32 <<< 31)).setWidth 64 <<< 32

/-- `fkEP` with the sign word `sg` xored into `T`. -/
def fkES (P : Binary64 → Binary64) (E : List (BitVec 64)) (sg : BitVec 64) (t : Binary64) (nf : Bool) : Binary64 :=
  let v := t + d64 wS
  let r := t - (v - d64 wS)
  let n := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)
  let Tn : Binary64 := ExecFloat.Binary.ofNatBits
    (((n <<< 45) + E.getD (((n &&& 127#64).setWidth 32).toNat % E.length) 0) ^^^ sg).toNat
  ma nf Tn (r * P r) Tn

/-- `Mathri.Pow.F32.Fast.expIR` in `pownf`, `T` taking the sign of `x^n`, on
`[n', v, tc, th, t, w2, kt, w, y, n, x]`. -/
def expSIR (nf : Bool) (S : Poly) (E : List (BitVec 64)) {τ : Ty}
    (f : Exp [.f64, .f64, .u64, .f64, .u64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .f32] τ) :
    Exp [.u64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .f32] τ :=
  -- r: [n', v, tc, …]; sg: [r, n', …, n, x]; T: [sg, r, n', v, tc, …]; E: [T, sg, r, n', v, tc, …]
  .note (.rem "E = 2^t = T*(1 + r*P(r)): T from the table, r the rest of t") <|
  .let_ "r" (.sub64 (v# 2) (.sub64 (v# 1) (.f64 wS)))
  (.note (.rem "x^n has the sign of x for an odd n: bit 0 of n, moved to the sign bit of T, so E has it") <|
   .let_ "sg" (.shl (.zext (.and (.bits (v# 11)) (.shl (.trunc (v# 10)) 31))) 32)
  (.let_ "T" (.ofBits64 (.xor (.iadd (.shl (v# 2) 45) (.table "" E (.trunc (.and (v# 2) (.word 127#64))))) (v# 0)))
  (.let_ "E" (maIR nf (v# 0) (.mul64 (v# 2) (S.PIR (v# 2))) (v# 0)) f)))

/-- `cKIR` for `pownf`. -/
def cKSIR (nf : Bool) (S : Poly) (E : List (BitVec 64)) : Exp [.f64, .f64, .f64, .u64, .f32] .f32 :=
  -- w2: [kt, w, y, n, x]; t: [w2, kt, w, y, …]
  .note (.rem "t = y*(kt + log2(1 + w)) = y*log2|x|") <|
  .let_ "w2" (.mul64 (v# 1) (v# 1))
  (.let_ "t" (.mul64 (v# 3) (maIR nf (v# 0) (S.QIR (v# 2) (v# 0))
    (maIR nf (v# 2) (.f64 Mathri.Pow.F64.Fs.wC1h) (v# 1))))
  -- th: [t, …]; tc: [th, t, …]; v: [tc, th, t, …]; n': [v, tc, …]
  (.note (.rem "tc: t clamped to [-155, 155], beyond which the rounding to binary32 gives inf or 0 all") <|
   .note (.rem "the same; so the exponential runs on every argument. v holds tc rounded to a multiple of 2^-7") <|
  .let_ "th" (.ite (.lt64 (v# 0) (.f64 wP155)) (v# 0) (.f64 wP155))
  (.let_ "tc" (.ite (.lt64 (v# 0) (.f64 wM155)) (.f64 wM155) (v# 0))
  (.let_ "v" (.add64 (v# 0) (.f64 wS))
  (.let_ "n" (.bits64 (v# 0))
  (expSIR nf S E (.rnd (v# 0))))))))

theorem cKSIR_eval (nf : Bool) (S : Poly) (E : List (BitVec 64)) (y w kt : Binary64) (n : BitVec 64) (x : Binary32) :
    (cKSIR nf S E).evalP P0 (.cons kt (.cons w (.cons y (.cons n (.cons x .nil))))) =
      rndF (fkES S.P E (sgP x n) (clampT (y * kL nf S w kt)) nf) := by
  unfold cKSIR expSIR
  simp only [Exp.evalP, Env.get, S.evQ, S.evP, maIR_eval]
  rfl

/-- The sign bit does not reach the bits that the rounding test reads. -/
theorem fkFlagC_neg (e : Binary64) : fkFlagC (-e) = fkFlagC e := by
  have key : ∀ w : BitVec 64, ((w ^^^ 0x8000000000000000#64) + 0x10008000#64) &&& 0x1fffffff#64 =
      (w + 0x10008000#64) &&& 0x1fffffff#64 := by
    intro w
    have low : ∀ a : BitVec 64, a &&& 0x1fffffff#64 = (a.setWidth 29).setWidth 64 := by
      intro a
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (0x1fffffff#64).toNat = 2 ^ 29 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      omega
    refine (low _).trans ((congrArg (BitVec.setWidth 64) ?_).trans (low _).symm)
    rw [BitVec.setWidth_add _ _ (by norm_num), BitVec.setWidth_add _ _ (by norm_num),
      BitVec.setWidth_xor, show (0x8000000000000000#64).setWidth 29 = 0#29 by decide, BitVec.xor_zero]
  have b : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-e)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) ^^^ 0x8000000000000000#64 := by
    rw [← sp64_xor_neg, toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold fkFlagC
  rw [b, key]

/-- **The signed exponential** is the unsigned one with the sign of `x^n`: round-to-nearest is odd. -/
theorem fkES_spec {T : List (BitVec 64)} (hT : p0TabOK T = true) (nf : Bool) {S : Poly} {κ ε : ℝ}
    (hS : TierOK S κ ε) (hε : ε ≤ 1 / 2 ^ 17) {x : Binary32} (fx : F32.Fin32 x) (x0 : F32.val x ≠ 0)
    (n : BitVec 64) {t : Binary64} (ft : Fin64 t) :
    rndF (fkES S.P (fkExp T) (sgP x n) (clampT t) nf) =
        ofW32 ((wordOf x &&& (n.setWidth 32 <<< 31)) ^^^ wordOf (rndF (fkEP S.P (fkExp T) (clampT t) nf))) ∧
      fkFlagC (fkES S.P (fkExp T) (sgP x n) (clampT t) nf) = fkFlagC (fkEP S.P (fkExp T) (clampT t) nf) := by
  obtain ⟨fc, c1, c2, -⟩ := clampT_spec ft
  obtain ⟨fe, e0, -, -⟩ := far_exp hT nf hS hε fc c1 c2
  have hs : IsSign (sgP x n) := by
    unfold sgP IsSign
    rw [sign_word fx x0]
    split_ifs
    exacts [.inr (by decide), .inl (by decide)]
  have E : fkES S.P (fkExp T) (sgP x n) (clampT t) nf = xorV (sgP x n) (fkEP S.P (fkExp T) (clampT t) nf) := by
    have w : ∀ a : BitVec 64, (ExecFloat.Binary.ofNatBits (a ^^^ sgP x n).toNat : Binary64) =
        xorV (sgP x n) (ExecFloat.Binary.ofNatBits a.toNat) := by
      intro a
      unfold xorV
      rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.xor_comm]
    unfold fkES
    simp only
    rw [w]
    exact ma_xor nf hs fe e0.ne'
  rw [E, sign_word fx x0, flip_word]
  unfold sgP
  rw [sign_word fx x0]
  split_ifs
  · rw [show (0x80000000#32).setWidth 64 <<< 32 = 0x8000000000000000#64 by decide, xorV_neg]
    exact ⟨F32.rndF_neg fe, fkFlagC_neg _⟩
  · rw [show (0#32).setWidth 64 <<< 32 = 0#64 by decide, xorV_zero]
    exact ⟨rfl, rfl⟩

/-- The reduction and the kernel of `pownf`. -/
def kernS (R : FRed .u64) (E : List (BitVec 64)) (S : Poly) (nf : Bool) : Exp [.u64, .f32] .f32 :=
  .unpack (names := ["y", "w", "kt"]) R.red (cKSIR nf S E)

theorem kernS_eval (R : FRed .u64) (E : List (BitVec 64)) (S : Poly) (nf : Bool) (x : Binary32)
    (n : BitVec 64) {y w kt : Binary64} (h : R.red.evalP P0 (.cons n (.cons x .nil)) = (y, w, kt, ())) :
    (kernS R E S nf).evalP P0 (.cons n (.cons x .nil)) =
      rndF (fkES S.P E (sgP x n) (clampT (y * kL nf S w kt)) nf) := by
  unfold kernS
  simp only [Exp.evalP, h, Env.pushT, List.reverseAux]
  exact cKSIR_eval nf S E y w kt n x

/-! ## The values of the fast paths -/

private theorem one32 : F32.Fin32 (ExecFloat.Binary.ofNatBits pw32.one : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits pw32.one : Binary32) = 1 := by
  have := of_toRat32' (v := ExecFloat.Binary.ofNatBits pw32.one) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem abs_one_of_bits {x : Binary32} (h : ExecFloat.Binary.toNatBits x = pw32.one) :
    F32.val (ExecFloat.Binary.abs x) = 1 := by
  have e : x = ExecFloat.Binary.ofNatBits pw32.one := by
    rw [← h]; exact (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  have f : F32.Fin32 x := e ▸ one32.1
  rw [F32.val_abs f, e, one32.2, abs_one]

theorem tiny_le {y : Binary32} (fy : F32.Fin32 y) (y0 : F32.val y ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val y| := by
  obtain ⟨m, e, h, -, he⟩ := F32.onGrid_val fy
  have m0 : m ≠ 0 := fun g => y0 (by rw [h, g, Int.cast_zero, zero_mul])
  have m1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs m0
  rw [h, abs_mul, abs_of_pos (F32.two_zpow_pos e)]
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left (F32.two_zpow_pos e).le m1)

variable {R Lh Ll E : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) (hE : p0TabOK E = true)
variable {S : Poly} {p : ℤ} (hS : TierPN S p)

include hL hE hS in
/-- `cVal` on `y`, a finite binary32, and the logarithm of a positive normal `x`. -/
private theorem val_y (nf : Bool) {x y : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) (fy : F32.Fin32 y) :
    Close32 (cVal nf S (fkExp E) (extF y) (fkW nf (fkTab R Lh Ll) x) (fkIn (fkTab R Lh Ll) x).2)
        (powR (F32.val x) (F32.val y)) p ∧
      (F32.val y = 0 ∨ F32.val x = 1 →
        cVal nf S (fkExp E) (extF y) (fkW nf (fkTab R Lh Ll) x) (fkIn (fkTab R Lh Ll) x).2 =
          ExecFloat.Binary.ofNatBits pw32.one) := by
  obtain ⟨fe, ve⟩ := ext_spec fy
  obtain ⟨-, px, -⟩ := word_pos h1 h2
  have y0 : val (extF y) = 0 ∨ 1 / 2 ^ 150 ≤ |val (extF y)| := by
    rw [ve]
    by_cases h : F32.val y = 0
    · exact .inl h
    · exact .inr (le_trans (by norm_num) (tiny_le fy h))
  have := cVal_spec hL hE nf hS h1 h2 fe y0 (by rw [ve]; exact abs_le_128 fy)
    (X := F32.val y * Real.logb 2 (F32.val x)) (by rw [ve, sub_self, abs_zero]; positivity)
  rw [two_X px] at this
  exact ⟨this.1, fun h => this.2 (h.imp_left (ve.trans ·))⟩

include hL hE hS in
/-- What the fast path of `powf` gives. -/
private theorem powf_val (nf : Bool) {x y : Binary32} (h : powfGc.evalP P0 (.cons y (.cons x .nil)) = true) :
    let z := (kern (powfRedA (fkTab R Lh Ll) nf) (fkExp E) S nf).evalP P0 (.cons y (.cons x .nil))
    Close32 z (powR (F32.val x) (F32.val y)) p ∧
      (F32.val y = 0 ∨ ExecFloat.Binary.toNatBits x = pw32.one → z = ExecFloat.Binary.ofNatBits pw32.one) := by
  obtain ⟨fx, x0, h1, h2, fy, ev⟩ := powfGc_dom h
  intro z
  have ez : z = _ := kern_eval (powfRedA (fkTab R Lh Ll) nf) (fkExp E) S nf x y (powfRedA_eval _ nf x y)
  obtain ⟨c, o⟩ := val_y hL hE hS nf h1 h2 fy
  rw [ez]
  have P : powR (F32.val (ExecFloat.Binary.abs x)) (F32.val y) = powR (F32.val x) (F32.val y) := by
    rw [F32.val_abs fx]
    rcases lt_or_gt_of_ne x0 with g | g
    · obtain ⟨m, hm⟩ := ev g
      have e : F32.val y = ((2 * m : ℤ) : ℝ) := by rw [hm]; push_cast; ring
      rw [e, powR_int, powR_int, (even_two_mul m).zpow_abs]
    · rw [abs_of_pos g]
  rw [P] at c
  exact ⟨c, fun h => o (h.imp_right abs_one_of_bits)⟩

include hL hE hS in
/-- What the fast path of `powrf` gives. -/
private theorem powrf_val (nf : Bool) {x y : Binary32} (h : powrfGc.evalP P0 (.cons y (.cons x .nil)) = true) :
    let z := (kern (powrfRedC (fkTab R Lh Ll) nf) (fkExp E) S nf).evalP P0 (.cons y (.cons x .nil))
    (F32.Fin32 x ∧ 0 < F32.val x ∧ F32.Fin32 y) ∧ Close32 z (powR (F32.val x) (F32.val y)) p ∧
      (F32.val y = 0 ∨ ExecFloat.Binary.toNatBits x = pw32.one → z = ExecFloat.Binary.ofNatBits pw32.one) := by
  obtain ⟨h1, h2, fy⟩ := powrfGc_dom h
  obtain ⟨fx, px, -⟩ := word_pos h1 h2
  intro z
  have er : (powrfRedC (fkTab R Lh Ll) nf).red.evalP P0 (.cons y (.cons x .nil)) =
      (extF y, fkW nf (fkTab R Lh Ll) x, (fkIn (fkTab R Lh Ll) x).2, ()) := by
    unfold powrfRedC powfRed
    simp only [Exp.evalP, Env.get]
    rw [fkInIR_eval nf (fkTab R Lh Ll) x _ (f := fun w kt => (extF y, w, kt, ())) (fun _ _ _ _ _ => rfl)]
  have ez : z = _ := kern_eval (powrfRedC (fkTab R Lh Ll) nf) (fkExp E) S nf x y er
  obtain ⟨c, o⟩ := val_y hL hE hS nf h1 h2 fy
  rw [ez]
  refine ⟨⟨fx, px, fy⟩, c, fun h => o (h.imp_right fun g => ?_)⟩
  have := abs_one_of_bits g
  rwa [F32.val_abs fx, abs_of_pos px] at this

include hL hE hS in
/-- What the fast path of `pownf` gives. -/
private theorem pownf_val (nf : Bool) {x : Binary32} {n : BitVec 64}
    (h : pownfGc.evalP P0 (.cons n (.cons x .nil)) = true) :
    let z := (kernS (pownfRedA (fkTab R Lh Ll) nf) (fkExp E) S nf).evalP P0 (.cons n (.cons x .nil))
    Close32 z (F32.val x ^ n.toInt) p ∧ (n = 0 → z = ExecFloat.Binary.ofNatBits pw32.one) := by
  obtain ⟨fx, x0, h1, h2⟩ := pownfGc_dom h
  intro z
  have ez : z = _ := kernS_eval (pownfRedA (fkTab R Lh Ll) nf) (fkExp E) S nf x n (pownfRedA_eval _ nf x n)
  obtain ⟨-, px, -⟩ := word_pos h1 h2
  have va : F32.val (ExecFloat.Binary.abs x) = |F32.val x| := F32.val_abs fx
  have fy : Fin64 (cvt64F n) ∧ (val (cvt64F n) = 0 ∨ 1 / 2 ^ 150 ≤ |val (cvt64F n)|) ∧
      |val (cvt64F n)| ≤ 2 ^ (128 : ℤ) ∧ (n = 0 → val (cvt64F n) = 0) ∧
      ∀ L : ℝ, |n.toInt * L - val (cvt64F n) * L| ≤ 1 / 2 ^ 51 * |val (cvt64F n) * L| := by
    by_cases h0 : n = 0#64
    · obtain ⟨f, v⟩ := cvt64_small (n := n) (by rw [h0]; decide)
      have v0 : val (cvt64F n) = 0 := by rw [v, h0]; norm_num
      refine ⟨f, .inl v0, by rw [v0, abs_zero]; positivity, fun _ => v0, fun L => ?_⟩
      rw [v0, h0, show (0#64).toInt = 0 from rfl]; simp
    · obtain ⟨f, ey, y1, y2⟩ := cvt64_near h0
      exact ⟨f, .inr (le_trans (by norm_num) y1), y2.trans (by norm_num), fun c => absurd c h0,
        fun L => cvt_mul' ey L⟩
  obtain ⟨f, y0, yb, yz, ym⟩ := fy
  obtain ⟨κ, ε, ρ, hS', k1, k2, -, k4, -⟩ := id hS
  have ft := tK_fin hL nf hS' k1 k2 h1 h2 f y0 yb
    (X := n.toInt * Real.logb 2 (F32.val (ExecFloat.Binary.abs x))) (ym _)
  have fl := (fkES_spec hE nf hS' k4 fx x0 n ft).1
  -- the kernel on `n` as a binary64
  have main : Close32 (cVal nf S (fkExp E) (cvt64F n) (fkW nf (fkTab R Lh Ll) (ExecFloat.Binary.abs x))
        (fkIn (fkTab R Lh Ll) (ExecFloat.Binary.abs x)).2) (|F32.val x| ^ n.toInt) p ∧
      (n = 0 → cVal nf S (fkExp E) (cvt64F n) (fkW nf (fkTab R Lh Ll) (ExecFloat.Binary.abs x))
        (fkIn (fkTab R Lh Ll) (ExecFloat.Binary.abs x)).2 = ExecFloat.Binary.ofNatBits pw32.one) := by
    have := cVal_spec hL hE nf hS h1 h2 f y0 yb (X := n.toInt * Real.logb 2 (F32.val (ExecFloat.Binary.abs x)))
      (ym _)
    rw [two_X px, powR_int, va] at this
    exact ⟨this.1, fun c => this.2 (.inl (yz c))⟩
  have pos : (0 : ℝ) < |F32.val x| ^ n.toInt := zpow_pos (abs_pos.2 x0) _
  rw [ez, fl]
  unfold cVal at main
  rw [sign_word fx x0, flip_word]
  split_ifs with c
  · obtain ⟨g, o⟩ := c
    have ho : Odd n.toInt := Int.odd_iff.2 o
    refine ⟨?_, fun e => ?_⟩
    · have e : F32.val x ^ n.toInt = -(|F32.val x| ^ n.toInt) := by
        rw [abs_of_neg g, ho.neg_zpow, neg_neg]
      rw [e]; exact close_neg pos main.1
    · rw [e] at o; exact absurd o (by decide)
  · refine ⟨?_, main.2⟩
    have e : F32.val x ^ n.toInt = |F32.val x| ^ n.toInt := by
      rcases lt_or_gt_of_ne x0 with g | g
      · have he : Even n.toInt := Int.even_iff.2 (by
          have : ¬ n.toInt % 2 = 1 := fun o => c ⟨g, o⟩
          omega)
        rw [he.zpow_abs]
      · rw [abs_of_pos g]
    rw [e]; exact main.1

/-! ## The certified functions -/

variable (name slowName thm : String)

def powfPNc (C : CertifiedPowf) (hC : C.p ≤ p) (nf : Bool := false) : CertifiedPowf where
  fn := ⟨name, frontc powfGc (kern (powfRedA (fkTab R Lh Ll) nf) (fkExp E) S nf) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2.run ⟨name, frontc powfGc (kern (powfRedA (fkTab R Lh Ll) nf) (fkExp E) S nf) slowName
        C.fn.body⟩ x y = _ := fun x y => frontc_eval powfGc _ C.fn.body slowName _
    refine ⟨fun x y hd => ?_, PowEnds.patchExact C.sound.2 nan_fin32 one_bits fun x y => ?_⟩
    · rw [e]; split_ifs with h
      · exact (powf_val hL hE hS nf h).1
      · exact close_le (C.sound.1 x y hd) hC
    · rw [e]; split_ifs with h
      · obtain ⟨fx, x0, -, -, fy, ev⟩ := powfGc_dom h
        refine .inr ⟨fx, x0, fy, fun g => ?_, (powf_val hL hE hS nf h).2⟩
        obtain ⟨m, hm⟩ := ev g
        exact ⟨2 * m, by rw [hm]; push_cast; ring⟩
      · exact .inl rfl

def powrfPNc (C : CertifiedPowrf) (hC : C.p ≤ p) (nf : Bool := false) : CertifiedPowrf where
  fn := ⟨name, frontc powrfGc (kern (powrfRedC (fkTab R Lh Ll) nf) (fkExp E) S nf) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2.run ⟨name, frontc powrfGc (kern (powrfRedC (fkTab R Lh Ll) nf) (fkExp E) S nf) slowName
        C.fn.body⟩ x y = _ := fun x y => frontc_eval powrfGc _ C.fn.body slowName _
    refine ⟨fun x y hd => ?_, PowrEnds.patchExact C.sound.2 nan_fin32 one_bits fun x y => ?_⟩
    · rw [e]; split_ifs with h
      · exact (powrf_val hL hE hS nf h).2.1
      · exact close_le (C.sound.1 x y hd) hC
    · rw [e]; split_ifs with h
      · have v := powrf_val hL hE hS nf h
        exact .inr ⟨v.1.1, v.1.2.1, v.1.2.2, v.2.2⟩
      · exact .inl rfl

def pownfPNc (C : CertifiedPownf) (hC : C.p ≤ p) (nf : Bool := false) : CertifiedPownf where
  fn := ⟨name, frontc pownfGc (kernS (pownfRedA (fkTab R Lh Ll) nf) (fkExp E) S nf) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2N.run ⟨name, frontc pownfGc (kernS (pownfRedA (fkTab R Lh Ll) nf) (fkExp E) S nf)
        slowName C.fn.body⟩ x n = _ := fun x n => frontc_eval pownfGc _ C.fn.body slowName _
    refine ⟨fun x n fx hx => ?_, PownEnds.patchExact C.sound.2 nan_fin32 fun x n => ?_⟩
    · rw [e]; split_ifs with h
      · exact (pownf_val hL hE hS nf h).1
      · exact close_le (C.sound.1 x n fx hx) hC
    · rw [e]; split_ifs with h
      · obtain ⟨fx, x0, -, -⟩ := pownfGc_dom h
        exact .inr ⟨fx, x0, (pownf_val hL hE hS nf h).2⟩
      · exact .inl rfl

end Mathri.Pow.F32.Clamp
