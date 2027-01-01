/-
The kernel of `Mathri.Pow.F32.ClampRed` with FMA on fewer operations, at the same values: the reduction on
the binary32 word of `|x|` (`z32_ext`), and one select on `|t| < 155` at the end in place of the two that
clamp `t` before the exponential, where nothing waits for it (`sKIR_eval`). `powfS` and `powrfS` are the
`powf` and `powrf` of `Mathri.Pow.F32.ClampFns` on it, equal to them everywhere.
-/
module

public import Mathri.Pow.F32.ClampFns
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Pow.F32.Shell

@[expose] public section

namespace Mathri.Pow.F32.Short

open Mathri.IR Mathri.Pow Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F32.Fast Mathri.Pow.F32.Clamp
open Mathri.F32 (wordOf)
open Mathri.Log2 (l64TabOK wAdd)
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64 (ma maIR maIR_eval)
open Mathri.Pow.F64.Lite (Poly)

/-! ## The reduction on the binary32 word -/

/-- `2^-k·x` as a binary32, from the word `a` of `x > 0` and `u = a + 0xccaaaa`. -/
def z32 (a : BitVec 32) : Binary32 :=
  ofW32 (a - ((a + 0x00ccaaaa#32) &&& 0xff800000#32) + 0x40000000#32)

private theorem mask64 (u : BitVec 64) : (u &&& 0xfff0000000000000#64).toNat = u.toNat / 2 ^ 52 * 2 ^ 52 := by
  have e : u &&& 0xfff0000000000000#64 = (u >>> 52) <<< 52 := by
    rw [show 0xfff0000000000000#64 = BitVec.allOnes 64 <<< 52 by decide]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 52
    · simp [h]
    · simp [h, hi, show 52 + (i - 52) = i by omega, show i - 52 < 64 by omega]
  have := u.isLt
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

private theorem mask32 (u : BitVec 32) : (u &&& 0xff800000#32).toNat = u.toNat / 2 ^ 23 * 2 ^ 23 := by
  have e : u &&& 0xff800000#32 = (u >>> 23) <<< 23 := by
    rw [show 0xff800000#32 = BitVec.allOnes 32 <<< 23 by decide]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 23
    · simp [h]
    · simp [h, hi, show 23 + (i - 23) = i by omega, show i - 23 < 32 by omega]
  have := u.isLt
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

/-- The binary32 word and the binary64 one have the same exponent taken off. -/
private theorem words {W : ℕ} (h1 : 2 ^ 23 ≤ W) (h2 : W < 255 * 2 ^ 23) :
    ∃ Z : ℕ, 2 ^ 23 ≤ Z ∧ Z < 255 * 2 ^ 23 ∧
      (BitVec.ofNat 32 W - ((BitVec.ofNat 32 W + 0x00ccaaaa#32) &&& 0xff800000#32) + 0x40000000#32).toNat = Z ∧
      (BitVec.ofNat 64 (W * 2 ^ 29 + 896 * 2 ^ 52) - ((BitVec.ofNat 64 (W * 2 ^ 29 + 896 * 2 ^ 52) + wAdd) &&&
        0xfff0000000000000#64) + 0x4000000000000000#64).toNat = Z * 2 ^ 29 + 896 * 2 ^ 52 := by
  have a1 : (BitVec.ofNat 32 W).toNat = W := by rw [BitVec.toNat_ofNat]; omega
  have a2 : (BitVec.ofNat 32 W + 0x00ccaaaa#32).toNat = W + 13413034 := by
    rw [BitVec.toNat_add, a1, BitVec.toNat_ofNat]; omega
  have b1 : (BitVec.ofNat 64 (W * 2 ^ 29 + 896 * 2 ^ 52)).toNat = W * 2 ^ 29 + 896 * 2 ^ 52 := by
    rw [BitVec.toNat_ofNat]; omega
  have b2 : (BitVec.ofNat 64 (W * 2 ^ 29 + 896 * 2 ^ 52) + wAdd).toNat =
      W * 2 ^ 29 + 896 * 2 ^ 52 + 7201068154180949 := by
    rw [BitVec.toNat_add, b1, show wAdd.toNat = 7201068154180949 from rfl]; omega
  have e : (W * 2 ^ 29 + 896 * 2 ^ 52 + 7201068154180949) / 2 ^ 52 = (W + 13413034) / 2 ^ 23 + 896 := by omega
  refine ⟨W + 2 ^ 30 - (W + 13413034) / 2 ^ 23 * 2 ^ 23, by omega, by omega, ?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_sub, mask32, a1, a2, show (0x40000000#32).toNat = 2 ^ 30 from rfl]
    omega
  · rw [BitVec.toNat_add, BitVec.toNat_sub, mask64, b1, b2, e, show (0x4000000000000000#64).toNat = 2 ^ 62 from rfl]
    omega

/-- **The binary32 route gives the same `2^-k·x`.** -/
theorem z32_ext {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) :
    F32.Fin32 (z32 (wordOf x)) ∧
    extF (z32 (wordOf x)) = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x)) -
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x)) + wAdd) &&& 0xfff0000000000000#64) +
        0x4000000000000000#64).toNat := by
  obtain ⟨Z, z1, z2, e1, e2⟩ := words h1 h2
  rw [ext_word h1 h2, e2]
  have ez : ExecFloat.Binary.toNatBits (z32 (wordOf x)) = Z := by
    unfold z32 ofW32 wordOf
    rw [e1]
    exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (show Z < 2 ^ 32 by omega)
  have a := ext_word (x := z32 (wordOf x)) (by rw [ez]; exact z1) (by rw [ez]; exact z2)
  rw [ez] at a
  refine ⟨(word_pos (by rw [ez]; exact z1) (by rw [ez]; exact z2)).1, ?_⟩
  rw [← a]
  exact (ExecFloat.Binary.ofNatBits_toNatBits _).symm

/-- `fkInIR` with FMA on `[a, …]`, the word of `x`; then `k` on `[kt, w, j, u, a, …]`. -/
def fkInSIR (T : List (BitVec 64)) {Γ : List Ty} {t : Ty} (k : Exp (.f64 :: .f64 :: .u32 :: .u32 :: .u32 :: Γ) t) :
    Exp (.u32 :: Γ) t :=
  .note (.rem "log2 x = kt + log2(1 + w): z = 2^-k*x, w = z*R[j] - 1 (exact), kt = k - log2 R[j]") <|
  .let_ "u" (.iadd (v# 0) (.word 0x00ccaaaa#32))
  (.let_ "j" (.shl (.and (.shr (v# 0) 16) (.word 127#32)) 1)
  (.let_ "w" (maIR false (.ext (.ofBits (.iadd (.isub (v# 2) (.and (v# 1) (.word 0xff800000#32)))
      (.word 0x40000000#32)))) (.ofBits64 (.table "" T (v# 0))) (.f64 wM1))
  (.let_ "kt" (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.zext (.shr (v# 2) 23))))
      (.f64 wK)) (.ofBits64 (.table "" T (.iadd (v# 1) (.word 1#32)))))
    k)))

theorem fkInSIR_eval (T : List (BitVec 64)) {Γ : List Ty} {t : Ty}
    {k : Exp (.f64 :: .f64 :: .u32 :: .u32 :: .u32 :: Γ) t} (x : Binary32) (ρ : Env Γ)
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23)
    {V : t.denote}
    (hk : ∀ j u, k.evalP P0 (.cons (fkIn T x).2 (.cons (fkW false T x) (.cons j (.cons u (.cons (wordOf x) ρ))))) =
      V) :
    (fkInSIR T k).evalP P0 (.cons (wordOf x) ρ) = V := by
  refine Eq.trans ?_ (hk (((wordOf x + 0x00ccaaaa#32) >>> 16 &&& 127#32) <<< 1) (wordOf x + 0x00ccaaaa#32))
  simp only [fkInSIR, Exp.evalP, Env.get, maIR_eval]
  have := (z32_ext h1 h2).2
  unfold z32 ofW32 at this
  unfold fkW fkIn
  simp only
  rw [← this]
  rfl

/-! ## The end -/

/-- `155`, and the word of it. -/
def wEnd : BitVec 64 := 0x4063600000000000#64

/-- The kernel with FMA on `[kt, w, y, …]`: `2^t` rounded to binary32, or its limit where `|t| ≥ 155`. -/
def sKIR (S : Poly) (E : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f32 :=
  -- w2: [kt, w, y]; t: [w2, kt, w, y]; v: [t, w2, …]; n: [v, t, …]
  .note (.rem "t = y*(kt + log2(1 + w)) = y*log2|x|; v holds t rounded to a multiple of 2^-7") <|
  .let_ "w2" (.mul64 (v# 1) (v# 1))
  (.let_ "t" (.mul64 (v# 3) (maIR false (v# 0) (S.QIR (v# 2) (v# 0))
    (maIR false (v# 2) (.f64 Mathri.Pow.F64.Fs.wC1h) (v# 1))))
  (.let_ "v" (.add64 (v# 0) (.f64 wS))
  (.let_ "n" (.bits64 (v# 0))
  (expIR false S E
    -- far: [E, T, r, n, v, t, …]
    (.note (.rem "From |t| = 155 on 2^t rounds to inf or 0: that is chosen at the end, where no operation") <|
     .note (.rem "waits for it, and what E is there does not matter") <|
    .let_ "far" (.ofBits64 (.ite (.ult (.bits64 (v# 5)) (.word 0x8000000000000000#64)) (.word 0x7ff0000000000000#64) (.word 0#64)))
      (.rnd (.ite (.ult (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64)) (.word wEnd)) (v# 1) (v# 0))))))))

/-- The exponential at the two ends rounds to the limits. -/
def EndsS (S : Poly) (E : List (BitVec 64)) : Prop :=
  rndF (fkEP S.P E (d64 wP155) false) = rndF (d64 0x7ff0000000000000) ∧
    rndF (fkEP S.P E (d64 wM155) false) = rndF (d64 0)

/-- **The one select gives what the clamp gives.** -/
theorem end_eq {S : Poly} {E : List (BitVec 64)} (h : EndsS S E) {t : Binary64} (ft : Fin64 t) :
    rndF (if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64).toNat < wEnd.toNat)
      then fkEP S.P E t false else ExecFloat.Binary.ofNatBits
        (if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t)).toNat < (0x8000000000000000#64).toNat)
          then 0x7ff0000000000000#64 else 0#64).toNat) =
      rndF (fkEP S.P E (clampT t) false) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits t % 2 ^ 63 := word64_abs_toNat _
  have w := word_cmp ft (c := wEnd.toNat) (by decide)
  rw [show wordAbs wEnd.toNat = 155 by
    rw [show wEnd.toNat = 0x4063600000000000 from rfl]; unfold wordAbs; norm_num] at w
  obtain ⟨-, -, -, id, -⟩ := clampT_spec ft
  have vP : Fin64 (d64 wP155) ∧ val (d64 wP155) = 155 := by
    have := of_decodes (w := wP155) (q := 155) (by decide +kernel); exact ⟨this.1, by rw [this.2]; norm_num⟩
  have vM : Fin64 (d64 wM155) ∧ val (d64 wM155) = -155 := by
    have := of_decodes (w := wM155) (q := -155) (by decide +kernel); exact ⟨this.1, by rw [this.2]; norm_num⟩
  rw [hw]
  by_cases c : ExecFloat.Binary.toNatBits t % 2 ^ 63 < wEnd.toNat
  · have a := abs_lt.1 (w.1 c)
    rw [ite_eq_left (decide_eq_true c), id a.1.le a.2]
  · rw [ite_eq_right (by simpa using c)]
    have a : 155 ≤ |val t| := by
      rcases Nat.lt_or_eq_of_le (not_lt.1 c) with g | g
      · exact (w.2.2 g).le
      · exact (w.2.1 g.symm).ge
    have sg := val_word_sign t ft
    have lt64 := toNatBits_lt64 t
    have L0 : decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t)).toNat < (0x8000000000000000#64).toNat) =
        true ↔ 0 ≤ val t := by
      rw [decide_eq_true_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt64,
        show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
      refine ⟨sg.1, fun g => ?_⟩
      by_contra q
      have := sg.2.1 (not_lt.1 q)
      rw [show val t = 0 by linarith only [g, this], abs_zero] at a
      exact absurd a (by norm_num)
    have LP : decide (t < d64 wP155) = true ↔ val t < 155 := by rw [decide_eq_true_iff, lt_iff ft vP.1, vP.2]
    have LM : decide (t < d64 wM155) = true ↔ val t < -155 := by rw [decide_eq_true_iff, lt_iff ft vM.1, vM.2]
    by_cases n : val t < 0
    · rw [ite_eq_right (mt L0.1 (not_le.2 n))]
      rw [abs_of_neg n] at a
      have e : clampT t = d64 wM155 := by
        unfold clampT
        rw [ite_eq_left (LP.2 (by linarith only [n]))]
        by_cases g : val t < -155
        · rw [ite_eq_left (LM.2 g)]
        · rw [ite_eq_right (mt LM.1 g)]
          have ew : ExecFloat.Binary.toNatBits t % 2 ^ 63 = wEnd.toNat := by
            rcases Nat.lt_or_eq_of_le (not_lt.1 c) with q | q
            · have := w.2.2 q
              rw [abs_of_neg n] at this
              exact absurd this (by linarith only [g])
            · exact q.symm
          have sg : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits t := by
            by_contra q
            exact absurd ((val_word_sign t ft).1 (not_le.1 q)) (not_le.2 n)
          have lt := toNatBits_lt64 t
          have eb : ExecFloat.Binary.toNatBits t = wM155 := by
            rw [show wEnd.toNat = 0x4063600000000000 from rfl] at ew
            rw [show wM155 = 0xc063600000000000 from rfl]
            omega
          rw [← eb]
          exact (ExecFloat.Binary.ofNatBits_toNatBits t).symm
      rw [e, h.2]; rfl
    · rw [ite_eq_left (L0.2 (not_lt.1 n))]
      rw [abs_of_nonneg (not_lt.1 n)] at a
      have e : clampT t = d64 wP155 := by
        unfold clampT
        rw [ite_eq_right (mt LP.1 (not_lt.2 a))]
        exact ite_eq_right (by rw [decide_eq_true_iff, lt_iff vP.1 vM.1, vP.2, vM.2]; norm_num)
      rw [e, h.1]; rfl

theorem sKIR_eval {S : Poly} {E : List (BitVec 64)} (h : EndsS S E) {Γ : List Ty} (y w kt : Binary64) (ρ : Env Γ)
    (ft : Fin64 (y * kL false S w kt)) :
    (sKIR S E).evalP P0 (.cons kt (.cons w (.cons y ρ))) = cVal false S E y w kt := by
  have e := fun {Γ : List Ty} (t : Binary64) (ρ : Env Γ) => expIR_eval false S E (pool := P0) (τ := .f32)
    (f := .note (.rem "From |t| = 155 on 2^t rounds to inf or 0: that is chosen at the end, where no operation") <|
     .note (.rem "waits for it, and what E is there does not matter") <|
    .let_ "far" (.ofBits64 (.ite (.ult (.bits64 (v# 5)) (.word 0x8000000000000000#64)) (.word 0x7ff0000000000000#64) (.word 0#64)))
      (.rnd (.ite (.ult (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64)) (.word wEnd)) (v# 1) (v# 0))))
    (F := fun e t => rndF (if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&&
        0x7fffffffffffffff#64).toNat < wEnd.toNat) then e else ExecFloat.Binary.ofNatBits
      (if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t)).toNat < (0x8000000000000000#64).toNat)
        then 0x7ff0000000000000#64 else 0#64).toNat)) (fun _ _ _ _ _ _ _ => rfl) t ρ
  unfold sKIR
  simp only [Exp.evalP, Env.get, S.evQ, maIR_eval] at e ⊢
  rw [show ∀ (t : Binary64) {Γ : List Ty} (ρ : Env Γ), _ from fun t _ ρ => e t ρ]
  exact end_eq h ft

/-! ## The programs -/

/-- `log2 x` from the word of `x`, then the kernel, on `[a, y, …]`. -/
def runSK (T : List (BitVec 64)) (S : Poly) (E : List (BitVec 64)) {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f32 :=
  fkInSIR T (.unpack (names := ["yd", "w", "kt"]) (.tcons (v# 5) (.tcons (v# 1) (.tcons (v# 0) .tnil))) (sKIR S E))

theorem runSK_eval (T : List (BitVec 64)) {S : Poly} {E : List (BitVec 64)} (h : EndsS S E) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23)
    (y : Binary64) {Γ : List Ty} (ρ : Env Γ) (ft : Fin64 (y * kL false S (fkW false T x) (fkIn T x).2)) :
    (runSK T S E).evalP P0 (.cons (wordOf x) (.cons y ρ)) = cVal false S E y (fkW false T x) (fkIn T x).2 := by
  unfold runSK
  refine fkInSIR_eval T x (.cons y ρ : Env (.f64 :: Γ)) h1 h2 fun j u => ?_
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux]
  exact sKIR_eval h y _ _ _ ft

/-- The fast path of `powf` with FMA. -/
def powfSK (T : List (BitVec 64)) (S : Poly) (E : List (BitVec 64)) : Exp [.f32, .f32] .f32 :=
  .let_ "y" (.ext (v# 0)) (.let_ "a" (.and (.bits (v# 2)) (.word 0x7fffffff#32)) (runSK T S E))

/-- The fast path of `powrf` with FMA. -/
def powrfSK (T : List (BitVec 64)) (S : Poly) (E : List (BitVec 64)) : Exp [.f32, .f32] .f32 :=
  .let_ "y" (.ext (v# 0)) (.let_ "a" (.bits (v# 2)) (runSK T S E))

theorem word_ax (x : Binary32) : wordOf x &&& 0x7fffffff#32 = wordOf (ExecFloat.Binary.abs x) := by
  apply BitVec.eq_of_toNat_eq
  have := F32.bits32_lt x
  have e : (wordOf (ExecFloat.Binary.abs x)).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    unfold wordOf
    rw [BitVec.toNat_ofNat, F32.toNatBits_abs32]
    exact Nat.mod_eq_of_lt (by omega)
  exact (F32.ax_toNat x).trans e.symm

variable {R Lh Ll E : List (BitVec 64)} {S : Poly} {p : ℤ}

/-- `t` is finite on the arguments of the gates. -/
private theorem t_fin (hL : l64TabOK R Lh Ll = true) (hS : TierPN S p) {x y : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23)
    (fy : F32.Fin32 y) :
    Fin64 (extF y * kL false S (fkW false (fkTab R Lh Ll) x) (fkIn (fkTab R Lh Ll) x).2) := by
  obtain ⟨fe, ve⟩ := ext_spec fy
  obtain ⟨κ, ε, ρ, hS', k1, k2, -⟩ := hS
  refine tK_fin hL false hS' k1 k2 h1 h2 fe ?_ (by rw [ve]; exact abs_le_128 fy)
    (X := F32.val y * Real.logb 2 (F32.val x)) (by rw [ve, sub_self, abs_zero]; positivity)
  rw [ve]
  by_cases h : F32.val y = 0
  · exact .inl h
  · exact .inr (le_trans (by norm_num) (tiny_le fy h))

theorem powfSK_eq (hL : l64TabOK R Lh Ll = true) (hS : TierPN S p) (hE : EndsS S (fkExp E)) {x y : Binary32}
    (h : powfGc.evalP P0 (.cons y (.cons x .nil)) = true) :
    (powfSK (fkTab R Lh Ll) S (fkExp E)).evalP P0 (.cons y (.cons x .nil)) =
      (kern (powfRedA (fkTab R Lh Ll) false) (fkExp E) S false).evalP P0 (.cons y (.cons x .nil)) := by
  obtain ⟨-, -, h1, h2, fy, -⟩ := powfGc_dom h
  refine Eq.trans ?_ (kern_eval (powfRedA (fkTab R Lh Ll) false) (fkExp E) S false x y
    (powfRedA_eval _ false x y)).symm
  unfold powfSK
  change (runSK (fkTab R Lh Ll) S (fkExp E)).evalP P0 (.cons (wordOf x &&& 0x7fffffff#32)
    (.cons (extF y) (.cons y (.cons x .nil))) : Env [.u32, .f64, .f32, .f32]) = _
  rw [word_ax x]
  exact runSK_eval _ hE h1 h2 _ _ (t_fin hL hS h1 h2 fy)

theorem powrfSK_eq (hL : l64TabOK R Lh Ll = true) (hS : TierPN S p) (hE : EndsS S (fkExp E)) {x y : Binary32}
    (h : powrfGc.evalP P0 (.cons y (.cons x .nil)) = true) :
    (powrfSK (fkTab R Lh Ll) S (fkExp E)).evalP P0 (.cons y (.cons x .nil)) =
      (kern (powrfRedC (fkTab R Lh Ll) false) (fkExp E) S false).evalP P0 (.cons y (.cons x .nil)) := by
  obtain ⟨h1, h2, fy⟩ := powrfGc_dom h
  have er : (powrfRedC (fkTab R Lh Ll) false).red.evalP P0 (.cons y (.cons x .nil)) =
      (extF y, fkW false (fkTab R Lh Ll) x, (fkIn (fkTab R Lh Ll) x).2, ()) := by
    unfold powrfRedC powfRed
    simp only [Exp.evalP, Env.get]
    rw [fkInIR_eval false (fkTab R Lh Ll) x _ (f := fun w kt => (extF y, w, kt, ())) (fun _ _ _ _ _ => rfl)]
  refine Eq.trans ?_ (kern_eval (powrfRedC (fkTab R Lh Ll) false) (fkExp E) S false x y er).symm
  unfold powrfSK
  change (runSK (fkTab R Lh Ll) S (fkExp E)).evalP P0 (.cons (wordOf x)
    (.cons (extF y) (.cons y (.cons x .nil))) : Env [.u32, .f64, .f32, .f32]) = _
  exact runSK_eval _ hE h1 h2 _ _ (t_fin hL hS h1 h2 fy)

/-- `powfPNc` with FMA on the short kernel. -/
def powfS (hL : l64TabOK R Lh Ll = true) (hT : p0TabOK E = true) (hS : TierPN S p) (hE : EndsS S (fkExp E))
    (name slowName thm : String) (C : CertifiedPowf) (hC : C.p ≤ p) : CertifiedPowf where
  fn := ⟨name, frontc powfGc (powfSK (fkTab R Lh Ll) S (fkExp E)) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : Fn2.run ⟨name, frontc powfGc (powfSK (fkTab R Lh Ll) S (fkExp E)) slowName C.fn.body⟩ =
        (powfPNc hL hT hS name slowName thm C hC).fn.run := by
      funext x y
      refine (frontc_eval powfGc _ C.fn.body slowName _).trans
        (Eq.trans ?_ (frontc_eval powfGc _ C.fn.body slowName _).symm)
      split_ifs with h
      · exact powfSK_eq hL hS hE h
      · rfl
    rw [e]; exact (powfPNc hL hT hS name slowName thm C hC).sound

/-- `powrfPNc` with FMA on the short kernel. -/
def powrfS (hL : l64TabOK R Lh Ll = true) (hT : p0TabOK E = true) (hS : TierPN S p) (hE : EndsS S (fkExp E))
    (name slowName thm : String) (C : CertifiedPowrf) (hC : C.p ≤ p) : CertifiedPowrf where
  fn := ⟨name, frontc powrfGc (powrfSK (fkTab R Lh Ll) S (fkExp E)) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : Fn2.run ⟨name, frontc powrfGc (powrfSK (fkTab R Lh Ll) S (fkExp E)) slowName C.fn.body⟩ =
        (powrfPNc hL hT hS name slowName thm C hC).fn.run := by
      funext x y
      refine (frontc_eval powrfGc _ C.fn.body slowName _).trans
        (Eq.trans ?_ (frontc_eval powrfGc _ C.fn.body slowName _).symm)
      split_ifs with h
      · exact powrfSK_eq hL hS hE h
      · rfl
    rw [e]; exact (powrfPNc hL hT hS name slowName thm C hC).sound

end Mathri.Pow.F32.Short
