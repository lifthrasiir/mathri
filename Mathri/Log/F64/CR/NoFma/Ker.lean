/-
The kernel of the binary64 correctly rounded logarithms (`Mathri.Log.F64.CR.FastKer`) without FMA:
`h + l` from the front of `Mathri.Log.F64.CR.NoFma.Front` and the end of `Mathri.Log.F64.CR.NoFma.End`
(`lfCoreN`), as a program with the rest bound around it (`lfCoreNIR`), and its error against the result
(`lfCoreN_near`), in the form of the kernel with FMA (`Mathri.Log.LFNearP`).
-/
module

public import Mathri.Log.F64.CR.NoFma.End
public import Mathri.Log.F64.CR.FastKer

@[expose] public section

namespace Mathri.Log.LFN

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- **The kernel without FMA** on a positive normal `x`. -/
def lfCoreN (e : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) : Binary64 × Binary64 :=
  lfHLN P (lfVN P x) (lfSN P x) (lfTN e P N x) (lfRestN e P N x)

/-- `v²` without FMA. -/
abbrev lfV2N (P : LFWords) (x : Binary64) : Binary64 := lfVN P x * lfVN P x

/-! ## The program -/

/-- `hi(a, 27)` by a mask. -/
def hi27IR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 a) (.word 0xfffffffff8000000#64))

theorem hi27IR_eval {Γ : List Ty} (a : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (hi27IR a).evalP pool ρ = hi (a.evalP pool ρ) 27 := by
  have h : ∀ w : BitVec 64, w &&& 0xfffffffff8000000#64 = (w >>> 27) <<< 27 := by
    have hm : ∀ i : Fin 64, (0xfffffffff8000000#64).getLsbD i = decide (27 ≤ i.val) := by decide
    intro w
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    have h1 := hm ⟨i, hi⟩
    dsimp only at h1
    rw [BitVec.getLsbD_and, h1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    rcases Nat.lt_or_ge i 27 with h2 | h2
    · simp [h2]
    · simp [show ¬ i < 27 by omega, h2, hi]
  simp only [hi27IR, Exp.evalP, hi, hiWord, h]

/-- The front and the end bound around `body`: `[l, v2, h, a, t, s, v, …, x, …]`, `x` the variable 16. -/
def lfCoreNIR (e : Bool) (P : LFWords) (N : LFWordsN) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t) : Exp (.f64 :: Γ) t :=
  -- ix: [x]
  .note (.rem "x = 2^kk * z, z near 1; iw = table index; zh = the high 26 bits of z") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, x]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, x]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- zh: [z, iw, kk, u, ix, x]
  (.let_ "zh" (hi27IR (v# 0))
  -- r: [zh, z, iw, kk, u, ix, x]
  (.let_ "r" (l64TabIR P.R (v# 2))
  -- kf: [r, zh, z, iw, kk, u, ix, x]
  (.note (.rem "\ns + lo = kk * log(2) - log(R[iw]), from the tables, in the result's base") <|
   .let_ "kf" (.sub64 (.ofBits64 (.iadd (v# 4) (.word 0x4330000000000000#64))) (.f64 0x4330000000000000))
  -- lo: [kf, r, zh, z, iw, kk, u, ix, x]
  (.let_ "lo" (if P.wCL = 0 then l64TabIR P.Ll (v# 4)
    else .add64 (.mul64 (v# 0) (.f64 P.wCL)) (l64TabIR P.Ll (v# 4)))
  -- v: [lo, kf, r, zh, z, iw, kk, u, ix, x]
  (.note (.rem "v = z*R[iw] - 1, small: exact by the split of z") <|
   .let_ "v" (.add64 (.add64 (.mul64 (v# 3) (v# 2)) (.f64 wMOne64)) (.mul64 (.sub64 (v# 4) (v# 3)) (v# 2)))
  -- s: [v, lo, kf, r, zh, z, iw, kk, u, ix, x]
  (.let_ "s" (.add64 (if P.wCH = 0x3ff0000000000000 then v# 2 else .mul64 (v# 2) (.f64 P.wCH))
    (l64TabIR P.Lh (v# 6)))
  -- t: [s, v, lo, …]
  (.let_ "t" (if e then v# 1 else .mul64 (hi27IR (v# 1)) (.f64 N.c0h))
  -- a: [t, s, v, lo, …]
  (.let_ "a" (if e then v# 3
    else .add64 (.mul64 (.sub64 (v# 2) (hi27IR (v# 2))) (.f64 N.c0h))
      (.add64 (.mul64 (v# 2) (.f64 N.c0l)) (v# 3)))
  -- h: [a, t, s, v, lo, …]
  (.note (.rem "\nh + l ~ log from s (table, exponent), t ~ v/ln b, a (low part), poly in v") <|
   .let_ "h" (.add64 (v# 2) (v# 1))
  -- v2: [h, a, t, s, v, lo, …]
  (.let_ "v2" (.mul64 (v# 4) (v# 4))
  -- l: [v2, h, a, t, s, v, lo, …]
  (.let_ "l" (.add64 (.mul64 (v# 0) (.add64
        (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 5) (.f64 P.p5)) (.f64 P.p4)))
          (.add64 (.mul64 (v# 5) (.f64 P.p3)) (.f64 P.p2))))
        (.add64 (.mul64 (v# 5) (.f64 P.p1)) (.f64 P.p0))))
      (.add64 (.add64 (.sub64 (v# 4) (v# 1)) (v# 3)) (v# 2)))
  body)))))))))))))))

theorem lfCoreNIR_eval (e : Bool) (P : LFWords) (N : LFWordsN) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t)
    (pool : Nat → Binary32) (x : Binary64) (ρ : Env Γ) :
    (lfCoreNIR e P N body).evalP pool (.cons x ρ) = body.evalP pool
      (.cons (lfCoreN e P N x).2 (.cons (lfV2N P x) (.cons (lfCoreN e P N x).1
        (.cons (lfRestN e P N x) (.cons (lfTN e P N x) (.cons (lfSN P x) (.cons (lfVN P x)
          (.cons (lfLoN P x) (.cons (lnKf0 (lfK x)) (.cons (l64Tab P.R (lfI x)) (.cons (hi (lfZ x) 27)
            (.cons (lfZ x) (.cons (lfI x) (.cons (lfK x)
              (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd)
                (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x ρ))))))))))))))))) := by
  unfold lfCoreNIR
  have hc : ∀ {Γ' : List Ty} (c : Prop) [Decidable c] (a b : Exp Γ' .f64) (ρ' : Env Γ'),
      (if c then a else b).evalP pool ρ' = if c then a.evalP pool ρ' else b.evalP pool ρ' := by
    intro Γ' c _ a b ρ'; split_ifs <;> rfl
  simp only [Exp.evalP, l64TabIR, hi27IR_eval, hc, Env.get]
  rfl

/-! ## The error -/

/-- An instance without FMA: the one with FMA (`Mathri.Log.LFAll`) for the front, and the checks of its
own constants. -/
structure LFAllN (P : LFWords) (N : LFWordsN) (L : ℝ) : Prop where
  all : LFAll P L
  c0 : ∃ (Llo Lhi c0h c0l : ℚ) (g : ℕ), lfC0OK N Llo Lhi c0h c0l g = true ∧ (Llo : ℝ) ≤ L ∧ L ≤ Lhi
  poly : ∃ κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ,
    LFPoly { P with cE := N.cE } (lfG L) κ B φ cE p0 p1 p2 p3 p4 p5 ∧ 11 / 10 * B ≤ κ
  width : LFWidth { P with cE := N.cE } L

/-- The polynomial of an instance with FMA, for the constant `E` of the test without. -/
theorem _root_.Mathri.Log.LFPoly.noFma {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (h : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {E : Nat} (κ' cE' : ℚ)
    (hE : (decodes E (cE' / 2 ^ 53) && decide (0 ≤ κ') && decide (cE' ≤ 16) &&
      decide (52 / 10 * B + (φ + κ') + 1 / 100 ≤ 99 / 100 * cE')) = true) :
    LFPoly { P with cE := E } G κ' B φ cE' p0 p1 p2 p3 p4 p5 := by
  have hd := h.dec
  have hb := h.bnd
  simp only [Bool.and_eq_true] at hE hd hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hE
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, -⟩, -⟩, -⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  refine ⟨?_, ?_, h.poly⟩
  · simp only [Bool.and_eq_true]; exact ⟨hd.1, h1⟩
  · simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, h2⟩, h3⟩, h4⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩

/-- The front without FMA in either base. -/
theorem lfFrontN {e : Bool} {P : LFWords} {N : LFWordsN} {L : ℝ} (hP : LFAllN P N L)
    (he : e = true → L = 1) {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) :
    L ≤ 24 / 10 ∧ LFFrontN L (lfVN P x) (lfSN P x) (lfTN e P N x) (lfRestN e P N x) (Real.log (val x) / L) := by
  obtain ⟨⟨_, _, _, _, _, _, hI⟩, -⟩ := hP.all
  obtain ⟨hL1, hL2, -⟩ := lfBase_spec hI.base hI.hL
  obtain ⟨k, r, h⟩ := lfRed_spec hI hx hn
  obtain ⟨-, hpre⟩ := lfRedN_spec hL1 hL2 h
  have hY0 : Real.log (val x) ≠ 0 := fun h0 =>
    h1 (Real.eq_one_of_pos_of_log_eq_zero (lt_of_lt_of_le (zpow_pos (by norm_num) _) hn) h0)
  refine ⟨hL2, ?_⟩
  cases e
  · obtain ⟨_, _, _, _, _, hN, hL⟩ := hP.c0
    simp only [lfTN, lfRestN, Bool.false_eq_true, ↓reduceIte]
    exact lfPre_lg hN hL hL1 hL2 hpre hY0
  · have hL := he rfl
    subst hL
    simp only [lfTN, lfRestN, ↓reduceIte, div_one]
    exact lfPre_ln hpre hY0

/-- **The kernel without FMA** is close to `log_b x`. -/
theorem lfCoreN_near {e : Bool} {P : LFWords} {N : LFWordsN} {L : ℝ} (hP : LFAllN P N L)
    (he : e = true → L = 1) {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x)
    (h1 : val x ≠ 1) :
    ∃ c δ M : ℝ, LFNearP N.cE (lfCoreN e P N x).1 (lfCoreN e P N x).2 (lfV2N P x)
      (Real.log (val x) / L) c δ M := by
  obtain ⟨hL2, h⟩ := lfFrontN hP he hx hn h1
  obtain ⟨κ, B, φ, cE, _, _, _, _, _, _, hQ, hκ⟩ := hP.poly
  obtain ⟨fh, fl, fv2, rv2, rh, -, c1, c2⟩ := lfHLN_spec hQ hκ h
  obtain ⟨fE, wE, hB0, hB1, hφ, hc1, hc⟩ := lfPoly_bnd hQ
  have hM1 : |val (lfSN P x) + val (lfTN e P N x)| ≤ 1101 :=
    (abs_add_le _ _).trans (by linarith only [h.hsb, h.htb])
  exact ⟨_, _, _, lfNear_of fh fl fv2 fE wE hL2 hB0 hB1 hφ hc1 hc (hP.width.le wE) (lf_vv h.hv).1
    (lf_vv h.hv).2 h.hvM h.hM0 hM1 (mul_self_nn fv2) rv2 rh c1 c2⟩

end Mathri.Log.LFN
