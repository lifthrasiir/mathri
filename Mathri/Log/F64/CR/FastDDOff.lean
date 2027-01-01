/-
The kernel `log(X + T)` of `Mathri.Log.F64.CR.FastDD` with an offset `b` of the exponent, `log(2^b·(X + T))`,
for arguments beyond the largest binary64: `b = 0` is the kernel itself (`lfDDb_zero`), and `b = 2` takes an
`X` from `2^41` on with `T = 0` (`lfDDb_four`). Only the table sum `s + lo = (k + b)·log 2 - log R` sees it.
-/
module

public import Mathri.Log.F64.CR.FastDD
public import Mathri.Log.F64.CR.FastFn
import Mathri.Log2.Red
import Mathri.F64.Exact
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `kk + b`, as a binary64. -/
def lfKb (X : Binary64) (b : BitVec 64) : Binary64 := cvt64F (lfK X + b)

/-- `lfS` for `2^b·X`. -/
def lfSb (P : LFWords) (X : Binary64) (b : BitVec 64) : Binary64 :=
  ExecFloat.Binary.fma (lfKb X b) (d64 P.wCH) (l64Tab P.Lh (lfI X))

/-- `lfLo` for `2^b·X`. -/
def lfLob (P : LFWords) (X : Binary64) (b : BitVec 64) : Binary64 :=
  ExecFloat.Binary.fma (lfKb X b) (d64 P.wCL) (l64Tab P.Ll (lfI X))

/-- The rest `a`. -/
def lfDAb (P : LFWords) (X T : Binary64) (b : BitVec 64) : Binary64 := lfLob P X b + lfD1 P X T

/-- `f (h + l)`, or `slow`. -/
noncomputable def lfDDb (P : LFWords) (X T : Binary64) (b : BitVec 64) (f : Binary64 → Binary64)
    (slow : Binary64) : Binary64 :=
  lfEndF P (lfV P X) (lfSb P X b) (lfV P X) (lfDAb P X T b) f slow

theorem lfDDb_zero (P : LFWords) (X T : Binary64) (f : Binary64 → Binary64) (slow : Binary64) :
    lfDDb P X T 0#64 f slow = lfDD P X T f slow := by
  unfold lfDDb lfDD lfSb lfDAb lfDA lfLob lfS lfLo lfKb
  rw [BitVec.add_zero]

/-! ## The program -/

/-- `lfDDb` on `[X, T, b]` on top of the context: `slow`, and `fin` for `f` of `h + l`, see
`[e, l, v2, h, a, t, s, v, d, lo, s, kf, v, iw, kk, u, ix, X, T, b, …]`. -/
def lfDDbIR (P : LFWords) {Γ : List Ty} (slow fin : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 ::
    .f64 :: .f64 :: .u64 :: Γ) .f64) : Exp (.f64 :: .f64 :: .u64 :: Γ) .f64 :=
  .note (.rem "X = 2^kk * z, z near 1; iw = table index, v = z*R[iw] - 1, small") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, X, T, b, …]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  (.let_ "kk" (.shr (v# 0) 52)
  (.let_ "iw" (.shr (v# 1) 45)
  -- v: [iw, kk, u, ix, X, …]
  (.let_ "v" (.fma64 (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52))
        (.word 0x4000000000000000#64)))
      (l64TabIR P.R (v# 0)) (.f64 wMOne64))
  -- kf: [v, iw, kk, u, ix, X, T, b, …]
  (.note (.rem "s + lo = (kk + b) * log(2) - log(R[iw]), from the tables, in the result's base") <|
   .let_ "kf" (.cvt64 (.iadd (v# 2) (v# 7)))
  -- s: [kf, v, iw, …]
  (.let_ "s" (.fma64 (v# 0) (.f64 P.wCH) (l64TabIR P.Lh (v# 2)))
  (.let_ "lo" (.fma64 (v# 1) (.f64 P.wCL) (l64TabIR P.Ll (v# 3)))
    -- d: [lo, s, kf, v, iw, kk, u, ix, X, T, b, …]
    (.note (.rem "\nd = T/X, the rest of the sum, joins the low part") <|
     .let_ "d" (.mul64 (v# 9) (.mul64 (.ofBits64 (.shl (.isub (.word 2047#64) (v# 5)) 52))
      (l64TabIR P.R (v# 4))))
    -- v, s, t = v, a on top of [d, lo, s, kf, v, …]
    (.let_ "v" (v# 4) (.let_ "s" (v# 3) (.let_ "t" (v# 1)
      (.let_ "a" (.add64 (v# 4) (.fma64 (.neg64 (v# 2)) (v# 3) (v# 3)))
        (lfEndIR P slow fin)))))))))))))

theorem lfDDbIR_eval (P : LFWords) {Γ : List Ty} {slow fin : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 ::
    .f64 :: .f64 :: .u64 :: Γ) .f64} {w : Binary64} {f : Binary64 → Binary64} (X T : Binary64)
    (b : BitVec 64) (ρ : Env Γ) (pool : Nat → Binary32)
    (hs : ∀ e l v2 h a t s v d lo s' kf v' iw kk u ix, slow.evalP pool (.cons e (.cons l (.cons v2
      (.cons h (.cons a (.cons t (.cons s (.cons v (.cons d (.cons lo (.cons s' (.cons kf (.cons v'
      (.cons iw (.cons kk (.cons u (.cons ix (.cons X (.cons T (.cons b ρ)))))))))))))))))))) = w)
    (hf : ∀ e l v2 h a t s v d lo s' kf v' iw kk u ix, fin.evalP pool (.cons e (.cons l (.cons v2
      (.cons h (.cons a (.cons t (.cons s (.cons v (.cons d (.cons lo (.cons s' (.cons kf (.cons v'
      (.cons iw (.cons kk (.cons u (.cons ix (.cons X (.cons T (.cons b ρ)))))))))))))))))))) = f (h + l)) :
    (lfDDbIR P slow fin).evalP pool (.cons X (.cons T (.cons b ρ))) = lfDDb P X T b f w := by
  unfold lfDDbIR
  simp only [l64TabIR, Exp.evalP, Env.get]
  exact lfEndIR_eval P _ _ _ _ _ _ (fun e l v2 h => hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (fun e l v2 h => hf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-! ## The error -/

/-- The sizes of `s` and `lo` before and after the offset, on real numbers: `σ = s + lo - D`. -/
private theorem off_real {ch cl s lo s' lo' D K : ℝ} (hC : |ch + cl - Real.log 2| ≤ 1 / 2 ^ 93)
    (hs1 : |lo| ≤ |s| / 2 ^ 29) (hs2 : |s + lo - D| ≤ 5 / 4 * |s| / 2 ^ 74) (hb : |s| ≤ 1100)
    (hD0 : 20 ≤ D) (hD1 : D ≤ 1000) (hcl : |cl| ≤ 1 / 2 ^ 42) (es : s' = s + 2 * ch)
    (hK : |K| ≤ 1 / 2 ^ 31) (e1 : |lo - K| ≤ 1 / 2 ^ 83) (e2 : |lo' - (K + 2 * cl)| ≤ 1 / 2 ^ 82) :
    |s'| ≤ 1100 ∧ 77 / 10000 ≤ |s'| ∧ |lo'| ≤ |s'| / 2 ^ 29 ∧
      |s' + lo' - (D + 2 * Real.log 2)| ≤ 5 / 4 * |s'| / 2 ^ 74 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨c1, c2⟩ := abs_le.1 hC
  obtain ⟨d1, d2⟩ := abs_le.1 hcl
  obtain ⟨a1, a2⟩ := abs_le.1 hs1
  obtain ⟨b1, b2⟩ := abs_le.1 hs2
  obtain ⟨k1, k2⟩ := abs_le.1 hK
  obtain ⟨p1, p2⟩ := abs_le.1 e1
  obtain ⟨q1, q2⟩ := abs_le.1 e2
  have hs0 : 19 ≤ s := by linarith only [a1, a2, b1, b2, hb, hD0]
  have hs3 : s ≤ 1001 := by linarith only [a1, a2, b1, b2, hb, hD1]
  rw [abs_of_pos (by linarith only [hs0] : 0 < s)] at b1 b2
  have h' : 20 ≤ s' := by linarith only [es, hs0, c1, d2, l1]
  rw [abs_of_pos (by linarith only [h'] : 0 < s')]
  refine ⟨by linarith only [es, hs3, c2, d1, l2], by linarith only [h'], ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [h', k1, k2, d1, d2, q1, q2]
  · rw [abs_le]; constructor <;> linarith only [es, b1, b2, c1, c2, p1, p2, q1, q2, l1, d1, d2, hs0]

/-- The front for `4·X`, of a large `X`. -/
theorem lfRed_four {P : LFWords} {Llo Lhi ch cl c0h c0l : ℚ} (hI : LFInst P 1 Llo Lhi ch cl c0h c0l)
    {X : Binary64} {k : ℤ} {r : ℝ} (h : LFRed P 1 X k r) (hk : 40 ≤ k) :
    LFTail (lfV P X) (lfSb P X 2#64) (lfLob P X 2#64) (k * Real.log 2 - Real.log r + 2 * Real.log 2) := by
  obtain ⟨-, -, -, -, -, -, hC, -⟩ := lfBase_spec hI.base hI.hL
  rw [mul_one] at hC
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨d1, d2⟩, -⟩, -⟩ := hd
  obtain ⟨-, vCH'⟩ := of_decodes d1
  obtain ⟨-, vCL'⟩ := of_decodes d2
  obtain ⟨c, e, lh, ll, fCH, vCH, fCL, vCL, fLh, vLh, fLl, vLl, ⟨nc, hnc⟩, hc0, hc1, he, hll, vs, vlo⟩ := h.parts
  have ec : c = ch := vCH.symm.trans vCH'
  have ee : e = cl := vCL.symm.trans vCL'
  rw [← ec, ← ee] at hC
  have T := h.toV.tail
  have hkR0 : (40 : ℝ) ≤ k := by exact_mod_cast hk
  have hkR1 : (k : ℝ) ≤ 1024 := by exact_mod_cast h.hk2
  -- `D`
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hr7 : 7 / 10 ≤ r := by
    have h1 := mul_le_mul_of_nonneg_right h.hz.2 h.hr0.le
    rw [h.hX] at h1; linarith only [h1, (abs_le.1 h.hv).1]
  obtain ⟨g1, g2⟩ := Mathri.Real.log_bounds h.hr0
  have g3 : 1 / r ≤ 3 / 2 := by rw [div_le_iff₀ h.hr0]; linarith only [hr7]
  have hD0 : 20 ≤ k * Real.log 2 - Real.log r := by
    have := mul_le_mul hkR0 l1.le (by norm_num) (by linarith only [hkR0]); linarith only [this, g2, h.hr1]
  have hD1 : k * Real.log 2 - Real.log r ≤ 1000 := by
    have := mul_le_mul hkR1 l2.le (by linarith only [l1]) (by norm_num); linarith only [this, g1, g3]
  -- `kk + 2`
  have hKn : (lfK X + 2#64).toNat = (lfK X).toNat + 2 := by
    have := h.hk; have := h.hk2
    rw [BitVec.toNat_add, show (2#64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨fk, vk⟩ := cvt_small (a := lfK X + 2#64) (by have := h.hk; have := h.hk2; omega)
  have vk' : val (lfKb X 2#64) = k + 1026 := by
    have h1 : (((lfK X).toNat : ℤ) : ℝ) = ((k + 1024 : ℤ) : ℝ) := by rw [h.hk]
    push_cast at h1
    unfold lfKb; rw [vk, hKn]; push_cast; linarith only [h1]
  -- `s`, `lo`
  rcases T.hs with ⟨-, -, hD⟩ | ⟨-, t1, t2⟩
  · exact absurd hD (by linarith only [hD0])
  set K := (k + 1024 : ℝ) * e + ll with hKd
  have hKb : |K| ≤ 1 / 2 ^ 31 := by
    rw [hKd, show (k + 1024 : ℝ) * e + ll = k * e + (ll + 1024 * e) by ring]
    have a := abs_add_le (k * e) (ll + 1024 * e)
    rw [abs_mul, abs_of_nonneg (by linarith only [hkR0] : (0 : ℝ) ≤ k)] at a
    have m := mul_le_mul hkR1 he (abs_nonneg _) (by norm_num)
    linarith only [a, m, hll]
  have es0 : (k + 1026 : ℝ) * c + lh = val (lfS P X) + 2 * c := by rw [vs]; ring
  have el0 : (k + 1026 : ℝ) * e + ll = K + 2 * e := by rw [hKd]; ring
  have hKb2 : |K + 2 * e| ≤ 1 / 2 ^ 30 := by
    have a := abs_add_le K (2 * e)
    rw [abs_mul, abs_two] at a; linarith only [a, hKb, he]
  have r1 := rn_err K
  rw [hKd, ← vlo, ← hKd] at r1
  have r2 := rn_err (K + 2 * e)
  obtain ⟨n, hn⟩ := h.hsg
  have esn : val (lfS P X) + 2 * c = ((n + 2 * nc : ℤ) : ℝ) * 2 ^ (-42 : ℤ) := by
    rw [hn, hnc]; push_cast; ring
  obtain ⟨u1, u2, u3, u4⟩ := off_real (s' := val (lfS P X) + 2 * c)
    (lo' := Model.roundAt fmt (K + 2 * e)) hC t1 t2 h.hsb hD0 hD1 he rfl hKb
    (r1.trans (by linarith only [hKb])) (r2.trans (by linarith only [hKb2]))
  have fs : Fin64 (lfSb P X 2#64) := fma_fin fk fCH fLh (big64 (by
    rw [vk', vCH, vLh, es0]; exact u1.trans (by norm_num)))
  have vs' : val (lfSb P X 2#64) = val (lfS P X) + 2 * c := by
    have g : val (lfKb X 2#64) * val (d64 P.wCH) + val (l64Tab P.Lh (lfI X)) = val (lfS P X) + 2 * c := by
      rw [vk', vCH, vLh, es0]
    refine (fma_exact fs ?_).trans g
    rw [g, esn]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    rw [esn, abs_mul, abs_of_pos (two_zpow_pos (-42)), show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num] at u1
    have h3 : |((n + 2 * nc : ℤ) : ℝ)| < 2 ^ 53 := by linarith only [u1]
    rw [← Int.cast_abs] at h3; exact_mod_cast h3
  have g : val (lfKb X 2#64) * val (d64 P.wCL) + val (l64Tab P.Ll (lfI X)) = K + 2 * e := by
    rw [vk', vCL, vLl, el0]
  have flo : Fin64 (lfLob P X 2#64) := fma_fin fk fCL fLl (big64 (by
    rw [g]; exact hKb2.trans (by norm_num)))
  have vlo' : val (lfLob P X 2#64) = Model.roundAt fmt (K + 2 * e) := (fma_val flo).trans (by
    rw [g])
  exact ⟨h.fv, h.hv, h.v0, fs, ⟨_, vs'.trans esn⟩, by rw [vs']; exact u1, flo,
    .inr (by rw [vs', vlo']; exact ⟨u2, u3, u4⟩)⟩

/-- **The kernel for `4·X`**, of an `X` from `2^41` on and `T = 0`: where the test passes, `RN(Y)`. -/
theorem lfDDb_four {P : LFWords} {Llo Lhi ch cl c0h c0l κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hI : LFInst P 1 Llo Lhi ch cl c0h c0l) (hQ : LFPoly P (lfG 1) κ B φ cE p0 p1 p2 p3 p4 p5)
    {X T : Binary64} {Y : ℝ} (hκ : κ ≤ 13 / 4) (fX : Fin64 X) (fT : Fin64 T) (hT : val T = 0)
    (hX0 : 2 ^ 41 ≤ val X) (hX1 : val X ≤ 2 ^ (1023 : ℤ))
    (hY0 : 1 / 2 ^ 27 ≤ |Y|) (hY : |Real.log (val X) + 2 * Real.log 2 - Y| ≤ |Y| / 2 ^ 71)
    (hs : ¬ 0 < (lfOut P (lfV P X) (lfSb P X 2#64) (lfV P X) (lfDAb P X T 2#64)).2.toNat) :
    Fin64 (lfOut P (lfV P X) (lfSb P X 2#64) (lfV P X) (lfDAb P X T 2#64)).1 ∧
      val (lfOut P (lfV P X) (lfSb P X 2#64) (lfV P X) (lfDAb P X T 2#64)).1 = Model.roundAt fmt Y := by
  have hb := hQ.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hκ0 : 0 ≤ κ := hb.1.1.1.1.1.1.1.1.2
  have hκ' : (κ : ℝ) ≤ 13 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hκ; push_cast at this; exact this
  have hXn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ 0)).trans
      (by rw [zpow_zero]; linarith only [hX0])
  obtain ⟨k, r, h⟩ := lfRed_spec hI fX hXn
  have hk : 40 ≤ k := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (-39 : ℤ) ≤ 2 ^ (-k) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul hX0 h1 (two_zpow_pos _).le (by linarith only [hX0])
    rw [show (2 : ℝ) ^ 41 * 2 ^ (-39 : ℤ) = 4 by norm_num] at h2
    linarith only [h2, h.hz.2]
  have hT' : |val T| ≤ κ / 2 ^ 53 * val X := by
    rw [hT, abs_zero]
    have : (0 : ℝ) ≤ κ := by exact_mod_cast hκ0
    have hX : 0 ≤ val X := by linarith only [hX0]
    positivity
  obtain ⟨fd, bd, -⟩ := lfD_spec h.toV hκ' hXn (.inr ⟨hT, hX1⟩) fT hT'
  obtain ⟨fd1, hd1⟩ := lfD1_fma h.fv h.hv fd bd
  obtain ⟨b1, hr⟩ := lfD1_spec h.toV hκ' hXn (.inr ⟨hT, hX1⟩) fT hT' hd1
  rw [hT, add_zero] at hr
  refine lfOut_pre hQ (lfDD_preD (lfRed_four hI h hk) hκ hκ0 fd1 b1 (ℓ := Real.log (val X) + 2 * Real.log 2)
    ?_ hY0 hY) hs
  rwa [show ∀ a b c d e : ℝ, a + 2 * e + b + c - (d + 2 * e) = a + b + c - d from fun _ _ _ _ _ => by ring]

end Mathri.Log
