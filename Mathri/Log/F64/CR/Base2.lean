/-
The front of the fast path of `cr` (`Mathri.Log.lfFrontIR`) in base 2, in any rounding mode, where
`k·log_b 2 = k`: the head `s = kk + Lh[j]` and the low part `lo = Ll[j]` take no product (`lfFrontQIR`). They
have the values of `lcrS` and `lcrLo` (`lcrSQ_spec`), and so has `a` (`lcrA_congr`), which is all that the
proofs use of them.
-/
module

public import Mathri.Log.F64.CR.FastRed
public import Mathri.Log.F64.AnyMode.CrKer
public import Mathri.Log.F64.AnyMode.CrSpec
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `CH = 1`, `CL = 0`. -/
def LFBase2 (P : LFWords) : Prop := P.wCH = 0x3ff0000000000000 ∧ P.wCL = 0

/-- `s`, without the product by `1` in base 2 (`two`). -/
noncomputable def lcrSQ (m : Mode) (two : Bool) (P : LFWords) (x : Binary64) : Binary64 :=
  if two then ExecFloat.Binary.add (cvt64M m (lfK x)) (l64Tab P.Lh (lfI x)) m else lcrS m P x

/-- `lo`, without the product by `0` in base 2. -/
noncomputable def lcrLoQ (m : Mode) (two : Bool) (P : LFWords) (x : Binary64) : Binary64 :=
  if two then l64Tab P.Ll (lfI x) else lcrLo m P x

/-- They have the values of `s` and `lo`. -/
theorem lcrSQ_spec (m : Mode) {two : Bool} {P : LFWords} (h2 : two = true → LFBase2 P) {L : ℝ}
    {x : Binary64} {k : ℤ} {r : ℝ} (h : LFRed P L x k r) :
    Fin64 (lcrSQ m two P x) ∧ val (lcrSQ m two P x) = val (lcrS m P x) ∧
      Fin64 (lcrLoQ m two P x) ∧ val (lcrLoQ m two P x) = val (lcrLo m P x) ∧
      Fin64 (lcrLo m P x) ∧ |val (lcrLo m P x)| ≤ 1 := by
  obtain ⟨-, -, fs, vs, fl, hlo⟩ := lcr_vals m h
  have hsb := h.hsb
  have bl : |val (lcrLo m P x)| ≤ 1 := by
    have hll : |val (lfLo P x)| ≤ |val (lfS P x)| / 2 ^ 30 := by
      rcases h.hs with ⟨s0, l0, -⟩ | ⟨-, l1, -⟩
      · rw [s0, l0]; simp
      · exact l1
    have := abs_sub_abs_le_abs_sub (val (lcrLo m P x)) (val (lfLo P x))
    linarith only [this, hlo, hll, hsb]
  cases two
  · simp only [lcrSQ, lcrLoQ, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fs, trivial, fl, trivial, fl, bl⟩
  obtain ⟨e1, e2⟩ := h2 rfl
  have hkk := h.hk
  have hk1 := h.hk1
  have hk2 := h.hk2
  obtain ⟨fk, vk⟩ := cvt64M_small m (a := lfK x) (by omega)
  have vk' : val (cvt64M m (lfK x)) = (k : ℝ) + 1024 := by rw [vk]; exact_mod_cast hkk
  obtain ⟨ch, cl, lh, ll, fCH, vCH, fCL, vCL, fLh, vLh, fLl, vLl, -, -, -, -, -, hS, -⟩ := h.parts
  obtain ⟨-, w1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨-, w0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  have w0' : val (d64 P.wCL) = 0 := by rw [e2]; simpa using w0
  rw [e1, w1] at vCH
  push_cast at vCH
  subst vCH
  rw [mul_one] at hS
  have big : ∀ {y : ℝ}, |y| ≤ 1100 → |y| ≤ 2 ^ (1023 : ℤ) := fun h => (h.trans (by norm_num)).trans
    (show (2 : ℝ) ^ (13 : ℤ) ≤ 2 ^ (1023 : ℤ) from zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  simp only [lcrSQ, lcrLoQ, ↓reduceIte]
  obtain ⟨f1, v1⟩ := addM_exact m fk fLh (by rw [vk', vLh, ← hS]; exact big hsb)
    (by rw [vk', vLh, ← hS]; exact onGrid_val h.fs)
  refine ⟨f1, by rw [v1, vk', vLh, vs, hS], fLl, ?_, fl, bl⟩
  have hz : val (cvt64M m (lfK x)) * val (d64 P.wCL) + val (l64Tab P.Ll (lfI x)) =
      val (l64Tab P.Ll (lfI x)) := by
    rw [w0', mul_zero, zero_add]
  have g := onGrid_val fLl
  have bL : |val (l64Tab P.Ll (lfI x))| ≤ 2 ^ (1023 : ℤ) := by
    have hL1 := h.parts
    obtain ⟨_, cl', _, ll', -, -, -, v1', -, -, -, v2', -, -, -, -, h4, -⟩ := hL1
    rw [w0'] at v1'
    rw [v2']
    rw [← v1', mul_zero, add_zero] at h4
    exact big (h4.trans (by norm_num))
  obtain ⟨-, v2⟩ := fmaM_val m fk fCL fLl (by rw [hz]; exact bL)
  rw [hz, roundAtM_of_onGrid m g] at v2
  exact v2.symm

/-- `a` depends only on the value of `lo`. -/
theorem lcrA_congr (m : Mode) {e : Bool} {P : LFWords} {v t lo lo' : Binary64} {c0h c0l : ℝ}
    (fv : Fin64 v) (ft : Fin64 t) (fl : Fin64 lo) (fl' : Fin64 lo') (hl : val lo' = val lo)
    (fc : Fin64 (d64 P.c0h)) (vc : val (d64 P.c0h) = c0h) (fcl : Fin64 (d64 P.c0l))
    (vcl : val (d64 P.c0l) = c0l) (hv : |val v| ≤ 1) (ht : |val t| ≤ 1) (hlb : |val lo| ≤ 1)
    (hc : |c0h| ≤ 2) (hcl : |c0l| ≤ 1) :
    Fin64 (lcrA m e P v lo' t) ∧ val (lcrA m e P v lo' t) = val (lcrA m e P v lo t) := by
  cases e
  swap
  · exact ⟨fl', hl⟩
  simp only [lcrA, Bool.false_eq_true, ↓reduceIte]
  have big : ∀ {y : ℝ}, |y| ≤ 2 ^ 13 → |y| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f1, r1⟩ := lcr_fma m (A := 1) (B := 2) (C := 1) fv fc (neg_fin ft) hv (by rw [vc]; exact hc)
    (by rw [val_neg ft, abs_neg]; exact ht) (by norm_num)
  have bm : ∀ {z : Binary64}, val z = val lo → |val v * val (d64 P.c0l) + val z| ≤ 2 := fun hz => by
    have h1 := abs_add_le (val v * val (d64 P.c0l)) (val lo)
    rw [abs_mul, vcl] at h1
    have h2 := mul_le_mul hv hcl (abs_nonneg _) zero_le_one
    rw [hz, vcl]
    linarith only [h1, h2, hlb]
  obtain ⟨f2, v2⟩ := fmaM_val m fv fcl fl (big ((bm rfl).trans (by norm_num)))
  obtain ⟨f2', v2'⟩ := fmaM_val m fv fcl fl' (big ((bm hl).trans (by norm_num)))
  have e2 : val (ExecFloat.Binary.fma v (d64 P.c0l) lo' m) = val (ExecFloat.Binary.fma v (d64 P.c0l) lo m) := by
    rw [v2, v2', hl]
  have b1 : |val (ExecFloat.Binary.fma v (d64 P.c0h) (-t) m)| ≤ 8 := by
    have h1 := abs_add_le (val v * val (d64 P.c0h)) (val (-t))
    rw [abs_mul, vc, val_neg ft, abs_neg] at h1
    have h2 := mul_le_mul hv hc (abs_nonneg _) zero_le_one
    have := (r1.abs_le (X := 3) (by rw [vc, val_neg ft]; linarith only [h1, h2, ht])).2
    linarith only [this]
  have b2 : |val (ExecFloat.Binary.fma v (d64 P.c0l) lo m)| ≤ 8 := by
    have r2 := lcr_rnd m (val v * val (d64 P.c0l) + val lo)
    rw [← v2] at r2
    have := (r2.abs_le (bm rfl)).2
    linarith only [this]
  have b3 := abs_add_le (val (ExecFloat.Binary.fma v (d64 P.c0h) (-t) m))
    (val (ExecFloat.Binary.fma v (d64 P.c0l) lo m))
  obtain ⟨-, v3⟩ := addM_spec m f1 f2 (big (b3.trans (by linarith only [b1, b2])))
  obtain ⟨f3', v3'⟩ := addM_spec m f1 f2' (big (by rw [e2]; exact b3.trans (by linarith only [b1, b2])))
  exact ⟨f3', by rw [v3, v3', e2]⟩

/-- The front of a base in the mode `m` with these `s` and `a`, `x ≠ 1`. -/
theorem lcrFrontQ (m : Mode) {two e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (h2 : two = true → LFBase2 P) {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x)
    (h1 : val x ≠ 1) :
    LCRFront L (lcrV m P x) (lcrSQ m two P x) (lcrT m e P (lcrV m P x))
      (lcrA m e P (lcrV m P x) (lcrLoQ m two P x) (lcrT m e P (lcrV m P x))) (Real.log (val x) / L) ∧
    val (lcrV m P x) * val (lcrV m P x) ≤
      |val (lcrSQ m two P x) + val (lcrT m e P (lcrV m P x))| * L / 44 := by
  have F : LCRFront L (lcrV m P x) (lcrS m P x) (lcrT m e P (lcrV m P x))
      (lcrA m e P (lcrV m P x) (lcrLo m P x) (lcrT m e P (lcrV m P x))) (Real.log (val x) / L) := by
    cases e
    · exact (lcrLg_front m hP hx hn h1).1
    · have h := he rfl
      subst h
      rw [div_one]
      exact (lcrLn_front m hP hx hn h1).1
  have hW := lcrFront_hvM m hP he hx hn h1 F.hM0
  obtain ⟨⟨_, _, _, _, c0h, c0l, hI⟩, -⟩ := hP
  obtain ⟨-, -, -, -, -, -, -, -, hcl, hc0, hc1⟩ := lfBase_spec hI.base hI.hL
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨-, d3⟩, d4⟩ := hd
  obtain ⟨fc, vc⟩ := of_decodes d3
  obtain ⟨fcl, vcl⟩ := of_decodes d4
  obtain ⟨k, r, hr⟩ := lfRed_spec hI hx hn
  obtain ⟨fs, vs, fl, vl, fl0, bl⟩ := lcrSQ_spec m h2 hr
  obtain ⟨fa, va⟩ := lcrA_congr m (e := e) (P := P) F.fv F.ft fl0 fl vl fc vc fcl vcl
    (F.hv.trans (by norm_num)) F.htb bl (by rw [abs_of_nonneg (by linarith only [hc0])]; linarith only [hc1])
    (hcl.trans (by norm_num))
  rw [vs]
  exact ⟨⟨F.fv, fs, F.ft, fa, F.hv, by rw [vs]; exact F.hsg, by rw [vs]; exact F.hsb, F.htb,
    by rw [vs]; exact F.hts, by rw [vs]; exact F.hM0, by rw [vs]; exact F.hvM, by rw [vs, va]; exact F.ha,
    by rw [vs, va]; exact F.hY⟩, hW⟩

/-! ## The program -/

/-- The front, on `x` on top of the context: `lfFrontIR`, in base 2 without the products. -/
def lfFrontQIR (two : Bool) (P : LFWords) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t) :
    Exp (.f64 :: Γ) t :=
  -- ix: [x]
  .note (.rem "x = 2^kk * z, z near 1; iw = table index, v = z*R[iw] - 1, small") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, x]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x]
  (.let_ "iw" (.shr (v# 1) 45)
  -- v: [iw, kk, u, ix, x]
  (.let_ "v" (.fma64 (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52))
        (.word 0x4000000000000000#64)))
      (l64TabIR P.R (v# 0)) (.f64 wMOne64))
  -- kf: [v, iw, kk, u, ix, x]
  (.note (.rem (if two then "s + lo = kk - log2(R[iw]), from the tables"
      else "s + lo = kk * log(2) - log(R[iw]), from the tables, in the result's base")) <|
   .let_ "kf" (.cvt64 (v# 2))
  -- s: [kf, v, iw, kk, u, ix, x]
  (.let_ "s" (if two then .add64 (v# 0) (l64TabIR P.Lh (v# 2))
      else .fma64 (v# 0) (.f64 P.wCH) (l64TabIR P.Lh (v# 2)))
  -- lo: [s, kf, v, iw, kk, u, ix, x]
  (.let_ "lo" (if two then l64TabIR P.Ll (v# 3)
      else .fma64 (v# 1) (.f64 P.wCL) (l64TabIR P.Ll (v# 3)))
  -- [lo, s, kf, v, iw, kk, u, ix, x]
  body)))))))

theorem lfFrontQIR_evalM (two : Bool) (P : LFWords) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t)
    (x : Binary64) (ρ : Env Γ) :
    (lfFrontQIR two P body).evalM m pool (.cons x ρ) = body.evalM m pool
      (.cons (lcrLoQ m two P x) (.cons (lcrSQ m two P x) (.cons (cvt64M m (lfK x)) (.cons (lcrV m P x)
        (.cons (lfI x) (.cons (lfK x)
          (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd)
          (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x ρ))))))))) := by
  cases two <;>
  · simp only [lfFrontQIR, l64TabIR, Exp.evalM, Env.get, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem lfFrontQIR_eval (two : Bool) (P : LFWords) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t)
    (x : Binary64) (ρ : Env Γ) :
    (lfFrontQIR two P body).evalP pool (.cons x ρ) = body.evalP pool
      (.cons (lcrLoQ .nearest two P x) (.cons (lcrSQ .nearest two P x) (.cons (cvt64F (lfK x))
        (.cons (lfV P x) (.cons (lfI x) (.cons (lfK x)
          (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd)
          (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x ρ))))))))) := by
  cases two <;>
  · simp only [lfFrontQIR, l64TabIR, Exp.evalP, Env.get, Bool.false_eq_true, ↓reduceIte]
    rfl

end Mathri.Log
