/-
The binary64 kernel of `powf_cr` (`Mathri.Pow.F32.CR.Fma.FastFn`) for the other binary32 powers and tiers:
on `(y, w, kt)`, where `kt + log2(1 + w)` stands for a real `L` (`InK`) and the exponent `X` is next to `y·L`,
with the polynomials of a tier `S` (`Mathri.Pow.F32.FastTier`),

    g = fma(w², Q(w), fma(w, C1, kt)),  t = y·g,  E = fma(T, r·P(r), T) ≈ 2^t

within `ρ·E` of `2^X` where the test of the range passes (`fk_spec`). `fkKIR` is the program, with what
follows from `E` as a parameter; `endCR`, `endPN` and `endIN` are the three ends: `E` rounded, behind the
rounding test or not, and its two binary32 neighbours.
-/
module

public import Mathri.Pow.F32.FastTier
public import Mathri.Pow.F32.CR.Fma.FastRed
public import Mathri.Pow.F32.CR.Fma.FastGate
public import Mathri.Pow.Spec
import Mathri.Pow.F32.CR.Fma.FastExp
import Mathri.F32.EFT
import Mathri.F64.Err
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Lite (Poly ltL)
open Mathri.Exp2 (p0TabOK)

set_option exponentiation.threshold 2000

/-- `kt + log2(1 + w)` stands for `L`. -/
structure InK (L : ℝ) (w kt : Binary64) : Prop where
  fw : Fin64 w
  fk : Fin64 kt
  hw : |val w| ≤ 1 / 256
  wL : |val w| ≤ 11 / 10 * |L|
  L0 : 1 / 2 ^ 30 ≤ |L|
  hL : |L| ≤ 130
  err : |val kt + Real.logb 2 (1 + val w) - L| ≤ 5 / 2 ^ 53 * |L|

theorem In.toK {X : ℝ} {w kt : Binary64} (H : In X w kt) (hX : |Real.logb 2 X| ≤ 128) :
    InK (Real.logb 2 X) w kt :=
  ⟨H.fw, H.fk, H.hw, H.wL, le_trans (by norm_num) H.L0, hX.trans (by norm_num),
    H.err.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

/-! ## The logarithm -/

theorem fkL_spec {S : Poly} {κ ε L : ℝ} (hS : TierOK S κ ε) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 16)
    {w kt : Binary64} (H : InK L w kt) :
    Fin64 (ltL S w kt) ∧ |val (ltL S w kt) - L| ≤ (11 / 10 * κ + 8 / 2 ^ 53) * |L| := by
  obtain ⟨fr, fs, hr, hrL, hL0, hL, err⟩ := H
  obtain ⟨fQ, bQ, eQ⟩ := hS.q w fr hr
  have r0 := abs_nonneg (val w)
  have l0 := abs_nonneg L
  have sq0 := sq_nonneg (val w)
  have sq1 : val w ^ 2 ≤ 11 / 2560 * |L| := by
    rw [← sq_abs, sq]
    refine (mul_le_mul hr hrL r0 (by norm_num)).trans ?_
    linarith only [l0]
  have eK := eQ.trans (mul_le_mul_of_nonneg_left hrL hκ0)
  have eK' := eQ.trans (mul_le_mul hκ hrL r0 (by norm_num))
  have el := Mathri.Real.abs_logb2_one_add_le hr
  have hC : Fin64 (d64 Mathri.Pow.F64.Fs.wC1h) ∧ val (d64 Mathri.Pow.F64.Fs.wC1h) =
      3248660424278399 / 2251799813685248 := by
    have := of_decodes (w := Mathri.Pow.F64.Fs.wC1h) (q := 3248660424278399 / 2251799813685248)
      (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have bs : |val kt| ≤ 200 := by
    have a := abs_le_of_sub err
    have b := abs_sub (val kt + Real.logb 2 (1 + val w)) (Real.logb 2 (1 + val w))
    rw [add_sub_cancel_right] at b
    linarith only [a, b, el, hr, hL]
  -- `fma(w, C1, kt)`
  obtain ⟨f1, e1, -⟩ := rn_fma fr hC.1 fs hr (B := 2)
    (by rw [hC.2, abs_of_pos (by norm_num)]; norm_num) bs (by norm_num)
  have e1 := weaken_η e1
  rw [hC.2] at e1
  have p2 := pm (le_of_eq (abs_of_nonneg sq0) : |val w ^ 2| ≤ val w ^ 2) bQ
  have b1 : |val w * (3248660424278399 / 2251799813685248) + val kt| ≤ 1004 / 1000 * |L| := by
    have a := abs_add_le (val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * val (S.Q w (w * w)) -
      Real.logb 2 (1 + val w)) ((val kt + Real.logb 2 (1 + val w) - L) + (L - val w ^ 2 * val (S.Q w (w * w))))
    have b := abs_add_le (val kt + Real.logb 2 (1 + val w) - L) (L - val w ^ 2 * val (S.Q w (w * w)))
    have c := abs_sub L (val w ^ 2 * val (S.Q w (w * w)))
    rw [show val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * val (S.Q w (w * w)) -
      Real.logb 2 (1 + val w) + ((val kt + Real.logb 2 (1 + val w) - L) +
        (L - val w ^ 2 * val (S.Q w (w * w)))) =
      val w * (3248660424278399 / 2251799813685248) + val kt by ring] at a
    linarith only [a, b, c, p2, eK', err, sq1, l0]
  -- `w²`
  obtain ⟨f2, e2, -⟩ := rn_mul fr fr hr hr (by norm_num)
  have e2 := weaken_η e2
  rw [← sq, abs_of_nonneg sq0] at e2
  have b2 : |val (w * w)| ≤ 1 := by
    have := abs_le_of_sub e2
    rw [abs_of_nonneg sq0] at this
    have sq2 : val w ^ 2 ≤ (1 / 256) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ r0 hr 2
    linarith only [this, sq2]
  have m := pm e2 bQ
  -- the last FMA
  unfold ltL
  generalize ExecFloat.Binary.fma w (d64 Mathri.Pow.F64.Fs.wC1h) kt = p at *
  have bp := abs_le_of_sub e1
  obtain ⟨f3, e3, -⟩ := rn_fma f2 fQ f1 b2 (B := 1) (by linarith only [bQ]) (C := 200)
    (by linarith only [bp, b1, hL]) (by norm_num)
  have e3 := weaken_η e3
  refine ⟨f3, ?_⟩
  generalize val (ExecFloat.Binary.fma (w * w) (S.Q w (w * w)) p) = ℓ at *
  generalize val (S.Q w (w * w)) = q at *
  have a1 := abs_add_le (val (w * w) * q) (val p)
  have a2 := abs_add_le ((val (w * w) - val w ^ 2) * q) (val w ^ 2 * q)
  rw [show (val (w * w) - val w ^ 2) * q + val w ^ 2 * q = val (w * w) * q by ring] at a2
  have t1 := abs_add_le (ℓ - (val (w * w) * q + val p)) (((val (w * w) - val w ^ 2) * q +
    (val p - (val w * (3248660424278399 / 2251799813685248) + val kt))) +
      ((val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * q - Real.logb 2 (1 + val w)) +
        (val kt + Real.logb 2 (1 + val w) - L)))
  have t2 := abs_add_le ((val (w * w) - val w ^ 2) * q + (val p - (val w * (3248660424278399 /
    2251799813685248) + val kt))) ((val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * q -
      Real.logb 2 (1 + val w)) + (val kt + Real.logb 2 (1 + val w) - L))
  have t3 := abs_add_le ((val (w * w) - val w ^ 2) * q)
    (val p - (val w * (3248660424278399 / 2251799813685248) + val kt))
  have t4 := abs_add_le (val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * q -
    Real.logb 2 (1 + val w)) (val kt + Real.logb 2 (1 + val w) - L)
  rw [show ℓ - (val (w * w) * q + val p) + (((val (w * w) - val w ^ 2) * q +
    (val p - (val w * (3248660424278399 / 2251799813685248) + val kt))) +
      ((val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * q - Real.logb 2 (1 + val w)) +
        (val kt + Real.logb 2 (1 + val w) - L))) = ℓ - L by ring] at t1
  rw [add_mul]
  rw [show κ * (11 / 10 * |L|) = 11 / 10 * κ * |L| by ring] at eK
  linarith only [t1, t2, t3, t4, a1, a2, m, p2, e3, e1, b1, bp, err, eK, sq1, hL0, l0]

/-! ## The kernel -/

/-- What `E` is good for. -/
structure EOK (ρ X : ℝ) (e : Binary64) : Prop where
  fin : Fin64 e
  lo : (2 : ℝ) ^ (-126 : ℤ) ≤ val e
  hi : val e ≤ 2 ^ (127 : ℤ)
  err : |val e - (2 : ℝ) ^ X| ≤ ρ * val e

/-- `2^d` near `1`. -/
private theorem pow_near {d : ℝ} (h : |d| ≤ 1 / 256) : |(2 : ℝ) ^ d - 1| ≤ 696 / 1000 * |d| := by
  have g := Real.log_two_lt_d9
  have g0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have d0 := abs_nonneg d
  have a : |d * Real.log 2| ≤ 6932 / 10000 * |d| := by
    rw [abs_mul, abs_of_pos g0, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [g]) d0
  have b := Real.abs_exp_sub_one_sub_id_le (x := d * Real.log 2) (a.trans (by linarith only [h]))
  rw [← Mathri.Real.two_rpow_eq, ← sq_abs, sq] at b
  have c := mul_le_mul (a.trans (by linarith only [h] : _ ≤ (28 / 10000 : ℝ))) a (abs_nonneg _) (by norm_num)
  have e := abs_add_le ((2 : ℝ) ^ d - 1 - d * Real.log 2) (d * Real.log 2)
  rw [sub_add_cancel] at e
  linarith only [a, b, c, e, d0]

/-- From `L` and `2^t` to `2^X`. -/
private theorem comb {L Y g t e κ ε ρ X : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 16) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2 ^ 17) (hρ : 100 * κ + 102 / 100 * ε + 1 / 2 ^ 42 ≤ ρ) (hX : |X - Y * L| ≤ 1 / 2 ^ 45)
    (hg : |g - L| ≤ (11 / 10 * κ + 8 / 2 ^ 53) * |L|)
    (ht : |t - Y * g| ≤ 1 / 9007199254740992 * |Y * g| + 1 / 2 ^ 200) (t1 : |t| ≤ 127) (e0 : 0 ≤ e)
    (he : |e - (2 : ℝ) ^ t| ≤ (101 / 100 * ε + 3 / 2 ^ 53) * e) : |e - (2 : ℝ) ^ X| ≤ ρ * e := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 11 / 10 * κ + 8 / 2 ^ 53 := ⟨_, rfl⟩
  rw [← hγ] at hg
  have γ1 : γ ≤ 1 / 50000 := by rw [hγ]; linarith only [hκ]
  have a : |Y * g - Y * L| ≤ γ * |Y * L| := by
    rw [← mul_sub, abs_mul, abs_mul Y L]
    have := mul_le_mul_of_nonneg_left hg (abs_nonneg Y)
    linarith only [this]
  have a' := a.trans (mul_le_mul_of_nonneg_right γ1 (abs_nonneg _))
  have b := abs_le_of_sub a'
  have c := abs_sub_abs_le_abs_sub (Y * g) t
  rw [abs_sub_comm] at c
  have c2 := abs_sub_abs_le_abs_sub (Y * L) (Y * g)
  rw [abs_sub_comm] at c2
  have yL : |Y * L| ≤ 12701 / 100 := by linarith only [a', b, c, c2, ht, t1]
  have γ0 : 0 ≤ γ := by rw [hγ]; positivity
  have m := a.trans (mul_le_mul_of_nonneg_left yL γ0)
  have d1 := abs_add_le (X - Y * L) ((Y * L - Y * g) + (Y * g - t))
  have d2 := abs_add_le (Y * L - Y * g) (Y * g - t)
  rw [show X - Y * L + ((Y * L - Y * g) + (Y * g - t)) = X - t by ring] at d1
  rw [abs_sub_comm (Y * L), abs_sub_comm (Y * g) t] at d2
  have d : |X - t| ≤ 140 * κ + 14 / 10 / 2 ^ 43 := by
    rw [hγ] at m
    linarith only [d1, d2, m, hX, ht, a', yL, b, hκ0]
  have n := pow_near (d := X - t) (d.trans (by linarith only [hκ]))
  have p := Mathri.Real.two_rpow_pos t
  have q : (2 : ℝ) ^ X - (2 : ℝ) ^ t = (2 : ℝ) ^ t * ((2 : ℝ) ^ (X - t) - 1) := by
    rw [mul_sub, ← Mathri.Real.two_rpow_add, mul_one]; congr 2; ring
  have r := pm (abs_of_pos p).le (n.trans (mul_le_mul_of_nonneg_left d (by norm_num)))
  rw [← q] at r
  have he' := he.trans (mul_le_mul_of_nonneg_right (by linarith only [hε] : _ ≤ (1 / 100000 : ℝ)) e0)
  have T : (2 : ℝ) ^ t ≤ 100001 / 100000 * e := by linarith only [(abs_le.1 he').1]
  have r2 := r.trans (mul_le_mul_of_nonneg_right T (by positivity))
  have s := abs_sub (e - (2 : ℝ) ^ t) ((2 : ℝ) ^ X - (2 : ℝ) ^ t)
  rw [sub_sub_sub_cancel_right] at s
  have k1 := mul_nonneg hκ0 e0
  have k2 := mul_nonneg hε0 e0
  have k3 := mul_le_mul_of_nonneg_right hρ e0
  linarith only [r2, s, he, e0, k1, k2, k3]

/-- **The kernel**, where the test of the range passes. -/
theorem fk_spec {T : List (BitVec 64)} (hT : p0TabOK T = true) {S : Poly} {κ ε ρ L X : ℝ} (hS : TierOK S κ ε)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 16) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 17)
    (hρ : 100 * κ + 102 / 100 * ε + 1 / 2 ^ 42 ≤ ρ) {y w kt : Binary64} (H : InK L w kt) (fy : Fin64 y)
    (hy : |val y| ≤ 2 ^ (128 : ℤ)) (hX : |X - val y * L| ≤ 1 / 2 ^ 45)
    (h : fkRange (y * ltL S w kt) = true) : EOK ρ X (fkEP S.P (fkExp T) (y * ltL S w kt)) := by
  obtain ⟨fg, eg⟩ := fkL_spec hS hκ0 hκ H
  generalize ltL S w kt = g at *
  have hgb : |val g| ≤ 131 := by
    have a := abs_le_of_sub eg
    have b := mul_le_mul_of_nonneg_right (by linarith only [hκ] : 11 / 10 * κ + 8 / 2 ^ 53 ≤ (1 / 1000 : ℝ))
      (abs_nonneg L)
    linarith only [a, b, H.hL]
  have ft : Fin64 (y * g) := mul_fin fy fg ((pm hy hgb).trans (by
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (136 : ℤ) ≤ 1023))
    norm_num))
  have et := roundAt_err (val y * val g)
  rw [← mul_val ft] at et
  obtain ⟨f, e1, e2, t1, e3⟩ := fkEP_spec hT hS.p hε ft (of_decide_eq_true h)
  exact ⟨f, e1, e2, comb hκ0 hκ hε0 hε hρ hX eg (weaken_η et) t1 ((two_zpow_pos _).le.trans e1) e3⟩

/-! ## The program -/

/-- The kernel on `[kt, w, y, …]`, `f` on `[E, …]` where the test of the range passes, `d` elsewhere. -/
def fkKIR (S : Poly) (E : List (BitVec 64)) {τ : Ty} (f : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) τ)
    (d : ∀ {Γ : List Ty}, Exp Γ τ) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) τ :=
  -- w2: [kt, w, y]; t: [w2, kt, w, y]; v: [t, w2, kt, w, y]; n: [v, t, …]
  .let_ (.mul64 (v# 1) (v# 1))
  (.let_ (.mul64 (v# 3) (.fma64 (v# 0) (S.QIR (v# 2) (v# 0)) (.fma64 (v# 2) (.f64 Mathri.Pow.F64.Fs.wC1h) (v# 1))))
  (.let_ (.add64 (v# 0) (.f64 wS))
  (.let_ (.bits64 (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 0x42c7ffffffffc180#64)) (.word 32256#64))
    -- r: [n, v, t, …]; Tn: [r, n, v, t, …]; E: [Tn, r, n, v, t, …]
    (.let_ (.sub64 (v# 2) (.sub64 (v# 1) (.f64 wS)))
    (.let_ (.ofBits64 (.iadd (.shl (v# 1) 45) (.table E (.trunc (.and (v# 1) (.word 127#64))))))
    (.let_ (.fma64 (v# 0) (.mul64 (v# 1) (S.PIR (v# 1))) (v# 0)) f)))
    d))))

theorem fkKIR_eval (S : Poly) (E : List (BitVec 64)) {τ : Ty} {f : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) τ}
    {d : ∀ {Γ : List Ty}, Exp Γ τ} {pool : Nat → Binary32} {F : Binary64 → τ.denote} {D : τ.denote}
    (hf : ∀ {Γ : List Ty} (e : Binary64) (ρ : Env Γ), f.evalP pool (.cons e ρ) = F e)
    (hd : ∀ {Γ : List Ty} (ρ : Env Γ), d.evalP pool ρ = D) {Γ : List Ty} (y w kt : Binary64) (ρ : Env Γ) :
    (fkKIR S E (@f) (@d)).evalP pool (.cons kt (.cons w (.cons y ρ))) =
      if fkRange (y * ltL S w kt) = true then F (fkEP S.P E (y * ltL S w kt)) else D := by
  simp only [fkKIR, Exp.evalP, Env.get, S.evQ, S.evP, hf, hd]
  rfl

/-- `E` rounded, and the flag of the rounding test. -/
def endCR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f32, .u64]) :=
  .tcons (.rnd (v# 0)) (.tcons (.ite (.ult (.word 65536#64) (.and (.iadd (.bits64 (v# 0))
    (.word 0x10008000#64)) (.word 0x1fffffff#64))) (.word 0#64) (.word 1#64)) .tnil)

/-- `E` rounded. -/
def endPN {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f32, .u64]) :=
  .tcons (.rnd (v# 0)) (.tcons (.word 0#64) .tnil)

/-- The neighbours of `E`, and the flag of their test. -/
def endIN {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f32, .f32, .u64]) :=
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word 0xffffffffe0000000#64))
  (.tcons (.rnd (.ofBits64 (v# 0))) (.tcons (.rnd (.ofBits64 (.iadd (v# 0) (.word 0x20000000#64))))
    (.tcons (.ite (.ult (.word 65536#64) (.and (.iadd (v# 1) (.word 0x8000#64)) (.word 0x1fffffff#64)))
      (.word 0#64) (.word 1#64)) .tnil))))

/-- Off the range. -/
def off1 {Γ : List Ty} : Exp Γ (.tup [.f32, .u64]) := .tcons (.f32 0) (.tcons (.word 1#64) .tnil)
def off2 {Γ : List Ty} : Exp Γ (.tup [.f32, .f32, .u64]) :=
  .tcons (.f32 0) (.tcons (.f32 0) (.tcons (.word 1#64) .tnil))

/-- The flag of `endIN`. -/
def fkFlagI (e : Binary64) : BitVec 64 :=
  if decide ((65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) + 0x8000#64) &&&
    0x1fffffff#64).toNat) then 0#64 else 1#64

private theorem flag_zero {a : Prop} [Decidable a] (h : (if a then 0#64 else 1#64) = 0#64) : a := by
  split_ifs at h with h1
  · exact h1
  · exact absurd h (by decide)

/-- `E` rounded is `RN(2^X)`. -/
theorem endCR_spec {X : ℝ} {e : Binary64} (H : EOK (1 / 2 ^ 38) X e) (h : fkFlag e = 0#64) :
    |(2 : ℝ) ^ X| < ovf32 ∧ F32.Fin32 (rndF e) ∧ F32.val (rndF e) = Model.roundAt F32.fmt ((2 : ℝ) ^ X) := by
  have gt := gate_spec H.fin H.lo H.err (of_decide_eq_true (flag_zero h))
  have e0 : 0 < val e := (two_zpow_pos _).trans_le H.lo
  obtain ⟨fz, vz⟩ := rnd_spec H.fin (by rw [abs_of_pos e0]; exact H.hi)
  refine ⟨?_, fz, by rw [vz, gt]⟩
  rw [abs_of_pos (Mathri.Real.two_rpow_pos _), ovf32_def]
  have a := (abs_le.1 H.err).1
  have b := H.hi
  rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 by norm_cast] at b
  linarith only [a, b]

/-- `E` rounded is within `2^p` ulp of `2^X`. -/
theorem endPN_spec {ρ X : ℝ} {p : ℤ} {e : Binary64} (H : EOK ρ X e)
    (hp : (0 ≤ p ∧ ρ ≤ 1 / 2 ^ 26) ∨ (ρ ≤ 1 / 128 ∧ 102 / 100 * (ρ + 1 / 2 ^ 23) ≤ 2 ^ p / 2 ^ 24)) :
    Close32 (rndF e) ((2 : ℝ) ^ X) p := by
  have e0 : 0 < val e := (two_zpow_pos _).trans_le H.lo
  obtain ⟨fz, vz⟩ := rnd_spec H.fin (by rw [abs_of_pos e0]; exact H.hi)
  refine .inl ⟨fz, ?_⟩
  rw [vz]
  have V0 := Mathri.Real.two_rpow_pos X
  have hu := F32.ulp_ge ((2 : ℝ) ^ X)
  rw [abs_of_pos V0, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  have he := H.err
  generalize (2 : ℝ) ^ X = V at *
  rcases hp with ⟨h0, h1⟩ | ⟨h1, h2⟩
  · have e1 := he.trans (mul_le_mul_of_nonneg_right h1 e0.le)
    have a := (abs_le.1 e1).2
    refine (F32.faithful (by linarith only [e1, a, hu, V0])).trans ?_
    have u0 : 0 ≤ F32.ulp V := le_trans (by positivity) hu
    exact le_mul_of_one_le_left u0 (one_le_zpow₀ (by norm_num) h0)
  · have a := (abs_le.1 (he.trans (mul_le_mul_of_nonneg_right h1 e0.le))).2
    have r := (Model.abs_roundAt_sub_le F32.fmt (val e)).trans (F32.halfUlp_le (val e))
    rw [F32.u_eq, abs_of_pos e0] at r
    have hη : F32.η ≤ val e / 2 ^ 24 := by
      rw [F32.η_eq]
      refine le_trans ?_ (div_le_div_of_nonneg_right H.lo (by norm_num))
      norm_num
    have t := abs_sub_le (Model.roundAt F32.fmt (val e)) (val e) V
    have ρ0 : 0 ≤ ρ := by
      by_contra hc
      have := mul_neg_of_neg_of_pos (not_le.1 hc) e0
      linarith only [this, he, abs_nonneg (val e - V)]
    have eV : val e ≤ 101 / 100 * V := by linarith only [a, V0]
    have k1 := mul_le_mul_of_nonneg_left eV (by positivity : 0 ≤ ρ + 1 / 2 ^ 23)
    have k2 := mul_le_mul_of_nonneg_right h2 V0.le
    have k3 := mul_le_mul_of_nonneg_left hu (two_zpow_pos p).le
    have k4 := mul_nonneg ρ0 V0.le
    linarith only [t, r, hη, he, k1, k2, k3, k4, V0]

/-- The neighbours enclose `2^X`. -/
theorem endIN_spec {X : ℝ} {e : Binary64} (H : EOK (1 / 2 ^ 38) X e) (h : fkFlagI e = 0#64) :
    F32.EnclX (fkEnds e).1 (fkEnds e).2 ((2 : ℝ) ^ X) :=
  ends_spec H.fin H.lo H.hi H.err (of_decide_eq_true (flag_zero h))

end Mathri.Pow.F32.Fast
