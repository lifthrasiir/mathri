/-
The core of the binary32 `exp2` kernel with FMA (`e2CoreFmaIR`), shared by the `p0` programs of
`exp2f` and `expf`: as `Mathri.Exp2.e2CoreIR`, with Horner's scheme one FMA per step and the last
step `te·q + te` one FMA,

    q = r·fma(r, fma(r, fma(r, fma(r, c5, c4), c3), c2), c1)
    y = fma(te, q, te)

In any rounding mode `m` (`e2CoreFmaM`), from a word holding `k` and a finite `r` with
`|r| ≤ 1/63`, the result is within `2^-46·2^(k/64 + r)` of `2^(k/64 + r)` (`e2CoreFmaM_spec`), the
bound of the FMA-free `e2CoreM_spec`, under the same obligations.
-/
module

public import Mathri.Exp2.F32.Fn
public import Mathri.Exp2.F32.Kernel
public import Mathri.Exp2.F32.AnyMode.Err
public import Mathri.F64.Mode
import Mathri.Exp2.F32.P0.Err
import Mathri.Exp2.F32.Red
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The core of the kernel with FMA, in a context `[sb, r, …]`. -/
def e2CoreFmaIR (W : E2Words) {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) .f64 :=
  -- te: context [sb, r, …]
  .note (.rem "te = 2^(k/64) = T[k mod 64] * 2^floor(k/64), k being the low bits of sb.") <|
  .let_ "te" (.mul64 (.ofBits64 (.table "" W.T (.trunc (v# 0))))
      (.ofBits64 (.iadd (.shl (.shr (v# 0) 6) 52) (.word wBias))))
  -- q: context [te, sb, r, ...]
  (.note (.rem "q = r*(c1 + ... + c5*r^4) by Horner with") <|
    .note (.rem "FMA, approximately 2^r - 1; y = te + te*q.") <|
    .let_ "q" (.mul64 (v# 2)
      (.fma64 (v# 2) (.fma64 (v# 2) (.fma64 (v# 2) (.fma64 (v# 2) (.f64 W.wC5) (.f64 W.wC4))
        (.f64 W.wC3)) (.f64 W.wC2)) (.f64 W.wC1)))
    -- y: context [q, te, ...]
    (.fma64 (v# 1) (v# 0) (v# 1)))

section
variable (m : Mode)

/-- `q ≈ 2^r - 1` with FMA in the mode `m`. -/
def e2PolyFmaM (W : E2Words) (r : Binary64) : Binary64 :=
  mul64M m r (fma64M m r (fma64M m r (fma64M m r (fma64M m r (f64w W.wC5) (f64w W.wC4))
    (f64w W.wC3)) (f64w W.wC2)) (f64w W.wC1))

/-- The core with FMA in the mode `m`. -/
def e2CoreFmaM (W : E2Words) (sb : BitVec 64) (r : Binary64) : Binary64 :=
  let te := mul64M m (e2TabF W sb) (e2ScaleF sb)
  fma64M m te (e2PolyFmaM m W r) te

end

theorem e2CoreFmaIR_evalM (m : Mode) (W : E2Words) (pool : Nat → Binary32) {Γ : List Ty}
    (sb : BitVec 64) (r : Binary64) (ρ : Env Γ) :
    (e2CoreFmaIR W).evalM m pool (.cons sb (.cons r ρ)) = e2CoreFmaM m W sb r := by
  simp only [e2CoreFmaIR, Exp.evalM, Env.get]
  rfl

/-- One FMA in the mode `m` up to `2^1023`: finite, within `2u·|z| + 2η`. -/
private theorem fmaM_err (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤
        2 * u * |val a * val b + val c| + 2 * η := by
  have h : Fin64 (ExecFloat.Binary.fma a b c m) ∧
      val (ExecFloat.Binary.fma a b c m) = Model.roundAt fmt (val a * val b + val c) m := by
    unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_fma]
    exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)
  exact ⟨h.1, by rw [h.2]; exact roundAtM_err m _⟩

set_option maxHeartbeats 4000000 in
/-- **The core with FMA in any mode**: from a word `w` holding `k` and a finite `r` with
`|r| ≤ 1/63`, the result is within `2^-46·2^(k/64 + r)` of `2^(k/64 + r)`. -/
theorem e2CoreFmaM_spec (m : Mode) {W : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hI : E2Inst W c1 c2 c3 c4 c5) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true)
    {w : ℕ} (hw : w < 2 ^ 64) {k : ℤ} (hk1 : -10240 ≤ k) (hk2 : k ≤ 8320)
    (hbits : (w : ℤ) % 4503599627370496 = 2251799813685248 + k)
    {r : Binary64} (hrf : Fin64 r) (hra : |val r| ≤ 1 / 63) :
    Fin64 (e2CoreFmaM m W (BitVec.ofNat 64 w) r) ∧
      |val (e2CoreFmaM m W (BitVec.ofNat 64 w) r) - (2 : ℝ) ^ ((k : ℝ) / 64 + val r)| ≤
        1 / 2 ^ 46 * (2 : ℝ) ^ ((k : ℝ) / 64 + val r) := by
  obtain ⟨e, hke, he1, he2, hsc, hj⟩ := e2_bits w hw k hk1 hk2 hbits
  set j := w % 64 with hjd
  have hj64 : j < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hTl, hT⟩ := e2Tab_spec hI.tab
  obtain ⟨htf, ht1, ht2, htv⟩ := hT j hj64
  set t : Binary64 := ExecFloat.Binary.ofNatBits (W.T.getD j 0).toNat with htd
  set v := val t with hvd
  have hTab : e2TabF W (BitVec.ofNat 64 w) = t := by
    unfold e2TabF; rw [hTl, hj]
  obtain ⟨hscf, hscv⟩ := e2Scale_spec e he1 he2
  have hScale : e2ScaleF (BitVec.ofNat 64 w) =
      (ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) : Binary64) := by
    unfold e2ScaleF; rw [hsc]
  -- te = t·2^e, exactly in any mode
  have h2e : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have h2e1 : (2 : ℝ) ^ e ≤ 2 ^ (130 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he2
  have h2e0 : (2 : ℝ) ^ (-160 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he1
  set sc : Binary64 := ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) with hscd
  have hgr : OnGrid (val t * val sc) := by
    rw [hscv]
    exact onGrid_mul_pow (onGrid_val htf) (by rw [abs_of_pos (by linarith)]; exact ht1) he1
  obtain ⟨htef, htev0⟩ := mulM_exact m htf hscf (by
    rw [hscv, abs_mul, abs_of_pos h2e, abs_of_pos (by linarith)]
    calc v * 2 ^ e ≤ 2 * 2 ^ (130 : ℤ) := mul_le_mul ht2.le h2e1 h2e.le (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num) hgr
  set te := ExecFloat.Binary.mul t sc m with hted
  have htev : val te = v * 2 ^ e := by rw [htev0, hscv]
  set A := v * 2 ^ e with hAd
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ 2 ^ (131 : ℤ) := by
    rw [hAd]
    calc v * 2 ^ e ≤ 2 * 2 ^ (130 : ℤ) := mul_le_mul ht2.le h2e1 h2e.le (by norm_num)
      _ = 2 ^ (131 : ℤ) := by norm_num
  have hA2 : 2 ^ (-160 : ℤ) ≤ A := by
    rw [hAd]; calc (2 : ℝ) ^ (-160 : ℤ) = 1 * 2 ^ (-160 : ℤ) := by ring
      _ ≤ v * 2 ^ e := mul_le_mul ht1 h2e0 (by positivity) (by linarith)
  -- the polynomial
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  have r1 : |(c1 : ℝ)| ≤ 7 / 10 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r3 : |(c3 : ℝ)| ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ)| ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have r5 : |(c5 : ℝ)| ≤ 1 / 512 := by
    have := (Rat.cast_le (K := ℝ)).2 hc5; push_cast at this; exact this
  have b1 : |val (f64w W.wC1)| ≤ 7 / 10 := by rw [v1]; exact r1
  have b2 : |val (f64w W.wC2)| ≤ 1 / 4 := by rw [v2]; exact r2
  have b3 : |val (f64w W.wC3)| ≤ 1 / 16 := by rw [v3]; exact r3
  have b4 : |val (f64w W.wC4)| ≤ 1 / 64 := by rw [v4]; exact r4
  have b5 : |val (f64w W.wC5)| ≤ 1 / 512 := by rw [v5]; exact r5
  obtain ⟨g4, e4, a4⟩ := rm_fma m hrf f5 f4 hra b5 b4 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rm_fma m hrf g4 f3 hra a4 b3 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rm_fma m hrf g3 f2 hra a3 b2 (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rm_fma m hrf g2 f1 hra a2 b1 (by norm_num)
  obtain ⟨g0, e0, -⟩ := rm_mul m hrf g1 hra a1 (by norm_num)
  have hpoly := e2PolyFmaM_real hra b1 b2 b3 b4 b5 e4 e3 e2 e1 e0
  have happrox := e2Approx63 hP hra
  rw [v1, v2, v3, v4, v5] at hpoly
  set q := e2PolyFmaM m W r with hqd
  have hqf : Fin64 q := g0
  have hQ := two_rpow_sub_one_le63 hra
  have hq : |val q - ((2 : ℝ) ^ val r - 1)| ≤ 1 / 2 ^ 55 + (((1 / 2 ^ 50 : ℚ) : ℝ) + 1 / 2 ^ 48) := by
    have e : val q - ((2 : ℝ) ^ val r - 1) =
        (val q - e2PolyR c1 c2 c3 c4 c5 (val r)) +
          (e2PolyR c1 c2 c3 c4 c5 (val r) - ((2 : ℝ) ^ val r - 1)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add hpoly happrox)
  have hε : 1 / 2 ^ 55 + (((1 / 2 ^ 50 : ℚ) : ℝ) + 1 / 2 ^ 48) ≤ 1 / 2 ^ 47 := by norm_num
  have hqa : |val q| ≤ 1 / 44 := by
    have := abs_le_of_sub hq; linarith only [this, hQ, hε]
  -- y = te·q + te, rounded once
  obtain ⟨hyf, ey⟩ := fmaM_err m htef hqf htef (by
    rw [htev]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hA0]
    have : A * |val q| ≤ A * 1 := mul_le_mul_of_nonneg_left (hqa.trans (by norm_num)) hA0.le
    have : (2 : ℝ) ^ (131 : ℤ) + 2 ^ (131 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith)
  rw [htev] at ey
  have hη : η ≤ A / 2 ^ 200 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-160 : ℤ) / 2 ^ 200 := by norm_num
    have h2 : (2 : ℝ) ^ (-160 : ℤ) / 2 ^ 200 ≤ A / 2 ^ 200 := by gcongr
    exact this.trans h2
  -- against 2^x
  have hK : e2CoreFmaM m W (BitVec.ofNat 64 w) r = ExecFloat.Binary.fma te q te m := by
    unfold e2CoreFmaM; dsimp only; rw [hTab, hScale]
  rw [hK]
  refine ⟨hyf, ?_⟩
  set X := (k : ℝ) / 64 + val r with hXd
  have hX : X = (e : ℝ) + (j : ℝ) / 64 + val r := by
    have : (k : ℝ) = 64 * e + j := by rw [hke]; push_cast; ring
    rw [hXd, this]; ring
  set G := (2 : ℝ) ^ e * (2 : ℝ) ^ ((j : ℝ) / 64) with hGd
  have h2X : (2 : ℝ) ^ X = G * (1 + ((2 : ℝ) ^ val r - 1)) := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int, hGd]; ring
  have hAG : |A - G| ≤ A / 2 ^ 53 := by
    rw [hAd, hGd, show v * 2 ^ e - 2 ^ e * (2 : ℝ) ^ ((j : ℝ) / 64) =
      (v - (2 : ℝ) ^ ((j : ℝ) / 64)) * 2 ^ e by ring, abs_mul, abs_of_pos h2e]
    calc |v - (2 : ℝ) ^ ((j : ℝ) / 64)| * 2 ^ e ≤ v / 2 ^ 53 * 2 ^ e :=
          mul_le_mul_of_nonneg_right htv h2e.le
      _ = v * 2 ^ e / 2 ^ 53 := by ring
  rw [h2X]
  exact e2TotalFmaM_real hA0 hη hAG hQ hq hε ey

end Mathri.Exp2
