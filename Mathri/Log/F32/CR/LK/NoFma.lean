/-
The kernel `LK` of the binary32 correctly rounded logarithms (`Mathri.Log.F32.CR.LK.Fn`) without FMA:
every FMA a product and a sum, on the same words. The kernel's promise is an absolute one, so the second
rounding of each costs at most `2^-41.7` in all, most of it that of `E·λ·log 2`: the bracket
`r ≤ λ·log v ≤ r + 2^-38` keeps `2^-43` on both sides (`lkKerNM_spec`; `2^-42` with FMA).

`logFnN` is the program of the logarithms: this kernel, the bracket test, and where that fails a whole
program correctly rounded in every mode, as a cold function.
-/
module

public import Mathri.Log.F32.CR.LK.Spec
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.Log.F32.CR.LK.Real
import Mathri.Real.Log2
import Mathri.Log2.F32.Spec
import Mathri.Log2.F32.Red
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The program -/

section
variable (m : Mode) (W : Words)

/-- `a·b + c`, rounded twice. -/
def mulAddM (a b c : Binary64) : Binary64 := add64M m (mul64M m a b) c

/-- `T`, the part of the exponent and the table. -/
def lkTNM (iv : BitVec 64) : Binary64 :=
  mulAddM m (cvt64M m (iv >>> 52)) (f64w W.k) (tabAt W.tab (rowIx iv ||| 1#32))

/-- The polynomial `w + w²·(q0 + w·q1)`. -/
def lkPNM (w : Binary64) : Binary64 := mulAddM m (mul64M m w w) (mulAddM m w (f64w W.q1) (f64w W.q0)) w

/-- **The kernel.** -/
def lkKerNM (v : Binary64) : Binary64 :=
  add64M m (lkTNM m W (bits64 v))
    (lkPNM m W (mulAddM m (sigF (bits64 v)) (tabAt W.tab (rowIx (bits64 v))) (f64w W.nlam)))

/-- The logarithm: `f` where the bracket test fails, `lkEnd` off the positive finite inputs. -/
def logShellN (f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if lkPos x = true then
    if rndM m (lkKerNM m W (extM m x)) < rndM m (lkHiM m (lkKerNM m W (extM m x))) then f x
    else rndM m (lkKerNM m W (extM m x))
  else lkEnd x

end

/-- `a·b + c`. -/
def mulAddIR {Γ : List Ty} (a b c : Exp Γ .f64) : Exp Γ .f64 := .add64 (.mul64 a b) c

/-- The kernel at `v`. -/
def lkKerNIR (W : Words) {Γ : List Ty} (v : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "v = 2^e * z, z in [1, 2): 2j picks the table row of z's top 8 fraction bits") <|
  .let_ "iv" (.bits64 v)
  (.let_ "ix" (.and (.trunc (.shr (v# 0) 43)) (.word 510#32))
  (.note (.rem "w = z * P[j] - lambda, a small argument near 0; no FMA, so two roundings") <|
   .let_ "w" (mulAddIR
      (.ofBits64 (.or (.and (v# 1) (.word 0x000fffffffffffff#64)) (.word 0x3ff0000000000000#64)))
      (.ofBits64 (.table "" W.tab (v# 0))) (.f64 W.nlam))
    (.note (.rem "result = (e*k + L[j]) + (w + w^2*(q0 + w*q1)); e is the biased exponent of v") <|
     .add64
      (mulAddIR (.cvt64 (.shr (v# 2) 52)) (.f64 W.k) (.ofBits64 (.table "" W.tab (.or (v# 1) (.word 1#32)))))
      (mulAddIR (.mul64 (v# 0) (v# 0)) (mulAddIR (v# 0) (.f64 W.q1) (.f64 W.q0)) (v# 0)))))

theorem lkKerNIR_evalM (m : Mode) (W : Words) {Γ : List Ty} (v : Exp Γ .f64) (ρ : Env Γ) :
    (lkKerNIR W v).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lkKerNM m W (v.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [lkKerNIR, mulAddIR, Exp.evalM, Env.get]
  rfl

/-- The logarithm of base `W` without FMA, with the slow program `f`. -/
def logFnN (W : Words) (f : Fn1) (slow name : String) : Fn1 where
  name := name
  body := .let_ "ux" (.bits (v# 0))
    (.note (.rem "fast path on positive finite x: kernel, then a rounding test") <|
     .ite (.expect lkPosIR true) (bracketIR (lkKerNIR W (.ext (v# 1))) lkHiIR (slowIR slow f (v# 3))) lkEndIR)

/-- **The program in the mode `m` is the model.** -/
theorem logFnN_runM (m : Mode) (W : Words) (f : Fn1) (slow name : String) :
    (logFnN W f slow name).runM m = logShellN m W (f.runM m) := by
  funext x
  have hb := bracketIR_evalM m (Γ := [.u32, .f32]) (r := lkKerNIR W (.ext (v# 1))) (h := lkHiIR)
    (slow := slowIR slow f (v# 3)) (ρ := .cons (wordF x) (.cons x .nil))
    (lkKerNIR_evalM m W _ _) rfl (slowIR_evalM m slow f _ _)
  have hp : lkPosIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) =
      lkPos x := rfl
  have e : ∀ (r : Note) (t : Exp [.u32, .f32] .bool) (a b : Exp [.u32, .f32] .f32),
      (Fn1.mk name (.let_ "ux" (.bits (v# 0)) (.note r (.ite (.expect t true) a b)))).runM m x =
        if t.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) then
          a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil))
        else b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) :=
    fun _ _ _ _ => rfl
  rw [logFnN, e, hb, hp, lkEndIR_evalM]
  rfl

/-! ## The operations -/

/-- A product and a sum in any mode: finite, two roundings. -/
theorem rm_mulAdd (m : Mode) {a b c : Binary64} {A B C : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ha : |val a| ≤ A) (hb : |val b| ≤ B) (hc : |val c| ≤ C) (hB : A * B + C + 1 ≤ 2 ^ 60)
    (hC : 0 ≤ C) (hA : A * B ≤ 2 ^ 50) :
    Fin64 (mulAddM m a b c) ∧ |val (mulAddM m a b c) - (val a * val b + val c)| ≤
      A * B / 2 ^ 52 + (|val a * val b + val c| + 1) / 2 ^ 52 := by
  have hp := pm ha hb
  have hAB : 0 ≤ A * B := (abs_nonneg _).trans hp
  obtain ⟨f1, e1, -⟩ := rm_mul m fa fb ha hb (by linarith only [hB, hC])
  have e1' := rnd_le e1 hp
  have hm : |val (mul64M m a b)| ≤ A * B + 1 / 2 := (abs_le_of_sub e1').trans (by
    have : A * B / 2 ^ 52 ≤ 1 / 4 := by rw [div_le_iff₀ (by norm_num)]; linarith only [hA]
    linarith only [hp, this, show (1 : ℝ) / 2 ^ 190 ≤ 1 / 4 by norm_num])
  obtain ⟨f2, e2, -⟩ := rm_add m f1 fc hm hc (by linarith only [hB])
  have hs : |val (mul64M m a b) + val c| ≤ |val a * val b + val c| + 1 / 2 := by
    have h := abs_add_le (val (mul64M m a b) - val a * val b) (val a * val b + val c)
    rw [show val (mul64M m a b) - val a * val b + (val a * val b + val c) =
      val (mul64M m a b) + val c by ring] at h
    have : A * B / 2 ^ 52 ≤ 1 / 4 := by rw [div_le_iff₀ (by norm_num)]; linarith only [hA]
    linarith only [h, e1', this, show (1 : ℝ) / 2 ^ 190 ≤ 1 / 4 by norm_num]
  have e2' := rnd_le e2 hs
  refine ⟨f2, ?_⟩
  have t := abs_sub_le (val (mulAddM m a b c)) (val (mul64M m a b) + val c) (val a * val b + val c)
  rw [show val (mul64M m a b) + val c - (val a * val b + val c) = val (mul64M m a b) - val a * val b by
    ring] at t
  change |val (mulAddM m a b c) - _| ≤ _ at e2'
  linarith only [t, e1', e2', show (2 : ℝ) * (1 / 2 ^ 190) ≤ 1 / 2 / 2 ^ 52 by norm_num]

/-- `w` against `λ·ω`, `ω = z·R - 1`. -/
private theorem lkN_w (m : Mode) {Z P N : Binary64} {lam r : ℝ} (l1 : lam ≤ 3 / 2) (l0 : 0 < lam)
    (fZ : Fin64 Z) (z1 : 1 ≤ val Z) (z2 : val Z ≤ 2) (r0 : 0 < r) (r1 : r ≤ 1)
    (hω : |val Z * r - 1| ≤ 1 / 509)
    (fP : Fin64 P) (hP : |val P - lam * r| ≤ 1 / 2 ^ 52)
    (fN : Fin64 N) (hN : |val N + lam| ≤ 1 / 2 ^ 52) :
    Fin64 (mulAddM m Z P N) ∧ |val (mulAddM m Z P N) - lam * (val Z * r - 1)| ≤ 1 / 2 ^ 48 := by
  have hlr : lam * r ≤ 3 / 2 := by
    have := mul_le_mul l1 r1 r0.le (by norm_num); linarith only [this]
  have hlr0 : 0 < lam * r := mul_pos l0 r0
  have aZ : |val Z| ≤ 2 := abs_le.2 ⟨by linarith only [z1], z2⟩
  have aP : |val P| ≤ 2 := by
    rw [abs_le] at hP ⊢; constructor <;> linarith only [hP.1, hP.2, hlr, hlr0,
      show (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 by norm_num]
  have aN : |val N| ≤ 2 := by
    rw [abs_le] at hN ⊢; constructor <;> linarith only [hN.1, hN.2, l0, l1,
      show (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 by norm_num]
  obtain ⟨f, e⟩ := rm_mulAdd m fZ fP fN aZ aP aN (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f, ?_⟩
  have hd : |val Z * (val P - lam * r)| ≤ 2 * (1 / 2 ^ 52) := pm aZ hP
  have hl : |lam * (val Z * r - 1)| ≤ 3 / 2 * (1 / 509) :=
    pm (abs_le.2 ⟨by linarith only [l0], l1⟩) hω
  have ez : val Z * val P + val N =
      lam * (val Z * r - 1) + (val Z * (val P - lam * r) + (val N + lam)) := by ring
  have hz : |val Z * val P + val N - lam * (val Z * r - 1)| ≤ 3 / 2 ^ 52 := by
    rw [ez, add_sub_cancel_left]
    exact (abs_add_le _ _).trans (by linarith only [hd, hN])
  have hzb : |val Z * val P + val N| ≤ 1 / 100 :=
    (abs_le_of_sub hz).trans (by linarith only [hl,
      show (3 : ℝ) / 2 * (1 / 509) + 3 / 2 ^ 52 ≤ 1 / 100 by norm_num])
  have t := abs_sub_le (val (mulAddM m Z P N)) (val Z * val P + val N) (lam * (val Z * r - 1))
  linarith only [t, e, hz, hzb]

/-- The polynomial in any mode against `λ·log (1 + ω)`. -/
private theorem lkN_poly (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {w : Binary64} {o : ℝ}
    (fw : Fin64 w) (ho : |o| ≤ 1 / 509) (hw : |val w - lam * o| ≤ 1 / 2 ^ 48) :
    Fin64 (lkPNM m W w) ∧ |val (lkPNM m W w) - lam * Real.log (1 + o)| ≤ 99 / 10 ^ 14 ∧
      |val (lkPNM m W w)| ≤ 1 / 100 := by
  obtain ⟨l0, l1, -, -, ⟨f0, h0⟩, ⟨f1, h1⟩, -, -⟩ := h
  have lp : 0 < lam := by linarith only [l0]
  have al : |lam| ≤ 3 / 2 := abs_le.2 ⟨by linarith only [l0], l1⟩
  have b0 : |val (f64w W.q0)| ≤ 2 := by
    have : |lam * val (f64w W.q0)| ≤ 2 / 5 * 2 := by
      refine (abs_le_of_sub h0).trans ?_
      rw [abs_of_neg (by unfold cA; norm_num)]; unfold cA; norm_num
    rw [abs_mul, abs_of_pos lp] at this
    nlinarith only [this, l0, abs_nonneg (val (f64w W.q0))]
  have b1 : |val (f64w W.q1)| ≤ 3 := by
    have l2 : (2 / 5) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ (by norm_num) l0 2
    have : |lam ^ 2 * val (f64w W.q1)| ≤ (2 / 5) ^ 2 * 3 := by
      refine (abs_le_of_sub h1).trans ?_
      rw [abs_of_pos (by unfold cB; norm_num)]; unfold cB; norm_num
    rw [abs_mul, abs_of_pos (pow_pos lp 2)] at this
    nlinarith only [this, l2, abs_nonneg (val (f64w W.q1))]
  have aw : |val w| ≤ 1 / 338 := (abs_le_of_sub hw).trans (by
    linarith only [pm al ho, show (3 : ℝ) / 2 * (1 / 509) + 1 / 2 ^ 48 ≤ 1 / 338 by norm_num])
  obtain ⟨fs, es, -⟩ := rm_mul m fw fw aw aw (by norm_num)
  obtain ⟨fq, eq⟩ := rm_mulAdd m fw f1 f0 aw b1 b0 (by norm_num) (by norm_num) (by norm_num)
  have es' := rnd_le es (pm aw aw)
  have zq : |val w * val (f64w W.q1) + val (f64w W.q0)| ≤ 3 :=
    (abs_add_le _ _).trans (by linarith only [pm aw b1, b0, show (1 : ℝ) / 338 * 3 + 2 ≤ 3 by norm_num])
  have eq' : |val (mulAddM m w (f64w W.q1) (f64w W.q0)) -
      (val w * val (f64w W.q1) + val (f64w W.q0))| ≤ 5 / 2 ^ 52 :=
    eq.trans (by linarith only [zq])
  set s := val (mul64M m w w) with hs
  set q := val (mulAddM m w (f64w W.q1) (f64w W.q0)) with hq
  have as' : |s| ≤ 1 / 50000 := (abs_le_of_sub es').trans (by
    linarith only [pm aw aw, show (1 : ℝ) / 338 * (1 / 338) + (1 / 338 * (1 / 338) / 2 ^ 52 +
      1 / 2 ^ 190) ≤ 1 / 50000 by norm_num])
  have aq : |q| ≤ 4 := (abs_le_of_sub eq').trans (by
    linarith only [zq, show (3 : ℝ) + 5 / 2 ^ 52 ≤ 4 by norm_num])
  obtain ⟨fp, ep⟩ := rm_mulAdd m fs fq fw as' aq aw (by norm_num) (by norm_num) (by norm_num)
  have zp : |s * q + val w| ≤ 1 / 200 := (abs_add_le _ _).trans (by
    linarith only [pm as' aq, aw, show (1 : ℝ) / 50000 * 4 + 1 / 338 ≤ 1 / 200 by norm_num])
  have ep' : |val (lkPNM m W w) - (s * q + val w)| ≤ 2 / 2 ^ 52 := ep.trans (by linarith only [zp])
  have hsq : |s * q - val w * val w * (val w * val (f64w W.q1) + val (f64w W.q0))| ≤ 1 / 2 ^ 60 := by
    refine (err_mul es' eq' (pm aw aw) aq).trans ?_
    norm_num
  have hn := poly_near (by norm_num) lp l1 ho hw b0 b1 h0 h1
  have hc := pm al (cubic_err ho)
  have e2 : lam * (o + (-1 / 2 - (cA : ℝ)) * o ^ 2 + (1 / 3 + (cB : ℝ)) * o ^ 3 - Real.log (1 + o)) =
      lam * (o + (-1 / 2 - (cA : ℝ)) * o ^ 2 + (1 / 3 + (cB : ℝ)) * o ^ 3) -
        lam * Real.log (1 + o) := by ring
  rw [e2] at hc
  refine ⟨fp, ?_, (abs_le_of_sub ep').trans (by
    linarith only [zp, show (1 : ℝ) / 200 + 2 / 2 ^ 52 ≤ 1 / 100 by norm_num])⟩
  rw [abs_le] at ep' hsq hn hc ⊢
  constructor <;> linarith only [ep'.1, ep'.2, hsq.1, hsq.2, hn.1, hn.2, hc.1, hc.2,
    show (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 60 + (1 / 2 ^ 48 * (11 / 10) + 1 / 2 ^ 50) + 3 / 2 * (65 / 10 ^ 14) ≤
      99 / 10 ^ 14 by norm_num]

/-- `T = E·(λ·log 2) + L`. -/
private theorem lkN_T (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {E : ℕ} (hE1 : 873 ≤ E)
    (hE2 : E ≤ 1151) {A L : Binary64} {r : ℝ} (fA : Fin64 A) (vA : val A = E)
    (fL : Fin64 L)
    (hL : |val L - (-(lam * Real.log r) - 1023 * (lam * Real.log 2) - 1 / 2 ^ 39)| ≤ 1 / 2 ^ 43)
    (hr : |lam * Real.log r| ≤ 2) :
    Fin64 (mulAddM m A (f64w W.k) L) ∧
      |val (mulAddM m A (f64w W.k) L) -
        (((E : ℝ) - 1023) * (lam * Real.log 2) - lam * Real.log r - 1 / 2 ^ 39)| ≤ 56 / 10 ^ 14 ∧
      |val (mulAddM m A (f64w W.k) L)| ≤ 170 := by
  obtain ⟨l0, l1, -, ⟨fk, hk⟩, -, -, -, -⟩ := h
  have hln := Mathri.Real.log2_lt
  have hln0 := Mathri.Real.log2_pos
  have hE1' : (873 : ℝ) ≤ E := by exact_mod_cast hE1
  have hE2' : (E : ℝ) ≤ 1151 := by exact_mod_cast hE2
  set c := lam * Real.log 2 with hc
  have c0 : 0 < c := mul_pos (by linarith only [l0]) hln0
  have c1 : c ≤ 21 / 20 := by
    have := mul_le_mul l1 hln.le hln0.le (by norm_num)
    linarith only [this, hc]
  have aA : |val A| ≤ 1151 := by rw [vA, abs_of_nonneg (by linarith only [hE1'])]; exact hE2'
  have aK : |val (f64w W.k)| ≤ 1051 / 1000 := (abs_le_of_sub hk).trans (by
    rw [abs_of_pos c0]; linarith only [c1, show (21 : ℝ) / 20 + 1 / 2 ^ 53 ≤ 1051 / 1000 by norm_num])
  have aL : |val L| ≤ 1100 := by
    rw [abs_le] at hL hr ⊢
    constructor <;> linarith only [hL.1, hL.2, hr.1, hr.2, c0, c1,
      show (0 : ℝ) < 1 / 2 ^ 39 by norm_num, show (1 : ℝ) / 2 ^ 39 + 1 / 2 ^ 43 ≤ 1 by norm_num]
  obtain ⟨f, e⟩ := rm_mulAdd m fA fk fL aA aK aL (by norm_num) (by norm_num) (by norm_num)
  have d1 : |(E : ℝ) * (val (f64w W.k) - c)| ≤ 1151 * (1 / 2 ^ 53) := pm (vA ▸ aA) hk
  have e0 : val A * val (f64w W.k) + val L = ((E : ℝ) - 1023) * c - lam * Real.log r - 1 / 2 ^ 39 +
      ((E : ℝ) * (val (f64w W.k) - c) + (val L - (-(lam * Real.log r) - 1023 * c - 1 / 2 ^ 39))) := by
    rw [vA]; ring
  have d2 : |val A * val (f64w W.k) + val L -
      (((E : ℝ) - 1023) * c - lam * Real.log r - 1 / 2 ^ 39)| ≤ 1151 * (1 / 2 ^ 53) + 1 / 2 ^ 43 := by
    rw [e0, add_sub_cancel_left]
    exact (abs_add_le _ _).trans (add_le_add d1 hL)
  have d3 : |((E : ℝ) - 1023) * c - lam * Real.log r - 1 / 2 ^ 39| ≤ 165 := by
    have t : |((E : ℝ) - 1023) * c| ≤ 150 * (21 / 20) :=
      pm (abs_le.2 ⟨by linarith only [hE1'], by linarith only [hE2']⟩)
        (abs_le.2 ⟨by linarith only [c0], c1⟩)
    rw [abs_le] at t hr ⊢
    constructor <;> linarith only [t.1, t.2, hr.1, hr.2,
      show (0 : ℝ) < 1 / 2 ^ 39 by norm_num, show (1 : ℝ) / 2 ^ 39 ≤ 1 by norm_num]
  have d4 : |val A * val (f64w W.k) + val L| ≤ 166 := (abs_le_of_sub d2).trans (by
    linarith only [d3, show (1151 : ℝ) * (1 / 2 ^ 53) + 1 / 2 ^ 43 ≤ 1 by norm_num])
  have h1 := e.trans (show _ ≤ (1377 : ℝ) / 2 ^ 52 by linarith only [d4])
  refine ⟨f, ?_, (abs_le_of_sub h1).trans (by
    linarith only [d4, show (1377 : ℝ) / 2 ^ 52 ≤ 1 by norm_num])⟩
  rw [abs_le] at h1 d2 ⊢
  constructor <;> linarith only [h1.1, h1.2, d2.1, d2.2, show (1377 : ℝ) / 2 ^ 52 +
    (1151 * (1 / 2 ^ 53) + 1 / 2 ^ 43) ≤ 56 / 10 ^ 14 by norm_num]

/-! ## The kernel -/

/-- **The kernel in any mode**: `r ≤ λ·log v ≤ r + 2^-38`, with `2^-43` to spare on both sides. -/
theorem lkKerNM_spec (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {v : Binary64}
    (fv : Fin64 v) (h1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val v) (h2 : val v < (2 : ℝ) ^ (129 : ℤ)) :
    Fin64 (lkKerNM m W v) ∧ |val (lkKerNM m W v)| ≤ 180 ∧
      val (lkKerNM m W v) + 1 / 2 ^ 43 ≤ lam * Real.log (val v) ∧
      lam * Real.log (val v) ≤ val (lkKerNM m W v) + 1 / 2 ^ 38 - 1 / 2 ^ 43 := by
  obtain ⟨E, j, hE1, hE2, hj, kE, kj, kj1, fZ, z1, z2, zl, zh, hv⟩ := lk_word fv h1 h2
  obtain ⟨r, r0, r1, hω, fP, hP, fL, hL⟩ := h.row j hj
  set Z := sigF (bits64 v) with hZ
  have hw0 := hω _ zl zh
  have lp : 0 < lam := by linarith only [h.lam0]
  have tP : tabAt W.tab (rowIx (bits64 v)) =
      ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j) 0).toNat := by
    unfold tabAt; rw [kj, h.len, Nat.mod_eq_of_lt (by omega)]
  have tL : tabAt W.tab (rowIx (bits64 v) ||| 1#32) =
      ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j + 1) 0).toNat := by
    unfold tabAt; rw [kj1, h.len, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨fw, ew⟩ := lkN_w m h.lam1 lp fZ z1 z2 r0 r1 hw0 fP hP h.nlam.1 h.nlam.2
  obtain ⟨fp, ep, bp⟩ := lkN_poly m h fw hw0 ew
  -- `log R`
  have hr2 : 249 / 500 ≤ r := by
    have a := (abs_le.1 hw0).1
    have b := mul_le_mul_of_nonneg_right z2 r0.le
    linarith only [a, b]
  have hlr : |lam * Real.log r| ≤ 2 := by
    obtain ⟨a, b⟩ := Mathri.Real.log_bounds r0
    have c : 1 / r ≤ 500 / 249 := by rw [div_le_div_iff₀ r0 (by norm_num)]; linarith only [hr2]
    have d : |Real.log r| ≤ 4 / 3 := by
      rw [abs_le]; constructor <;> linarith only [a, b, c, r1]
    exact (pm (abs_le.2 ⟨by linarith only [lp], h.lam1⟩) d).trans (by norm_num)
  obtain ⟨fA, vA⟩ := cvt64M_small m (a := bits64 v >>> 52) (by rw [kE]; omega)
  rw [kE] at vA
  obtain ⟨fT, eT, bT⟩ := lkN_T m h hE1 hE2 fA vA fL hL hlr
  have hT : lkTNM m W (bits64 v) = mulAddM m (cvt64M m (bits64 v >>> 52)) (f64w W.k)
      (ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j + 1) 0).toNat) := by
    unfold lkTNM; rw [tL]
  have hK : lkKerNM m W v = add64M m (lkTNM m W (bits64 v)) (lkPNM m W (mulAddM m Z
      (ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j) 0).toNat) (f64w W.nlam))) := by
    unfold lkKerNM; rw [tP]
  rw [← hT] at fT eT bT
  obtain ⟨f, e, -⟩ := rm_add m fT fp bT bp (by norm_num)
  have ds := (abs_add_le _ _).trans (add_le_add bT bp)
  have e' := rnd_le e (ds.trans (show (170 : ℝ) + 1 / 100 ≤ 171 by norm_num))
  -- the logarithm
  have hz0 : 0 < val Z := by linarith only [z1]
  have hlog : lam * Real.log (val v) = ((E : ℝ) - 1023) * (lam * Real.log 2) - lam * Real.log r +
      lam * Real.log (1 + (val Z * r - 1)) := by
    rw [hv, Real.log_mul (by positivity) hz0.ne', Real.log_zpow,
      show 1 + (val Z * r - 1) = val Z * r by ring, Real.log_mul hz0.ne' r0.ne']
    push_cast; ring
  have f : Fin64 (lkKerNM m W v) := by rw [hK]; exact f
  have e' : |val (lkKerNM m W v) - (val (lkTNM m W (bits64 v)) + val (lkPNM m W (mulAddM m Z
      (ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j) 0).toNat) (f64w W.nlam))))| ≤
        171 / 2 ^ 52 + 1 / 2 ^ 190 := by rw [hK]; exact e'
  refine ⟨f, (abs_le_of_sub e').trans (by
    linarith only [ds, show (171 : ℝ) / 2 ^ 52 + 1 / 2 ^ 190 ≤ 1 by norm_num]), ?_, ?_⟩ <;>
  · rw [hlog]
    rw [abs_le] at e' eT ep
    linarith only [e'.1, e'.2, eT.1, eT.2, ep.1, ep.2, show (99 : ℝ) / 10 ^ 14 + 56 / 10 ^ 14 +
      (171 / 2 ^ 52 + 1 / 2 ^ 190) + 1 / 2 ^ 43 ≤ 1 / 2 ^ 39 by norm_num,
      show (1 : ℝ) / 2 ^ 38 = 2 * (1 / 2 ^ 39) by norm_num]

/-! ## The logarithms -/

/-- **On a positive finite input.** -/
theorem logShellN_pos (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {f : Binary32 → Binary32}
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x)
    (hf : F32.IsRound m (lam * Real.log (F32.val x)) (f x)) :
    F32.IsRound m (lam * Real.log (F32.val x)) (logShellN m W f x) := by
  unfold logShellN
  rw [ite_eq_left (lkPos_iff.2 ⟨hx, hpos⟩)]
  split_ifs with ht
  · exact hf
  obtain ⟨fv, vv⟩ := extM_spec m hx
  have lo := Mathri.Log2.f32_pos_ge hx hpos
  have hi := F32.abs_val_lt x hx
  rw [abs_of_pos hpos] at hi
  rw [← vv] at lo hi ⊢
  obtain ⟨f, b, l1, l2⟩ := lkKerNM_spec m h fv
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans lo)
    (hi.trans_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  set K := lkKerNM m W (extM m x)
  obtain ⟨fh, eh⟩ := lkHiM_spec m f b
  have b127 : (200 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have p149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 40 := by
    rw [zpow_neg, one_div]
    exact inv_anti₀ (by norm_num) (by norm_num)
  have eh' := abs_le.1 eh
  refine isRound_of_bracket m f fh (by linarith only [l1, show (0 : ℝ) ≤ 1 / 2 ^ 43 by norm_num])
    (by linarith only [l2, eh'.1, show (1 : ℝ) / 2 ^ 44 ≤ 1 / 2 ^ 43 by norm_num])
    (b.trans (by linarith only [b127])) ((abs_le_of_sub eh).trans ?_) ?_ ht
  · have := abs_add_le (val K) (1 / 2 ^ 38)
    have t : |(1 : ℝ) / 2 ^ 38| ≤ 1 := by norm_num
    linarith only [this, t, b, b127, show (1 : ℝ) / 2 ^ 44 ≤ 1 by norm_num]
  · generalize (2 : ℝ) ^ (-149 : ℤ) = ε at p149 ⊢
    rcases le_total (val K) (-(1 / 2 ^ 39)) with hc | hc
    · left; linarith only [hc, p149, show (1 : ℝ) / 2 ^ 40 ≤ 1 / 2 ^ 39 by norm_num]
    · right; linarith only [hc, eh'.1, p149, show (1 : ℝ) / 2 ^ 38 = 4 * (1 / 2 ^ 40) by norm_num,
        show (1 : ℝ) / 2 ^ 39 = 2 * (1 / 2 ^ 40) by norm_num,
        show (1 : ℝ) / 2 ^ 44 ≤ 1 / 2 ^ 40 by norm_num]

/-- The special inputs. -/
theorem logShellN_ends (m : Mode) (W : Words) (f : Binary32 → Binary32) :
    Mathri.Log2.Log2SpecEnds32 (logShellN m W f) :=
  ends_of_lkEnd fun _ hx => by
    unfold logShellN
    exact ite_eq_right fun h => hx (lkPos_iff.1 h)

end Mathri.Log.LK
