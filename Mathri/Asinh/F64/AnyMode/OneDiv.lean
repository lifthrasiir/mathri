/-
The arguments `X + T` of the fast paths of the binary64 `asinh`, `acosh` and `atanh`
(`Mathri.Asinh.F64.CR.FastX`, `AcoshFastX`, `AtanhFastX`) with every operation rounding in the caller's
mode `m`, on the same programs (`asXIR`, `acXIR`, `atXIR`), which divide once:

    asinh, a < 2^25: sh = fma(a, a, 1),  sl = fma(a, a, 1 - sh)
    acosh, x < 2^25: g = x - 1,  p = x + 1,  sh = g·p,  sl = fma(g, 1 - (p - x), fma(g, p, -sh))
                     r = √sh,  n = fma(-r, r, sh) + sl
    up to 2^50:      r = a,  n = ±1
                     X = r + a,  T = fma(n, 0.5/r, the error of r + a)
    from 2^50 on:    X = a + a,  T = 0
    atanh:           X = (1 + x)/(1 - x),  T = remainder·((X + 1)/2)

`asXd_spec`, `acXd_spec`, `atXd_spec`: `X + T` is within `2^-98` of its value, relatively, and `|T|` at most
`6.5·2^-53·X` (`DdArg`), twice what it is in round-to-nearest.
-/
module

public import Mathri.Asinh.F64.CR.FastXFn
public import Mathri.Asinh.F64.CR.AcoshFastXFn
public import Mathri.Asinh.F64.CR.AtanhFastXFn
public import Mathri.Log.F64.AnyMode.CrKer
import Mathri.Asinh.F64.AnyMode.RootReal
import Mathri.Asinh.F64.AnyMode.NoFma.Dom
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `(r, n)` of the root of `sh + sl`. -/
noncomputable def rootD (m : Mode) (s : Binary64 × Binary64) : Binary64 × Binary64 :=
  let r := ExecFloat.Binary.sqrt s.1 m
  (r, ExecFloat.Binary.add (ExecFloat.Binary.fma (-r) r s.1 m) s.2 m)

/-- `sh + sl ≈ 1 + a²`. -/
noncomputable def asSqD (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let sh := ExecFloat.Binary.fma a a (d64 wOne64) m
  (sh, ExecFloat.Binary.fma a a (ExecFloat.Binary.sub (d64 wOne64) sh m) m)

/-- `sh + sl ≈ x² - 1`. -/
noncomputable def acSqD (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let g := ExecFloat.Binary.sub x (d64 wOne64) m
  let p := ExecFloat.Binary.add x (d64 wOne64) m
  let sh := ExecFloat.Binary.mul g p m
  (sh, ExecFloat.Binary.fma g (ExecFloat.Binary.sub (d64 wOne64) (ExecFloat.Binary.sub p x m) m)
    (ExecFloat.Binary.fma g p (-sh) m) m)

/-- `X = b + s` and `T = fma(n, 0.5/r, s - (X - b))`. -/
noncomputable def sumD (m : Mode) (b s r n : Binary64) : Binary64 × Binary64 :=
  let X := ExecFloat.Binary.add b s m
  (X, ExecFloat.Binary.fma n (ExecFloat.Binary.div (d64 wHalfFs) r m)
    (ExecFloat.Binary.sub s (ExecFloat.Binary.sub X b m) m) m)

/-- `(X, T)` of `asinh`. -/
noncomputable def asXd (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  if a < d64 wP50 then
    let q := if a < d64 wP25 then rootD m (asSqD m a) else (a, d64 wOne64)
    sumD m q.1 a q.1 q.2
  else (ExecFloat.Binary.add a a m, d64 wZero64)

/-- `(X, T)` of `acosh`. -/
noncomputable def acXd (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  if x < d64 wP50 then
    let q := if x < d64 wP25 then rootD m (acSqD m x) else (x, d64 wMOne64)
    sumD m x q.1 q.1 q.2
  else (ExecFloat.Binary.add x x m, d64 wZero64)

/-- `(X, T)` of `atanh`. -/
noncomputable def atXd (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let n := ExecFloat.Binary.add (d64 wOne64) x m
  let nl := ExecFloat.Binary.sub x (ExecFloat.Binary.sub n (d64 wOne64) m) m
  let D := ExecFloat.Binary.add (d64 wOne64) (-x) m
  let dl := ExecFloat.Binary.sub (-x) (ExecFloat.Binary.sub D (d64 wOne64) m) m
  let X := ExecFloat.Binary.div n D m
  (X, ExecFloat.Binary.mul
    (ExecFloat.Binary.add (ExecFloat.Binary.fma (-X) D n m) (ExecFloat.Binary.fma (-X) dl nl m) m)
    (ExecFloat.Binary.fma (d64 wHalfFs) X (d64 wHalfFs) m) m)

theorem asXIR_evalM {Γ : List Ty} (m : Mode) (a : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    asXIR.evalM m pool (.cons a ρ) = ((asXd m a).2, (asXd m a).1, ()) := by
  unfold asXIR asXMIR fsSqrtIR asXd
  by_cases h1 : a < d64 wP50 <;> by_cases h2 : a < d64 wP25 <;>
    simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, h1, h2, ↓reduceIte] <;> rfl

theorem acXIR_evalM {Γ : List Ty} (m : Mode) (x : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    acXIR.evalM m pool (.cons x ρ) = ((acXd m x).2, (acXd m x).1, ()) := by
  unfold acXIR acXMIR fsSqrtIR acXd
  by_cases h1 : x < d64 wP50 <;> by_cases h2 : x < d64 wP25 <;>
    simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, h1, h2, ↓reduceIte] <;> rfl

theorem atXIR_evalM {Γ : List Ty} (m : Mode) (x : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    atXIR.evalM m pool (.cons x ρ) = ((atXd m x).2, (atXd m x).1, ()) := by
  unfold atXIR
  simp only [Exp.evalM, Env.get]
  rfl

/-! ## The operations -/

/-- An argument `X + T` for `log Z`, as `Mathri.Log.lcrDD_front` takes it. -/
structure DdArg (X T : Binary64) (Z : ℝ) : Prop where
  fX : Fin64 X
  fT : Fin64 T
  h0 : 1 / 2 ^ 60 ≤ val X
  h1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ)
  hT : |val T| ≤ 13 / 2 / 2 ^ 53 * val X
  hZ : |val X + val T - Z| ≤ Z / 2 ^ 98

private theorem bg {y : ℝ} (h : |y| ≤ 2 ^ 200) : |y| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

private theorem oAdd (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a + val b| ≤ 2 ^ 200) : Fin64 (ExecFloat.Binary.add a b m) ∧
      RndM (val (ExecFloat.Binary.add a b m)) (val a + val b) := by
  obtain ⟨f, v⟩ := addM_spec m fa fb (bg h)
  exact ⟨f, by rw [v]; exact lcr_rnd m _⟩

private theorem oSub (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a - val b| ≤ 2 ^ 200) : Fin64 (ExecFloat.Binary.sub a b m) ∧
      RndM (val (ExecFloat.Binary.sub a b m)) (val a - val b) := by
  obtain ⟨f, v⟩ := subM_spec m fa fb (bg h)
  exact ⟨f, by rw [v]; exact lcr_rnd m _⟩

private theorem oMul (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a * val b| ≤ 2 ^ 200) : Fin64 (ExecFloat.Binary.mul a b m) ∧
      RndM (val (ExecFloat.Binary.mul a b m)) (val a * val b) := by
  obtain ⟨f, v⟩ := mulM_spec m fa fb (bg h)
  exact ⟨f, by rw [v]; exact lcr_rnd m _⟩

private theorem oDiv (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (hb : val b ≠ 0)
    (h : |val a / val b| ≤ 2 ^ 200) : Fin64 (ExecFloat.Binary.div a b m) ∧
      RndM (val (ExecFloat.Binary.div a b m)) (val a / val b) := by
  obtain ⟨f, v⟩ := divM_spec m fa fb hb (bg h)
  exact ⟨f, by rw [v]; exact lcr_rnd m _⟩

private theorem oFma (m : Mode) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ 200) : Fin64 (ExecFloat.Binary.fma a b c m) ∧
      RndM (val (ExecFloat.Binary.fma a b c m)) (val a * val b + val c) := by
  obtain ⟨f, v⟩ := fmaM_val m fa fb fc (bg h)
  exact ⟨f, by rw [v]; exact lcr_rnd m _⟩

/-- `z - s` is exact for `z = RM(s + t)`, `|t| ≤ |s|`. -/
private theorem oFirst (m : Mode) {s t z : Binary64} (fs : Fin64 s) (ft : Fin64 t) (fz : Fin64 z)
    (vz : val z = Model.roundAt fmt (val s + val t) m) (hts : |val t| ≤ |val s|)
    (h0 : 1 / 2 ^ 100 ≤ |val s|) (h1 : |val s| ≤ 2 ^ 100) :
    Fin64 (ExecFloat.Binary.sub z s m) ∧ val (ExecFloat.Binary.sub z s m) = val z - val s := by
  have g := onGrid_neg (f2s_first_onGrid m (onGrid_val fs) (onGrid_val ft) hts
    (le_trans (by norm_num) h0))
  rw [← vz, neg_sub] at g
  refine subM_exact m fz fs (bg ?_) g
  have a1 := abs_add_le (val s) (val t)
  have a2 := ((vz ▸ lcr_rnd m _ : RndM (val z) (val s + val t)).abs_le a1).2
  have a3 := abs_sub (val z) (val s)
  have : |val z - val s| ≤ 2 ^ 103 := by linarith only [a1, a2, a3, hts, h1]
  exact this.trans (by norm_num)

private theorem half_spec : Fin64 (d64 wHalfFs) ∧ val (d64 wHalfFs) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalfFs) (q := 1 / 2) (by decide +kernel)
  push_cast at v; exact ⟨f, v⟩

/-- **The root** of a double-double. -/
private theorem rootD_spec (m : Mode) {s : Binary64 × Binary64} (fh : Fin64 s.1) (fl : Fin64 s.2)
    {q : ℝ} (hq : 1 / 2 ^ 30 ≤ q) (hq' : q ≤ 2 ^ 28)
    (h : |val s.1 - q * q| ≤ 41 / 10 / 2 ^ 53 * (q * q))
    (hl : |val s.1 + val s.2 - q * q| ≤ 1 / 2 ^ 101 * (q * q)) :
    Fin64 (rootD m s).1 ∧ Fin64 (rootD m s).2 ∧
      val (rootD m s).1 = Model.roundAt fmt (√(val s.1)) m ∧ 99 / 100 * q ≤ val (rootD m s).1 ∧
      Fin64 (ExecFloat.Binary.div (d64 wHalfFs) (rootD m s).1 m) ∧
      |val (rootD m s).1 + val (rootD m s).2 *
        val (ExecFloat.Binary.div (d64 wHalfFs) (rootD m s).1 m) - q| ≤ 1 / 2 ^ 100 * q ∧
      |val (rootD m s).2 * val (ExecFloat.Binary.div (d64 wHalfFs) (rootD m s).1 m)| ≤
        42 / 10 / 2 ^ 53 * q := by
  have hq0 : 0 < q := by linarith only [hq]
  have hqq : 0 < q * q := mul_pos hq0 hq0
  have hqq2 : q * q ≤ 2 ^ 56 := by
    have := mul_le_mul hq' hq' hq0.le (by norm_num); linarith only [this]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have hsh : 0 ≤ val s.1 := by linarith only [h1, hqq]
  have bsh : val s.1 ≤ 2 ^ 57 := by linarith only [h2, hqq2]
  have bsl : |val s.2| ≤ 2 ^ 57 := by
    rw [abs_le]; constructor <;> linarith only [h1, h2, l1, l2, hqq2, hqq]
  obtain ⟨fr, vr⟩ := sqrtM_spec m fh hsh
  have rr : RndM (val (rootD m s).1) (√(val s.1)) := by
    rw [show val (rootD m s).1 = _ from vr]; exact lcr_rnd m _
  have hs0 := Real.sqrt_nonneg (val s.1)
  have bs : √(val s.1) ≤ 2 ^ 57 := by
    rw [Real.sqrt_le_left (by norm_num)]; exact bsh.trans (by norm_num)
  have br : |val (rootD m s).1| ≤ 2 ^ 58 := by
    have := (rr.abs_le (le_of_eq (abs_of_nonneg hs0))).2; linarith only [this, bs]
  have fr' : Fin64 (rootD m s).1 := fr
  obtain ⟨fe, re⟩ := oFma m (neg_fin fr') fr' fh (by
    have a1 := abs_add_le (val (-(rootD m s).1) * val (rootD m s).1) (val s.1)
    rw [val_neg fr', abs_mul, abs_neg, abs_of_nonneg hsh] at a1
    have := mul_le_mul br br (abs_nonneg _) (by norm_num)
    rw [val_neg fr']
    exact le_trans (by linarith only [a1, this, bsh]) (by norm_num : (2 : ℝ) ^ 120 ≤ 2 ^ 200))
  have be : |val (-(rootD m s).1) * val (rootD m s).1 + val s.1| ≤ 2 ^ 118 := by
    have a1 := abs_add_le (val (-(rootD m s).1) * val (rootD m s).1) (val s.1)
    rw [val_neg fr', abs_mul, abs_neg, abs_of_nonneg hsh] at a1
    have := mul_le_mul br br (abs_nonneg _) (by norm_num)
    rw [val_neg fr']
    linarith only [a1, this, bsh]
  have be' := (re.abs_le be).2
  obtain ⟨fn, rn⟩ := oAdd m fe fl (by
    have := abs_add_le (val (ExecFloat.Binary.fma (-(rootD m s).1) (rootD m s).1 s.1 m)) (val s.2)
    linarith only [this, be', bsl])
  rw [val_neg fr'] at re
  -- `i`
  obtain ⟨f5, v5⟩ := half_spec
  have rlo : 1 / 2 ^ 31 ≤ val (rootD m s).1 := by
    have h3 : 1 / 2 * q ≤ √(val s.1) := Real.le_sqrt_of_sq_le (by linarith only [h1, hqq, sq q])
    rw [RndM, abs_of_nonneg hs0] at rr
    have h4 := (abs_le.1 rr).1
    have h5 : 51 / 100 / 2 ^ 30 ≤ q * (51 / 100) := by linarith only [hq]
    have h6 : 9 / 10 * q ≤ √(val s.1) := Real.le_sqrt_of_sq_le (by linarith only [h1, hqq, sq q])
    linarith only [h4, h5, h6, hq]
  have rp : 0 < val (rootD m s).1 := lt_of_lt_of_le (by norm_num) rlo
  obtain ⟨fi, ri⟩ := oDiv m f5 fr' rp.ne' (by
    rw [v5, abs_of_pos (by positivity), div_le_iff₀ rp]
    have := mul_le_mul_of_nonneg_left rlo (by norm_num : (0 : ℝ) ≤ 2 ^ 200)
    linarith only [this])
  rw [v5] at ri
  obtain ⟨-, k1, -, k2, k3⟩ := rootM_real hq (hq'.trans (by norm_num)) hs0
    (Real.mul_self_sqrt hsh) h hl rr re rn ri
  exact ⟨fr, fn, vr, k1, fi, k2, k3⟩

/-- **The sum** `b + s + n·i` as `X + T`. -/
private theorem sumD_spec (m : Mode) {b s r n : Binary64} (fb : Fin64 b) (fs : Fin64 s) (fn : Fin64 n)
    (fi : Fin64 (ExecFloat.Binary.div (d64 wHalfFs) r m)) {Z : ℝ} (hb : 1 ≤ val b)
    (hs0 : 0 ≤ val s) (hsb : val s ≤ val b) (hb1 : val b ≤ 2 ^ 51) (hZ1 : 1 ≤ Z)
    (hZ : |val b + val s + val n * val (ExecFloat.Binary.div (d64 wHalfFs) r m) - Z| ≤
      9 / 8 / 2 ^ 99 * Z)
    (hp : |val n * val (ExecFloat.Binary.div (d64 wHalfFs) r m)| ≤ 42 / 10 / 2 ^ 53 * Z) :
    DdArg (sumD m b s r n).1 (sumD m b s r n).2 Z := by
  have hbs : |val b + val s| ≤ 2 ^ 52 := by
    rw [abs_of_nonneg (by linarith only [hb, hs0])]; linarith only [hsb, hb1]
  have bZ : Z ≤ 2 ^ 53 := by
    have h1 := (abs_le.1 hZ).1
    have h2 := (abs_le.1 hp).2
    have h3 := (abs_le.1 hbs).2
    linarith only [h1, h2, h3, hZ1]
  have hbs' : |val b + val s| ≤ 2 ^ 200 := hbs.trans (by norm_num)
  obtain ⟨fX, vX⟩ := addM_spec m fb fs (bg hbs')
  have rX := (oAdd m fb fs hbs').2
  have bX := (rX.abs_le hbs).2
  obtain ⟨f1, v1⟩ := oFirst m fb fs fX vX (by
      rw [abs_of_nonneg hs0, abs_of_nonneg (by linarith only [hb])]; exact hsb)
    (by rw [abs_of_nonneg (by linarith only [hb])]; linarith only [hb])
    (by rw [abs_of_nonneg (by linarith only [hb])]; linarith only [hb1])
  have e0 : val s - val (ExecFloat.Binary.sub (ExecFloat.Binary.add b s m) b m) =
      val b + val s - val (ExecFloat.Binary.add b s m) := by rw [v1]; ring
  have b0 : |val b + val s - val (ExecFloat.Binary.add b s m)| ≤ 2 ^ 54 := by
    have := abs_sub (val b + val s) (val (ExecFloat.Binary.add b s m))
    linarith only [this, hbs, bX]
  obtain ⟨f0, r0⟩ := oSub m fs f1 (by rw [e0]; exact b0.trans (by norm_num))
  rw [e0] at r0
  have b0' := (r0.abs_le b0).2
  obtain ⟨fT, rT⟩ := oFma m fn fi f0 (by
    have := abs_add_le (val n * val (ExecFloat.Binary.div (d64 wHalfFs) r m))
      (val (ExecFloat.Binary.sub s (ExecFloat.Binary.sub (ExecFloat.Binary.add b s m) b m) m))
    linarith only [this, hp, b0', bZ])
  obtain ⟨k1, k2, k3, k4⟩ := sumM_real (by linarith only [hb]) hs0 hZ1 hZ hp rX r0 rT
  refine ⟨fX, fT, le_trans (by linarith only [hZ1]) k1, .inl (k2.trans ?_), k3, k4⟩
  exact le_trans (by linarith only [bZ]) (by norm_num : (2 : ℝ) ^ 54 ≤ 2 ^ (1020 : ℤ))

/-- From `2^50` on. -/
private theorem huge_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 2 ^ 50 ≤ val a)
    (h1 : val a ≤ 2 ^ (1022 : ℤ)) {q : ℝ} (hq0 : 0 ≤ q) (hq : |q * q - val a * val a| ≤ 1) :
    DdArg (ExecFloat.Binary.add a a m) (d64 wZero64) (val a + q) := by
  obtain ⟨fX, vX⟩ := NF.nf_double m fa (le_trans (by norm_num) h0) (h1.trans (by norm_num))
  obtain ⟨f50, v50⟩ := of_decodes (w := wP50) (q := 2 ^ 50) (by decide +kernel)
  push_cast at v50
  have F := fsHuge_spec fa (fun h => absurd ((lt_iff fa f50).1 h) (by rw [v50]; exact not_lt.2 h0))
    h1 hq0 hq
  have vN : val (a + a) = 2 * val a := by
    rw [add_val F.fX, ← two_mul, roundAt_of_onGrid (onGrid_two_mul (onGrid_val fa))]
  have e : val (ExecFloat.Binary.add a a m) = val (a + a) := by rw [vN]; exact vX
  have hp : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  refine ⟨fX, F.fT, by rw [e]; exact F.h0, .inr ⟨sp64_zero64.2, ?_⟩, ?_, ?_⟩
  · rw [e, vN]
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1022 : ℤ) * 2 := by
      rw [← zpow_add_one₀ (by norm_num)]; norm_num
    linarith only [this, h1]
  · rw [sp64_zero64.2, e, vN, abs_zero]; positivity
  · rw [e]
    have := F.hZ
    linarith only [this, hp, hq0]

/-- `i = 0.5/a` for a large `a`. -/
private theorem inv_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (h : 2 ^ 25 ≤ val a) :
    Fin64 (ExecFloat.Binary.div (d64 wHalfFs) a m) ∧
      |val (ExecFloat.Binary.div (d64 wHalfFs) a m) - 1 / 2 / val a| ≤ 1 / 2 ^ 77 ∧
      |val (ExecFloat.Binary.div (d64 wHalfFs) a m)| ≤ 1001 / 1000 / 2 ^ 26 := by
  obtain ⟨f5, v5⟩ := half_spec
  have ha : 0 < val a := lt_of_lt_of_le (by norm_num) h
  have hw := fs_inv h
  have hw0 : 0 < 1 / 2 / val a := by positivity
  obtain ⟨fi, ri⟩ := oDiv m f5 fa ha.ne' (by
    rw [v5, abs_of_pos hw0]; exact hw.trans (by norm_num))
  rw [v5] at ri
  have hw1 : |1 / 2 / val a| ≤ 1 / 2 ^ 26 := by rw [abs_of_pos hw0]; exact hw
  obtain ⟨e1, e2⟩ := ri.abs_le hw1
  exact ⟨fi, e1.trans (by norm_num), e2.trans (by norm_num)⟩

private theorem p_consts : (Fin64 (d64 wP25) ∧ val (d64 wP25) = 2 ^ 25) ∧
    (Fin64 (d64 wP50) ∧ val (d64 wP50) = 2 ^ 50) := by
  obtain ⟨f, v⟩ := of_decodes (w := wP25) (q := 2 ^ 25) (by decide +kernel)
  obtain ⟨f', v'⟩ := of_decodes (w := wP50) (q := 2 ^ 50) (by decide +kernel)
  push_cast at v v'; exact ⟨⟨f, v⟩, f', v'⟩

/-! ## `asinh` -/

private theorem asSqD_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a)
    (h1 : val a ≤ 2 ^ 25) :
    Fin64 (asSqD m a).1 ∧ Fin64 (asSqD m a).2 ∧
      |val (asSqD m a).1 - (1 + val a * val a)| ≤ 41 / 10 / 2 ^ 53 * (1 + val a * val a) ∧
      |val (asSqD m a).1 + val (asSqD m a).2 - (1 + val a * val a)| ≤
        1 / 2 ^ 101 * (1 + val a * val a) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  set S := 1 + val a * val a with hS
  have hAA : 0 ≤ val a * val a := mul_self_nonneg _
  have hAA2 : val a * val a ≤ 2 ^ 50 := by
    have := mul_le_mul h1 h1 h0 (by norm_num); linarith only [this]
  have eS : val a * val a + val (d64 wOne64) = S := by rw [v1, hS]; ring
  have hS1 : 1 ≤ S := by linarith only [hS, hAA]
  have hS2 : S ≤ 2 ^ 51 := by linarith only [hS, hAA2]
  have aS : |S| = S := abs_of_pos (by linarith only [hS1])
  have bS : |val a * val a + val (d64 wOne64)| ≤ 2 ^ 200 := by
    rw [eS, aS]; exact hS2.trans (by norm_num)
  obtain ⟨fh, rh⟩ := oFma m fa fa f1 bS
  rw [eS, RndM, aS] at rh
  have fh' : Fin64 (asSqD m a).1 := fh
  have rh' : |val (asSqD m a).1 - S| ≤ S / 2 ^ 52 + 1 / 2 ^ 199 := rh
  obtain ⟨x1, x2⟩ := abs_le.1 rh'
  obtain ⟨fc, rc⟩ := oSub m f1 fh' (by
    rw [v1, abs_le]; constructor <;> linarith only [x1, x2, hS1, hS2])
  rw [v1] at rc
  -- `1 - sh`, rounded once more at most
  have g : OnGrid (1 - val (asSqD m a).1) := by
    have hh1 : 1 ≤ val (asSqD m a).1 := by
      have := Model.roundAt_mono fmt (show (1 : ℝ) ≤ val a * val a + val (d64 wOne64) by
        rw [eS]; exact hS1) m
      rw [roundAtM_of_onGrid m onGrid_one, ← (fmaM_val m fa fa f1 (bg bS)).2] at this
      exact this
    have := onGrid_neg (sub_one_grid (onGrid_val fh') hh1 (by linarith only [x2, hS2]))
    rwa [neg_sub] at this
  obtain ⟨-, vc⟩ := subM_exact m f1 fh' (bg (by
    rw [v1, abs_le]; constructor <;> linarith only [x1, x2, hS1, hS2])) (by rw [v1]; exact g)
  rw [v1] at vc
  have es : val a * val a + val (ExecFloat.Binary.sub (d64 wOne64) (asSqD m a).1 m) =
      -(val (asSqD m a).1 - S) := by rw [vc, hS]; ring
  obtain ⟨fl, rl⟩ := oFma m fa fa fc (by
    rw [es, abs_neg]; exact rh'.trans (by linarith only [hS2]))
  rw [es, RndM, abs_neg] at rl
  have rl' : |val (asSqD m a).2 - -(val (asSqD m a).1 - S)| ≤
      |val (asSqD m a).1 - S| / 2 ^ 52 + 1 / 2 ^ 199 := rl
  refine ⟨fh, fl, by linarith only [rh', hS1], ?_⟩
  rw [show ∀ t : ℝ, val (asSqD m a).1 + t - S = t - -(val (asSqD m a).1 - S) from fun _ => by ring]
  linarith only [rl', rh', hS1]

/-- **The argument of `asinh`.** -/
theorem asXd_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a)
    (h1 : val a ≤ 2 ^ (1022 : ℤ)) :
    DdArg (asXd m a).1 (asXd m a).2 (val a + √(1 + val a * val a)) := by
  obtain ⟨⟨f25, v25⟩, f50, v50⟩ := p_consts
  have hS0 : 0 ≤ 1 + val a * val a := by linarith only [mul_self_nonneg (val a)]
  set q := √(1 + val a * val a) with hqd
  have hqq : q * q = 1 + val a * val a := Real.mul_self_sqrt hS0
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by linarith only [mul_self_nonneg (val a)])
  unfold asXd
  split_ifs with c50 c25
  · -- the root
    have h25 := (lt_iff fa f25).1 c25
    rw [v25] at h25
    obtain ⟨fh, fl, hh, hl⟩ := asSqD_spec m fa h0 h25.le
    have hqA : q ≤ 1 + val a := by
      rw [hqd, Real.sqrt_le_left (by linarith only [h0])]; linarith only [h0]
    rw [← hqq] at hh hl
    obtain ⟨fr, fn, vr, r0, fi, e2, e3⟩ := rootD_spec m fh fl (le_trans (by norm_num) hq1)
      (by linarith only [hqA, h25]) hh hl
    -- `max 1 a ≤ r`
    have hr : ∀ y : ℝ, OnGrid y → 0 ≤ y → y * y ≤ val (asSqD m a).1 →
        y ≤ val (rootD m (asSqD m a)).1 := fun y g y0 hy => by
      have := Model.roundAt_mono fmt (Real.le_sqrt_of_sq_le
        (show y ^ 2 ≤ val (asSqD m a).1 by rw [sq]; exact hy)) m
      rwa [roundAtM_of_onGrid m g, ← vr] at this
    have hsh : ∀ y : ℝ, OnGrid y → y ≤ 1 + val a * val a → y ≤ val (asSqD m a).1 := fun y g hy => by
      have b : |val a * val a + val (d64 wOne64)| ≤ 2 ^ 200 := by
        rw [wOne64_spec.2, abs_of_nonneg (by linarith only [hS0])]
        have := mul_le_mul h25.le h25.le h0 (by norm_num)
        linarith only [this]
      have := Model.roundAt_mono fmt (show y ≤ val a * val a + val (d64 wOne64) by
        rw [wOne64_spec.2]; linarith only [hy]) m
      rwa [roundAtM_of_onGrid m g, ← (fmaM_val m fa fa wOne64_spec.1 (bg b)).2] at this
    have r1 : 1 ≤ val (rootD m (asSqD m a)).1 := hr 1 onGrid_one zero_le_one
      (by rw [one_mul]; exact hsh 1 onGrid_one (by linarith only [mul_self_nonneg (val a)]))
    have ra : val a ≤ val (rootD m (asSqD m a)).1 := by
      refine hr _ (onGrid_val fa) h0 ?_
      have := (abs_le.1 hh).1
      rw [hqq] at this
      have h2 := mul_le_mul h25.le h25.le h0 (by norm_num)
      linarith only [this, h2]
    have rhi : val (rootD m (asSqD m a)).1 ≤ 2 ^ 51 := by
      have a1 := (abs_le.1 e2).2
      have a2 := (abs_le.1 e3).1
      linarith only [a1, a2, hqA, h25]
    refine sumD_spec m fr fa fn fi r1 h0 ra rhi (by linarith only [h0, hq1]) ?_ ?_
    · rw [show ∀ t : ℝ, val (rootD m (asSqD m a)).1 + val a + t - (val a + q) =
        val (rootD m (asSqD m a)).1 + t - q from fun _ => by ring]
      linarith only [e2, h0, hq1]
    · linarith only [e3, h0]
  · -- `2^25 ≤ a < 2^50`
    have h25 : 2 ^ 25 ≤ val a := by
      by_contra h; push Not at h; exact c25 ((lt_iff fa f25).2 (by rw [v25]; exact h))
    have h50 := (lt_iff fa f50).1 c50
    rw [v50] at h50
    obtain ⟨fi, e1, e2⟩ := inv_spec m fa h25
    obtain ⟨f1, v1⟩ := wOne64_spec
    have hqa : val a ≤ q := Real.le_sqrt_of_sq_le (by linarith only [sq (val a)])
    have hb := fs_big_as h25 (t := 1 / 2 / val a) (by rw [sub_self, abs_zero]; positivity)
    rw [← hqd] at hb
    refine sumD_spec m fa fa f1 fi (by linarith only [h25]) h0 le_rfl (by linarith only [h50])
      (by linarith only [h0, hq1]) ?_ ?_ <;> rw [v1, one_mul]
    · have a1 := abs_add_le (val (ExecFloat.Binary.div (d64 wHalfFs) a m) - 1 / 2 / val a)
        (val a + val a + 1 / 2 / val a - (val a + q))
      rw [show val (ExecFloat.Binary.div (d64 wHalfFs) a m) - 1 / 2 / val a +
        (val a + val a + 1 / 2 / val a - (val a + q)) =
          val a + val a + val (ExecFloat.Binary.div (d64 wHalfFs) a m) - (val a + q) by ring] at a1
      linarith only [a1, e1, hb, h25, hqa]
    · linarith only [e2, h25, hqa]
  · have h50 : 2 ^ 50 ≤ val a := by
      by_contra h; push Not at h; exact c50 ((lt_iff fa f50).2 (by rw [v50]; exact h))
    refine huge_spec m fa h50 h1 (by linarith only [hq1]) (le_of_eq ?_)
    rw [hqq, show 1 + val a * val a - val a * val a = 1 by ring, abs_one]

/-! ## `acosh` -/

private theorem acSqD_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (h1 : val x ≤ 2 ^ 25) :
    Fin64 (acSqD m x).1 ∧ Fin64 (acSqD m x).2 ∧
      |val (acSqD m x).1 - (val x * val x - 1)| ≤ 41 / 10 / 2 ^ 53 * (val x * val x - 1) ∧
      |val (acSqD m x).1 + val (acSqD m x).2 - (val x * val x - 1)| ≤
        1 / 2 ^ 101 * (val x * val x - 1) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have ax : |val x| = val x := abs_of_nonneg (by linarith only [h0])
  -- `g`, exact
  obtain ⟨fg, vg⟩ := subM_exact m fx f1 (bg (by
    rw [v1, abs_of_nonneg (by linarith only [h0])]
    exact le_trans (by linarith only [h1]) (by norm_num : (2 : ℝ) ^ 26 ≤ 2 ^ 200)))
    (by rw [v1]; exact sub_one_grid (onGrid_val fx) (by linarith only [h0]) (by linarith only [h1]))
  rw [v1] at vg
  -- `p` and `pl`
  have bp : |val x + val (d64 wOne64)| ≤ 2 ^ 200 := by
    rw [v1, abs_of_nonneg (by linarith only [h0])]
    exact le_trans (by linarith only [h1]) (by norm_num : (2 : ℝ) ^ 26 ≤ 2 ^ 200)
  obtain ⟨fp, vp⟩ := addM_spec m fx f1 (bg bp)
  have rp := (oAdd m fx f1 bp).2
  obtain ⟨f2, v2⟩ := oFirst m fx f1 fp vp (by rw [v1, ax, abs_one]; linarith only [h0])
    (by rw [ax]; linarith only [h0]) (by rw [ax]; linarith only [h1])
  rw [v1, RndM, show |val x + 1| = val x + 1 from abs_of_nonneg (by linarith only [h0])] at rp
  set g := ExecFloat.Binary.sub x (d64 wOne64) m
  set p := ExecFloat.Binary.add x (d64 wOne64) m
  obtain ⟨p1, p2⟩ := abs_le.1 rp
  have bpl : |val x + 1 - val p| ≤ 1001 / 1000 / 2 ^ 52 * (val x + 1) := by
    rw [abs_sub_comm]; linarith only [rp, h0]
  have e0 : val (d64 wOne64) - val (ExecFloat.Binary.sub p x m) = val x + 1 - val p := by
    rw [v1, v2]; ring
  obtain ⟨f3, r3⟩ := oSub m f1 f2 (by rw [e0]; exact bpl.trans (by linarith only [h1]))
  rw [e0] at r3
  set pl := ExecFloat.Binary.sub (d64 wOne64) (ExecFloat.Binary.sub p x m) m
  obtain ⟨e3, b3⟩ := r3.abs_le bpl
  have hg0 : 1 / 2 ^ 52 ≤ val g := by rw [vg]; linarith only [h0]
  have hg1 : val g ≤ 2 ^ 25 := by rw [vg]; linarith only [h1]
  have hgp : 0 < val g := by linarith only [hg0]
  set H := val x * val x - 1 with hH
  have hS : H = val g * (val x + 1) := by rw [hH, vg]; ring
  have hS0 : 1 / 2 ^ 51 ≤ H := by
    rw [hS]
    have := mul_le_mul hg0 (show 2 ≤ val x + 1 by linarith only [h0]) (by norm_num) hgp.le
    linarith only [this]
  have hS1 : H ≤ 2 ^ 51 := by
    have := mul_le_mul h1 h1 (by linarith only [h0]) (by norm_num); linarith only [this, hH]
  -- `g·(p - (x + 1))`
  have d1 : |val g * val p - H| ≤ 1001 / 1000 / 2 ^ 52 * H := by
    rw [hS, ← mul_sub, abs_mul, abs_of_pos hgp, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left bpl hgp.le
    linarith only [this]
  obtain ⟨t1, t2⟩ := abs_le.1 d1
  have bgp : |val g * val p| ≤ 1001 / 1000 * H := by
    rw [abs_le]; constructor <;> linarith only [t1, t2, hS0]
  have b200 : ∀ {y : ℝ}, |y| ≤ 2 * H → |y| ≤ 2 ^ 200 := fun h =>
    h.trans (le_trans (by linarith only [hS1]) (by norm_num : (2 : ℝ) ^ 52 ≤ 2 ^ 200))
  obtain ⟨fh, rh⟩ := oMul m fg fp (b200 (by linarith only [bgp, hS0]))
  obtain ⟨eh, -⟩ := rh.abs_le bgp
  set sh := ExecFloat.Binary.mul g p m with hsh
  have hd : |val sh - H| ≤ 2003 / 1000 / 2 ^ 52 * H := by
    have := abs_sub_le (val sh) (val g * val p) H
    linarith only [this, eh, d1, hS0]
  have ee : val g * val p + val (-sh) = -(val sh - val g * val p) := by rw [val_neg fh]; ring
  have be : |val g * val p + val (-sh)| ≤ 1002 / 1000 / 2 ^ 52 * H := by
    rw [ee, abs_neg]; linarith only [eh, hS0]
  obtain ⟨fe, re⟩ := oFma m fg fp (neg_fin fh) (b200 (by linarith only [be, hS0]))
  obtain ⟨e4, b4⟩ := re.abs_le be
  rw [ee] at e4
  have d2 : |val g * (val pl - (val x + 1 - val p))| ≤ 1002 / 1000 / 2 ^ 104 * H := by
    rw [abs_mul, abs_of_pos hgp, hS]
    have := mul_le_mul_of_nonneg_left (show |val pl - (val x + 1 - val p)| ≤
      1002 / 1000 / 2 ^ 104 * (val x + 1) by linarith only [e3, h0]) hgp.le
    linarith only [this]
  have es : |val g * val pl + val (ExecFloat.Binary.fma g p (-sh) m) - -(val sh - H)| ≤
      2005 / 1000 / 2 ^ 104 * H := by
    have e : val g * val pl + val (ExecFloat.Binary.fma g p (-sh) m) - -(val sh - H) =
        val g * (val pl - (val x + 1 - val p)) +
          (val (ExecFloat.Binary.fma g p (-sh) m) - -(val sh - val g * val p)) := by
      rw [hS]; ring
    rw [e]
    have := abs_add_le (val g * (val pl - (val x + 1 - val p)))
      (val (ExecFloat.Binary.fma g p (-sh) m) - -(val sh - val g * val p))
    linarith only [this, d2, e4, hS0]
  have bs : |val g * val pl + val (ExecFloat.Binary.fma g p (-sh) m)| ≤ 2004 / 1000 / 2 ^ 52 * H := by
    have := abs_sub_abs_le_abs_sub (val g * val pl + val (ExecFloat.Binary.fma g p (-sh) m))
      (-(val sh - H))
    rw [abs_neg] at this
    linarith only [this, es, hd, hS0]
  obtain ⟨fl, rl⟩ := oFma m fg f3 fe (b200 (by linarith only [bs, hS0]))
  obtain ⟨el, -⟩ := rl.abs_le bs
  refine ⟨fh, fl, (show |val sh - H| ≤ _ by linarith only [hd, hS0]), ?_⟩
  show |val sh + val (ExecFloat.Binary.fma g pl (ExecFloat.Binary.fma g p (-sh) m) m) - H| ≤ _
  have a1 := abs_add_le (val (ExecFloat.Binary.fma g pl (ExecFloat.Binary.fma g p (-sh) m) m) -
    (val g * val pl + val (ExecFloat.Binary.fma g p (-sh) m)))
    (val g * val pl + val (ExecFloat.Binary.fma g p (-sh) m) - -(val sh - H))
  rw [show ∀ u w h s : ℝ, u - w + (w - -(s - h)) = s + u - h from fun _ _ _ _ => by ring] at a1
  linarith only [a1, el, es, hS0]

/-- **The argument of `acosh`.** -/
theorem acXd_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (h1 : val x ≤ 2 ^ (1022 : ℤ)) :
    DdArg (acXd m x).1 (acXd m x).2 (val x + √(val x * val x - 1)) := by
  obtain ⟨⟨f25, v25⟩, f50, v50⟩ := p_consts
  have hA0 : 0 < val x := by linarith only [h0]
  have hS : 1 / 2 ^ 52 ≤ val x * val x - 1 := by
    have := mul_le_mul h0 h0 (by norm_num) hA0.le; linarith only [this]
  set q := √(val x * val x - 1) with hqd
  have hqq : q * q = val x * val x - 1 := Real.mul_self_sqrt (by linarith only [hS])
  have hq0 : 1 / 2 ^ 30 ≤ q := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hS)
  have hqx : q ≤ val x := by
    rw [hqd, Real.sqrt_le_left hA0.le]; linarith only [sq (val x)]
  unfold acXd
  split_ifs with c50 c25
  · have h25 := (lt_iff fx f25).1 c25
    rw [v25] at h25
    obtain ⟨fh, fl, hh, hl⟩ := acSqD_spec m fx h0 h25.le
    rw [← hqq] at hh hl
    obtain ⟨fr, fn, vr, r0, fi, e2, e3⟩ := rootD_spec m fh fl hq0 (by linarith only [hqx, h25]) hh hl
    have hrx : val (rootD m (acSqD m x)).1 ≤ val x := by
      rw [vr, ← roundAtM_of_onGrid m (onGrid_val fx)]
      refine Model.roundAt_mono fmt ?_ m
      rw [Real.sqrt_le_left hA0.le]
      have h2 := mul_le_mul h25.le h25.le hA0.le (by norm_num)
      linarith only [sq (val x), (abs_le.1 hh).2, hqq, h2]
    refine sumD_spec m fx fr fn fi (by linarith only [h0]) (by linarith only [r0, hq0]) hrx
      (by linarith only [h25]) (by linarith only [h0, hq0]) ?_ ?_
    · rw [show ∀ t : ℝ, val x + val (rootD m (acSqD m x)).1 + t - (val x + q) =
        val (rootD m (acSqD m x)).1 + t - q from fun _ => by ring]
      linarith only [e2, hA0, hq0]
    · linarith only [e3, hA0]
  · have h25 : 2 ^ 25 ≤ val x := by
      by_contra h; push Not at h; exact c25 ((lt_iff fx f25).2 (by rw [v25]; exact h))
    have h50 := (lt_iff fx f50).1 c50
    rw [v50] at h50
    obtain ⟨fi, e1, e2⟩ := inv_spec m fx h25
    obtain ⟨f1, v1⟩ := of_decodes (w := wMOne64) (q := -1) (by decide +kernel)
    push_cast at v1
    have hb := fs_big_ac h25 (t := 1 / 2 / val x) (by rw [sub_self, abs_zero]; positivity)
    rw [← hqd] at hb
    refine sumD_spec m fx fx f1 fi (by linarith only [h25]) hA0.le le_rfl (by linarith only [h50])
      (by linarith only [h0, hq0]) ?_ ?_ <;> rw [v1, neg_one_mul]
    · have a1 := abs_sub (val x + val x + -(1 / 2 / val x) - (val x + q))
        (val (ExecFloat.Binary.div (d64 wHalfFs) x m) - 1 / 2 / val x)
      rw [show val x + val x + -(1 / 2 / val x) - (val x + q) -
        (val (ExecFloat.Binary.div (d64 wHalfFs) x m) - 1 / 2 / val x) =
          val x + val x + -val (ExecFloat.Binary.div (d64 wHalfFs) x m) - (val x + q) by ring] at a1
      linarith only [a1, e1, hb, h25, hq0]
    · rw [abs_neg]; linarith only [e2, h25, hq0]
  · have h50 : 2 ^ 50 ≤ val x := by
      by_contra h; push Not at h; exact c50 ((lt_iff fx f50).2 (by rw [v50]; exact h))
    refine huge_spec m fx h50 h1 (by linarith only [hq0]) (le_of_eq ?_)
    rw [hqq, show val x * val x - 1 - val x * val x = -1 by ring, abs_neg, abs_one]

/-! ## `atanh` -/

/-- **The argument of `atanh`.** -/
theorem atXd_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h1 : |val x| ≤ 1 - 1 / 2 ^ 53) :
    DdArg (atXd m x).1 (atXd m x).2 ((1 + val x) / (1 - val x)) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨f5, v5⟩ := half_spec
  obtain ⟨x1, x2⟩ := abs_le.1 h1
  have fnx := neg_fin fx
  have vnx := val_neg fx
  have a1 : |(1 : ℝ)| = 1 := abs_one
  have hN : 1 / 2 ^ 54 ≤ 1 + val x := by linarith only [x1]
  have hM : 1 / 2 ^ 54 ≤ 1 - val x := by linarith only [x2]
  have small : ∀ {y : ℝ}, |y| ≤ 2 ^ 100 → |y| ≤ 2 ^ 200 := fun h => h.trans (by norm_num)
  -- `n`, `nl`
  have bn : |val (d64 wOne64) + val x| ≤ 2 := by
    rw [v1, abs_le]; constructor <;> linarith only [x1, x2]
  have bn' := small (bn.trans (by norm_num))
  obtain ⟨fn, vn⟩ := addM_spec m f1 fx (bg bn')
  have rn := (oAdd m f1 fx bn').2
  obtain ⟨f2, v2⟩ := oFirst m f1 fx fn vn (by rw [v1, a1]; linarith only [h1])
    (by rw [v1, a1]; norm_num) (by rw [v1, a1]; norm_num)
  have bn2 := (rn.abs_le bn).2
  rw [v1] at rn v2
  set n := ExecFloat.Binary.add (d64 wOne64) x m
  have e1 : val x - val (ExecFloat.Binary.sub n (d64 wOne64) m) = 1 + val x - val n := by
    rw [v2]; ring
  have bnl : |1 + val x - val n| ≤ 5 := by
    rw [v1] at bn
    have := abs_sub (1 + val x) (val n); linarith only [this, bn, bn2]
  obtain ⟨fnl, rnl⟩ := oSub m fx f2 (by rw [e1]; exact small (bnl.trans (by norm_num)))
  rw [e1] at rnl
  have bnl2 := (rnl.abs_le bnl).2
  set nl := ExecFloat.Binary.sub x (ExecFloat.Binary.sub n (d64 wOne64) m) m
  -- `D`, `dl`
  have bD : |val (d64 wOne64) + val (-x)| ≤ 2 := by
    rw [v1, vnx, abs_le]; constructor <;> linarith only [x1, x2]
  have bD' := small (bD.trans (by norm_num))
  obtain ⟨fD, vD⟩ := addM_spec m f1 fnx (bg bD')
  have rD := (oAdd m f1 fnx bD').2
  obtain ⟨f3, v3⟩ := oFirst m f1 fnx fD vD (by rw [v1, a1, vnx, abs_neg]; linarith only [h1])
    (by rw [v1, a1]; norm_num) (by rw [v1, a1]; norm_num)
  have bD2 := (rD.abs_le bD).2
  rw [v1, vnx, ← sub_eq_add_neg] at rD
  rw [v1] at v3
  set D := ExecFloat.Binary.add (d64 wOne64) (-x) m
  have e2 : val (-x) - val (ExecFloat.Binary.sub D (d64 wOne64) m) = 1 - val x - val D := by
    rw [v3, vnx]; ring
  have bdl : |1 - val x - val D| ≤ 5 := by
    rw [v1, vnx, ← sub_eq_add_neg] at bD
    have := abs_sub (1 - val x) (val D); linarith only [this, bD, bD2]
  obtain ⟨fdl, rdl⟩ := oSub m fnx f3 (by rw [e2]; exact small (bdl.trans (by norm_num)))
  rw [e2] at rdl
  have bdl2 := (rdl.abs_le bdl).2
  set dl := ExecFloat.Binary.sub (-x) (ExecFloat.Binary.sub D (d64 wOne64) m) m
  -- `X`
  have hD0 : 1 / 2 ^ 55 ≤ val D := by
    have := (abs_le.1 rD).1
    rw [abs_of_pos (by linarith only [hM] : 0 < 1 - val x)] at this
    linarith only [this, hM]
  have hDp : 0 < val D := lt_of_lt_of_le (by norm_num) hD0
  have bX : |val n / val D| ≤ 2 ^ 57 := by
    rw [abs_div, abs_of_pos hDp, div_le_iff₀ hDp]
    have := mul_le_mul_of_nonneg_left hD0 (by norm_num : (0 : ℝ) ≤ 2 ^ 57)
    linarith only [this, bn2]
  obtain ⟨fX, rX⟩ := oDiv m fn fD hDp.ne' (small (bX.trans (by norm_num)))
  have bX2 : |val (ExecFloat.Binary.div n D m)| ≤ 2 ^ 58 := by
    have := (rX.abs_le bX).2; linarith only [this]
  set X := ExecFloat.Binary.div n D m
  have bm : ∀ {u w : Binary64}, |val u| ≤ 6 → |val w| ≤ 6 → |val (-X) * val u + val w| ≤ 2 ^ 62 :=
    fun {u w} hu hw => by
      rw [val_neg fX]
      have a1 := abs_add_le (-val X * val u) (val w)
      rw [abs_mul, abs_neg] at a1
      have := mul_le_mul bX2 hu (abs_nonneg _) (by norm_num)
      linarith only [a1, this, hw]
  -- the remainder
  have bn6 : |val n| ≤ 6 := by linarith only [bn2]
  have bD6 : |val D| ≤ 6 := by linarith only [bD2]
  have bnl6 : |val nl| ≤ 6 := by linarith only [bnl2]
  have bdl6 : |val dl| ≤ 6 := by linarith only [bdl2]
  obtain ⟨g1, r1⟩ := oFma m (neg_fin fX) fD fn (small ((bm bD6 bn6).trans (by norm_num)))
  obtain ⟨g2, r2⟩ := oFma m (neg_fin fX) fdl fnl (small ((bm bdl6 bnl6).trans (by norm_num)))
  have b1 := (r1.abs_le (bm bD6 bn6)).2
  have b2 := (r2.abs_le (bm bdl6 bnl6)).2
  have bs : |val (ExecFloat.Binary.fma (-X) D n m) + val (ExecFloat.Binary.fma (-X) dl nl m)| ≤
      2 ^ 64 := by
    have := abs_add_le (val (ExecFloat.Binary.fma (-X) D n m))
      (val (ExecFloat.Binary.fma (-X) dl nl m))
    linarith only [this, b1, b2]
  obtain ⟨g3, r3⟩ := oAdd m g1 g2 (small (bs.trans (by norm_num)))
  have b3 := (r3.abs_le bs).2
  have bc : |val (d64 wHalfFs) * val X + val (d64 wHalfFs)| ≤ 2 ^ 59 := by
    have a1 := abs_add_le (val (d64 wHalfFs) * val X) (val (d64 wHalfFs))
    rw [v5, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at a1
    rw [v5]; linarith only [a1, bX2]
  obtain ⟨g4, r4⟩ := oFma m f5 fX f5 (small (bc.trans (by norm_num)))
  have b4 := (r4.abs_le bc).2
  have b5 := mul_le_mul b3 b4 (abs_nonneg _) (by positivity)
  obtain ⟨g5, r5⟩ := oMul m g3 g4 (by
    rw [abs_mul]; exact b5.trans (by norm_num))
  rw [val_neg fX] at r1 r2
  rw [v5] at r4
  obtain ⟨k1, k2, k3, k4⟩ := quotM_real hN hM (by ring) rn rnl rD rdl rX r1 r2 r3 r4 r5
  have hM0 : 0 < 1 - val x := by linarith only [hM]
  have z0 : 1 / 2 ^ 55 ≤ (1 + val x) / (1 - val x) := by
    rw [le_div_iff₀ hM0]; linarith only [x1, x2]
  have z1 : (1 + val x) / (1 - val x) ≤ 2 ^ 54 := by
    rw [div_le_iff₀ hM0]; linarith only [x2]
  refine ⟨fX, g5, le_trans (by linarith only [z0]) k1, .inl (k2.trans ?_), k3, k4⟩
  exact le_trans (by linarith only [z1]) (by norm_num : (2 : ℝ) ^ 55 ≤ 2 ^ (1020 : ℤ))

end Mathri.Asinh
