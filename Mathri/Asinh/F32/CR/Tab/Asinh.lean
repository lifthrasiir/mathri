/-
`asinhf` by cells (docs/asinhf.md), in any rounding mode.

* `2^-4 ≤ |x| < 8`: with `a = |x|` in binary64, `d = a - c` from the centre `c` of its cell, `r` is
  `c0 + … + c5·d⁵` with the sign of `x`, and `|r| ≤ arsinh |x| ≤ |r|·(1 + 2^-37)` (`asKerM_spec`, from the
  table's checks `asTabOK`);
* `2^-12 ≤ |x| < 2^-4`: Taylor's polynomial (`oddM`), within `2^-39·|r|`;
* below and from 8 up: one FMA and the kernel of the logarithms (`asEnd`).

The program `asFn` returns `rnd` of one end where that of the other is the same word
(`Mathri.Log.LK.bracketEqIR`), and runs the slow program `f` elsewhere and on the other inputs.
-/
module

public import Mathri.Asinh.F32.CR.Tab.Eval
public import Mathri.Asinh.F32.CR.Tab.Cell
public import Mathri.Asinh.F32.CR.Tab.Odd
public import Mathri.Log.F32.CR.LK.Fn
public import Mathri.Asinh.F32.CR.Tab.End
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log.LK (tabAt bracketEqIR bracketEqIR_evalM slowIR slowIR_evalM isRound_of_eq)

/-- `2^-37`, `2^-39` and `-2^-39`. -/
def wA37 : Nat := 0x3da0000000000000
def wA39 : Nat := 0x3d80000000000000
def wAm39 : Nat := 0xbd80000000000000

section
variable (m : Mode)

/-- The kernel on the word `ax` of `|x|` and `X`, `x` in binary64. -/
def asKerM (W : List (BitVec 64)) (ax : BitVec 32) (X : Binary64) : Binary64 :=
  a64Sgn (evalA m (tabAt W (ixA ax)) (tabAt W (ixA ax ||| 1#32)) (tabAt W (ixA ax ||| 2#32))
    (tabAt W (ixA ax ||| 3#32)) (tabAt W (ixA ax ||| 4#32)) (tabAt W (ixA ax ||| 5#32))
    (sub64M m (ExecFloat.Binary.ofNatBits (absW X).toNat) (ctrA (absW X)))) X

/-- `r·(1 + c)`. -/
def upM (c : Nat) (r : Binary64) : Binary64 := fma64M m r (f64w c) r

/-- `rnd a` if `rnd b` is the same, else `y`. -/
def eqOr (a b : Binary64) (y : Binary32) : Binary32 :=
  if rndM m a = rndM m b then rndM m a else y

/-- The arm of the small arguments of an odd function, with the two ends at `±c`. -/
def oddArm (c1 c2 c3 c4 lo hi : Nat) (f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  eqOr m (upM m lo (oddM m c1 c2 c3 c4 (extM m x))) (upM m hi (oddM m c1 c2 c3 c4 (extM m x))) (f x)

def asShell (W : List (BitVec 64)) (f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let ax := F32.wordOf x &&& 0x7fffffff#32
  if (ax - 0x3d800000#32).toNat < (0x03800000#32).toNat then
    eqOr m (asKerM m W ax (extM m x)) (upM m wA37 (asKerM m W ax (extM m x))) (f x)
  else if (ax - 0x39800000#32).toNat < (0x04000000#32).toNat then
    oddArm m 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7
      wAm39 wA39 f x
  else asEnd m f x

end

/-! ## The program -/

/-- The kernel, in the context `[ax, ux, x]`. -/
def asKerIR (W : List (BitVec 64)) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "arsinh |x| = G(|x|): a polynomial of degree 5 in d = |x| - centre of the cell of") <|
  .note (.rem "|x|, a row of 8 words at idx per cell (c0..c5, by Estrin's scheme with FMA).") <|
  .let_ "xd" (.ext (v# 2))
  (.let_ "idx" (.and (.shr (.isub (v# 1) (.word 0x3d800000#32)) 16) (.word 0x3f8#32))
  (.let_ "absw" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.note (.rem "d = |x| - centre of its cell (exact): the centre keeps the top bits of |x| and") <|
  .note (.rem "sets bit 47") <|
  .let_ "d" (.sub64 (.ofBits64 (v# 0)) (.ofBits64 (.or (.and (v# 0) (.word 0xffff000000000000#64))
      (.word 0x0000800000000000#64))))
  (.let_ "d2" (.mul64 (v# 0) (v# 0))
    (.note (.rem "the polynomial, with the sign of x put on by xor") <|
    .ofBits64 (.xor (.bits64
      (.fma64 (v# 0)
        (.fma64 (v# 0)
          (.fma64 (v# 1) (.ofBits64 (.table "" W (.or (v# 3) (.word 5#32))))
            (.ofBits64 (.table "" W (.or (v# 3) (.word 4#32)))))
          (.fma64 (v# 1) (.ofBits64 (.table "" W (.or (v# 3) (.word 3#32))))
            (.ofBits64 (.table "" W (.or (v# 3) (.word 2#32))))))
        (.fma64 (v# 1) (.ofBits64 (.table "" W (.or (v# 3) (.word 1#32))))
          (.ofBits64 (.table "" W (v# 3))))))
      (.and (.bits64 (v# 4)) (.word wSgn64))))))))

theorem asKerIR_evalM (m : Mode) (W : List (BitVec 64)) (ax ux : BitVec 32) (x : Binary32) :
    (asKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      asKerM m W ax (extM m x) := by
  simp only [asKerIR, Exp.evalM, Env.get]
  rfl

/-- The small arguments' kernel at `x`. -/
def oddIR (c1 c2 c3 c4 : Nat) {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .f64 :=
  .note (.rem "y = x + x^3*(c1 + c2*x^2 + c3*x^4 + c4*x^6), Taylor's polynomial of an odd") <|
  .note (.rem "function") <|
  .let_ "xd" (.ext x)
  (.let_ "x2" (.mul64 (v# 0) (v# 0))
    (.fma64 (.mul64 (v# 1) (v# 0))
      (.fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (v# 0) (.f64 c4) (.f64 c3))
        (.fma64 (v# 0) (.f64 c2) (.f64 c1))) (v# 1)))

/-- `oddArm` at `x`, with the slow program's call `sl`. -/
def oddArmIR (c1 c2 c3 c4 lo hi : Nat) {Γ : List Ty} (x : Exp Γ .f32)
    (sl : Exp (.f32 :: .f64 :: Γ) .f32) : Exp Γ .f32 :=
  .let_ "r" (oddIR c1 c2 c3 c4 x)
    (bracketEqIR (.fma64 (v# 0) (.f64 lo) (v# 0)) (.fma64 (v# 1) (.f64 hi) (v# 1)) sl)

theorem oddArmIR_evalM (m : Mode) (c1 c2 c3 c4 lo hi : Nat) {f : Binary32 → Binary32}
    {Γ : List Ty} {xe : Exp Γ .f32} {sl : Exp (.f32 :: .f64 :: Γ) .f32} {ρ : Env Γ} {x : Binary32}
    (hx : xe.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = x)
    (hs : ∀ y r, sl.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons r ρ)) = f x) :
    (oddArmIR c1 c2 c3 c4 lo hi xe sl).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      oddArm m c1 c2 c3 c4 lo hi f x := by
  have e : (oddIR c1 c2 c3 c4 xe).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        oddM m c1 c2 c3 c4 (extM m x) := by
    subst hx
    simp only [oddIR, Exp.evalM, Env.get]
    rfl
  have h := bracketEqIR_evalM m (Γ := .f64 :: Γ)
    (a := .fma64 (v# 0) (.f64 lo) (v# 0)) (b := .fma64 (v# 1) (.f64 hi) (v# 1))
    (slow := sl) (ρ := .cons (oddM m c1 c2 c3 c4 (extM m x)) ρ) rfl rfl (hs _ _)
  unfold oddArmIR
  rw [Exp.evalM, e, h]
  rfl

/-- `asinhf` with the table `W` and the slow program `f`. -/
def asFn (W : List (BitVec 64)) (f : Fn1) (slow name : String) : Fn1 where
  name := name
  body := .note (.rem "asinhf, correctly rounded: cell polynomials for 2^-4 <= |x| < 8,") <|
    .note (.rem "Taylor's polynomial for 2^-12 <= |x| < 2^-4, the logarithm of 2|x| above. A") <|
    .note (.rem "result is taken only where both ends of the error bracket round to the same") <|
    .note (.rem "float.") <|
    .let_ "ux" (.bits (v# 0))
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.expect (.ult (.isub (v# 0) (.word 0x3d800000#32)) (.word 0x03800000#32)) true)
      (.note (.rem "\n2^-4 <= |x| < 8: r is the cell polynomial; the other end of the bracket") <|
      .note (.rem "is r*(1 + 2^-37)") <|
      .let_ "r" (asKerIR W)
        (bracketEqIR (v# 0) (.fma64 (v# 1) (.f64 wA37) (v# 1)) (slowIR slow f (v# 4))))
      (.ite (.ult (.isub (v# 0) (.word 0x39800000#32)) (.word 0x04000000#32))
        (.note (.rem "\n2^-12 <= |x| < 2^-4: Taylor's polynomial, the bracket is r*(1 -+ 2^-39)") <|
        oddArmIR 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7
          wAm39 wA39 (v# 2) (slowIR slow f (v# 4)))
        (asEndIR slow f))))

/-- **The program in the mode `m` is the model.** -/
theorem asFn_runM (m : Mode) (W : List (BitVec 64)) (f : Fn1) (slow name : String) :
    (asFn W f slow name).runM m = asShell m W (f.runM m) := by
  funext x
  set ax := F32.wordOf x &&& 0x7fffffff#32 with hax
  let ρ : Env [.u32, .u32, .f32] := .cons ax (.cons (F32.wordOf x) (.cons x .nil))
  have h1 := bracketEqIR_evalM m (Γ := [.f64, .u32, .u32, .f32]) (a := v# 0)
    (b := .fma64 (v# 1) (.f64 wA37) (v# 1)) (slow := slowIR slow f (v# 4))
    (ρ := .cons (asKerM m W ax (extM m x)) ρ) rfl rfl
    (slowIR_evalM m slow f _ _)
  have h2 := oddArmIR_evalM m 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7
    0x3f9f1c71c71c71c7 wAm39 wA39 (f := f.runM m) (Γ := [.u32, .u32, .f32]) (xe := v# 2)
    (sl := slowIR slow f (v# 4)) (ρ := ρ) (x := x) rfl
    (fun _ _ => slowIR_evalM m slow f _ _)
  have e : (asFn W f slow name).runM m x =
      if decide ((ax - 0x3d800000#32).toNat < (0x03800000#32).toNat) = true then
        (bracketEqIR (v# 0) (.fma64 (v# 1) (.f64 wA37) (v# 1)) (slowIR slow f (v# 4))).evalM m
          (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons ((asKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) ρ)
      else if decide ((ax - 0x39800000#32).toNat < (0x04000000#32).toNat) = true then
        (oddArmIR 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7
          wAm39 wA39 (v# 2) (slowIR slow f (v# 4))).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ
      else (asEndIR slow f).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ := rfl
  rw [e, asEndIR_evalM, show (asKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = _ from
    asKerIR_evalM m W ax _ x, h1, h2]
  simp only [decide_eq_true_eq]
  rfl

/-! ## The two ends -/

private theorem rnd_le {r z B : ℝ} (h : |r - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B) :
    |r - z| ≤ B / 2 ^ 52 + 1 / 2 ^ 190 := by
  have hη := η_le
  have e : 2 * u * |z| = |z| / 2 ^ 52 := by rw [u_val]; ring
  have h1 : |z| / 2 ^ 52 ≤ B / 2 ^ 52 := div_le_div_of_nonneg_right hz (by norm_num)
  rw [e] at h
  linarith only [h, h1, hη, show 2 * ((1 : ℝ) / 2 ^ 200) ≤ 1 / 2 ^ 190 by norm_num]

/-- `r·(1 + c)` in any mode, for `2^-13 ≤ |r| ≤ 8` and `|c| ≤ 2^-30`. -/
theorem upM_spec (m : Mode) {c : Nat} {q : ℚ} (hc : decodes c q = true) (hq : |(q : ℝ)| ≤ 1 / 2 ^ 30)
    {r : Binary64} (fr : Fin64 r) (lo : 1 / 2 ^ 13 ≤ |val r|) (hi : |val r| ≤ 8) :
    Fin64 (upM m c r) ∧ |val (upM m c r) - val r * (1 + q)| ≤ |val r| / 2 ^ 50 := by
  obtain ⟨fc, vc⟩ := of_decodes hc
  have ac : |val (f64w c)| ≤ 1 := by
    rw [vc]; exact hq.trans (by norm_num)
  obtain ⟨f, e, -⟩ := rm_fma m fr fc fr hi ac hi (by norm_num)
  have ez : val r * val (f64w c) + val r = val r * (1 + q) := by rw [vc]; ring
  rw [ez] at e
  have hz : |val r * (1 + q)| ≤ |val r| * 2 := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    rw [abs_one]
    linarith only [hq, show (1 : ℝ) / 2 ^ 30 ≤ 1 by norm_num]
  refine ⟨f, (rnd_le e hz).trans ?_⟩
  linarith only [lo, show (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 13 / 2 ^ 52 by norm_num]

private theorem two149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 14 := by
  rw [zpow_neg, one_div]; exact inv_anti₀ (by norm_num) (by norm_num)

private theorem sixteen : (16 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num

/-- `eqOr` of two ends `r·(1 + p)`, `r·(1 + q)`, near enough, around `v`. -/
theorem eqOr_isRound (m : Mode) {a b : Binary64} {y : Binary32} {v R p q : ℝ}
    (hy : F32.IsRound m v y) (fa : Fin64 a) (fb : Fin64 b) (lo : 1 / 2 ^ 13 ≤ |R|) (hi : |R| ≤ 8)
    (ha : |val a - R * (1 + p)| ≤ |R| / 2 ^ 50) (hb : |val b - R * (1 + q)| ≤ |R| / 2 ^ 50)
    (h1 : p + 1 / 2 ^ 50 ≤ v / R - 1) (h2 : v / R - 1 ≤ q - 1 / 2 ^ 50) (hp : |p| ≤ 1 / 4)
    (hq : |q| ≤ 1 / 4) : F32.IsRound m v (eqOr m a b y) := by
  unfold eqOr
  split_ifs with he
  swap
  · exact hy
  have R0 : R ≠ 0 := by
    intro h; rw [h, abs_zero] at lo; norm_num at lo
  have hv : v = R * (v / R) := by field_simp
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  set k := v / R
  have big : ∀ {t c : ℝ}, |c| ≤ 1 / 4 → |t - R * (1 + c)| ≤ |R| / 2 ^ 50 →
      |t| ≤ 2 ^ (127 : ℤ) ∧ (2 : ℝ) ^ (-149 : ℤ) ≤ |t| := by
    intro t c hc ht
    obtain ⟨c1, c2⟩ := abs_le.1 hc
    have e1 : |R * (1 + c)| = |R| * (1 + c) := by
      rw [abs_mul, abs_of_pos (by linarith only [c1] : 0 < 1 + c)]
    have t1 := abs_le_of_sub ht
    have t2 := abs_le_of_sub (abs_sub_comm t (R * (1 + c)) ▸ ht)
    rw [e1] at t1 t2
    have u1 := mul_le_mul_of_nonneg_left c1 (abs_nonneg R)
    have u2 := mul_le_mul_of_nonneg_left c2 (abs_nonneg R)
    constructor
    · refine le_trans ?_ sixteen
      linarith only [t1, u2, hi, abs_nonneg R]
    · refine two149.trans ?_
      linarith only [t2, u1, lo]
  obtain ⟨Ba, La⟩ := big hp ha
  obtain ⟨Bb, -⟩ := big hq hb
  refine isRound_of_eq m fa fb ?_ Ba Bb La he
  rcases lt_or_gt_of_ne R0 with hR | hR
  · right
    rw [abs_of_neg hR] at a1 a2 b1 b2
    have w1 := mul_le_mul_of_nonpos_left h1 hR.le
    have w2 := mul_le_mul_of_nonpos_left h2 hR.le
    rw [hv]
    constructor <;> linarith only [a1, a2, b1, b2, w1, w2]
  · left
    rw [abs_of_pos hR] at a1 a2 b1 b2
    have w1 := mul_le_mul_of_nonneg_left h1 hR.le
    have w2 := mul_le_mul_of_nonneg_left h2 hR.le
    rw [hv]
    constructor <;> linarith only [a1, a2, b1, b2, w1, w2]

/-! ## The error -/

private theorem or_ix {i : BitVec 32} {n k : ℕ} (hi : i.toNat = 8 * n) (hk : k < 8) :
    (i ||| BitVec.ofNat 32 k).toNat = 8 * n + k := by
  rw [BitVec.toNat_or, hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), mul_comm,
    show n * 8 = n <<< 3 by rw [Nat.shiftLeft_eq], ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]

private theorem tab_ent {W : List (BitVec 64)} (hW : W.length = 1024) {i : BitVec 32} {k : ℕ}
    (hi : i.toNat = k) (hk : k < 1024) : tabAt W i = ent W k := by
  unfold tabAt ent; rw [hi, hW, Nat.mod_eq_of_lt hk]

/-- `g` near `y`, on the real numbers. -/
private theorem as_real {y g p0 P : ℝ} (y0 : 0 < y) (hP : |P - (1 - 1 / 2 ^ 38) * y| ≤ 7 / 2 ^ 42 * y)
    (hp : p0 ≤ 2 * y) (hg : |g - P| ≤ p0 / 2 ^ 49) :
    g ≤ y * (1 - 8 / 2 ^ 42) ∧ y * (1 - 24 / 2 ^ 42) ≤ g := by
  obtain ⟨P1, P2⟩ := abs_le.1 hP
  obtain ⟨g1, g2⟩ := abs_le.1 hg
  constructor
  · linarith only [P2, g2, hp, y0]
  · linarith only [P1, g1, hp, y0]

/-- **The kernel in any mode**: `|r| ≤ y·(1 - 8·2^-42)` and `y·(1 - 24·2^-42) ≤ |r|` for
`y = arsinh |x|`, and `r` has the sign of `x`: `r = σ·g`, `x = σ·|x|`. -/
theorem asKerM_spec (m : Mode) {W : List (BitVec 64)} {t0 : List ℤ} {ts : List (List ℤ)}
    (hW : asTabOK W t0 ts = true) {x : Binary32} (hx : F32.Fin32 x)
    (hi : ((F32.wordOf x &&& 0x7fffffff#32) - 0x3d800000#32).toNat < (0x03800000#32).toNat) :
    1 / 64 ≤ Real.arsinh |F32.val x| ∧ Real.arsinh |F32.val x| ≤ 4 ∧
    Fin64 (asKerM m W (F32.wordOf x &&& 0x7fffffff#32) (extM m x)) ∧
    ∃ g σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F32.val x = σ * |F32.val x| ∧
      val (asKerM m W (F32.wordOf x &&& 0x7fffffff#32) (extM m x)) = σ * g ∧
      g ≤ Real.arsinh |F32.val x| * (1 - 8 / 2 ^ 42) ∧
      Real.arsinh |F32.val x| * (1 - 24 / 2 ^ 42) ≤ g := by
  obtain ⟨n, hn, hix, fc, vc, h0, h1, hgr, s, hs, hxs⟩ := cellA_spec m hx hi
  obtain ⟨hl, hrow⟩ := asTab_spec hW
  have R := hrow n hn
  obtain ⟨fX, vX⟩ := extM_spec m hx
  -- `|x|` is at least `2^-4`: its word is normal
  have b1023 : (16 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    have : (2 : ℝ) ^ (4 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  have hd0 : |F32.val x| - cA n = hA n * s := by linarith only [hxs]
  have hw : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    rw [BitVec.toNat_sub, F32.ax_toNat, show (0x3d800000#32).toNat = 0x3d800000 from rfl,
      show (0x03800000#32).toNat = 0x03800000 from rfl] at hi
    have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
    omega
  have hn52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (extM m x) % 2 ^ 63 := by
    rw [word_ext m hx hw]; omega
  obtain ⟨fa, -, va1, va2⟩ := sp64_abs fX hn52
  rw [vX] at va2
  have va := va1.trans va2.symm
  obtain ⟨fd, vd⟩ := subM_exact m fa fc (by
      rw [va, vc, hd0]
      refine (pm (abs_le.2 ⟨by linarith only [h0, show (0 : ℝ) < 1 / 2 ^ 9 by norm_num], h1⟩) hs).trans ?_
      exact le_trans (by norm_num) b1023)
    (by rw [va, vc]; exact hgr)
  rw [va, vc, hd0] at vd
  obtain ⟨y1, hP⟩ := R.near s hs
  rw [← hxs] at y1 hP
  obtain ⟨fg, eg⟩ := evalA_spec m R h0 (h1.trans (by norm_num)) hs fd vd
  set y := Real.arsinh |F32.val x| with hy
  set P := val (ent W (8 * n)) + val (ent W (8 * n + 1)) * (hA n * s) +
    val (ent W (8 * n + 2)) * (hA n * s) ^ 2 + val (ent W (8 * n + 3)) * (hA n * s) ^ 3 +
    val (ent W (8 * n + 4)) * (hA n * s) ^ 4 + val (ent W (8 * n + 5)) * (hA n * s) ^ 5 with hPd
  set p0 := val (ent W (8 * n))
  have p1 := R.lo
  have p2 := R.hi
  have sk : ∀ k : ℕ, |s ^ k| ≤ 1 := fun k => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs
  have hPp : |P - p0| ≤ p0 / 8 := by
    have e : P - p0 = val (ent W (8 * n + 1)) * hA n * s + (val (ent W (8 * n + 2)) * hA n ^ 2 * s ^ 2 +
        (val (ent W (8 * n + 3)) * hA n ^ 3 * s ^ 3 + (val (ent W (8 * n + 4)) * hA n ^ 4 * s ^ 4 +
          val (ent W (8 * n + 5)) * hA n ^ 5 * s ^ 5))) := by rw [hPd]; ring
    rw [e]
    have a1 := pm R.b1 hs
    have a2 := pm R.b2 (sk 2)
    have a3 := pm R.b3 (sk 3)
    have a4 := pm R.b4 (sk 4)
    have a5 := pm R.b5 (sk 5)
    refine (abs_add_le _ _).trans (le_trans (add_le_add a1 ((abs_add_le _ _).trans (add_le_add a2
      ((abs_add_le _ _).trans (add_le_add a3 ((abs_add_le _ _).trans (add_le_add a4 a5))))))) ?_)
    linarith only [p1]
  obtain ⟨P1, P2⟩ := abs_le.1 hPp
  obtain ⟨P3, P4⟩ := abs_le.1 hP
  obtain ⟨G1, G2⟩ := as_real (by linarith only [y1]) hP (by linarith only [P1, P4, y1]) eg
  have hK : asKerM m W (F32.wordOf x &&& 0x7fffffff#32) (extM m x) = a64Sgn
      (evalA m (ent W (8 * n)) (ent W (8 * n + 1)) (ent W (8 * n + 2)) (ent W (8 * n + 3))
        (ent W (8 * n + 4)) (ent W (8 * n + 5))
        (sub64M m (ExecFloat.Binary.ofNatBits (absW (extM m x)).toNat) (ctrA (absW (extM m x)))))
      (extM m x) := by
    unfold asKerM
    rw [tab_ent hl hix (by omega), tab_ent hl (or_ix hix (k := 1) (by norm_num)) (by omega),
      tab_ent hl (or_ix hix (k := 2) (by norm_num)) (by omega),
      tab_ent hl (or_ix hix (k := 3) (by norm_num)) (by omega),
      tab_ent hl (or_ix hix (k := 4) (by norm_num)) (by omega),
      tab_ent hl (or_ix hix (k := 5) (by norm_num)) (by omega)]
  refine ⟨y1, by linarith only [P2, P3, p2, y1], ?_⟩
  rw [hK, sp64_sgn]
  have hsx := sign_word fX hn52
  rw [vX] at hsx
  split_ifs with hneg
  · refine ⟨fg, _, 1, Or.inl rfl, ?_, (one_mul _).symm, G1, G2⟩
    rw [one_mul, abs_of_pos (hsx.1 hneg)]
  · refine ⟨neg_fin fg, _, -1, Or.inr rfl, ?_, by rw [val_neg fg]; ring, G1, G2⟩
    rw [abs_of_neg (hsx.2 (not_lt.1 hneg))]; ring

/-- The ratio of two numbers of the same sign. -/
private theorem ratio {σ g y : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    σ * y / (σ * g) = y / g := by
  rcases hσ with rfl | rfl
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, neg_div_neg_eq]

/-- **The small arguments**: `r = oddM …` is near `F x`, for a function `F` near the polynomial with the
coefficients `q1`, …, `q4`. -/
theorem oddM_near (m : Mode) {c1 c2 c3 c4 : Nat} {q1 q2 q3 q4 e : ℚ}
    (h1 : cOK c1 q1 = true) (h2 : cOK c2 q2 = true) (h3 : cOK c3 q3 = true)
    (h4 : cOK c4 q4 = true) (he1 : 1 / 2 ^ 46 ≤ e) {F : ℝ → ℝ}
    {x : Binary32} (hx : F32.Fin32 x) (lx : 1 / 2 ^ 12 ≤ |F32.val x|) (ux : |F32.val x| ≤ 1 / 16)
    (hF : |F32.val x + F32.val x ^ 3 * (q1 + q2 * F32.val x ^ 2 + q3 * F32.val x ^ 4 +
      q4 * F32.val x ^ 6) - F (F32.val x)| ≤ |F32.val x| * ((e : ℝ) * (3 / 4)))
    (hP : |(q1 : ℝ) + q2 * F32.val x ^ 2 + q3 * F32.val x ^ 4 + q4 * F32.val x ^ 6| ≤ 1) :
    Fin64 (oddM m c1 c2 c3 c4 (extM m x)) ∧ 1 / 2 ^ 13 ≤ |val (oddM m c1 c2 c3 c4 (extM m x))| ∧
      |val (oddM m c1 c2 c3 c4 (extM m x))| ≤ 8 ∧
      |F (F32.val x) / val (oddM m c1 c2 c3 c4 (extM m x)) - 1| ≤ (e : ℝ) - 1 / 2 ^ 50 := by
  obtain ⟨fX, vX⟩ := extM_spec m hx
  obtain ⟨fr, er⟩ := oddM_spec m h1 h2 h3 h4 fX (by rw [vX]; exact lx) (by rw [vX]; exact ux)
  rw [vX] at er
  set r := oddM m c1 c2 c3 c4 (extM m x)
  set X := F32.val x
  have e1 : (1 : ℝ) / 2 ^ 46 ≤ e := by
    have := (Rat.cast_le (K := ℝ)).2 he1; push_cast at this; exact this
  have x0 : 0 ≤ |X| := abs_nonneg X
  set T := X + X ^ 3 * ((q1 : ℝ) + q2 * X ^ 2 + q3 * X ^ 4 + q4 * X ^ 6) with hT
  have hTx : |T - X| ≤ |X| / 256 := by
    have : T - X = X * (X * X * ((q1 : ℝ) + q2 * X ^ 2 + q3 * X ^ 4 + q4 * X ^ 6)) := by
      rw [hT]; ring
    rw [this, abs_mul]
    have t := pm (pm ux ux) hP
    refine (mul_le_mul_of_nonneg_left t x0).trans (le_of_eq (by ring))
  have hrF : |val r - F X| ≤ |X| * ((e : ℝ) * (3 / 4) + 1 / 2 ^ 50) := by
    refine (abs_sub_le _ T _).trans ?_
    linarith only [er, hF]
  have hrX : |val r - X| ≤ |X| / 128 := by
    refine (abs_sub_le _ T _).trans ?_
    linarith only [er, hTx, x0]
  have l1 := abs_le_of_sub (abs_sub_comm (val r) X ▸ hrX)
  have l2 := abs_le_of_sub hrX
  have r1 : |X| ≤ |val r| * (128 / 127) := by linarith only [l1]
  have r0 : 0 < |val r| := by linarith only [l1, lx, show (0 : ℝ) < 1 / 2 ^ 12 by norm_num]
  have rlo : 1 / 2 ^ 13 ≤ |val r| := by linarith only [l1, lx]
  have rhi : |val r| ≤ 8 := by linarith only [l2, ux]
  refine ⟨fr, rlo, rhi, ?_⟩
  have hr0 : val r ≠ 0 := abs_pos.1 r0
  rw [div_sub_one hr0, abs_div, div_le_iff₀ r0, abs_sub_comm]
  refine hrF.trans ?_
  have k0 : 0 ≤ (e : ℝ) * (3 / 4) + 1 / 2 ^ 50 := by
    linarith only [e1, show (0 : ℝ) < 1 / 2 ^ 46 by norm_num,
      show (0 : ℝ) < 1 / 2 ^ 50 by norm_num]
  refine (mul_le_mul_of_nonneg_right r1 k0).trans ?_
  rw [show (|val r|) * (128 / 127) * ((e : ℝ) * (3 / 4) + 1 / 2 ^ 50) =
    (128 / 127 * ((e : ℝ) * (3 / 4) + 1 / 2 ^ 50)) * (|val r|) by ring]
  refine mul_le_mul_of_nonneg_right ?_ r0.le
  linarith only [e1, show (1 : ℝ) / 2 ^ 46 = 16 * (1 / 2 ^ 50) by norm_num]

/-- **The small arguments' arm**: it gives the rounding of `F x` where `f x` is, for a function `F`
near the polynomial with the coefficients `q1`, …, `q4`. -/
theorem oddArm_isRound (m : Mode) {c1 c2 c3 c4 lo hi : Nat} {q1 q2 q3 q4 e : ℚ}
    (h1 : cOK c1 q1 = true) (h2 : cOK c2 q2 = true) (h3 : cOK c3 q3 = true)
    (h4 : cOK c4 q4 = true) (hlo : decodes lo (-e) = true) (hhi : decodes hi e = true)
    (he1 : 1 / 2 ^ 46 ≤ e) (he2 : e ≤ 1 / 2 ^ 30) {F : ℝ → ℝ} {f : Binary32 → Binary32}
    {x : Binary32} (hx : F32.Fin32 x) (lx : 1 / 2 ^ 12 ≤ |F32.val x|) (ux : |F32.val x| ≤ 1 / 16)
    (hF : |F32.val x + F32.val x ^ 3 * (q1 + q2 * F32.val x ^ 2 + q3 * F32.val x ^ 4 +
      q4 * F32.val x ^ 6) - F (F32.val x)| ≤ |F32.val x| * ((e : ℝ) * (3 / 4)))
    (hP : |(q1 : ℝ) + q2 * F32.val x ^ 2 + q3 * F32.val x ^ 4 + q4 * F32.val x ^ 6| ≤ 1)
    (hf : F32.IsRound m (F (F32.val x)) (f x)) :
    F32.IsRound m (F (F32.val x)) (oddArm m c1 c2 c3 c4 lo hi f x) := by
  obtain ⟨fr, rlo, rhi, hv⟩ := oddM_near m h1 h2 h3 h4 he1 hx lx ux hF hP
  set r := oddM m c1 c2 c3 c4 (extM m x)
  have e1 : (1 : ℝ) / 2 ^ 46 ≤ e := by
    have := (Rat.cast_le (K := ℝ)).2 he1; push_cast at this; exact this
  have e2 : (e : ℝ) ≤ 1 / 2 ^ 30 := by
    have := (Rat.cast_le (K := ℝ)).2 he2; push_cast at this; exact this
  have q30 : |((-e : ℚ) : ℝ)| ≤ 1 / 2 ^ 30 := by
    push_cast; rw [abs_neg, abs_of_nonneg (by linarith only [e1, show (0 : ℝ) < 1 / 2 ^ 46 by norm_num])]
    exact e2
  have q30' : |(e : ℝ)| ≤ 1 / 2 ^ 30 := by
    rw [abs_of_nonneg (by linarith only [e1, show (0 : ℝ) < 1 / 2 ^ 46 by norm_num])]; exact e2
  obtain ⟨fa, ea⟩ := upM_spec m hlo q30 fr rlo rhi
  obtain ⟨fb, eb⟩ := upM_spec m hhi q30' fr rlo rhi
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  unfold oddArm
  exact eqOr_isRound m hf fa fb rlo rhi ea eb (by push_cast; linarith only [v1]) v2
    (q30.trans (by norm_num)) (q30'.trans (by norm_num))

/-- What the arm of the small arguments of `asinhf` needs: `2^-12 ≤ |x| ≤ 1/16`, and Taylor's polynomial. -/
theorem as_small {x : Binary32} (hx : F32.Fin32 x)
    (h2 : ((F32.wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x04000000#32).toNat) :
    1 / 2 ^ 12 ≤ |F32.val x| ∧ |F32.val x| ≤ 1 / 16 ∧
      |F32.val x + F32.val x ^ 3 * (((-1 / 6 : ℚ) : ℝ) + ((3 / 40 : ℚ) : ℝ) * F32.val x ^ 2 +
        ((-5 / 112 : ℚ) : ℝ) * F32.val x ^ 4 + ((35 / 1152 : ℚ) : ℝ) * F32.val x ^ 6) -
          Real.arsinh (F32.val x)| ≤ |F32.val x| * (((1 / 2 ^ 39 : ℚ) : ℝ) * (3 / 4)) ∧
      |((-1 / 6 : ℚ) : ℝ) + ((3 / 40 : ℚ) : ℝ) * F32.val x ^ 2 + ((-5 / 112 : ℚ) : ℝ) * F32.val x ^ 4 +
        ((35 / 1152 : ℚ) : ℝ) * F32.val x ^ 6| ≤ 1 := by
  have ha := F32.ax_toNat x
  rw [BitVec.toNat_sub, ha, show (0x39800000#32).toNat = 0x39800000 from rfl,
    show (0x04000000#32).toNat = 0x04000000 from rfl] at h2
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hw
  have hw31 : w < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have k1 : 0x39800000 ≤ w ∧ w < 0x3d800000 := by omega
  have av := F32.abs_val_word hx (by omega)
  rw [← hw] at av
  have lx : 1 / 2 ^ 12 ≤ |F32.val x| := by
    have e : F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold F32.wordAbs32; norm_num
    rw [av, ← e]
    rcases Nat.lt_or_ge 0x39800000 w with h | h
    · exact (F32.wordAbs32_lt h).le
    · rw [show w = 0x39800000 by omega]
  have ux : |F32.val x| ≤ 1 / 16 := by
    have e : F32.wordAbs32 0x3d800000 = 1 / 16 := by unfold F32.wordAbs32; norm_num
    rw [av, ← e]; exact (F32.wordAbs32_lt k1.2).le
  have x2 : F32.val x ^ 2 ≤ 1 / 256 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) ux 2).trans (by norm_num)
  have x20 : 0 ≤ F32.val x ^ 2 := sq_nonneg _
  have x4 : F32.val x ^ 4 ≤ 1 := by
    rw [show F32.val x ^ 4 = (F32.val x ^ 2) ^ 2 by ring]
    exact pow_le_one₀ x20 (by linarith only [x2])
  have x6 : F32.val x ^ 6 ≤ 1 := by
    rw [show F32.val x ^ 6 = (F32.val x ^ 2) ^ 3 by ring]
    exact pow_le_one₀ x20 (by linarith only [x2])
  have x40 : 0 ≤ F32.val x ^ 4 := by positivity
  have x60 : 0 ≤ F32.val x ^ 6 := by positivity
  have x10 : F32.val x ^ 10 ≤ 1 / 2 ^ 40 := by
    rw [show F32.val x ^ 10 = (F32.val x ^ 2) ^ 5 by ring]
    exact (pow_le_pow_left₀ x20 x2 5).trans (by norm_num)
  refine ⟨lx, ux, ?_, ?_⟩
  · have t := arsinh_taylor ux
    push_cast
    refine t.trans ?_
    refine mul_le_mul_of_nonneg_left (x10.trans ?_) (abs_nonneg _)
    norm_num
  · push_cast
    rw [abs_le]; constructor <;> linarith only [x2, x20, x4, x6, x40, x60]

/-- **The rounding of `arsinh x`** for `x ≠ 0`, where `f x` is. -/
theorem asShell_isRound (m : Mode) {W : List (BitVec 64)} {t0 : List ℤ} {ts : List (List ℤ)}
    (hW : asTabOK W t0 ts = true) {f : Binary32 → Binary32} {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) (hf : F32.IsRound m (Real.arsinh (F32.val x)) (f x)) :
    F32.IsRound m (Real.arsinh (F32.val x)) (asShell m W f x) := by
  unfold asShell
  dsimp only
  split_ifs with h1 h2
  · obtain ⟨y1, y4, fr, g, σ, hσ, hxσ, vr, g1, g2⟩ := asKerM_spec m hW hx h1
    set r := asKerM m W (F32.wordOf x &&& 0x7fffffff#32) (extM m x)
    set y := Real.arsinh |F32.val x|
    have g0 : 1 / 128 ≤ g := by linarith only [g2, y1]
    have g8 : g ≤ 8 := by linarith only [g1, y4, y1]
    have gp : 0 < g := by linarith only [g0]
    have hy : Real.arsinh (F32.val x) = σ * y := by
      rcases hσ with rfl | rfl
      · rw [one_mul] at hxσ ⊢; exact congrArg Real.arsinh hxσ
      · rw [neg_one_mul] at hxσ ⊢
        rw [show F32.val x = -|F32.val x| from hxσ, Real.arsinh_neg]
    have ar : |val r| = g := by
      rw [vr, abs_mul, abs_of_pos gp]
      rcases hσ with rfl | rfl <;> norm_num
    have hq : |((1 / 2 ^ 37 : ℚ) : ℝ)| ≤ 1 / 2 ^ 30 := by push_cast; norm_num
    obtain ⟨fb, eb⟩ := upM_spec m (c := wA37) (q := 1 / 2 ^ 37) (by decide +kernel) hq fr
      (by rw [ar]; linarith only [g0]) (by rw [ar]; exact g8)
    have hv : Real.arsinh (F32.val x) / val r - 1 = y / g - 1 := by rw [hy, vr, ratio hσ]
    refine eqOr_isRound (p := 0) (q := ((1 / 2 ^ 37 : ℚ) : ℝ)) m hf fr fb
      (by rw [ar]; linarith only [g0]) (by rw [ar]; exact g8)
      (by rw [add_zero, mul_one, sub_self, abs_zero]; positivity) eb ?_ ?_ (by norm_num)
      (hq.trans (by norm_num))
    · rw [hv, le_sub_iff_add_le, le_div_iff₀ gp]
      linarith only [g1, y1]
    · rw [hv, sub_le_iff_le_add, div_le_iff₀ gp]
      push_cast
      linarith only [g2, y1]
  · obtain ⟨lx, ux, hF, hP⟩ := as_small hx h2
    exact oddArm_isRound m (q1 := -1 / 6) (q2 := 3 / 40) (q3 := -5 / 112) (q4 := 35 / 1152)
      (e := 1 / 2 ^ 39) (F := Real.arsinh) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) hx lx ux hF hP hf
  · refine asEnd_isRound m hx h0 hf ?_
    have ha := F32.ax_toNat x
    rw [BitVec.toNat_sub, ha, show (0x3d800000#32).toNat = 0x3d800000 from rfl,
      show (0x03800000#32).toNat = 0x03800000 from rfl] at h1
    rw [BitVec.toNat_sub, ha, show (0x39800000#32).toNat = 0x39800000 from rfl,
      show (0x04000000#32).toNat = 0x04000000 from rfl] at h2
    have hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
    omega

/-- On the zeros, the infinities and NaN the program is `f`. -/
theorem asShell_else (m : Mode) (W : List (BitVec 64)) (f : Binary32 → Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ F32.val x ≠ 0)) : asShell m W f x = f x := by
  have key : ∀ w : ℕ, w = ExecFloat.Binary.toNatBits x % 2 ^ 31 → 2 ^ 23 ≤ w → w < 0x7f800000 →
      False := fun w hw h1 h2 => h (by
    have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    exact ⟨hx, (F32.val_word_sign x hx).2.2.1 (by omega)⟩)
  have hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  unfold asShell
  dsimp only
  have ha := F32.ax_toNat x
  split_ifs with h1 h2
  · rw [BitVec.toNat_sub, ha, show (0x3d800000#32).toNat = 0x3d800000 from rfl,
      show (0x03800000#32).toNat = 0x03800000 from rfl] at h1
    exact (key _ rfl (by omega) (by omega)).elim
  · rw [BitVec.toNat_sub, ha, show (0x39800000#32).toNat = 0x39800000 from rfl,
      show (0x04000000#32).toNat = 0x04000000 from rfl] at h2
    exact (key _ rfl (by omega) (by omega)).elim
  · exact asEnd_else m f h

end Mathri.Asinh.Tab
