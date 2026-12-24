/-
The kernels of `mathri_tanhf_cr` on a table of polynomials (docs/sinhf.md), in any rounding mode:

* `2^-5 ≤ |x| < 8` (`cellF`): the row `a` of eight coefficients is the top of the word of `|x|`, the
  centre `c` of its cell is that word with `0x40000` for its low 19 bits, `r = |x| - c` is exact in
  binary32, and

      r2 = r·r;  r4 = r2·r2
      y = fma(r4, fma(r2, fma(r, a7, a6), fma(r, a5, a4)), fma(r2, fma(r, a3, a2), fma(r, a1, a0)))

  with the sign of `x` put on `y`. The rounding error is `3.21·2^-52·a0` (`est8_real`): `a1·r` is at most
  `a0/32`, the later terms much less.

* `2^-12 ≤ |x| < 2^-5` (`smallF`): `x + x·x²·(t0 + … + t4·x^8)`, within `2^-52·|x|` of the polynomial
  (`small_real`), which is as close to `tanh x` (`smallPoly`).
-/
module

public import Mathri.Sinh.F32.CR.TanhRow
public import Mathri.Exp2.F32.CR.TabM
public import Mathri.F64.Word
import Mathri.Exp2.F32.CR.Tail8
import Mathri.F64.Err
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh.Tanh

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The programs -/

/-- The coefficient `i` of the row whose first entry is `a`. -/
def cfT (T : List (BitVec 64)) (a i : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD ((a + i).toNat % T.length) 0).toNat

/-- Estrin's scheme for the eight coefficients. -/
def est8F (m : Mode) (a0 a1 a2 a3 a4 a5 a6 a7 r : Binary64) : Binary64 :=
  let r2 := mul64M m r r
  fma64M m (mul64M m r2 r2)
    (fma64M m r2 (fma64M m r a7 a6) (fma64M m r a5 a4))
    (fma64M m r2 (fma64M m r a3 a2) (fma64M m r a1 a0))

def cfIR {Γ : List Ty} (T : List (BitVec 64)) (a : Exp Γ .u32) (i : BitVec 32) : Exp Γ .f64 :=
  .ofBits64 (.table T (.iadd a (.word i)))

/-- The MathriIR of the scheme, the row's first entry in `v# 0` and `r` in `v# 1`. -/
def est8IR {Γ : List Ty} (T : List (BitVec 64)) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .let_ (.mul64 (v# 1) (v# 1))
    (.fma64 (.mul64 (v# 0) (v# 0))
      (.fma64 (v# 0) (.fma64 (v# 2) (cfIR T (v# 1) 7) (cfIR T (v# 1) 6))
        (.fma64 (v# 2) (cfIR T (v# 1) 5) (cfIR T (v# 1) 4)))
      (.fma64 (v# 0) (.fma64 (v# 2) (cfIR T (v# 1) 3) (cfIR T (v# 1) 2))
        (.fma64 (v# 2) (cfIR T (v# 1) 1) (cfIR T (v# 1) 0))))

/-- The word of `|x|`. -/
def axW (x : Binary32) : BitVec 32 := bits32 x &&& 0x7fffffff#32

/-- The first entry of the row, the centre of the cell and `|x| - c`. -/
def rowW (ax : BitVec 32) : BitVec 32 := (ax - 0x3d000000#32) >>> 19 <<< 3
def midW (ax : BitVec 32) : BitVec 32 := (ax &&& 0xfff80000#32) + 0x40000#32
def cellR (m : Mode) (ax : BitVec 32) : Binary32 :=
  ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits ax.toNat) (ExecFloat.Binary.ofNatBits (midW ax).toNat) m

/-- The kernel on the cells. -/
def cellF (T : List (BitVec 64)) (m : Mode) (x : Binary32) : Binary64 :=
  let a := rowW (axW x)
  a64Sgn (est8F m (cfT T a 0) (cfT T a 1) (cfT T a 2) (cfT T a 3) (cfT T a 4) (cfT T a 5) (cfT T a 6)
    (cfT T a 7) (extM m (cellR m (axW x)))) (extM m x)

/-- Its MathriIR, in the context `[ux, x]`. -/
def cellIR (T : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  .let_ (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  (.let_ (.ext (.sub (.ofBits (v# 0)) (.ofBits (.iadd (.and (v# 0) (.word 0xfff80000#32)) (.word 0x40000#32)))))
  (.let_ (.shl (.shr (.isub (v# 1) (.word 0x3d000000#32)) 19) 3)
    (.ofBits64 (.xor (.bits64 (est8IR T)) (.and (.bits64 (.ext (v# 4))) (.word 0x8000000000000000#64))))))

theorem cellIR_evalM (T : List (BitVec 64)) (m : Mode) (ux : BitVec 32) (x : Binary32) :
    (cellIR T).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      cellF T m x := rfl

/-- `(tanh x/x - 1)/x²` in `x²`. -/
def wT0 : ℕ := 0xbfd5555555555555
def wT1 : ℕ := 0x3fc1111111111106
def wT2 : ℕ := 0xbfaba1ba1b9bfc28
def wT3 : ℕ := 0x3f9664f4078a1555
def wT4 : ℕ := 0xbf82224b060f1c2b

/-- The kernel below the cells. -/
def smallF (m : Mode) (x : Binary32) : Binary64 :=
  let z := extM m x
  let z2 := mul64M m z z
  fma64M m (mul64M m z z2)
    (fma64M m z2 (fma64M m (mul64M m z2 z2) (fma64M m z2 (f64w wT4) (f64w wT3))
      (fma64M m z2 (f64w wT2) (f64w wT1))) (f64w wT0)) z

def smallIR : Exp [.u32, .f32] .f64 :=
  .let_ (.ext (v# 1))
  (.let_ (.mul64 (v# 0) (v# 0))
    (.fma64 (.mul64 (v# 1) (v# 0))
      (.fma64 (v# 0) (.fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (v# 0) (.f64 wT4) (.f64 wT3))
        (.fma64 (v# 0) (.f64 wT2) (.f64 wT1))) (.f64 wT0)) (v# 1)))

theorem smallIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    smallIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      smallF m x := rfl

/-! ## The rounding error on a cell -/

/-- `z·p` for `z ≈ Z` and `p ≈ Q`: relative errors add. -/
private theorem mid {Z z p Q M k H : ℝ} (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) (hk0 : 0 ≤ k) (hk : k ≤ 5)
    (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (hQ : |Q| ≤ 3) (hM : Z * |Q| ≤ M)
    (hz : |z - Z| ≤ 1 / 2 ^ 52 * (k * Z) + 4 * H)
    (hp : |p - Q| ≤ 1 / 2 ^ 52 * (k * |Q|) + 6 * H) :
    |z * p - Z * Q| ≤ 1 / 2 ^ 52 * ((2 * k + 1 / 1000) * M) + 100 * H := by
  have hQ0 := abs_nonneg Q
  have hM0 : 0 ≤ Z * |Q| := mul_nonneg hZ0 hQ0
  have e : z * p - Z * Q = (z - Z) * (p - Q) + (z - Z) * Q + Z * (p - Q) := by ring
  rw [e]
  have h1 : |(z - Z) * (p - Q)| ≤ (1 / 2 ^ 52 * (k * Z) + 4 * H) * (1 / 2 ^ 52 * (k * |Q|) + 6 * H) :=
    pm hz hp
  have h2 : |(z - Z) * Q| ≤ (1 / 2 ^ 52 * (k * Z) + 4 * H) * |Q| := pm hz le_rfl
  have h3 : |Z * (p - Q)| ≤ Z * (1 / 2 ^ 52 * (k * |Q|) + 6 * H) := by
    rw [abs_mul, abs_of_nonneg hZ0]; exact mul_le_mul_of_nonneg_left hp hZ0
  have hkM := mul_le_mul_of_nonneg_left hM hk0
  have hkk : k * k * (Z * |Q|) ≤ 25 * M := by
    have := mul_le_mul (mul_le_mul hk hk hk0 (by norm_num)) hM hM0 (by norm_num)
    linarith only [this]
  have g1 : H * |Q| ≤ H * 3 := mul_le_mul_of_nonneg_left hQ hH0
  have g2 : H * Z ≤ H * 1 := mul_le_mul_of_nonneg_left hZ1 hH0
  have g3 : H * H ≤ H * 1 := mul_le_mul_of_nonneg_left hH1 hH0
  have g4 : k * (H * |Q|) ≤ 5 * (H * 3) :=
    mul_le_mul hk g1 (mul_nonneg hH0 hQ0) (by norm_num)
  have g5 : k * (H * Z) ≤ 5 * (H * 1) := mul_le_mul hk g2 (mul_nonneg hH0 hZ0) (by norm_num)
  have e1 : (1 / 2 ^ 52 * (k * Z) + 4 * H) * (1 / 2 ^ 52 * (k * |Q|) + 6 * H) =
      1 / 2 ^ 52 * (1 / 2 ^ 52 * (k * k * (Z * |Q|))) + 6 / 2 ^ 52 * (k * (H * Z)) +
        4 / 2 ^ 52 * (k * (H * |Q|)) + 24 * (H * H) := by ring
  have e2 : (1 / 2 ^ 52 * (k * Z) + 4 * H) * |Q| = 1 / 2 ^ 52 * (k * (Z * |Q|)) + 4 * (H * |Q|) := by ring
  have e3 : Z * (1 / 2 ^ 52 * (k * |Q|) + 6 * H) = 1 / 2 ^ 52 * (k * (Z * |Q|)) + 6 * (H * Z) := by ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have hMp : 0 ≤ M := hM0.trans hM
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  have e4 : 1 / 2 ^ 52 * ((2 * k + 1 / 1000) * M) = 2 * (1 / 2 ^ 52 * (k * M)) + 1 / 1000 / 2 ^ 52 * M := by ring
  rw [e4]
  linarith only [h1, h2, h3, hkM, hkk, g1, g2, g3, g4, g5, hMp, hH0]

/-- **The rounding error of Estrin's scheme on a cell**, `A` for `a0`. -/
theorem est8_real {A a1 a2 a3 a4 a5 a6 a7 r r2 r4 p0 p2 p4 p6 l g y H : ℝ} (hA : 1 / 40 ≤ A)
    (hr : |r| ≤ 1 / 8) (hH0 : 0 ≤ H) (hH : H ≤ 1 / 2 ^ 1000)
    (h2 : |a2| ≤ 1) (h3 : |a3| ≤ 1) (h4 : |a4| ≤ 1) (h5 : |a5| ≤ 1) (h6 : |a6| ≤ 1) (h7 : |a7| ≤ 1)
    (s1 : |a1 * r| ≤ A / 32) (s2 : |a2 * r ^ 2| ≤ A / 2000) (s3 : |a3 * r ^ 3| ≤ A / 100000)
    (s4 : |a4 * r ^ 4| ≤ A / 1000000) (s5 : |a5 * r ^ 5| ≤ A / 1000000)
    (s6 : |a6 * r ^ 6| ≤ A / 1000000) (s7 : |a7 * r ^ 7| ≤ A / 1000000)
    (er2 : |r2 - r * r| ≤ 1 / 2 ^ 52 * |r * r| + H) (er4 : |r4 - r2 * r2| ≤ 1 / 2 ^ 52 * |r2 * r2| + H)
    (e0 : |p0 - (r * a1 + A)| ≤ 1 / 2 ^ 52 * |r * a1 + A| + H)
    (e2 : |p2 - (r * a3 + a2)| ≤ 1 / 2 ^ 52 * |r * a3 + a2| + H)
    (e4 : |p4 - (r * a5 + a4)| ≤ 1 / 2 ^ 52 * |r * a5 + a4| + H)
    (e6 : |p6 - (r * a7 + a6)| ≤ 1 / 2 ^ 52 * |r * a7 + a6| + H)
    (el : |l - (r2 * p2 + p0)| ≤ 1 / 2 ^ 52 * |r2 * p2 + p0| + H)
    (eg : |g - (r2 * p6 + p4)| ≤ 1 / 2 ^ 52 * |r2 * p6 + p4| + H)
    (ey : |y - (r4 * g + l)| ≤ 1 / 2 ^ 52 * |r4 * g + l| + H) :
    |y - (A + a1 * r + a2 * r ^ 2 + a3 * r ^ 3 + a4 * r ^ 4 + a5 * r ^ 5 + a6 * r ^ 6 + a7 * r ^ 7)| ≤
      321 / 100 / 2 ^ 52 * A := by
  have hd0 : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  have hH1 : H ≤ 1 := hH.trans (by norm_num)
  have hHA : H ≤ 1 / 2 ^ 52 * (1 / 10 ^ 9 * A) := by
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 * (1 / 10 ^ 9 * (1 / 40)) := by norm_num
    have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52 * (1 / 10 ^ 9))
    linarith only [hH, n, this]
  have q : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |r * a + b| ≤ 9 / 8 := by
    intro a b ha hb
    refine (abs_add_le _ _).trans ?_
    linarith only [pm hr ha, hb]
  have q32 := q a3 a2 h3 h2
  have q54 := q a5 a4 h5 h4
  have q76 := q a7 a6 h7 h6
  set Z := r * r with hZ
  have hZ0 : 0 ≤ Z := mul_self_nonneg r
  have hZ1 : Z ≤ 1 / 64 := by
    have := pm hr hr
    rw [abs_of_nonneg hZ0] at this; linarith only [this]
  rw [abs_of_nonneg hZ0] at er2
  -- the low half
  have m2 : Z * |r * a3 + a2| ≤ A * (51 / 100000) := by
    have e : Z * |r * a3 + a2| = |a3 * r ^ 3 + a2 * r ^ 2| := by
      rw [show a3 * r ^ 3 + a2 * r ^ 2 = Z * (r * a3 + a2) by rw [hZ]; ring, abs_mul, abs_of_nonneg hZ0]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [s2, s3]
  have t2 := mid (z := r2) (p := p2) (k := 1) hZ0 (hZ1.trans (by norm_num)) (by norm_num) (by norm_num) hH0 hH1
    (q32.trans (by norm_num)) m2 (by linarith only [er2, hH0]) (by linarith only [e2, hH0])
  have b0 : |r * a1 + A| ≤ A * (33 / 32) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ A by linarith only [hA]), mul_comm r]; linarith only [s1]
  set L := Z * (r * a3 + a2) + (r * a1 + A) with hL
  have hLb : |L| ≤ A * (1032 / 1000) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hZ0]; linarith only [m2, b0, hA]
  have dl0 : |(r2 * p2 + p0) - L| ≤ 1 / 2 ^ 52 * (1033 / 1000 * A) := by
    have e : (r2 * p2 + p0) - L = (r2 * p2 - Z * (r * a3 + a2)) + (p0 - (r * a1 + A)) := by rw [hL]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [t2, e0, b0, hHA, hA]
  have dl : |l - L| ≤ 1 / 2 ^ 52 * (2066 / 1000 * A) := by
    have := abs_le_of_sub dl0
    rw [show l - L = (l - (r2 * p2 + p0)) + ((r2 * p2 + p0) - L) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [el, dl0, this, hLb, hHA, hA]
  -- the high half
  have hr21 : |r2| ≤ 1 / 60 := by
    have := abs_le_of_sub er2
    rw [abs_of_nonneg hZ0] at this
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 64) + 1 / 2 ^ 1000 ≤ 1 / 1000 := by norm_num
    linarith only [this, hZ1, hH, n]
  have bb : ∀ {p Q : ℝ}, |Q| ≤ 9 / 8 → |p - Q| ≤ 1 / 2 ^ 52 * |Q| + H → |p| ≤ 113 / 100 ∧
      |p - Q| ≤ 2 / 2 ^ 52 := by
    intro p Q hQ hp
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 10 / 2 ^ 52 := by norm_num
    have h := abs_le_of_sub hp
    have n2 : (2 : ℝ) / 2 ^ 52 ≤ 1 / 1000 := by norm_num
    constructor <;> linarith only [h, hp, hQ, hH, n, n2]
  obtain ⟨b4, d4⟩ := bb q54 e4
  obtain ⟨b6, d6⟩ := bb q76 e6
  have dr2 : |r2 - Z| ≤ 1 / 50 / 2 ^ 52 := by
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 1000 / 2 ^ 52 := by norm_num
    linarith only [er2, hZ1, hH, n]
  set G := Z * (r * a7 + a6) + (r * a5 + a4) with hG
  have hGb : |G| ≤ 12 / 10 := by
    refine (abs_add_le _ _).trans ?_
    have := pm (show |Z| ≤ 1 / 64 by rw [abs_of_nonneg hZ0]; exact hZ1) q76
    linarith only [this, q54]
  have dg : |g - G| ≤ 5 / 2 ^ 52 := by
    have h1 : |(r2 * p6 + p4) - G| ≤ 3 / 2 ^ 52 := by
      have e : (r2 * p6 + p4) - G = (r2 - Z) * p6 + Z * (p6 - (r * a7 + a6)) + (p4 - (r * a5 + a4)) := by
        rw [hG]; ring
      rw [e]
      have k1 := pm dr2 b6
      have k2 := pm (show |Z| ≤ 1 / 64 by rw [abs_of_nonneg hZ0]; exact hZ1) d6
      refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      linarith only [k1, k2, d4]
    have h2 := abs_le_of_sub h1
    have n : (3 : ℝ) / 2 ^ 52 ≤ 1 / 1000 := by norm_num
    have n2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 / 2 ^ 52 := by norm_num
    rw [show g - G = (g - (r2 * p6 + p4)) + ((r2 * p6 + p4) - G) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [eg, h1, h2, hGb, n, n2, hH]
  have dr4 : |r4 - Z * Z| ≤ 1 / 1000 / 2 ^ 52 := by
    have h1 : |r2 * r2 - Z * Z| ≤ 7 / 10000 / 2 ^ 52 := by
      rw [show r2 * r2 - Z * Z = (r2 - Z) * (r2 + Z) by ring]
      have : |r2 + Z| ≤ 33 / 1000 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg hZ0]; linarith only [hr21, hZ1]
      refine (pm dr2 this).trans ?_
      norm_num
    have h2 := pm hr21 hr21
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 10 ^ 9 / 2 ^ 52 := by norm_num
    rw [show r4 - Z * Z = (r4 - r2 * r2) + (r2 * r2 - Z * Z) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [er4, h1, h2, hH, n]
  have hG4 : |Z * Z * G| ≤ A * (4 / 1000000) := by
    have e : Z * Z * G = a4 * r ^ 4 + a5 * r ^ 5 + a6 * r ^ 6 + a7 * r ^ 7 := by rw [hG, hZ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans
      ((add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_))
    linarith only [s4, s5, s6, s7]
  have d5 : |r4 * g - Z * Z * G| ≤ 1 / 2 ^ 52 * (1 / 390) := by
    have e : r4 * g - Z * Z * G = (r4 - Z * Z) * g + Z * Z * (g - G) := by ring
    rw [e]
    have hg : |g| ≤ 121 / 100 := by
      have := abs_le_of_sub dg
      have n : (5 : ℝ) / 2 ^ 52 ≤ 1 / 1000 := by norm_num
      linarith only [this, hGb, n]
    have hZZ : |Z * Z| ≤ 1 / 64 * (1 / 64) := by
      have : |Z| ≤ 1 / 64 := by rw [abs_of_nonneg hZ0]; exact hZ1
      exact pm this this
    refine (abs_add_le _ _).trans ?_
    linarith only [pm dr4 hg, pm hZZ dg]
  have hE : A + a1 * r + a2 * r ^ 2 + a3 * r ^ 3 + a4 * r ^ 4 + a5 * r ^ 5 + a6 * r ^ 6 + a7 * r ^ 7 =
      Z * Z * G + L := by rw [hG, hL, hZ]; ring
  rw [hE]
  have d6' : |(r4 * g + l) - (Z * Z * G + L)| ≤ 1 / 2 ^ 52 * (2169 / 1000 * A) := by
    rw [show (r4 * g + l) - (Z * Z * G + L) = (r4 * g - Z * Z * G) + (l - L) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [d5, dl, hA]
  have hY : |Z * Z * G + L| ≤ A * (10321 / 10000) := by
    refine (abs_add_le _ _).trans ?_
    linarith only [hG4, hLb, hA]
  have h9 := abs_le_of_sub d6'
  rw [show y - (Z * Z * G + L) = (y - (r4 * g + l)) + ((r4 * g + l) - (Z * Z * G + L)) by ring]
  refine (abs_add_le _ _).trans ?_
  -- `d·(|Y| + d·…) + …`
  have h10 : 1 / 2 ^ 52 * |r4 * g + l| ≤ 1 / 2 ^ 52 * (1 / 1000 * A + A * (10321 / 10000)) := by
    refine mul_le_mul_of_nonneg_left ?_ hd0
    have n : (1 : ℝ) / 2 ^ 52 * (2169 / 1000) ≤ 1 / 1000 := by norm_num
    have := mul_le_mul_of_nonneg_right n (show 0 ≤ A by linarith only [hA])
    linarith only [h9, hY, this]
  linarith only [ey, h10, d6', hHA, hA]

end Mathri.Sinh.Tanh
