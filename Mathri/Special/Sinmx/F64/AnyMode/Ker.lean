/-
The kernel of `sinmx` with FMA (`Mathri.Special.Sinmx.F64.fmaK`) in any rounding mode `m`, as a double-double
`h + l` near `x³·S(x²)` for `2^-300 ≤ |x| ≤ 2` (`anyHL`). A faithful result in every mode asks for twice the
precision that one last rounding to nearest does, while every rounding errs by twice as much. Against `fmaK`

* `Q` takes its two leading terms by Horner's scheme (`anyQ`), with one rounding of their size, not three;
* the error `ze` of `x²` is multiplied by the derivative of `z·S(z)` with its third term, `3·sl + (s - d)`;
* `h = x·p`, its error and `x·g` make a double-double.

`sl_real` and `hl_real` bound the roundings on real numbers.
-/
module

public import Mathri.F64.Mode
public import Mathri.F64.ModeOut
public import Mathri.IR.Mode
public import Mathri.Special.Sinmx.F64.Ker
import Mathri.Special.Sinmx.F64.Bound
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Sinmx.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Sinmx.Data

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-! ## The program -/

/-- `polyQ z` in the mode `m`, `z2 = z²`. -/
noncomputable def anyQ (m : Mode) (z z2 : Binary64) : Binary64 :=
  ExecFloat.Binary.fma z (ExecFloat.Binary.fma z
    (ExecFloat.Binary.fma z2 (ExecFloat.Binary.fma z2 (ExecFloat.Binary.fma (d64 wQ7) z (d64 wQ6) m)
      (ExecFloat.Binary.fma (d64 wQ5) z (d64 wQ4) m) m) (ExecFloat.Binary.fma (d64 wQ3) z (d64 wQ2) m) m)
    (d64 wQ1) m) (d64 wQ0) m

/-- The head of the coefficient. -/
noncomputable def anyS (m : Mode) (z : Binary64) : Binary64 := ExecFloat.Binary.fma (d64 wC1) z (d64 wC0h) m

/-- `-1/6 - s`, exactly. -/
noncomputable def anyD (m : Mode) (z : Binary64) : Binary64 := ExecFloat.Binary.sub (d64 wC0h) (anyS m z) m

/-- The tail of the coefficient. -/
noncomputable def anyL (m : Mode) (z : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul z z m) (anyQ m z (ExecFloat.Binary.mul z z m))
    (ExecFloat.Binary.add (ExecFloat.Binary.fma (d64 wC1) z (anyD m z) m) (d64 wC0l) m) m

/-- The head of `x²·S`. -/
noncomputable def anyP (m : Mode) (z : Binary64) : Binary64 := ExecFloat.Binary.mul z (anyS m z) m

/-- The rest of `x²·S`. -/
noncomputable def anyG (m : Mode) (z ze : Binary64) : Binary64 :=
  ExecFloat.Binary.fma z (anyL m z)
    (ExecFloat.Binary.fma ze (ExecFloat.Binary.fma (d64 0x4008000000000000) (anyL m z)
        (ExecFloat.Binary.sub (anyS m z) (anyD m z) m) m)
      (ExecFloat.Binary.fma z (anyS m z) (-(anyP m z)) m) m) m

/-- `(h, l)` from `z + ze = x²`. -/
noncomputable def anyHLz (m : Mode) (x z ze : Binary64) : Binary64 × Binary64 :=
  let h := ExecFloat.Binary.mul x (anyP m z) m
  (h, ExecFloat.Binary.fma x (anyG m z ze) (ExecFloat.Binary.fma x (anyP m z) (-h) m) m)

/-- `(h, l)` near `sin x - x`. -/
noncomputable def anyHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  anyHLz m x (ExecFloat.Binary.mul x x m) (ExecFloat.Binary.fma x x (-(ExecFloat.Binary.mul x x m)) m)

/-- `fixDD` of `anyHL`. -/
noncomputable def anyK (m : Mode) (x : Binary64) : Binary64 := fixDD m (anyHL m x).1 (anyHL m x).2

/-- `anyK` in the context `[x]`. -/
def anyKIR : Exp [.f64] .f64 :=
  .note (.rem "In the caller's rounding mode: x^3 times a polynomial near (sin x - x)/x^3, as h + l.") <|
  .let_ "z" (.note (.rem "z + ze = x^2 exactly.") (.mul64 (v# 0) (v# 0)))
  (.let_ "ze" (.fma64 (v# 1) (v# 1) (.neg64 (v# 0)))
  -- s: [s, ze, z, x]
  (.let_ "s" (.note (.rem "s + sl ~ (sin x - x)/x^3 = -1/6 + z/120 - ..., d = -1/6 - s exactly.")
    (.fma64 (.f64 wC1) (v# 1) (.f64 wC0h)))
  (.let_ "d" (.sub64 (.f64 wC0h) (v# 0))
  -- z2: [z2, d, s, ze, z, x]
  (.let_ "z2" (.mul64 (v# 3) (v# 3))
  (.let_ "q" (.fma64 (v# 4) (.fma64 (v# 4) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (.f64 wQ7) (v# 4) (.f64 wQ6))
      (.fma64 (.f64 wQ5) (v# 4) (.f64 wQ4))) (.fma64 (.f64 wQ3) (v# 4) (.f64 wQ2))) (.f64 wQ1)) (.f64 wQ0))
  -- sl: [sl, q, z2, d, s, ze, z, x]
  (.let_ "sl" (.fma64 (v# 1) (v# 0) (.add64 (.fma64 (.f64 wC1) (v# 5) (v# 2)) (.f64 wC0l)))
  -- p: [p, sl, q, z2, d, s, ze, z, x]
  (.let_ "p" (.note (.rem "p + pe = z*s exactly.") (.mul64 (v# 6) (v# 4)))
  (.let_ "pe" (.fma64 (v# 7) (v# 5) (.neg64 (v# 0)))
  -- g: [g, pe, p, sl, q, z2, d, s, ze, z, x]
  (.let_ "g" (.note (.rem "3*sl + (s - d) is near the derivative of z*(s + sl), for the part ze.")
    (.fma64 (v# 8) (v# 2) (.fma64 (v# 7) (.fma64 (.f64 0x4008000000000000) (v# 2) (.sub64 (v# 6) (v# 5))) (v# 0))))
  (.let_ "h" (.mul64 (v# 10) (v# 2))
  (.let_ "l" (.fma64 (v# 11) (v# 1) (.fma64 (v# 11) (v# 3) (.neg64 (v# 0))))
    fixDDIR)))))))))))

theorem anyKIR_evalM (m : Mode) (x : Binary64) :
    anyKIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = anyK m x := by
  simp only [anyKIR, Exp.evalM, Env.get, fixDDIR_evalM]
  rfl

/-! ## The roundings, on reals -/

/-- The bound of a rounding. -/
theorem rdM {r v B E : ℝ} (h : |r - v| ≤ 1 / 2 ^ 52 * |v| + E) (hv : |v| ≤ B) :
    |r - v| ≤ 1 / 2 ^ 52 * B + E := by linarith only [h, hv]

/-- The tail of the coefficient. -/
theorem sl_real {z s d t1 t z2 q Q sl C0h C0l C1 E : ℝ} (z0 : 0 ≤ z) (z4 : z ≤ 5)
    (hE : E ≤ 1 / 2 ^ 150) (h0h : |C0h| ≤ 17 / 100) (h0l : |C0l| ≤ 1 / 2 ^ 56) (h1 : |C1| ≤ 1 / 100)
    (hQ : |Q| ≤ 1 / 5000) (hq : |q - Q| ≤ 1 / 2 ^ 52 * (25 / 100000))
    (hs : |s - (C1 * z + C0h)| ≤ 1 / 2 ^ 52 * |C1 * z + C0h| + E) (hd : d = C0h - s)
    (ht1 : |t1 - (C1 * z + d)| ≤ 1 / 2 ^ 52 * |C1 * z + d| + E)
    (ht : |t - (t1 + C0l)| ≤ 1 / 2 ^ 52 * |t1 + C0l| + E)
    (hz2 : |z2 - z * z| ≤ 1 / 2 ^ 52 * |z * z| + E)
    (hsl : |sl - (z2 * q + t)| ≤ 1 / 2 ^ 52 * |z2 * q + t| + E) :
    |s + sl - (C0h + C0l + C1 * z + z * z * Q)| ≤ 1 / 2 ^ 52 * (z * z * (67 / 100000)) + 1 / 2 ^ 99 ∧
      |sl| ≤ z * z * (201 / 1000000) + 1 / 2 ^ 51 ∧ |s - (C1 * z + C0h)| ≤ 1 / 2 ^ 53 ∧ |s| ≤ 1 / 4 ∧
      |sl - z * z * Q| ≤ 1 / 2 ^ 50 := by
  have w0 := mul_nonneg z0 z0
  have hc : |C1 * z| ≤ 1 / 20 := (pm h1 (by rw [abs_of_nonneg z0]; exact z4)).trans (by norm_num : (1 : ℝ) / 100 * 5 ≤ 1 / 20)
  have b1 := abs_add_le (C1 * z) C0h
  have hs' : |s - (C1 * z + C0h)| ≤ 1 / 2 ^ 53 := by linarith only [hs, b1, hc, h0h, hE]
  have hs2 : |s| ≤ 1 / 4 := by
    have := abs_le_of_sub hs'; linarith only [this, b1, hc, h0h]
  have b2 : |C1 * z + d| ≤ 1 / 2 ^ 53 := by
    rw [hd, show C1 * z + (C0h - s) = -(s - (C1 * z + C0h)) by ring, abs_neg]; exact hs'
  have ht1' := rdM ht1 b2
  have b3 : |t1 + C0l| ≤ 1 / 2 ^ 52 := by
    have k1 := abs_le_of_sub ht1'
    have k2 := abs_add_le t1 C0l
    linarith only [k1, k2, b2, h0l, hE]
  have ht' := rdM ht b3
  have w5 : z * z ≤ 25 := (mul_le_mul z4 z4 z0 (by norm_num)).trans (by norm_num)
  -- `z2·q ≈ z²·Q`
  have e1 : |z2 * q - z * z * Q| ≤ 1 / 2 ^ 52 * (z * z * (451 / 1000000)) + 1 / 2 ^ 150 := by
    have hqb := abs_le_of_sub hq
    rw [abs_of_nonneg w0] at hz2
    rw [show z2 * q - z * z * Q = (z2 - z * z) * q + z * z * (q - Q) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg w0]
    have a1 := mul_le_mul hz2 (show |q| ≤ 2001 / 10000000 by linarith only [hqb, hQ])
      (abs_nonneg _) ((abs_nonneg _).trans hz2)
    have a2 := mul_le_mul_of_nonneg_left hq w0
    linarith only [a1, a2, hE, w0]
  have hQ' : |z * z * Q| ≤ z * z * (1 / 5000) := by
    rw [abs_mul, abs_of_nonneg w0]; exact mul_le_mul_of_nonneg_left hQ w0
  have b4 := abs_le_of_sub e1
  have b5 := abs_add_le (z2 * q) t
  have b6 := abs_le_of_sub ht'
  have b7 : |z2 * q + t| ≤ z * z * (2005 / 10000000) + 1 / 2 ^ 52 * (101 / 100) := by
    linarith only [b4, b5, b6, b3, hE, hQ', w0]
  have hsl' := rdM hsl b7
  refine ⟨?_, ?_, hs', hs2, ?_⟩
  · rw [show s + sl - (C0h + C0l + C1 * z + z * z * Q) = (sl - (z2 * q + t)) + (z2 * q - z * z * Q) +
      (t - (t1 + C0l)) + (t1 - (C1 * z + d)) by rw [hd]; ring]
    refine (Mathri.F64.abs_add4 _ _ _ _).trans ?_
    linarith only [hsl', e1, ht', ht1', hE, w0]
  · have := abs_le_of_sub hsl'
    linarith only [this, b4, b5, b6, b3, hE, hQ', w0]
  · rw [show sl - z * z * Q = (sl - (z2 * q + t)) + (z2 * q - z * z * Q) + t by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hsl', e1, b6, b3, hE, w5]

/-- **The double-double**, before the faithful ending. -/
theorem hl_real {X Z z ze s d sl p pe sd s2 e1 g h he l C0h C0l C1 E : ℝ} (hZ : Z = X * X) (hZ4 : Z ≤ 4)
    (z0 : 0 ≤ z) (hE : E ≤ 1 / 2 ^ 150) (hE1 : E ≤ 1 / 2 ^ 70 * Z)
    (hE2 : E ≤ 1 / 2 ^ 70 * (|X| * Z)) (h0h : |C0h| ≤ 17 / 100) (h0l : |C0l| ≤ 1 / 2 ^ 56)
    (h1 : |C1| ≤ 1 / 100) (hz : |z - Z| ≤ 1 / 2 ^ 52 * |Z| + E) (hze : ze = Z - z) (hd : d = C0h - s)
    (hco : |s + sl - (C0h + C0l + C1 * z + z * z * polyQ z)| ≤
      1 / 2 ^ 52 * (z * z * (67 / 100000)) + 1 / 2 ^ 99)
    (hslb : |sl| ≤ z * z * (201 / 1000000) + 1 / 2 ^ 51) (hs' : |s - (C1 * z + C0h)| ≤ 1 / 2 ^ 53)
    (hsb : |s| ≤ 1 / 4) (hslq : |sl - z * z * polyQ z| ≤ 1 / 2 ^ 50)
    (hp : |p - z * s| ≤ 1 / 2 ^ 52 * |z * s| + E) (hpe : pe = z * s - p)
    (hsd : |sd - (s - d)| ≤ 1 / 2 ^ 52 * |s - d| + E)
    (hs2 : |s2 - (3 * sl + sd)| ≤ 1 / 2 ^ 52 * |3 * sl + sd| + E)
    (he1 : |e1 - (ze * s2 + pe)| ≤ 1 / 2 ^ 52 * |ze * s2 + pe| + E)
    (hg : |g - (z * sl + e1)| ≤ 1 / 2 ^ 52 * |z * sl + e1| + E)
    (hh : |h - X * p| ≤ 1 / 2 ^ 52 * |X * p| + E) (hhe : he = X * p - h)
    (hl : |l - (X * g + he)| ≤ 1 / 2 ^ 52 * |X * g + he| + E) :
    |h + l - X * (Z * (C0h + C0l + C1 * Z + Z * Z * polyQ Z))| ≤
        1 / 2 ^ 52 * (|X| * Z * (1 / 10000 + Z * (45 / 10000))) ∧
      |l| ≤ |X| * Z * (1 / 200) ∧ |h| ≤ |X| * Z * (3 / 10) := by
  have Z0 : 0 ≤ Z := by rw [hZ]; exact mul_self_nonneg X
  rw [abs_of_nonneg Z0] at hz
  have dz : |Z - z| ≤ 1 / 2 ^ 52 * (Z * (1001 / 1000)) := by
    rw [abs_sub_comm]; linarith only [hz, hE1, Z0]
  have zZ : z ≤ 1001 / 1000 * Z := by
    have := (abs_le.1 dz).1; linarith only [this, Z0]
  have z5 : z ≤ 5 := by linarith only [zZ, hZ4]
  have w0 := mul_nonneg z0 z0
  have w1 : z * z ≤ 401 / 100 * Z := by
    have := mul_le_mul zZ (zZ.trans (by linarith only [hZ4] : _ ≤ (4004 / 1000 : ℝ))) z0 (by linarith only [Z0])
    linarith only [this, Z0]
  have ZZ : Z * Z ≤ 4 * Z := mul_le_mul_of_nonneg_right hZ4 Z0
  -- the small pieces
  have zs : |z * s| ≤ Z * (251 / 1000) := by
    rw [abs_mul, abs_of_nonneg z0]
    have := mul_le_mul zZ hsb (abs_nonneg _) (by linarith only [Z0]); linarith only [this, Z0]
  have pb : |pe| ≤ 1 / 2 ^ 52 * (Z * (252 / 1000)) := by
    rw [hpe, abs_sub_comm]; linarith only [hp, zs, hE1, Z0]
  have pb' : |p| ≤ Z * (252 / 1000) := by
    have := abs_le_of_sub hp; linarith only [this, zs, hE1, Z0]
  have sdb : |s - d| ≤ 7 / 10 := by
    rw [hd, show s - (C0h - s) = s + s - C0h by ring]
    have k1 := abs_sub (s + s) C0h
    have k2 := abs_add_le s s
    linarith only [k1, k2, hsb, h0h]
  have hsd' := rdM hsd sdb
  have slb : |sl| ≤ 1 / 100 := by linarith only [hslb, w1, hZ4]
  have s3b : |3 * sl + sd| ≤ 8 / 10 := by
    have k1 := abs_le_of_sub hsd'
    have k2 := abs_add_le (3 * sl) sd
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at k2
    linarith only [k1, k2, slb, sdb, hE]
  have hs2' := rdM hs2 s3b
  have s2b : |s2| ≤ 1 := by have := abs_le_of_sub hs2'; linarith only [this, s3b, hE]
  have s2e : |s2 - (C0h + 2 * (C1 * z) + 3 * (z * z * polyQ z))| ≤ 1 / 2 ^ 48 := by
    rw [show s2 - (C0h + 2 * (C1 * z) + 3 * (z * z * polyQ z)) = (s2 - (3 * sl + sd)) + (sd - (s - d)) +
      2 * (s - (C1 * z + C0h)) + 3 * (sl - z * z * polyQ z) by rw [hd]; ring]
    refine (Mathri.F64.abs_add4 _ _ _ _).trans ?_
    rw [abs_mul 2, abs_two, abs_mul 3, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith only [hs2', hsd', hs', hslq, hE]
  have zeb : |ze| ≤ 1 / 2 ^ 52 * (Z * (1001 / 1000)) := by rw [hze]; exact dz
  have zs2 := pm zeb s2b
  have b1 : |ze * s2 + pe| ≤ 1 / 2 ^ 52 * (Z * (1254 / 1000)) := by
    have := abs_add_le (ze * s2) pe; linarith only [this, zs2, pb, Z0]
  have he1' := rdM he1 b1
  have e1b : |e1| ≤ 1 / 2 ^ 52 * (Z * (126 / 100)) := by
    have := abs_le_of_sub he1'; linarith only [this, b1, hE1, Z0]
  have zsl : |z * sl| ≤ Z * (z * z * (202 / 1000000)) + 1 / 2 ^ 52 * (Z * (2003 / 1000)) := by
    rw [abs_mul, abs_of_nonneg z0]
    have a := mul_le_mul zZ hslb (abs_nonneg _) (by linarith only [Z0])
    have b := mul_nonneg Z0 w0
    linarith only [a, b, Z0]
  have Zw : Z * (z * z) ≤ Z * (401 / 100 * Z) := mul_le_mul_of_nonneg_left w1 Z0
  have b2 : |z * sl + e1| ≤ Z * (Z * (82 / 100000)) + 1 / 2 ^ 52 * (Z * 4) := by
    have := abs_add_le (z * sl) e1
    linarith only [this, zsl, e1b, Zw, Z0, mul_nonneg Z0 Z0]
  have hg' := rdM hg b2
  have gb : |g| ≤ Z * (Z * (83 / 100000)) + 1 / 2 ^ 52 * (Z * 5) := by
    have := abs_le_of_sub hg'
    linarith only [this, b2, hE1, Z0, mul_nonneg Z0 Z0]
  -- `p + g` against `Z·D(Z)`
  have hQ := polyQ_le z0 z5
  have lip := polyQ_lip (a := Z) (b := z) (by rw [abs_of_nonneg Z0]; linarith only [hZ4])
    (by rw [abs_of_nonneg z0]; exact z5)
  have m1 : |z * (s + sl - (C0h + C0l + C1 * z + z * z * polyQ z))| ≤
      1 / 2 ^ 52 * (Z * (Z * (27 / 10000))) + 1 / 2 ^ 98 * Z := by
    rw [abs_mul, abs_of_nonneg z0]
    have a := mul_le_mul zZ hco (abs_nonneg _) (by linarith only [Z0])
    have b := mul_nonneg Z0 w0
    linarith only [a, b, Zw, Z0]
  have m2 := pm zeb s2e
  have zeS : |ze| ≤ 1 / 2 ^ 49 := by linarith only [zeb, hZ4]
  have m3 : |ze * (C0l + C1 * ze + (3 * (z * ze) + ze * ze) * polyQ z)| ≤ 1 / 2 ^ 98 * Z := by
    have c2 := pm h1 zeS
    have c5 : |3 * (z * ze) + ze * ze| ≤ 1 / 2 ^ 44 := by
      have d1 := pm (show |z| ≤ 5 by rw [abs_of_nonneg z0]; exact z5) zeS
      have d2 := pm zeS zeS
      have d3 := abs_add_le (3 * (z * ze)) (ze * ze)
      rw [abs_mul 3, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at d3
      linarith only [d1, d2, d3]
    have c6 := pm c5 hQ
    have c7 := abs_add_three C0l (C1 * ze) ((3 * (z * ze) + ze * ze) * polyQ z)
    have c8 : |C0l + C1 * ze + (3 * (z * ze) + ze * ze) * polyQ z| ≤ 1 / 2 ^ 51 := by
      linarith only [c2, c6, c7, h0l]
    have := pm zeb c8
    linarith only [this, Z0]
  have m4 : |Z * (Z * Z * (polyQ Z - polyQ z))| ≤ 1 / 2 ^ 52 * (Z * (Z * (6 / 100000))) := by
    have l' : |polyQ Z - polyQ z| ≤ 1 / 300000 * (1 / 2 ^ 52 * (Z * (1001 / 1000))) :=
      lip.trans (mul_le_mul_of_nonneg_left dz (by norm_num))
    have b : Z * (Z * Z) ≤ 16 * Z := by
      have b1 := mul_le_mul_of_nonneg_left ZZ Z0
      linarith only [b1, ZZ]
    rw [show Z * (Z * Z * (polyQ Z - polyQ z)) = Z * (Z * Z) * (polyQ Z - polyQ z) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg Z0 (mul_nonneg Z0 Z0))]
    have := mul_le_mul b l' (abs_nonneg _) (by positivity)
    linarith only [this, mul_nonneg Z0 Z0]
  have G : |p + g - Z * (C0h + C0l + C1 * Z + Z * Z * polyQ Z)| ≤
      1 / 2 ^ 52 * (Z * (Z * (359 / 100000))) + 1 / 2 ^ 69 * (3 * Z) := by
    rw [show p + g - Z * (C0h + C0l + C1 * Z + Z * Z * polyQ Z) =
      (g - (z * sl + e1)) + (e1 - (ze * s2 + pe)) + z * (s + sl - (C0h + C0l + C1 * z + z * z * polyQ z)) +
      (ze * (s2 - (C0h + 2 * (C1 * z) + 3 * (z * z * polyQ z))) -
        ze * (C0l + C1 * ze + (3 * (z * ze) + ze * ze) * polyQ z) -
        Z * (Z * Z * (polyQ Z - polyQ z))) by
      rw [hpe, show Z = z + ze by rw [hze]; ring]; ring]
    refine (Mathri.F64.abs_add4 _ _ _ _).trans ?_
    have a1 := abs_sub (ze * (s2 - (C0h + 2 * (C1 * z) + 3 * (z * z * polyQ z))) -
        ze * (C0l + C1 * ze + (3 * (z * ze) + ze * ze) * polyQ z))
      (Z * (Z * Z * (polyQ Z - polyQ z)))
    have a2 := abs_sub (ze * (s2 - (C0h + 2 * (C1 * z) + 3 * (z * z * polyQ z))))
      (ze * (C0l + C1 * ze + (3 * (z * ze) + ze * ze) * polyQ z))
    linarith only [a1, a2, hg', he1', m1, m2, m3, m4, hE1, Z0, mul_nonneg Z0 Z0]
  -- times `X`
  have x0 := abs_nonneg X
  have a2 := mul_nonneg x0 Z0
  have a3 := mul_nonneg x0 (mul_nonneg Z0 Z0)
  have a4 : |X| * (Z * Z) ≤ 4 * (|X| * Z) := by
    have := mul_le_mul_of_nonneg_left ZZ x0; linarith only [this]
  have Xg : |X * g| ≤ |X| * (Z * (Z * (83 / 100000)) + 1 / 2 ^ 52 * (Z * 5)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left gb x0
  have Xp : |X * p| ≤ |X| * (Z * (252 / 1000)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left pb' x0
  have heb : |he| ≤ 1 / 2 ^ 52 * (|X| * Z * (253 / 1000)) := by
    rw [hhe, abs_sub_comm]; linarith only [hh, Xp, hE2, a2]
  have b5 : |X * g + he| ≤ |X| * (Z * (Z * (83 / 100000))) + 1 / 2 ^ 52 * (|X| * Z * 6) := by
    have := abs_add_le (X * g) he; linarith only [this, Xg, heb, a2]
  have hl' := rdM hl b5
  refine ⟨?_, ?_, ?_⟩
  · rw [show h + l - X * (Z * (C0h + C0l + C1 * Z + Z * Z * polyQ Z)) =
      (l - (X * g + he)) + X * (p + g - Z * (C0h + C0l + C1 * Z + Z * Z * polyQ Z)) by rw [hhe]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul X (p + g - _)]
    have a1 := mul_le_mul_of_nonneg_left G x0
    linarith only [hl', a1, hE2, a2, a3]
  · have := abs_le_of_sub hl'; linarith only [this, b5, hE2, a2, a3, a4]
  · have := abs_le_of_sub hh; linarith only [this, Xp, hE2, a2]

end Mathri.Special.Sinmx.F64
