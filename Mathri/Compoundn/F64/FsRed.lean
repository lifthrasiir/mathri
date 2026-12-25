/-
The reduction of the binary64 `compoundn` for the fast paths of `Mathri.Pow.F64.CR.FastRed`, for
`-1 < x < 2^898`, `|x| ≥ 2^-50` and `0 < |n| ≤ 2^53`:

    X + t = 1 + x                 exactly, by 2Sum
    X = 2^k·z                     z in the j-th cell of `pow`'s table, R its entry
    around 1 (k = 0, R = 1):      r = x, ll = 0, exact
    elsewhere:                    r = z·R - 1, exact, and ll = Ll + t1·C1·(1 - r + r²), t1 = t·2^-k·R

`log2(1 + x) = log2 X + log2(1 + t/X)`, and `t/X = t1/(1 + r)`: as `(1 + r)(1 - r + r²) = 1 + r³`, the
correction in `ll` is off by about `2^-53·r³`, which `Mathri.Pow.F64.Fs.InL` allows.
-/
module

public import Mathri.Pow.F64.CR.FastPow
public import Mathri.Pow.F64.CR.FastRow
public import Mathri.F64.TwoSum
import Mathri.Pow.F64.CR.FastPoly
import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.CR.SpecN
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Compoundn.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (wAdd)
open Mathri.Exp2 (tabW)
open Mathri.Pow Mathri.Pow.F64 Mathri.Pow.F64.Fs
open Mathri.Pow.F64.Dd (ddIn ddTabOK ddIn_spec ddIn_specR rOf rOf_val ddIn_row one_row one_cell tabAt wM1 wK In cLo cHi)

set_option exponentiation.threshold 2000

/-- The cells around `1`: `u >>> 45` for `k = 0` and `j = 152, 153`. -/
def wOne : BitVec 64 := 131148#64

/-! ## The model -/

/-- `(r, s0, ll)` from `X`, `t` and `x`. -/
def cnIn (nf : Bool) (T : List (BitVec 64)) (x X t : Binary64) : Binary64 × Binary64 × Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)
  let u := ix + wAdd
  let i := ((u >>> 44) &&& 255#64) <<< 2
  let e := (u >>> 52) <<< 52
  let z : Binary64 := ExecFloat.Binary.ofNatBits (ix - e + 0x4000000000000000#64).toNat
  let r := spR nf (if u >>> 45 = wOne then x else z) (tabAt T i)
    (if u >>> 45 = wOne then d64 0 else d64 wM1)
  let t1 := (if u >>> 45 = wOne then d64 0 else t) * (ExecFloat.Binary.ofNatBits
    (T.getD ((i.setWidth 32).toNat % T.length) 0 - e + 0x4000000000000000#64).toNat : Binary64)
  (r, (ddIn T X).2.1, ma nf t1
    (ma nf (-r) (d64 wC1h - r * d64 wC1h) (d64 wC1h)) (ddIn T X).2.2)

/-! ## The program -/

/-- `x > -1`, `2^-50 ≤ |x| < 2^898`, `0 < |n| ≤ 2^53`, on `[n, x]`. -/
def cnG : Exp [.u64, .f64] .bool :=
  .eq (.or (.or (.or
    (.ite (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x3cd0000000000000#64))
      (.word 0x3b40000000000000#64)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.bits64 (v# 1)) (.word 0xbff0000000000000#64)) (.word 0#64) (.word 1#64)))
    (.ite (.ult (.iadd (v# 0) (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
      (.word 0#64) (.word 1#64)))
    (.ite (.eq (v# 0) (.word 0#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

def cnRed (T : List (BitVec 64)) (nf : Bool := false) : Red .u64 where
  g := cnG
  red :=
    -- y: [n, x]; X: [y, n, x]; bb: [X, y, n, x]; t: [bb, X, y, n, x]
    .note (.rem "y = n; X + t = 1 + x exactly") <|
    .let_ "y" (.cvt64 (v# 0))
    (.let_ "X" (.add64 (.f64 w1) (v# 2))
    (.let_ "bb" (.sub64 (v# 0) (.f64 w1))
    (.let_ "t" (.add64 (.sub64 (.f64 w1) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 4) (v# 0)))
    -- ix: [t, bb, X, y, n, x]; u: [ix, t, …]; i: [u, ix, t, …]; e: [i, u, ix, t, …]
    (.note (.rem "log2 X = k - log2 R[i] + log2(1 + r), with z = 2^-k*X and r = z*R[i] - 1 (exact)") <|
      .let_ "ix" (.bits64 (v# 2))
    (.let_ "u" (.iadd (v# 0) (.word wAdd))
    (.let_ "i" (.shl (.and (.shr (v# 0) 44) (.word 255#64)) 2)
    (.let_ "e" (.shl (.shr (v# 1) 52) 52)
    -- o: [e, i, u, ix, t, bb, X, y, n, x]; z: [o, e, i, u, ix, t, bb, X, y, n, x]
    (.let_ "o" (.shr (v# 2) 45)
    (.let_ "z" (.ofBits64 (.iadd (.isub (v# 4) (v# 1)) (.word 0x4000000000000000#64)))
    -- z': [z, o, e, i, u, ix, t, bb, X, y, n, x]; c: [z', z, o, …]; t': [c, z', z, o, e, i, u, ix, t, …]
    (.note (.rem "In the cells around 1, r = x itself") <|
      .let_ "zp" (.ite (.eq (v# 1) (.word wOne)) (v# 11) (v# 0))
    (.let_ "c" (.ite (.eq (v# 2) (.word wOne)) (.f64 0) (.f64 wM1))
    (.let_ "tp" (.ite (.eq (v# 3) (.word wOne)) (.f64 0) (v# 8))
    -- r: [t', c, z', z, o, e, i, u, ix, t, bb, X, y, n, x]
    (.let_ "r" (spLIR nf (.ofBits64 (.table "" T (.trunc (v# 6)))) (.succ (.succ .zero)) (.succ .zero))
    -- s0: [r, t', c, z', z, o, e, i, u, ix, t, bb, X, y, n, x]
    (.note (.rem "s0 + ll = k - log2 R[i], and log2(1 + t/X) added to ll") <|
      .let_ "s0" (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.shr (v# 8) 52))) (.f64 wK))
      (.ofBits64 (.table "" T (.trunc (.iadd (v# 7) (.word 1#64))))))
    -- [s0, r, t', c, z', z, o, e, i, u, ix, t, bb, X, y, n, x]
    (.tcons (v# 14) (.tcons (v# 1) (.tcons (v# 0) (.tcons (maIR nf
      (.mul64 (v# 2) (.ofBits64 (.iadd (.isub (.table "" T (.trunc (v# 8))) (v# 7))
        (.word 0x4000000000000000#64))))
      (maIR nf (.neg64 (v# 1)) (.sub64 (.f64 wC1h) (.mul64 (v# 1) (.f64 wC1h))) (.f64 wC1h))
      (.ofBits64 (.table "" T (.trunc (.iadd (v# 8) (.word 2#64)))))) .tnil))))))))))))))))))
  gF := rfl
  redF := by cases nf <;> rfl

theorem cnRed_eval (nf : Bool) (T : List (BitVec 64)) (x : Binary64) (n : BitVec 64) :
    (cnRed T nf).red.evalP P0 (.cons n (.cons x .nil)) = (cvt64F n, (cnIn nf T x (t2s (d64 w1) x).1 (t2s (d64 w1) x).2).1,
      (cnIn nf T x (t2s (d64 w1) x).1 (t2s (d64 w1) x).2).2.1, (cnIn nf T x (t2s (d64 w1) x).1 (t2s (d64 w1) x).2).2.2,
      ()) := by
  simp only [cnRed, spLIR_eval, maIR_eval, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

/-! ## The correction -/

/-- `log2(1 + τ)` for a tiny `τ`. -/
private theorem log_tiny {τ : ℝ} (h : |τ| ≤ 1 / 2 ^ 52) :
    |Real.logb 2 (1 + τ) - τ / Real.log 2| ≤ 1 / 2 ^ 103 := by
  have hr : |τ| ≤ 3 / 1024 := h.trans (by norm_num)
  have hP := fQ_spec hr
  have hN := abs_le_of_sub (fQ_near hr)
  have sq : τ ^ 2 ≤ (1 / 2 ^ 52) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have q : |τ ^ 2 * fQ τ| ≤ (1 / 2 ^ 52) ^ 2 * 1 :=
    pm (by rw [abs_of_nonneg (sq_nonneg τ)]; exact sq) (hN.trans (by
      rw [abs_of_neg (by norm_num)]; norm_num))
  have t := abs_sub (τ ^ 2 * fQ τ) (τ / Real.log 2 + τ ^ 2 * fQ τ - Real.logb 2 (1 + τ))
  rw [show τ ^ 2 * fQ τ - (τ / Real.log 2 + τ ^ 2 * fQ τ - Real.logb 2 (1 + τ)) =
    Real.logb 2 (1 + τ) - τ / Real.log 2 by ring] at t
  linarith only [t, q, hP, sq]

/-- `t1·c` against `log2(1 + τ)` for `t1 ≈ τ·(1 + r)` and `c ≈ C1·(1 - r + r²)`. -/
private theorem corr {τ r t1 c : ℝ} (hτ : |τ| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 90) (hr : |r| ≤ 3 / 1024)
    (ht : |t1 - τ * (1 + r)| ≤ 1 / 2 ^ 105) (hc : |c - 1 / Real.log 2 * (1 - r + r ^ 2)| ≤ 1 / 2 ^ 50) :
    |t1 * c - Real.logb 2 (1 + τ)| ≤ 1 / 100 / 2 ^ 53 * r ^ 2 + 1 / 2 ^ 101 ∧ |t1 * c| ≤ 1 / 2 ^ 52 := by
  have l0 := Mathri.Real.log2_gt
  have hL : |1 / Real.log 2| ≤ 1445 / 1000 := by
    rw [abs_of_pos (one_div_pos.2 (by linarith only [l0])), div_le_iff₀ (by linarith only [l0])]
    linarith only [l0]
  have a1 := log_tiny (hτ.trans (by norm_num))
  have r2 : r ^ 2 ≤ (3 / 1024) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have sq0 := sq_nonneg r
  obtain ⟨r3, r4⟩ := abs_le.1 hr
  have p1 : |1 - r + r ^ 2| ≤ 1003 / 1000 := by rw [abs_le]; constructor <;> linarith only [r2, r3, r4, sq0]
  have p2 := pm hL p1
  have c1 : |c| ≤ 146 / 100 := by have := abs_le_of_sub hc; linarith only [this, p2]
  have p3 : |1 + r| ≤ 1003 / 1000 := by rw [abs_le]; constructor <;> linarith only [r3, r4]
  have p4 := pm hτ p3
  have e := err_mul ht hc p4 c1
  -- `(1 + r)(1 - r + r²) = 1 + r³`
  have p5 : |τ * (1 / Real.log 2) * (r * r ^ 2)| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * (1445 / 1000) * (3 / 1024 * r ^ 2) :=
    pm (pm hτ hL) (pm hr (le_of_eq (abs_of_nonneg sq0)))
  have t1' := abs_add_le (t1 * c - τ * (1 + r) * (1 / Real.log 2 * (1 - r + r ^ 2)))
    (τ * (1 / Real.log 2) * (r * r ^ 2) - (Real.logb 2 (1 + τ) - τ / Real.log 2))
  have t2 := abs_sub (τ * (1 / Real.log 2) * (r * r ^ 2)) (Real.logb 2 (1 + τ) - τ / Real.log 2)
  rw [show t1 * c - τ * (1 + r) * (1 / Real.log 2 * (1 - r + r ^ 2)) +
    (τ * (1 / Real.log 2) * (r * r ^ 2) - (Real.logb 2 (1 + τ) - τ / Real.log 2)) =
    t1 * c - Real.logb 2 (1 + τ) by ring] at t1'
  have m := pm (abs_le_of_sub ht) c1
  constructor
  · linarith only [t1', t2, e, p5, a1, sq0]
  · linarith only [m, p4]

/-- `c = fma(-r, C1 - r·C1, C1)`. -/
private theorem c_spec (nf : Bool) {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 3 / 1024) :
    let c := ma nf (-r) (d64 wC1h - r * d64 wC1h) (d64 wC1h)
    Fin64 c ∧ |val c - 1 / Real.log 2 * (1 - val r + val r ^ 2)| ≤ 1 / 2 ^ 50 := by
  intro c
  have hC : Fin64 (d64 wC1h) ∧ val (d64 wC1h) = 3248660424278399 / 2251799813685248 := by
    have := of_decodes (w := wC1h) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have bC : |val (d64 wC1h)| ≤ 145 / 100 := by rw [hC.2, abs_of_pos (by norm_num)]; norm_num
  have c1 : |val (d64 wC1h) - 1 / Real.log 2| ≤ 1 / 2 ^ 55 := by
    rw [hC.2]
    have := abs_sub ((3248660424278399 / 2251799813685248 +
      1651415998432073 / 81129638414606681695789005144064 : ℝ) - 1 / Real.log 2)
      (1651415998432073 / 81129638414606681695789005144064)
    rw [show (3248660424278399 / 2251799813685248 + 1651415998432073 / 81129638414606681695789005144064 : ℝ) -
      1 / Real.log 2 - 1651415998432073 / 81129638414606681695789005144064 =
      3248660424278399 / 2251799813685248 - 1 / Real.log 2 by ring,
      abs_of_pos (by norm_num : (0 : ℝ) < 1651415998432073 / 81129638414606681695789005144064)] at this
    linarith only [this, C1_spec]
  obtain ⟨f1, e1, -⟩ := rn_mul fr hC.1 hr bC (by norm_num)
  have e1 := weaken_η e1
  have m1 := pm hr bC
  have b1 := abs_le_of_sub e1
  obtain ⟨f2, e2, -⟩ := rn_sub hC.1 f1 bC (B := 1) (by linarith only [b1, m1]) (by norm_num)
  have e2 := weaken_η e2
  have m2 := abs_sub (val (d64 wC1h)) (val (r * d64 wC1h))
  have b2 := abs_le_of_sub e2
  obtain ⟨f3, e3⟩ := ma_err nf (neg_fin fr) f2 hC.1 (A := 1) (B := 2) (C := 2)
    (by rw [val_neg fr, abs_neg]; linarith only [hr]) (by linarith only [b2, m2, b1, m1, bC])
    (by linarith only [bC]) (by norm_num)
  have x3 := xtr_le nf (pm (show |val (-r)| ≤ 3 / 1024 by rw [val_neg fr, abs_neg]; exact hr)
    (show |val (d64 wC1h - r * d64 wC1h)| ≤ 2 by linarith only [b2, m2, b1, m1, bC]))
  refine ⟨f3, ?_⟩
  set C := val (d64 wC1h)
  rw [val_neg fr] at e3 x3
  have d1 : |val (d64 wC1h - r * d64 wC1h) - (C - val r * C)| ≤ 1 / 2 ^ 52 := by
    have := abs_sub (val (d64 wC1h - r * d64 wC1h) - (C - val (r * d64 wC1h))) (val (r * d64 wC1h) - val r * C)
    rw [show val (d64 wC1h - r * d64 wC1h) - (C - val (r * d64 wC1h)) - (val (r * d64 wC1h) - val r * C) =
      val (d64 wC1h - r * d64 wC1h) - (C - val r * C) by ring] at this
    linarith only [this, e1, e2, m1, m2, b1, bC]
  have d2 := pm (show |-val r| ≤ 3 / 1024 by rw [abs_neg]; exact hr) d1
  have r2 : val r ^ 2 ≤ (3 / 1024) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  obtain ⟨r3, r4⟩ := abs_le.1 hr
  have p1 : |1 - val r + val r ^ 2| ≤ 1003 / 1000 := by
    rw [abs_le]; constructor <;> linarith only [r2, r3, r4, sq_nonneg (val r)]
  have d3 := pm c1 p1
  have d4 : |-val r * val (d64 wC1h - r * d64 wC1h) + C| ≤ 2 := by
    have := abs_add_le (-val r * val (d64 wC1h - r * d64 wC1h)) C
    have q := pm (show |-val r| ≤ 3 / 1024 by rw [abs_neg]; exact hr) (abs_le_of_sub e2)
    linarith only [this, q, m1, m2, b1, bC]
  have t1 := abs_add_le (val c - (-val r * val (d64 wC1h - r * d64 wC1h) + C))
    (-val r * (val (d64 wC1h - r * d64 wC1h) - (C - val r * C)) + (C - 1 / Real.log 2) * (1 - val r + val r ^ 2))
  have t2 := abs_add_le (-val r * (val (d64 wC1h - r * d64 wC1h) - (C - val r * C)))
    ((C - 1 / Real.log 2) * (1 - val r + val r ^ 2))
  rw [show val c - (-val r * val (d64 wC1h - r * d64 wC1h) + C) + (-val r * (val (d64 wC1h - r * d64 wC1h) -
    (C - val r * C)) + (C - 1 / Real.log 2) * (1 - val r + val r ^ 2)) =
    val c - 1 / Real.log 2 * (1 - val r + val r ^ 2) by ring] at t1
  have e3' : |val c - (-val r * val (d64 wC1h - r * d64 wC1h) + C)| ≤ 1 / 2 ^ 51 := by
    refine e3.trans ?_
    linarith only [d4, x3]
  linarith only [t1, t2, d2, d3, e3']

/-! ## The guard -/

private theorem or_zero' {a b : BitVec 64} (h : (a ||| b) = 0#64) : a = 0#64 ∧ b = 0#64 := or_zero h

/-- What the guard gives. -/
theorem cnG_dom {x : Binary64} {n : BitVec 64} (h : cnG.evalP P0 (.cons n (.cons x .nil)) = true) :
    Fin64 x ∧ -1 + 1 / 2 ^ 53 ≤ val x ∧ 1 / 2 ^ 50 ≤ |val x| ∧ |val x| ≤ 2 ^ 898 ∧ n ≠ 0#64 ∧
      |n.toInt| ≤ 2 ^ 53 := by
  obtain ⟨h123, h4⟩ := or_zero' (of_decide_eq_true h)
  obtain ⟨h12, h3⟩ := or_zero' h123
  obtain ⟨h1, h2⟩ := or_zero' h12
  have h1 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
    0x3cd0000000000000#64).toNat < (0x3b40000000000000#64).toNat := ite_zero h1
  have h2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat :=
    ite_zero h2
  have h3 : (n + 0x20000000000000#64).toNat < (0x40000000000001#64).toNat := ite_zero h3
  have hn0 : n ≠ 0#64 := fun e => by
    rw [e] at h4; exact absurd h4 (by change ¬ (1#64 = 0#64); decide)
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_sub, word64_abs_toNat, show (0x3cd0000000000000#64).toNat = 0x3cd0000000000000 from rfl,
    show (0x3b40000000000000#64).toNat = 0x3b40000000000000 from rfl] at h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl] at h2
  have w1 : 0x3cd0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have w2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7810000000000000 := by omega
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have v1 : wordAbs 0x3cd0000000000000 = 1 / 2 ^ 50 := by unfold wordAbs; norm_num
  have v2 : wordAbs 0x7810000000000000 = 2 ^ 898 := by unfold wordAbs; norm_num
  have v3 : wordAbs 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by unfold wordAbs; norm_num
  obtain ⟨-, c1, c2⟩ := word_cmp fx (c := 0x3cd0000000000000) (by norm_num)
  obtain ⟨c3, -, -⟩ := word_cmp fx (c := 0x7810000000000000) (by norm_num)
  obtain ⟨c4, c5, -⟩ := word_cmp fx (c := 0x3fefffffffffffff) (by norm_num)
  obtain ⟨s1, -⟩ := sign_word fx (by omega)
  refine ⟨fx, ?_, ?_, ?_, hn0, ?_⟩
  · rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with g | g
    · have := s1 g; linarith only [this]
    · have g' : |val x| ≤ 1 - 1 / 2 ^ 53 := by
        rw [← v3]
        rcases Nat.lt_or_eq_of_le (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x3fefffffffffffff)
          with g | g
        · exact (c4 g).le
        · exact (c5 g).le
      linarith only [(abs_le.1 g').1]
  · rw [← v1]
    rcases Nat.lt_or_eq_of_le w1 with g | g
    · exact (c2 g).le
    · exact (c1 g.symm).ge
  · rw [← v2]; exact (c3 w2).le
  · rw [BitVec.toNat_add, show (0x20000000000000#64).toNat = 0x20000000000000 from rfl,
      show (0x40000000000001#64).toNat = 0x40000000000001 from rfl] at h3
    rw [BitVec.toInt_eq_toNat_cond, abs_le]
    have := n.isLt
    split_ifs <;> constructor <;> omega

/-! ## The reduction -/

/-- The word of `2^-k·R`. -/
private theorem scale_eq {W u : BitVec 64} {q : ℕ} (hq : (u >>> 52).toNat = q) (hq2 : q ≤ 2048) :
    W - ((u >>> 52) <<< 52) + 0x4000000000000000#64 = W + BitVec.ofInt 64 ((1024 - (q : ℤ)) * 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, hq, Nat.shiftLeft_eq, BitVec.toNat_add,
    BitVec.toNat_ofInt, show (0x4000000000000000#64).toNat = 0x4000000000000000 from rfl]
  have := W.isLt
  push_cast
  omega

/-- The ranges of `R` and of `k = 1024 - q`. -/
private theorem ranges {z R X : ℝ} {q : ℕ} (hR : 0 < R) (z7 : 7 / 10 ≤ z) (z14 : z ≤ 141 / 100)
    (hb : |z * R - 1| ≤ 3 / 1024) (hz : z * 2 ^ ((q : ℤ) - 1024) = X) (hX : 1 / 2 ^ 53 ≤ X)
    (hX2 : X ≤ 2 ^ 899) : 1 / 2 ≤ R ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ R * 2 ^ (1024 - (q : ℤ)) ∧
      R * 2 ^ (1024 - (q : ℤ)) < 2 ^ (1024 : ℤ) := by
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have z0 : 0 < z := by linarith only [z7]
  have R1 : 1 / 2 ≤ R := by
    by_contra hc
    have := mul_le_mul z14 (not_le.1 hc).le hR.le (by norm_num)
    linarith only [this, b1]
  have R2 : R ≤ 2 := by
    by_contra hc
    have := mul_le_mul z7 (not_le.1 hc).le (by norm_num) z0.le
    linarith only [this, b2]
  have p0 := two_zpow_pos ((q : ℤ) - 1024)
  have q1 : (970 : ℤ) ≤ q := by
    by_contra hc
    have : (2 : ℝ) ^ ((q : ℤ) - 1024) ≤ 1 / 2 ^ 55 := by
      refine (zpow_le_zpow_right₀ (by norm_num) (by omega : (q : ℤ) - 1024 ≤ -55)).trans (by norm_num)
    have h2 := mul_le_mul z14 this p0.le (by norm_num)
    rw [hz] at h2
    linarith only [h2, hX]
  have q2 : (q : ℤ) ≤ 1924 := by
    by_contra hc
    have : (2 : ℝ) ^ 901 ≤ 2 ^ ((q : ℤ) - 1024) := by
      rw [← zpow_natCast (2 : ℝ) 901]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    have h2 := mul_le_mul z7 this (by positivity) z0.le
    rw [hz] at h2
    linarith only [h2, hX2]
  have g1 : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (1024 - (q : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have g2 : (2 : ℝ) ^ (1024 - (q : ℤ)) ≤ 2 ^ (54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have e1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 * 2 ^ (-900 : ℤ) := by
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -901)).trans (le_of_eq ?_)
    rw [show (-900 : ℤ) = 1 + -901 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  exact ⟨R1, e1.trans (mul_le_mul R1 g1 (two_zpow_pos _).le hR.le),
    lt_of_le_of_lt (mul_le_mul R2 g2 (two_zpow_pos _).le (by norm_num)) (by norm_num)⟩

private theorem zero64 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- Around `1`. -/
private theorem at_one (nf : Bool) {x R Sc s0 l0 : Binary64} (fx : Fin64 x) (fR : Fin64 R) (vR : val R = 1)
    (fS : Fin64 Sc) (fs : Fin64 s0) (v0 : val s0 = 0) (fl0 : Fin64 l0) (vl0 : val l0 = 0)
    (xb : |val x| ≤ 28 / 10000) (hx : 1 / 2 ^ 50 ≤ |val x|) :
    let r := spR nf x R (d64 0)
    InL (Real.logb 2 (1 + val x)) r s0 (ma nf (d64 0 * Sc)
      (ma nf (-r) (d64 wC1h - r * d64 wC1h) (d64 wC1h)) l0) := by
  intro r
  have er : val x * val R + val (d64 0) = val x := by rw [vR, zero64.2]; ring
  obtain ⟨fr1, vr1⟩ := spR_val nf fx fR zero64.1 (N := 512) (C := 0) (le_trans (by norm_num) hx)
    (xb.trans (by norm_num)) (by rw [vR]; norm_num) (by norm_num) (by rw [zero64.2, Int.cast_zero]) (.inl rfl)
    (by rw [er]; exact onGrid_val fx)
  rw [er] at vr1
  change Fin64 r at fr1
  change val r = _ at vr1
  obtain ⟨fc, -⟩ := c_spec nf fr1 (by rw [vr1]; exact xb.trans (by norm_num))
  generalize ma nf (-r) (d64 wC1h - r * d64 wC1h) (d64 wC1h) = c at *
  have ft1 : Fin64 (d64 0 * Sc) := mul_fin zero64.1 fS (by rw [zero64.2, zero_mul, abs_zero]; positivity)
  have vt1 : val (d64 0 * Sc) = 0 := by
    rw [mul_val ft1, zero64.2, zero_mul]; exact roundAt_of_onGrid onGrid_zero
  have eL : val (d64 0 * Sc) * val c + val l0 = 0 := by rw [vt1, vl0]; ring
  obtain ⟨fl, vl⟩ := ma_err' nf (A := 0) (C := 0) ft1 fc fl0 (by rw [vt1, zero_mul, abs_zero]) (by rw [vl0, abs_zero])
    (by norm_num)
  have xl := xtr_le nf (le_refl |val (d64 0 * Sc) * val c|)
  rw [eL, abs_zero, sub_zero] at vl
  rw [vt1, zero_mul, abs_zero] at vl xl
  refine ⟨fr1, fs, fl, by rw [vr1]; exact xb.trans (by norm_num), ?_, .inr ?_, .inl ⟨v0, ?_, ?_, ?_⟩⟩
  · obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fx) (-50) (by
      rw [show (2 : ℝ) ^ (-50 : ℤ) = 1 / 2 ^ 50 by norm_num]; exact hx)
    refine ⟨m * 2 ^ 18, ?_⟩
    rw [vr1, hm, show (-50 : ℤ) - 52 = -102 by norm_num,
      show (2 : ℝ) ^ (-102 : ℤ) = 1 / 2 ^ 102 by norm_num]
    push_cast; field_simp; norm_num
  · rw [vr1]; exact le_trans (by norm_num) hx
  · rw [vr1]; intro h; rw [h, abs_zero] at hx; norm_num at hx
  · rw [vr1]; linarith only [vl, xl, hx]
  · rw [vr1, add_sub_cancel_right]; linarith only [vl, xl, hx, sq_nonneg (val x)]

/-- Elsewhere: the correction for `τ = t/X` in `ll`. -/
private theorem off_one (nf : Bool) {X τ L : ℝ} {r s0 l0 t1 : Binary64} (I : In X r s0 l0) (h0 : val s0 ≠ 0)
    (hτ : |τ| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 90) (ft1 : Fin64 t1)
    (et1 : |val t1 - τ * (1 + val r)| ≤ 1 / 2 ^ 105)
    (hL : L = Real.logb 2 X + Real.logb 2 (1 + τ)) :
    InL L r s0 (ma nf t1
      (ma nf (-r) (d64 wC1h - r * d64 wC1h) (d64 wC1h)) l0) := by
  obtain ⟨fr, fs, fL, br, gr, cs⟩ := I
  obtain ⟨fc, ec⟩ := c_spec nf fr br
  obtain ⟨k1, k2⟩ := corr hτ br et1 ec
  generalize ma nf (-r) (d64 wC1h - r * d64 wC1h) (d64 wC1h) = c at *
  obtain ⟨gs, b1, b2, b3, b4, -⟩ := cs.resolve_left fun h => h0 h.1
  have a1 := abs_add_le (val t1 * val c) (val l0)
  obtain ⟨fl, e3⟩ := ma_err' nf (A := 1) (C := 1) ft1 fc fL (k2.trans (by norm_num)) (b3.trans (by norm_num))
    (by norm_num)
  have x3 := xtr_le nf k2
  have a2 := abs_le_of_sub e3
  have sq0 := sq_nonneg (val r)
  obtain ⟨n, hn⟩ := gr
  refine ⟨fr, fs, fl, br, ⟨n * 2 ^ 59, by rw [hn]; push_cast; field_simp; norm_num⟩, ?_,
    .inr ⟨gs, b1, b2, by linarith only [a1, a2, x3, k2, b3], ?_⟩⟩
  · rcases eq_or_ne n 0 with h | h
    · left; rw [hn, h]; simp
    · right
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      rw [hn, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 61)]
      exact div_le_div_of_nonneg_right h1 (by positivity)
  · rw [hL]
    generalize val (ma nf t1 c l0) = ll at *
    have t1' := abs_add_le (val s0 + val l0 + Real.logb 2 (1 + val r) - Real.logb 2 X)
      ((ll - (val t1 * val c + val l0)) + (val t1 * val c - Real.logb 2 (1 + τ)))
    have t2 := abs_add_le (ll - (val t1 * val c + val l0)) (val t1 * val c - Real.logb 2 (1 + τ))
    rw [show val s0 + val l0 + Real.logb 2 (1 + val r) - Real.logb 2 X +
        ((ll - (val t1 * val c + val l0)) + (val t1 * val c - Real.logb 2 (1 + τ))) =
      val s0 + ll + Real.logb 2 (1 + val r) - (Real.logb 2 X + Real.logb 2 (1 + τ)) by ring] at t1'
    linarith only [t1', t2, b4, e3, x3, a1, k1, k2, b3, sq0]

/-- `t1` against `τ·(1 + r)`. -/
private theorem t1_spec {t Sc : Binary64} {X z R r : ℝ} {q : ℕ} (ft : Fin64 t) (fS : Fin64 Sc)
    (X0 : 0 < X) (ht : |val t| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * X) (hz : z * 2 ^ ((q : ℤ) - 1024) = X)
    (vS : val Sc = R * 2 ^ (1024 - (q : ℤ))) (vr : r = z * R - 1) (br : |r| ≤ 3 / 1024) :
    |val t / X| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 90 ∧ Fin64 (t * Sc) ∧
      |val (t * Sc) - val t / X * (1 + r)| ≤ 1 / 2 ^ 105 := by
  have hτ : |val t / X| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 90 := by
    rw [abs_div, abs_of_pos X0, div_le_iff₀ X0]; exact ht
  have hP : val t * val Sc = val t / X * (1 + r) := by
    have hpp : (2 : ℝ) ^ ((q : ℤ) - 1024) * 2 ^ (1024 - (q : ℤ)) = 1 := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    rw [vS, vr, eq_comm, div_mul_eq_mul_div, div_eq_iff X0.ne', ← hz]
    linear_combination (-(val t * z * R)) * hpp
  have pb := pm hτ (show |1 + r| ≤ 1003 / 1000 by
    obtain ⟨a, b⟩ := abs_le.1 br; rw [abs_le]; constructor <;> linarith only [a, b])
  rw [← hP] at pb
  have ft1 : Fin64 (t * Sc) := mul_fin ft fS (pb.trans (by norm_num))
  have et1 := weaken_η (roundAt_err (val t * val Sc))
  rw [← mul_val ft1] at et1
  exact ⟨hτ, ft1, by rw [← hP]; linarith only [et1, pb]⟩

/-- `cnIn` on the row `R` of the table, whose word is `W`. -/
private def cnRow (nf o : Bool) (x t : Binary64) (r1 R Sc s0 l0 : Binary64) : Binary64 × Binary64 × Binary64 :=
  let r := if o then spR nf x R (d64 0) else r1
  (r, s0, ma nf ((if o then d64 0 else t) * Sc)
    (ma nf (-r) (d64 wC1h - r * d64 wC1h) (d64 wC1h)) l0)

/-- `2^-k·R` for `X`. -/
def cnSc (T : List (BitVec 64)) (X : Binary64) : Binary64 :=
  let u := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd
  ExecFloat.Binary.ofNatBits (T.getD (((((u >>> 44) &&& 255#64) <<< 2).setWidth 32).toNat % T.length) 0 -
    (u >>> 52) <<< 52 + 0x4000000000000000#64).toNat

/-- Whether `X` is in a cell around `1`. -/
def cnO (X : Binary64) : Bool := decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd) >>> 45 = wOne)

/-- `R` for `X`. -/
def cnT (T : List (BitVec 64)) (X : Binary64) : Binary64 :=
  tabAt T ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd) >>> 44) &&& 255#64) <<< 2)

private theorem cnIn_eq (nf : Bool) (T : List (BitVec 64)) (x X t : Binary64) :
    cnIn nf T x X t = cnRow nf (cnO X) x t (rOf nf T X) (cnT T X) (cnSc T X) (ddIn T X).2.1 (ddIn T X).2.2 := by
  unfold cnO cnT
  set u := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd
  unfold cnRow cnSc
  by_cases h : u >>> 45 = wOne
  · simp only [h, decide_true, ↓reduceIte]
    unfold cnIn
    simp only [show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd) >>> 45 = wOne from h, ↓reduceIte]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    unfold cnIn
    simp only [show ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd) >>> 45 = wOne from h, ↓reduceIte]
    rfl

private theorem cnRow_one (nf : Bool) (x t r1 R Sc s0 l0 : Binary64) : cnRow nf true x t r1 R Sc s0 l0 =
    (spR nf x R (d64 0), s0, ma nf (d64 0 * Sc)
      (ma nf (-spR nf x R (d64 0))
        (d64 wC1h - spR nf x R (d64 0) * d64 wC1h) (d64 wC1h)) l0) := rfl

private theorem cnRow_off (nf : Bool) (x t r1 R Sc s0 l0 : Binary64) : cnRow nf false x t r1 R Sc s0 l0 =
    (r1, s0, ma nf (t * Sc)
      (ma nf (-r1) (d64 wC1h - r1 * d64 wC1h) (d64 wC1h)) l0) := rfl

/-- The word of an entry. -/
private theorem tab_word (T : List (BitVec 64)) (i : BitVec 64) :
    T.getD ((i.setWidth 32).toNat % T.length) 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tabAt T i)) := by
  unfold tabAt
  rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The cells around `1`, from the word. -/
private theorem one_iff {w : BitVec 64} {q j : ℕ} (h : w.toNat = 128 * q + j / 2) (hj : j < 256) :
    w = wOne ↔ q = 1024 ∧ (j = 152 ∨ j = 153) := by
  rw [← BitVec.toNat_inj, h, show wOne.toNat = 131148 from rfl]; omega

/-- `s0 ≠ 0` off those cells. -/
private theorem s0_ne {q : ℕ} {Lh : ℝ} (hl : |Lh| < 1) (h : (((q : ℤ) - 1024 : ℤ) : ℝ) + Lh = 0) :
    q = 1024 ∧ Lh = 0 := by
  have hk : |((((q : ℤ) - 1024 : ℤ)) : ℝ)| < 1 := by
    rw [show (((q : ℤ) - 1024 : ℤ) : ℝ) = -Lh by linarith only [h], abs_neg]; exact hl
  rw [← Int.cast_abs] at hk
  have hk : |(q : ℤ) - 1024| < 1 := by exact_mod_cast hk
  have hk := Int.abs_lt_one_iff.1 hk
  rw [hk, Int.cast_zero, zero_add] at h
  exact ⟨by omega, h⟩

/-- The two kinds of cells. Around `1`, the row is that of `R = 1`; elsewhere `t1 = t·2^-k·R` is `t/X·(1 + r)`,
`r` that of `ddIn` on `X`. -/
theorem cn_cells {T : List (BitVec 64)} (hT : ddTabOK T = true) {x X t : Binary64}
    (fX : Fin64 X) (ft : Fin64 t) (h1 : val X + val t = 1 + val x) (hX : 1 / 2 ^ 53 ≤ val X)
    (hX2 : val X ≤ 2 ^ 899) (ht : |val t| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * val X) :
    Fin64 (cnSc T X) ∧
    ((cnO X = true ∧ Fin64 (cnT T X) ∧ val (cnT T X) = 1 ∧ val (ddIn T X).2.1 = 0 ∧ val (ddIn T X).2.2 = 0 ∧
        |val x| ≤ 28 / 10000) ∨
      (cnO X = false ∧ val (ddIn T X).2.1 ≠ 0 ∧ |val t / val X| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 90 ∧
        Fin64 (t * cnSc T X) ∧
        |val (t * cnSc T X) - val t / val X * (1 + val (ddIn T X).1)| ≤ 1 / 2 ^ 105)) := by
  have X0 : 0 < val X := lt_of_lt_of_le (by positivity) hX
  have hXn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X :=
    le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -53)) (by norm_num)) hX
  obtain ⟨q, j, hq, hj, u52, u45, etab, H, z, z0, z1, z2, hz, fr, vr, br, -, fs, vs, el, -⟩ :=
    ddIn_row hT fX hXn
  obtain ⟨o1, o2⟩ := one_row hj H
  obtain ⟨R1, S1, S2⟩ := ranges H.pos (H.lo.trans z1) (z2.trans H.hi) (H.red z z1 z2) hz hX hX2
  have e0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -1)) (by norm_num)
  obtain ⟨fS, vS⟩ := scale_word H.fR (1024 - (q : ℤ)) (e0.trans R1) S1 S2
  have hu := one_iff u45 hj
  have eS : cnSc T X = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tabW T (4 * j))) +
      BitVec.ofInt 64 ((1024 - (q : ℤ)) * 2 ^ 52)).toNat := by
    unfold cnSc
    simp only
    rw [tab_word, etab, scale_eq (W := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tabW T (4 * j)))) u52 hq]
  rw [← eS] at fS vS
  refine ⟨fS, ?_⟩
  have eT : cnT T X = tabW T (4 * j) := etab
  by_cases ho : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd) >>> 45 = wOne
  · obtain ⟨hq1, hj1⟩ := hu.1 ho
    obtain ⟨vR, vLh, vLl⟩ := o1 hj1
    refine .inl ⟨decide_eq_true ho, by rw [eT]; exact H.fR, by rw [eT]; exact vR, by rw [vs, vLh, hq1]; norm_num,
      by rw [el]; exact vLl, ?_⟩
    have c := one_cell hj1 z1 z2
    have z14 := z2.trans H.hi
    have hzX : z = val X := by rw [← hz, hq1]; norm_num
    rw [hzX] at c z14
    have t1 := abs_add_le (val X - 1) (val t)
    rw [show val X - 1 + val t = val x by linarith only [h1]] at t1
    linarith only [t1, c, ht, z14]
  · refine .inr ⟨decide_eq_false ho, fun s0' => ?_, t1_spec ft fS X0 ht hz vS vr br⟩
    rw [vs] at s0'
    obtain ⟨h1, h2⟩ := s0_ne (by
      rcases H.row with ⟨-, g, -⟩ | ⟨-, -, g, -⟩
      · rw [g, abs_zero]; norm_num
      · linarith only [g]) s0'
    exact ho (hu.2 ⟨h1, o2 h2⟩)

/-- `log2(1 + x)` from that of `X`. -/
theorem log_split {x X t : ℝ} (X0 : 0 < X) (h1 : X + t = 1 + x) (hτ : |t / X| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 90) :
    Real.logb 2 (1 + x) = Real.logb 2 X + Real.logb 2 (1 + t / X) := by
  have p : 0 < 1 + t / X := by
    have := (abs_le.1 hτ).1
    linarith only [this, show (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 90 < 1 by norm_num]
  rw [← Real.logb_mul X0.ne' p.ne', ← h1]; congr 1; field_simp

/-- `cnRow` stands for `L`, in both kinds of cells. -/
private theorem row_ok (nf : Bool) {X L : ℝ} {o : Bool} {x t r1 R Sc s0 l0 : Binary64} (I : In X r1 s0 l0) (fx : Fin64 x)
    (fS : Fin64 Sc) (hx : 1 / 2 ^ 50 ≤ |val x|) (e1 : L = Real.logb 2 (1 + val x))
    (e2 : |val t / X| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 90 → L = Real.logb 2 X + Real.logb 2 (1 + val t / X))
    (h : (o = true ∧ Fin64 R ∧ val R = 1 ∧ val s0 = 0 ∧ val l0 = 0 ∧ |val x| ≤ 28 / 10000) ∨
      (o = false ∧ val s0 ≠ 0 ∧ |val t / X| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 90 ∧ Fin64 (t * Sc) ∧
        |val (t * Sc) - val t / X * (1 + val r1)| ≤ 1 / 2 ^ 105)) :
    ∃ r ll, cnRow nf o x t r1 R Sc s0 l0 = (r, s0, ll) ∧ InL L r s0 ll := by
  rcases h with ⟨ho, fR, vR, h0, hl, xb⟩ | ⟨ho, h0, hτ, ft1, et1⟩
  · subst ho
    rw [e1]
    exact ⟨_, _, cnRow_one nf x t r1 R Sc s0 l0, at_one nf fx fR vR fS I.fs h0 I.ft hl xb hx⟩
  · subst ho
    exact ⟨_, _, cnRow_off nf x t r1 R Sc s0 l0, off_one nf I h0 hτ ft1 et1 (e2 hτ)⟩

/-- `(r, s0, ll)` stands for `log2(X + t)`. -/
theorem cnIn_ok (nf : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {x X t : Binary64} (fx : Fin64 x)
    (fX : Fin64 X) (ft : Fin64 t) (h1 : val X + val t = 1 + val x) (hX : 1 / 2 ^ 53 ≤ val X)
    (hX2 : val X ≤ 2 ^ 899) (ht : |val t| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * val X) (hx : 1 / 2 ^ 50 ≤ |val x|) :
    InL (Real.logb 2 (1 + val x)) (cnIn nf T x X t).1 (cnIn nf T x X t).2.1 (cnIn nf T x X t).2.2 := by
  have X0 : 0 < val X := lt_of_lt_of_le (by positivity) hX
  have hXn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X :=
    le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -53)) (by norm_num)) hX
  obtain ⟨fS, h⟩ := cn_cells hT fX ft h1 hX hX2 ht
  rw [← (rOf_val nf hT fX hXn).2] at h
  obtain ⟨r, ll, e, H⟩ := row_ok nf (ddIn_specR nf hT fX hXn) fx fS hx rfl (log_split X0 h1) h
  rw [cnIn_eq, e]
  exact H

/-- The exact sum `X + t = 1 + x`, on the guard. -/
theorem cn_sum {x : Binary64} (fx : Fin64 x) (x1 : -1 + 1 / 2 ^ 53 ≤ val x) (x3 : |val x| ≤ 2 ^ 898) :
    let X := (t2s (d64 w1) x).1
    let t := (t2s (d64 w1) x).2
    Fin64 X ∧ Fin64 t ∧ val X + val t = 1 + val x ∧ 1 / 2 ^ 53 ≤ val X ∧ val X ≤ 2 ^ 899 ∧
      |val t| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * val X := by
  intro X t
  have one : Fin64 (d64 w1) ∧ val (d64 w1) = 1 := by
    have := of_decodes (w := w1) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨fX, ft, vX, hs⟩ := t2s_spec one.1 fx (by rw [one.2, abs_one]; norm_num) (x3.trans (by norm_num))
  rw [one.2] at vX hs
  have g53 : OnGrid ((1 : ℝ) / 2 ^ 53) := by
    have := onGrid_of_int 1 (-53) (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  have X1 : 1 / 2 ^ 53 ≤ val (t2s (d64 w1) x).1 := by
    have := Model.roundAt_mono fmt (by linarith only [x1] : 1 / 2 ^ 53 ≤ 1 + val x)
    rwa [roundAt_of_onGrid g53, ← vX] at this
  have ex := weaken_η (roundAt_err (1 + val x))
  rw [← vX, abs_sub_comm, show 1 + val x - val (t2s (d64 w1) x).1 = val (t2s (d64 w1) x).2 by
    linarith only [hs]] at ex
  have p1 : 0 < 1 + val x := by linarith only [x1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
  rw [abs_of_pos p1] at ex
  have x4 := (abs_le.1 x3).2
  have a := le_abs_self (val (t2s (d64 w1) x).2)
  refine ⟨fX, ft, hs, X1, ?_, ?_⟩
  · have b := neg_abs_le (val (t2s (d64 w1) x).2)
    norm_num at ex x4 b hs ⊢
    linarith only [ex, x4, b, hs]
  · linarith only [ex, hs, a, X1]

theorem cnRed_ok {T : List (BitVec 64)} (hT : ddTabOK T = true) (nf : Bool := false) :
    (cnRed T nf).OK fun x n => n.toInt * Real.logb 2 (1 + val x) := by
  intro x n h
  obtain ⟨fx, x1, x2, x3, hn0, hn⟩ := cnG_dom h
  obtain ⟨fy, vy⟩ := cvt64_small hn
  obtain ⟨fX, ft, hs, X1, X2, ht⟩ := cn_sum fx x1 x3
  have hn1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs fun h => hn0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hn2 : |(n.toInt : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hn
  rw [cnRed_eval]
  refine ⟨_, cnIn_ok nf hT fx fX ft hs X1 X2 ht x2, fy, ?_, ?_, ?_⟩
  · simp only [vy]; linarith only [hn1]
  · simp only [vy]; linarith only [hn2]
  · simp only [vy]; rw [sub_self, abs_zero]; positivity

end Mathri.Compoundn.F64
