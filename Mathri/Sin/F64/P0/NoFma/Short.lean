/-
The faithful kernel of the binary64 `sin` and `cos` without FMA, for the shell of
`Mathri.Sin.F64.NoFma.Short`:

    w = k·M2;  r = r1 - w;  rl = ((r1 - r) - w) - k·M3
    z = r·r;  v = (r·z)·(z·S5 + S3) + rl;  q = z·(z·C6 + C4) - 1/2
    c0 = RN(c) to an integer;  p = c0·r;  h = s + p
    y = h + ((c·v + (s·z)·q) + (((c - c0) + cl)·r + (sl + ((s - h) + p))))

`c0` is `0` or `±1`, so that `p` is exact, and `(s - h) + p` is the rounding error of `h`: nothing of the
size of the result is rounded before the last sum. The other part of `c·r` is small against the
result: `|c - c0| ≤ 1/2`, and at most about `s²` for a small `s`. So `y = RN(t)` with `t` within
`4.8e-17·|sin x|` of `sin x` (`shn0Row_spec`), below half an ulp.
-/
module

public import Mathri.Sin.F64.NoFma.ShortHigh
public import Mathri.Sin.F64.ShortRow
import Mathri.Sin.F64.ShortLow
import Mathri.Sin.F64.Core
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `(r, v, z, q)`. -/
def shn0P (kf r1 : Binary64) : Binary64 × Binary64 × Binary64 × Binary64 :=
  let r := (shnRH kf r1).1
  (r, shnHiS r (shnRH kf r1).2, r * r, shnHiQ r)

/-- `c` to the nearest integer. -/
def shnC0 (c : Binary64) : Binary64 :=
  c + ExecFloat.Binary.ofNatBits wC - ExecFloat.Binary.ofNatBits wC

/-- The small part of a row, `h = s + p`. -/
def shn0Lo (s sl c cl r v z q c0 p h : Binary64) : Binary64 :=
  c * v + s * z * q + ((c - c0 + cl) * r + (sl + (s - h + p)))

/-- One row. -/
def shn0Row (s sl c cl r v z q : Binary64) : Binary64 :=
  s + shnC0 c * r + shn0Lo s sl c cl r v z q (shnC0 c) (shnC0 c * r) (s + shnC0 c * r)

/-- The kernel. -/
def shn0Ker (ws : List (BitVec 64)) (i : BitVec 32) (kf r1 : Binary64) : Binary64 :=
  shn0Row (shWord ws i 0#32) (shWord ws i 1#32) (shWord ws i 2#32) (shWord ws i 3#32) (shn0P kf r1).1
    (shn0P kf r1).2.1 (shn0P kf r1).2.2.1 (shn0P kf r1).2.2.2

/-- The end, over `[q, v, z, r, w, cl, c, sl, s, j, r1, kf, i, …]`. -/
def shn0RowE {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "c0 is c to the nearest integer, 0 or +-1, so p = c0*r is exact; h + ((s - h) + p) = s + p.") <|
  .let_ "c0" (.sub64 (.add64 (v# 6) (.f64 wC)) (.f64 wC))
  (.let_ "p" (.mul64 (v# 0) (v# 4))
  -- h: [h, p, c0, q, v, z, r, w, cl, c, sl, s, …]
  (.let_ "h" (.add64 (v# 10) (v# 0))
    (.note (.rem "Only this last sum rounds at the size of the result.") <|
     .add64 (v# 0) (.add64 (.add64 (.mul64 (v# 9) (v# 4)) (.mul64 (.mul64 (v# 11) (v# 5)) (v# 3)))
      (.add64 (.mul64 (.add64 (.sub64 (v# 9) (v# 2)) (v# 8)) (v# 6))
        (.add64 (v# 10) (.add64 (.sub64 (v# 11) (v# 0)) (v# 1))))))))

/-- The words of the row, the reduction and the polynomials, then `e`. -/
def shn0IR (ws : List (BitVec 64)) {Γ : List Ty}
    (e : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 ::
      .u32 :: Γ) .f64) : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Row i mod 256: s + sl ~ sin a and c + cl ~ cos a, a = i*pi/128.") <|
  .let_ "j" (.shl (v# 2) 2)
  (.let_ "s" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "c" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  -- w: [cl, c, sl, s, j, r1, kf, i]
  (.note (.rem "r = RN(rh - kf*M2); v holds its rounding error, kf*M3 and sin r - r.") <|
   .let_ "w" (.mul64 (v# 6) (.f64 wM2))
  (.let_ "r" (.sub64 (v# 6) (v# 0))
  (.let_ "z" (.mul64 (v# 0) (v# 0))
  -- v: [z, r, w, cl, c, sl, s, j, r1, kf, i]
  (.let_ "v" (.add64 (.mul64 (.mul64 (v# 1) (v# 0)) (.add64 (.mul64 (v# 0) (.f64 wsS5)) (.f64 wsS3)))
    (.sub64 (.sub64 (.sub64 (v# 8) (v# 1)) (v# 2)) (.mul64 (v# 9) (.f64 wM3))))
  (.note (.rem "q ~ (cos r - 1)/r^2.") <|
   .let_ "q" (.add64 (.mul64 (v# 1) (.add64 (.mul64 (v# 1) (.f64 wqC6)) (.f64 wqC4))) (.f64 wNH)) e)))))))))

theorem shn0KerIR_eval (ws : List (BitVec 64)) : D1KerIR (shn0IR ws shn0RowE) (shn0Ker ws) := by
  intro Γ i kf r1 ρ
  simp only [shn0IR, shn0RowE, Exp.evalP, Env.get, shn0Ker, shn0P, shn0Row, shn0Lo, shnC0, shWord, shnRH, shnHiS,
    shnHiQ, BitVec.add_zero]

/-! ## The polynomials -/

/-- What a row asks of `(r, v)`: `r + v` against `sin ρ`. -/
structure Shn0OK (r v : Binary64) (ρ k : ℝ) : Prop where
  fr : Fin64 r
  fv : Fin64 v
  br : |val r| ≤ 1001 / 1000 * |ρ| + 14 / 10 ^ 20
  bv : |val v| ≤ 253 / 10 ^ 7 * |ρ| + 15 / 10 ^ 21
  er : |val r + val v - Real.sin ρ| ≤ 2756 / 10 ^ 20 * |ρ| + 65 / 10 ^ 42 * |k| + 2 / 10 ^ 38

theorem shn0P_ok {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShInN i kf rh K k ρ) :
    Shn0OK (shn0P kf rh).1 (shn0P kf rh).2.1 ρ k ∧
      ShnQOK (shn0P kf rh).2.2.1 (shn0P kf rh).2.2.2 ρ := by
  obtain ⟨fr, fl, hn, hrb, hrl, bl⟩ := shnRH_spec h
  have hρ := h.bρ
  have ha := abs_nonneg ρ
  have hk := h.bk
  have hk0 := abs_nonneg (k : ℝ)
  obtain ⟨hq, T, hT, bT, hv⟩ := shnHi_ok fr hn hrb hρ
  obtain ⟨fv, ev, -⟩ := hv fl (by linarith only [bl, hρ, hk])
  unfold shn0P
  dsimp only
  generalize (shnRH kf rh).1 = r at *
  generalize (shnRH kf rh).2 = rl at *
  have hn' : |val r - ρ| ≤ _ := hn
  have m := abs_add_le T (val rl)
  refine ⟨⟨fr, fv, ?_, ?_, ?_⟩, hq⟩
  · have := abs_le_of_sub hn'; linarith only [this, ha]
  · have := abs_le_of_sub ev; linarith only [this, m, bT, bl, ha, hk]
  · rw [show val r + val (shnHiS r rl) - Real.sin ρ = (val (shnHiS r rl) - (T + val rl)) +
      (T - (Real.sin ρ - ρ)) + (val r + val rl - ρ) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [ev, m, hT, bT, bl, hrl, ha, hk0]

/-! ## A row -/

/-- `c0` is an integer, `0` or `±1`, within `1/2` of `c`. -/
theorem shnC0_spec {c : Binary64} (fc : Fin64 c) (bc : |val c| ≤ 1) :
    Fin64 (shnC0 c) ∧ ∃ n : ℤ, val (shnC0 c) = n ∧ (n = -1 ∨ n = 0 ∨ n = 1) ∧ |val c - n| ≤ 1 / 2 := by
  obtain ⟨-, -, -, ⟨hCf, hCv⟩⟩ := crRed_consts
  push_cast at hCv
  unfold shnC0
  generalize (ExecFloat.Binary.ofNatBits wC : Binary64) = C at *
  obtain ⟨b1, b2⟩ := abs_le.1 bc
  have f1 : Fin64 (c + C) := add_fin fc hCf (by
    rw [hCv]; refine fin_le ?_
    rw [abs_of_pos (by linarith only [b1])]; linarith only [b2])
  have e1 : |val (c + C) - (val c + 6755399441055744)| ≤ 1 / 2 := by
    rw [add_val f1, hCv]
    obtain ⟨n0, hn0, hn1⟩ : ∃ n0 : ℤ, |(n0 : ℝ) - (val c + 6755399441055744)| ≤ 1 / 2 ∧ |n0| < 2 ^ 53 := by
      refine ⟨round (val c + 6755399441055744), by rw [abs_sub_comm]; exact abs_sub_round _, ?_⟩
      have h1 := abs_le.1 (abs_sub_round (val c + 6755399441055744))
      have : |(round (val c + 6755399441055744) : ℝ)| < 2 ^ 53 := by
        rw [abs_lt]; constructor <;> linarith only [h1.1, h1.2, b1, b2]
      exact_mod_cast this
    exact (round_nearest (onGrid_int n0 hn1) _).trans hn0
  obtain ⟨g1, g2⟩ := abs_le.1 e1
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val (c + C) = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val f1) 52 (by
      rw [abs_of_pos (by linarith only [g1, b1])]; norm_num; linarith only [g1, b1])
    exact ⟨n, by rw [hn]; norm_num⟩
  have hn : |val c - ((N - 6755399441055744 : ℤ) : ℝ)| ≤ 1 / 2 := by
    rw [abs_sub_comm]; push_cast; rw [← hN]
    rwa [show val (c + C) - 6755399441055744 - val c = val (c + C) - (val c + 6755399441055744) by ring]
  generalize hm : N - 6755399441055744 = m at hn
  have hNm : (N : ℝ) - 6755399441055744 = m := by rw [← hm]; push_cast; ring
  have hm1 : m = -1 ∨ m = 0 ∨ m = 1 := by
    obtain ⟨g3, g4⟩ := abs_le.1 hn
    have h1 : (-2 : ℝ) < m := by linarith only [g4, b1]
    have h2 : (m : ℝ) < 2 := by linarith only [g3, b2]
    have h1' : (-2 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < 2 := by exact_mod_cast h2
    omega
  have gm : OnGrid (m : ℝ) := onGrid_int m (by rcases hm1 with h | h | h <;> rw [h] <;> norm_num)
  have f2 : Fin64 (c + C - C) := sub_fin f1 hCf (by
    rw [hN, hCv, hNm]; refine fin_le ?_
    rcases hm1 with h | h | h <;> rw [h] <;> norm_num)
  exact ⟨f2, m, by rw [sub_exact f2 (by rw [hN, hCv, hNm]; exact gm), hN, hCv, hNm], hm1, hn⟩

/-- `h = s + p` and its rounding error `(s - h) + p`, exactly. -/
private theorem shn0_sum {s p : Binary64} (fs : Fin64 s) (fp : Fin64 p) (bs : |val s| ≤ 1) (bp : |val p| ≤ 1)
    (h : |val p| ≤ |val s|) :
    Fin64 (s + p) ∧ |val (s + p) - (val s + val p)| ≤
        1 / 9007199254740992 * |val s + val p| + 1 / 2 ^ 200 ∧
      Fin64 (s - (s + p) + p) ∧ val (s - (s + p) + p) = val s + val p - val (s + p) := by
  have gs := onGrid_val fs
  have gp := onGrid_val fp
  obtain ⟨f1, e1, b1⟩ := rn_add fs fp bs bp (by norm_num)
  replace e1 := weaken_η e1
  have v1 := add_val f1
  have g1 : OnGrid (val s - val (s + p)) := by
    rw [v1]; exact ddl_first_exact gs gp h
  have f2 : Fin64 (s - (s + p)) := sub_fin fs f1 (fin_le (by
    have := abs_sub (val s) (val (s + p)); linarith only [this, b1, bs]))
  have v2 := sub_exact f2 g1
  have f3 : Fin64 (s - (s + p) + p) := add_fin f2 fp (fin_le (by
    rw [v2]
    have := abs_add_three (val s) (-val (s + p)) (val p)
    rw [abs_neg, ← sub_eq_add_neg] at this; linarith only [this, b1, bs, bp]))
  refine ⟨f1, e1, f3, ?_⟩
  have g3 := add_err_onGrid gs gp
  rw [← v1] at g3
  rw [add_exact f3 (by rw [v2]; convert g3 using 1; ring), v2]; ring

/-- One rounding of `x`, `y` its value. -/
private abbrev Rn (y x : ℝ) : Prop := |y - x| ≤ 1 / 9007199254740992 * |x| + 1 / 2 ^ 200

/-- The part of `c` beside `c0`, times `r`: `c1` and its product. -/
private theorem shn0_c1 {ch cl r n d c1 p1 : ℝ} (br : |r| ≤ 12286 / 10 ^ 6) (hcl : |cl| ≤ 23 / 10 ^ 17)
    (ed : Rn d (ch - n)) (e1 : Rn c1 (d + cl)) (e2 : Rn p1 (c1 * r)) :
    |p1 - (ch - n + cl) * r| ≤ 42 / 10 ^ 19 * |ch - n| + 6 / 10 ^ 32 * |r| + 5 / 2 ^ 200 ∧
      |p1| ≤ 124 / 10 ^ 4 * |ch - n| + 25 / 10 ^ 17 * |r| + 2 / 2 ^ 200 := by
  have hδ0 := abs_nonneg (ch - n)
  have hr0 := abs_nonneg r
  have bd := abs_le_of_sub ed
  have m1 := abs_add_le d cl
  have b1 := abs_le_of_sub e1
  have u1 : |c1 - (ch - n + cl)| ≤ 2223 / 10 ^ 19 * |ch - n| + 26 / 10 ^ 33 + 3 / 2 ^ 200 := by
    rw [show c1 - (ch - n + cl) = (c1 - (d + cl)) + (d - (ch - n)) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [e1, ed, m1, bd, hδ0, hcl]
  have b1' : |c1| ≤ 1001 / 1000 * |ch - n| + 24 / 10 ^ 17 := by linarith only [b1, m1, bd, hδ0, hcl]
  have u3 := mul_le_mul_of_nonneg_left br hδ0
  have c1r := pm b1' (le_refl |r|)
  have u2 := pm u1 (le_refl |r|)
  constructor
  · rw [show p1 - (ch - n + cl) * r = (p1 - c1 * r) + (c1 - (ch - n + cl)) * r by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [e2, c1r, u2, u3, br, hδ0, hr0]
  · have := abs_le_of_sub e2
    linarith only [this, c1r, u3, br, hδ0, hr0]

/-- The roundings of the small part, on the reals. -/
private theorem shn0_small {S ρ sh sl ch cl r v n hh he p1 b0 B a1 sz q a2 A t δ : ℝ}
    (hδ0 : 0 ≤ δ) (hsS : |sh| ≤ 1001 / 1000 * |S|)
    (br : |r| ≤ 1001 / 1000 * |ρ| + 14 / 10 ^ 20) (bv : |ch * v| ≤ 253 / 10 ^ 7 * |ρ| + 15 / 10 ^ 21)
    (hn : |n * r| ≤ |r|) (hsl : |sl| ≤ 23 / 10 ^ 17 * |S|)
    (ve : he = sh + n * r - hh) (eh : Rn hh (sh + n * r))
    (p1e : |p1 - (ch - n + cl) * r| ≤ 42 / 10 ^ 19 * δ + 6 / 10 ^ 32 * |r| + 5 / 2 ^ 200)
    (w2 : |p1| ≤ 124 / 10 ^ 4 * δ + 25 / 10 ^ 17 * |r| + 2 / 2 ^ 200)
    (c2 : |sz * q| ≤ 76 / 10 ^ 6 * |sh| + 1 / 2 ^ 200)
    (e3 : Rn b0 (sl + he)) (e4 : Rn B (p1 + b0)) (e5 : Rn a1 (ch * v)) (e7 : Rn a2 (sz * q))
    (e8 : Rn A (a1 + a2)) (e9 : Rn t (A + B)) :
    |hh + t - (sh + n * r + sl + (ch - n + cl) * r + ch * v + sz * q)| ≤
      7 / 10 ^ 18 * δ + 27 / 10 ^ 21 * |S| + 1 / 10 ^ 20 * |ρ| + 1 / 10 ^ 35 := by
  have ha := abs_nonneg ρ
  have hS0 := abs_nonneg S
  have hr0 := abs_nonneg r
  have ms := abs_add_le sh (n * r)
  have be : |he| ≤ 112 / 10 ^ 18 * (|S| + |r|) + 1 / 2 ^ 200 := by
    rw [ve, abs_sub_comm]; linarith only [eh, ms, hn, hsS, hS0, hr0]
  have m3 := abs_add_le sl he
  have b3 := abs_le_of_sub e3
  have w3 : |b0| ≤ 35 / 10 ^ 17 * |S| + 12 / 10 ^ 17 * |r| + 3 / 2 ^ 200 := by
    linarith only [b3, m3, hsl, be, hS0, hr0]
  have m4 := abs_add_le p1 b0
  have b4 := abs_le_of_sub e4
  have w4 : |B| ≤ 125 / 10 ^ 4 * δ + 36 / 10 ^ 17 * |S| + 38 / 10 ^ 17 * |r| + 7 / 2 ^ 200 := by
    linarith only [b4, m4, w2, w3, hδ0, hS0, hr0]
  have b5 := abs_le_of_sub e5
  have b7 := abs_le_of_sub e7
  have w5 : |a1| ≤ 254 / 10 ^ 7 * |ρ| + 16 / 10 ^ 21 := by linarith only [b5, bv, ha]
  have w7 : |a2| ≤ 77 / 10 ^ 6 * |S| + 3 / 2 ^ 200 := by linarith only [b7, c2, hsS, hS0]
  have m8 := abs_add_le a1 a2
  have b8 := abs_le_of_sub e8
  have w8 : |A| ≤ 255 / 10 ^ 7 * |ρ| + 78 / 10 ^ 6 * |S| + 17 / 10 ^ 21 := by
    linarith only [b8, m8, w5, w7, ha, hS0]
  have m9 := abs_add_le A B
  have e : hh + t - (sh + n * r + sl + (ch - n + cl) * r + ch * v + sz * q) =
      ((t - (A + B)) + (A - (a1 + a2)) + (B - (p1 + b0)) + (b0 - (sl + he))) +
        ((a1 - ch * v) + (a2 - sz * q) + (p1 - (ch - n + cl) * r)) := by rw [ve]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have u1 := abs_add4 (t - (A + B)) (A - (a1 + a2)) (B - (p1 + b0)) (b0 - (sl + he))
  have u2 := abs_add_three (a1 - ch * v) (a2 - sz * q) (p1 - (ch - n + cl) * r)
  clear e b3 b4 b5 b7 b8 ve eh ms hn
  linarith only [u1, u2, e9, m9, w8, w4, e8, m8, w5, w7, e4, m4, w2, w3, e3, m3, hsl, be, e5, bv, e7, c2,
    hsS, p1e, br, hδ0, hS0, ha]

/-- The roundings of a row, one by one. -/
private theorem shn0_ops {s sl c cl r v z q c0 p h : Binary64} (fs : Fin64 s) (fsl : Fin64 sl) (fc : Fin64 c)
    (fcl : Fin64 cl) (fr : Fin64 r) (fv : Fin64 v) (fz : Fin64 z) (fq : Fin64 q) (f0 : Fin64 c0) (fh : Fin64 h)
    (fe : Fin64 (s - h + p)) (bs : |val s| ≤ 1) (bsl : |val sl| ≤ 1) (bc : |val c| ≤ 1) (bcl : |val cl| ≤ 1)
    (br : |val r| ≤ 1) (bv : |val v| ≤ 1) (bz : |val z| ≤ 1) (bq : |val q| ≤ 1) (b0 : |val c0| ≤ 1)
    (bh : |val h| ≤ 3) (be : |val (s - h + p)| ≤ 1) :
    ∃ d c1 p1 b B a1 sz a2 A t : ℝ, Rn d (val c - val c0) ∧ Rn c1 (d + val cl) ∧ Rn p1 (c1 * val r) ∧
      Rn b (val sl + val (s - h + p)) ∧ Rn B (p1 + b) ∧ Rn a1 (val c * val v) ∧ Rn sz (val s * val z) ∧
      Rn a2 (sz * val q) ∧ Rn A (a1 + a2) ∧ Rn t (A + B) ∧ Fin64 (h + shn0Lo s sl c cl r v z q c0 p h) ∧
      val (h + shn0Lo s sl c cl r v z q c0 p h) = Model.roundAt fmt (val h + t) := by
  unfold shn0Lo
  have hd := (abs_sub (val c) (val c0)).trans (add_le_add bc b0)
  have fd : Fin64 (c - c0) := sub_fin fc f0 (fin_le (hd.trans (by norm_num)))
  have ed := weaken_η (roundAt_err (val c - val c0))
  rw [← sub_val fd] at ed
  have bd : |val (c - c0)| ≤ 3 := by have := abs_le_of_sub ed; linarith only [this, hd]
  obtain ⟨g1, e1, b1⟩ := rn_add fd fcl bd bcl (by norm_num)
  obtain ⟨g2, e2, b2⟩ := rn_mul g1 fr b1 br (by norm_num)
  obtain ⟨g3, e3, b3⟩ := rn_add fsl fe bsl be (by norm_num)
  obtain ⟨g4, e4, b4⟩ := rn_add g2 g3 b2 b3 (by norm_num)
  obtain ⟨g5, e5, b5⟩ := rn_mul fc fv bc bv (by norm_num)
  obtain ⟨g6, e6, b6⟩ := rn_mul fs fz bs bz (by norm_num)
  obtain ⟨g7, e7, b7⟩ := rn_mul g6 fq b6 bq (by norm_num)
  obtain ⟨g8, e8, b8⟩ := rn_add g5 g7 b5 b7 (by norm_num)
  obtain ⟨g9, e9, b9⟩ := rn_add g8 g4 b8 b4 (by norm_num)
  obtain ⟨fy, -, -⟩ := rn_add fh g9 bh b9 (by norm_num)
  exact ⟨_, _, _, _, _, _, _, _, _, _, ed, weaken_η e1, weaken_η e2, weaken_η e3, weaken_η e4, weaken_η e5,
    weaken_η e6, weaken_η e7, weaken_η e8, weaken_η e9, fy, add_val fy⟩

/-- The error of a row before its last sum, by the part `|c - c0|` and the errors of `c`. -/
private theorem shn0_err {sh sl ch cl r v z q : Binary64} {S C ρ k : ℝ} (h : ShRow sh sl ch cl S C)
    (hS : 2454 / 100000 ≤ |val sh|)
    (hρ : |ρ| ≤ 12273 / 1000000) (hp : Shn0OK r v ρ k) (hq : ShnQOK z q ρ) :
    Fin64 (shn0Row sh sl ch cl r v z q) ∧ ∃ (n : ℤ) (t : ℝ), (n = -1 ∨ n = 0 ∨ n = 1) ∧
      |val ch - n| ≤ 1 / 2 ∧ val (shn0Row sh sl ch cl r v z q) = Model.roundAt fmt t ∧
      |t - (S * Real.cos ρ + C * Real.sin ρ)| ≤ 2757 / 10 ^ 20 * |ρ| + 65 / 10 ^ 42 * |k| + 1 / 10 ^ 18 * |S| +
        7 / 10 ^ 18 * |val ch - n| + 1 / 80 * |val ch + val cl - C| + 1 / 10 ^ 6 * |val ch - C| + 2 / 10 ^ 35 := by
  obtain ⟨fr, fv, br, bv, er⟩ := hp
  obtain ⟨fz, fq, bz, bq, hc⟩ := hq
  have ha := abs_nonneg ρ
  have hS0 := abs_nonneg S
  have hbS := h.bS
  obtain ⟨l1, -⟩ := h.lead
  have hsS : |val sh| ≤ 1001 / 1000 * |S| := by have := abs_le_of_sub l1; linarith only [this, hS0]
  have br1 : |val r| ≤ 12286 / 10 ^ 6 := by linarith only [br, hρ]
  have bv1 : |val v| ≤ 1 / 10 ^ 6 := by linarith only [bv, hρ]
  obtain ⟨f0, n, vn, hn, hδ⟩ := shnC0_spec h.f2 h.bc
  have hn1 : |(n : ℝ)| ≤ 1 := by rcases hn with h | h | h <;> rw [h] <;> norm_num
  have gp : OnGrid ((n : ℝ) * val r) := by
    rcases hn with h | h | h <;> rw [h]
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul]; exact onGrid_neg (onGrid_val fr)
    · rw [Int.cast_zero, zero_mul]; exact onGrid_zero
    · rw [Int.cast_one, one_mul]; exact onGrid_val fr
  have bnr : |(n : ℝ) * val r| ≤ |val r| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hn1
  have fp : Fin64 (shnC0 ch * r) := mul_fin f0 fr (fin_le (by rw [vn]; linarith only [bnr, br1]))
  have vp : val (shnC0 ch * r) = n * val r := by rw [mul_exact fp (by rw [vn]; exact gp), vn]
  obtain ⟨fh, eh, fe, ve⟩ := shn0_sum h.f0 fp h.bs (by rw [vp]; linarith only [bnr, br1])
    (by rw [vp]; linarith only [bnr, br1, hS])
  rw [vp] at eh ve
  have ms := abs_add_le (val sh) ((n : ℝ) * val r)
  have be : |val (sh - (sh + shnC0 ch * r) + shnC0 ch * r)| ≤ 1 := by
    rw [ve, abs_sub_comm]; linarith only [eh, ms, bnr, h.bs, br1]
  have bh : |val (sh + shnC0 ch * r)| ≤ 3 := by
    have := abs_le_of_sub eh; linarith only [this, ms, h.bs, bnr, br1]
  have hsl : |val sl| ≤ 23 / 10 ^ 17 * |S| := by have := h.rsl; linarith only [this, hsS, hS0]
  have hcl : |val cl| ≤ 23 / 10 ^ 17 := by have := h.rcl; linarith only [this, h.bc]
  obtain ⟨d, c1, p1, b, B, a1, sz, a2, A, t, ed, e1, e2, e3, e4, e5, e6, e7, e8, e9, fy, vy⟩ :=
    shn0_ops h.f0 h.f1 h.f2 h.f3 fr fv fz fq f0 fh fe h.bs (hsl.trans (by linarith only [hbS])) h.bc
      (hcl.trans (by norm_num)) (br1.trans (by norm_num)) (bv1.trans (by norm_num)) bz bq (by rw [vn]; exact hn1)
      bh be
  refine ⟨fy, n, _, hn, hδ, vy, ?_⟩
  generalize val (sh + shnC0 ch * r) = hh at *
  generalize val (sh - (sh + shnC0 ch * r) + shnC0 ch * r) = he at *
  rw [vn] at ed
  obtain ⟨p1e, w2⟩ := shn0_c1 br1 hcl ed e1 e2
  obtain ⟨c1', c2⟩ := hc _ _ e6
  have bcv : |val ch * val v| ≤ |val v| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h.bc
  have key := shn0_small (abs_nonneg _) hsS br (bcv.trans bv) bnr hsl ve eh p1e w2 c2 e3 e4 e5 e7 e8 e9
  have tS := h.tS
  clear ed e1 e2 e3 e4 e5 e6 e7 e8 e9 p1e w2 fy vy ve eh fe fh fp vp gp f0 vn
  -- the exact parts
  have t1 : |C * (val r + val v - Real.sin ρ)| ≤ 2756 / 10 ^ 20 * |ρ| + 65 / 10 ^ 42 * |k| + 2 / 10 ^ 38 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h.bC).trans er
  have t2 := pm (le_refl |val ch + val cl - C|) (br1.trans (show _ ≤ (1 / 80 : ℝ) by norm_num))
  have t3 := pm (le_refl |val ch - C|) bv1
  have t4 : |(val sh - S) * (Real.cos ρ - 1)| ≤ 24 / 10 ^ 21 * |S| := by
    have hc1 : |Real.cos ρ - 1| ≤ 1 / 10 ^ 4 := by
      have h2 : ρ ^ 2 ≤ 16 / 10 ^ 5 := by
        rw [← sq_abs, sq]
        exact (mul_le_mul hρ hρ (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have := Real.one_sub_sq_div_two_le_cos (x := ρ)
      rw [abs_le]; constructor <;> linarith only [this, h2, Real.cos_le_one ρ]
    have := pm l1 hc1; linarith only [this, hS0]
  have e : hh + t - (S * Real.cos ρ + C * Real.sin ρ) =
      (hh + t - (val sh + n * val r + val sl + (val ch - n + val cl) * val r + val ch * val v + sz * val q)) +
      ((sz * val q - val sh * (Real.cos ρ - 1)) + (val sh + val sl - S) + (val sh - S) * (Real.cos ρ - 1)) +
      ((val ch + val cl - C) * val r + (val ch - C) * val v + C * (val r + val v - Real.sin ρ)) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have u3 := abs_add_three (sz * val q - val sh * (Real.cos ρ - 1)) (val sh + val sl - S)
    ((val sh - S) * (Real.cos ρ - 1))
  have u4 := abs_add_three ((val ch + val cl - C) * val r) ((val ch - C) * val v)
    (C * (val r + val v - Real.sin ρ))
  clear e
  linarith only [key, u3, u4, t1, t2, t3, t4, c1', tS, hsS, hS0, ha]

/-- A row with `sin a = 0`: `c0 = c`, and only the last sum rounds. -/
private theorem shn0_zero {sh sl ch cl r v z q : Binary64} (h0 : val sh = 0 ∧ val sl = 0 ∧ |val ch| = 1 ∧ val cl = 0)
    (fs : Fin64 sh) (fsl : Fin64 sl) (fc : Fin64 ch) (fcl : Fin64 cl) (fr : Fin64 r) (fv : Fin64 v)
    (fz : Fin64 z) (fq : Fin64 q) (br : |val r| ≤ 1) (bv : |val v| ≤ 1) :
    Fin64 (shn0Row sh sl ch cl r v z q) ∧
      val (shn0Row sh sl ch cl r v z q) = Model.roundAt fmt (val ch * (val r + val v)) := by
  obtain ⟨a0, a1, a2, a3⟩ := h0
  have gz := onGrid_zero
  have le1 : ∀ {x : ℝ}, |x| ≤ 1 → |x| ≤ 2 ^ (1023 : ℤ) := fun h => fin_le (h.trans (by norm_num))
  have gc : ∀ {x : Binary64}, Fin64 x → OnGrid (val ch * val x) := fun {x} fx => by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 a2 with hv | hv
    · rw [hv, one_mul]; exact onGrid_val fx
    · rw [hv, neg_one_mul]; exact onGrid_neg (onGrid_val fx)
  obtain ⟨f0, n, vn, hn, hδ⟩ := shnC0_spec fc a2.le
  have hn' : (n : ℝ) = val ch := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 a2 with hv | hv <;> rw [hv] at hδ ⊢ <;>
      rcases hn with h | h | h <;> rw [h] at hδ ⊢ <;> first | (norm_num; done) | exact absurd hδ (by norm_num)
  rw [hn'] at vn
  unfold shn0Row shn0Lo
  have bc : ∀ {x : Binary64}, |val x| ≤ 1 → |val ch * val x| ≤ 1 := fun h => by
    rw [abs_mul, a2, one_mul]; exact h
  have fp : Fin64 (shnC0 ch * r) := mul_fin f0 fr (le1 (by rw [vn]; exact bc br))
  have vp : val (shnC0 ch * r) = val ch * val r := by rw [mul_exact fp (by rw [vn]; exact gc fr), vn]
  generalize shnC0 ch * r = p at *
  have fh : Fin64 (sh + p) := add_fin fs fp (le1 (by rw [a0, zero_add, vp]; exact bc br))
  have vh : val (sh + p) = val ch * val r := by
    rw [add_exact fh (by rw [a0, zero_add]; exact onGrid_val fp), a0, zero_add, vp]
  generalize sh + p = hh at *
  have f2 : Fin64 (sh - hh) := sub_fin fs fh (le1 (by rw [a0, zero_sub, abs_neg, vh]; exact bc br))
  have v2 : val (sh - hh) = -val hh := by
    rw [sub_exact f2 (by rw [a0, zero_sub]; exact onGrid_neg (onGrid_val fh)), a0, zero_sub]
  have e3 : val (sh - hh) + val p = 0 := by rw [v2, vh, vp]; ring
  have f3 : Fin64 (sh - hh + p) := add_fin f2 fp (le1 (by rw [e3]; norm_num))
  have v3 : val (sh - hh + p) = 0 := by rw [add_exact f3 (by rw [e3]; exact gz), e3]
  have f4 : Fin64 (sl + (sh - hh + p)) := add_fin fsl f3 (le1 (by rw [a1, v3]; norm_num))
  have v4 : val (sl + (sh - hh + p)) = 0 := by rw [add_exact f4 (by rw [a1, v3, add_zero]; exact gz), a1, v3, add_zero]
  have f5 : Fin64 (ch - shnC0 ch) := sub_fin fc f0 (le1 (by rw [vn, sub_self]; norm_num))
  have v5 : val (ch - shnC0 ch) = 0 := by rw [sub_exact f5 (by rw [vn, sub_self]; exact gz), vn, sub_self]
  have f6 : Fin64 (ch - shnC0 ch + cl) := add_fin f5 fcl (le1 (by rw [v5, a3]; norm_num))
  have v6 : val (ch - shnC0 ch + cl) = 0 := by rw [add_exact f6 (by rw [v5, a3, add_zero]; exact gz), v5, a3, add_zero]
  have f7 : Fin64 ((ch - shnC0 ch + cl) * r) := mul_fin f6 fr (le1 (by rw [v6, zero_mul]; norm_num))
  have v7 : val ((ch - shnC0 ch + cl) * r) = 0 := by rw [mul_exact f7 (by rw [v6, zero_mul]; exact gz), v6, zero_mul]
  have f8 : Fin64 ((ch - shnC0 ch + cl) * r + (sl + (sh - hh + p))) :=
    add_fin f7 f4 (le1 (by rw [v7, v4]; norm_num))
  have v8 : val ((ch - shnC0 ch + cl) * r + (sl + (sh - hh + p))) = 0 := by
    rw [add_exact f8 (by rw [v7, v4, add_zero]; exact gz), v7, v4, add_zero]
  have f9 : Fin64 (sh * z) := mul_fin fs fz (le1 (by rw [a0, zero_mul]; norm_num))
  have v9 : val (sh * z) = 0 := by rw [mul_exact f9 (by rw [a0, zero_mul]; exact gz), a0, zero_mul]
  have f10 : Fin64 (sh * z * q) := mul_fin f9 fq (le1 (by rw [v9, zero_mul]; norm_num))
  have v10 : val (sh * z * q) = 0 := by rw [mul_exact f10 (by rw [v9, zero_mul]; exact gz), v9, zero_mul]
  have f11 : Fin64 (ch * v) := mul_fin fc fv (le1 (bc bv))
  have v11 := mul_exact f11 (gc fv)
  have f12 : Fin64 (ch * v + sh * z * q) := add_fin f11 f10 (le1 (by rw [v10, add_zero, v11]; exact bc bv))
  have v12 : val (ch * v + sh * z * q) = val ch * val v := by
    rw [add_exact f12 (by rw [v10, add_zero]; exact onGrid_val f11), v10, add_zero, v11]
  generalize (ch - shnC0 ch + cl) * r + (sl + (sh - hh + p)) = B at *
  generalize ch * v + sh * z * q = A at *
  have f13 : Fin64 (A + B) := add_fin f12 f8 (le1 (by rw [v8, add_zero, v12]; exact bc bv))
  have v13 : val (A + B) = val ch * val v := by
    rw [add_exact f13 (by rw [v8, add_zero]; exact onGrid_val f12), v8, add_zero, v12]
  have e14 : val hh + val (A + B) = val ch * (val r + val v) := by rw [vh, v13]; ring
  have f14 : Fin64 (hh + (A + B)) := add_fin fh f13 (fin_le (by
    rw [e14, abs_mul, a2, one_mul]; have := abs_add_le (val r) (val v); linarith only [this, br, bv]))
  exact ⟨f14, by rw [add_val f14, e14]⟩

/-- **A row**: `y = RN(t)` for a `t` near `Y = S·cos ρ + C·sin ρ`, relatively. -/
theorem shn0Row_spec {sh sl ch cl r v z q : Binary64} {S C ρ k : ℝ} (h : ShRow sh sl ch cl S C)
    (h1 : S * S + C * C = 1) (hρ : |ρ| ≤ 12273 / 1000000) (hp : Shn0OK r v ρ k) (hq : ShnQOK z q ρ)
    (hY : 1 / 2 ^ 61 ≤ |S * Real.cos ρ + C * Real.sin ρ|)
    (hYρ : 99 / 100 * |ρ| ≤ |S * Real.cos ρ + C * Real.sin ρ|)
    (hYS : |S| ≤ 2011 / 1000 * |S * Real.cos ρ + C * Real.sin ρ|)
    (hYk : |k| ≤ 2 ^ 78 * |S * Real.cos ρ + C * Real.sin ρ|) (hk : |k| ≤ 83445) :
    Fin64 (shn0Row sh sl ch cl r v z q) ∧ ∃ t : ℝ, val (shn0Row sh sl ch cl r v z q) = Model.roundAt fmt t ∧
      |t - (S * Real.cos ρ + C * Real.sin ρ)| ≤ 48 / 10 ^ 18 * |S * Real.cos ρ + C * Real.sin ρ| := by
  have hS0 := abs_nonneg S
  rcases h.pS with h0 | h0
  · obtain ⟨hS, hC⟩ := h.zero h1 h0
    obtain ⟨fr, fv, br, bv, er⟩ := hp
    obtain ⟨fy, hv⟩ := shn0_zero h0 h.f0 h.f1 h.f2 h.f3 fr fv hq.fz hq.fq (by linarith only [br, hρ])
      (by linarith only [bv, hρ])
    refine ⟨fy, _, hv, ?_⟩
    rw [show val ch * (val r + val v) - (S * Real.cos ρ + C * Real.sin ρ) =
      val ch * (val r + val v - Real.sin ρ) by rw [hS, hC]; ring, abs_mul, h0.2.2.1, one_mul]
    linarith only [er, hY, hYρ, hYk]
  · obtain ⟨fy, n, t, hn, hδ, hv, ht⟩ := shn0_err h h0 hρ hp hq
    refine ⟨fy, t, hv, ht.trans ?_⟩
    have hl := h.large h0 hρ
    generalize |S * Real.cos ρ + C * Real.sin ρ| = Y at *
    have tC := h.tCa
    have hcl := h.bcl
    have hCc : |val ch - C| ≤ 1 / 2 ^ 53 := by
      have a := abs_sub (val ch + val cl - C) (val cl)
      rw [show val ch + val cl - C - val cl = val ch - C by ring] at a
      linarith only [a, hcl, tC]
    by_cases hS4 : |S| ≤ 1 / 4
    · -- `c0 = ±1`, and `1 - |C| ≤ S²`
      have hSS : S * S ≤ 1 / 4 * |S| := by
        rw [← abs_mul_abs_self S]; exact mul_le_mul_of_nonneg_right hS4 hS0
      have hd : |val ch - n| ≤ 1 / 4 * |S| + 1 / 2 ^ 53 := by
        obtain ⟨g1, g2⟩ := abs_le.1 hCc
        obtain ⟨g3, g4⟩ := abs_le.1 hδ
        obtain ⟨g5, g6⟩ := abs_le.1 h.bC
        rcases le_total 0 C with hC | hC
        · have hC1 : C * C ≤ C := mul_le_of_le_one_left hC g6
          have hn1 : (n : ℝ) = 1 := by
            rcases hn with h | h | h <;> rw [h] at g3 g4 ⊢ <;> push_cast at g3 g4
            · exfalso; linarith only [g4, g1, hC]
            · exfalso; linarith only [g4, g1, hC1, h1, hSS, hS4]
            · norm_num
          rw [hn1, abs_le]
          constructor <;> linarith only [g1, g2, hC1, h1, hSS, g6, hS0]
        · have hC1 : C * C ≤ -C := by
            have := mul_le_of_le_one_left (neg_nonneg.2 hC) (show -C ≤ 1 by linarith only [g5])
            linarith only [this]
          have hn1 : (n : ℝ) = -1 := by
            rcases hn with h | h | h <;> rw [h] at g3 g4 ⊢ <;> push_cast at g3 g4
            · norm_num
            · exfalso; linarith only [g3, g2, hC1, h1, hSS, hS4]
            · exfalso; linarith only [g3, g2, hC]
          rw [hn1, abs_le]
          constructor <;> linarith only [g1, g2, hC1, h1, hSS, g5, hS0]
      linarith only [hd, hCc, tC, hρ, hk, hYS, hl]
    · rw [not_le] at hS4
      linarith only [hδ, hCc, tC, hρ, hk, hYS, hS4]

/-- The row of `sin`, on a reduction. -/
theorem shn0Ker_near {T : D1Tab} (hT : ShTab T) {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ}
    (h : ShInN i kf rh K k ρ) (hY : 1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + ρ)|) :
    Fin64 (shn0Ker T.ws i kf rh) ∧ ∃ t : ℝ, val (shn0Ker T.ws i kf rh) = Model.roundAt fmt t ∧
      |t - Real.sin (K * Real.pi / 128 + ρ)| ≤ 48 / 10 ^ 18 * |Real.sin (K * Real.pi / 128 + ρ)| := by
  obtain ⟨g1, g2⟩ := sh_rel K h.hρ
  have g3 := h.rel.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one _)) (by positivity))
  rw [Real.sin_add] at hY g1 g2 g3 ⊢
  obtain ⟨hp, hq⟩ := shn0P_ok h
  exact shn0Row_spec (sh_row hT h.idx) (by
    have := Real.sin_sq_add_cos_sq (K * Real.pi / 128); rw [sq, sq] at this; exact this) h.bρ hp hq
    hY g1 g2 g3 h.bk

/-- **The kernel is faithful.** -/
theorem shn0Ker_ok {T : D1Tab} (hT : ShTab T) : ShnKerOK (shn0Ker T.ws) 0 := fun {i kf rh K k ρ} h hY => by
  obtain ⟨f, t, hv, e⟩ := shn0Ker_near hT h hY
  refine ⟨f, ?_⟩
  rw [zpow_zero, one_mul, hv]
  refine faithful (e.trans (le_trans ?_ (half_ulp64 _)))
  have := abs_nonneg (Real.sin (K * Real.pi / 128 + ρ))
  linarith only [this]

end Mathri.Sin
