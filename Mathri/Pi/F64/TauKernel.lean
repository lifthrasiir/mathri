/-
The kernel of the binary64 `tanpi`, shared by `cr`, `p0` and `in`: with the row `S + S' ≈ sin a`,
`C + C' ≈ cos a` of the `sin` family's table, `a = Kπ/128`, and `τ = tan(πt)`, `|t| ≤ 1/256`,

    tan(a + πt) = (S + C·τ)/(C - S·τ),

one polynomial and one division:

    rh = t·π;  rl = fma(t, π', fma(t, π, -rh));  s = t·t;  w = rh·s
    ra = fma(w, fma(s, E1, E0), rh)                        τ, to 2^-42
    sA = fma(C, ra, S);  cA = fma(-S, ra, C)
    inv = 1/cA;  q0 = sA·inv
    tl = fma(w, E0 + s·(E1 + s·(E2 + s·E3)), rl)            rh + tl: τ
    (sh, sl) = S + S' + (C + C')·(rh + tl);  (ch, cl) = C + C' - (S + S')·(rh + tl)
    rr = fma(-q0, ch, sh) + fma(-q0, cl, sl)

`tan(πx)` is `q0 + rr·inv` within `47·2^-69`, relatively (`tauKer_spec`), and one `fma` rounds it.
-/
module

public import Mathri.Pi.F64.Rows
public import Mathri.Pi.F64.FastDD
public import Mathri.Pi.F64.TauReal
public import Mathri.Pi.F64.TauSide
public import Mathri.Pi.F64.TauQuot
public import Mathri.Tan.F64.TableRot
public import Mathri.F64.Near
public import Mathri.IR
import Mathri.Pi.F64.RowReal
import Mathri.Sin.F64.Kernel
import Mathri.Sin.F64.CR.Quick

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.Real Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

def wtE0 : Nat := 0x400a51a6625307d3
def wtE1 : Nat := 0x4029f9cb402bc46c
def wtE2 : Nat := 0x4049f1372b92e91d
def wtE3 : Nat := 0x4069f04c5a0bb621
def wtOne : Nat := 0x3ff0000000000000

def tE0 : ℚ := 7408124450506707 / 2 ^ 51
def tE1 : ℚ := 1827881442013467 / 2 ^ 47
def tE2 : ℚ := 7302093674309917 / 2 ^ 47
def tE3 : ℚ := 7301085136664097 / 2 ^ 45

/-- The polynomial of `s = t²`. -/
def tauPoly (s : Binary64) : Binary64 :=
  ExecFloat.Binary.fma s (ExecFloat.Binary.fma s (ExecFloat.Binary.fma s (d64 wtE3) (d64 wtE2)) (d64 wtE1)) (d64 wtE0)

/-- Its first two terms. -/
def tauLow (s : Binary64) : Binary64 := ExecFloat.Binary.fma s (d64 wtE1) (d64 wtE0)

/-- A side: `(a0 + a1) + (b0 + b1)·(rh + tl)` in two parts. -/
def tauSide (a0 a1 b0 b1 rh tl : Binary64) : Binary64 × Binary64 :=
  let u := b0 * rh
  let u' := ExecFloat.Binary.fma b0 rh (-u)
  let h := a0 + u
  let h' := (a0 - h) + u
  (h, ExecFloat.Binary.fma b0 tl ((h' + a1) + ExecFloat.Binary.fma b1 rh u'))

/-- The quotient of a row: `(q0, rr, inv)`. -/
def tauQ (s0 s1 c0 c1 t : Binary64) : Binary64 × Binary64 × Binary64 :=
  let rh := ppRH128 t
  let rl := ppRL128 t
  let s := t * t
  let w := rh * s
  let ra := ExecFloat.Binary.fma w (tauLow s) rh
  let sA := ExecFloat.Binary.fma c0 ra s0
  let cA := ExecFloat.Binary.fma (-s0) ra c0
  let inv := d64 wtOne / cA
  let q0 := sA * inv
  let tl := ExecFloat.Binary.fma w (tauPoly s) rl
  let n := tauSide s0 s1 c0 c1 rh tl
  let d := tauSide c0 c1 (-s0) (-s1) rh tl
  (q0, ExecFloat.Binary.fma (-q0) d.1 n.1 + ExecFloat.Binary.fma (-q0) d.2 n.2, inv)

/-- The kernel at the table's row `i mod 256`. -/
def tauKer (ws : List (BitVec 64)) (i : BitVec 32) (t : Binary64) : Binary64 × Binary64 × Binary64 :=
  tauQ (rowW ws i 0#32) (rowW ws i 1#32) (rowW ws i 2#32) (rowW ws i 3#32) t

/-- The row of the table, the cosine as good as the sine. -/
theorem tau_row {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {i : BitVec 32} {K : ℤ} (hi : (i.toNat : ℤ) % 256 = K % 256) :
    (Fin64 (rowW T.ws i 0#32) ∧ Fin64 (rowW T.ws i 1#32) ∧ Fin64 (rowW T.ws i 2#32) ∧ Fin64 (rowW T.ws i 3#32)) ∧
      SinOK (val (rowW T.ws i 0#32)) (val (rowW T.ws i 1#32)) (Real.sin (K * Real.pi / 128)) ∧
      SinOK (val (rowW T.ws i 2#32)) (val (rowW T.ws i 3#32)) (Real.cos (K * Real.pi / 128)) ∧
      |val (rowW T.ws i 0#32) + val (rowW T.ws i 1#32) - Real.sin (K * Real.pi / 128)| ≤
        1 / 2 ^ 100 * |Real.sin (K * Real.pi / 128)| ∧
      |val (rowW T.ws i 2#32) + val (rowW T.ws i 3#32) - Real.cos (K * Real.pi / 128)| ≤
        1 / 2 ^ 100 * |Real.cos (K * Real.pi / 128)| := by
  obtain ⟨sh, sl, ch, cl, ⟨w0, w1, w2, w3⟩, hf, hS, -, tS, -⟩ := qk_row hok hcr hi
  obtain ⟨sh', sl', _, _, ⟨u0, u1, -, -⟩, -, hS', -, tS', -⟩ :=
    qk_row hok hcr (Mathri.Cos.idx_add64 hi)
  obtain ⟨r0, r1, -, -⟩ := tabRot_get hw i
  rw [r0, w2] at u0; rw [r1, w3] at u1
  have e : Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128) = Real.cos (K * Real.pi / 128) := by
    rw [← Real.sin_add_pi_div_two]; congr 1; push_cast; ring
  rw [e, ← u0, ← u1] at hS' tS'
  unfold rowW
  rw [BitVec.add_zero, w0, w1, w2, w3]
  exact ⟨hf, hS, hS', tS, tS'⟩

private theorem tau_one : Fin64 (d64 wtOne) ∧ val (d64 wtOne) = 1 := by
  have := of_decodes (w := wtOne) (q := 1) (by decide +kernel)
  push_cast at this; exact this

/-- **The polynomial**, near `π²·tauP(π²t²)`. -/
theorem tauPoly_spec {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 256) :
    Fin64 (tauPoly (t * t)) ∧ |val (tauPoly (t * t)) -
      Real.pi ^ 2 * tauP ((val t * Real.pi) * (val t * Real.pi))| ≤ 45 / 10 * (1 / 9007199254740992) ∧
      |val (tauPoly (t * t))| ≤ 4 := by
  have hX0 := mul_self_nonneg (val t)
  have hX1 : |val t * val t| ≤ 1 / 65536 := by
    rw [abs_mul]; exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ns : Near (t * t) (val t * val t) (1 / 2 ^ 69) :=
    Near.mul (1 / 256) (1 / 256) (-15) ⟨ft, (by simp : |val t - val t| ≤ 0)⟩ ⟨ft, (by simp : |val t - val t| ≤ 0)⟩ ht ht
      (by norm_num) (by norm_num) (by norm_num)
  have E0 := Near.of_val (of_decodes (w := wtE0) (q := tE0) (by decide +kernel))
  have E1 := Near.of_val (of_decodes (w := wtE1) (q := tE1) (by decide +kernel))
  have E2 := Near.of_val (of_decodes (w := wtE2) (q := tE2) (by decide +kernel))
  have E3 := Near.of_val (of_decodes (w := wtE3) (q := tE3) (by decide +kernel))
  have b0 : |(tE0 : ℝ)| ≤ 33 / 10 := by unfold tE0; push_cast; norm_num [abs_le]
  have b1 : |(tE1 : ℝ)| ≤ 13 := by unfold tE1; push_cast; norm_num [abs_le]
  have b2 : |(tE2 : ℝ)| ≤ 52 := by unfold tE2; push_cast; norm_num [abs_le]
  have b3 : |(tE3 : ℝ)| ≤ 208 := by unfold tE3; push_cast; norm_num [abs_le]
  have sum : ∀ {a b c A B C : ℝ}, |a| ≤ A → |b| ≤ B → |c| ≤ C → |a * b + c| ≤ A * B + C :=
    fun h1 h2 h3 => (abs_add_le _ _).trans (add_le_add (pm h1 h2) h3)
  have m1 := (sum hX1 b3 b2).trans (by norm_num : _ ≤ (521 / 10 : ℝ))
  have n1 := Near.fmaN false (1 / 65536) 208 (521 / 10) (-8) 6 ns E3 E2 hX1 b3 m1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (e := 1 / 2 ^ 47) (by norm_num)
  have m2 := (sum hX1 m1 b1).trans (by norm_num : _ ≤ (131 / 10 : ℝ))
  have n2 := Near.fmaN false (1 / 65536) (521 / 10) (131 / 10) (-10) 4 ns n1 E1 hX1 m1 m2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (e := 2 / 2 ^ 50) (by norm_num)
  have m3 := (sum hX1 m2 b0).trans (by norm_num : _ ≤ (331 / 100 : ℝ))
  have n3 := Near.fmaN false (1 / 65536) (131 / 10) (331 / 100) (-12) 2 ns n2 E0 hX1 m2 m3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (e := 21 / 10 / 2 ^ 53) (by norm_num)
  have c0 := coef_near (c := tE0) (q := 1 / 3) (e := 1 / 2 ^ 53) 2 (by decide +kernel) (by decide +kernel)
  have c1 := coef_near (c := tE1) (q := 2 / 15) (e := 6 / 2 ^ 53) 4 (by decide +kernel) (by decide +kernel)
  have c2 := coef_near (c := tE2) (q := 17 / 315) (e := 18 / 2 ^ 53) 6 (by decide +kernel) (by decide +kernel)
  have c3 := coef_near (c := tE3) (q := 62 / 2835) (e := 4 / 2 ^ 53) 8 (by decide +kernel) (by decide +kernel)
  push_cast at c0 c1 c2 c3
  have hv : |val (tauPoly (t * t)) - (val t * val t * (val t * val t * (val t * val t * tE3 + tE2) + tE1) + tE0)| ≤
      21 / 10 / 2 ^ 53 := n3.2
  refine ⟨n3.1, ?_, ?_⟩
  · have h1 : ∀ {z : ℝ}, |z| ≤ 1 → |val t * val t * z| ≤ 1 / 65536 := fun hz => by
      have := pm hX1 hz; linarith only [this]
    have k3 := pm hX1 c3
    have k2 := pm hX1 ((abs_add_le _ _).trans (add_le_add k3 c2))
    have k1 := pm hX1 ((abs_add_le _ _).trans (add_le_add k2 c1))
    have k0 := (abs_add_le _ _).trans (add_le_add k1 c0)
    rw [show val (tauPoly (t * t)) - Real.pi ^ 2 * tauP ((val t * Real.pi) * (val t * Real.pi)) =
      (val (tauPoly (t * t)) - (val t * val t * (val t * val t * (val t * val t * tE3 + tE2) + tE1) + tE0)) +
      (val t * val t * (val t * val t * (val t * val t * (tE3 - Real.pi ^ 8 * (62 / 2835)) +
        (tE2 - Real.pi ^ 6 * (17 / 315))) + (tE1 - Real.pi ^ 4 * (2 / 15))) + (tE0 - Real.pi ^ 2 * (1 / 3))) by
      unfold tauP; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hv, k0]
  · have := abs_le_of_sub hv; linarith only [this, m3]

/-- The first two terms. -/
theorem tauLow_spec {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 256) :
    Fin64 (tauLow (t * t)) ∧ |val (tauLow (t * t)) -
      Real.pi ^ 2 * (1 / 3 + (val t * Real.pi) * (val t * Real.pi) * (2 / 15))| ≤ 1 / 10 ^ 14 ∧
      |val (tauLow (t * t))| ≤ 4 := by
  have hX1 : |val t * val t| ≤ 1 / 65536 := by
    rw [abs_mul]; exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ns : Near (t * t) (val t * val t) (1 / 2 ^ 69) :=
    Near.mul (1 / 256) (1 / 256) (-15) ⟨ft, (by simp : |val t - val t| ≤ 0)⟩ ⟨ft, (by simp : |val t - val t| ≤ 0)⟩ ht ht
      (by norm_num) (by norm_num) (by norm_num)
  have E0 := Near.of_val (of_decodes (w := wtE0) (q := tE0) (by decide +kernel))
  have E1 := Near.of_val (of_decodes (w := wtE1) (q := tE1) (by decide +kernel))
  have b0 : |(tE0 : ℝ)| ≤ 33 / 10 := by unfold tE0; push_cast; norm_num [abs_le]
  have b1 : |(tE1 : ℝ)| ≤ 13 := by unfold tE1; push_cast; norm_num [abs_le]
  have m1 : |val t * val t * tE1 + tE0| ≤ 331 / 100 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hX1 b1; linarith only [this, b0]
  have n1 := Near.fmaN false (1 / 65536) 13 (331 / 100) (-12) 2 ns E1 E0 hX1 b1 m1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (e := 3 / 2 ^ 53) (by norm_num)
  have c0 := coef_near (c := tE0) (q := 1 / 3) (e := 1 / 2 ^ 53) 2 (by decide +kernel) (by decide +kernel)
  have c1 := coef_near (c := tE1) (q := 2 / 15) (e := 6 / 2 ^ 53) 4 (by decide +kernel) (by decide +kernel)
  push_cast at c0 c1
  have hv : |val (tauLow (t * t)) - (val t * val t * tE1 + tE0)| ≤ 3 / 2 ^ 53 := n1.2
  refine ⟨n1.1, ?_, ?_⟩
  · have k0 := (abs_add_le _ _).trans (add_le_add (pm hX1 c1) c0)
    rw [show val (tauLow (t * t)) - Real.pi ^ 2 * (1 / 3 + (val t * Real.pi) * (val t * Real.pi) * (2 / 15)) =
      (val (tauLow (t * t)) - (val t * val t * tE1 + tE0)) +
      (val t * val t * (tE1 - Real.pi ^ 4 * (2 / 15)) + (tE0 - Real.pi ^ 2 * (1 / 3))) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hv, k0]
  · have := abs_le_of_sub hv; linarith only [this, m1]

/-- What a side is given and gives: the exact steps, and `tauSide_real`'s hypotheses. -/
private theorem tauSide_spec {a0 a1 b0 b1 rh tl : Binary64} {A B T R Y : ℝ} (fa0 : Fin64 a0) (fa1 : Fin64 a1)
    (fb0 : Fin64 b0) (fb1 : Fin64 b1) (frh : Fin64 rh) (ftl : Fin64 tl)
    (hA : SinOK (val a0) (val a1) A) (hB : SinOK (val b0) (val b1) B)
    (tA : |val a0 + val a1 - A| ≤ 1 / 2 ^ 100 * |A|) (tB : |val b0 + val b1 - B| ≤ 1 / 2 ^ 100 * |B|)
    (hB1 : |B| ≤ 1) (hR0 : 0 ≤ R) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1507 / 10000000)
    (hh : |val rh| ≤ 1 / 80) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (brh : |val rh| ≤ (1 + 1 / 2 ^ 50) * R + 1 / 2 ^ 134)
    (dt : |val tl - (T - val rh)| ≤ 1 / 9007199254740992 * (25 / 10 * (R * Y)) + 1 / 2 ^ 101 * R + 1 / 2 ^ 134)
    (bt : |val tl| ≤ 3346 / 10000 * (R * Y) + 1 / 2 ^ 52 * R + 1 / 2 ^ 134) (btl : |val tl| ≤ 1)
    (bT : |T - val rh| ≤ 3345 / 10000 * (R * Y) + 1 / 2 ^ 52 * R + 1 / 2 ^ 134) :
    Fin64 (tauSide a0 a1 b0 b1 rh tl).1 ∧ Fin64 (tauSide a0 a1 b0 b1 rh tl).2 ∧
      |val (tauSide a0 a1 b0 b1 rh tl).1 + val (tauSide a0 a1 b0 b1 rh tl).2 - (A + B * T)| ≤
        1 / 9007199254740992 * (36 / 10 * (|B| * R * Y)) + 1 / 2 ^ 97 * (|A| + R) + 1 / 2 ^ 132 ∧
      |val (tauSide a0 a1 b0 b1 rh tl).2| ≤
        3347 / 10000 * (|B| * R * Y) + 1 / 2 ^ 50 * (|A| + R) + 1 / 2 ^ 132 := by
  obtain ⟨ba0, hA1, ha0, -⟩ := hA
  obtain ⟨bb0, hB1', hb0, -⟩ := hB
  have ba1 : |val a1| ≤ 1 := by linarith only [hA1, ba0]
  have bb1 : |val b1| ≤ 1 := by linarith only [hB1', bb0]
  have br : |val rh| ≤ 1 := hh.trans (by norm_num)
  dsimp only [tauSide]
  obtain ⟨fu, eu, bu⟩ := rn_mul fb0 frh bb0 br (by norm_num)
  have fnu : Fin64 (-(b0 * rh)) := neg_fin fu
  have bnu : |val (-(b0 * rh))| ≤ 2 * (1 * 1) + 1 := by rw [val_neg fu, abs_neg]; exact bu
  obtain ⟨fu', -, bu'⟩ := rn_fma fb0 frh fnu bb0 br bnu (by norm_num)
  obtain ⟨fh, eh, bh⟩ := rn_add fa0 fu ba0 bu (by norm_num)
  obtain ⟨fk, -, bk⟩ := rn_sub fa0 fh ba0 bh (by norm_num)
  obtain ⟨fh', -, bh'⟩ := rn_add fk fu bk bu (by norm_num)
  have hsmall : |val (b0 * rh)| < 1 / 64 := by
    have h1 := pm bb0 hh
    have := abs_le_of_sub (weaken_η eu)
    linarith only [h1, this]
  obtain ⟨hpe, hse⟩ := d1_eft fa0 fb0 frh fu fu' fh fk fh' (hb0.imp id fun h => le_trans (by norm_num) h)
    hrh0 ha0 hsmall
  obtain ⟨g1, e1, b1'⟩ := rn_add fh' fa1 bh' ba1 (by norm_num)
  obtain ⟨g2, e2, b2'⟩ := rn_fma fb1 frh fu' bb1 br bu' (by norm_num)
  obtain ⟨gm, em, bm⟩ := rn_add g1 g2 b1' b2' (by norm_num)
  obtain ⟨gl, el, -⟩ := rn_fma fb0 ftl gm bb0 btl bm (by norm_num)
  exact ⟨fh, gl, tauSide_real hA1 hB1' tA tB hB1 hR0 hY0 hY1 brh dt bt bT (weaken_η eu) hpe
    (weaken_η eh) hse (weaken_η e1) (weaken_η e2) (weaken_η em) (weaken_η el)⟩

private theorem big_le {v : ℝ} (h : |v| ≤ 2 ^ 70) : |v| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- One `fma` of the remainder. -/
private theorem tau_fma {q0 a b : Binary64} (fq : Fin64 q0) (bq : |val q0| ≤ 2 ^ 62) (fa : Fin64 a)
    (fb : Fin64 b) (ha : |val a| ≤ 4) (hb : |val b| ≤ 4) :
    Fin64 (ExecFloat.Binary.fma (-q0) a b) ∧ |val (ExecFloat.Binary.fma (-q0) a b)| ≤ 2 ^ 66 ∧
      |val (ExecFloat.Binary.fma (-q0) a b) - (val b - val q0 * val a)| ≤
        1 / 9007199254740992 * |val b - val q0 * val a| + 1 / 2 ^ 200 := by
  have k : |val b - val q0 * val a| ≤ 2 ^ 65 := by
    have := pm bq ha
    refine (abs_sub _ _).trans ?_; linarith only [this, hb]
  have e : val (-q0) * val a + val b = val b - val q0 * val a := by rw [val_neg fq]; ring
  have f := fma_fin (neg_fin fq) fa fb (by rw [e]; exact big_le (k.trans (by norm_num)))
  have he : |val (ExecFloat.Binary.fma (-q0) a b) - (val b - val q0 * val a)| ≤
      1 / 9007199254740992 * |val b - val q0 * val a| + 1 / 2 ^ 200 := by
    rw [fma_val f, e]; exact weaken_η (roundAt_err _)
  refine ⟨f, ?_, he⟩
  have := abs_le_of_sub he; linarith only [this, k]

/-- From the sides on. -/
private theorem tau_core {S C R Y s c : ℝ} {sA cA n1 n2 d1 d2 : Binary64} (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1507 / 10000000)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hS1 : |S| ≤ 1) (hC1 : |C| ≤ 1) (hm : 1 / 2 ^ 62 ≤ |s| * |c|)
    (hW : |S| * |c| + |C| * |s| ≤ 304 / 100 * (|s| * |c|)) (hR : R * (|s| + |c|) ≤ 103 / 100 * (|s| * |c|))
    (h15 : |s| + |c| ≤ 152 / 100) (hs0 : 1 / 2 ^ 61 ≤ |s|) (hc0 : 1 / 2 ^ 61 ≤ |c|)
    (fsA : Fin64 sA) (fcA : Fin64 cA) (fn1 : Fin64 n1) (fn2 : Fin64 n2) (fd1 : Fin64 d1) (fd2 : Fin64 d2)
    (ha : |val sA - s| ≤ 197 / 10 ^ 15 * R + 1 / 2 ^ 50 * |S| + 1 / 2 ^ 133)
    (hb : |val cA - c| ≤ 197 / 10 ^ 15 * R + 1 / 2 ^ 50 * |C| + 1 / 2 ^ 133)
    (hs : |val n1 + val n2 - s| ≤ 1 / 9007199254740992 * (36 / 10 * (|C| * R * Y)) + 1 / 2 ^ 97 * (|S| + R) + 1 / 2 ^ 132)
    (hc : |val d1 + val d2 - c| ≤ 1 / 9007199254740992 * (36 / 10 * (|S| * R * Y)) + 1 / 2 ^ 97 * (|C| + R) + 1 / 2 ^ 132)
    (hsl : |val n2| ≤ 3347 / 10000 * (|C| * R * Y) + 1 / 2 ^ 50 * (|S| + R) + 1 / 2 ^ 132)
    (hcl : |val d2| ≤ 3347 / 10000 * (|S| * R * Y) + 1 / 2 ^ 50 * (|C| + R) + 1 / 2 ^ 132)
    {q0 rr inv : Binary64} (einv : inv = d64 wtOne / cA) (eq0 : q0 = sA * inv)
    (err' : rr = ExecFloat.Binary.fma (-q0) d1 n1 + ExecFloat.Binary.fma (-q0) d2 n2) :
    Fin64 q0 ∧ Fin64 rr ∧ Fin64 inv ∧ |val q0 + val rr * val inv - s / c| ≤ 47 / 2 ^ 69 * |s / c| ∧
      |val rr * val inv| ≤ 1 / 2 ^ 42 * |s / c| := by
  obtain ⟨f1, vone⟩ := tau_one
  have hcp : 0 < |c| := lt_of_lt_of_le (by norm_num) hc0
  -- finiteness of the rough quotient needs the bounds of `sA` and `cA` alone
  have fin0 : 1 / 2 * |c| ≤ |val cA| ∧ |val sA| ≤ 2 := by
    obtain ⟨h1, -, -, h2⟩ := tt_q0 (inv := 1 / val cA) (q0 := val sA * (1 / val cA)) hm hW hR h15 hs0 hc0 ha hb
      (fun _ => by rw [sub_self, abs_zero]; positivity) (fun _ => by rw [sub_self, abs_zero]; positivity)
    exact ⟨h1, h2⟩
  have hcAp : 0 < |val cA| := by linarith only [fin0.1, hcp]
  have hcA0 : val cA ≠ 0 := abs_pos.1 hcAp
  have bdiv : |1 / val cA| ≤ 2 ^ 62 := by
    rw [abs_div, abs_one, div_le_iff₀ hcAp]; linarith only [fin0.1, hc0]
  have fi : Fin64 inv := by
    rw [einv]; exact div_fin f1 fcA hcA0 (by rw [vone]; exact big_le (bdiv.trans (by norm_num)))
  have hi : |val inv - 1 / val cA| ≤ 1 / 9007199254740992 * |1 / val cA| + 1 / 2 ^ 200 := by
    rw [einv] at fi ⊢
    rw [div_val fcA fi, vone]; exact weaken_η (roundAt_err _)
  have bi : |val inv| ≤ 2 ^ 63 := by have := abs_le_of_sub hi; linarith only [this, bdiv]
  have bqi : |val sA * val inv| ≤ 2 ^ 64 := by have := pm fin0.2 bi; linarith only [this]
  have fq : Fin64 q0 := by rw [eq0]; exact mul_fin fsA fi (big_le (bqi.trans (by norm_num)))
  have hq : |val q0 - val sA * val inv| ≤ 1 / 9007199254740992 * |val sA * val inv| + 1 / 2 ^ 200 := by
    rw [eq0] at fq ⊢
    rw [mul_val fq]; exact weaken_η (roundAt_err _)
  obtain ⟨-, g1, g2, -⟩ := tt_q0 hm hW hR h15 hs0 hc0 ha hb (fun _ => hi) (fun _ => hq)
  have hs1 : |s| ≤ 152 / 100 := by linarith only [h15, hcp]
  have hc1 : |c| ≤ 152 / 100 := by linarith only [h15, abs_nonneg s]
  have bq : |val q0| ≤ 2 ^ 62 := by
    have k1 := abs_sub_abs_le_abs_sub (val q0 * c) s
    rw [abs_sub_comm, abs_mul] at k1
    have k2 := mul_le_mul_of_nonneg_left hc0 (abs_nonneg (val q0))
    linarith only [k1, k2, g1, hs1]
  have hRY : ∀ {Z : ℝ}, |Z| ≤ 1 → |Z| * R * Y ≤ 1 := fun hZ => by
    have a := mul_le_mul hZ hR1 hR0 (by norm_num)
    have := mul_le_mul a hY1 hY0 (by norm_num); linarith only [this]
  have bn2 : |val n2| ≤ 1 := by linarith only [hsl, hRY hC1, hS1, hR1]
  have bd2 : |val d2| ≤ 1 := by linarith only [hcl, hRY hS1, hC1, hR1]
  have part : ∀ {a b y e : ℝ}, |a + b - y| ≤ e → e ≤ 1 → |b| ≤ 1 → |y| ≤ 152 / 100 → |a| ≤ 4 := by
    intro a b y e h h0 h2 h3
    have k1 := abs_le_of_sub h
    have k2 : |a| ≤ |a + b| + |b| := by have := abs_sub (a + b) b; rwa [add_sub_cancel_right] at this
    linarith only [k1, k2, h0, h2, h3]
  have bn1 := part hs (by linarith only [hRY hC1, hS1, hR1]) bn2 hs1
  have bd1 := part hc (by linarith only [hRY hS1, hC1, hR1]) bd2 hc1
  obtain ⟨fe1, be1, ee1⟩ := tau_fma fq bq fd1 fn1 bd1 bn1
  obtain ⟨fe2, be2, ee2⟩ := tau_fma fq bq fd2 fn2 (bd2.trans (by norm_num)) (bn2.trans (by norm_num))
  have frr := add_fin fe1 fe2 (big_le ((abs_add_le _ _).trans (by linarith only [be1, be2])))
  have err := weaken_η (roundAt_err (val (ExecFloat.Binary.fma (-q0) d1 n1) +
    val (ExecFloat.Binary.fma (-q0) d2 n2)))
  rw [← add_val frr] at err
  rw [← err'] at frr err
  obtain ⟨M1, M2⟩ := tt_rem hY0 hY1 hR0 hS1 hC1 hm hW hR h15 hs hc hsl hcl g1 ee1 ee2 err
  obtain ⟨r1, r2⟩ := tt_main hcp g1 g2 M1 M2
  exact ⟨fq, frr, fi, r1, r2⟩

/-- **The kernel's error, relative**: `q0 + rr·inv` within `47·2^-69` of `tan X`. -/
theorem tauKer_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {i : BitVec 32} {K : ℤ} {t : Binary64} (hi : (i.toNat : ℤ) % 256 = K % 256) (ft : Fin64 t)
    (ht : |val t| ≤ 1 / 256) (hz : ∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ))
    (h0 : 1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + val t * Real.pi)|)
    (h1 : 1 / 2 ^ 61 ≤ |Real.cos (K * Real.pi / 128 + val t * Real.pi)|) :
    Fin64 (tauKer T.ws i t).1 ∧ Fin64 (tauKer T.ws i t).2.1 ∧ Fin64 (tauKer T.ws i t).2.2 ∧
      |val (tauKer T.ws i t).1 + val (tauKer T.ws i t).2.1 * val (tauKer T.ws i t).2.2 -
          Real.tan (K * Real.pi / 128 + val t * Real.pi)| ≤
        47 / 2 ^ 69 * |Real.tan (K * Real.pi / 128 + val t * Real.pi)| ∧
      |val (tauKer T.ws i t).2.1 * val (tauKer T.ws i t).2.2| ≤
        1 / 2 ^ 42 * |Real.tan (K * Real.pi / 128 + val t * Real.pi)| := by
  obtain ⟨⟨f0, f1, f2, f3⟩, hS, hC, tS, tC⟩ := tau_row hok hcr hw hi
  unfold tauKer
  generalize rowW T.ws i 0#32 = s0 at *
  generalize rowW T.ws i 1#32 = s1 at *
  generalize rowW T.ws i 2#32 = c0 at *
  generalize rowW T.ws i 3#32 = c1 at *
  obtain ⟨frh, frl, hh, -, hrh0, hred⟩ := ppDD128_specT ft ht hz
  have hrl := qp_rl ft ht frh
  change Fin64 (ppRH128 t) at frh
  change Fin64 (ppRL128 t) at frl
  change |val (ppRH128 t)| ≤ _ at hh
  change |val (ppRH128 t) + val (ppRL128 t) - _| ≤ _ at hred
  change val (ppRH128 t) = 0 ∨ _ at hrh0
  obtain ⟨fp, ep, bp⟩ := tauPoly_spec ft ht
  obtain ⟨fA, hA, bA⟩ := tauLow_spec ft ht
  have hS1 := Real.abs_sin_le_one (K * Real.pi / 128)
  have hC1 := Real.abs_cos_le_one (K * Real.pi / 128)
  have hr : |val t * Real.pi| ≤ Real.pi / 256 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right ht Real.pi_pos.le; linarith only [this]
  have hr1 : |val t * Real.pi| ≤ 12273 / 1000000 := by linarith only [hr, Real.pi_lt_d4]
  have hR0 := abs_nonneg (val t * Real.pi)
  have hY0 := mul_self_nonneg (val t * Real.pi)
  have hY1 : val t * Real.pi * (val t * Real.pi) ≤ 1507 / 10000000 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hr1 hr1 hR0 (by norm_num)).trans (by norm_num)
  obtain ⟨c1', c2', c3', c4', c5', c6', c7'⟩ := tt_cell K hr rfl rfl rfl rfl rfl h0 h1
  rw [← c7']
  dsimp only [tauQ]
  have bt : |val t| ≤ 1 := ht.trans (by norm_num)
  have brh1 : |val (ppRH128 t)| ≤ 1 := hh.trans (by norm_num)
  have brl1 : |val (ppRL128 t)| ≤ 1 := by linarith only [hrl, hh]
  obtain ⟨fs, es, bs⟩ := rn_mul ft ft bt bt (by norm_num)
  obtain ⟨fw, ew, bw⟩ := rn_mul frh fs brh1 bs (by norm_num)
  obtain ⟨fra, era, bra⟩ := rn_fma fw fA frh bw bA brh1 (by norm_num)
  obtain ⟨ftl, etl, -⟩ := rn_fma fw fp frl bw bp brl1 (by norm_num)
  obtain ⟨t1, t2, t3, t4, t5⟩ := tau_real rfl rfl rfl rfl hr1 hrl hred (weaken_η es) (weaken_η ew) ep
    (weaken_η etl) hA (weaken_η era)
  have brh : |val (ppRH128 t)| ≤ (1 + 1 / 2 ^ 50) * |val t * Real.pi| + 1 / 2 ^ 134 := by
    have k1 := abs_le_of_sub hred
    have k2 : |val (ppRH128 t)| ≤ |val (ppRH128 t) + val (ppRL128 t)| + |val (ppRL128 t)| := by
      have := abs_sub (val (ppRH128 t) + val (ppRL128 t)) (val (ppRL128 t)); rwa [add_sub_cancel_right] at this
    linarith only [k1, k2, hrl, hR0, abs_nonneg (val (ppRH128 t))]
  have btl : |val (ExecFloat.Binary.fma (ppRH128 t * (t * t)) (tauPoly (t * t)) (ppRL128 t))| ≤ 1 := by
    have := mul_le_mul hr1 hY1 hY0 (by norm_num)
    linarith only [t2, this, hr1]
  -- the turned row
  have hnS : SinOK (val (-s0)) (val (-s1)) (-Real.sin (K * Real.pi / 128)) := by
    obtain ⟨a1, a2, a3, a4⟩ := hS
    refine ⟨by rwa [val_neg f0, abs_neg], by rwa [val_neg f0, val_neg f1, abs_neg, abs_neg], ?_, ?_⟩
    · rw [val_neg f0, neg_eq_zero, abs_neg]; exact a3
    · rw [val_neg f0, val_neg f1, abs_neg, show -val s0 + -val s1 - -Real.sin (K * Real.pi / 128) =
        -(val s0 + val s1 - Real.sin (K * Real.pi / 128)) by ring, abs_neg]; exact a4
  have tnS : |val (-s0) + val (-s1) - -Real.sin (K * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |-Real.sin (K * Real.pi / 128)| := by
    rw [val_neg f0, val_neg f1, abs_neg (Real.sin _), show -val s0 + -val s1 - -Real.sin (K * Real.pi / 128) =
      -(val s0 + val s1 - Real.sin (K * Real.pi / 128)) by ring, abs_neg]; exact tS
  have hnS1 : |-Real.sin (K * Real.pi / 128)| ≤ 1 := by rwa [abs_neg]
  obtain ⟨fn1, fn2, n1, n2⟩ := tauSide_spec f0 f1 f2 f3 frh ftl hS hC tS tC hC1 hR0 hY0 hY1 hh hrh0 brh t1 t2 btl t3
  obtain ⟨fd1, fd2, d1, d2⟩ := tauSide_spec f2 f3 (neg_fin f0) (neg_fin f1) frh ftl hC hnS tC tnS hnS1 hR0 hY0 hY1
    hh hrh0 brh t1 t2 btl t3
  rw [abs_neg] at d1 d2
  -- the rough sides
  have hhi : ∀ {a b A : ℝ}, |b| ≤ 1 / 2 ^ 52 * |a| → |a + b - A| ≤ 1 / 2 ^ 100 * |A| → |a - A| ≤ 1 / 2 ^ 51 * |A| := by
    intro a b A hb h
    have k1 := abs_le_of_sub h
    have k2 : |a| ≤ |a + b| + |b| := by have := abs_sub (a + b) b; rwa [add_sub_cancel_right] at this
    rw [show a - A = (a + b - A) - b by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [h, k1, k2, hb, abs_nonneg a, abs_nonneg A]
  obtain ⟨fsA, esA, -⟩ := rn_fma f2 fra f0 hC.1 bra hS.1 (by norm_num)
  obtain ⟨fcA, ecA, -⟩ := rn_fma (neg_fin f0) fra f2 hnS.1 bra hC.1 (by norm_num)
  have a1 := tauApx_real (hhi hS.2.1 tS) (hhi hC.2.1 tC) hC1 hR0 t4 t5 (weaken_η esA)
  have a2 := tauApx_real (hhi hC.2.1 tC) (hhi hnS.2.1 tnS) hnS1 hR0 t4 t5 (weaken_η ecA)
  have eneg : Real.cos (K * Real.pi / 128) + -Real.sin (K * Real.pi / 128) * Real.tan (val t * Real.pi) =
      Real.cos (K * Real.pi / 128) - Real.sin (K * Real.pi / 128) * Real.tan (val t * Real.pi) := by ring
  rw [eneg] at a2 d1
  exact tau_core hY0 hY1 hR0 (hr1.trans (by norm_num)) hS1 hC1 c1' c2' c3' c4' c5' c6' fsA fcA fn1 fn2 fd1 fd2 a1 a2
    n1 d1 n2 d2 rfl rfl rfl

end Mathri.Pi
