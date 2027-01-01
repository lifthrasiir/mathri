/-
The kernel of the binary64 `tanpi` with FMA in any rounding mode: that of `Mathri.Pi.F64.TauKernel`, on the reduction
`Mathri.Pi.tauArg`. With the row `S + S' ≈ sin a`, `C + C' ≈ cos a` of the `sin` family's table, `a = Kπ/128`, and
`τ = tan(πr)`,

    tan(a + πr) = (S + C·τ)/(C - S·τ),

one polynomial and one division. `q + p` is within `107·2^-69` of `tan(πx)`, relatively (`tauM_spec`), and the quotient
of the rough sides within `2^-42` (`tauLowM_spec`). Nothing here relies on round-to-nearest: two-sums are off by
a rounding of their error.
-/
module

public import Mathri.Pi.F64.AnyMode.TauRed
public import Mathri.Pi.F64.TauKernel
public import Mathri.F64.ModeDiv
public import Mathri.Pi.F64.AnyMode.TauReal
public import Mathri.Pi.F64.AnyMode.TauSide
public import Mathri.Pi.F64.AnyMode.TauQuot
import all Mathri.Sin.F64.AnyMode.Kernel
import all Mathri.Pi.F64.TauKernel
import Mathri.F64.ModeDD
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.Real Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000


/-- `π²/3 + …`, the first two terms of the polynomial of `s`. -/
noncomputable def tauLowM (m : Mode) (s : Binary64) : Binary64 := ExecFloat.Binary.fma s (d64 wtE1) (d64 wtE0) m

/-- The polynomial of `s`. -/
noncomputable def tauPolyM (m : Mode) (s : Binary64) : Binary64 :=
  ExecFloat.Binary.fma s (ExecFloat.Binary.fma s (ExecFloat.Binary.fma s (d64 wtE3) (d64 wtE2) m) (d64 wtE1) m) (d64 wtE0) m

/-- `τ`, roughly. -/
noncomputable def tauRaM (m : Mode) (r0 rh : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul rh (ExecFloat.Binary.mul r0 r0 m) m) (tauLowM m (ExecFloat.Binary.mul r0 r0 m)) rh m

/-- The rough sides. -/
noncomputable def tauSCM (m : Mode) (s0 c0 ra : Binary64) : Binary64 × Binary64 :=
  (ExecFloat.Binary.fma c0 ra s0 m, ExecFloat.Binary.fma (-s0) ra c0 m)

/-- A side: `(a0 + a1) + (b0 + b1)·(rh + tl)` in two parts. -/
noncomputable def tauSideM (m : Mode) (a0 a1 b0 b1 rh tl : Binary64) : Binary64 × Binary64 :=
  let u := ExecFloat.Binary.mul b0 rh m
  let u' := ExecFloat.Binary.fma b0 rh (-u) m
  let h := ExecFloat.Binary.add a0 u m
  let h' := ExecFloat.Binary.add (ExecFloat.Binary.sub a0 h m) u m
  (h, ExecFloat.Binary.fma b0 tl (ExecFloat.Binary.add (ExecFloat.Binary.add h' a1 m) (ExecFloat.Binary.fma b1 rh u' m) m) m)

/-- The quotient of a row: `(q, p)`. -/
noncomputable def tauQM (m : Mode) (s0 s1 c0 c1 r0 rh rl : Binary64) : Binary64 × Binary64 :=
  let s := ExecFloat.Binary.mul r0 r0 m
  let w := ExecFloat.Binary.mul rh s m
  let sc := tauSCM m s0 c0 (tauRaM m r0 rh)
  let inv := ExecFloat.Binary.div (d64 wtOne) sc.2 m
  let q0 := ExecFloat.Binary.mul sc.1 inv m
  let tl := ExecFloat.Binary.fma w (tauPolyM m s) rl m
  let n := tauSideM m s0 s1 c0 c1 rh tl
  let d := tauSideM m c0 c1 (-s0) (-s1) rh tl
  (q0, ExecFloat.Binary.mul (ExecFloat.Binary.add (ExecFloat.Binary.fma (-q0) d.1 n.1 m) (ExecFloat.Binary.fma (-q0) d.2 n.2 m) m) inv m)

/-- **The polynomial in any mode**, near `π²·tauP(π²t²)`. -/
private theorem tauPolyM_spec (m : Mode) {s : Binary64} {t : ℝ} (fs : Fin64 s) (ht : |t| ≤ 1 / 255)
    (hs : |val s - t * t| ≤ 301 / 100 * (1 / 4503599627370496) * (t * t) + 1 / 2 ^ 199) :
    Fin64 (tauPolyM m s) ∧ |val (tauPolyM m s) -
      Real.pi ^ 2 * tauP ((t * Real.pi) * (t * Real.pi))| ≤ 6 * (1 / 4503599627370496) ∧
      |val (tauPolyM m s)| ≤ 4 ∧ Fin64 (tauLowM m s) ∧ |val (tauLowM m s) -
      Real.pi ^ 2 * (1 / 3 + (t * Real.pi) * (t * Real.pi) * (2 / 15))| ≤ 1 / 10 ^ 14 ∧
      |val (tauLowM m s)| ≤ 4 := by
  have hX0 := mul_self_nonneg t
  have hX1 : |t * t| ≤ 1 / 65025 := by
    rw [abs_mul]; exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hX1' : t * t ≤ 1 / 65025 := (le_abs_self _).trans hX1
  have ds : |val s - t * t| ≤ 1 / 2 ^ 66 := by
    have : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [hs, hX1', this]
  have bs : |val s| ≤ 1 / 65000 := by
    have := abs_le_of_sub ds; linarith only [this, hX1]
  have E0 := of_decodes (w := wtE0) (q := tE0) (by decide +kernel)
  have E1 := of_decodes (w := wtE1) (q := tE1) (by decide +kernel)
  have E2 := of_decodes (w := wtE2) (q := tE2) (by decide +kernel)
  have E3 := of_decodes (w := wtE3) (q := tE3) (by decide +kernel)
  have b0 : |(tE0 : ℝ)| ≤ 33 / 10 := by unfold tE0; push_cast; norm_num [abs_le]
  have b1 : |(tE1 : ℝ)| ≤ 13 := by unfold tE1; push_cast; norm_num [abs_le]
  have b2 : |(tE2 : ℝ)| ≤ 52 := by unfold tE2; push_cast; norm_num [abs_le]
  have b3 : |(tE3 : ℝ)| ≤ 208 := by unfold tE3; push_cast; norm_num [abs_le]
  have sum : ∀ {a b c A B C : ℝ}, |a| ≤ A → |b| ≤ B → |c| ≤ C → |a * b + c| ≤ A * B + C :=
    fun h1 h2 h3 => (abs_add_le _ _).trans (add_le_add (pm h1 h2) h3)
  -- one step: the value, its error against the exact Horner step, and its size
  have step : ∀ {a c : Binary64} {P Ca : ℝ} {A B C ea : ℝ}, Fin64 a → |val a - P| ≤ ea → |P| ≤ A → Fin64 c →
      val c = Ca → |Ca| ≤ C → 0 ≤ ea → ea ≤ 1 → A ≤ 2 ^ 10 → C ≤ 2 ^ 10 → 1 / 65025 * A + C ≤ B →
      Fin64 (ExecFloat.Binary.fma s a c m) ∧ |val (ExecFloat.Binary.fma s a c m) - (t * t * P + Ca)| ≤
        1 / 4503599627370496 * (1 / 65000 * (A + ea) + C) + 1 / 65000 * ea + 1 / 2 ^ 66 * A + 1 / 2 ^ 200 ∧
        |t * t * P + Ca| ≤ B := by
    intro a c P Ca A B C ea fa ha hP fc vc hC h0 h1 hA hC2 hB
    have ba : |val a| ≤ A + ea := by have := abs_le_of_sub ha; linarith only [this, hP]
    obtain ⟨f, e, -⟩ := rm_fma (C := C) m fs fa fc bs ba (by rw [vc]; exact hC) (by linarith only [hA, h1, hC2])
    have e := weakenM e
    rw [vc] at e
    refine ⟨f, ?_, (sum hX1 hP hC).trans hB⟩
    have k1 := sum bs ba hC
    have k2 := pm bs ha
    have k3 := pm ds hP
    rw [show val (ExecFloat.Binary.fma s a c m) - (t * t * P + Ca) = (val (ExecFloat.Binary.fma s a c m) - (val s * val a + Ca)) +
      val s * (val a - P) + (val s - t * t) * P by ring]
    have a1 := abs_add_le (val (ExecFloat.Binary.fma s a c m) - (val s * val a + Ca)) (val s * (val a - P))
    refine (abs_add_le _ _).trans ?_
    linarith only [a1, e, k1, k2, k3]
  obtain ⟨g1, h1, m1⟩ := step (B := 521 / 10) (ea := 0) E3.1 (by rw [E3.2, sub_self, abs_zero]) b3 E2.1 E2.2 b2
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g2, h2, m2⟩ := step (B := 131 / 10) (ea := 1 / 2 ^ 46) g1 (h1.trans (by norm_num)) m1 E1.1 E1.2 b1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g3, h3, m3⟩ := step (B := 331 / 100) (ea := 1 / 2 ^ 48) g2 (h2.trans (by norm_num)) m2 E0.1 E0.2 b0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g4, h4, m4⟩ := step (B := 331 / 100) (ea := 0) E1.1 (by rw [E1.2, sub_self, abs_zero]) b1 E0.1 E0.2 b0
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv3 : |val (tauPolyM m s) - (t * t * (t * t * (t * t * tE3 + tE2) + tE1) + tE0)| ≤ 34 / 10 * (1 / 4503599627370496) :=
    h3.trans (by norm_num)
  have hv4 : |val (tauLowM m s) - (t * t * tE1 + tE0)| ≤ 34 / 10 * (1 / 4503599627370496) := h4.trans (by norm_num)
  have c0 := coef_near (c := tE0) (q := 1 / 3) (e := 1 / 2 ^ 53) 2 (by decide +kernel) (by decide +kernel)
  have c1 := coef_near (c := tE1) (q := 2 / 15) (e := 6 / 2 ^ 53) 4 (by decide +kernel) (by decide +kernel)
  have c2 := coef_near (c := tE2) (q := 17 / 315) (e := 18 / 2 ^ 53) 6 (by decide +kernel) (by decide +kernel)
  have c3 := coef_near (c := tE3) (q := 62 / 2835) (e := 4 / 2 ^ 53) 8 (by decide +kernel) (by decide +kernel)
  push_cast at c0 c1 c2 c3
  refine ⟨g3, ?_, ?_, g4, ?_, ?_⟩
  · have k3 := pm hX1 c3
    have k2 := pm hX1 ((abs_add_le _ _).trans (add_le_add k3 c2))
    have k1 := pm hX1 ((abs_add_le _ _).trans (add_le_add k2 c1))
    have k0 := (abs_add_le _ _).trans (add_le_add k1 c0)
    rw [show val (tauPolyM m s) - Real.pi ^ 2 * tauP ((t * Real.pi) * (t * Real.pi)) =
      (val (tauPolyM m s) - (t * t * (t * t * (t * t * tE3 + tE2) + tE1) + tE0)) +
      (t * t * (t * t * (t * t * (tE3 - Real.pi ^ 8 * (62 / 2835)) +
        (tE2 - Real.pi ^ 6 * (17 / 315))) + (tE1 - Real.pi ^ 4 * (2 / 15))) + (tE0 - Real.pi ^ 2 * (1 / 3))) by
      unfold tauP; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hv3, k0]
  · have := abs_le_of_sub hv3; linarith only [this, m3]
  · have k0 := (abs_add_le _ _).trans (add_le_add (pm hX1 c1) c0)
    rw [show val (tauLowM m s) - Real.pi ^ 2 * (1 / 3 + (t * Real.pi) * (t * Real.pi) * (2 / 15)) =
      (val (tauLowM m s) - (t * t * tE1 + tE0)) +
      (t * t * (tE1 - Real.pi ^ 4 * (2 / 15)) + (tE0 - Real.pi ^ 2 * (1 / 3))) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hv4, k0]
  · have := abs_le_of_sub hv4; linarith only [this, m4]

/-- What a side is given and gives (`tauM_side`). -/
private theorem tauSideM_spec (m : Mode) {a0 a1 b0 b1 rh tl : Binary64} {A B T R Y : ℝ} (fa0 : Fin64 a0) (fa1 : Fin64 a1)
    (fb0 : Fin64 b0) (fb1 : Fin64 b1) (frh : Fin64 rh) (ftl : Fin64 tl)
    (hA : SinOK (val a0) (val a1) A) (hB : SinOK (val b0) (val b1) B)
    (tA : |val a0 + val a1 - A| ≤ 1 / 2 ^ 100 * |A|) (tB : |val b0 + val b1 - B| ≤ 1 / 2 ^ 100 * |B|)
    (hB1 : |B| ≤ 1) (hR0 : 0 ≤ R) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1507 / 10000000)
    (hh : |val rh| ≤ 1 / 80) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (brh : |val rh| ≤ (1 + 1 / 2 ^ 50) * R + 1 / 2 ^ 134)
    (dt : |val tl - (T - val rh)| ≤ 1 / 4503599627370496 * (328 / 100 * (R * Y)) + 1 / 2 ^ 95 * R + 1 / 2 ^ 134)
    (bt : |val tl| ≤ 3346 / 10000 * (R * Y) + 1 / 2 ^ 50 * R + 1 / 2 ^ 134) (btl : |val tl| ≤ 1)
    (bT : |T - val rh| ≤ 3345 / 10000 * (R * Y) + 1 / 2 ^ 50 * R + 1 / 2 ^ 134) :
    Fin64 (tauSideM m a0 a1 b0 b1 rh tl).1 ∧ Fin64 (tauSideM m a0 a1 b0 b1 rh tl).2 ∧
      |val (tauSideM m a0 a1 b0 b1 rh tl).1 + val (tauSideM m a0 a1 b0 b1 rh tl).2 - (A + B * T)| ≤
        1 / 4503599627370496 * (430 / 100 * (|B| * R * Y)) + 1 / 2 ^ 93 * (|A| + R) + 1 / 2 ^ 132 ∧
      |val (tauSideM m a0 a1 b0 b1 rh tl).2| ≤
        3347 / 10000 * (|B| * R * Y) + 1 / 2 ^ 48 * (|A| + R) + 1 / 2 ^ 132 := by
  obtain ⟨ba0, hA1, ha0, -⟩ := hA
  obtain ⟨bb0, hB1', hb0, -⟩ := hB
  have ba1 : |val a1| ≤ 1 := by linarith only [hA1, ba0]
  have bb1 : |val b1| ≤ 1 := by linarith only [hB1', bb0]
  have br : |val rh| ≤ 1 := hh.trans (by norm_num)
  obtain ⟨⟨fu', hpe⟩, hd⟩ := an_eft m true fa0 fb0 frh ba0 bb0 hh (hb0.imp id fun h => le_trans (by norm_num) h) hrh0 ha0
  change Fin64 (ExecFloat.Binary.fma b0 rh (-(ExecFloat.Binary.mul b0 rh m)) m) at fu'
  change val (ExecFloat.Binary.fma b0 rh (-(ExecFloat.Binary.mul b0 rh m)) m) = _ at hpe
  dsimp only [tauSideM]
  obtain ⟨fu, eu, bu⟩ := rm_mul m fb0 frh bb0 br (by norm_num)
  set u := ExecFloat.Binary.mul b0 rh m
  have bu' : |val (ExecFloat.Binary.fma b0 rh (-u) m)| ≤ 4 := by
    rw [hpe]; refine (abs_sub _ _).trans ((add_le_add (pm bb0 br) bu).trans (by norm_num))
  obtain ⟨fh, eh, bh⟩ := rm_add m fa0 fu ba0 bu (by norm_num)
  have bk : |val (ExecFloat.Binary.sub a0 (ExecFloat.Binary.add a0 u m) m)| ≤ 10 := by
    rw [hd]; exact ((abs_sub _ _).trans (add_le_add ba0 bh)).trans (by norm_num)
  obtain ⟨fk, -⟩ := subM_spec m fa0 fh
    (((abs_sub _ _).trans (add_le_add ba0 bh)).trans (le_trans (by norm_num) two64_le))
  obtain ⟨fh', eh', bh'⟩ := rm_add m fk fu bk bu (by norm_num)
  rw [hd, show val a0 - val (ExecFloat.Binary.add a0 u m) + val u = val a0 + val u - val (ExecFloat.Binary.add a0 u m) by ring] at eh'
  obtain ⟨g1, e1, b1'⟩ := rm_add m fh' fa1 bh' ba1 (by norm_num)
  obtain ⟨g2, e2, b2'⟩ := rm_fma m fb1 frh fu' bb1 br bu' (by norm_num)
  obtain ⟨gm, em, bm⟩ := rm_add m g1 g2 b1' b2' (by norm_num)
  obtain ⟨gl, el, -⟩ := rm_fma m fb0 ftl gm bb0 btl bm (by norm_num)
  exact ⟨fh, gl, tauM_side hA1 hB1' tA tB hB1 hR0 hY0 hY1 brh dt bt bT (weakenM eu) hpe
    (weakenM eh) (weakenM eh') (weakenM e1) (weakenM e2) (weakenM em) (weakenM el)⟩

private theorem bigM_le {v : ℝ} (h : |v| ≤ 2 ^ 70) : |v| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- One `fma` of the remainder. -/
private theorem tauM_fma (m : Mode) {q0 a b : Binary64} (fq : Fin64 q0) (bq : |val q0| ≤ 2 ^ 62) (fa : Fin64 a)
    (fb : Fin64 b) (ha : |val a| ≤ 4) (hb : |val b| ≤ 4) :
    Fin64 (ExecFloat.Binary.fma (-q0) a b m) ∧ |val (ExecFloat.Binary.fma (-q0) a b m)| ≤ 2 ^ 66 ∧
      |val (ExecFloat.Binary.fma (-q0) a b m) - (val b - val q0 * val a)| ≤
        1 / 4503599627370496 * |val b - val q0 * val a| + 1 / 2 ^ 200 := by
  have k : |val b - val q0 * val a| ≤ 2 ^ 65 := by
    have := pm bq ha
    refine (abs_sub _ _).trans ?_; linarith only [this, hb]
  have e : val (-q0) * val a + val b = val b - val q0 * val a := by rw [val_neg fq]; ring
  obtain ⟨f, v⟩ := fmaM_val m (neg_fin fq) fa fb (by rw [e]; exact bigM_le (k.trans (by norm_num)))
  have he : |val (ExecFloat.Binary.fma (-q0) a b m) - (val b - val q0 * val a)| ≤
      1 / 4503599627370496 * |val b - val q0 * val a| + 1 / 2 ^ 200 := by
    rw [v, e]; exact weakenM (roundAtM_err m _)
  refine ⟨f, ?_, he⟩
  have := abs_le_of_sub he; linarith only [this, k]

/-- From the sides on. -/
private theorem tauM_core (m : Mode) {S C R Y s c : ℝ} {sA cA n1 n2 d1 d2 : Binary64} (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1507 / 10000000)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hS1 : |S| ≤ 1) (hC1 : |C| ≤ 1) (hm : 1 / 2 ^ 62 ≤ |s| * |c|)
    (hW : |S| * |c| + |C| * |s| ≤ 304 / 100 * (|s| * |c|)) (hR : R * (|s| + |c|) ≤ 103 / 100 * (|s| * |c|))
    (h15 : |s| + |c| ≤ 152 / 100) (hs0 : 1 / 2 ^ 61 ≤ |s|) (hc0 : 1 / 2 ^ 61 ≤ |c|)
    (fsA : Fin64 sA) (fcA : Fin64 cA) (fn1 : Fin64 n1) (fn2 : Fin64 n2) (fd1 : Fin64 d1) (fd2 : Fin64 d2)
    (ha : |val sA - s| ≤ 197 / 10 ^ 15 * R + 1 / 2 ^ 50 * |S| + 1 / 2 ^ 133)
    (hb : |val cA - c| ≤ 197 / 10 ^ 15 * R + 1 / 2 ^ 50 * |C| + 1 / 2 ^ 133)
    (hs : |val n1 + val n2 - s| ≤ 1 / 4503599627370496 * (430 / 100 * (|C| * R * Y)) + 1 / 2 ^ 93 * (|S| + R) + 1 / 2 ^ 132)
    (hc : |val d1 + val d2 - c| ≤ 1 / 4503599627370496 * (430 / 100 * (|S| * R * Y)) + 1 / 2 ^ 93 * (|C| + R) + 1 / 2 ^ 132)
    (hsl : |val n2| ≤ 3347 / 10000 * (|C| * R * Y) + 1 / 2 ^ 48 * (|S| + R) + 1 / 2 ^ 132)
    (hcl : |val d2| ≤ 3347 / 10000 * (|S| * R * Y) + 1 / 2 ^ 48 * (|C| + R) + 1 / 2 ^ 132)
    {q0 rr inv p : Binary64} (einv : inv = ExecFloat.Binary.div (d64 wtOne) cA m) (eq0 : q0 = ExecFloat.Binary.mul sA inv m)
    (err' : rr = ExecFloat.Binary.add (ExecFloat.Binary.fma (-q0) d1 n1 m) (ExecFloat.Binary.fma (-q0) d2 n2 m) m) (ep : p = ExecFloat.Binary.mul rr inv m) :
    Fin64 q0 ∧ Fin64 p ∧ |val q0 + val p - s / c| ≤ 107 / 2 ^ 69 * |s / c| ∧ |val p| ≤ 1 / 2 ^ 41 * |s / c| := by
  obtain ⟨f1, vone⟩ := tau_one
  have hcp : 0 < |c| := lt_of_lt_of_le (by norm_num) hc0
  -- finiteness of the rough quotient needs the bounds of `sA` and `cA` alone
  have fin0 : 1 / 2 * |c| ≤ |val cA| ∧ |val sA| ≤ 2 := by
    obtain ⟨h1, -, -, h2⟩ := ttM_q0 (inv := 1 / val cA) (q0 := val sA * (1 / val cA)) hm hW hR h15 hs0 hc0 ha hb
      (fun _ => by rw [sub_self, abs_zero]; positivity) (fun _ => by rw [sub_self, abs_zero]; positivity)
    exact ⟨h1, h2⟩
  have hcAp : 0 < |val cA| := by linarith only [fin0.1, hcp]
  have hcA0 : val cA ≠ 0 := abs_pos.1 hcAp
  have bdiv : |1 / val cA| ≤ 2 ^ 62 := by
    rw [abs_div, abs_one, div_le_iff₀ hcAp]; linarith only [fin0.1, hc0]
  obtain ⟨fi, hi⟩ := divM_err m f1 fcA hcA0 (by rw [vone]; exact bigM_le (bdiv.trans (by norm_num)))
  have hi := weakenM hi
  rw [← einv] at fi hi
  rw [vone] at hi
  have bi : |val inv| ≤ 2 ^ 63 := by have := abs_le_of_sub hi; linarith only [this, bdiv]
  have bqi : |val sA * val inv| ≤ 2 ^ 64 := by have := pm fin0.2 bi; linarith only [this]
  obtain ⟨fq, vq⟩ := mulM_spec m fsA fi (bigM_le (bqi.trans (by norm_num)))
  have hq := weakenM (roundAtM_err m (val sA * val inv))
  rw [← vq, ← eq0] at hq
  rw [← eq0] at fq
  obtain ⟨-, g1, g2, -⟩ := ttM_q0 hm hW hR h15 hs0 hc0 ha hb (fun _ => hi) (fun _ => hq)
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
  obtain ⟨fe1, be1, ee1⟩ := tauM_fma m fq bq fd1 fn1 bd1 bn1
  obtain ⟨fe2, be2, ee2⟩ := tauM_fma m fq bq fd2 fn2 (bd2.trans (by norm_num)) (bn2.trans (by norm_num))
  have bsum : |val (ExecFloat.Binary.fma (-q0) d1 n1 m) + val (ExecFloat.Binary.fma (-q0) d2 n2 m)| ≤ 2 ^ 67 :=
    (abs_add_le _ _).trans (by linarith only [be1, be2])
  obtain ⟨frr, vrr⟩ := addM_spec m fe1 fe2 (bigM_le (bsum.trans (by norm_num)))
  have err := weakenM (roundAtM_err m (val (ExecFloat.Binary.fma (-q0) d1 n1 m) + val (ExecFloat.Binary.fma (-q0) d2 n2 m)))
  rw [← vrr, ← err'] at err
  rw [← err'] at frr
  obtain ⟨M1, M2⟩ := ttM_rem hY0 hY1 hR0 hS1 hC1 hm hW hR h15 hs hc hsl hcl g1 ee1 ee2 err
  obtain ⟨r1, r2⟩ := ttM_main hcp g1 g2 M1 M2
  -- the product
  have hsc : |s / c| ≤ 2 ^ 62 := by
    rw [abs_div, div_le_iff₀ hcp]; linarith only [hs1, hc0]
  have hlo : 1 / 2 ^ 62 ≤ |s / c| := by
    rw [abs_div, le_div_iff₀ hcp]; linarith only [hc1, hs0]
  obtain ⟨fp, vp⟩ := mulM_spec m frr fi (bigM_le (r2.trans (by linarith only [hsc])))
  have hp := weakenM (roundAtM_err m (val rr * val inv))
  rw [← vp, ← ep] at hp
  rw [← ep] at fp
  refine ⟨fq, fp, ?_, ?_⟩
  · rw [show val q0 + val p - s / c = (val q0 + val rr * val inv - s / c) + (val p - val rr * val inv) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [r1, r2, hp, hlo]
  · have := abs_le_of_sub hp
    linarith only [this, r2, hlo]

/-- The rough quotient alone. -/
private theorem tauM_low (m : Mode) {S C R s c : ℝ} {sA cA : Binary64} (hm : 1 / 2 ^ 62 ≤ |s| * |c|)
    (hW : |S| * |c| + |C| * |s| ≤ 304 / 100 * (|s| * |c|)) (hR : R * (|s| + |c|) ≤ 103 / 100 * (|s| * |c|))
    (h15 : |s| + |c| ≤ 152 / 100) (hs0 : 1 / 2 ^ 61 ≤ |s|) (hc0 : 1 / 2 ^ 61 ≤ |c|) (fsA : Fin64 sA) (fcA : Fin64 cA)
    (ha : |val sA - s| ≤ 197 / 10 ^ 15 * R + 1 / 2 ^ 50 * |S| + 1 / 2 ^ 133)
    (hb : |val cA - c| ≤ 197 / 10 ^ 15 * R + 1 / 2 ^ 50 * |C| + 1 / 2 ^ 133) :
    Fin64 (ExecFloat.Binary.div sA cA m) ∧
      |val (ExecFloat.Binary.div sA cA m) - s / c| ≤ 1 / 2 ^ 42 * |s / c| := by
  have hcp : 0 < |c| := lt_of_lt_of_le (by norm_num) hc0
  obtain ⟨h1, -, -, h2⟩ := ttM_q0 (inv := 1 / val cA) (q0 := val sA * (1 / val cA)) hm hW hR h15 hs0 hc0 ha hb
    (fun _ => by rw [sub_self, abs_zero]; positivity) (fun _ => by rw [sub_self, abs_zero]; positivity)
  have hcAp : 0 < |val cA| := by linarith only [h1, hcp]
  have hcA0 : val cA ≠ 0 := abs_pos.1 hcAp
  have bdiv : |val sA / val cA| ≤ 2 ^ 63 := by
    rw [abs_div, div_le_iff₀ hcAp]; linarith only [h1, h2, hc0]
  obtain ⟨f, e⟩ := divM_err m fsA fcA hcA0 (bigM_le (bdiv.trans (by norm_num)))
  have e := weakenM e
  refine ⟨f, ?_⟩
  obtain ⟨-, g1, -, -⟩ := ttM_q0 (inv := 1 / val cA) (q0 := val (ExecFloat.Binary.div sA cA m)) hm hW hR h15 hs0 hc0
    ha hb (fun _ => by rw [sub_self, abs_zero]; positivity) (fun _ => by rw [mul_one_div]; exact e)
  have hcne : c ≠ 0 := abs_pos.1 hcp
  rw [show val (ExecFloat.Binary.div sA cA m) - s / c = -((s - val (ExecFloat.Binary.div sA cA m) * c) / c) by
    field_simp; ring, abs_neg, abs_div, div_le_iff₀ hcp, abs_div, mul_assoc, div_mul_cancel₀ _ hcp.ne']
  linarith only [g1, abs_nonneg s]

/-- The kernel at the table's row `i mod 256`. -/
noncomputable def tauKerM (ws : List (BitVec 64)) (m : Mode) (i : BitVec 32) (r0 rh rl : Binary64) : Binary64 × Binary64 :=
  tauQM m (rowW ws i 0#32) (rowW ws i 1#32) (rowW ws i 2#32) (rowW ws i 3#32) r0 rh rl

/-- The rough quotient at the table's row `i mod 256`. -/
noncomputable def tauKerLowM (ws : List (BitVec 64)) (m : Mode) (i : BitVec 32) (r0 rh : Binary64) : Binary64 :=
  let sc := tauSCM m (rowW ws i 0#32) (rowW ws i 2#32) (tauRaM m r0 rh)
  ExecFloat.Binary.div sc.1 sc.2 m

/-- **The kernel's error, relative**: `q + p` within `107·2^-69` of `tan X`, and the rough quotient within `2^-42`. -/
theorem tauKerM_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) (m : Mode)
    {i : BitVec 32} {K : ℤ} {r : ℝ} {r0 rh rl : Binary64} (hi : (i.toNat : ℤ) % 256 = K % 256)
    (hr : |r| ≤ 1 / 256 + 1 / 2 ^ 22) (f0 : Fin64 r0) (frh : Fin64 rh) (frl : Fin64 rl)
    (er : |val r0 - r| ≤ 1 / 4503599627370496 * |r| + 1 / 2 ^ 200)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hrd : |val rh - Real.pi * r| ≤ 219 / 100 * (1 / 4503599627370496) * |Real.pi * r| + 1 / 2 ^ 180)
    (hred : |val rh + val rl - Real.pi * r| ≤ 1 / 2 ^ 96 * |Real.pi * r| + 1 / 2 ^ 180)
    (h0 : 1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + r * Real.pi)|)
    (h1 : 1 / 2 ^ 61 ≤ |Real.cos (K * Real.pi / 128 + r * Real.pi)|) :
    (Fin64 (tauKerM T.ws m i r0 rh rl).1 ∧ Fin64 (tauKerM T.ws m i r0 rh rl).2 ∧
      |val (tauKerM T.ws m i r0 rh rl).1 + val (tauKerM T.ws m i r0 rh rl).2 -
          Real.tan (K * Real.pi / 128 + r * Real.pi)| ≤
        107 / 2 ^ 69 * |Real.tan (K * Real.pi / 128 + r * Real.pi)| ∧
      |val (tauKerM T.ws m i r0 rh rl).2| ≤ 1 / 2 ^ 41 * |Real.tan (K * Real.pi / 128 + r * Real.pi)|) ∧
    Fin64 (tauKerLowM T.ws m i r0 rh) ∧
      |val (tauKerLowM T.ws m i r0 rh) - Real.tan (K * Real.pi / 128 + r * Real.pi)| ≤
        1 / 2 ^ 42 * |Real.tan (K * Real.pi / 128 + r * Real.pi)| := by
  obtain ⟨⟨f0', f1, f2, f3⟩, hS, hC, tS, tC⟩ := tau_row hok hcr hw hi
  rw [mul_comm Real.pi r] at hrd hred
  unfold tauKerM tauKerLowM
  generalize rowW T.ws i 0#32 = s0 at *
  generalize rowW T.ws i 1#32 = s1 at *
  generalize rowW T.ws i 2#32 = c0 at *
  generalize rowW T.ws i 3#32 = c1 at *
  have ar := abs_nonneg r
  have hpi0 := Real.pi_pos
  have hpi4 := Real.pi_lt_d4
  have hS1 := Real.abs_sin_le_one (K * Real.pi / 128)
  have hC1 := Real.abs_cos_le_one (K * Real.pi / 128)
  have hpr : |r * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
    rw [abs_mul, abs_of_pos hpi0]
    refine (mul_le_mul_of_nonneg_right hr hpi0.le).trans ?_
    linarith only [hpi0]
  have hr1 : |r * Real.pi| ≤ 12273 / 1000000 := by
    rw [abs_mul, abs_of_pos hpi0]
    exact (mul_le_mul hr Real.pi_lt_d4.le hpi0.le (by norm_num)).trans (by norm_num)
  have hR0 := abs_nonneg (r * Real.pi)
  have hY0 := mul_self_nonneg (r * Real.pi)
  have hY1 : r * Real.pi * (r * Real.pi) ≤ 1507 / 10000000 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hr1 hr1 hR0 (by norm_num)).trans (by norm_num)
  obtain ⟨c1', c2', c3', c4', c5', c6', c7'⟩ := ttM_cell K hpr hr1 rfl rfl rfl rfl rfl h0 h1
  rw [← c7']
  have hr255 : |r| ≤ 1 / 255 := hr.trans (by norm_num)
  have b0 : |val r0| ≤ (1 + 1 / 4503599627370496) * |r| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub er; linarith only [this]
  have b01 : |val r0| ≤ 1 := by linarith only [b0, hr255]
  have hh : |val rh| ≤ 1 / 80 := by
    have := abs_le_of_sub hrd; linarith only [this, hr1]
  have brh1 : |val rh| ≤ 1 := hh.trans (by norm_num)
  have brl1 : |val rl| ≤ 1 := by
    have h := abs_sub (val rh + val rl - r * Real.pi) (val rh - r * Real.pi)
    rw [show val rh + val rl - r * Real.pi - (val rh - r * Real.pi) = val rl by ring] at h
    linarith only [h, hrd, hred, hr1]
  obtain ⟨fs, es, bs⟩ := rm_mul m f0 f0 b01 b01 (by norm_num)
  have ds : |val (ExecFloat.Binary.mul r0 r0 m) - r * r| ≤ 301 / 100 * (1 / 4503599627370496) * (r * r) + 1 / 2 ^ 199 := by
    have es := weakenM es
    have rr : |r| * |r| = r * r := abs_mul_abs_self r
    have k1 : |(val r0 - r) * val r0| ≤
        (1 / 4503599627370496 * |r| + 1 / 2 ^ 200) * ((1 + 1 / 4503599627370496) * |r| + 1 / 2 ^ 200) := pm er b0
    have k2 := pm er (le_refl |r|)
    have k3 := pm b0 b0
    rw [show val (ExecFloat.Binary.mul r0 r0 m) - r * r = (val (ExecFloat.Binary.mul r0 r0 m) - val r0 * val r0) + (val r0 - r) * val r0 +
      (val r0 - r) * r by ring]
    have a1 := abs_add_le (val (ExecFloat.Binary.mul r0 r0 m) - val r0 * val r0) ((val r0 - r) * val r0)
    refine (abs_add_le _ _).trans ?_
    linarith only [a1, es, k1, k2, k3, rr, hr255, ar, mul_self_nonneg r]
  obtain ⟨fp, ep, bp, fA, hA, bA⟩ := tauPolyM_spec m fs hr255 ds
  obtain ⟨fw, ew, bw⟩ := rm_mul m frh fs brh1 bs (by norm_num)
  obtain ⟨fra, era, bra⟩ := rm_fma m fw fA frh bw bA brh1 (by norm_num)
  obtain ⟨ftl, etl, -⟩ := rm_fma m fw fp frl bw bp brl1 (by norm_num)
  obtain ⟨t1, t2, t3, t4, t5⟩ := tauM_real rfl rfl rfl rfl hr1 hrd hred ds (weakenM ew) ep
    (weakenM etl) hA (weakenM era)
  have brh : |val rh| ≤ (1 + 1 / 2 ^ 50) * |r * Real.pi| + 1 / 2 ^ 134 := by
    have := abs_le_of_sub hrd; linarith only [this, hR0]
  have btl : |val (ExecFloat.Binary.fma (ExecFloat.Binary.mul rh (ExecFloat.Binary.mul r0 r0 m) m) (tauPolyM m (ExecFloat.Binary.mul r0 r0 m)) rl m)| ≤ 1 := by
    have := mul_le_mul hr1 hY1 hY0 (by norm_num)
    linarith only [t2, this, hr1]
  -- the turned row
  have hnS : SinOK (val (-s0)) (val (-s1)) (-Real.sin (K * Real.pi / 128)) := by
    obtain ⟨a1, a2, a3, a4⟩ := hS
    refine ⟨by rwa [val_neg f0', abs_neg], by rwa [val_neg f0', val_neg f1, abs_neg, abs_neg], ?_, ?_⟩
    · rw [val_neg f0', neg_eq_zero, abs_neg]; exact a3
    · rw [val_neg f0', val_neg f1, abs_neg, show -val s0 + -val s1 - -Real.sin (K * Real.pi / 128) =
        -(val s0 + val s1 - Real.sin (K * Real.pi / 128)) by ring, abs_neg]; exact a4
  have tnS : |val (-s0) + val (-s1) - -Real.sin (K * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |-Real.sin (K * Real.pi / 128)| := by
    rw [val_neg f0', val_neg f1, abs_neg (Real.sin _), show -val s0 + -val s1 - -Real.sin (K * Real.pi / 128) =
      -(val s0 + val s1 - Real.sin (K * Real.pi / 128)) by ring, abs_neg]; exact tS
  have hnS1 : |-Real.sin (K * Real.pi / 128)| ≤ 1 := by rwa [abs_neg]
  obtain ⟨fn1, fn2, n1, n2⟩ := tauSideM_spec m f0' f1 f2 f3 frh ftl hS hC tS tC hC1 hR0 hY0 hY1 hh hrh0 brh t1 t2 btl t3
  obtain ⟨fd1, fd2, d1, d2⟩ := tauSideM_spec m f2 f3 (neg_fin f0') (neg_fin f1) frh ftl hC hnS tC tnS hnS1 hR0 hY0 hY1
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
  obtain ⟨fsA, esA, -⟩ := rm_fma m f2 fra f0' hC.1 bra hS.1 (by norm_num)
  obtain ⟨fcA, ecA, -⟩ := rm_fma m (neg_fin f0') fra f2 hnS.1 bra hC.1 (by norm_num)
  have a1 := tauM_apx (hhi hS.2.1 tS) (hhi hC.2.1 tC) hC1 hR0 t4 t5 (weakenM esA)
  have a2 := tauM_apx (hhi hC.2.1 tC) (hhi hnS.2.1 tnS) hnS1 hR0 t4 t5 (weakenM ecA)
  have eneg : Real.cos (K * Real.pi / 128) + -Real.sin (K * Real.pi / 128) * Real.tan (r * Real.pi) =
      Real.cos (K * Real.pi / 128) - Real.sin (K * Real.pi / 128) * Real.tan (r * Real.pi) := by ring
  rw [eneg] at a2 d1
  refine ⟨?_, tauM_low m c1' c2' c3' c4' c5' c6' fsA fcA a1 a2⟩
  exact tauM_core m hY0 hY1 hR0 (hr1.trans (by norm_num)) hS1 hC1 c1' c2' c3' c4' c5' c6' fsA fcA fn1 fn2 fd1 fd2 a1 a2
    n1 d1 n2 d2 rfl rfl rfl rfl

end Mathri.Pi
