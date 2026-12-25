/-
The kernel of the binary64 `sinpi` and `cospi` in half-turns, shared by `cr`, `p0` and `in`. With the
row `S + S' ≈ sin a`, `P + P' ≈ π·cos a` (`Mathri.Pi.F64.Rows`), `a = Kπ/128`, and the exact reduced
argument `t`, `|t| ≤ 1/256`:

    s = t·t
    c = fma(s, fma(s, C2, C1), C0)       (cos(πt) - 1)/t²
    d = fma(s, fma(s, D2, D1), D0)       (sin(πt)/(πt) - 1)/t²
    u = P·t;  u' = fma(P, t, -u)         exact
    h = S + u;  h' = (S - h) + u         exact
    l = fma(s, fma(u, d, S·c), (h' + S') + fma(P', t, u'))

`rowKer_real`: `h + l` against `sin(a + πt)`, with the constants of the `sin` family's kernel
(`Mathri.Sin.qkSide_spec`), so that its relative bound `qk_rel` and its rounding test apply.
-/
module

public import Mathri.Pi.F64.Rows
public import Mathri.Pi.F64.RowReal
public import Mathri.Pi.F64.RowKerReal
public import Mathri.F64.Near
public import Mathri.IR
import Mathri.Sin.F64.Kernel
import Mathri.Sin.F64.CR.QuickKernel

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.Real Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

def wkC0 : Nat := 0xc013bd3cc9be45de
def wkC1 : Nat := 0x40103c1f081accd4
def wkC2 : Nat := 0xbff55d3694e4546a
def wkD0 : Nat := 0xbffa51a6625307d3
def wkD1 : Nat := 0x3fe9f9cb402bc46c
def wkD2 : Nat := 0xbfc86a8e4720db67

/-! ## The program -/

/-- The two polynomials of `s = t²`: `(c, d)`. -/
def rowPoly (s : Binary64) : Binary64 × Binary64 :=
  (ExecFloat.Binary.fma s (ExecFloat.Binary.fma s (d64 wkC2) (d64 wkC1)) (d64 wkC0),
    ExecFloat.Binary.fma s (ExecFloat.Binary.fma s (d64 wkD2) (d64 wkD1)) (d64 wkD0))

/-- One row on the polynomials: `(h, l)`. -/
def rowSide (sh sl ph pl t s c d : Binary64) : Binary64 × Binary64 :=
  let u := ph * t
  let u' := ExecFloat.Binary.fma ph t (-u)
  let h := sh + u
  let h' := (sh - h) + u
  (h, ExecFloat.Binary.fma s (ExecFloat.Binary.fma u d (sh * c))
    ((h' + sl) + ExecFloat.Binary.fma pl t u'))

/-- The kernel at the table's row `i mod 256`. -/
def rowKer (W : List (BitVec 64)) (i : BitVec 32) (t : Binary64) : Binary64 × Binary64 :=
  rowSide (rowW W i 0#32) (rowW W i 1#32) (rowW W i 2#32) (rowW W i 3#32) t (t * t)
    (rowPoly (t * t)).1 (rowPoly (t * t)).2

theorem rowPoly_spec {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 256) :
    Fin64 (rowPoly (t * t)).1 ∧ Fin64 (rowPoly (t * t)).2 ∧
      |(val t * val t) * val (rowPoly (t * t)).1 - (Real.cos (val t * Real.pi) - 1)| ≤
        77 / 10 * (1 / 9007199254740992) * (val t * val t) ∧
      |val t * Real.pi * (val t * val t) * val (rowPoly (t * t)).2 -
          (Real.sin (val t * Real.pi) - val t * Real.pi)| ≤
        46 / 10 * (1 / 9007199254740992) * (|val t * Real.pi| * (val t * val t)) ∧
      |val (rowPoly (t * t)).1| ≤ 494 / 100 ∧ |val (rowPoly (t * t)).2| ≤ 16462 / 10000 := by
  have hX0 := mul_self_nonneg (val t)
  have hX1 : |val t * val t| ≤ 1 / 65536 := by
    rw [abs_mul]; exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ns : Near (t * t) (val t * val t) (1 / 2 ^ 69) :=
    Near.mul (1 / 256) (1 / 256) (-15) ⟨ft, (by simp : |val t - val t| ≤ 0)⟩ ⟨ft, (by simp : |val t - val t| ≤ 0)⟩ ht ht
      (by norm_num) (by norm_num) (by norm_num)
  have C0 := Near.of_val (of_decodes (w := wkC0) (q := kC0) (by decide +kernel))
  have C1 := Near.of_val (of_decodes (w := wkC1) (q := kC1) (by decide +kernel))
  have C2 := Near.of_val (of_decodes (w := wkC2) (q := kC2) (by decide +kernel))
  have D0 := Near.of_val (of_decodes (w := wkD0) (q := kD0) (by decide +kernel))
  have D1 := Near.of_val (of_decodes (w := wkD1) (q := kD1) (by decide +kernel))
  have D2 := Near.of_val (of_decodes (w := wkD2) (q := kD2) (by decide +kernel))
  have b0 : |(kC0 : ℝ)| ≤ 494 / 100 := by unfold kC0; push_cast; norm_num [abs_le]
  have b1 : |(kC1 : ℝ)| ≤ 407 / 100 := by unfold kC1; push_cast; norm_num [abs_le]
  have b2 : |(kC2 : ℝ)| ≤ 134 / 100 := by unfold kC2; push_cast; norm_num [abs_le]
  have a0 : |(kD0 : ℝ)| ≤ 165 / 100 := by unfold kD0; push_cast; norm_num [abs_le]
  have a1 : |(kD1 : ℝ)| ≤ 82 / 100 := by unfold kD1; push_cast; norm_num [abs_le]
  have a2 : |(kD2 : ℝ)| ≤ 20 / 100 := by unfold kD2; push_cast; norm_num [abs_le]
  have sum : ∀ {a b c A B C : ℝ}, |a| ≤ A → |b| ≤ B → |c| ≤ C → |a * b + c| ≤ A * B + C :=
    fun h1 h2 h3 => (abs_add_le _ _).trans (add_le_add (pm h1 h2) h3)
  have m1 := sum hX1 b2 b1
  have n1 := Near.fmaN false (1 / 65536) (134 / 100) (408 / 100) (-15) 3 ns C2 C1 hX1 b2
    (m1.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (e := 5 / 2 ^ 53) (by norm_num)
  have m2 := sum hX1 (m1.trans (by norm_num : _ ≤ (408 / 100 : ℝ))) b0
  have n2 := Near.fmaN false (1 / 65536) (408 / 100) (495 / 100) (-13) 3 ns n1 C0 hX1
    (m1.trans (by norm_num)) (m2.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (e := 41 / 10 * (1 / 9007199254740992)) (by norm_num)
  have k1 := sum hX1 a2 a1
  have o1 := Near.fmaN false (1 / 65536) (20 / 100) (83 / 100) (-15) 0 ns D2 D1 hX1 a2
    (k1.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (e := 1 / 2 ^ 53) (by norm_num)
  have k2 := sum hX1 (k1.trans (by norm_num : _ ≤ (83 / 100 : ℝ))) a0
  have o2 := Near.fmaN false (1 / 65536) (83 / 100) (166 / 100) (-15) 1 ns o1 D0 hX1
    (k1.trans (by norm_num)) (k2.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (e := 11 / 10 * (1 / 9007199254740992)) (by norm_num)
  exact ⟨n2.1, o2.1, rowPoly_real rfl ht n2.2 o2.2⟩

/-- **The kernel at a row**, in the form `qk_rel` asks, for `S = sin(Kπ/128)` and `ρ = πt`. -/
theorem rowKer_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) {i : BitVec 32} {K : ℤ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 256)
    (ht0 : val t = 0 ∨ 1 / 2 ^ 200 ≤ |val t|) :
    Fin64 (rowKer W i t).1 ∧ Fin64 (rowKer W i t).2 ∧
      |val (rowKer W i t).1 + val (rowKer W i t).2 -
          (Real.sin (K * Real.pi / 128) * Real.cos (val t * Real.pi) +
            Real.cos (K * Real.pi / 128) * Real.sin (val t * Real.pi))| ≤
        1 / 9007199254740992 * (563 / 100 * (|Real.sin (K * Real.pi / 128)| *
          ((val t * Real.pi) * (val t * Real.pi))) +
          221 / 100 * (|val t * Real.pi| * ((val t * Real.pi) * (val t * Real.pi))) +
          41 / 10 * |(0 : ℝ)|) + 1 / 2 ^ 97 * (|Real.sin (K * Real.pi / 128)| + |val t * Real.pi|) +
          1 / 2 ^ 170 ∧
      |val (rowKer W i t).2| ≤ 502 / 1000 * (|Real.sin (K * Real.pi / 128)| *
          ((val t * Real.pi) * (val t * Real.pi))) +
        168 / 1000 * (|val t * Real.pi| * ((val t * Real.pi) * (val t * Real.pi))) +
        101 / 100 * |(0 : ℝ)| +
        1 / 2 ^ 47 * (|Real.sin (K * Real.pi / 128)| + |val t * Real.pi|) + 1 / 2 ^ 170 := by
  obtain ⟨⟨f0, f1, f2, f3⟩, ⟨hSH, hSL, hsh0, -⟩, tS, hph0, hph, hpl, tP⟩ := row_spec hok hcr hW hi
  have hpl : |val (rowW W i 3#32)| ≤ 1 / 2 ^ 51 := hpl.trans (by norm_num)
  obtain ⟨fc, fd, kc, kd, bc, bd⟩ := rowPoly_spec ft ht
  unfold rowKer
  generalize rowW W i 0#32 = sh at *
  generalize rowW W i 1#32 = sl at *
  generalize rowW W i 2#32 = ph at *
  generalize rowW W i 3#32 = pl at *
  generalize (rowPoly (t * t)).1 = c at *
  generalize (rowPoly (t * t)).2 = d at *
  dsimp only [rowSide]
  have hph' : |val ph| ≤ 316 / 100 := by
    have h1 := pm (le_of_eq (abs_of_pos Real.pi_pos)) (Real.abs_cos_le_one (K * Real.pi / 128))
    have h2 := abs_le_of_sub tP
    have h3 : |val ph| ≤ |val ph + val pl| + |val pl| := by
      have := abs_sub (val ph + val pl) (val pl); rwa [add_sub_cancel_right] at this
    linarith only [h1, h2, h3, hpl, Real.pi_lt_d4]
  have bt : |val t| ≤ 1 := ht.trans (by norm_num)
  have bsl : |val sl| ≤ 1 := by linarith only [hSL, hSH]
  have bpl : |val pl| ≤ 1 := hpl.trans (by norm_num)
  have bc' : |val c| ≤ 5 := bc.trans (by norm_num)
  have bd' : |val d| ≤ 2 := bd.trans (by norm_num)
  obtain ⟨fs, es, bs⟩ := rn_mul ft ft bt bt (by norm_num)
  obtain ⟨fu, eu, bu⟩ := rn_mul f2 ft hph bt (by norm_num)
  have fnu : Fin64 (-(ph * t)) := neg_fin fu
  have bnu : |val (-(ph * t))| ≤ 2 * (4 * 1) + 1 := by rw [val_neg fu, abs_neg]; exact bu
  obtain ⟨fu', -, bu'⟩ := rn_fma f2 ft fnu hph bt bnu (by norm_num)
  obtain ⟨fh, eh, bh⟩ := rn_add f0 fu hSH bu (by norm_num)
  obtain ⟨fk, -, bk⟩ := rn_sub f0 fh hSH bh (by norm_num)
  obtain ⟨fh', -, bh'⟩ := rn_add fk fu bk bu (by norm_num)
  have hsmall : |val (ph * t)| < 1 / 64 := by
    have h1 := pm hph' ht
    have := abs_le_of_sub (weaken_η eu)
    linarith only [h1, this]
  obtain ⟨hpe, hse⟩ := d1_eft f0 f2 ft fu fu' fh fk fh' hph0 ht0 hsh0 hsmall
  obtain ⟨fg, eg, bg⟩ := rn_mul f0 fc hSH bc' (by norm_num)
  obtain ⟨ff, ef, bf⟩ := rn_fma fu fd fg bu bd' bg (by norm_num)
  obtain ⟨g1, e1, b1⟩ := rn_add fh' f1 bh' bsl (by norm_num)
  obtain ⟨g2, e2, b2⟩ := rn_fma f3 ft fu' bpl bt bu' (by norm_num)
  obtain ⟨gm, em, bm⟩ := rn_add g1 g2 b1 b2 (by norm_num)
  obtain ⟨gl, el, -⟩ := rn_fma fs ff gm bs bf bm (by norm_num)
  exact ⟨fh, gl, rowKer_real rfl rfl rfl ht (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hSL tS hpl tP
    (weaken_η es) kc kd bc bd (weaken_η eu) hpe (weaken_η eh) hse (weaken_η eg) (weaken_η ef)
    (weaken_η e1) (weaken_η e2) (weaken_η em) (weaken_η el)⟩

/-! ## The relative error -/

/-- **The kernel's error, relative**: `h + l` is within `168·2^-69` of `sin X`. -/
theorem rowKer_rel {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) {i : BitVec 32} {K : ℤ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ)) {v : ℝ}
    (hv : v = Real.sin (K * Real.pi / 128 + val t * Real.pi)) (hlow : 1 / 2 ^ 61 ≤ |v|) :
    Fin64 (rowKer W i t).1 ∧ Fin64 (rowKer W i t).2 ∧
      |val (rowKer W i t).1 + val (rowKer W i t).2 - v| ≤ 168 / 2 ^ 69 * |v| ∧
      |val (rowKer W i t).2| ≤ 1 / 4000 * |v| := by
  have ht0 : val t = 0 ∨ 1 / 2 ^ 200 ≤ |val t| := by
    obtain ⟨z, hz⟩ := hz
    by_cases h : z = 0
    · left; rw [h, Int.cast_zero, zero_mul] at hz; linarith only [hz]
    · right
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      have h2 : |val t| = |(z : ℝ)| * (1 / 2 ^ 112) := by
        rw [show val t = z * (1 / 2 ^ 112) by
          rw [show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num] at hz; linarith only [hz],
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 112)]
      rw [h2]; linarith only [h1]
  obtain ⟨f1, f2, e1, e2⟩ := rowKer_spec hok hcr hW hi ft ht ht0
  have hr : |val t * Real.pi| ≤ Real.pi / 256 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right ht Real.pi_pos.le; linarith only [this]
  have hr1 : |val t * Real.pi| ≤ 1 / 81 := by linarith only [hr, Real.pi_lt_d4]
  subst hv
  obtain ⟨r1, r2⟩ := qk_rel (X := K * Real.pi / 128 + val t * Real.pi) e1 e2 rfl
    (by linarith only [hr, Real.pi_pos]) hr1 (by rw [sub_self, abs_zero]; positivity)
    (by rw [abs_zero]; positivity) (le_trans (by norm_num) hlow)
  exact ⟨f1, f2, r1, r2⟩

/-! ## The term -/

/-- The kernel, in the context `[t, i]`: `(h, l)`. -/
def rowKerIR (W : List (BitVec 64)) : Exp [.f64, .u32] (.tup [.f64, .f64]) :=
  .let_ (.shl (v# 1) 2)
  (.let_ (.ofBits64 (.table W (v# 0)))
  (.let_ (.ofBits64 (.table W (.iadd (v# 1) (.word 1#32))))
  (.let_ (.ofBits64 (.table W (.iadd (v# 2) (.word 2#32))))
  (.let_ (.ofBits64 (.table W (.iadd (v# 3) (.word 3#32))))
  (.let_ (.mul64 (v# 5) (v# 5))
  -- c: [c, s, pl, ph, sl, sh, j, t, i]
  (.let_ (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wkC2) (.f64 wkC1)) (.f64 wkC0))
  (.let_ (.fma64 (v# 1) (.fma64 (v# 1) (.f64 wkD2) (.f64 wkD1)) (.f64 wkD0))
  -- u: [u, d, c, s, pl, ph, sl, sh, j, t, i]
  (.let_ (.mul64 (v# 4) (v# 8))
  (.let_ (.fma64 (v# 5) (v# 9) (.neg64 (v# 0)))
  -- h: [h, u', u, d, c, s, pl, ph, sl, sh, j, t, i]
  (.let_ (.add64 (v# 8) (v# 1))
  (.let_ (.add64 (.sub64 (v# 9) (v# 0)) (v# 2))
    (.tcons (v# 1) (.tcons (.fma64 (v# 6) (.fma64 (v# 3) (v# 4) (.mul64 (v# 10) (v# 5)))
      (.add64 (.add64 (v# 0) (v# 9)) (.fma64 (v# 7) (v# 12) (v# 2)))) .tnil)))))))))))))

theorem rowKerIR_eval (W : List (BitVec 64)) (i : BitVec 32) (t : Binary64) :
    (rowKerIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t (.cons i .nil)) =
      ((rowKer W i t).1, (rowKer W i t).2, ()) := by
  simp only [rowKerIR, Exp.evalP, Env.get, rowKer, rowSide, rowPoly, rowW, BitVec.add_zero]

/-- The kernel as a call of `pi64_row` on `i` and `t`. -/
def rowCall {Γ : List Ty} (W : List (BitVec 64)) (i : Exp Γ .u32) (t : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.u32, .f64]) "pi64_row" .hot (rowKerIR W) (.tcons i (.tcons t .tnil))

theorem rowCall_eval {Γ : List Ty} (W : List (BitVec 64)) (i : Exp Γ .u32) (t : Exp Γ .f64)
    (ρ : Env Γ) : (rowCall W i t).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((rowKer W (i.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (t.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (rowKer W (i.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (t.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) :=
  rowKerIR_eval W _ _

end Mathri.Pi
