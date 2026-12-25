/-
Short kernels of the binary64 `sinpi` and `cospi` on the rows of `cr` (`Mathri.Pi.F64.Rows`), for low
accuracy in scalar code. With the row `S + S' ≈ sin a`, `P ≈ π·cos a`, the exact reduced argument `t` and
the leading coefficients of `Mathri.Pi.F64.RowKernel`:

    s = t·t;  u = P·t
    c = C0 [+ s·C1 [+ s·s·C2]];  d = D0 [+ s·D1 [+ s·s·D2]]
    y = S + fma(s, fma(u, d, S·c), m)

`m` is `u` with one or two coefficients (`2^25` and `2^7` ulps), and `fma(P, t, S')` with all three
(`2^2` ulps), so that only four roundings of the size of a unit are left.
-/
module

public import Mathri.Pi.F64.RowKernel
public import Mathri.Pi.F64.RowShell
import Mathri.Pi.F64.RowLowReal
import Mathri.F64.Err
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.Real Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- How many coefficients of each polynomial a kernel uses. -/
inductive LowDeg
  | one
  | two
  | three

/-! ## The program -/

/-- The two polynomials of `s = t²`. -/
def lowPoly : LowDeg → Binary64 → Binary64 × Binary64
  | .one, _ => (d64 wkC0, d64 wkD0)
  | .two, s => (ExecFloat.Binary.fma s (d64 wkC1) (d64 wkC0), ExecFloat.Binary.fma s (d64 wkD1) (d64 wkD0))
  | .three, s => rowPoly s

/-- The first-order part. -/
def lowLin : LowDeg → Binary64 → Binary64 → Binary64 → Binary64
  | .three, ph, t, sl => ExecFloat.Binary.fma ph t sl
  | _, ph, t, _ => ph * t

/-- The kernel at the table's row `i mod 256`. -/
def rowLow (n : LowDeg) (W : List (BitVec 64)) (i : BitVec 32) (t : Binary64) : Binary64 :=
  rowW W i 0#32 + ExecFloat.Binary.fma (t * t)
    (ExecFloat.Binary.fma (rowW W i 2#32 * t) (lowPoly n (t * t)).2 (rowW W i 0#32 * (lowPoly n (t * t)).1))
    (lowLin n (rowW W i 2#32) t (rowW W i 1#32))

/-! ## Its error -/

/-- The error of `t²·c ≈ cos(πt) - 1`, over `t²`. -/
noncomputable def lowγ : LowDeg → ℝ
  | .one => 407 / 100 / 2 ^ 16
  | .two => 134 / 100 / 2 ^ 32
  | .three => 77 / 10 * (1 / 9007199254740992)

/-- The error of `πt·t²·d ≈ sin(πt) - πt`, over `|πt|·t²`. -/
noncomputable def lowδ : LowDeg → ℝ
  | .one => 82 / 100 / 2 ^ 16
  | .two => 20 / 100 / 2 ^ 32
  | .three => 46 / 10 * (1 / 9007199254740992)

/-- The rounding error of the first-order part, in `|S|`. -/
noncomputable def lowB : LowDeg → ℝ
  | .three => 1 / 2 ^ 100
  | _ => 201 / 100 * (1 / 9007199254740992)

/-- What a kernel promises: `2^p` ulps. -/
def lowP : LowDeg → ℤ
  | .one => 25
  | .two => 7
  | .three => 2

/-- Polynomials near the exact one of three coefficients. -/
private theorem poly_near {t X c d γ δ : ℝ} (hX : X = t * t) (ht : |t| ≤ 1 / 256)
    (hc : |c - (X * (X * kC2 + kC1) + kC0)| ≤ γ - 77 / 10 * (1 / 9007199254740992))
    (hd : |d - (X * (X * kD2 + kD1) + kD0)| ≤ δ - 46 / 10 * (1 / 9007199254740992)) :
    |X * c - (Real.cos (t * Real.pi) - 1)| ≤ γ * X ∧
      |t * Real.pi * X * d - (Real.sin (t * Real.pi) - t * Real.pi)| ≤ δ * (|t * Real.pi| * X) := by
  have hX0 : 0 ≤ X := hX ▸ mul_self_nonneg t
  obtain ⟨h1, h2, -, -⟩ := rowPoly_real (c := X * (X * kC2 + kC1) + kC0) (d := X * (X * kD2 + kD1) + kD0)
    hX ht (by rw [sub_self, abs_zero]; positivity) (by rw [sub_self, abs_zero]; positivity)
  have k1 := pm (le_of_eq (abs_of_nonneg hX0)) hc
  have k2 := pm (le_of_eq (show |t * Real.pi * X| = |t * Real.pi| * X by rw [abs_mul, abs_of_nonneg hX0])) hd
  constructor
  · have := abs_add_le (X * (c - (X * (X * kC2 + kC1) + kC0)))
      (X * (X * (X * kC2 + kC1) + kC0) - (Real.cos (t * Real.pi) - 1))
    rw [show X * (c - (X * (X * kC2 + kC1) + kC0)) + (X * (X * (X * kC2 + kC1) + kC0) -
      (Real.cos (t * Real.pi) - 1)) = X * c - (Real.cos (t * Real.pi) - 1) by ring] at this
    linarith only [this, k1, h1]
  · have := abs_add_le (t * Real.pi * X * (d - (X * (X * kD2 + kD1) + kD0)))
      (t * Real.pi * X * (X * (X * kD2 + kD1) + kD0) - (Real.sin (t * Real.pi) - t * Real.pi))
    rw [show t * Real.pi * X * (d - (X * (X * kD2 + kD1) + kD0)) + (t * Real.pi * X * (X * (X * kD2 + kD1) + kD0) -
      (Real.sin (t * Real.pi) - t * Real.pi)) =
        t * Real.pi * X * d - (Real.sin (t * Real.pi) - t * Real.pi) by ring] at this
    linarith only [this, k2, h2]

theorem lowPoly_spec (n : LowDeg) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 256) :
    Fin64 (lowPoly n (t * t)).1 ∧ Fin64 (lowPoly n (t * t)).2 ∧
      |(val t * val t) * val (lowPoly n (t * t)).1 - (Real.cos (val t * Real.pi) - 1)| ≤
        lowγ n * (val t * val t) ∧
      |val t * Real.pi * (val t * val t) * val (lowPoly n (t * t)).2 -
          (Real.sin (val t * Real.pi) - val t * Real.pi)| ≤
        lowδ n * (|val t * Real.pi| * (val t * val t)) ∧
      |val (lowPoly n (t * t)).1| ≤ 494 / 100 ∧ |val (lowPoly n (t * t)).2| ≤ 16462 / 10000 := by
  have hX0 := mul_self_nonneg (val t)
  have hX1 : |val t * val t| ≤ 1 / 65536 := by
    rw [abs_mul]; exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have C0 := Near.of_val (of_decodes (w := wkC0) (q := kC0) (by decide +kernel))
  have D0 := Near.of_val (of_decodes (w := wkD0) (q := kD0) (by decide +kernel))
  have b0 : |(kC0 : ℝ)| ≤ 49349 / 10000 := by unfold kC0; push_cast; norm_num [abs_le]
  have b1 : |(kC1 : ℝ)| ≤ 4059 / 1000 := by unfold kC1; push_cast; norm_num [abs_le]
  have b2 : |(kC2 : ℝ)| ≤ 1336 / 1000 := by unfold kC2; push_cast; norm_num [abs_le]
  have a0 : |(kD0 : ℝ)| ≤ 16450 / 10000 := by unfold kD0; push_cast; norm_num [abs_le]
  have a1 : |(kD1 : ℝ)| ≤ 812 / 1000 := by unfold kD1; push_cast; norm_num [abs_le]
  have a2 : |(kD2 : ℝ)| ≤ 191 / 1000 := by unfold kD2; push_cast; norm_num [abs_le]
  have sum : ∀ {a b c A B C : ℝ}, |a| ≤ A → |b| ≤ B → |c| ≤ C → |a * b + c| ≤ A * B + C :=
    fun h1 h2 h3 => (abs_add_le _ _).trans (add_le_add (pm h1 h2) h3)
  have XX := pm hX1 hX1
  cases n with
  | three => exact rowPoly_spec ft ht
  | one =>
    have ec : |val (d64 wkC0) - kC0| ≤ 0 := C0.2
    have ed : |val (d64 wkD0) - kD0| ≤ 0 := D0.2
    have vc : val (d64 wkC0) = kC0 := sub_eq_zero.1 (abs_nonpos_iff.1 ec)
    have vd : val (d64 wkD0) = kD0 := sub_eq_zero.1 (abs_nonpos_iff.1 ed)
    refine ⟨C0.1, D0.1, ?_⟩
    change |val t * val t * val (d64 wkC0) - _| ≤ _ ∧ |val t * Real.pi * (val t * val t) * val (d64 wkD0) - _| ≤ _ ∧
      |val (d64 wkC0)| ≤ _ ∧ |val (d64 wkD0)| ≤ _
    rw [vc, vd]
    obtain ⟨h1, h2⟩ := poly_near (c := kC0) (d := kD0) (γ := lowγ .one) (δ := lowδ .one) rfl ht (by
        rw [show (kC0 : ℝ) - (val t * val t * (val t * val t * kC2 + kC1) + kC0) =
          -(val t * val t * (val t * val t * kC2 + kC1)) by ring, abs_neg]
        refine (pm hX1 (sum hX1 b2 b1)).trans ?_
        unfold lowγ; norm_num) (by
        rw [show (kD0 : ℝ) - (val t * val t * (val t * val t * kD2 + kD1) + kD0) =
          -(val t * val t * (val t * val t * kD2 + kD1)) by ring, abs_neg]
        refine (pm hX1 (sum hX1 a2 a1)).trans ?_
        unfold lowδ; norm_num)
    exact ⟨h1, h2, b0.trans (by norm_num), a0.trans (by norm_num)⟩
  | two =>
    have ns : Near (t * t) (val t * val t) (1 / 2 ^ 69) :=
      Near.mul (1 / 256) (1 / 256) (-15) ⟨ft, (by simp : |val t - val t| ≤ 0)⟩ ⟨ft, (by simp : |val t - val t| ≤ 0)⟩ ht ht
        (by norm_num) (by norm_num) (by norm_num)
    have C1 := Near.of_val (of_decodes (w := wkC1) (q := kC1) (by decide +kernel))
    have D1 := Near.of_val (of_decodes (w := wkD1) (q := kD1) (by decide +kernel))
    have m := sum hX1 b1 b0
    have k := sum hX1 a1 a0
    have nc := Near.fmaN false (1 / 65536) (4059 / 1000) (49350 / 10000) (-13) 3 ns C1 C0 hX1 b1
      (m.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (e := 1 / 2 ^ 50) (by norm_num)
    have nd := Near.fmaN false (1 / 65536) (812 / 1000) (16451 / 10000) (-15) 1 ns D1 D0 hX1 a1
      (k.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (e := 1 / 2 ^ 50) (by norm_num)
    have xc := nc.le (m.trans (by norm_num : _ ≤ (49350 / 10000 : ℝ)))
    have xd := nd.le (k.trans (by norm_num : _ ≤ (16451 / 10000 : ℝ)))
    refine ⟨nc.1, nd.1, ?_⟩
    change |val t * val t * val (F64.fmaN false (t * t) (d64 wkC1) (d64 wkC0)) - _| ≤ _ ∧
      |val t * Real.pi * (val t * val t) * val (F64.fmaN false (t * t) (d64 wkD1) (d64 wkD0)) - _| ≤ _ ∧
      |val (F64.fmaN false (t * t) (d64 wkC1) (d64 wkC0))| ≤ _ ∧
      |val (F64.fmaN false (t * t) (d64 wkD1) (d64 wkD0))| ≤ _
    obtain ⟨h1, h2⟩ := poly_near (c := val (F64.fmaN false (t * t) (d64 wkC1) (d64 wkC0)))
      (d := val (F64.fmaN false (t * t) (d64 wkD1) (d64 wkD0))) (γ := lowγ .two) (δ := lowδ .two) rfl ht (by
        refine (abs_sub_le _ (val t * val t * kC1 + kC0) _).trans ?_
        rw [show (val t * val t * kC1 + kC0 : ℝ) - (val t * val t * (val t * val t * kC2 + kC1) + kC0) =
          -(val t * val t * (val t * val t) * kC2) by ring, abs_neg]
        refine (add_le_add nc.2 (pm XX b2)).trans ?_
        unfold lowγ; norm_num) (by
        refine (abs_sub_le _ (val t * val t * kD1 + kD0) _).trans ?_
        rw [show (val t * val t * kD1 + kD0 : ℝ) - (val t * val t * (val t * val t * kD2 + kD1) + kD0) =
          -(val t * val t * (val t * val t) * kD2) by ring, abs_neg]
        refine (add_le_add nd.2 (pm XX a2)).trans ?_
        unfold lowδ; norm_num)
    exact ⟨h1, h2, xc.trans (by norm_num), xd.trans (by norm_num)⟩

/-- The first-order part. -/
private theorem lowLin_spec (n : LowDeg) {ph t sl sh : Binary64} {ρ S : ℝ} (f1 : Fin64 sl) (f2 : Fin64 ph) (ft : Fin64 t)
    (bp : |val ph| ≤ 4) (bt : |val t| ≤ 1) (bsl : |val sl| ≤ 1)
    (hsl : |val sl| ≤ 1 / 2 ^ 52 * |val sh|) (hsh : |val sh| ≤ (1 + 1 / 2 ^ 50) * |S|)
    (hpt : |val ph * val t| ≤ 10001 / 10000 * |ρ|) :
    Fin64 (lowLin n ph t sl) ∧ |val (lowLin n ph t sl)| ≤ 12 ∧
      |val (lowLin n ph t sl) - (val ph * val t + val sl)| ≤
        10002 / 10000 * (1 / 9007199254740992) * |ρ| + lowB n * |S| + 1 / 2 ^ 199 := by
  have hS0 := abs_nonneg S
  have hR0 := abs_nonneg ρ
  have mul : Fin64 (ph * t) ∧ |val (ph * t)| ≤ 12 ∧ |val (ph * t) - (val ph * val t + val sl)| ≤
      10002 / 10000 * (1 / 9007199254740992) * |ρ| + 201 / 100 * (1 / 9007199254740992) * |S| + 1 / 2 ^ 199 := by
    obtain ⟨f, e, b⟩ := rn_mul f2 ft bp bt (by norm_num)
    refine ⟨f, b.trans (by norm_num), ?_⟩
    rw [show val (ph * t) - (val ph * val t + val sl) = (val (ph * t) - val ph * val t) - val sl by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [weaken_η e, hsl, hsh, hpt, hS0, hR0]
  cases n with
  | one => exact mul
  | two => exact mul
  | three =>
    obtain ⟨f, e, b⟩ := rn_fma f2 ft f1 bp bt bsl (by norm_num)
    refine ⟨f, b.trans (by norm_num), ?_⟩
    change |val (ExecFloat.Binary.fma ph t sl) - _| ≤ _ + 1 / 2 ^ 100 * |S| + _
    have := abs_add_le (val ph * val t) (val sl)
    linarith only [weaken_η e, this, hsl, hsh, hpt, hS0, hR0]

/-- **The kernel's accuracy.** -/
theorem rowLow_acc (n : LowDeg) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) {i : BitVec 32} {K : ℤ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 256)
    {v : ℝ} (hv : v = Real.sin (K * Real.pi / 128 + val t * Real.pi)) (hlow : 1 / 2 ^ 61 ≤ |v|) :
    Acc64 (some (lowP n)) (rowLow n W i t) v := by
  obtain ⟨⟨f0, f1, f2, f3⟩, ⟨hSH, hSL, hsh0, -⟩, tS, -, hph, hpl, tP⟩ := row_spec hok hcr hW hi
  obtain ⟨fc, fd, kc, kd, bc, bd⟩ := lowPoly_spec n ft ht
  unfold rowLow
  generalize rowW W i 0#32 = sh at *
  generalize rowW W i 1#32 = sl at *
  generalize rowW W i 2#32 = ph at *
  generalize val (rowW W i 3#32) = pl at *
  generalize (lowPoly n (t * t)).1 = c at *
  generalize (lowPoly n (t * t)).2 = d at *
  have bt : |val t| ≤ 1 := ht.trans (by norm_num)
  have bsl : |val sl| ≤ 1 := by linarith only [hSL, hSH]
  have bc' : |val c| ≤ 5 := bc.trans (by norm_num)
  have bd' : |val d| ≤ 2 := bd.trans (by norm_num)
  obtain ⟨fs, es, bs⟩ := rn_mul ft ft bt bt (by norm_num)
  obtain ⟨fu, eu, bu⟩ := rn_mul f2 ft hph bt (by norm_num)
  obtain ⟨fg, eg, bg⟩ := rn_mul f0 fc hSH bc' (by norm_num)
  obtain ⟨ff, ef, bf⟩ := rn_fma fu fd fg bu bd' bg (by norm_num)
  obtain ⟨bsh, hpt⟩ : |val sh| ≤ (1 + 1 / 2 ^ 50) * |Real.sin (K * Real.pi / 128)| ∧
      |val ph * val t| ≤ 10001 / 10000 * |val t * Real.pi| := by
    refine ⟨(rowKer_parts rfl rfl rfl ht (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hSL tS
      (hpl.trans (by norm_num)) tP (weaken_η es) bc bd (weaken_η eu) rfl (h := val sh + val (ph * t))
      (by rw [sub_self, abs_zero]; positivity) rfl (weaken_η eg) (weaken_η ef)).1, ?_⟩
    have h1 := pm (le_of_eq (abs_of_pos Real.pi_pos)) (Real.abs_cos_le_one (K * Real.pi / 128))
    have h2 := abs_le_of_sub tP
    have h3 : |val ph| ≤ |val ph + pl| + |pl| := by
      have := abs_sub (val ph + pl) pl; rwa [add_sub_cancel_right] at this
    have h4 : |val ph| ≤ 10001 / 10000 * Real.pi := by linarith only [h1, h2, h3, hpl, Real.pi_gt_d6]
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right h4 (abs_nonneg (val t)); linarith only [this]
  obtain ⟨fm, bm, em⟩ := lowLin_spec n (ρ := val t * Real.pi) f1 f2 ft hph bt bsl hSL bsh hpt
  generalize lowLin n ph t sl = m at *
  obtain ⟨gl, el, bl⟩ := rn_fma fs ff fm bs bf bm (by norm_num)
  obtain ⟨gy, ey, -⟩ := rn_add f0 gl hSH bl (by norm_num)
  have hB : 0 ≤ lowB n ∧ lowB n ≤ 1 / 2 ^ 51 := by cases n <;> unfold lowB <;> norm_num
  have hγ : 0 ≤ lowγ n := by cases n <;> unfold lowγ <;> norm_num
  have hδ : 0 ≤ lowδ n := by cases n <;> unfold lowδ <;> norm_num
  have key := rowLow_real rfl rfl rfl ht (Real.abs_sin_le_one (K * Real.pi / 128))
    (Real.abs_cos_le_one (K * Real.pi / 128)) hSL tS hpl tP
    (weaken_η es) kc kd bc bd (weaken_η eu) (weaken_η eg) (weaken_η ef) (by norm_num) hB.2 em (weaken_η el)
  have hr : |val t * Real.pi| ≤ Real.pi / 256 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right ht Real.pi_pos.le; linarith only [this]
  have hX : val t * val t = (val t * Real.pi / Real.pi) * (val t * Real.pi / Real.pi) := by
    rw [mul_div_cancel_right₀ _ Real.pi_ne_zero]
  have hE : ∃ E : ℝ, (10002 / 10000 * (1 / 9007199254740992) + 164 / 100 * (1 / 9007199254740992)) * (102 / 100) +
      lowB n * (203 / 100) + lowγ n * (203 / 100 / 65536) + lowδ n * (102 / 100 / 65536) + 1 / 2 ^ 60 ≤ E ∧
      E ≤ 1 / 2 ^ 10 ∧ E + 1002 / 1000 * (1 / 9007199254740992) ≤ 2 ^ lowP n * 2 ^ (-53 : ℤ) := by
    cases n
    · exact ⟨2 * 10 ^ 7 / 2 ^ 53, by unfold lowB lowγ lowδ; norm_num, by norm_num, by unfold lowP; norm_num⟩
    · exact ⟨120 / 2 ^ 53, by unfold lowB lowγ lowδ; norm_num, by norm_num, by unfold lowP; norm_num⟩
    · exact ⟨29 / 10 / 2 ^ 53, by unfold lowB lowγ lowδ; norm_num, by norm_num, by unfold lowP; norm_num⟩
  obtain ⟨E, h1, h2, h3⟩ := hE
  refine ⟨gy, ?_⟩
  have := (rowLow_rel hX hr hγ hδ (by norm_num) hB.1 hv hlow key h1 h2 (weaken_η ey)).1
  refine this.trans ((mul_le_mul_of_nonneg_right h3 (abs_nonneg v)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ulp_ge v) (two_zpow_pos _).le

/-! ## The term -/

/-- The two polynomials at the term `s`. -/
def lowPolyIR {Γ : List Ty} (s : Exp Γ .f64) : LowDeg → Exp Γ .f64 × Exp Γ .f64
  | .one => (.f64 wkC0, .f64 wkD0)
  | .two => (.fma64 s (.f64 wkC1) (.f64 wkC0), .fma64 s (.f64 wkD1) (.f64 wkD0))
  | .three => (.fma64 s (.fma64 s (.f64 wkC2) (.f64 wkC1)) (.f64 wkC0),
      .fma64 s (.fma64 s (.f64 wkD2) (.f64 wkD1)) (.f64 wkD0))

/-- The first-order part in the context `[u, s, ph, sh, j, t, i]`. -/
def lowLinIR (W : List (BitVec 64)) : LowDeg → Exp [.f64, .f64, .f64, .f64, .u32, .f64, .u32] .f64
  | .three => .fma64 (v# 2) (v# 5) (.ofBits64 (.table "" W (.iadd (v# 4) (.word 1#32))))
  | _ => v# 0

/-- The kernel in the context `[t, i]`. -/
def rowLowIR (n : LowDeg) (W : List (BitVec 64)) : Exp [.f64, .u32] .f64 :=
  .note (.rem "The row of i, high parts: sh = sin(i*pi/128) and ph = pi*cos(i*pi/128).") <|
  .let_ "j" (.shl (v# 1) 2) <|
  .let_ "sh" (.ofBits64 (.table "" W (v# 0))) <|
  .let_ "ph" (.ofBits64 (.table "" W (.iadd (v# 1) (.word 2#32)))) <|
  .note (.rem "\nsh + ph*t + s*(sh*c + u*d), with u = ph*t, s = t^2 and") <|
  .note (.rem "cos(pi*t) = 1 + s*c, sin(pi*t) = pi*t*(1 + s*d).") <|
  .let_ "s" (.mul64 (v# 3) (v# 3)) <|
  .let_ "u" (.mul64 (v# 1) (v# 4)) <|
  .add64 (v# 3) (.fma64 (v# 1) (.fma64 (v# 0) (lowPolyIR (v# 1) n).2 (.mul64 (v# 3) (lowPolyIR (v# 1) n).1))
    (lowLinIR W n))

theorem rowLowIR_eval (n : LowDeg) (W : List (BitVec 64)) (i : BitVec 32) (t : Binary64) :
    (rowLowIR n W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t (.cons i .nil)) = rowLow n W i t := by
  cases n <;> simp only [rowLowIR, lowPolyIR, lowLinIR, Exp.evalP, Env.get, rowLow, lowPoly, lowLin, rowPoly,
    rowW, BitVec.add_zero]

/-- The kernel as a call of `cname` on `i` (or `i + 64`, for `cospi`) and `t`, in the context of
`rowShellIR`. -/
def rowLowCall (n : LowDeg) (W : List (BitVec 64)) (cos : Bool) (cname : String) :
    Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .call (ps := [.u32, .f64]) (params := ["i", "t"]) cname .hot (rowLowIR n W)
    (.tcons (if cos then .iadd (v# 0) (.word 64#32) else v# 0) (.tcons (v# 1) .tnil))

theorem rowLowCall_eval (n : LowDeg) (W : List (BitVec 64)) (cos : Bool) (cname : String) (i : BitVec 32)
    (t kf : Binary64) (ax ux : BitVec 64) (x : Binary64) :
    (rowLowCall n W cos cname).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) =
    rowLow n W (if cos then i + 64#32 else i) t := by
  cases cos <;> exact rowLowIR_eval n W _ _

/-! ## The program -/

/-- `sinpi` or `cospi` on the kernel; outside `2^-60 ≤ |x| < 2^43` it calls `slow`. -/
def rowLowFn (n : LowDeg) (W : List (BitVec 64)) (cos : Bool) (cname : String) (slow : Fn1D)
    (sname name : String) : Fn1D :=
  rowShellFn cos (rowLowCall n W cos cname) slow sname name .dontCare

theorem rowLowFn_spec (n : LowDeg) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (cos : Bool) (cname : String) {slow : Fn1D}
    (hs : PiSpec64 (ppFnOf cos) slow.run (some (lowP n))) (sname name : String) :
    PiSpec64 (ppFnOf cos) (rowLowFn n W cos cname slow sname name).run (some (lowP n)) :=
  rowFn_spec (R := fun _ i t => rowLow n W (if cos then i + 64#32 else i) t)
    (fun i t kf ax ux x => rowLowCall_eval n W cos cname i t kf ax ux x)
    (fun _ _ _ hi ft ht _ hv hlow => rowLow_acc n hok hcr hW hi ft ht hv hlow) hs sname name

end Mathri.Pi
