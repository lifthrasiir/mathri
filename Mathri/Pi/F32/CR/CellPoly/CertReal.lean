/-
What the checks of `Mathri.Pi.F32.CR.CellPoly.CertDefs` say about real numbers.

* `CellAt V b`: `V`, widened by `b`, lies strictly inside one cell of the 25-bit grid
  (`Mathri.F32.g25`); `cellAt_scale`: so does `2^e·V`, widened by `2^e·b`, above `2^-126`;
  `CellV β V`: the claim of the axioms for an input that is not listed.
* `RotCellOK.cell`, `TnCellOK.cell`: a lane of a region outside its listed lanes.
* `near_sound`: a listed input lies, with no margin, inside its listed cell.
* `dir_hit`, `mode_hit`, `noHit23_ne`, `mult_hit`: an input whose reduced argument is that of a
  listed input is listed.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.CertDefs
public import Mathri.Pi.F32.CR.CellPoly.CertLaneRotReal
public import Mathri.Pi.F32.CR.CellPoly.CertLaneTnReal
public import Mathri.Pi.F32.CR.TMDPiLanes
public import Mathri.Pi.F32.CR.TMDTanLanes
public import Mathri.F32.Grid
import Mathri.F32.Interval
import Mathri.F32.Hard
import all Mathri.Pi.F32.CR.TMDPiLanes
import Mathri.F32.ScaleCellReal

@[expose] public section

namespace Mathri.Pi.F32.CR.CellPoly

open _root_.Real Mathri.F32 Mathri.LaneGeo Mathri.Pi.F32.CR FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.CellPoly (g25Q g25Q_eq)

/-! ## Cells -/

/-- `V`, widened by `b`, lies strictly inside one cell of the 25-bit grid. -/
def CellAt (V b : ℝ) : Prop := ∃ n : ℕ, g25 n < V - b ∧ V + b < g25 (n + 1)

/-- **A cell scaled by `2^e`**, above `2^-126` before and after. -/
theorem cellAt_scale {V b : ℝ} (h : CellAt V b) (hb : 0 ≤ b) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ V - b)
    (e : ℤ) (h2 : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ e * (V - b)) : CellAt (2 ^ e * V) (2 ^ e * b) := by
  obtain ⟨n, hn1, hn2⟩ := h
  obtain ⟨N, K, hK, hN, hKN, -, hg⟩ := g25_scale n
  have e0 := hg 0 (by norm_num) (by omega)
  have e1 := hg 1 (by norm_num) (by omega)
  rw [Nat.add_zero] at e0
  rw [e0] at hn1
  rw [e1] at hn2
  push_cast at hn1 hn2
  have hp : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have hpe : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have ez : ∀ a b : ℤ, (2 : ℝ) ^ (a + b) = 2 ^ a * 2 ^ b := fun a b => zpow_add₀ (by norm_num) a b
  have e24 : (2 : ℝ) ^ (24 : ℤ) = 2 ^ 24 := by norm_num
  have e25 : (2 : ℝ) ^ (25 : ℤ) = 2 ^ 25 := by norm_num
  have hN24 : 2 ^ 24 ≤ N := by
    rcases hKN with hK1 | h
    · by_contra hc; push Not at hc
      have hN1 : (N : ℝ) + 1 ≤ 2 ^ 24 := by
        have : N + 1 ≤ 2 ^ 24 := hc
        exact_mod_cast this
      have : ((N : ℝ) + 1) * 2 ^ K ≤ 2 ^ (-126 : ℤ) := by
        have e126 : (2 : ℝ) ^ (-126 : ℤ) = 2 ^ 24 * 2 ^ (-150 : ℤ) := by norm_num
        rw [hK1, e126]
        exact mul_le_mul_of_nonneg_right hN1 (zpow_pos (by norm_num) _).le
      linarith only [this, hn2, h1, hb]
    · exact h
  have hN24r : (2 : ℝ) ^ 24 ≤ N := by exact_mod_cast hN24
  have hN25r : (N : ℝ) + 1 ≤ 2 ^ 25 := by
    have : N + 1 ≤ 2 ^ 25 := hN
    exact_mod_cast this
  have hKe : -150 ≤ K + e := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (K + e + 25) ≤ 2 ^ (-126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [ez, ez, e25] at this
    have hlt : 2 ^ e * (V - b) < 2 ^ e * (((N : ℝ) + 1) * 2 ^ K) :=
      mul_lt_mul_of_pos_left (by linarith only [hn2, hb]) hpe
    have hle : 2 ^ e * (((N : ℝ) + 1) * 2 ^ K) ≤ 2 ^ K * 2 ^ e * 2 ^ 25 := by
      have := mul_le_mul_of_nonneg_right hN25r (mul_pos hp hpe).le
      linarith only [this]
    linarith only [this, hlt, hle, h2]
  refine ⟨cellIdx (K + e) N, ?_⟩
  have c1 : (N : ℝ) * 2 ^ (K + e) < 2 ^ e * V - 2 ^ e * b := by
    rw [ez, ← mul_sub]
    have := mul_lt_mul_of_pos_right hn1 hpe
    linarith only [this]
  have c2 : 2 ^ e * V + 2 ^ e * b < ((N : ℝ) + 1) * 2 ^ (K + e) := by
    rw [ez, ← mul_add]
    have := mul_lt_mul_of_pos_right hn2 hpe
    linarith only [this]
  have g1 : (2 : ℝ) ^ (K + e + 24) ≤ 2 ^ e * V + 2 ^ e * b := by
    rw [ez, ez, e24]
    have : (2 : ℝ) ^ 24 * 2 ^ K * 2 ^ e ≤ N * 2 ^ K * 2 ^ e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN24r hp.le) hpe.le
    have h3 := mul_lt_mul_of_pos_right hn1 hpe
    nlinarith only [this, h3, hb, hpe]
  have g2 : 2 ^ e * V - 2 ^ e * b < (2 : ℝ) ^ (K + e + 25) := by
    rw [ez, ez, e25]
    have : ((N : ℝ) + 1) * 2 ^ K * 2 ^ e ≤ 2 ^ 25 * 2 ^ K * 2 ^ e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN25r hp.le) hpe.le
    have h3 := mul_lt_mul_of_pos_right hn2 hpe
    nlinarith only [this, h3, hb, hpe]
  exact g25_of_mult hKe c1 c2 (Or.inr g1) g2

/-! ## The claim of the axioms -/

/-- The claim of the axioms for a value `V` with no listed cell, margin `β·|V|`. -/
def CellV (β V : ℝ) : Prop := CellAt |V| (β * |V|)

theorem CellV.neg {β V : ℝ} (h : CellV β V) : CellV β (-V) := by
  unfold CellV at h ⊢; rwa [abs_neg]

theorem cellAt_mono {X c Y d : ℝ} (h : CellAt X c) (h1 : X - c ≤ Y - d) (h2 : Y + d ≤ X + c) :
    CellAt Y d := by
  obtain ⟨n, a, b⟩ := h
  exact ⟨n, by linarith only [a, h1], by linarith only [b, h2]⟩

/-! ## Grid helpers (copies of `Mathri.Pi.F32.CR.TMDPiCore`, `TMDPi`, which import the old certificates) -/

theorem mant_of {r : ℝ} (hg : OnGrid r) {E : ℤ} (h1 : (2 : ℝ) ^ E ≤ r) (h2 : r < 2 ^ (E + 1)) :
    ∃ M : ℕ, r = M * 2 ^ (E - 23) ∧ 2 ^ 23 ≤ M ∧ M < 2 ^ 24 := by
  have hr : 0 < r := lt_of_lt_of_le (zpow_pos (by norm_num) _) h1
  obtain ⟨n, hn⟩ := exists_int_of_le hg E (by rwa [abs_of_pos hr])
  have hp : (0 : ℝ) < 2 ^ (E - 23) := zpow_pos (by norm_num) _
  have eE : (2 : ℝ) ^ E = 2 ^ 23 * 2 ^ (E - 23) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have eE1 : (2 : ℝ) ^ (E + 1) = 2 ^ 24 * 2 ^ (E - 23) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  rw [hn, eE] at h1
  rw [hn, eE1] at h2
  have a1 : (2 : ℝ) ^ 23 ≤ n := le_of_mul_le_mul_right h1 hp
  have a2 : (n : ℝ) < 2 ^ 24 := lt_of_mul_lt_mul_right h2 hp.le
  have b1 : (2 : ℤ) ^ 23 ≤ n := by exact_mod_cast a1
  have b2 : n < (2 : ℤ) ^ 24 := by exact_mod_cast a2
  refine ⟨n.toNat, ?_, by omega, by omega⟩
  rw [hn]; congr 1
  have : ((n.toNat : ℤ) : ℝ) = n := by rw [Int.toNat_of_nonneg (by omega)]
  rw [← this]; rfl

theorem mant_div {a : ℝ} (hg : OnGrid a) (k : ℕ) (h1 : (2 : ℝ) ^ ((23 : ℤ) - k) ≤ a)
    (h2 : a < 2 ^ ((23 : ℤ) - k + 1)) : ∃ M : ℕ, a = M / 2 ^ k ∧ 2 ^ 23 ≤ M ∧ M < 2 ^ 24 := by
  obtain ⟨M, hM, hM1, hM2⟩ := mant_of hg h1 h2
  refine ⟨M, ?_, hM1, hM2⟩
  rw [hM, show (23 : ℤ) - k - 23 = -(k : ℤ) by ring, zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem int_mult {a : ℝ} (hg : OnGrid a) (h1 : 1 ≤ a) : ∃ m : ℕ, a = m / 2 ^ 23 := by
  obtain ⟨n, hn⟩ := exists_int_of_le hg 0 (by rw [abs_of_pos (by linarith only [h1]), zpow_zero]; exact h1)
  have hp : (0 : ℝ) < 2 ^ ((0 : ℤ) - 23) := zpow_pos (by norm_num) _
  have hn0 : 0 ≤ n := by
    by_contra hc; push Not at hc
    have : (n : ℝ) * 2 ^ ((0 : ℤ) - 23) < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hc) hp
    linarith only [this, hn, h1]
  refine ⟨n.toNat, ?_⟩
  have em : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn0
  rw [hn, em, show (0 : ℤ) - 23 = -((23 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
    div_eq_mul_inv]

theorem onGrid_frac {n k : ℕ} (hn : n < 2 ^ 24) (hk : k ≤ 149) : OnGrid ((n : ℝ) / 2 ^ k) := by
  refine ⟨n, -(k : ℤ), ?_, ?_, by omega⟩
  · rw [zpow_neg, zpow_natCast, div_eq_mul_inv]; push_cast; ring
  · have : (n : ℤ) < 2 ^ 24 := by exact_mod_cast hn
    rw [abs_of_nonneg (by positivity)]; exact this

theorem sin_ge (r : ℝ) (h0 : 0 ≤ r) (h2 : r ≤ 1 / 2) : 2 * r ≤ sin (π * r) := by
  have := mul_le_sin (x := π * r) (by positivity) (by nlinarith only [h2, pi_pos])
  have e : 2 / π * (π * r) = 2 * r := by field_simp
  linarith only [this, e]

/-- `sin y ≥ y - (c^2/6 + c^3/16)·y` for `0 ≤ y ≤ c ≤ 1`. -/
theorem sin_lo {y c : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ c) (hc : c ≤ 1) :
    y - (c ^ 2 / 6 + c ^ 3 / 16) * y ≤ sin y := by
  have hy1 : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith only [hy, hc]
  have sb := (abs_le.1 (sin_bound hy1)).1
  rw [abs_of_nonneg hy0] at sb
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy 2) hy0
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy 4) hy0
  have hc0 : 0 ≤ c := hy0.trans hy
  have hc43 : c ^ 4 ≤ c ^ 3 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hc
  have h4' := mul_le_mul_of_nonneg_left hc43 hy0
  have e3 : y ^ 3 = y * y ^ 2 := by ring
  have e5 : y ^ 5 = y * y ^ 4 := by ring
  have : y ^ 5 / 100 ≤ y * c ^ 3 / 16 := by
    rw [e5]; nlinarith only [h4, h4', hy0, mul_nonneg hy0 (pow_nonneg hc0 3)]
  nlinarith only [sb, e3, h2, this]

/-! ## Regions of rotations -/

/-- **The constants of a region** (`Mathri.Pi.F32.CR.piConst`). -/
private theorem rotConst {R : RegionR} {sw : Bool} {s n0 kp kn : ℕ} {hh : ℕ → Bool}
    (h : RotCellOK R sw s n0 kp kn hh) :
    ConstEncR R.C.P R.cs R.st0 R.c (2 ^ kn / 2 ^ kp) (phi0 sw s n0) (π / 2 ^ s) := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := trigPiSt_sound h.st0
  have e : ∀ X : ℝ, 2 ^ 96 * 2 ^ kn / 2 ^ kp * X = 2 ^ R.C.P * ((2 ^ kn / 2 ^ kp) * X) := by
    intro X; rw [h.P]; ring
  simp only [e] at a1 a2 a3 a4
  refine ⟨by positivity, a5, by positivity, fun i hi => ?_, ?_, a1, a2, a3, a4⟩
  · have := trigPiListOK_sound h.cs i hi
    rw [h.P]
    convert this using 2; push_cast; ring
  · have := trigPiQ_sound h.c
    rw [h.P]
    convert this using 1; push_cast; ring

/-- **A lane of a region of rotations** outside its listed lanes: `V = sin(φ0 + J·d)`, widened by
`b ≤ K/2^60·V`, lies strictly inside one cell. -/
theorem RotCellOK.cell {R : RegionR} {sw : Bool} {s n0 kp kn : ℕ} {hh : ℕ → Bool}
    (h : RotCellOK R sw s n0 kp kn hh) {J : ℕ} (hJ : J < R.nb * 2 ^ R.cs.length) (hJh : J ∉ R.hard)
    (hμ : phi0 sw s n0 + J * (π / 2 ^ s) ≤ π / 2) {b : ℝ} (hb0 : 0 ≤ b)
    (hbK : b ≤ R.C.K / 2 ^ 60 * sin (phi0 sw s n0 + J * (π / 2 ^ s))) :
    CellAt (sin (phi0 sw s n0 + J * (π / 2 ^ s))) b := by
  have hV : sin (phi0 sw s n0 + J * (π / 2 ^ s)) = (2 ^ kn / 2 ^ kp : ℝ) *
      sin (phi0 sw s n0 + J * (π / 2 ^ s)) * 2 ^ ((R.st0.E : ℤ) - 150) := by
    have hE := h.E0
    have e : (2 : ℝ) ^ ((R.st0.E : ℤ) - 150) = 2 ^ kp / 2 ^ kn := by
      rw [show ((R.st0.E : ℤ) - 150) = (kp : ℤ) - kn by omega, zpow_sub₀ (by norm_num)]
      simp
    rw [e]; field_simp
  exact RegionR.cell h.ok h.parts (rotConst h) hJ hJh hμ hV hb0 (by rw [h.M]; exact hbK)

/-! ## Regions of `tan` and of the identity -/

/-- The start and the step of a region, and the value of its lanes (`TanOK.setup`). -/
private theorem TnCellOK.setup {R : RegionTn} {s n0 cnt e0 E : ℕ} {lin : Bool} {hh : ℕ → Bool}
    (h : TnCellOK R s n0 cnt e0 E lin hh) :
    ∃ d : ℝ, UEnc R.G (2 ^ R.G.L * d) ∧
      TnEnc R.C R.G (Real.pi * (n0 / 2 ^ s)) (R.parts.getD 0 (0, 0, (0, 0))).2.2 ∧
      ∀ J < cnt, R.val (Real.pi * (n0 / 2 ^ s)) d J = tanV lin e0 s (n0 + J) := by
  have he := (tncfgOK_facts (RegionTn.cellCfg h.ok)).2.2.2.2.2.2
  have h0 : TnEnc R.C R.G (Real.pi * (n0 / 2 ^ s)) (R.parts.getD 0 (0, 0, (0, 0))).2.2 := by
    obtain ⟨q, hq⟩ := h.start
    unfold startOK at hq
    cases hl : R.G.lin
    · rw [hl] at hq
      exact tnEnc_of_q (C := R.C) (G := R.G) (s := s) (n := n0) hl he hq
    · rw [hl] at hq
      exact tnEnc_of_l (C := R.C) (G := R.G) (s := s) (n := n0) hl he hq
  have hv : ∀ d : ℝ, ∀ J : ℕ, (J : ℝ) * d = Real.pi * (J / 2 ^ s) →
      R.val (Real.pi * (n0 / 2 ^ s)) d J = tanV lin e0 s (n0 + J) := by
    intro d J hJ
    unfold RegionTn.val tanV
    rw [h.hlin, h.he0, hJ]; push_cast; ring_nf
  rcases h.geo with hg | ⟨hu, hc⟩
  · exact ⟨Real.pi / 2 ^ s, uenc_of_geo hg, h0, fun J _ => hv _ J (by ring)⟩
  · refine ⟨0, uenc_zero hu, h0, fun J hJ => hv _ J ?_⟩
    obtain rfl : J = 0 := by omega
    simp

/-- **A lane of a region of `tan` or the identity** outside its listed lanes:
`V = f(π·(n0 + J)·2^-s)/2^e0`, widened by `b ≤ K/2^60·V`, lies strictly inside one cell. -/
theorem TnCellOK.cell {R : RegionTn} {s n0 cnt e0 E : ℕ} {lin : Bool} {hh : ℕ → Bool}
    (h : TnCellOK R s n0 cnt e0 E lin hh) {J : ℕ} (hJ : J < cnt) (hJh : J ∉ R.hard) {b : ℝ}
    (hb0 : 0 ≤ b) (hbK : b ≤ R.C.K / 2 ^ 60 * tanV lin e0 s (n0 + J)) :
    CellAt (tanV lin e0 s (n0 + J)) b := by
  obtain ⟨d, hU, h0, hv⟩ := h.setup
  have := RegionTn.cell (d := d) h.ok hU h0 (by rw [h.lanes]; exact hJ) hJh hb0
    (by rw [hv J hJ, h.hM]; exact hbK)
  rw [hv J hJ] at this
  exact this

/-! ## The listed inputs -/

/-- The function of `fn`: `sin` (`0`), `cos` (`1`), `tan`. -/
noncomputable def fnF : ℕ → ℝ → ℝ
  | 0 => sin
  | 1 => cos
  | _ => tan

/-- `|f(π·(k ± t))| = |f(πt)|`. -/
private theorem abs_fnF (fn k : ℕ) (neg : Bool) (t : ℝ) :
    |fnF fn (π * (if neg then (k : ℝ) - t else k + t))| = |fnF fn (π * t)| := by
  have ex : π * (if neg then (k : ℝ) - t else k + t) =
      (if neg then -(π * t) else π * t) + k * π := by
    split_ifs <;> ring
  rw [ex]
  have hs : ∀ y : ℝ, |sin (y + k * π)| = |sin y| := fun y => by
    rw [sin_antiperiodic.add_nat_mul_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hc : ∀ y : ℝ, |cos (y + k * π)| = |cos y| := fun y => by
    rw [cos_antiperiodic.add_nat_mul_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have ht : ∀ y : ℝ, tan (y + k * π) = tan y := fun y => tan_periodic.nat_mul k y
  match fn with
  | 0 => simp only [fnF]; rw [hs]; split_ifs <;> simp [sin_neg, abs_neg]
  | 1 => simp only [fnF]; rw [hc]; split_ifs <;> simp [cos_neg]
  | n + 2 => simp only [fnF]; rw [ht]; split_ifs <;> simp [tan_neg, abs_neg]

/-- The value of a passing cell lies in it. -/
private theorem ncell_val {fn : ℕ} {c : NCell}
    (hq : trigPiOK 96 c.s c.n 0 c.kn c.q.cLo c.q.cHi c.q.sLo c.q.sHi = true)
    (h : ncellVal fn c = true) :
    g25 c.c < |fnF fn (π * (c.n / 2 ^ c.s))| ∧ |fnF fn (π * (c.n / 2 ^ c.s))| < g25 (c.c + 1) := by
  obtain ⟨c1, c2, s1, s2, -⟩ := trigPiOK_sound hq
  set θ := π * ((c.n : ℝ) / 2 ^ c.s)
  have eS : (2 : ℝ) ^ 96 * 2 ^ c.kn / 2 ^ 0 = 2 ^ (96 + c.kn) := by rw [pow_add]; simp
  rw [eS] at c1 c2 s1 s2
  have hP : (0 : ℝ) < 2 ^ (96 + c.kn) := by positivity
  have g0 : ∀ m, 0 ≤ g25 m := fun m => by
    unfold g25; split_ifs <;> positivity
  have cast : ∀ {a : ℚ} {b : ℕ}, a < b → ((a : ℚ) : ℝ) < b := fun h => by exact_mod_cast h
  have cast' : ∀ {a : ℕ} {b : ℚ}, (a : ℚ) < b → (a : ℝ) < ((b : ℚ) : ℝ) := fun h => by
    exact_mod_cast h
  match fn with
  | 0 =>
    simp only [ncellVal, Bool.and_eq_true, decide_eq_true_eq] at h
    have a1 := cast h.1
    have a2 := cast' h.2
    push_cast at a1 a2
    rw [g25Q_eq] at a1 a2
    have hs : g25 c.c < sin θ := by nlinarith only [a1, s1, hP]
    rw [fnF, abs_of_pos (lt_of_le_of_lt (g0 _) hs)]
    exact ⟨hs, by nlinarith only [a2, s2, hP]⟩
  | 1 =>
    simp only [ncellVal, Bool.and_eq_true, decide_eq_true_eq] at h
    have a1 := cast h.1
    have a2 := cast' h.2
    push_cast at a1 a2
    rw [g25Q_eq] at a1 a2
    have hs : g25 c.c < cos θ := by nlinarith only [a1, c1, hP]
    rw [fnF, abs_of_pos (lt_of_le_of_lt (g0 _) hs)]
    exact ⟨hs, by nlinarith only [a2, c2, hP]⟩
  | n + 2 =>
    simp only [ncellVal, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
    obtain ⟨⟨hc0, h1⟩, h2⟩ := h
    have a1 : (g25 c.c : ℝ) * c.q.cHi < c.q.sLo := by
      have := cast h1; push_cast at this; rwa [g25Q_eq] at this
    have a2 : (c.q.sHi : ℝ) < g25 (c.c + 1) * c.q.cLo := by
      have := cast' h2; push_cast at this; rwa [g25Q_eq] at this
    have hc0' : (0 : ℝ) < c.q.cLo := by exact_mod_cast hc0
    have hcos : 0 < cos θ := by nlinarith only [hc0', c1, hP]
    have hg := g0 c.c
    have hg1 := g0 (c.c + 1)
    have b1 : g25 c.c * (2 ^ (96 + c.kn) * cos θ) < 2 ^ (96 + c.kn) * sin θ := by
      nlinarith only [a1, c2, s1, hg]
    have b2 : 2 ^ (96 + c.kn) * sin θ < g25 (c.c + 1) * (2 ^ (96 + c.kn) * cos θ) := by
      nlinarith only [a2, c1, s2, hg1]
    have ht1 : g25 c.c < tan θ := by
      rw [tan_eq_sin_div_cos, lt_div_iff₀ hcos]; nlinarith only [b1, hP]
    have ht2 : tan θ < g25 (c.c + 1) := by
      rw [tan_eq_sin_div_cos, div_lt_iff₀ hcos]; nlinarith only [b2, hP]
    show g25 c.c < |tan θ| ∧ |tan θ| < g25 (c.c + 1)
    rw [abs_of_pos (lt_of_le_of_lt hg ht1)]
    exact ⟨ht1, ht2⟩

/-- **A listed input**, checked alone: `|f(πa)|` lies inside its listed cell. -/
theorem near_sound {fn : ℕ} {near : List (ℕ × ℕ)} {cells : List NCell}
    (hok : nearOK fn near cells = true) (x : Binary32) {n : ℕ}
    (hl : near.lookup (ExecFloat.Binary.toNatBits x) = some n) :
    g25 n < |fnF fn (π * val x)| ∧ |fnF fn (π * val x)| < g25 (n + 1) := by
  simp only [nearOK, Bool.and_eq_true] at hok
  obtain ⟨hc, hcov⟩ := hok
  have hm := List.all_eq_true.1 hcov _ (lookup_mem hl)
  obtain ⟨c, hcm, hcw⟩ := List.any_eq_true.1 hm
  have hcw : c.w = ExecFloat.Binary.toNatBits x := by simpa using hcw
  have h := List.all_eq_true.1 hc c hcm
  simp only [ncellOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hd, hn⟩, hq⟩, hv⟩ := h
  have hcn : c.c = n := by rw [hcw, hl] at hn; exact (Option.some.inj hn).symm
  have hx : x = ExecFloat.Binary.ofNatBits c.w := by rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
  have hval : val x = c.k + (if c.neg then -1 else 1) * ((c.n : ℝ) / 2 ^ c.s) := by
    rw [hx, (of_decodes hd).2]; unfold NCell.x; split_ifs <;> push_cast <;> ring
  have e : π * val x = π * (if c.neg then (c.k : ℝ) - c.n / 2 ^ c.s else c.k + c.n / 2 ^ c.s) := by
    rw [hval]; split_ifs <;> ring
  rw [e, abs_fnF, ← hcn]
  exact ncell_val hq hv

/-! ## Reduced arguments -/

/-- An input of value `v` is listed if `listedAt` holds for `v`. -/
theorem listed_of {near : List (ℕ × ℕ)} {w : ℕ} {v : ℚ} (h : listedAt near w v = true)
    (x : Binary32) (hx : Fin32 x) (h0 : 0 < val x) (hv : val x = v) :
    (near.lookup (ExecFloat.Binary.toNatBits x)).isSome = true := by
  simp only [listedAt, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hw, hl⟩, hd⟩ := h
  obtain ⟨hf, hvw⟩ := of_decodes hd
  have hb := bits_lt32 w (by omega)
  have h0' : 0 < val (ExecFloat.Binary.ofNatBits w : Binary32) := by rw [hvw, ← hv]; exact h0
  have s1 := (word_pos hx h0).2
  have s2 := (word_pos hf h0').2
  have heq : ExecFloat.Binary.toNatBits x = w := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) w with hlt | heq | hgt
    · rw [← hb] at hlt
      have := (val_eq_wordVal hx (by omega)).symm ▸ (val_eq_wordVal hf (by omega)).symm ▸
        wordVal_lt hlt
      rw [hvw, ← hv] at this; exact absurd this (lt_irrefl _)
    · exact heq
    · rw [← hb] at hgt
      have := (val_eq_wordVal hx (by omega)).symm ▸ (val_eq_wordVal hf (by omega)).symm ▸
        wordVal_lt hgt
      rw [hvw, ← hv] at this; exact absurd this (lt_irrefl _)
  rw [heq]; exact hl

/-- `dirOK`: an input `n·2^-s` of `L` is listed. -/
theorem dir_hit {near L : List (ℕ × ℕ)} (h : dirOK near L = true) (x : Binary32) (hx : Fin32 x)
    (h0 : 0 < val x) {p : ℕ × ℕ} (hp : p ∈ L) (hv : val x = p.1 / 2 ^ p.2) :
    (near.lookup (ExecFloat.Binary.toNatBits x)).isSome = true :=
  listed_of (List.all_eq_true.1 h p hp) x hx h0 (by rw [hv]; push_cast; ring)

/-- `modeOK`: an input `M·2^-k = C·2^-k ± n·2^-s`, `n·2^-s` of `L`, is listed. -/
theorem mode_hit {near L : List (ℕ × ℕ)} {k C : ℕ} {plus : Bool} (h : modeOK near L k C plus = true)
    (x : Binary32) (hx : Fin32 x) (h0 : 0 < val x) {M : ℕ} (hv : val x = M / 2 ^ k) (h1 : 2 ^ 23 ≤ M)
    (h2 : M < 2 ^ 24) {p : ℕ × ℕ} (hp : p ∈ L)
    (he : (M : ℝ) / 2 ^ k = C / 2 ^ k + (if plus then 1 else -1) * (p.1 / 2 ^ p.2)) :
    (near.lookup (ExecFloat.Binary.toNatBits x)).isSome = true := by
  have hu : (0 : ℝ) < 2 ^ k := by positivity
  have hw : (0 : ℝ) < 2 ^ p.2 := by positivity
  have hY : modeY k C plus p = M * 2 ^ p.2 := by
    cases plus
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg] at he
      rw [div_sub_div _ _ hu.ne' hw.ne', div_eq_div_iff hu.ne' (mul_pos hu hw).ne'] at he
      have e : (M : ℝ) * 2 ^ p.2 + p.1 * 2 ^ k = C * 2 ^ p.2 :=
        mul_right_cancel₀ hu.ne' (by linear_combination he)
      have e' : M * 2 ^ p.2 + p.1 * 2 ^ k = C * 2 ^ p.2 := by exact_mod_cast e
      simp only [modeY, Bool.false_eq_true, ↓reduceIte]
      generalize M * 2 ^ p.2 = a at e' ⊢
      generalize p.1 * 2 ^ k = b at e' ⊢
      generalize C * 2 ^ p.2 = c at e' ⊢
      omega
    · simp only [↓reduceIte, one_mul] at he
      rw [div_add_div _ _ hu.ne' hw.ne', div_eq_div_iff hu.ne' (mul_pos hu hw).ne'] at he
      have e : (M : ℝ) * 2 ^ p.2 = C * 2 ^ p.2 + p.1 * 2 ^ k :=
        mul_right_cancel₀ hu.ne' (by linear_combination he)
      have e' : M * 2 ^ p.2 = C * 2 ^ p.2 + p.1 * 2 ^ k := by exact_mod_cast e
      simp only [modeY, ↓reduceIte]; exact e'.symm
  have := List.all_eq_true.1 h p hp
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hY, Nat.mul_mod_left, not_true_eq_false,
    false_or, Nat.mul_div_cancel _ (Nat.two_pow_pos p.2), Nat.blt_eq, Nat.ble_eq] at this
  rcases this with (h3 | h3) | h3
  · omega
  · omega
  · exact listed_of h3 x hx h0 (by rw [hv]; push_cast; rfl)

/-- `noHit23`: no multiple of `2^-23` is one of `L`. -/
theorem noHit23_ne {L : List (ℕ × ℕ)} (h : noHit23 L = true) {p : ℕ × ℕ} (hp : p ∈ L) (m : ℕ) :
    (m : ℝ) / 2 ^ 23 ≠ p.1 / 2 ^ p.2 := by
  intro he
  have := List.all_eq_true.1 h p hp
  simp only [bne_iff_ne, ne_eq] at this
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  have he' : m * 2 ^ p.2 = p.1 * 2 ^ 23 := by exact_mod_cast he
  exact this (by rw [← he']; exact Nat.mul_mod_left _ _)

/-- `multOK`: an input `a = m·2^-23 ≥ 1` whose reduced argument `t·2^-23` or `1 - t·2^-23`,
`t = m mod 2^23`, is one of `L`, is listed. -/
theorem mult_hit {near L : List (ℕ × ℕ)} (h : multOK near L = true) (x : Binary32) (hx : Fin32 x)
    {m : ℕ} (hv : val x = m / 2 ^ 23) (h1 : 1 ≤ val x) {p : ℕ × ℕ} (hp : p ∈ L)
    (hr : ((m % 2 ^ 23 : ℕ) : ℝ) / 2 ^ 23 = p.1 / 2 ^ p.2 ∨
      1 - ((m % 2 ^ 23 : ℕ) : ℝ) / 2 ^ 23 = p.1 / 2 ^ p.2) :
    (near.lookup (ExecFloat.Binary.toNatBits x)).isSome = true := by
  have h0 : 0 < val x := lt_of_lt_of_le one_pos h1
  have hw : (0 : ℝ) < 2 ^ p.2 := by positivity
  set t := m % 2 ^ 23 with ht
  have ht23 : t < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  -- `t·2^s = n·2^23`, or `(2^23 - t)·2^s = n·2^23`
  have key : t * 2 ^ p.2 = p.1 * 2 ^ 23 ∨ (2 ^ 23 - t) * 2 ^ p.2 = p.1 * 2 ^ 23 := by
    rcases hr with e | e
    · left
      rw [div_eq_div_iff (by positivity) hw.ne'] at e
      exact_mod_cast e
    · right
      have c : ((2 ^ 23 - t : ℕ) : ℝ) = 2 ^ 23 - t := by rw [Nat.cast_sub ht23.le]; norm_num
      have e' : ((2 ^ 23 - t : ℕ) : ℝ) / 2 ^ 23 = p.1 / 2 ^ p.2 := by
        rw [c, ← e]; field_simp
      rw [div_eq_div_iff (by positivity) hw.ne'] at e'
      exact_mod_cast e'
  have hmul : p.1 * 2 ^ 23 % 2 ^ p.2 = 0 := by
    rcases key with e | e <;> rw [← e] <;> exact Nat.mul_mod_left _ _
  have := List.all_eq_true.1 h p hp
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hmul, not_true_eq_false, false_or,
    Bool.and_eq_true, Nat.blt_eq] at this
  obtain ⟨⟨⟨h22, -⟩, hA⟩, hB⟩ := this
  -- `m < 2^24`: otherwise `a` is a multiple of `2^-22`, and so is `t`
  have hm24 : m < 2 ^ 24 := by
    by_contra hc; push Not at hc
    have hm2 : m % 2 = 0 := by
      have hg := onGrid_val hx
      have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ |val x| := by
        rw [abs_of_pos h0, hv, zpow_one, le_div_iff₀ (by positivity)]
        have : ((2 ^ 24 : ℕ) : ℝ) ≤ m := by exact_mod_cast hc
        norm_num at this ⊢; linarith only [this]
      obtain ⟨z, hz⟩ := exists_int_of_le hg 1 h2
      rw [hv] at hz
      have hz' : (m : ℝ) = 2 * z := by
        have e : (2 : ℝ) ^ ((1 : ℤ) - 23) = 2 / 2 ^ 23 := by
          rw [zpow_sub₀ (by norm_num), zpow_one]; norm_num
        rw [e] at hz; field_simp at hz; linarith only [hz]
      have hzi : (m : ℤ) = 2 * z := by exact_mod_cast hz'
      omega
    have ht2 : t % 2 = 0 := by rw [ht]; omega
    apply h22
    rcases key with e | e
    · obtain ⟨u, hu⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
      rw [hu] at e
      have h' : 2 * (p.1 * 2 ^ 22) = 2 * (u * 2 ^ p.2) := by
        rw [show 2 * (p.1 * 2 ^ 22) = p.1 * 2 ^ 23 by ring, ← e]; ring
      rw [Nat.eq_of_mul_eq_mul_left (by norm_num) h']; exact Nat.mul_mod_left _ _
    · obtain ⟨u, hu⟩ : ∃ u, 2 ^ 23 - t = 2 * u := ⟨(2 ^ 23 - t) / 2, by omega⟩
      rw [hu] at e
      have h' : 2 * (p.1 * 2 ^ 22) = 2 * (u * 2 ^ p.2) := by
        rw [show 2 * (p.1 * 2 ^ 22) = p.1 * 2 ^ 23 by ring, ← e]; ring
      rw [Nat.eq_of_mul_eq_mul_left (by norm_num) h']; exact Nat.mul_mod_left _ _
  have hm23 : 2 ^ 23 ≤ m := by
    have : (1 : ℝ) ≤ m / 2 ^ 23 := hv ▸ h1
    rw [le_div_iff₀ (by positivity)] at this
    have : ((2 ^ 23 : ℕ) : ℝ) ≤ m := by push_cast; linarith only [this]
    exact_mod_cast this
  have hmt : m = 2 ^ 23 + t := by rw [ht]; omega
  have hval : val x = 1 + (t : ℝ) / 2 ^ 23 := by
    rw [hv, hmt]; push_cast; field_simp; norm_num
  rcases key with e | e
  · have hq : (t : ℝ) / 2 ^ 23 = p.1 / 2 ^ p.2 := by
      rw [div_eq_div_iff (by positivity) hw.ne']; exact_mod_cast e
    exact listed_of hA x hx h0 (by rw [hval, hq]; push_cast; ring)
  · have c : ((2 ^ 23 - t : ℕ) : ℝ) = 2 ^ 23 - t := by rw [Nat.cast_sub ht23.le]; norm_num
    have hq : ((2 ^ 23 - t : ℕ) : ℝ) / 2 ^ 23 = p.1 / 2 ^ p.2 := by
      rw [div_eq_div_iff (by positivity) hw.ne']; exact_mod_cast e
    rw [c] at hq
    exact listed_of hB x hx h0 (by
      rw [hval]; push_cast
      have : (t : ℝ) / 2 ^ 23 = 1 - p.1 / 2 ^ p.2 := by rw [← hq]; field_simp; ring
      rw [this]; ring)

end Mathri.Pi.F32.CR.CellPoly
