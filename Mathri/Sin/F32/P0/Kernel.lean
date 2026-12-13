/-
The kernels of the faithful (`p = 0`) path, which take the reduced argument as an unevaluated sum
`hi + lo` with `|lo|` near half an ulp of `hi`. Both share `z = hi·hi`.

    sine tail:    ts = fma(hi·z, P(z), fma(-½·lo, z, lo))        ≈ hi³P(hi²) + lo(1 - hi²/2)
    cosine:       H  = fma(z, -½, 1)                             ≈ 1 - hi²/2
                  L  = fma(z, -½, 1 - H)                         the rounding error of H
                  tc = fma(z·z, Q(z), fma(-hi, lo, L))           ≈ hi⁴Q(hi²) - hi·lo + L

The caller adds `hi + ts` or `H + tc` in one final rounding. `sinLo_spec` bounds `ts` relative
to `|hi|` (`|hi| ≥ h0 > 0`, `|lo| ≤ λ|hi|`); `cosLo_spec` bounds `H + tc` absolutely.
-/
module

public import Mathri.Sin.OddPolyApprox
public import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Kernel

open Mathri.F32 FloatLib.Floats

/-- `linarith only [...]`, after hiding the constants `u` and `η` (which `linarith` otherwise
mishandles inside products) behind plain variables. -/
local macro "linG " "[" ts:term,* "]" : tactic =>
  `(tactic| (generalize u = U at *; generalize η = E at *; linarith only [$ts,*]))

/-! ## The sine tail -/

/-- `fma(hi·z, P(z), fma(MH·lo, z, lo))` with `z = hi·hi` and `MH = -½`. -/
def sinLoF (MH c : Binary32) (cs : List Binary32) (hi lo : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (hi * (hi * hi)) (hornerF (hi * hi) c cs)
    (ExecFloat.Binary.fma (MH * lo) (hi * hi) lo)

/-- The error of `sinLoF` per unit of `|hi|`, at `S = hi²`, `|lo| ≤ λ|hi|` and `η ≤ er·|hi|`. -/
noncomputable def sLoErr (c : ℝ) (cs : List ℝ) (S lam er : ℝ) : ℝ :=
  let es := kEs S
  let R3 := (1 + u) * (S + es) + er
  let D3 := es + u * (S + es) + er
  let Pa := |hornerR S c cs|
  let Ea := hornerE S es c cs
  let Da := u * lam / 2 + er
  let Dw := Da * (S + es) + lam * es / 2
  let Wb := lam * (1 + S / 2) + Dw
  let Dl := u * Wb + er
  let Dv := R3 * Ea + D3 * Pa + Dl + Dw
  let Tb := S * Pa + lam * (1 + S / 2)
  Dv + u * (Tb + Dv) + er

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem sinLo_spec {MH c : Binary32} {cs : List Binary32} (hMH : Fin32 MH) (hMHv : val MH = -1 / 2)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc1 : |val c| ≤ 1) (hcs1 : ∀ d ∈ cs, |val d| ≤ 1)
    (hlen : cs.length ≤ 18) {hi lo : Binary32} (hhi : Fin32 hi) (hlo : Fin32 lo) {h0 lam : ℝ}
    (hh0 : 0 < h0) (hη0 : η ≤ h0) (hh0' : h0 ≤ |val hi|) (hh1 : |val hi| ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hlob : |val lo| ≤ lam * |val hi|) :
    Fin32 (sinLoF MH c cs hi lo) ∧
      |val (sinLoF MH c cs hi lo) - (val hi ^ 2 * val hi * hornerR (val hi ^ 2) (val c)
          (cs.map val) + val lo * (1 - val hi ^ 2 / 2))| ≤
        |val hi| * sLoErr (val c) (cs.map val) (val hi ^ 2) lam (η / h0) := by
  unfold sinLoF sLoErr
  simp only
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hu1 : u ≤ 1 / 16 := by rw [u_eq]; norm_num
  have hηp : (0 : ℝ) ≤ η := by positivity
  generalize hh : |val hi| = h at hh0' hh1 hlob ⊢
  generalize hS : val hi ^ 2 = S
  have hS' : S = h * h := by rw [← hS, ← hh, ← sq_abs]; ring
  have hhn : 0 ≤ h := by rw [← hh]; positivity
  have hS0 : 0 ≤ S := by rw [hS']; positivity
  have hS1 : S ≤ 1 := by rw [hS']; simpa using mul_le_mul hh1 hh1 hhn zero_le_one
  generalize her : η / h0 = er
  have her0 : 0 ≤ er := by rw [← her]; positivity
  have her1 : er ≤ 1 := by rw [← her, div_le_one hh0]; exact hη0
  have hηh : η ≤ er * h := by
    rw [← her, div_mul_eq_mul_div, le_div_iff₀ hh0]
    exact mul_le_mul_of_nonneg_left hh0' hηp
  generalize hes : kEs S = es
  have hes0 : 0 ≤ es := by rw [← hes]; unfold kEs; positivity
  have hes1 : es ≤ 1 := by rw [← hes]; exact (kEs_le hS0 (by linarith only [hS1])).2
  have hesd : es = u * S + η := by rw [← hes]; rfl
  -- the polynomial `P(S)` and its error bound
  obtain ⟨hPb, hEb, -, -⟩ | hlong := horner_small hS0 (by linarith only [hS1]) (val c) (cs.map val) hc1
    (by intro d hd; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd; exact hcs1 e he)
  swap; · simp at hlong; omega
  rw [List.length_map] at hPb hEb
  rw [hes] at hEb
  have h64 : (64 : ℝ) ^ cs.length ≤ 64 ^ 18 := pow_le_pow_right₀ (by norm_num) hlen
  generalize hP : hornerR S (val c) (cs.map val) = P at hPb ⊢
  generalize hE : hornerE S es (val c) (cs.map val) = E at hEb ⊢
  have hE0 : 0 ≤ E := by rw [← hE]; exact hornerE_nonneg _ _ hes0 _ _
  have hPa : |P| ≤ 2 ^ 108 := hPb.trans (h64.trans (by norm_num))
  have hEa : E ≤ 2 ^ 108 := hEb.trans (h64.trans (by norm_num))
  -- `z = hi·hi`
  have h2127 : (2 : ℝ) ≤ 2 ^ 127 := by norm_num
  have hzfin : Fin32 (hi * hi) := mul_fin hhi hhi (by
    rw [← sq, hS, abs_of_nonneg hS0, two_127]; linarith only [hS1, h2127])
  have hz : |val (hi * hi) - S| ≤ es := by
    have := mul_err hzfin
    rwa [← sq, hS, abs_of_nonneg hS0, ← hesd] at this
  have hzb : |val (hi * hi)| ≤ S + es := by
    have := abs_sub_abs_le_abs_sub (val (hi * hi)) S; rw [abs_of_nonneg hS0] at this; linarith only [this, hz]
  -- `p = P(z)`
  have hsafe : kSafe (val c) (cs.map val) S :=
    kSafe_of_small hc1 (by intro d hd; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd; exact hcs1 e he)
      (by simpa using hlen) hS0 (by linarith only [hS1])
  obtain ⟨hpfin, hp⟩ := horner_spec (hi * hi) S es hzfin hz c cs hc hcs (by rw [← hes]; exact hsafe.1)
  rw [hP, hE] at hp
  generalize hornerF (hi * hi) c cs = p at hpfin hp ⊢
  -- `r3 = hi·z`
  have hhz : |val hi * val (hi * hi)| ≤ h * (S + es) := by
    rw [abs_mul, hh]; exact mul_le_mul_of_nonneg_left hzb hhn
  have hSe2 : S + es ≤ 2 := by linarith only [hS1, hes1]
  have hhSe : h * (S + es) ≤ 1 * 2 := mul_le_mul hh1 hSe2 (by positivity) zero_le_one
  have hr3fin : Fin32 (hi * (hi * hi)) := mul_fin hhi hzfin (by
    rw [two_127]; linarith only [hhz, hhSe, h2127])
  have hr3e := mul_err hr3fin
  have hr3d : |val (hi * (hi * hi)) - val hi * S| ≤ h * (es + u * (S + es) + er) := by
    have e : val (hi * (hi * hi)) - val hi * S =
        (val (hi * (hi * hi)) - val hi * val (hi * hi)) + val hi * (val (hi * hi) - S) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (val hi), hh]
    have h1 := mul_le_mul_of_nonneg_left hhz hu0
    have h2 := mul_le_mul_of_nonneg_left hz hhn
    linarith only [hr3e, h1, h2, hηh]
  have hr3b : |val (hi * (hi * hi))| ≤ h * ((1 + u) * (S + es) + er) := by
    have := abs_sub_abs_le_abs_sub (val (hi * (hi * hi))) (val hi * val (hi * hi))
    have h1 := mul_le_mul_of_nonneg_left hhz hu0
    linarith only [this, hr3e, h1, hhz, hηh]
  generalize hi * (hi * hi) = r3 at hr3fin hr3d hr3b ⊢
  clear hr3e
  -- `a = -lo/2`
  have hlo2 : |val MH * val lo| = |val lo| / 2 := by
    rw [abs_mul, hMHv]; norm_num; ring
  have hlamh : lam * h ≤ 1 * 1 := mul_le_mul hlam1 hh1 hhn zero_le_one
  have hafin : Fin32 (MH * lo) := mul_fin hMH hlo (by
    rw [hlo2, two_127]; linarith only [hlob, hlamh, h2127])
  have had : |val (MH * lo) + val lo / 2| ≤ h * (u * lam / 2 + er) := by
    have := mul_err hafin
    rw [hlo2, hMHv, show -1 / 2 * val lo = -(val lo / 2) by ring, sub_neg_eq_add] at this
    have h3 := mul_le_mul_of_nonneg_left hlob (by positivity : (0 : ℝ) ≤ u / 2)
    refine this.trans ?_
    generalize u = U at h3 ⊢
    generalize η = E at hηh ⊢
    linarith only [h3, hηh]
  generalize MH * lo = a at hafin had ⊢
  -- `lc = fma(a, z, lo)`
  have hw : |val a * val (hi * hi) + val lo - val lo * (1 - S / 2)| ≤
      h * ((u * lam / 2 + er) * (S + es) + lam * es / 2) := by
    have e : val a * val (hi * hi) + val lo - val lo * (1 - S / 2) =
        (val a + val lo / 2) * val (hi * hi) - val lo / 2 * (val (hi * hi) - S) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_two]
    have h1 := mul_le_mul had hzb (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hlob hz (abs_nonneg _) (by positivity)
    linarith only [h1, h2]
  have hT2 : |val lo * (1 - S / 2)| ≤ h * (lam * (1 + S / 2)) := by
    rw [abs_mul]
    have : |1 - S / 2| ≤ 1 + S / 2 := by rw [abs_le]; constructor <;> linarith only [hS0]
    have := mul_le_mul hlob this (abs_nonneg _) (by positivity)
    linarith only [this]
  have hwb : |val a * val (hi * hi) + val lo| ≤
      h * (lam * (1 + S / 2) + ((u * lam / 2 + er) * (S + es) + lam * es / 2)) := by
    have := abs_sub_abs_le_abs_sub (val a * val (hi * hi) + val lo) (val lo * (1 - S / 2))
    linarith only [this, hw, hT2]
  -- crude magnitudes for the overflow checks
  have hDw : (u * lam / 2 + er) * (S + es) + lam * es / 2 ≤ 6 := by
    have hul := mul_le_mul hu1 hlam1 hlam0 (by norm_num)
    have hD : u * lam / 2 + er ≤ 2 := by linarith only [hul, her1]
    have := mul_le_mul hD hSe2 (by positivity) (by norm_num)
    have hle := mul_le_mul hlam1 hes1 hes0 zero_le_one
    linarith only [this, hle]
  have hlcfin : Fin32 (ExecFloat.Binary.fma a (hi * hi) lo) := fma_fin hafin hzfin hlo (by
    rw [two_127]
    have hlS := mul_le_mul hlam1 (by linarith only [hS1] : 1 + S / 2 ≤ 2) (by positivity)
      zero_le_one
    have hX : lam * (1 + S / 2) + ((u * lam / 2 + er) * (S + es) + lam * es / 2) ≤ 8 := by
      linarith only [hDw, hlS]
    have := mul_le_mul hh1 hX (by positivity) zero_le_one
    linarith only [hwb, this, h2127])
  have hlce := fma_err hlcfin
  generalize ExecFloat.Binary.fma a (hi * hi) lo = lc at hlcfin hlce ⊢
  generalize val a * val (hi * hi) + val lo = w at hw hwb hlce
  generalize hR3 : (1 + u) * (S + es) + er = R3 at hr3b
  generalize hD3 : es + u * (S + es) + er = D3 at hr3d
  have hR30 : 0 ≤ R3 := by rw [← hR3]; positivity
  have hR3b : R3 ≤ 5 := by
    rw [← hR3]
    have := mul_le_mul (by linG [hu1] : 1 + u ≤ 2) hSe2 (by positivity)
      (by norm_num)
    linG [this, her1]
  have hD30 : 0 ≤ D3 := by rw [← hD3]; positivity
  have hD3b : D3 ≤ 4 := by
    rw [← hD3]
    have := mul_le_mul (by linG [hu1] : u ≤ 1) hSe2 (by positivity)
      (by norm_num)
    linG [this, hes1, her1]
  have hDw0 : 0 ≤ (u * lam / 2 + er) * (S + es) + lam * es / 2 := by positivity
  generalize (u * lam / 2 + er) * (S + es) + lam * es / 2 = Dw at hw hwb hDw hDw0 ⊢
  generalize hWb : lam * (1 + S / 2) + Dw = Wb at hwb
  have hWb0 : 0 ≤ Wb := by rw [← hWb]; positivity
  have hWbb : Wb ≤ 8 := by
    rw [← hWb]
    have := mul_le_mul hlam1 (by linarith only [hS1] : 1 + S / 2 ≤ 2) (by positivity)
      (by norm_num)
    linG [this, hDw]
  have hlcd : |val lc - w| ≤ h * (u * Wb + er) := by
    have := mul_le_mul_of_nonneg_left hwb hu0
    linG [this, hlce, hηh]
  -- `ts = fma(r3, p, lc)` against `T = S·hi·P + lo·(1 - S/2)`
  have hpb : |val p| ≤ |P| + E := by
    have := abs_sub_abs_le_abs_sub (val p) P; linarith only [this, hp]
  generalize hT : S * val hi * P + val lo * (1 - S / 2) = T
  have hvT : |val r3 * val p + val lc - T| ≤ h * (R3 * E + D3 * |P| + (u * Wb + er) + Dw) := by
    have e : val r3 * val p + val lc - T = val r3 * (val p - P) + (val r3 - val hi * S) * P +
        (val lc - w) + (w - val lo * (1 - S / 2)) := by rw [← hT]; ring
    rw [e]
    have h1 : |val r3 * (val p - P)| ≤ h * R3 * E := by
      rw [abs_mul]; exact mul_le_mul hr3b hp (abs_nonneg _) (by positivity)
    have h2 : |(val r3 - val hi * S) * P| ≤ h * D3 * |P| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hr3d (abs_nonneg _)
    have h3 := abs_add_le (val r3 * (val p - P) + (val r3 - val hi * S) * P + (val lc - w))
      (w - val lo * (1 - S / 2))
    have h4 := abs_add_le (val r3 * (val p - P) + (val r3 - val hi * S) * P) (val lc - w)
    have h5 := abs_add_le (val r3 * (val p - P)) ((val r3 - val hi * S) * P)
    have e2 : h * (R3 * E + D3 * |P| + (u * Wb + er) + Dw) =
        h * R3 * E + h * D3 * |P| + h * (u * Wb + er) + h * Dw := by ring
    rw [e2]; linG [h1, h2, h3, h4, h5, hlcd, hw]
  have hTb : |T| ≤ h * (S * |P| + lam * (1 + S / 2)) := by
    rw [← hT]
    refine (abs_add_le _ _).trans ?_
    have : |S * val hi * P| = h * (S * |P|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hS0, hh]; ring
    rw [this, mul_add]
    linarith only [hT2]
  have hDv0 : 0 ≤ R3 * E + D3 * |P| + (u * Wb + er) + Dw := by positivity
  have hDvb : R3 * E + D3 * |P| + (u * Wb + er) + Dw ≤ 2 ^ 112 := by
    have h1 := mul_le_mul hR3b hEa hE0 (by norm_num)
    have h2 := mul_le_mul hD3b hPa (abs_nonneg _) (by norm_num)
    have h3 := mul_le_mul hu1 hWbb hWb0 (by norm_num)
    linG [h1, h2, h3, her1, hDw]
  generalize R3 * E + D3 * |P| + (u * Wb + er) + Dw = Dv at hvT hDv0 hDvb ⊢
  have hTbb : S * |P| + lam * (1 + S / 2) ≤ 2 ^ 112 := by
    have h1 := mul_le_mul hS1 hPa (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul hlam1 (by linarith only [hS1] : 1 + S / 2 ≤ 2) (by positivity) (by norm_num)
    linarith only [h1, h2]
  have hvb : |val r3 * val p + val lc| ≤ h * ((S * |P| + lam * (1 + S / 2)) + Dv) := by
    have := abs_sub_abs_le_abs_sub (val r3 * val p + val lc) T
    linarith only [this, hvT, hTb]
  have htsfin : Fin32 (ExecFloat.Binary.fma r3 p lc) := fma_fin hr3fin hpfin hlcfin (by
    rw [two_127]
    have := mul_le_mul hh1 (by linarith only [hTbb, hDvb] : (S * |P| + lam * (1 + S / 2)) + Dv ≤ 2 ^ 113)
      (by positivity) (by norm_num)
    linarith only [hvb, this])
  refine ⟨htsfin, ?_⟩
  have hts := fma_err htsfin
  have h1 := mul_le_mul_of_nonneg_left hvb hu0
  have e1 : val (ExecFloat.Binary.fma r3 p lc) - T =
      (val (ExecFloat.Binary.fma r3 p lc) - (val r3 * val p + val lc)) +
        (val r3 * val p + val lc - T) := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  have e2 : h * (Dv + u * (S * |P| + lam * (1 + S / 2) + Dv) + er) =
      h * Dv + (u * (h * ((S * |P| + lam * (1 + S / 2)) + Dv)) + h * er) := by ring
  rw [e2]
  have := add_le_add (hts.trans (add_le_add h1 hηh)) hvT
  linarith only [this]

/-! ## The cosine -/

/-- `H = fma(z, MH, 1)` with `z = hi·hi`. -/
def cosLoH (MH ONE hi : Binary32) : Binary32 := ExecFloat.Binary.fma (hi * hi) MH ONE

/-- `tc = fma(z·z, Q(z), fma(-hi, lo, fma(z, MH, 1 - H)))`. -/
def cosLoT (MH ONE c : Binary32) (cs : List Binary32) (hi lo : Binary32) : Binary32 :=
  ExecFloat.Binary.fma ((hi * hi) * (hi * hi)) (hornerF (hi * hi) c cs)
    (ExecFloat.Binary.fma (-hi) lo (ExecFloat.Binary.fma (hi * hi) MH (ONE - cosLoH MH ONE hi)))

/-- The absolute error of `H + tc` at `S = hi²`, `h = |hi|`, `|lo| ≤ ℓ`. -/
noncomputable def cLoErr (c : ℝ) (cs : List ℝ) (S h l : ℝ) : ℝ :=
  let es := kEs S
  let DH := u * (1 + (S + es) / 2) + η
  let DLr := u * DH + η
  let Lb := DH + DLr
  let D2 := es * (2 * S + es) + u * (S + es) ^ 2 + η
  let Dq := (S ^ 2 + D2) * hornerE S es c cs + D2 * |hornerR S c cs|
  let Di := u * (Lb + h * l) + η
  let Vb := S ^ 2 * |hornerR S c cs| + Dq + Lb + h * l + Di
  DLr + es / 2 + (u * Vb + η) + Dq + Di

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem cosLo_spec {MH ONE c : Binary32} {cs : List Binary32} (hMH : Fin32 MH)
    (hMHv : val MH = -1 / 2) (hONE : Fin32 ONE) (hONEv : val ONE = 1)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc1 : |val c| ≤ 1) (hcs1 : ∀ d ∈ cs, |val d| ≤ 1)
    (hlen : cs.length ≤ 18) {hi lo : Binary32} (hhi : Fin32 hi) (hlo : Fin32 lo) {l : ℝ}
    (hh1 : |val hi| ≤ 7 / 8) (hlob : |val lo| ≤ l) (hl1 : l ≤ 1) :
    Fin32 (cosLoH MH ONE hi) ∧ Fin32 (cosLoT MH ONE c cs hi lo) ∧
      |val (cosLoH MH ONE hi) + val (cosLoT MH ONE c cs hi lo) -
          (1 - val hi ^ 2 / 2 + (val hi ^ 2) ^ 2 * hornerR (val hi ^ 2) (val c) (cs.map val) -
            val hi * val lo)| ≤
        cLoErr (val c) (cs.map val) (val hi ^ 2) |val hi| l := by
  unfold cosLoT
  unfold cLoErr
  simp only
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hu1 : u ≤ 1 / 16 := by rw [u_eq]; norm_num
  have hηp : (0 : ℝ) ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 100 := by rw [η_eq]; norm_num
  have hl0 : 0 ≤ l := (abs_nonneg _).trans hlob
  generalize hh : |val hi| = h at hh1 ⊢
  have hhn : 0 ≤ h := by rw [← hh]; positivity
  generalize hS : val hi ^ 2 = S
  have hS' : S = h * h := by rw [← hS, ← hh, ← sq_abs]; ring
  have hS0 : 0 ≤ S := by rw [hS']; positivity
  have hS1 : S ≤ 49 / 64 := by
    rw [hS']; have := mul_le_mul hh1 hh1 hhn (by norm_num); linarith only [this]
  generalize hes : kEs S = es
  have hes0 : 0 ≤ es := by rw [← hes]; unfold kEs; positivity
  have hesd : es = u * S + η := by rw [← hes]; rfl
  have hes1 : es ≤ 1 / 2 ^ 20 := by
    rw [hesd]
    have := mul_le_mul hu1 hS1 hS0 (by norm_num)
    rw [u_eq] at this ⊢; rw [η_eq]; norm_num at this ⊢; linarith only [this, hS1]
  have h2127 : (2 : ℝ) ≤ 2 ^ 127 := by norm_num
  -- the polynomial `Q(S)`
  obtain ⟨hPb, hEb, -, -⟩ | hlong := horner_small hS0 (by linarith only [hS1]) (val c) (cs.map val) hc1
    (by intro d hd; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd; exact hcs1 e he)
  swap; · simp at hlong; omega
  rw [List.length_map] at hPb hEb
  rw [hes] at hEb
  have h64 : (64 : ℝ) ^ cs.length ≤ 64 ^ 18 := pow_le_pow_right₀ (by norm_num) hlen
  generalize hP : hornerR S (val c) (cs.map val) = P at hPb ⊢
  generalize hE : hornerE S es (val c) (cs.map val) = E at hEb ⊢
  have hE0 : 0 ≤ E := by rw [← hE]; exact hornerE_nonneg _ _ hes0 _ _
  have hPa : |P| ≤ 2 ^ 108 := hPb.trans (h64.trans (by norm_num))
  have hEa : E ≤ 2 ^ 108 := hEb.trans (h64.trans (by norm_num))
  -- `z = hi·hi`
  have hzfin : Fin32 (hi * hi) := mul_fin hhi hhi (by
    rw [← sq, hS, abs_of_nonneg hS0, two_127]; linarith only [hS1, h2127])
  have hz : |val (hi * hi) - S| ≤ es := by
    have := mul_err hzfin
    rwa [← sq, hS, abs_of_nonneg hS0, ← hesd] at this
  have hzb : |val (hi * hi)| ≤ S + es := by
    have := abs_sub_abs_le_abs_sub (val (hi * hi)) S; rw [abs_of_nonneg hS0] at this; linarith only [this, hz]
  -- `H = RN(1 - z/2)`
  have e1 : val (hi * hi) * val MH + val ONE = 1 - val (hi * hi) / 2 := by
    rw [hMHv, hONEv]; ring
  have h1z : |1 - val (hi * hi) / 2| ≤ 1 + (S + es) / 2 := by
    have := abs_sub (1 : ℝ) (val (hi * hi) / 2)
    rw [abs_one, abs_div, abs_two] at this; linarith only [this, hzb]
  have hHfin : Fin32 (cosLoH MH ONE hi) := fma_fin hzfin hMH hONE (by
    rw [e1, two_127]; linarith only [h1z, hS1, hes1, h2127])
  have hHe : |val (cosLoH MH ONE hi) - (1 - val (hi * hi) / 2)| ≤ u * (1 + (S + es) / 2) + η := by
    have h1 := fma_err hHfin
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left h1z hu0
    unfold cosLoH at ⊢
    linarith only [h1, h2]
  have hDH : u * (1 + (S + es) / 2) + η ≤ 1 / 2 ^ 18 := by
    have hu2 : u ≤ 1 / 2 ^ 20 := by rw [u_eq]; norm_num
    have := mul_le_mul hu2 (by linarith only [hS1, hes1] : 1 + (S + es) / 2 ≤ 2) (by positivity) (by norm_num)
    norm_num at this hη1 ⊢
    linarith only [this, hη1]
  have hHlo : 1 / 2 ≤ val (cosLoH MH ONE hi) := by
    have h1 := (abs_le.1 hHe).1
    have h2 := (abs_le.1 hz).2
    linarith only [h1, h2, hS1, hes1, hDH]
  have hHhi : val (cosLoH MH ONE hi) ≤ 3 / 2 := by
    have h1 := (abs_le.1 hHe).2
    have h2 := (abs_le.1 hz).1
    linarith only [h1, h2, hS0, hes1, hDH]
  -- `d = 1 - H` is exact (Sterbenz)
  have hdg : OnGrid (val ONE - val (cosLoH MH ONE hi)) := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hHfin) (-1) (by
      rw [abs_of_pos (by linarith only [hHlo])]; norm_num; linarith only [hHlo, hHhi])
    norm_num at hn
    rw [hONEv, hn, show (1 : ℝ) - n * (1 / 16777216) = ((2 ^ 24 - n : ℤ) : ℝ) * 2 ^ (-24 : ℤ) by
      push_cast; norm_num; ring]
    apply onGrid_of_int _ _ _ (by norm_num)
    rw [hn] at hHlo hHhi
    have a1 : (8388608 : ℝ) ≤ n := by linarith only [hHlo]
    have a2 : (n : ℝ) ≤ 25165824 := by linarith only [hHhi]
    have b1 : (8388608 : ℤ) ≤ n := by exact_mod_cast a1
    have b2 : n ≤ (25165824 : ℤ) := by exact_mod_cast a2
    rw [abs_lt]; constructor <;> omega
  have hdfin : Fin32 (ONE - cosLoH MH ONE hi) := sub_fin hONE hHfin (by
    rw [hONEv, two_127, abs_le]; constructor <;> linarith only [hHlo, hHhi, h2127])
  have hd : val (ONE - cosLoH MH ONE hi) = 1 - val (cosLoH MH ONE hi) := by
    rw [sub_exact hdfin hdg, hONEv]
  -- `L = RN(1 - H - z/2)`, the rounding error of `H`
  have e2 : val (hi * hi) * val MH + val (ONE - cosLoH MH ONE hi) =
      -(val (cosLoH MH ONE hi) - (1 - val (hi * hi) / 2)) := by rw [hd, hMHv]; ring
  have hLfin : Fin32 (ExecFloat.Binary.fma (hi * hi) MH (ONE - cosLoH MH ONE hi)) :=
    fma_fin hzfin hMH hdfin (by rw [e2, abs_neg, two_127]; linarith only [hHe, hDH, h2127])
  have hLe : |val (ExecFloat.Binary.fma (hi * hi) MH (ONE - cosLoH MH ONE hi)) +
      (val (cosLoH MH ONE hi) - (1 - val (hi * hi) / 2))| ≤
      u * (u * (1 + (S + es) / 2) + η) + η := by
    have h1 := fma_err hLfin
    rw [e2, abs_neg, sub_neg_eq_add] at h1
    have h2 := mul_le_mul_of_nonneg_left hHe hu0
    linarith only [h1, h2]
  generalize u * (1 + (S + es) / 2) + η = DH at hHe hLe hDH ⊢
  generalize ExecFloat.Binary.fma (hi * hi) MH (ONE - cosLoH MH ONE hi) = L at hLfin hLe ⊢
  generalize cosLoH MH ONE hi = H at hHfin hHe hHlo hHhi hLe e2 hdg hdfin hd ⊢
  have hDH0 : 0 ≤ DH := (abs_nonneg _).trans hHe
  have hLb : |val L| ≤ DH + (u * DH + η) := by
    have := abs_sub_abs_le_abs_sub (val L) (-(val H - (1 - val (hi * hi) / 2)))
    rw [abs_neg] at this
    rw [sub_neg_eq_add] at this
    linG [this, hLe, hHe]
  have hLb1 : DH + (u * DH + η) ≤ 1 := by
    have := mul_le_mul hu1 hDH hDH0 (by norm_num); linG [this, hDH, hη1]
  -- `q = Q(z)`
  have hsafe : kSafe (val c) (cs.map val) S :=
    kSafe_of_small hc1 (by intro d hd; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd; exact hcs1 e he)
      (by simpa using hlen) hS0 (by linarith only [hS1])
  obtain ⟨hqfin, hq⟩ := horner_spec (hi * hi) S es hzfin hz c cs hc hcs (by rw [← hes]; exact hsafe.1)
  rw [hP, hE] at hq
  generalize hornerF (hi * hi) c cs = q at hqfin hq ⊢
  -- `z2 = z·z`
  have hzz : |val (hi * hi) * val (hi * hi) - S ^ 2| ≤ es * (2 * S + es) := by
    have e : val (hi * hi) * val (hi * hi) - S ^ 2 =
        (val (hi * hi) - S) * (val (hi * hi) + S) := by ring
    rw [e, abs_mul]
    have : |val (hi * hi) + S| ≤ 2 * S + es := by
      have := abs_add_le (val (hi * hi)) S; rw [abs_of_nonneg hS0] at this; linarith only [this, hzb]
    exact mul_le_mul hz this (abs_nonneg _) hes0
  have hzzb : |val (hi * hi) * val (hi * hi)| ≤ (S + es) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hzb hzb (abs_nonneg _) (by positivity)
  have hSe : S + es ≤ 1 := by linarith only [hS1, hes1]
  have hz2fin : Fin32 (hi * hi * (hi * hi)) := mul_fin hzfin hzfin (by
    rw [two_127]
    have := mul_le_mul hSe hSe (by positivity) (by norm_num)
    rw [sq] at hzzb; linarith only [this, hzzb, h2127])
  have hz2 : |val (hi * hi * (hi * hi)) - S ^ 2| ≤ es * (2 * S + es) + u * (S + es) ^ 2 + η := by
    have h1 := mul_err hz2fin
    have h2 := mul_le_mul_of_nonneg_left hzzb hu0
    have e : val (hi * hi * (hi * hi)) - S ^ 2 =
        (val (hi * hi * (hi * hi)) - val (hi * hi) * val (hi * hi)) +
          (val (hi * hi) * val (hi * hi) - S ^ 2) := by ring
    rw [e]
    have h3 := abs_add_le (val (hi * hi * (hi * hi)) - val (hi * hi) * val (hi * hi))
      (val (hi * hi) * val (hi * hi) - S ^ 2)
    linarith only [h1, h2, h3, hzz]
  have hD21 : es * (2 * S + es) + u * (S + es) ^ 2 + η ≤ 1 := by
    have h1 := mul_le_mul hes1 (by linarith only [hS1, hes1] : 2 * S + es ≤ 3) (by positivity) (by norm_num)
    have h2 := mul_le_mul hu1 (by rw [sq]; exact mul_le_mul hSe hSe (by positivity) (by norm_num) :
      (S + es) ^ 2 ≤ 1 * 1) (by positivity) (by norm_num)
    linG [h1, h2, hη1]
  generalize es * (2 * S + es) + u * (S + es) ^ 2 + η = D2 at hz2 hD21 ⊢
  have hD20 : 0 ≤ D2 := (abs_nonneg _).trans hz2
  have hS2 : S ^ 2 ≤ 1 := pow_le_one₀ hS0 (by linarith only [hS1])
  generalize hi * hi * (hi * hi) = z2 at hz2fin hz2 ⊢
  have hz2b : |val z2| ≤ S ^ 2 + D2 := by
    have := abs_sub_abs_le_abs_sub (val z2) (S ^ 2)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ S ^ 2)] at this; linarith only [this, hz2]
  -- `inr = fma(-hi, lo, L)`
  have e3 : val (-hi) * val lo + val L = val L - val hi * val lo := by rw [val_neg hhi]; ring
  have hhl : |val hi * val lo| ≤ h * l := by
    rw [abs_mul, hh]; exact mul_le_mul_of_nonneg_left hlob hhn
  have hhl1 : h * l ≤ 1 := by have := mul_le_mul hh1 hl1 hl0 (by norm_num); linarith only [this]
  have hLhl : |val L - val hi * val lo| ≤ DH + (u * DH + η) + h * l := by
    have := abs_sub (val L) (val hi * val lo); linarith only [this, hLb, hhl]
  have hinrfin : Fin32 (ExecFloat.Binary.fma (-hi) lo L) := fma_fin (neg_fin hhi) hlo hLfin (by
    rw [e3, two_127]; linarith only [hLhl, hLb1, hhl1, h2127])
  have hinr : |val (ExecFloat.Binary.fma (-hi) lo L) - (val L - val hi * val lo)| ≤
      u * (DH + (u * DH + η) + h * l) + η := by
    have h1 := fma_err hinrfin
    rw [e3] at h1
    have h2 := mul_le_mul_of_nonneg_left hLhl hu0
    linarith only [h1, h2]
  generalize ExecFloat.Binary.fma (-hi) lo L = inr at hinrfin hinr ⊢
  -- `tc = fma(z2, q, inr)`
  have hqb : |val q| ≤ |P| + E := by have := abs_sub_abs_le_abs_sub (val q) P; linarith only [this, hq]
  have hzq : |val z2 * val q - S ^ 2 * P| ≤ (S ^ 2 + D2) * E + D2 * |P| := by
    have e : val z2 * val q - S ^ 2 * P = val z2 * (val q - P) + (val z2 - S ^ 2) * P := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hz2b hq (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right hz2 (abs_nonneg _))
  have hDqb : (S ^ 2 + D2) * E + D2 * |P| ≤ 2 ^ 110 := by
    have h1 := mul_le_mul (by linarith only [hS2, hD21] : S ^ 2 + D2 ≤ 2) hEa hE0 (by norm_num)
    have h2 := mul_le_mul hD21 hPa (abs_nonneg _) (by norm_num)
    linarith only [h1, h2]
  generalize (S ^ 2 + D2) * E + D2 * |P| = Dq at hzq hDqb ⊢
  have hDq0 : 0 ≤ Dq := (abs_nonneg _).trans hzq
  have hDi1 : u * (DH + (u * DH + η) + h * l) + η ≤ 1 := by
    have := mul_le_mul hu1 (by linarith only [hLb1, hhl1] : DH + (u * DH + η) + h * l ≤ 2)
      (by positivity) (by norm_num)
    linG [this, hη1]
  generalize u * (DH + (u * DH + η) + h * l) + η = Di at hinr hDi1 ⊢
  have hvd : |val z2 * val q + val inr - (S ^ 2 * P + (val L - val hi * val lo))| ≤ Dq + Di := by
    have e : val z2 * val q + val inr - (S ^ 2 * P + (val L - val hi * val lo)) =
        (val z2 * val q - S ^ 2 * P) + (val inr - (val L - val hi * val lo)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add hzq hinr)
  have hvb : |val z2 * val q + val inr| ≤ S ^ 2 * |P| + Dq + DH + (u * DH + η) + h * l + Di := by
    have this1 := abs_sub_abs_le_abs_sub (val z2 * val q + val inr)
      (S ^ 2 * P + (val L - val hi * val lo))
    have := abs_add_le (S ^ 2 * P) (val L - val hi * val lo)
    rw [abs_mul (S ^ 2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ S ^ 2)] at this
    linarith only [this1, this, hvd, hLhl]
  have htcfin : Fin32 (ExecFloat.Binary.fma z2 q inr) := fma_fin hz2fin hqfin hinrfin (by
    rw [two_127]
    have := mul_le_mul hS2 hPa (abs_nonneg _) (by norm_num)
    linarith only [hvb, this, hDqb, hLb1, hhl1, hDi1, h2127])
  have htc := fma_err htcfin
  have hvb' := mul_le_mul_of_nonneg_left hvb hu0
  refine ⟨hHfin, htcfin, ?_⟩
  have e : val H + val (ExecFloat.Binary.fma z2 q inr) -
      (1 - S / 2 + S ^ 2 * P - val hi * val lo) =
      (val L + (val H - (1 - val (hi * hi) / 2))) - (val (hi * hi) - S) / 2 +
        (val (ExecFloat.Binary.fma z2 q inr) - (val z2 * val q + val inr)) +
        (val z2 * val q + val inr - (S ^ 2 * P + (val L - val hi * val lo))) := by ring
  rw [e]
  have a1 := abs_add_le ((val L + (val H - (1 - val (hi * hi) / 2))) - (val (hi * hi) - S) / 2 +
        (val (ExecFloat.Binary.fma z2 q inr) - (val z2 * val q + val inr)))
      (val z2 * val q + val inr - (S ^ 2 * P + (val L - val hi * val lo)))
  have a2 := abs_add_le ((val L + (val H - (1 - val (hi * hi) / 2))) - (val (hi * hi) - S) / 2)
        (val (ExecFloat.Binary.fma z2 q inr) - (val z2 * val q + val inr))
  have a3 := abs_sub (val L + (val H - (1 - val (hi * hi) / 2))) ((val (hi * hi) - S) / 2)
  rw [abs_div, abs_two] at a3
  have a4 : |val (ExecFloat.Binary.fma z2 q inr) - (val z2 * val q + val inr)| ≤
      u * (S ^ 2 * |P| + Dq + (DH + (u * DH + η)) + h * l + Di) + η := by
    refine htc.trans ?_
    have := mul_le_mul_of_nonneg_left hvb hu0
    have e : S ^ 2 * |P| + Dq + DH + (u * DH + η) + h * l + Di =
        S ^ 2 * |P| + Dq + (DH + (u * DH + η)) + h * l + Di := by ring
    rw [e] at this
    linarith only [this]
  clear e hvb' htc hvb hzq hinr hLhl e3 e2 e1 hHe hLb hLb1 hDH h1z hesd hes hP hE hq hqb
  generalize u = U at a1 a2 a3 a4 hLe hz hvd ⊢
  generalize η = Eη at a1 a2 a3 a4 hLe hz hvd ⊢
  linarith only [a1, a2, a3, a4, hLe, hz, hvd]

end Mathri.Kernel
