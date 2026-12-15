/-
The statements of the axioms `Mathri.TMD.asinhf_cell`, `acoshf_cell` and `atanhf_cell`, proved in
the kernel (`asinhf_cell_proved`, `acoshf_cell_proved`, `atanhf_cell_proved`): every binary32 `x`
of the domain is listed in `Mathri.TMD.asinhfCellNear` (`acoshfCellNear`, `atanhfCellNear`) and
checked alone (`Mathri.Asinh.F32.CR.CellPoly.NearCert`), or is another input checked alone, or has
no point of the 25-bit grid within `3·2^-50·F(x)` of `F(x)`, by the regions of
`Mathri.Asinh.F32.CR.CellPoly.Cert` (`Mathri.Asinh.F32.CR.CellPoly.TMDNear`).

The default build keeps the axioms: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axioms.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.TMDNear
public import Mathri.Asinh.F32.CR.CellPoly.NearCert
public import Mathri.Asinh.F32.CR.CellPoly.NearReal
public import Mathri.Asinh.F32.CR.CellPoly.Cert
import Mathri.Asinh.F32.CR.CellPoly.CellOf
import Mathri.F32.Grid
import Mathri.F32.Hard
import Mathri.F32.ScalePt
import Mathri.Log.F32.CR.TMDMid

@[expose] public section

namespace Mathri.Asinh.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A listed input, from its check (`NearCert`). -/
private theorem listed_word {fn : ℕ} {near : List (ℕ × ℕ)} {ts : List DCell}
    (hok : ts.all (listedOK fn near) = true)
    (hcov : near.all (fun p => ts.any (·.w == p.1)) = true)
    (x : Binary32) {n : ℕ} (hl : near.lookup (ExecFloat.Binary.toNatBits x) = some n) :
    g25 n < fF fn (val x) ∧ fF fn (val x) < g25 (n + 1) := by
  have hm := List.all_eq_true.1 hcov _ (lookup_mem hl)
  obtain ⟨t, ht, htw⟩ := List.any_eq_true.1 hm
  have htw : t.w = ExecFloat.Binary.toNatBits x := by simpa using htw
  obtain ⟨hl', h1, h2⟩ := listed_sound (List.all_eq_true.1 hok t ht)
  rw [htw, hl] at hl'
  have hn : n = t.c := Option.some.inj hl'
  have hx : x = ExecFloat.Binary.ofNatBits t.w := by
    rw [htw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx, hn]
  exact ⟨h1, h2⟩

/-- Another input checked alone (`NearCert`). -/
private theorem good_word {fn : ℕ} {ts : List DCell} (hok : ts.all (goodOK fn) = true)
    (x : Binary32) (hg : ts.any (·.w == ExecFloat.Binary.toNatBits x) = true) :
    ∃ n : ℕ, g25 n < fF fn (val x) - asinhfCellB (fF fn (val x)) ∧
      fF fn (val x) + asinhfCellB (fF fn (val x)) < g25 (n + 1) := by
  obtain ⟨t, ht, htw⟩ := List.any_eq_true.1 hg
  have htw : t.w = ExecFloat.Binary.toNatBits x := by simpa using htw
  have hx : x = ExecFloat.Binary.ofNatBits t.w := by
    rw [htw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx]
  exact good_sound (List.all_eq_true.1 hok t ht)

/-- The word of `x` is not checked alone. -/
private theorem not_known {near : List (ℕ × ℕ)} {ts : List DCell} {w : ℕ} (hl : near.lookup w = none)
    (hg : ¬ts.any (·.w == w) = true) : ((near.lookup w).isSome || ts.any (·.w == w)) = false := by
  rw [hl, Option.isSome_none, Bool.false_or]
  exact Bool.eq_false_of_ne_true hg

/-- The grid points near `F` lie in the regions: `|g - F| ≤ b` with `b ≤ F/2^30`. -/
private theorem near_bounds {F b g : ℝ} (hb : b ≤ F / 2 ^ 30) (hd : |g - F| ≤ b) :
    g ≤ F + F / 2 ^ 30 := by
  have := (abs_le.1 hd).2; linarith only [this, hb]

/-- **An input of `sinh` or `cosh` in no lane's margin**: `F(x) ± 3·2^-50·F(x)` in one cell. -/
private theorem hyp_cell {sg : Bool} {known : ℕ → Bool} {reg : ℕ → RegionH} {kp kn Km : ℕ → ℕ}
    {kmin : ℕ}
    (hspec : ∀ k, kmin ≤ k → k ≤ 19 →
      Cert.HypOK (reg k) sg known (Km k) k (kp k) (kn k) ∧
      (reg k).nb = (if k < 19 then 256 else 102) ∧
      3 * 2 ^ 10 * (if sg then 2 ^ k else 2 ^ 12 + 2 ^ k) * (2 ^ 20 + 1) ≤ Km k * 2 ^ 32)
    (x : Binary32) (hx : Fin32 x) (hnk : known (ExecFloat.Binary.toNatBits x) = false)
    {F : ℝ} (hGF : hyp sg F = val x) (hF1 : (2 : ℝ) ^ ((kmin : ℤ) - 13) ≤ F)
    (hF2 : F < 8943 / 100) :
    ∃ n : ℕ, g25 n < F - asinhfCellB F ∧ F + asinhfCellB F < g25 (n + 1) := by
  have hF0 : 0 < F := lt_of_lt_of_le (zpow_pos (by norm_num) _) hF1
  have hb0 : 0 ≤ asinhfCellB F := by unfold asinhfCellB; positivity
  have hb : asinhfCellB F ≤ F / 2 ^ 30 := by unfold asinhfCellB; linarith only [hF0]
  have hkm : kmin ≤ 1 ∨ kmin ≥ 2 := by omega
  refine cell_of_far ?_ hb0 hb ?_
  · refine le_trans (zpow_le_zpow_right₀ (by norm_num) ?_) hF1
    have : (kmin : ℤ) ≥ 0 := by positivity
    omega
  intro K i hi hK1 hK2 hd
  have hKlo : (kmin : ℤ) - 13 ≤ K := by
    by_contra h
    have : (2 : ℝ) ^ (K + 1) ≤ 2 ^ ((kmin : ℤ) - 13) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [this, hK2, hF1]
  have hKhi : K ≤ 6 := by
    by_contra h
    have : (2 : ℝ) ^ (7 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith only [this, hK1, hF2, hb]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, K = k - 13 := ⟨(K + 13).toNat, by omega⟩
  have hk19 : k ≤ 19 := by omega
  have hkk : kmin ≤ k := by omega
  have hg : ((2 ^ 24 + i : ℕ) : ℝ) * 2 ^ (K - 24) = ((2 ^ 24 + i : ℕ) : ℝ) * 2 ^ k / 2 ^ 37 := by
    rw [hk, show (k : ℤ) - 13 - 24 = k - 37 by ring, zpow_sub₀ (by norm_num), zpow_natCast]; ring
  rw [hg] at hd
  obtain ⟨hok, hnb, hKm⟩ := hspec k hkk hk19
  refine hyp_far hok hKm hk19 hi ?_ x hx hnk hGF ?_
  · rw [hnb]
    split_ifs with h19
    · omega
    · obtain rfl : k = 19 := by omega
      have hgt := near_bounds hb hd
      have : ((2 ^ 24 + i : ℕ) : ℝ) < 23446160 := by
        have e : ((2 ^ 24 + i : ℕ) : ℝ) * 2 ^ 19 / 2 ^ 37 = ((2 ^ 24 + i : ℕ) : ℝ) / 2 ^ 18 := by
          field_simp
        rw [e] at hgt
        rw [div_le_iff₀ (by norm_num)] at hgt
        have h3 : (F + F / 2 ^ 30) * 2 ^ 18 < 23446160 := by norm_num; linarith only [hF2, hF0]
        exact lt_of_le_of_lt hgt h3
      have : 2 ^ 24 + i < 23446160 := by exact_mod_cast this
      omega
  · rw [abs_sub_comm]; exact hd

/-- `1 < x`, a binary32: `1 + 2^-23 ≤ x`. -/
private theorem one_lt_val {x : Binary32} (hx : Fin32 x) (h : 1 < val x) : 1 + 1 / 2 ^ 23 ≤ val x := by
  obtain ⟨m, e, hy, hm, he⟩ := onGrid_val hx
  have hm0 : 0 < m := by
    by_contra hc
    have : (m : ℝ) * 2 ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 hc) (zpow_pos (by norm_num) _).le
    linarith only [this, hy, h]
  have hn : val x = ((m.toNat : ℕ) : ℝ) * 2 ^ e := by
    rw [hy, ← Int.cast_natCast, Int.toNat_of_nonneg hm0.le]
  have hn24 : m.toNat < 2 ^ 24 := by have := (abs_lt.1 hm).2; omega
  obtain ⟨k, hk⟩ := mult_of_ge (KB := 0) he hn24 (by rw [← hn]; norm_num; linarith only [h])
  have hu : ulpE 0 = -23 := by unfold ulpE; norm_num
  rw [← hn, hu] at hk
  rw [hk] at h ⊢
  have e : (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 := by norm_num
  rw [e] at h ⊢
  have : (8388608 : ℝ) < k := by norm_num at h; linarith only [h]
  have : 2 ^ 23 + 1 ≤ k := by
    have : 8388608 < k := by exact_mod_cast this
    omega
  have : (2 ^ 23 + 1 : ℝ) ≤ k := by exact_mod_cast this
  rw [show (1 : ℝ) + 1 / 2 ^ 23 = (2 ^ 23 + 1) * (1 / 2 ^ 23) by norm_num]
  exact mul_le_mul_of_nonneg_right this (by norm_num)

/-- `x < 1`, a binary32: `x ≤ 1 - 2^-24`. -/
private theorem val_lt_one {x : Binary32} (hx : Fin32 x) (h : val x < 1) : val x ≤ 1 - 1 / 2 ^ 24 := by
  rcases lt_or_ge (val x) (1 / 2) with h2 | h2
  · linarith only [h2]
  obtain ⟨m, e, hy, hm, he⟩ := onGrid_val hx
  have hm0 : 0 < m := by
    by_contra hc
    have : (m : ℝ) * 2 ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 hc) (zpow_pos (by norm_num) _).le
    linarith only [this, hy, h2]
  have hn : val x = ((m.toNat : ℕ) : ℝ) * 2 ^ e := by
    rw [hy, ← Int.cast_natCast, Int.toNat_of_nonneg hm0.le]
  have hn24 : m.toNat < 2 ^ 24 := by have := (abs_lt.1 hm).2; omega
  obtain ⟨k, hk⟩ := mult_of_ge (KB := -1) he hn24 (by rw [← hn]; norm_num; linarith only [h2])
  have hu : ulpE (-1) = -24 := by unfold ulpE; norm_num
  rw [← hn, hu] at hk
  rw [hk] at h ⊢
  have e : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  rw [e] at h ⊢
  have : (k : ℝ) < 16777216 := by norm_num at h; linarith only [h]
  have : k + 1 ≤ 2 ^ 24 := by
    have : k < 16777216 := by exact_mod_cast this
    omega
  have : (k : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast this
  nlinarith only [this]

/-- `sinh a < x`: `a < arsinh x`. -/
private theorem lt_arsinh {a x : ℝ} (h : Real.sinh a < x) : a < Real.arsinh x := by
  rw [← Real.arsinh_sinh a]; exact Real.arsinh_lt_arsinh.2 h

/-- Every input of `asinh` whose word is not checked alone. -/
private theorem asinh_lanes (x : Binary32) (hx : Fin32 x) (hlo : 1 / 2 ^ 12 ≤ val x)
    (hnk : NearCert.asinhKnown (ExecFloat.Binary.toNatBits x) = false) :
    ∃ n : ℕ, g25 n < Real.arsinh (val x) - asinhfCellB (Real.arsinh (val x)) ∧
      Real.arsinh (val x) + asinhfCellB (Real.arsinh (val x)) < g25 (n + 1) := by
  refine hyp_cell (sg := false) (kmin := 0) Cert.asinh_spec x hx hnk ?_ ?_ ?_
  · simp only [hyp, Bool.false_eq_true, ↓reduceIte, Real.sinh_arsinh]
  · refine (lt_arsinh ?_).le
    obtain ⟨ht, -⟩ := hyp_taylor (v := 2 ^ ((0 : ℕ) - 13 : ℤ)) (by norm_num)
    have := (abs_le.1 ht).2
    norm_num at this ⊢; linarith only [this, hlo]
  · rw [← Real.arsinh_sinh (8943 / 100)]
    exact Real.arsinh_lt_arsinh.2 ((Mathri.Log.F32.CR.val_lt_128 x hx).trans two_pow_lt_sinh)

/-- `cosh a < x`, `0 ≤ a`: `a < arcosh x`. -/
private theorem lt_arcosh {a x : ℝ} (ha : 0 ≤ a) (h : Real.cosh a < x) : a < Real.arcosh x := by
  have hx : 1 ≤ x := le_trans (Real.one_le_cosh a) h.le
  by_contra hc
  push Not at hc
  have := Real.cosh_le_cosh.2 (show |Real.arcosh x| ≤ |a| by
    rw [abs_of_nonneg (Real.arcosh_nonneg hx), abs_of_nonneg ha]; exact hc)
  rw [Real.cosh_arcosh hx] at this
  linarith only [this, h]

/-- Every input of `acosh` whose word is not checked alone. -/
private theorem acosh_lanes (x : Binary32) (hx : Fin32 x) (hlo : 1 < val x)
    (hnk : NearCert.acoshKnown (ExecFloat.Binary.toNatBits x) = false) :
    ∃ n : ℕ, g25 n < Real.arcosh (val x) - asinhfCellB (Real.arcosh (val x)) ∧
      Real.arcosh (val x) + asinhfCellB (Real.arcosh (val x)) < g25 (n + 1) := by
  have h1 := one_lt_val hx hlo
  have hy1 : 1 ≤ val x := hlo.le
  refine hyp_cell (sg := true) (kmin := 1) Cert.acosh_spec x hx hnk ?_ ?_ ?_
  · simp only [hyp, ↓reduceIte]; exact Real.cosh_arcosh hy1
  · refine (lt_arcosh (by norm_num) ?_).le
    obtain ⟨-, ht⟩ := hyp_taylor (v := 2 ^ ((1 : ℕ) - 13 : ℤ)) (by norm_num)
    have := (abs_le.1 ht).2
    norm_num at this ⊢; linarith only [this, h1]
  · by_contra hc
    push Not at hc
    have := Real.cosh_le_cosh.2 (show |(8943 / 100 : ℝ)| ≤ |Real.arcosh (val x)| by
      rw [abs_of_nonneg (Real.arcosh_nonneg hy1), abs_of_pos (by norm_num)]; exact hc)
    rw [Real.cosh_arcosh hy1] at this
    have := (Mathri.Log.F32.CR.val_lt_128 x hx).trans (two_pow_lt_sinh.trans (Real.sinh_lt_cosh _))
    linarith

/-- `tanh a < x < 1`: `a < artanh x`. -/
private theorem artanh_lt {a x : ℝ} (hx : -1 < x) (h : x < Real.tanh a) : Real.artanh x < a := by
  rw [← Real.artanh_tanh a]
  exact Real.artanh_lt_artanh hx (Real.tanh_lt_one a) h

/-- Every input of `atanh` whose word is not checked alone. -/
private theorem atanh_lanes (x : Binary32) (hx : Fin32 x) (hlo : 1 / 2 ^ 12 ≤ val x)
    (hhi : val x < 1) (hnk : NearCert.atanhKnown (ExecFloat.Binary.toNatBits x) = false) :
    ∃ n : ℕ, g25 n < Real.artanh (val x) - asinhfCellB (Real.artanh (val x)) ∧
      Real.artanh (val x) + asinhfCellB (Real.artanh (val x)) < g25 (n + 1) := by
  set F := Real.artanh (val x) with hFdef
  have hy0 : 0 < val x := lt_of_lt_of_le (by norm_num) hlo
  have hGF : Real.tanh F = val x := Real.tanh_artanh ⟨by linarith only [hy0], hhi⟩
  have hF1 : 1 / 2 ^ 12 ≤ F := by
    rcases le_or_gt (val x) (1 / 2) with h | h
    · exact hlo.trans (self_le_artanh hy0.le h)
    · have a := self_le_artanh (y := 1 / 2) (by norm_num) le_rfl
      have b := Real.artanh_le_artanh (x := 1 / 2) (by norm_num) hhi h.le
      linarith only [a, b]
  have hF2 : F < 86644 / 10000 :=
    artanh_lt (by linarith only [hy0]) (lt_of_le_of_lt (val_lt_one hx hhi) tanh_top)
  have hF0 : 0 < F := lt_of_lt_of_le (by norm_num) hF1
  have hb0 : 0 ≤ asinhfCellB F := by unfold asinhfCellB; positivity
  have hb : asinhfCellB F ≤ F / 2 ^ 30 := by unfold asinhfCellB; linarith only [hF0]
  refine cell_of_far ?_ hb0 hb ?_
  · refine le_trans ?_ hF1; norm_num
  intro K i hi hK1 hK2 hd
  have hKlo : (-12 : ℤ) ≤ K := by
    by_contra h
    have : (2 : ℝ) ^ (K + 1) ≤ 2 ^ (-12 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith only [this, hK2, hF1]
  have hKhi : K ≤ 3 := by
    by_contra h
    have : (2 : ℝ) ^ (4 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith only [this, hK1, hF2, hb]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, K = k - 12 := ⟨(K + 12).toNat, by omega⟩
  have hk15 : k ≤ 15 := by omega
  have hg : ((2 ^ 24 + i : ℕ) : ℝ) * 2 ^ (K - 24) = ((2 ^ 24 + i : ℕ) : ℝ) * 2 ^ k / 2 ^ 36 := by
    rw [hk, show (k : ℤ) - 12 - 24 = k - 36 by ring, zpow_sub₀ (by norm_num), zpow_natCast]; ring
  rw [hg] at hd
  obtain ⟨hok, hnb, hKm⟩ := Cert.atanh_spec k hk15
  refine tanh_far hok hKm hk15 hi ?_ x hx hnk hGF ?_
  · rw [hnb]
    split_ifs with h15
    · exact hi
    · obtain rfl : k = 15 := by omega
      have hgt := near_bounds hb hd
      have : ((2 ^ 24 + i : ℕ) : ℝ) < 18170674 := by
        have e : ((2 ^ 24 + i : ℕ) : ℝ) * 2 ^ 15 / 2 ^ 36 = ((2 ^ 24 + i : ℕ) : ℝ) / 2 ^ 21 := by
          field_simp
        rw [e] at hgt
        rw [div_le_iff₀ (by norm_num)] at hgt
        have h3 : (F + F / 2 ^ 30) * 2 ^ 21 < 18170674 := by norm_num; linarith only [hF2, hF0]
        exact lt_of_le_of_lt hgt h3
      have : 2 ^ 24 + i < 18170674 := by exact_mod_cast this
      omega
  · rw [abs_sub_comm]; exact hd

end Mathri.Asinh.F32.CR.CellPoly

namespace Mathri.TMD

open Mathri.Asinh.F32.CR.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **The statement of the axiom `asinhf_cell`, proved**, with no axiom beyond Lean's. -/
theorem asinhf_cell_proved : AsinhfCell asinhfCellNear := by
  intro x hx hlo
  split
  · rename_i n hn
    exact listed_word (fn := 0) NearCert.asinhListed_ok NearCert.asinhListed_cover x hn
  · rename_i hn
    by_cases hg : NearCert.asinhGood.any (·.w == ExecFloat.Binary.toNatBits x) = true
    · exact good_word (fn := 0) NearCert.asinhGood_ok x hg
    · exact asinh_lanes x hx hlo (not_known hn hg)

/-- **The statement of the axiom `acoshf_cell`, proved**, with no axiom beyond Lean's. -/
theorem acoshf_cell_proved : AcoshfCell acoshfCellNear := by
  intro x hx hlo
  split
  · rename_i n hn
    exact listed_word (fn := 1) NearCert.acoshListed_ok NearCert.acoshListed_cover x hn
  · rename_i hn
    by_cases hg : NearCert.acoshGood.any (·.w == ExecFloat.Binary.toNatBits x) = true
    · exact good_word (fn := 1) NearCert.acoshGood_ok x hg
    · exact acosh_lanes x hx hlo (not_known hn hg)

/-- **The statement of the axiom `atanhf_cell`, proved**, with no axiom beyond Lean's. -/
theorem atanhf_cell_proved : AtanhfCell atanhfCellNear := by
  intro x hx hlo hhi
  split
  · rename_i n hn
    exact listed_word (fn := 2) NearCert.atanhListed_ok NearCert.atanhListed_cover x hn
  · rename_i hn
    by_cases hg : NearCert.atanhGood.any (·.w == ExecFloat.Binary.toNatBits x) = true
    · exact good_word (fn := 2) NearCert.atanhGood_ok x hg
    · exact atanh_lanes x hx hlo hhi (not_known hn hg)

end Mathri.TMD
